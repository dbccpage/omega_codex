import Gln.Functoriality.TensorProducts.ExactParameter.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.LieDerivative
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
open NumberField Filter Topology Set NormedSpace
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.Sm
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ rI lc)
open RankinSelbergTheory.A1 (localChart_matrixRealisation isOpen_range_rI isEmbedding_rI)
open RankinSelbergTheory.S1 (eX rI_eX_eq_exp_smul eX_zero lc_mul)
open AutomorphicRepComparison (Fa)
open RamanujanSelberg (GK)
theorem shift {G : Type} [Group G] {b : ℝ → G} (bm : ∀ s t, b (s + t) = b s * b t) {φ ψ : G → ℂ}
    (hb : ∀ g, HasDerivAt (fun t => φ (g * b t)) (ψ g) 0) (g s) : HasDerivAt (fun t => φ (g * b t)) (ψ (g * b s)) s := by
  have h := hb (g * b s)
  rw [← sub_self s] at h
  refine (h.comp_sub_const s s).congr_of_eventuallyEq (.of_forall fun r => ?_)
  simp only [mul_assoc, ← bm, add_sub_cancel]
theorem two {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {a b : ℝ → G} (ca : Continuous a) (cb : Continuous b)
    (a0 : a 0 = 1) (b0 : b 0 = 1) (bm : ∀ s t, b (s + t) = b s * b t) {φ ψ : G → ℂ} (cψ : Continuous ψ)
    (hb : ∀ g, HasDerivAt (fun t => φ (g * b t)) (ψ g) 0) {g z} (ha : HasDerivAt (fun t => φ (g * a t)) z 0) :
    HasDerivAt (fun t => φ (g * (a t * b t))) (z + ψ g) 0 := by
  have k : HasDerivAt (fun t => φ (g * (a t * b t)) - φ (g * a t)) (ψ g) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have c : Continuous fun p : ℝ × ℝ => ψ (g * a p.1 * b p.2) := by fun_prop
    obtain ⟨δ, d0, hd⟩ := Metric.continuousAt_iff.1 (c.continuousAt (x := (0, 0))) ε hε
    filter_upwards [Metric.ball_mem_nhds 0 d0] with t ht
    have := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => φ (g * a t * b s) - s • ψ g)
      (f' := fun s => ψ (g * a t * b s) - ψ g) (C := ε)
      (fun s hs => ((shift bm hb _ s).sub (by simpa using (hasDerivAt_id s).smul_const (ψ g))).hasDerivWithinAt)
      (fun s hs => by
        have := hd (x := (t, s)) (by rw [Prod.dist_eq]; exact max_lt ht hs)
        simp only [a0, b0, mul_one, dist_eq_norm] at this
        exact this.le) (Metric.mem_ball_self d0) ht
    simp only [b0, a0, mul_one, zero_smul, sub_zero, zero_add, sub_self, ← mul_assoc] at this ⊢
    convert this using 2
    ring
  exact ((ha.add k).congr_of_eventuallyEq (.of_forall fun t => by simp))
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem eX_add {Y Z : ArchimedeanMatrixAlgebra₂ K n} (c : Commute Y Z) (t : ℝ) : eX (Y + Z) t = eX Y t * eX Z t := isEmbedding_rI.injective (by
  rw [map_mul, rI_eX_eq_exp_smul, rI_eX_eq_exp_smul, rI_eX_eq_exp_smul, smul_add, exp_add_of_commute ((c.smul_left t).smul_right t)])
theorem eX_st (Y : ArchimedeanMatrixAlgebra₂ K n) (s t : ℝ) : eX Y (s + t) = eX Y s * eX Y t := isEmbedding_rI.injective (by
  rw [map_mul, rI_eX_eq_exp_smul, rI_eX_eq_exp_smul, rI_eX_eq_exp_smul, add_smul, exp_add_of_commute (((Commute.refl Y).smul_left s).smul_right t)])
theorem eX_smul (Y : ArchimedeanMatrixAlgebra₂ K n) (s : ℝ) : eX (s • Y) 1 = eX Y s := isEmbedding_rI.injective (by rw [rI_eX_eq_exp_smul, rI_eX_eq_exp_smul, one_smul])
theorem eX_cont : Continuous fun Y : ArchimedeanMatrixAlgebra₂ K n => eX Y 1 := isEmbedding_rI.continuous_iff.2 (by
  simp only [Function.comp_def, rI_eX_eq_exp_smul, one_smul]; exact exp_continuous)
theorem eX_cont' (Y : ArchimedeanMatrixAlgebra₂ K n) : Continuous (eX Y) := by
  have : eX Y = fun s => eX (s • Y) 1 := funext fun s => (eX_smul Y s).symm
  rw [this]; exact eX_cont.comp (by fun_prop)
def eG (Y : ArchimedeanMatrixAlgebra₂ K n) (t : ℝ) : GK K n := (eX Y t, 1)
theorem eG_add_of_commute {Y Z : ArchimedeanMatrixAlgebra₂ K n} (c : Commute Y Z) (t : ℝ) : eG (Y + Z) t = eG Y t * eG Z t := Prod.ext (eX_add c t) (one_mul _).symm
theorem eG_add₂ (Y : ArchimedeanMatrixAlgebra₂ K n) (s t : ℝ) : eG Y (s + t) = eG Y s * eG Y t := Prod.ext (eX_st Y s t) (one_mul _).symm
theorem eG_smul_one (Y : ArchimedeanMatrixAlgebra₂ K n) (s : ℝ) : eG (s • Y) 1 = eG Y s := Prod.ext (eX_smul Y s) rfl
theorem eG_zero_right (Y : ArchimedeanMatrixAlgebra₂ K n) : eG Y 0 = 1 := Prod.ext (eX_zero Y) rfl
theorem eG_zero_left (t : ℝ) : eG (0 : ArchimedeanMatrixAlgebra₂ K n) t = 1 := by rw [← eG_smul_one, smul_zero, ← zero_smul ℝ (0 : ArchimedeanMatrixAlgebra₂ K n), eG_smul_one, eG_zero_right]
theorem continuous_eG : Continuous fun Y : ArchimedeanMatrixAlgebra₂ K n => eG Y 1 := eX_cont.prodMk continuous_const
theorem continuous_eG_right (Y : ArchimedeanMatrixAlgebra₂ K n) : Continuous (eG Y) := (eX_cont' Y).prodMk continuous_const
def HasRightDeriv (φ : Fa K n) (Y : ArchimedeanMatrixAlgebra₂ K n) (ψ : Fa K n) : Prop := ∀ g, HasDerivAt (fun t => φ (g * eG Y t)) (ψ g) 0
theorem hasRightDeriv_sum {ι : Type} {φ : Fa K n} (y : ι → ArchimedeanMatrixAlgebra₂ K n) (ψ : ι → Fa K n) (c : ∀ i j, i ≠ j → Commute (y i) (y j))
    (h : ∀ i, Continuous (ψ i) ∧ HasRightDeriv φ (y i) (ψ i)) (s : Finset ι) : HasRightDeriv φ (∑ i ∈ s, y i) (∑ i ∈ s, ψ i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro g
    simpa [eG_zero_left] using hasDerivAt_const (0 : ℝ) (φ g)
  | insert i s hi ih =>
    intro g
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm, add_comm (ψ i)]
    have cm : Commute (∑ j ∈ s, y j) (y i) := Commute.sum_left _ _ _ fun j hj => c j i fun e => hi (e ▸ hj)
    simp only [eG_add_of_commute cm, Pi.add_apply]
    exact two (continuous_eG_right _) (continuous_eG_right _) (eG_zero_right _) (eG_zero_right _) (eG_add₂ _) (h i).1 (h i).2 (ih g)
def sg (Y : ArchimedeanMatrixAlgebra₂ K n) : RP K ⊕ CP K → ArchimedeanMatrixAlgebra₂ K n
  | .inl w => (Pi.single w (Y.1 w), 0)
  | .inr w => (0, Pi.single w (Y.2 w))
theorem sum_sg₂ (Y : ArchimedeanMatrixAlgebra₂ K n) : ∑ i, sg Y i = Y := by
  rw [Fintype.sum_sum_type]
  refine Prod.ext ?_ ?_ <;> simp [sg, Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single]
theorem commute_sg_of_ne (Y : ArchimedeanMatrixAlgebra₂ K n) (i j) (h : i ≠ j) : Commute (sg Y i) (sg Y j) := by
  rcases i with w | w <;> rcases j with w' | w' <;> refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;>
    simp only [sg, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Pi.zero_apply, mul_zero, zero_mul]
  all_goals
    have e : w ≠ w' := fun e => h (by rw [e])
    by_cases a : v = w
    · subst a; simp [Pi.single_eq_of_ne e]
    · simp [Pi.single_eq_of_ne a]
theorem eX_R (Y : ArchimedeanMatrixAlgebra₂ K n) (w t) : eG (sg Y (.inl w)) t = jR w (matrixExpGL (Y.1 w) t) := by
  refine Prod.ext (Prod.ext (funext fun v => Units.ext ?_) (funext fun v => Units.ext ?_)) rfl
  · by_cases e : v = w
    · subst e; simp [eG, eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, sg, jR, AutomorphicRepresentationsGL.Loc.expG_val]
    · simp [eG, eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, sg, jR, e]
  · simp [eG, eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, sg, jR]
theorem eX_C (Y : ArchimedeanMatrixAlgebra₂ K n) (w t) : eG (sg Y (.inr w)) t = jC w (matrixExpGL (Y.2 w) t) := by
  refine Prod.ext (Prod.ext (funext fun v => Units.ext ?_) (funext fun v => Units.ext ?_)) rfl
  · simp [eG, eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, sg, jC]
  · by_cases e : v = w
    · subst e; simp [eG, eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, sg, jC, AutomorphicRepresentationsGL.Loc.expG_val]
    · simp [eG, eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, sg, jC, e]
section
variable {φ : Fa K n} {D : ArchimedeanMatrixAlgebra₂ K n →ₗ[ℝ] Fa K n} (h : ∀ Y, Continuous (D Y) ∧ HasRightDeriv φ Y (D Y))
def ContinuousEvaluationComp (D : ArchimedeanMatrixAlgebra₂ K n →ₗ[ℝ] Fa K n) (g : GK K n) : ArchimedeanMatrixAlgebra₂ K n →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (LinearMap.proj g ∘ₗ D)
include h
theorem hasFDerivAt_mul_exp_zero (g : GK K n) : HasFDerivAt (fun y : ArchimedeanMatrixAlgebra₂ K n => φ (g * eG y 1)) (ContinuousEvaluationComp D g) 0 := by
  have c : Continuous (ContinuousEvaluationComp D) := continuous_clm_apply.2 fun Y => (h Y).1
  have c' : Continuous fun y : ArchimedeanMatrixAlgebra₂ K n => ContinuousEvaluationComp D (g * eG y 1) := c.comp (continuous_const.mul continuous_eG)
  have := GT.Bd.radial (w := fun y : ArchimedeanMatrixAlgebra₂ K n => φ (g * eG y 1)) (L := fun y => ContinuousEvaluationComp D (g * eG y 1)) (fun Y s => by
    simp only [eG_smul_one]
    exact shift (eG_add₂ Y) (h Y).2 g s) c'.continuousAt
  rwa [eG_zero_left, mul_one] at this
theorem hasFDerivAt_lc (g : GK K n) (x : ArchimedeanGL₃ K n) :
    HasFDerivAt (lc φ g) ((ContinuousEvaluationComp D (g * (x, 1))).comp (ContinuousLinearMap.mul ℝ _ (rI x⁻¹))) (rI x) := by
  have s : HasStrictFDerivAt (exp : ArchimedeanMatrixAlgebra₂ K n → ArchimedeanMatrixAlgebra₂ K n) (ContinuousLinearEquiv.refl ℝ (ArchimedeanMatrixAlgebra₂ K n) : ArchimedeanMatrixAlgebra₂ K n →L[ℝ] ArchimedeanMatrixAlgebra₂ K n) 0 :=
    hasStrictFDerivAt_exp_zero
  let m := ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI x⁻¹)
  have ex0 : m (rI x) = exp 0 := by rw [exp_zero]; exact RankinSelbergTheory.A1.matrixRealisation_inv_mul x
  let l := s.localInverse exp _ 0
  have l1 : HasFDerivAt l (ContinuousLinearMap.id ℝ (ArchimedeanMatrixAlgebra₂ K n)) (m (rI x)) := by
    rw [ex0]; exact s.to_localInverse.hasFDerivAt
  have l2 := l1.comp (rI x) m.hasFDerivAt
  have q0 : (l ∘ m) (rI x) = 0 := by
    show l (m (rI x)) = 0
    rw [ex0]; exact s.localInverse_apply_image
  have w : HasFDerivAt (fun y : ArchimedeanMatrixAlgebra₂ K n => φ (g * (x, 1) * eG y 1)) (ContinuousEvaluationComp D (g * (x, 1))) ((l ∘ m) (rI x)) := by
    rw [q0]; exact hasFDerivAt_mul_exp_zero h _
  refine ((w.comp (rI x) l2).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)).congr_of_eventuallyEq ?_
  have ev : ∀ᶠ M in 𝓝 (rI x), exp (l (m M)) = m M := (m.continuous.tendsto _).eventually (ex0 ▸ s.eventually_right_inverse)
  filter_upwards [ev] with M h2
  show lc φ g M = φ (g * (x, 1) * (eX (l (m M)) 1, 1))
  rw [← localChart_matrixRealisation φ (g * (x, 1)), lc_mul φ g x ⟨_, rfl⟩, rI_eX_eq_exp_smul, one_smul, h2]
  show _ = lc φ g (rI x * (rI x⁻¹ * M))
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
end
theorem cdn {𝓕 : Submodule ℂ (Fa K n)} (c : ∀ φ ∈ 𝓕, Continuous φ)
    (h : ∀ φ ∈ 𝓕, ∃ D : ArchimedeanMatrixAlgebra₂ K n →ₗ[ℝ] Fa K n, ∀ Y, D Y ∈ 𝓕 ∧ HasRightDeriv φ Y (D Y)) (g : GK K n) (m : ℕ) :
    ∀ φ ∈ 𝓕, ContDiffOn ℝ m (lc φ g) (range rI) := by
  induction m with
  | zero =>
    intro φ p
    obtain ⟨D, hD⟩ := h φ p
    rw [Nat.cast_zero, contDiffOn_zero]
    rintro _ ⟨x, rfl⟩
    exact (hasFDerivAt_lc (fun Y => ⟨c _ (hD Y).1, (hD Y).2⟩) g x).continuousAt.continuousWithinAt
  | succ m ih =>
    intro φ p
    obtain ⟨D, hD⟩ := h φ p
    have F := hasFDerivAt_lc fun Y => ⟨c _ (hD Y).1, (hD Y).2⟩
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_apply isOpen_range_rI.uniqueDiffOn]
    refine ⟨by rintro _ ⟨x, rfl⟩; exact (F g x).differentiableAt.differentiableWithinAt, by simp, fun y => ?_⟩
    let b := Module.finBasis ℝ (ArchimedeanMatrixAlgebra₂ K n)
    let r : _ → ArchimedeanMatrixAlgebra₂ K n →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
    have e : ∀ M ∈ range (rI : ArchimedeanGL₃ K n → ArchimedeanMatrixAlgebra₂ K n), fderivWithin ℝ (lc φ g) (range rI) M y =
        ∑ i, r i (Ring.inverse M * y) • lc (D (b i)) g M := by
      rintro _ ⟨x, rfl⟩
      have i : Ring.inverse (rI x) = rI x⁻¹ := (Ring.inverse_unit (rI.toHomUnits x)).trans (by rw [← map_inv]; rfl)
      rw [fderivWithin_of_isOpen isOpen_range_rI ⟨x, rfl⟩, (F g x).fderiv, i]
      show D (rI x⁻¹ * y) (g * (x, 1)) = _
      conv_lhs => rw [← b.sum_repr (rI x⁻¹ * y), map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, localChart_matrixRealisation]
      rfl
    refine ContDiffOn.congr (ContDiffOn.sum (f := fun i M => r i (Ring.inverse M * y) • lc (D (b i)) g M) fun i _ =>
      ContDiffOn.smul (f := fun M => r i (Ring.inverse M * y)) (g := lc (D (b i)) g) ?_ (ih _ (hD _).1)) e
    refine (r i).contDiff.comp_contDiffOn (ContDiffOn.mul ?_ contDiffOn_const)
    rintro _ ⟨x, rfl⟩
    exact (contDiffAt_ringInverse ℝ (rI.toHomUnits x)).contDiffWithinAt
end Sm
open Sm in
theorem smL : SmoothOfClosedUnderRightDerivs := by
  rintro K _ _ n 𝓕 c ⟨hR, hC⟩ φ p g
  refine contDiffOn_infty.2 fun m => cdn c (fun φ p => ?_) g m φ p
  choose lR eR using fun w => (hR w φ p).2
  choose lC eC using fun w => (hC w φ p).2
  let ψ : RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n → AutomorphicRepresentationsGL.RP K ⊕ AutomorphicRepresentationsGL.CP K → AutomorphicRepComparison.Fa K n := fun Y => Sum.elim (fun w => lR w (Y.1 w)) fun w => lC w (Y.2 w)
  have m : ∀ Y i, ψ Y i ∈ 𝓕 := by
    rintro Y (w | w)
    exacts [(eR w (Y.1 w) ▸ ((hR w φ p).1 _).1 : lR w _ ∈ 𝓕), (eC w (Y.2 w) ▸ ((hC w φ p).1 _).1 : lC w _ ∈ 𝓕)]
  refine ⟨(∑ w, lR w ∘ₗ LinearMap.proj w) ∘ₗ LinearMap.fst _ _ _ + (∑ w, lC w ∘ₗ LinearMap.proj w) ∘ₗ LinearMap.snd _ _ _, fun Y => ?_⟩
  have e : ((∑ w, lR w ∘ₗ LinearMap.proj w) ∘ₗ LinearMap.fst _ _ _ + (∑ w, lC w ∘ₗ LinearMap.proj w) ∘ₗ LinearMap.snd _ _ _ :
      RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n →ₗ[ℝ] AutomorphicRepComparison.Fa K n) Y = ∑ i, ψ Y i := by
    simp [ψ, Fintype.sum_sum_type]
  rw [e]
  refine ⟨𝓕.sum_mem fun i _ => m Y i, ?_⟩
  have := hasRightDeriv_sum (φ := φ) (sg Y) (ψ Y) (commute_sg_of_ne Y) (fun i => ⟨c _ (m Y i), fun g => ?_⟩) Finset.univ
  · rwa [sum_sg₂] at this
  · rcases i with w | w
    · simp only [eX_R]; exact (((hR w φ p).1 _).2 g).congr_deriv (congrFun (eR w _) g)
    · simp only [eX_C]; exact (((hC w φ p).1 _).2 g).congr_deriv (congrFun (eC w _) g)
end FontaineMazurTheory
