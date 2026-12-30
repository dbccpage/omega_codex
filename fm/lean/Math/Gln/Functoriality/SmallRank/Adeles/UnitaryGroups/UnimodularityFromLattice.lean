import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.LatticeUnimodularity
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂)
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
theorem right_of_fd (Γ : Subgroup G) [Countable Γ] {D : Set G} (μ : Measure G) [μ.IsHaarMeasure]
    (h : IsFundamentalDomain Γ D μ) (h1 : μ D ≠ ⊤) : μ.IsMulRightInvariant := by
  have h0 : μ D ≠ 0 := fun e => by
    have := h.measure_zero_of_invariant univ (by simp) (by simpa using e)
    exact (isOpen_univ.measure_pos μ univ_nonempty).ne' this
  refine SymplecticTransfer.right_of_mod μ fun g => (SymplecticTransfer.mod_eq_one_iff μ g).2 ?_
  have e := map_right_mul_eq_modularCharacterFun_smul μ g
  have qm : Measure.QuasiMeasurePreserving (· * g) μ μ := by
    refine ⟨measurable_mul_const g, ?_⟩
    rw [e]
    exact Measure.smul_absolutelyContinuous
  have fd : IsFundamentalDomain Γ ((· * g) ⁻¹' D) μ :=
    h.preimage_of_equiv qm (e := id) Function.bijective_id fun γ x =>
      show (γ.1 * x) * g = γ.1 * (x * g) from mul_assoc _ _ _
  have m := fd.measure_eq h
  have a : (μ.map (· * g)) D = μ ((· * g) ⁻¹' D) := (MeasurableEquiv.mulRight g).map_apply D
  rw [e, m, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at a
  have c : modularCharacterFun g = 1 := by
    have a' : ((modularCharacterFun g : NNReal) : ENNReal) * μ D = 1 * μ D := by
      rw [one_mul]; exact a
    exact_mod_cast (ENNReal.mul_left_inj h0 h1).1 a'
  rw [e, c, one_smul]
end abs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem inv_apply (u : UnitaryBorelDatum S) (g : UnitaryLift.UG S) (a b) : (g.1⁻¹).val a b = star (g.1.val (u.τ b) (u.τ a)) := by
  have : g.1.val * UnitaryCuspidalDecay.dl u.τ g.1.val = 1 := (UnitaryCuspidalDecay.mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).1 g.2
  rw [Units.inv_eq_of_mul_eq_one_right this]; rfl
theorem pi2_le {X Y : Type} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] {f : ι → ι → X} {f' : ι → ι → Y}
    (τ : ι → ι) (h : ∀ a b, ‖f a b‖ = ‖f' (τ b) (τ a)‖) : ‖f‖ ≤ ‖f'‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => by
    rw [h]
    exact (norm_le_pi_norm (f' (τ b)) _).trans (norm_le_pi_norm f' _)
theorem ht_inv (u : UnitaryBorelDatum S) (g : UnitaryLift.UG S) : ht g.1⁻¹ = ht g.1 := by
  have e := inv_apply u g
  have hI : Function.Involutive u.τ := u.ττ
  let T : Equiv.Perm ι := hI.toPerm
  rw [AdelicUnitaryHeight.ht_eq, AdelicUnitaryHeight.ht_eq]
  congr 1
  · simp only [AdelicUnitaryHeight.RR]
    congr 1
    simp only [e]
    rw [Finset.sum_comm]
    have n1 : ∀ x : AdeleRingProduct E, ‖(star x).1‖ = ‖x.1‖ := fun x => norm_star x.1
    simp only [n1]
    exact (Equiv.sum_comp T fun a => ∑ b, ‖(g.1.val a (u.τ b)).1‖).trans
      (Finset.sum_congr rfl fun a _ => Equiv.sum_comp T fun b => ‖(g.1.val a b).1‖)
  · simp only [AdelicUnitaryHeight.PP]
    have n2 : ∀ (w : Pl E) (x : AdeleRingProduct E), ‖AutomorphicRepresentationsGL.ev w (star x).2‖ = ‖AutomorphicRepresentationsGL.ev (cP w) x.2‖ := fun w x => by
      have := Red.eV_star (E := E) w x
      exact (congrArg norm this).trans (norm_cL (AutomorphyLiftingStatement.cPl_cPl w) _)
    have : ∀ w : Pl E, AdelicUnitaryHeight.lw w (AdelicUnitaryHeight.fM (g.1⁻¹).val) = AdelicUnitaryHeight.lw (cP w) (AdelicUnitaryHeight.fM g.1.val) := fun w => by
      simp only [AdelicUnitaryHeight.lw]
      congr 1
      refine le_antisymm (pi2_le u.τ fun a b => ?_) (pi2_le u.τ fun a b => ?_)
      · show ‖AutomorphicRepresentationsGL.ev w ((g.1⁻¹).val a b).2‖ = ‖AutomorphicRepresentationsGL.ev (cP w) (g.1.val (u.τ b) (u.τ a)).2‖
        rw [e, n2]
      · show ‖AutomorphicRepresentationsGL.ev (cP w) (g.1.val a b).2‖ = ‖AutomorphicRepresentationsGL.ev w ((g.1⁻¹).val (u.τ b) (u.τ a)).2‖
        rw [e, n2, u.ττ, u.ττ]
    simp_rw [this]
    exact finprod_comp_equiv (f := fun v => AdelicUnitaryHeight.lw v (AdelicUnitaryHeight.fM g.1.val)) (Function.Involutive.toPerm _ (AutomorphyLiftingStatement.cPl_cPl (E := E)))
theorem fin_inter {K : Set (UnitaryLift.UG S)} (hK : IsCompact K) : (K ∩ (ΓU S : Set (UnitaryLift.UG S))).Finite := by
  have H : StHt E ι := tHt E ι
  obtain ⟨h1, h2, hc, h4, C, r, h⟩ := H
  obtain ⟨R, hR⟩ := hK.bddAbove_image (f := fun g : UnitaryLift.UG S => ht g.1) (hc.comp continuous_subtype_val).continuousOn
  have hF := (h (max R 1) (le_max_right _ _)).1
  refine Set.Finite.of_finite_image (f := fun g : UnitaryLift.UG S => g.1) ((hF.image (GeneralLinearGroup.map (φK E))).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨x, ⟨hx, hg⟩, rfl⟩
  obtain ⟨γ, e⟩ := mem_ΓU.1 hg
  exact ⟨γ, show ht _ ≤ _ by rw [e]; exact (hR ⟨x, hx, rfl⟩).trans (le_max_left _ _), e⟩
end UnitaryWhittaker.LatticeUnimodularity
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.LatticeUnimodularity
open SymplecticTransfer UnitaryLift
open Red (VanishesBelowDepth)
open UnitaryCuspidalDecay (dl)
variable {A B : Type} [CommRing A] [CommRing B] {ι : Type} [Fintype ι] [DecidableEq ι]
  {wt : ι → ℤ} {τ : ι → ι} {m : ℕ} {Y : Matrix ι ι A}
def gs (m : ℕ) (Y : Matrix ι ι A) : Matrix ι ι A := ∑ j ∈ Finset.range m, Y ^ j
def nilpotentCayleyTransform (m : ℕ) (Y : Matrix ι ι A) : Matrix ι ι A := (1 + Y) * gs m Y
theorem one_sub_mul_geom_sum_eq_one (h : Y ^ m = 0) : (1 - Y) * gs m Y = 1 := by rw [gs, mul_neg_geom_sum, h, sub_zero]
theorem geomSum_mul_one_sub (h : Y ^ m = 0) : gs m Y * (1 - Y) = 1 := by rw [gs, geom_sum_mul_neg, h, sub_zero]
theorem neg_pow_eq_zero_of_pow_eq_zero (h : Y ^ m = 0) : (-Y) ^ m = 0 := by rw [neg_pow, h, mul_zero]
theorem nilpotentCayleyTransform_mul_neg (h : Y ^ m = 0) : nilpotentCayleyTransform m Y * nilpotentCayleyTransform m (-Y) = 1 := by
  have h1 := geomSum_mul_one_sub h
  have h2 := one_sub_mul_geom_sum_eq_one (neg_pow_eq_zero_of_pow_eq_zero h)
  rw [sub_neg_eq_add] at h2
  calc nilpotentCayleyTransform m Y * nilpotentCayleyTransform m (-Y) = (1 + Y) * (gs m Y * (1 - Y)) * gs m (-Y) := by
        simp only [nilpotentCayleyTransform, sub_eq_add_neg, Matrix.mul_assoc]
    _ = 1 := by rw [h1, Matrix.mul_one, h2]
def caU (m : ℕ) (Y : Matrix ι ι A) (h : Y ^ m = 0) : GL ι A :=
  ⟨nilpotentCayleyTransform m Y, nilpotentCayleyTransform m (-Y), nilpotentCayleyTransform_mul_neg h, by have := nilpotentCayleyTransform_mul_neg (neg_pow_eq_zero_of_pow_eq_zero h); rwa [neg_neg] at this⟩
theorem nilpotentCayleyTransform_eq (h : Y ^ m = 0) : nilpotentCayleyTransform m Y = 1 + (Y + Y) + (Y * Y * gs m Y + Y * Y * gs m Y) := by
  have e : gs m Y - Y * gs m Y = 1 := by simpa [sub_mul] using one_sub_mul_geom_sum_eq_one h
  have h1 : gs m Y = Y * gs m Y + 1 := eq_add_of_sub_eq' e
  have h2 : Y * gs m Y = Y * Y * gs m Y + Y := by
    conv_lhs => rw [h1]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  calc nilpotentCayleyTransform m Y = gs m Y + Y * gs m Y := by rw [nilpotentCayleyTransform, Matrix.add_mul, Matrix.one_mul]
    _ = (Y * gs m Y + 1) + Y * gs m Y := by rw [← h1]
    _ = _ := by rw [h2]; abel
theorem nilpotentCayleyTransform_map (f : A →+* B) : (nilpotentCayleyTransform m Y).map f = nilpotentCayleyTransform m (Y.map f) := by
  have e : ∀ M : Matrix ι ι A, M.map f = f.mapMatrix M := fun _ => rfl
  simp only [e, nilpotentCayleyTransform, gs, map_mul, map_add, map_one, map_sum, map_pow]
section dl
variable [StarRing A]
theorem permutedStarMatrix_zero : dl τ (0 : Matrix ι ι A) = 0 := by ext; simp [dl]
theorem permutedStarMatrix_pow (hτ : ∀ i, τ (τ i) = i) (X : Matrix ι ι A) (k : ℕ) : dl τ (X ^ k) = dl τ X ^ k := by
  induction k with
  | zero => simpa using UnitaryCuspidalDecay.twistedAdjoint_one₂ hτ
  | succ k ih => rw [pow_succ, UnitaryCuspidalDecay.twistedAdjoint_mul₂ hτ, ih, pow_succ']
theorem dl_gs_comm (hτ : ∀ i, τ (τ i) = i) (X : Matrix ι ι A) (k : ℕ) : dl τ (gs k X) = gs k (dl τ X) := by
  induction k with
  | zero => simpa [gs] using permutedStarMatrix_zero
  | succ k ih =>
    simp only [gs, Finset.sum_range_succ] at ih ⊢
    rw [UnitaryCuspidalDecay.twistedAdjoint_add, ih, permutedStarMatrix_pow hτ]
theorem nilpotentCayleyTransform_mul_dl (hτ : ∀ i, τ (τ i) = i) (h : Y ^ m = 0) (l : dl τ Y = -Y) : nilpotentCayleyTransform m Y * dl τ (nilpotentCayleyTransform m Y) = 1 := by
  have c : Commute (gs m (-Y)) (1 + -Y) := Commute.sum_left _ _ _ fun j _ =>
    (Commute.one_right _).add_right ((Commute.refl (-Y)).pow_left j)
  have e : dl τ (nilpotentCayleyTransform m Y) = nilpotentCayleyTransform m (-Y) := by
    rw [nilpotentCayleyTransform, UnitaryCuspidalDecay.twistedAdjoint_mul₂ hτ, dl_gs_comm hτ, UnitaryCuspidalDecay.twistedAdjoint_add, UnitaryCuspidalDecay.twistedAdjoint_one₂ hτ, l, c.eq, nilpotentCayleyTransform]
  rw [e, nilpotentCayleyTransform_mul_neg h]
end dl
theorem depth_geomSum {Y : Matrix ι ι A} (h : VanishesBelowDepth wt 0 Y) (k : ℕ) : VanishesBelowDepth wt 0 (gs k Y) := by
  induction k with
  | zero => simpa [gs] using Red.Dp_zero 0
  | succ k ih =>
    simp only [gs, Finset.sum_range_succ] at ih ⊢
    exact ih.add (by simpa using Red.Dp_pow h k)
theorem pow_eq_zero_of_depth_one {Y : Matrix ι ι A} (h : VanishesBelowDepth wt 1 Y) (hm : ∀ a c, wt a - wt c < m) : Y ^ m = 0 :=
  (Red.Dp_pow h m).eq_zero (by simpa using hm)
theorem depth_nilpotentCayleyTransform_sub_linear {d : ℤ} (h0 : 0 ≤ d) (hY : VanishesBelowDepth wt d Y) (h : Y ^ m = 0) :
    VanishesBelowDepth wt (d + d) (nilpotentCayleyTransform m Y - (1 + (Y + Y))) := by
  rw [nilpotentCayleyTransform_eq h, add_sub_cancel_left]
  have := (hY.mul hY).mul (depth_geomSum (hY.mono h0) m)
  rw [add_zero] at this
  exact this.add this
theorem depth_nilpotentCayleyTransform_sub_one {d : ℤ} (h1 : 1 ≤ d) (hY : VanishesBelowDepth wt d Y) (h : Y ^ m = 0) : VanishesBelowDepth wt d (nilpotentCayleyTransform m Y - 1) := by
  have e : nilpotentCayleyTransform m Y - 1 = (nilpotentCayleyTransform m Y - (1 + (Y + Y))) + (Y + Y) := by abel
  rw [e]
  exact ((depth_nilpotentCayleyTransform_sub_linear (by omega) hY h).mono (by omega)).add (hY.add hY)
theorem continuous_nilpotentCayleyTransform {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (nilpotentCayleyTransform m : Matrix ι ι A → Matrix ι ι A) := by
  unfold nilpotentCayleyTransform gs
  exact (continuous_const.add continuous_id).mul (continuous_finsetSum _ fun j _ => continuous_pow j)
def pd (wt : ι → ℤ) (d : ℤ) (Z : Matrix ι ι A) : Matrix ι ι A := of fun a c => if wt a - wt c = d then Z a c else 0
theorem depth_pd {d : ℤ} (Z : Matrix ι ι A) : VanishesBelowDepth wt d (pd wt d Z) := fun a c h => by
  simp [pd, h.ne]
theorem Dp_pd' {d : ℤ} {Z : Matrix ι ι A} (h : VanishesBelowDepth wt d Z) : VanishesBelowDepth wt (d + 1) (Z - pd wt d Z) := fun a c hac => by
  by_cases e : wt a - wt c = d
  · simp [pd, e]
  · simp [pd, e, h a c (by omega)]
section dl
variable [StarRing A] [StarRing B]
theorem depth_dl (hn : ∀ i, wt (τ i) = -wt i) {d : ℤ} {X : Matrix ι ι A} (h : VanishesBelowDepth wt d X) : VanishesBelowDepth wt d (dl τ X) := fun a c hac => by
  show star (X (τ c) (τ a)) = 0
  rw [h _ _ (by rw [hn, hn]; omega), star_zero]
theorem pd_skew (hn : ∀ i, wt (τ i) = -wt i) (hτ : ∀ i, τ (τ i) = i) {d : ℤ} (hd : 1 ≤ d) {Z : Matrix ι ι A} (hZ : VanishesBelowDepth wt d Z)
    (key : Z + dl τ Z + Z * dl τ Z = 0) : dl τ (pd wt d Z) = -pd wt d Z := by
  ext a c
  show star (pd wt d Z (τ c) (τ a)) = -pd wt d Z a c
  have e : wt (τ c) - wt (τ a) = wt a - wt c := by rw [hn, hn]; omega
  by_cases h : wt a - wt c = d
  · have k := congrFun (congrFun key a) c
    have z := (hZ.mul (depth_dl hn hZ)) a c (by omega)
    simp only [Matrix.add_apply, Matrix.zero_apply, z, add_zero] at k
    have k' : star (Z (τ c) (τ a)) = -Z a c := eq_neg_of_add_eq_zero_right k
    simp only [pd, of_apply, e, h, if_true, k']
  · simp [pd, e, h]
def HalfSkewProjection (h : A) (τ : ι → ι) (X : Matrix ι ι A) : Matrix ι ι A := h • UnitaryCuspidalDecay.prj h τ X
theorem Qp_map_add (h : A) (X X' : Matrix ι ι A) : HalfSkewProjection h τ (X + X') = HalfSkewProjection h τ X + HalfSkewProjection h τ X' := by
  simp only [HalfSkewProjection, UnitaryCuspidalDecay.prj, UnitaryCuspidalDecay.twistedAdjoint_add]
  module
theorem dl_Qp_eq_neg (hh : UnitaryCuspidalDecay.Hf h) (hτ : ∀ i, τ (τ i) = i) (X : Matrix ι ι A) : dl τ (HalfSkewProjection h τ X) = -HalfSkewProjection h τ X := by
  rw [HalfSkewProjection, UnitaryCuspidalDecay.dl_smul_eq_star_smul, hh.st, UnitaryCuspidalDecay.dl_prj hh.st hτ, smul_neg]
theorem Dp_Qp (hn : ∀ i, wt (τ i) = -wt i) (h : A) {d : ℤ} {X : Matrix ι ι A} (hX : VanishesBelowDepth wt d X) : VanishesBelowDepth wt d (HalfSkewProjection h τ X) :=
  ((hX.sub (depth_dl hn hX)).smul h).smul h
theorem Qp_add_self_eq_of_dl_eq_neg (hh : UnitaryCuspidalDecay.Hf h) {X : Matrix ι ι A} (l : dl τ X = -X) : HalfSkewProjection h τ X + HalfSkewProjection h τ X = X := by
  rw [HalfSkewProjection, ← add_smul, hh.two, one_smul, UnitaryCuspidalDecay.prj_of hh.two l]
theorem halfSkewProjection_map (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (h : A) (X : Matrix ι ι A) :
    (HalfSkewProjection h τ X).map f = HalfSkewProjection (f h) τ (X.map f) := by
  ext a c
  simp [HalfSkewProjection, UnitaryCuspidalDecay.prj, dl, hf]
theorem continuous_Qp {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] (h : A) :
    Continuous (HalfSkewProjection h τ : Matrix ι ι A → Matrix ι ι A) := by
  have : Continuous fun X : Matrix ι ι A => dl τ X := continuous_matrix fun a b =>
    continuous_star.comp (continuous_id.matrix_elem _ _)
  exact ((continuous_id.sub this).const_smul h).const_smul h
end dl
theorem sub_mul_eq_linear_remainders {R : Type} [Ring R] (G X Y Zd P Q : R) (e : Zd = (P + Q) + (P + Q)) :
    G - X * Y = ((G - 1) - Zd) - (X - (1 + (P + P))) - (Y - (1 + (Q + Q))) - (X - 1) * (Y - 1) := by
  subst e; noncomm_ring
end UnitaryWhittaker.LatticeUnimodularity
end
end
section
open NumberField Matrix Set Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.LatticeUnimodularity
open SymplecticTransfer UnitaryLift
open Red (VanishesBelowDepth)
open UnitaryCuspidalDecay (dl)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S) {wt : ι → ℤ} (hw : ∀ i, wt (u.τ i) = -wt i)
theorem mat_inv (g : UnitaryLift.UG S) : mat g⁻¹ = dl u.τ (mat g) := Matrix.ext fun a b => inv_apply u g a b
theorem mat_mul (g h : UnitaryLift.UG S) : mat (g * h) = mat g * mat h := rfl
def DepthCongruenceSubgroup (k : ℕ) : Subgroup (UnitaryLift.UG S) where
  carrier := {g | VanishesBelowDepth wt (k + 1) (mat g - 1)}
  mul_mem' {a b} ha hb := by
    have e : mat (a * b) - 1 = (mat a - 1) * (mat b - 1) + (mat a - 1) + (mat b - 1) := by
      rw [mat_mul]; noncomm_ring
    show VanishesBelowDepth wt (k + 1) (mat (a * b) - 1)
    rw [e]
    exact (((Red.VanishesBelowDepth.mul ha hb).mono (by omega)).add ha).add hb
  one_mem' := fun a c _ => sub_self _
  inv_mem' {a} ha := by
    show VanishesBelowDepth wt (k + 1) (mat a⁻¹ - 1)
    rw [mat_inv u, show dl u.τ (mat a) - 1 = dl u.τ (mat a - 1) by rw [UnitaryCuspidalDecay.twistedAdjoint_sub, UnitaryCuspidalDecay.twistedAdjoint_one₂ u.ττ]]
    exact depth_dl hw ha
theorem mem_depthCongruenceSubgroup {k : ℕ} {g : UnitaryLift.UG S} : g ∈ DepthCongruenceSubgroup u hw k ↔ VanishesBelowDepth wt (k + 1) (mat g - 1) := Iff.rfl
theorem depthCongruenceSubgroup_antitone {k l : ℕ} (h : l ≤ k) : DepthCongruenceSubgroup u hw k ≤ DepthCongruenceSubgroup u hw l := fun g hg =>
  (mem_depthCongruenceSubgroup u hw).2 (((mem_depthCongruenceSubgroup u hw).1 hg).mono (by omega))
theorem mem_depthCongruenceSubgroup_zero {g : UnitaryLift.UG S} : g ∈ DepthCongruenceSubgroup u hw 0 ↔ g ∈ unitaryUnipotentRadical S wt := by
  rw [mem_unipotentRadical_iff, mem_depthCongruenceSubgroup]
  constructor
  · intro h a c hac
    exact sub_eq_zero.1 (h a c (by push_cast; omega))
  · intro h a c hac
    exact sub_eq_zero.2 (h a c (by push_cast at hac; omega))
theorem vanishesBelowDepth_zero_of_mem {g : UnitaryLift.UG S} {k : ℕ} (h : g ∈ DepthCongruenceSubgroup u hw k) : VanishesBelowDepth wt 0 (mat g) := by
  have := (((mem_depthCongruenceSubgroup u hw).1 h).mono (d' := 0) (by omega)).add Red.Dp_one
  simpa using this
theorem conj_mem_depthCongruenceSubgroup {k : ℕ} {w y : UnitaryLift.UG S} (h : w ∈ DepthCongruenceSubgroup u hw 0) (hy : y ∈ DepthCongruenceSubgroup u hw k) : w * y * w⁻¹ ∈ DepthCongruenceSubgroup u hw k := by
  have c : mat w * mat w⁻¹ = 1 := congrArg (fun x : UnitaryLift.UG S => mat x) (mul_inv_cancel w)
  have e : mat (w * y * w⁻¹) - 1 = mat w * (mat y - 1) * mat w⁻¹ := by
    rw [mat_mul, mat_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, c]
  rw [mem_depthCongruenceSubgroup, e]
  have := ((vanishesBelowDepth_zero_of_mem u hw h).mul ((mem_depthCongruenceSubgroup u hw).1 hy)).mul (vanishesBelowDepth_zero_of_mem u hw ((DepthCongruenceSubgroup u hw 0).inv_mem h))
  simpa using this
theorem eq_one_of_mem_depthCongruenceSubgroup {m : ℕ} (hm : ∀ a c, wt a - wt c < m) {k : ℕ} (hk : m ≤ k) {g : UnitaryLift.UG S} (h : g ∈ DepthCongruenceSubgroup u hw k) : g = 1 := by
  have := ((mem_depthCongruenceSubgroup u hw).1 h).eq_zero fun a c => by have := hm a c; omega
  exact Subtype.ext (Units.ext (sub_eq_zero.1 this))
theorem step {m : ℕ} (hm : ∀ a c, wt a - wt c < m) (k : ℕ) : ∃ W : Set (UnitaryLift.UG S), IsCompact W ∧ ∀ g ∈ DepthCongruenceSubgroup u hw k,
    ∃ γ ∈ ΓU S, γ ∈ DepthCongruenceSubgroup u hw k ∧ ∃ w ∈ W, w ∈ DepthCongruenceSubgroup u hw k ∧ (γ * w)⁻¹ * g ∈ DepthCongruenceSubgroup u hw (k + 1) := by
  obtain ⟨C, c1, c3⟩ := LocalHarmonicAnalysis.FlathNumberField.cocompact_field_in_adeles (K := E)
  choose q hq using c3
  have hf : UnitaryCuspidalDecay.Hf (φK E 2⁻¹) := UnitaryCuspidalDecay.hA
  have Qc := continuous_Qp (τ := u.τ) (ι := ι) (φK E 2⁻¹)
  set Qm : Matrix ι ι (AdeleRingProduct E) → Matrix ι ι (AdeleRingProduct E) := HalfSkewProjection (φK E 2⁻¹) u.τ with hQm
  have K0c : IsCompact ((fun R => nilpotentCayleyTransform m (Qm R)) '' {R : Matrix ι ι (AdeleRingProduct E) | ∀ a c, R a c ∈ insert 0 C}) :=
    (LocalHarmonicAnalysis.Red.ent_cpt (c1.insert 0)).image (continuous_nilpotentCayleyTransform.comp Qc)
  set K0 := (fun R => nilpotentCayleyTransform m (Qm R)) '' {R : Matrix ι ι (AdeleRingProduct E) | ∀ a c, R a c ∈ insert 0 C} with hK0
  have hC2 : IsCompact (⋃ a, ⋃ c, (fun M : Matrix ι ι (AdeleRingProduct E) => M a c) '' K0) :=
    isCompact_iUnion fun a => isCompact_iUnion fun c => K0c.image (continuous_id.matrix_elem a c)
  obtain ⟨K, k1, l1⟩ := WhittakerFunctionals.cpt_GL (ι := ι) hC2
  refine ⟨Subtype.val ⁻¹' K, (isClosed_unitaryGroup S).isClosedEmbedding_subtypeVal.isCompact_preimage k1, fun g hg => ?_⟩
  have d1 : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
  set d : ℤ := (k : ℤ) + 1 with hd
  set Z := mat g - 1 with hZdef
  have hZ : VanishesBelowDepth wt d Z := hg
  have key : Z + dl u.τ Z + Z * dl u.τ Z = 0 := by
    have h1 : mat g * mat g⁻¹ = 1 := congrArg (fun x : UnitaryLift.UG S => mat x) (mul_inv_cancel g)
    rw [mat_inv u] at h1
    have e : dl u.τ Z = dl u.τ (mat g) - 1 := by rw [hZdef, UnitaryCuspidalDecay.twistedAdjoint_sub, UnitaryCuspidalDecay.twistedAdjoint_one₂ u.ττ]
    rw [e, hZdef]
    have : ∀ X Y : Matrix ι ι (AdeleRingProduct E), X * Y = 1 → X - 1 + (Y - 1) + (X - 1) * (Y - 1) = 0 := fun X Y h => by
      have : X - 1 + (Y - 1) + (X - 1) * (Y - 1) = X * Y - 1 := by noncomm_ring
      rw [this, h, sub_self]
    exact this _ _ h1
  set Zd := pd wt d Z with hZd
  have sk := pd_skew hw u.ττ d1 hZ key
  let qm : Matrix ι ι E := of fun a c => if wt a - wt c = d then q (Z a c) else 0
  have qd : VanishesBelowDepth wt d qm := fun a c h => by simp [qm, h.ne]
  let R : Matrix ι ι (AdeleRingProduct E) := Zd + qm.map (φK E)
  have hR : ∀ a c, R a c ∈ insert 0 C := fun a c => by
    by_cases h : wt a - wt c = d
    · exact .inr (by simpa [R, hZd, pd, qm, h] using hq (Z a c))
    · exact .inl (by simp [R, hZd, pd, qm, h])
  have qd' : VanishesBelowDepth wt d (qm.map (φK E)) := fun a c h => by
    show φK E (qm a c) = 0
    rw [qd a c h, map_zero]
  have Rd : VanishesBelowDepth wt d R := (depth_pd _).add qd'
  let Y1 : Matrix ι ι E := -HalfSkewProjection 2⁻¹ u.τ qm
  let Y2 := Qm R
  let P := Y1.map (φK E)
  have hP : P = -Qm (qm.map (φK E)) := by
    show (-HalfSkewProjection 2⁻¹ u.τ qm).map (φK E) = _
    rw [show (-HalfSkewProjection 2⁻¹ u.τ qm).map (φK E) = -(HalfSkewProjection 2⁻¹ u.τ qm).map (φK E) from Matrix.ext fun a c => map_neg (φK E) _, halfSkewProjection_map _ φK_star]
  have e0 : (P + Y2) + (P + Y2) = Zd := by
    have : P + Y2 = Qm Zd := by
      simp only [hP, Y2, R, hQm, Qp_map_add]; abel
    rw [this]
    exact Qp_add_self_eq_of_dl_eq_neg hf sk
  have Y1d : VanishesBelowDepth wt d Y1 := (Dp_Qp hw _ qd).neg
  have Y2d : VanishesBelowDepth wt d Y2 := Dp_Qp hw _ Rd
  have Pd : VanishesBelowDepth wt d P := by rw [hP]; exact (Dp_Qp hw _ qd').neg
  have sk2 : dl u.τ Y2 = -Y2 := dl_Qp_eq_neg hf u.ττ _
  have skP : dl u.τ P = -P := by
    rw [hP, UnitaryCuspidalDecay.twistedAdjoint_neg, dl_Qp_eq_neg hf u.ττ, neg_neg]
  have n1 : Y1 ^ m = 0 := pow_eq_zero_of_depth_one (Y1d.mono d1) hm
  have n2 : Y2 ^ m = 0 := pow_eq_zero_of_depth_one (Y2d.mono d1) hm
  have nP : P ^ m = 0 := pow_eq_zero_of_depth_one (Pd.mono d1) hm
  let γ : UnitaryLift.UG S := ⟨caU m P nP, (UnitaryCuspidalDecay.mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).2 (nilpotentCayleyTransform_mul_dl u.ττ nP skP)⟩
  let w : UnitaryLift.UG S := ⟨caU m Y2 n2, (UnitaryCuspidalDecay.mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).2 (nilpotentCayleyTransform_mul_dl u.ττ n2 sk2)⟩
  have gN : γ ∈ DepthCongruenceSubgroup u hw k := depth_nilpotentCayleyTransform_sub_one d1 Pd nP
  have wN : w ∈ DepthCongruenceSubgroup u hw k := depth_nilpotentCayleyTransform_sub_one d1 Y2d n2
  have wK : w.1 ∈ K := l1 _ ((mem_unipotentRadical_iff.1 ((mem_depthCongruenceSubgroup_zero u hw).1 (depthCongruenceSubgroup_antitone u hw (Nat.zero_le k) wN))).det) fun a c =>
    mem_iUnion₂.2 ⟨a, c, _, ⟨R, hR, rfl⟩, rfl⟩
  refine ⟨γ, mem_ΓU.2 ⟨caU m Y1 n1, Units.ext (nilpotentCayleyTransform_map _)⟩, gN, w, wK, wN, ?_⟩
  have xN := (DepthCongruenceSubgroup u hw k).mul_mem gN wN
  have c : mat (γ * w)⁻¹ * mat (γ * w) = 1 := congrArg (fun x : UnitaryLift.UG S => mat x) (inv_mul_cancel (γ * w))
  have e1 : mat ((γ * w)⁻¹ * g) - 1 = mat (γ * w)⁻¹ * (mat g - mat (γ * w)) := by
    rw [mat_mul, Matrix.mul_sub, c]
  have d2 : d + 1 ≤ d + d := by omega
  have main : VanishesBelowDepth wt (d + 1) (mat g - mat (γ * w)) := by
    rw [mat_mul, show mat γ = nilpotentCayleyTransform m P from rfl, show mat w = nilpotentCayleyTransform m Y2 from rfl, sub_mul_eq_linear_remainders _ _ _ Zd P Y2 e0.symm]
    exact (((Dp_pd' hZ).sub ((depth_nilpotentCayleyTransform_sub_linear (by omega) Pd nP).mono d2)).sub ((depth_nilpotentCayleyTransform_sub_linear (by omega) Y2d n2).mono d2)).sub
      (((depth_nilpotentCayleyTransform_sub_one d1 Pd nP).mul (depth_nilpotentCayleyTransform_sub_one d1 Y2d n2)).mono d2)
  rw [mem_depthCongruenceSubgroup, e1]
  have := (vanishesBelowDepth_zero_of_mem u hw ((DepthCongruenceSubgroup u hw k).inv_mem xN)).mul main
  simpa [hd] using this
end UnitaryWhittaker.LatticeUnimodularity
end
end
section
open NumberField Matrix Set Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.LatticeUnimodularity
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S) {wt : ι → ℤ} (hw : ∀ i, wt (u.τ i) = -wt i)
theorem exists_m (wt : ι → ℤ) : ∃ m : ℕ, ∀ a c, wt a - wt c < m := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun p : ι × ι => wt p.1 - wt p.2).bddAbove
  refine ⟨(M + 1).toNat, fun a c => ?_⟩
  have : wt a - wt c ≤ M := hM ⟨(a, c), rfl⟩
  have := Int.self_le_toNat (M + 1)
  omega
theorem exists_compact_mul_mem_depthCongruenceSubgroup {m : ℕ} (hm : ∀ a c, wt a - wt c < m) (j : ℕ) : ∀ k, m ≤ k + j → ∃ C : Set (UnitaryLift.UG S), IsCompact C ∧
    ∀ g ∈ DepthCongruenceSubgroup u hw k, ∃ γ ∈ ΓU S, γ ∈ DepthCongruenceSubgroup u hw k ∧ γ * g ∈ C := by
  induction j with
  | zero =>
    intro k hk
    exact ⟨{1}, isCompact_singleton, fun g hg => ⟨1, one_mem _, one_mem _, by simp [eq_one_of_mem_depthCongruenceSubgroup u hw hm (by omega) hg]⟩⟩
  | succ j ih =>
    intro k hk
    obtain ⟨C, c1, c2⟩ := ih (k + 1) (by omega)
    obtain ⟨W, w1, w2⟩ := step u hw hm k
    refine ⟨C * W * C, (c1.mul w1).mul c1, fun g hg => ?_⟩
    obtain ⟨γ, g1, g2, w, hw1, hw2, hg'⟩ := w2 g hg
    obtain ⟨γ1, a1, a2, a3⟩ := c2 _ hg'
    have hy := conj_mem_depthCongruenceSubgroup u hw (depthCongruenceSubgroup_antitone u hw (Nat.zero_le k) hw2) ((DepthCongruenceSubgroup u hw (k + 1)).inv_mem a2)
    obtain ⟨γ2, b1, b2, b3⟩ := c2 _ hy
    refine ⟨γ2 * γ⁻¹, mul_mem b1 (inv_mem g1), mul_mem (depthCongruenceSubgroup_antitone u hw (Nat.le_succ k) b2) (inv_mem g2), ?_⟩
    refine ⟨_, ⟨_, b3, w, hw1, rfl⟩, _, a3, ?_⟩
    group
include u hw in
theorem radical_cocompact : ∃ C : Set (UnitaryLift.UG S), IsCompact C ∧ ∀ g ∈ unitaryUnipotentRadical S wt, ∃ γ ∈ ΓU S, γ ∈ unitaryUnipotentRadical S wt ∧ γ * g ∈ C := by
  obtain ⟨m, hm⟩ := exists_m wt
  obtain ⟨C, c1, c2⟩ := exists_compact_mul_mem_depthCongruenceSubgroup u hw hm m 0 (by omega)
  refine ⟨C, c1, fun g hg => ?_⟩
  obtain ⟨γ, h1, h2, h3⟩ := c2 g ((mem_depthCongruenceSubgroup_zero u hw).2 hg)
  exact ⟨γ, h1, (mem_depthCongruenceSubgroup_zero u hw).1 h2, h3⟩
end UnitaryWhittaker.LatticeUnimodularity
namespace UnitaryWhittaker
open UnitaryLift SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK)
theorem stUniRed : StUniRed := fun E _ _ _ ι _ _ S u => by
  obtain ⟨C, c1, c2⟩ := LatticeUnimodularity.radical_cocompact u (wt := u.wt) u.neg
  refine ⟨Subtype.val '' (C ∩ (unitaryUnipotentRadical S u.wt : Set (UnitaryLift.UG S))),
    (c1.inter_right (isClosed_unipotentRadical _)).image continuous_subtype_val, ?_, fun n h1 h2 => ?_⟩
  · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    exact mem_unipotentRadical_iff.1 hx
  obtain ⟨γ, g1, g2, g3⟩ := c2 ⟨n, h1⟩ (mem_unipotentRadical_iff.2 h2)
  obtain ⟨ν, e⟩ := mem_ΓU.1 g1
  refine ⟨ν, e ▸ γ.2, e ▸ mem_unipotentRadical_iff.1 g2, ?_⟩
  rw [e]
  exact ⟨_, ⟨g3, mul_mem g2 (mem_unipotentRadical_iff.2 h2)⟩, rfl⟩
end UnitaryWhittaker
end
end
section
open NumberField Matrix Set Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.LatticeUnimodularity
open SymplecticTransfer UnitaryLift
open Red (VanishesBelowDepth)
open UnitaryCuspidalDecay (dl)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eA aT e_add e_zero e_norm)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S) {wt : ι → ℤ} (hw : ∀ i, wt (u.τ i) = -wt i)
theorem discΓ : DiscreteTopology (ΓU S) := disc_of_inter fun _ hK => fin_inter hK
include u hw in
theorem exists_isQ_radU : ∃ ν D, IsQ (ΓU S) (unitaryUnipotentRadical S wt) ν D := by
  have := discΓ (S := S)
  obtain ⟨C, c1, c2⟩ := radical_cocompact u hw
  refine WhittakerFunctionals.exists_quotient_measure_of_cocompact ((isClosed_unipotentRadical wt).isClosedEmbedding_subtypeVal.isCompact_preimage c1) fun x => ?_
  obtain ⟨γ, g1, g2, g3⟩ := c2 x.1 x.2
  exact ⟨⟨γ, g2⟩, g1, g3⟩
include u hw in
theorem rad_right (ν : Measure (unitaryUnipotentRadical S wt)) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  obtain ⟨ν0, D, h1, h2, h3, K, k1, k2⟩ := exists_isQ_radU u hw
  have := h1
  have : Countable ((ΓU S).subgroupOf (unitaryUnipotentRadical S wt)) :=
    Function.Injective.countable (f := fun x : (ΓU S).subgroupOf (unitaryUnipotentRadical S wt) => (⟨x.1.1, x.2⟩ : ΓU S))
      fun a b e => Subtype.ext (Subtype.ext (congrArg (fun y : ΓU S => y.1) e))
  have r := right_of_fd _ ν0 h2 (by rw [h3]; simp)
  exact SymplecticTransfer.right_of_mod ν fun g => (SymplecticTransfer.mod_eq_one_iff ν0 g).2 (map_mul_right_eq_self ν0 g)
theorem dl_diagonal {A : Type} [CommRing A] [StarRing A] {τ : ι → ι} (hτ : ∀ i, τ (τ i) = i) (f : ι → A) :
    dl τ (diagonal f) = diagonal fun i => star (f (τ i)) := by
  ext a b
  show star (diagonal f (τ b) (τ a)) = _
  by_cases h : a = b
  · subst h; simp
  · have : τ b ≠ τ a := fun e => h (by have := congrArg τ e; rw [hτ, hτ] at this; exact this.symm)
    simp [diagonal_apply_ne _ this, diagonal_apply_ne _ h]
def dgU (f : ι → AdeleRingProduct E) (hf : ∀ i, f i * star (f (u.τ i)) = 1) : UnitaryLift.UG S :=
  ⟨⟨diagonal f, diagonal fun i => star (f (u.τ i)), by rw [diagonal_mul_diagonal]; simp [hf],
    by rw [diagonal_mul_diagonal]; simp [mul_comm, hf]⟩, (UnitaryCuspidalDecay.mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).2 (by
      show diagonal f * dl u.τ (diagonal f) = 1
      rw [dl_diagonal u.ττ, diagonal_mul_diagonal]; simp [hf])⟩
theorem mat_dgU (f : ι → AdeleRingProduct E) (hf) : mat (dgU u f hf) = diagonal f := rfl
theorem mat_dgU_inv (f : ι → AdeleRingProduct E) (hf) : mat (dgU u f hf)⁻¹ = diagonal fun i => star (f (u.τ i)) := rfl
theorem mul_diag {A : Type} [CommRing A] (hi : Function.Injective wt) {M N : Matrix ι ι A} (hM : VanishesBelowDepth wt 0 M) (hN : VanishesBelowDepth wt 0 N) (i : ι) :
    (M * N) i i = M i i * N i i := by
  rw [mul_apply, Finset.sum_eq_single i _ (by simp)]
  intro b _ hb
  rcases lt_trichotomy (wt b) (wt i) with h | h | h
  · rw [hN b i (by omega), mul_zero]
  · exact absurd (hi h) hb
  · rw [hM i b (by omega), zero_mul]
theorem up_dp {g : UnitaryLift.UG S} (h : Up u.wt g) : VanishesBelowDepth u.wt 0 (mat g) := fun a c hac => h a c (by omega)
theorem hf_up {g : UnitaryLift.UG S} (h : Up u.wt g) (i : ι) : mat g i i * star (mat g (u.τ i) (u.τ i)) = 1 := by
  have e : mat g * dl u.τ (mat g) = 1 := (UnitaryCuspidalDecay.mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).1 g.2
  have := congrFun (congrFun e i) i
  rw [mul_diag u.inj (up_dp u h) (depth_dl u.neg (up_dp u h)), one_apply_eq] at this
  exact this
def dgB (g : UnitaryLift.UG S) (h : Up u.wt g) : UnitaryLift.UG S := dgU u (fun i => mat g i i) (hf_up u h)
theorem mul_dgB_inv_mem_radU (g : UnitaryLift.UG S) (h : Up u.wt g) : g * (dgB u g h)⁻¹ ∈ unitaryUnipotentRadical S u.wt := by
  refine mem_unipotentRadical_iff.2 fun a b hab => ?_
  rw [mat_mul, dgB, mat_dgU_inv, mul_diagonal]
  by_cases e : a = b
  · subst e; rw [one_apply_eq]; exact hf_up u h a
  · have : u.wt a < u.wt b := lt_of_le_of_ne hab fun e' => e (u.inj e')
    rw [h a b this, zero_mul, one_apply_ne e]
theorem star_eA_eq (x : ℝ) : star (eA x : AdeleRingProduct E) = eA x := by
  refine Prod.ext (Prod.ext (funext fun w => (Red.empty_case w).elim) (funext fun w => ?_)) (star_one (AutomorphicRepresentationsGL.FiniteAdeles₄ E))
  exact Complex.conj_ofReal (Real.exp x)
theorem t_anti {a : UnitaryLift.UG S} {t : ι → ℝ} (h : a.1.val = Matrix.diagonal fun i => eA (t i)) (i : ι) : t (u.τ i) = -t i := by
  have e : a.1.val * dl u.τ a.1.val = 1 := (UnitaryCuspidalDecay.mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).1 a.2
  rw [h, dl_diagonal u.ττ, diagonal_mul_diagonal] at e
  have k := congrFun (congrFun e i) i
  simp only [diagonal_apply_eq, one_apply_eq, star_eA_eq, ← e_add] at k
  have n := e_norm (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (t i + t (u.τ i)) 1
  rw [mul_one, k] at n
  have n1 : ‖(1 : AdeleRingProduct E).1‖ = 1 := norm_one (α := ArchimedeanCompletionProduct E)
  rw [n1, mul_one] at n
  have := Real.exp_eq_one_iff _ |>.1 n.symm
  linarith
end UnitaryWhittaker.LatticeUnimodularity
end
end
section
open NumberField Matrix Set Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.LatticeUnimodularity
open SymplecticTransfer UnitaryLift
open Red (VanishesBelowDepth)
open UnitaryCuspidalDecay (dl)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eA aT e_add e_zero adK rl lm rl_apply₂ rad_rl isDiag_rl_diagonal continuous_rl ρL ρL_eq χ_e χ_cont aT_add aT_cont)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S)
def sk (τ : ι → ι) (t : ι → ℝ) : ι → ℝ := fun i => t i - t (τ i)
theorem aT_val (t : ι → ℝ) : (aT t : GL ι (AdeleRingProduct E)).val = Matrix.diagonal fun i => eA (t i) := rfl
theorem aT_mem (t : ι → ℝ) : (aT (sk u.τ t) : GL ι (AdeleRingProduct E)) ∈ UnitaryLift.UG S := (UnitaryCuspidalDecay.mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).2 (by
  rw [aT_val, dl_diagonal u.ττ, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  rw [star_eA_eq, ← e_add]
  simp only [sk, u.ττ]
  rw [show t i - t (u.τ i) + (t (u.τ i) - t i) = 0 by ring, e_zero])
def SplitTorusElement₂ (t : ι → ℝ) : UnitaryLift.UG S := ⟨aT (sk u.τ t), aT_mem u t⟩
theorem AT_add (s t : ι → ℝ) : SplitTorusElement₂ u (s + t) = SplitTorusElement₂ u s * SplitTorusElement₂ u t := Subtype.ext (by
  show aT (sk u.τ (s + t)) = aT (sk u.τ s) * aT (sk u.τ t)
  rw [← aT_add]; congr 1; funext i; simp only [sk, Pi.add_apply]; ring)
theorem continuous_AT : Continuous (SplitTorusElement₂ u) :=
  Continuous.subtype_mk (aT_cont.comp (continuous_pi fun i => (continuous_apply i).sub (continuous_apply _))) _
variable (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ)
def ρU : UnitaryLift.UG S →* Matrix (ι × Fin 2) (ι × Fin 2) ℝ := ρL (adK χ) (UnitaryLift.UG S).subtype
theorem ρU_eq (g : UnitaryLift.UG S) : ρU χ g = rl ((mat g).map (adK χ).χ') := rfl
theorem ρU_cont : Continuous (ρU (S := S) χ) :=
  continuous_rl.comp ((Units.continuous_val.comp continuous_subtype_val).matrix_map χ_cont)
theorem ρU_rad {wt : ι → ℤ} {g : UnitaryLift.UG S} (h : Rad wt (mat g)) : Rad (fun a : ι × Fin 2 => wt a.1) (ρU χ g) := by
  rw [ρU_eq]; exact rad_rl (Rad.map h _)
theorem ad_map (t : ι → ℝ) : (aT t : GL ι (AdeleRingProduct E)).val.map (adK χ).χ' = Matrix.diagonal fun i => (Real.exp (t i) : ℂ) := by
  rw [aT_val, diagonal_map (map_zero _)]
  congr 1; funext i
  exact χ_e (D := adK χ) (t i)
theorem isDiag_rep_AT (t : ι → ℝ) : (ρU χ (SplitTorusElement₂ u t)).IsDiag := by
  rw [ρU_eq, show mat (SplitTorusElement₂ u t) = (aT (sk u.τ t) : GL ι (AdeleRingProduct E)).val from rfl, ad_map]
  exact isDiag_rl_diagonal fun i => Real.exp (sk u.τ t i)
theorem exists_i : ∃ x : ArchimedeanCompletionProduct E, star x = -x ∧ χ x = Complex.I := by
  let x0 : ArchimedeanCompletionProduct E := (0, fun _ => Complex.I)
  have hs : star x0 = -x0 := Prod.ext (funext fun w => (Red.empty_case w).elim) (funext fun w => Complex.conj_I)
  have h2 : x0 * x0 = -1 := Prod.ext (funext fun w => (Red.empty_case w).elim) (funext fun w => Complex.I_mul_I)
  have h3 : χ x0 * χ x0 = -1 := by rw [← map_mul, h2, map_neg, map_one]
  have h4 : (χ x0 - Complex.I) * (χ x0 + Complex.I) = 0 := by linear_combination h3 - Complex.I_mul_I
  rcases mul_eq_zero.1 h4 with h | h
  · exact ⟨x0, hs, sub_eq_zero.1 h⟩
  · exact ⟨-x0, by rw [star_neg, hs], by rw [map_neg, eq_neg_of_add_eq_zero_left h, neg_neg]⟩
theorem permutedStarMatrix_single {A : Type} [CommRing A] [StarRing A] {τ : ι → ι} (hτ : ∀ i, τ (τ i) = i) {a b : ι} (e : τ a = b) (z : A) :
    dl τ (single a b z) = single a b (star z) := by
  ext c d
  show star (single a b z (τ d) (τ c)) = _
  have i : (a = τ d ∧ b = τ c) ↔ (a = c ∧ b = d) := by
    have i1 : a = τ d ↔ b = d := ⟨fun h => by rw [← e, h, hτ], fun h => by rw [← h, ← e, hτ]⟩
    have i2 : b = τ c ↔ a = c := ⟨fun h => by rw [← hτ a, e, h, hτ], fun h => by rw [← h, e]⟩
    rw [i1, i2, and_comm]
  simp only [single_apply, i]
  split_ifs <;> simp
variable {a b : ι} (hb : u.τ a = b) (hab : a ≠ b) {x : ArchimedeanCompletionProduct E} (hx : star x = -x)
def qS (x : ArchimedeanCompletionProduct E) (s : ℝ) : AdeleRingProduct E := (s • x, 0)
include hx in
theorem star_qS_eq_neg (s : ℝ) : star (qS x s) = -qS x s := Prod.ext (by
  show star (s • x) = -(s • x)
  rw [star_smul, star_trivial, hx, smul_neg]) (by simp [qS])
theorem continuous_qS : Continuous (qS (E := E) x) := by unfold qS; fun_prop
def adelicTransvection₃ (a b : ι) (hab : a ≠ b) (z : AdeleRingProduct E) : GL ι (AdeleRingProduct E) := ⟨transvection a b z, transvection a b (-z),
  by rw [transvection_mul_transvection_same _ _ hab]; simp, by rw [transvection_mul_transvection_same _ _ hab]; simp⟩
include hb hx in
theorem xT_qS_mem_UG (s : ℝ) : adelicTransvection₃ a b hab (qS x s) ∈ UnitaryLift.UG S := (UnitaryCuspidalDecay.mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).2 (by
  show transvection a b (qS x s) * dl u.τ (transvection a b (qS x s)) = 1
  rw [show dl u.τ (transvection a b (qS x s)) = transvection a b (-qS x s) by
    simp only [transvection, UnitaryCuspidalDecay.twistedAdjoint_add, UnitaryCuspidalDecay.twistedAdjoint_one₂ u.ττ, permutedStarMatrix_single u.ττ hb, star_qS_eq_neg hx],
    transvection_mul_transvection_same _ _ hab]
  simp)
def xU (s : ℝ) : UnitaryLift.UG S := ⟨adelicTransvection₃ a b hab (qS x s), xT_qS_mem_UG u hb hab hx s⟩
theorem continuous_xU₂ : Continuous (xU u hb hab hx) := by
  have tc : Continuous fun s : AdeleRingProduct E => transvection a b s := continuous_matrix fun i j => by
    simp only [transvection, Matrix.add_apply, single, of_apply]; split_ifs <;> fun_prop
  have xc : Continuous fun s => adelicTransvection₃ a b hab (qS x s) := Units.continuous_iff.2 ⟨tc.comp continuous_qS, tc.comp continuous_qS.neg⟩
  exact Continuous.subtype_mk xc _
theorem rho_xU_eq_transvection (hχ : χ x = Complex.I) (s : ℝ) : ρU χ (xU u hb hab hx s) = rl (transvection a b (s * Complex.I)) := by
  rw [ρU_eq]
  congr 1
  ext i j
  have : (adK χ).χ' (qS x s) = s * Complex.I := by
    show χ (s • x) = _
    rw [map_smul, hχ]; simp
  simp only [xU, adelicTransvection₃, mat, transvection, Matrix.map_apply, Matrix.add_apply, map_add, single, of_apply, one_apply,
    apply_ite (adK χ).χ', map_one, map_zero, this]
theorem Rad_rho_xU {wt : ι → ℤ} (hw : wt b < wt a) (hχ : χ x = Complex.I) (s : ℝ) :
    Rad (fun a : ι × Fin 2 => wt a.1) (ρU χ (xU u hb hab hx s)) := by
  rw [rho_xU_eq_transvection u χ hb hab hx hχ]
  refine rad_rl fun i j h => ?_
  rw [transvection, Matrix.add_apply, single_apply_of_ne, add_zero]
  rintro ⟨rfl, rfl⟩
  omega
theorem rho_xU_mul_entry {wt : ι → ℤ} (hχ : χ x = Complex.I) (s : ℝ) (M : Matrix (ι × Fin 2) (ι × Fin 2) ℝ)
    (h : Rad (fun a : ι × Fin 2 => wt a.1) M) : (ρU χ (xU u hb hab hx s) * M) (a, 1) (b, 0) = s + M (a, 1) (b, 0) := by
  rw [rho_xU_eq_transvection u χ hb hab hx hχ, mul_apply, Fintype.sum_prod_type, Finset.sum_eq_add a b hab _ (by simp) (by simp)]
  · have h1 := h (b, 0) (b, 0) le_rfl
    have h2 := h (b, 1) (b, 0) le_rfl
    simp [rl_apply₂, transvection, lm, hab, hab.symm, h1, h2, add_comm, Fin.sum_univ_two, one_apply]
  · intro c _ hc
    simp [rl_apply₂, transvection, hc.1.symm, hc.2.symm, Fin.sum_univ_two, lm]
end UnitaryWhittaker.LatticeUnimodularity
end
end
section
open NumberField Matrix Set Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.LatticeUnimodularity
open SymplecticTransfer UnitaryLift
open Red (VanishesBelowDepth)
open UnitaryCuspidalDecay (dl)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eA aT e_add e_zero adK rl lm rl_apply₂ rad_rl isDiag_rl_diagonal continuous_rl rl_conjTranspose ρL ρL_eq χ_e χ_cont aT_add aT_cont aT_conj)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S) (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ)
theorem y_diag (hχ : ∀ k ∈ AdelicMaximalCompact₂ E ι, k.val.map (adK χ).χ' * (k.val.map (adK χ).χ')ᴴ = 1) {g : UnitaryLift.UG S} (h : Up u.wt g)
    {k : UnitaryLift.UG S} (hk : k ∈ UnitaryAdelicMaximalCompact S) : (ρU χ (dgB u g h * k) * (ρU χ (dgB u g h * k))ᵀ).IsDiag := by
  rw [ρU_eq, ← rl_conjTranspose, ← map_mul]
  have e : (mat (dgB u g h * k)).map (adK χ).χ' = Matrix.diagonal (fun i => (adK χ).χ' (mat g i i)) * (mat k).map (adK χ).χ' := by
    rw [mat_mul, Matrix.map_mul, dgB, mat_dgU, diagonal_map (map_zero _)]
  rw [e, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((mat k).map _), hχ k.1 (mem_unitaryAdelicMaximalCompact_iff.1 hk), Matrix.one_mul,
    diagonal_conjTranspose, diagonal_mul_diagonal]
  refine (congrArg (fun f => (rl (Matrix.diagonal f)).IsDiag) (funext fun i => ?_)).mpr
    (isDiag_rl_diagonal fun i => Complex.normSq ((adK χ).χ' (mat g i i)))
  simp only [Pi.star_apply, RCLike.star_def]
  rw [Complex.mul_conj]
theorem vol_n0 (hn : u.n = 0) {Ω : Set (UnitaryLift.UG S)} (hΩ : IsCompact Ω) (hKU : IsCompact (UnitaryAdelicMaximalCompact S : Set (UnitaryLift.UG S))) {c : ℝ}
    (cov : ∀ g, ∃ γ ∈ ΓU S, ∃ t, u.Sieg Ω c (γ * g) t) {μ : Measure (UnitaryLift.UG S)} [μ.IsHaarMeasure] {D : Set (UnitaryLift.UG S)}
    (hD : IsFundamentalDomain (ΓU S) D μ) : μ D < ⊤ := by
  refine (LocalHarmonicAnalysis.Red.fd_le μ hD (S := Ω * (UnitaryAdelicMaximalCompact S : Set (UnitaryLift.UG S))) fun g => ?_).trans_lt (hΩ.mul hKU).measure_lt_top
  obtain ⟨γ, hγ, t, ω, hω, a, k, hk, e, ha, -⟩ := cov g
  have w0 : ∀ i, u.wt i = 0 := fun i => by
    have := u.bd i
    rw [hn] at this
    simpa using this
  have τi : ∀ i, u.τ i = i := fun i => u.inj (by rw [u.neg, w0]; simp)
  have t0 : ∀ i, t i = 0 := fun i => by
    have := t_anti u ha i
    rw [τi] at this
    linarith
  have a1 : a = 1 := Subtype.ext (Units.ext (by
    rw [ha]
    simp only [t0, e_zero]
    exact diagonal_one))
  exact ⟨γ, hγ, ω, hω, k, hk, by rw [e, a1, mul_one]⟩
theorem ent_conj {t : ι → ℝ} {a' : UnitaryLift.UG S} (a1 : a'.1 = aT t) (w : UnitaryLift.UG S) (i j : ι) :
    mat (a'⁻¹ * w * a') i j = eA (t j - t i) * mat w i j := by
  have := aT_conj t w.1 i j
  rw [← a1] at this
  exact this
theorem rad_conj {wt : ι → ℤ} {t : ι → ℝ} {a' : UnitaryLift.UG S} (a1 : a'.1 = aT t) {w : UnitaryLift.UG S} (r0 : Rad wt (mat w)) :
    Rad wt (mat (a'⁻¹ * w * a')) := fun i j h => by
  rw [ent_conj a1, r0 i j h, one_apply]
  split_ifs with o
  · simp [o, e_zero]
  · simp
theorem mem_box {x c : ℝ} (h : x ≤ c) : (eA x : AdeleRingProduct E) ∈ (adK χ).box (Real.exp c) := by
  refine ⟨?_, one_mem _⟩
  have n := LocalHarmonicAnalysis.FlathNumberField.e_norm (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) x 1
  have n1 : ‖(1 : AdeleRingProduct E).1‖ = 1 := norm_one (α := ArchimedeanCompletionProduct E)
  rw [mul_one, n1, mul_one] at n
  rw [n]
  exact Real.exp_le_exp.2 h
theorem rho_bd {v : UnitaryLift.UG S} {a b : ι} {x : ℝ} {z : AdeleRingProduct E} (h : mat v a b = eA x * z) :
    |ρU χ v (a, 1) (b, 0)| ≤ Real.exp x * ‖(adK χ).χ' z‖ := by
  have b2 : ρU χ v (a, 1) (b, 0) = (((Real.exp x : ℝ) : ℂ) * (adK χ).χ' z).im := by
    rw [ρU_eq, rl_apply₂]
    show lm ((adK χ).χ' (mat v a b)) 1 0 = _
    rw [h, map_mul, χ_e]
    simp [lm]
  rw [b2]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
theorem real_bd {t : ι → ℝ} {x c : ℝ} (hN : (0 : ℝ) < Fintype.card ι) (c2 : ∀ i, |t i| ≤ x + c) :
    4 / (Fintype.card ι : ℝ) * ∑ i, |t i / 2| ≤ 2 * (x + c) := by
  have p := Finset.sum_le_card_nsmul Finset.univ (fun i => |t i|) _ fun i _ => c2 i
  rw [Finset.card_univ, nsmul_eq_mul] at p
  have sm : ∑ i, |t i / 2| = (∑ i, |t i|) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [abs_div]; simp
  rw [sm, div_mul_eq_mul_div, div_le_iff₀ hN]
  nlinarith
theorem split_cpt {Ω : Set (UnitaryLift.UG S)} (hΩ : IsCompact Ω) (hU : ∀ ω ∈ Ω, Up u.wt ω) : ∃ D0 Q0 : Set (UnitaryLift.UG S), IsCompact D0 ∧
    IsCompact Q0 ∧ (∀ ω, ∀ h : ω ∈ Ω, dgB u ω (hU ω h) ∈ D0 ∧ ω * (dgB u ω (hU ω h))⁻¹ ∈ Q0) ∧
    ∀ d ∈ D0, ∃ g, ∃ h : Up u.wt g, d = dgB u g h := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.1 hΩ
  have dgc : Continuous fun y : Ω => dgB u y.1 (hU y.1 y.2) := continuous_unitaryGroup_of_continuous_mat u.S_sq (by
    show Continuous fun y : Ω => Matrix.diagonal fun i => mat y.1 i i
    exact Continuous.matrix_diagonal (continuous_pi fun i => (mat_cont.comp continuous_subtype_val).matrix_elem i i))
  have v0c : Continuous fun y : Ω => y.1 * (dgB u y.1 (hU y.1 y.2))⁻¹ := continuous_subtype_val.mul dgc.inv
  refine ⟨_, _, isCompact_range dgc, isCompact_range v0c, fun ω h => ⟨⟨⟨ω, h⟩, rfl⟩, ⟨⟨ω, h⟩, rfl⟩⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨_, _, rfl⟩
theorem diagonal_mul_dgB_comm {t : ι → ℝ} {a' : UnitaryLift.UG S} (ha' : a'.1.val = Matrix.diagonal fun i => eA (t i)) (g : UnitaryLift.UG S) (h : Up u.wt g) :
    a' * dgB u g h = dgB u g h * a' := Subtype.ext (Units.ext (by
  show a'.1.val * Matrix.diagonal _ = Matrix.diagonal _ * a'.1.val
  rw [ha', diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _))
theorem sieg_form {Ω : Set (UnitaryLift.UG S)} (hU : ∀ ω ∈ Ω, Up u.wt ω) {D0 Q0 : Set (UnitaryLift.UG S)}
    (h0 : ∀ ω, ∀ h : ω ∈ Ω, dgB u ω (hU ω h) ∈ D0 ∧ ω * (dgB u ω (hU ω h))⁻¹ ∈ Q0)
    {c : ℝ} {g : UnitaryLift.UG S} {t : ι → ℝ} (hg : u.Sieg Ω c g t) : ∃ w ∈ Q0, w ∈ unitaryUnipotentRadical S u.wt ∧ ∃ a' : UnitaryLift.UG S, a'.1 = aT t ∧
      SplitTorusElement₂ u (fun i => t i / 2) = a' ∧ (∀ i, t (u.τ i) = -t i) ∧ (∀ i j, u.wt j < u.wt i → t j - t i ≤ c) ∧
      ∃ y ∈ D0 * (UnitaryAdelicMaximalCompact S : Set (UnitaryLift.UG S)), g = a' * (a'⁻¹ * w * a') * y := by
  obtain ⟨ω, hω, a', k, hk, e, ha', cone⟩ := hg
  have anti := t_anti u ha'
  have sf : sk u.τ (fun i => t i / 2) = t := funext fun i => by simp only [sk, anti]; ring
  have a1 : a'.1 = aT t := Units.ext ha'
  obtain ⟨d1, d2⟩ := h0 ω hω
  refine ⟨_, d2, mul_dgB_inv_mem_radU u ω (hU ω hω), a', a1, Subtype.ext (by
    show aT (sk u.τ fun i => t i / 2) = a'.1
    rw [sf, a1]), anti, cone, _, ⟨_, d1, k, hk, rfl⟩, ?_⟩
  have hcom := diagonal_mul_dgB_comm u ha' ω (hU ω hω)
  generalize dgB u ω (hU ω hω) = d at hcom
  rw [e]
  calc ω * a' * k = (ω * d⁻¹) * (d * a') * k := by group
    _ = (ω * d⁻¹) * (a' * d) * k := by rw [hcom]
    _ = _ := by group
end UnitaryWhittaker.LatticeUnimodularity
end
end
section
open NumberField Matrix Set Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.LatticeUnimodularity
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ eA aT adK χ_cont)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S) (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ)
theorem vol_data (hχ : ∀ k ∈ AdelicMaximalCompact₂ E ι, k.val.map (adK χ).χ' * (k.val.map (adK χ).χ')ᴴ = 1) {a : ι} (ha : u.wt a = u.n)
    {Ω : Set (UnitaryLift.UG S)} (hΩ : IsCompact Ω) (hKU : IsCompact (UnitaryAdelicMaximalCompact S : Set (UnitaryLift.UG S))) (hU : ∀ ω ∈ Ω, Up u.wt ω) {c0 : ℝ}
    (cov : ∀ g, ∃ γ ∈ ΓU S, ∃ t, u.Sieg Ω c0 (γ * g) t) : ∃ (Q Y : Set (UnitaryLift.UG S)) (C : ℝ), IsCompact Q ∧ IsCompact Y ∧
      (∀ v ∈ Q, Rad u.wt (mat v)) ∧ (∀ y ∈ Y, (ρU χ y * (ρU χ y)ᵀ).IsDiag) ∧ ∀ g, ∃ γ ∈ ΓU S, ∃ f, ∃ v ∈ Q, ∃ y ∈ Y,
        γ * g = SplitTorusElement₂ u f * v * y ∧ |ρU χ v (a, 1) (u.τ a, 0)| ≤ C * Real.exp (-(4 / (Fintype.card ι : ℝ)) * ∑ i, |f i|) := by
  obtain ⟨D0, Q0, d1, q1, h0, h1⟩ := split_cpt u hΩ hU
  have hCe : IsCompact (⋃ i, ⋃ j, (fun g : UnitaryLift.UG S => mat g i j) '' Q0) :=
    isCompact_iUnion fun i => isCompact_iUnion fun j => q1.image (mat_cont.matrix_elem i j)
  obtain ⟨c, c00, cc⟩ : ∃ c : ℝ, 0 ≤ c ∧ c0 ≤ c := ⟨|c0|, abs_nonneg _, le_abs_self _⟩
  obtain ⟨K, k1, l1⟩ := WhittakerFunctionals.cpt_GL (ι := ι) ((((adK χ).box_cpt (Real.exp c)).mul hCe).insert 0)
  have cχ : Continuous fun g : UnitaryLift.UG S => ‖(adK χ).χ' (mat g a (u.τ a))‖ :=
    ((χ_cont (D := adK χ)).comp (mat_cont.matrix_elem a (u.τ a))).norm
  obtain ⟨B', hB'⟩ := q1.bddAbove_image cχ.continuousOn
  have hN : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  refine ⟨Subtype.val ⁻¹' (K ∩ (unipotentRadicalGL u.wt (AdeleRingProduct E) : Set (GL ι (AdeleRingProduct E)))), D0 * (UnitaryAdelicMaximalCompact S : Set (UnitaryLift.UG S)),
    |B'| * Real.exp (2 * c), (isClosed_unitaryGroup S).isClosedEmbedding_subtypeVal.isCompact_preimage (k1.inter_right (isClosed_unipotentRadicalGL _)),
    d1.mul hKU, fun v hv => mem_unipotentRadicalGL.1 hv.2, ?_, fun g => ?_⟩
  · rintro _ ⟨d, hd, k, hk, rfl⟩
    obtain ⟨g, h, rfl⟩ := h1 d hd
    exact y_diag u χ hχ h hk
  obtain ⟨γ, hγ, t, hs⟩ := cov g
  obtain ⟨w, w1, w2, a', a1, Af, anti, cone, y, hy, e⟩ := sieg_form u hU h0 hs
  have rv := rad_conj a1 (mem_unipotentRadical_iff.1 w2)
  refine ⟨γ, hγ, _, a'⁻¹ * w * a', ⟨l1 _ rv.det fun i j => ?_, mem_unipotentRadicalGL.2 rv⟩, y, hy, by rw [Af]; exact e, ?_⟩
  · by_cases h : t j - t i ≤ c
    · show mat (a'⁻¹ * w * a') i j ∈ _
      rw [ent_conj a1]
      exact .inr ⟨_, mem_box χ h, _, mem_iUnion₂.2 ⟨i, j, w, w1, rfl⟩, rfl⟩
    · have n1 : ¬ u.wt j < u.wt i := fun o => h ((cone i j o).trans cc)
      have n2 : i ≠ j := fun o => h (by rw [o, sub_self]; exact c00)
      left
      have := rv i j (not_lt.1 n1)
      rw [one_apply_ne n2] at this
      exact this
  have c1 : ∀ i, t i ≤ t a + c := fun i => by
    by_cases o : i = a
    · rw [o]; linarith
    · have : u.wt i < u.wt a := lt_of_le_of_ne (by have := (abs_le.1 (u.bd i)).2; omega) fun e => o (u.inj e)
      linarith [cone a i this]
  have c2 : ∀ i, |t i| ≤ t a + c := fun i => abs_le.2 ⟨by linarith [c1 (u.τ i), anti i], c1 i⟩
  have k2 := real_bd hN c2
  have b1 : ‖(adK χ).χ' (mat w a (u.τ a))‖ ≤ |B'| := (hB' ⟨w, w1, rfl⟩).trans (le_abs_self _)
  refine (rho_bd χ (ent_conj a1 w a (u.τ a))).trans ?_
  rw [mul_assoc, ← Real.exp_add, mul_comm]
  refine mul_le_mul b1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
  rw [anti a, neg_mul]
  linarith
theorem vol (hS : StSieg u) {μ : Measure (UnitaryLift.UG S)} [μ.IsHaarMeasure] {D : Set (UnitaryLift.UG S)}
    (hD : IsFundamentalDomain (ΓU S) D μ) : μ D < ⊤ := by
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := ι)
  obtain ⟨Ω, c0, ⟨hΩ, hU⟩, cov⟩ := hS
  have hKU : IsCompact (UnitaryAdelicMaximalCompact S : Set (UnitaryLift.UG S)) :=
    (isClosed_unitaryGroup S).isClosedEmbedding_subtypeVal.isCompact_preimage (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ)
  rcases Nat.eq_zero_or_pos u.n with n0 | n1
  · exact vol_n0 u n0 hΩ hKU cov hD
  obtain ⟨a, ha⟩ := u.rng u.n (by omega) (by simp)
  have hb : u.wt (u.τ a) = -u.n := by rw [u.neg, ha]
  have hwab : u.wt (u.τ a) < u.wt a := by omega
  have hab : a ≠ u.τ a := fun e => by rw [← e] at hwab; exact lt_irrefl _ hwab
  obtain ⟨x, hx, hxχ⟩ := exists_i χ
  obtain ⟨Q, Y, C, q1, y1, q2, y2, h⟩ := vol_data u χ hχ ha hΩ hKU hU cov
  have hN : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨a⟩
    exact_mod_cast Fintype.card_pos
  exact LocalHarmonicAnalysis.Red.vol_fin μ (ρ := ρU χ) (wt := fun p : ι × Fin 2 => u.wt p.1) (ρU_cont χ) q1 y1
    (fun v hv => ρU_rad χ (q2 v hv)) y2 (continuous_xU₂ u rfl hab hx)
    (fun s => Rad_rho_xU u χ rfl hab hx hwab hxχ s) (a := (a, 1)) (b := (u.τ a, 0))
    (fun s M h => rho_xU_mul_entry u χ rfl hab hx hxχ s M h) (continuous_AT u) (AT_add u) (isDiag_rep_AT u χ) hD
    (C := C) (k := 4 / Fintype.card ι) (by positivity) h
end UnitaryWhittaker.LatticeUnimodularity
end
end
section
open NumberField Matrix MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
theorem stMeas {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι (AdeleRingProduct E)} (u : UnitaryBorelDatum S) (hS : StSieg u) : StMeas u := by
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have dΓ := LatticeUnimodularity.discΓ (S := S)
  refine ⟨fun g => LatticeUnimodularity.ht_inv u g, inferInstance, fun K hK => LatticeUnimodularity.fin_inter hK, fun μ hμ => ?_, fun wt h1 _ =>
    ⟨LatticeUnimodularity.exists_isQ_radU u h1, fun ν hν => LatticeUnimodularity.rad_right u h1 ν⟩⟩
  obtain ⟨D, -, hD⟩ := LocalHarmonicAnalysis.exists_fd (ΓU S)
  exact ⟨LatticeUnimodularity.right_of_fd (ΓU S) μ (hD μ) (LatticeUnimodularity.vol u hS (hD μ)).ne, ⟨D, hD μ⟩, fun D' h => LatticeUnimodularity.vol u hS h⟩
theorem tMeas : UnitarySiegelSetAll → UnitaryMeasureAll := fun h E _ _ _ ι _ _ S u hE => stMeas u (h E ι S u hE)
end UnitaryWhittaker
end
end
