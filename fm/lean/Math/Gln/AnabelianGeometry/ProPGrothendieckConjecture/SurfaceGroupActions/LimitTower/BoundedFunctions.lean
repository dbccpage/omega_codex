import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TranslateSpan
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.FrameOverSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Limits

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open MvPolynomial ProPGrothendieck.SurfaceActionLimitTower.A Classical
open scoped Matrix

section
variable {K σ X : Type} [Field K]
theorem nrm_grid [CharZero K] [Finite σ] (f : MvPolynomial σ K) (T : ℕ) (hT : f.totalDegree ≤ T)
    (h : ∀ μ : σ → Fin (T + 1), eval (fun i => ((μ i : ℕ) : K)) f = 0) : f = 0 := by
  apply eq_zero_of_eval_zero_at_prod_finset _ fun _ => (Finset.range (T + 1)).image (Nat.cast : ℕ → K)
  · intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree _ _).trans hT
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_range] at hy
    choose n hn hn2 using hy
    have e2 : (fun i => ((n i : ℕ) : K)) = y := funext hn2
    exact e2 ▸ h fun i => ⟨n i, hn i⟩

theorem exists_grid_interpolation_isHomogeneous (K σ : Type) [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] (R T : ℕ) (hT : R ≤ T) :
    ∃ l : (σ → Fin (T + 1)) → MvPolynomial σ K, ∀ p : MvPolynomial σ K, p.IsHomogeneous R →
      p = ∑ γ, eval (fun i => ((γ i : ℕ) : K)) p • l γ := by
  let φ : homogeneousSubmodule σ K R →ₗ[K] ((σ → Fin (T + 1)) → K) :=
    LinearMap.pi fun γ => (aeval (fun i => ((γ i : ℕ) : K))).toLinearMap ∘ₗ (homogeneousSubmodule σ K R).subtype
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr fun p hp =>
    Subtype.ext (nrm_grid _ T ((IsHomogeneous.totalDegree_le p.2).trans hT) fun μ => congrFun hp μ))
  refine ⟨fun γ => ψ (Pi.single γ 1), fun p hp => ?_⟩
  have := LinearMap.congr_fun hψ ⟨p, hp⟩
  rw [LinearMap.comp_apply, pi_eq_sum_univ' (φ _)] at this
  simp only [map_sum, map_smul] at this
  have := congrArg Subtype.val this
  rw [Submodule.coe_sum] at this
  exact this.symm

theorem nrm_sub (S : Subalgebra K (X → K)) (L : X → σ → K) (hL : ∀ s, (fun x => L x s) ∈ S) (p : MvPolynomial σ K) :
    (fun x => eval (L x) p) ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact S.algebraMap_mem a
  | add p q h1 h2 => simp only [map_add]; exact S.add_mem h1 h2
  | mul_X p i h1 => simp only [map_mul, eval_X]; exact S.mul_mem h1 (hL i)

theorem nrm_mv {m : Type} [Fintype m] (S : Subalgebra K (X → K)) (d : X → Matrix m m K) (hd : ∀ i j, (fun x => d x i j) ∈ S)
    (v : X → m → K) (hv : ∀ j, (fun x => v x j) ∈ S) (i : m) : (fun x => (d x *ᵥ v x) i) ∈ S := by
  have := S.sum_mem (t := Finset.univ) fun j _ => S.mul_mem (hd i j) (hv j)
  convert this using 1
  ext x; simp [Matrix.mulVec, dotProduct]

theorem nrm_exp (σ : Type) [Finite σ] (R : ℕ) : ∃ E : Finset (σ →₀ ℕ), ∀ p : MvPolynomial σ K, p.IsHomogeneous R →
    p.support ⊆ E ∧ ∀ z, eval z p = ∑ e ∈ E, p.coeff e * eval z (monomial e 1) := by
  refine ⟨(Finsupp.finite_of_degree_le R).toFinset, fun p hp => ?_⟩
  have h : p.support ⊆ (Finsupp.finite_of_degree_le R).toFinset := fun e he => by
    have : e.degree = R := by
      by_contra h
      exact CompatibilityTheory.MvPolynomial.mem_support_iff.mp he (hp.coeff_eq_zero h)
    simpa using this.le
  refine ⟨h, fun z => ?_⟩
  rw [← Finset.sum_subset h fun e _ he => by rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp he, zero_mul], CompatibilityTheory.MvPolynomial.eval_eq]
  simp [eval_monomial, Finsupp.prod]

theorem pb_mulVec_mem_subalgebra {G m : Type} [Fintype G] [Fintype m] {h : ℕ} (ρ : G → Matrix m m K) (S : Subalgebra K (X → K)) (d : X → Matrix m m K)
    (hd : ∀ i j, (fun x => d x i j) ∈ S) (g : Fin h → m → K) (u : GridIndex G h → K) (p) : (fun x => pb ρ p (fun i => d x *ᵥ g i) u) ∈ S := by
  have H : ∀ (a : G × Fin h → K) j, (fun x => (∑ z : G × Fin h, a z • ρ z.1 *ᵥ d x *ᵥ g z.2) j) ∈ S := by
    intro a j
    have := S.sum_mem (t := Finset.univ) fun (z : G × Fin h) _ => S.smul_mem (nrm_mv S (fun _ => ρ z.1)
      (fun _ _ => S.algebraMap_mem _) _ (nrm_mv S d hd (fun _ => g z.2) fun _ => S.algebraMap_mem _) j) (a z)
    convert this using 1
    ext x; simp
  refine nrm_sub S _ ?_ p
  rintro (j | j)
  · exact H _ j
  · exact H _ j

theorem nrm_ker [CharZero K] {G m : Type} [Fintype G] [Fintype m] [DecidableEq m] (h R n T : ℕ) (hT : n * R ≤ T) (ρ : G → Matrix m m K)
    (F : MvPolynomial (m ⊕ m) K) (hF : F.IsHomogeneous R) (d : GL m K) (v) : v ∈ GridRelations h R ρ F n ↔ ∀ γ : Fin h × m → Fin (T + 1),
      ∑ μ, v μ * ∏ i, pb ρ F (fun i => d.1 *ᵥ fun j => ((γ (i, j) : ℕ) : K)) (fun x => (μ i x : ℕ)) = 0 := by
  rw [mem_gridRelations_iff]
  refine ⟨fun H _ => H _, fun H g => ?_⟩
  have h1 : ∀ μ : GridIndex G h → Fin (R + 1), ∃ Q : MvPolynomial (Fin h × m) K, Q.IsHomogeneous R ∧
      ∀ w, eval w Q = pb ρ F (fun i => d.1 *ᵥ fun j => w (i, j)) (fun x => (μ x : ℕ)) := by
    intro μ
    refine ord_lin _ ⟨fun a b => ?_, fun c a => ?_⟩ F R hF
    · ext (i | i) <;> simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    · ext (i | i) <;> simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  choose φ hφ hφ2 using h1
  have h2 : (∑ μ : GridLabelling G h R n, MvPolynomial.C (v μ) * ∏ i, φ (μ i)).IsHomogeneous (n * R) := by
    refine IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul ?_ _
    simpa using IsHomogeneous.prod Finset.univ (fun i => φ (μ i)) (fun _ => R) fun i _ => hφ _
  have h3 := nrm_grid _ T (h2.totalDegree_le.trans hT) fun γ => by simpa [hφ2] using H γ
  have h4 := congrArg (eval fun z : Fin h × m => ((d⁻¹).1 *ᵥ g z.1) z.2) h3
  simpa [hφ2] using h4

theorem nrm_two {G m : Type} [Group G] [Fintype G] [Fintype m] [DecidableEq m] (h R : ℕ) (hh : 2 ≤ h) (ρ : G →* Matrix m m K) :
    ∃ (ν : GridIndex G h → Fin (R + 1)) (a b : Fin h), a ≠ b ∧ ∀ F : MvPolynomial (m ⊕ m) K, F.IsHomogeneous R → ∀ g,
      pb ρ F g (fun x => (ν x : ℕ)) = (R : K) ^ R * eval (Sum.elim (g a) (g b)) F := by
  refine ⟨Sum.elim (Pi.single (1, ⟨0, by omega⟩) (Fin.last R)) (Pi.single (1, ⟨1, by omega⟩) (Fin.last R)), ⟨0, by omega⟩,
    ⟨1, by omega⟩, by simp, fun F hF g => ?_⟩
  rw [← ord_smul _ _ hF, pb]
  congr 2
  ext (i | i) <;> simp [Pi.single_apply, apply_ite]
end

section
variable {K X : Type} [NormedField K]
def boundedFunctionSubalgebra (Y : Set X) : Subalgebra K (X → K) where
  carrier := {f | IsNormBoundedOn f Y}
  mul_mem' := isNormBoundedOn_mul
  add_mem' := isNormBoundedOn_add
  algebraMap_mem' c := isNormBoundedOn_const c Y
def nrmE {Y : Set X} {E : Type} [NormedField E] [Algebra K E] {ξ ξ' : (X → K) → E} (p : IsUltrafilterLimitPoint Y ξ) (p' : IsUltrafilterLimitPoint Y ξ') : Subalgebra K (X → K) where
  carrier := {f | IsNormBoundedOn f Y ∧ ξ f = ξ' f}
  mul_mem' a b := ⟨isNormBoundedOn_mul a.1 b.1, (pt_mul p a.1 b.1).trans (by rw [a.2, b.2]; exact (pt_mul p' a.1 b.1).symm)⟩
  add_mem' a b := ⟨isNormBoundedOn_add a.1 b.1, (pt_add p a.1 b.1).trans (by rw [a.2, b.2]; exact (pt_add p' a.1 b.1).symm)⟩
  algebraMap_mem' c := ⟨isNormBoundedOn_const c Y, (pt_const p c).trans (pt_const p' c).symm⟩

theorem nrm_cl {Y : Set X} {E : Type} [NormedField E] [Algebra K E] {ξ ξ' : (X → K) → E} (p : IsUltrafilterLimitPoint Y ξ) (p' : IsUltrafilterLimitPoint Y ξ') (d : X → K)
    (b : IsNormBoundedOn d Y) (h : ∀ ε > 0, ∃ f, ξ f = ξ' f ∧ ∀ x ∈ Y, ‖d x - f x‖ ≤ ε) : ξ d = ξ' d := by
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, e, hf⟩ := h _ (half_pos hε)
  have bf : IsNormBoundedOn f Y := isNormBoundedOn_congr (isNormBoundedOn_sub b ⟨_, hf⟩) fun x _ => by ring
  have h1 := pt_norm_le p hf
  have h2 := pt_norm_le p' hf
  rw [pt_sub p b bf] at h1
  rw [pt_sub p' b bf, ← e] at h2
  have := norm_sub_le (ξ d - ξ f) (ξ' d - ξ f)
  rw [sub_sub_sub_cancel_right] at this
  linarith

theorem nrm_low {J D : Type} [Fintype J] (Y : Set X) (E : Finset D) (w : D → J → X → K) (hw : ∀ e j, IsNormBoundedOn (w e j) Y) :
    ∃ δ > 0, ∀ x ∈ Y, ∀ q : J → K, ∀ e ∈ E, ‖∑ j, q j * w e j x‖ = 1 → ∃ j, δ ≤ ‖q j‖ := by
  choose M hM using hw
  set A := ∑ e ∈ E, ∑ j, |M e j|
  have hA : 0 ≤ A := by positivity
  refine ⟨(A + 1)⁻¹, by positivity, fun x hx q e he h1 => ?_⟩
  by_contra H
  push Not at H
  have h2 : ‖∑ j, q j * w e j x‖ ≤ (A + 1)⁻¹ * A := by
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ j, (A + 1)⁻¹ * |M e j|) (Finset.sum_le_sum fun j _ => ?_) ?_)
    · rw [norm_mul]
      exact mul_le_mul (H j).le ((hM e j x hx).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun e => ∑ j, |M e j|) (fun _ _ => by positivity) he) (by positivity)
  rw [h1, le_inv_mul_iff₀ (by positivity)] at h2
  linarith

theorem nrm_big [CharZero K] {m : Type} [Fintype m] [DecidableEq m] (Y : Set X) (R T : ℕ) (hT : R ≤ T) (d : X → GL m K)
    (hd : ∀ i j, IsNormBoundedOn (fun x => (d x)⁻¹.1 i j) Y) : ∃ δ > 0, ∀ x ∈ Y, ∀ F : MvPolynomial (m ⊕ m) K, F.IsHomogeneous R → (∃ e, ‖F.coeff e‖ = 1) →
      ∃ γ : m ⊕ m → Fin (T + 1), δ ≤ ‖eval (Sum.elim ((d x).1 *ᵥ fun j => ((γ (.inl j) : ℕ) : K)) ((d x).1 *ᵥ fun j => ((γ (.inr j) : ℕ) : K))) F‖ := by
  obtain ⟨l, hl⟩ := exists_grid_interpolation_isHomogeneous K (m ⊕ m) R T hT
  obtain ⟨E, hE⟩ := nrm_exp (K := K) (m ⊕ m) R
  let L : (m ⊕ m → Fin (T + 1)) → X → m ⊕ m → K := fun β x =>
    Sum.elim ((d x)⁻¹.1 *ᵥ fun j => ((β (.inl j) : ℕ) : K)) ((d x)⁻¹.1 *ᵥ fun j => ((β (.inr j) : ℕ) : K))
  obtain ⟨δ, hδ, H⟩ := nrm_low Y E (fun e γ x => ∑ β, eval (L β x) (l γ) * (l β).coeff e) fun e γ =>
    isNormBoundedOn_sum _ fun β _ => isNormBoundedOn_mul (nrm_sub (boundedFunctionSubalgebra Y) (L β) (by
      rintro (j | j)
      · exact nrm_mv (boundedFunctionSubalgebra Y) (fun x => (d x)⁻¹.1) hd (fun _ j => ((β (.inl j) : ℕ) : K)) (fun _ => isNormBoundedOn_const _ _) j
      · exact nrm_mv (boundedFunctionSubalgebra Y) (fun x => (d x)⁻¹.1) hd (fun _ j => ((β (.inr j) : ℕ) : K)) (fun _ => isNormBoundedOn_const _ _) j) _) (isNormBoundedOn_const _ _)
  refine ⟨δ, hδ, fun x hx F hF ⟨e, he⟩ => H x hx _ e ((hE F hF).1 (CompatibilityTheory.MvPolynomial.mem_support_iff.mpr fun h => by simp [h] at he)) ?_⟩
  obtain ⟨Q, hQ, hQ2⟩ : ∃ P : MvPolynomial (m ⊕ m) K, P.IsHomogeneous R ∧
      ∀ u, eval u P = eval (Sum.elim ((d x).1 *ᵥ fun j => u (.inl j)) ((d x).1 *ᵥ fun j => u (.inr j))) F := by
    refine ord_lin _ ⟨fun a b => ?_, fun c a => ?_⟩ F R hF
    · ext (i | i) <;> simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    · ext (i | i) <;> simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  rw [← he]
  congr 1
  conv_rhs => rw [hl F hF, CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [Finset.mul_sum, CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have h1 := congrArg (eval (L β x)) (hl Q hQ)
  simp only [map_sum, smul_eval, hQ2] at h1
  rw [← h1]
  congr 2
  ext (i | i) <;> simp [L]
end

theorem nrm_main : RelationMatrixOfFrame := by
  intro p _ K _ _ _ _ _ _ X Γ G m _ _ _ _ _ _ H Y 𝒜 h R n ρ F d hh hF hd hL
  obtain ⟨T, hT1, hT2⟩ : ∃ T, n * R ≤ T ∧ R ≤ T := ⟨n * R + R, by omega, by omega⟩
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin h × m → Fin (T + 1))
  let M : (Fin h × m → Fin (T + 1)) → (GridIndex G h → Fin (R + 1)) → MvPolynomial (m ⊕ m) K → X → K := fun γ ν q x =>
    pb ρ q (fun i => (d x).1 *ᵥ fun j => ((γ (i, j) : ℕ) : K)) (fun x => (ν x : ℕ))
  obtain ⟨E, hE⟩ := nrm_exp (K := K) (m ⊕ m) R
  have hP : ∀ γ ν, ∀ x ∈ Y, ∑ c ∈ E, (F x).coeff c * M γ ν (monomial c 1) x = M γ ν (F x) x :=
    fun γ ν x hx => ((hE _ (hF x hx).1).2 _).symm
  have bc : ∀ c, IsNormBoundedOn (fun x => (F x).coeff c) Y := fun c => ⟨1, fun x hx => (hF x hx).2.1 c⟩
  have bM : ∀ γ ν q, IsNormBoundedOn (M γ ν q) Y := fun γ ν q => pb_mulVec_mem_subalgebra ρ (boundedFunctionSubalgebra Y) (fun x => (d x).1) (fun i j => (hd i j).1) _ _ q
  have bS : ∀ γ ν, IsNormBoundedOn (fun x => ∑ c ∈ E, (F x).coeff c * M γ ν (monomial c 1) x) Y :=
    fun γ ν => isNormBoundedOn_sum _ fun c _ => isNormBoundedOn_mul (bc c) (bM _ _ _)
  have bP : ∀ γ ν, IsNormBoundedOn (fun x => M γ ν (F x) x) Y := fun γ ν => isNormBoundedOn_congr (bS γ ν) (hP γ ν)
  obtain ⟨δ, hδ, norms_le_uniformBound⟩ := nrm_big Y R T hT2 d fun i j => (hd i j).2.1
  obtain ⟨ν, a, b, hab, hν⟩ := nrm_two (K := K) h R hh ρ
  have hR : 0 < ‖(R : K) ^ R‖ := norm_pos_iff.mpr (by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · simp [h0]
    · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr h0.ne'))
  refine ⟨r, fun x => Matrix.of fun i μ => ∏ j, M (e.symm i) (μ j) (F x) x, (‖(R : K) ^ R‖ * δ) ^ n, by positivity,
    fun i μ => isNormBoundedOn_prod Finset.univ fun j _ => bP (e.symm i) (μ j), fun x hx => ⟨?_, fun s hs => ?_, fun v => ?_⟩, ?_⟩
  · obtain ⟨γ, hγ⟩ := norms_le_uniformBound x hx (F x) (hF x hx).1 (hF x hx).2.2.1
    refine ⟨e fun z => if z.1 = a then γ (.inl z.2) else γ (.inr z.2), fun _ => ν, ?_⟩
    simp only [Matrix.of_apply, Equiv.symm_apply_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, M,
      hν _ (hF x hx).1, if_true, if_neg hab.symm]
    rw [norm_pow _ n, norm_mul]
    gcongr
  · obtain ⟨c, hc⟩ := (hF x hx).2.2.2 s hs
    refine ⟨c ^ n, ?_⟩
    ext i μ
    simp only [Matrix.of_apply, Matrix.smul_apply, M, hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  · rw [nrm_ker h R n T hT1 ρ _ (hF x hx).1 (d x), _root_.funext_iff, e.symm.surjective.forall]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_comm (v _)]
    rfl
  · intro L _ _ _ _ _ ξ ξ' q q' hA i j k l
    have hc := hL L ξ ξ' q q' hA
    have eM : ∀ γ ν c, ξ (M γ ν c) = ξ' (M γ ν c) := fun γ ν c =>
      (pb_mulVec_mem_subalgebra ρ (nrmE q q') (fun x => (d x).1) (fun i j => ⟨(hd i j).1, nrm_cl q q' _ (hd i j).1 fun ε hε => by
        obtain ⟨f, hf, h2⟩ := (hd i j).2.2 ε hε
        exact ⟨f, hA f hf, h2⟩⟩) _ _ c).2
    have hx : ∀ ζ : (X → K) → L, IsUltrafilterLimitPoint Y ζ → ∀ γ ν, ζ (fun x => M γ ν (F x) x) =
        ∑ c ∈ E, ζ (fun x => (F x).coeff c) * ζ (M γ ν (monomial c 1)) := fun ζ z γ ν => by
      rw [← pt_congr z (bS γ ν) (hP γ ν), pt_sum z _ fun c _ => isNormBoundedOn_mul (bc c) (bM _ _ _)]
      exact Finset.sum_congr rfl fun c _ => pt_mul z (bc c) (bM _ _ _)
    simp only [Matrix.of_apply]
    rw [pt_prod q _ fun _ _ => bP _ _, pt_prod q _ fun _ _ => bP _ _, pt_prod q' _ fun _ _ => bP _ _,
      pt_prod q' _ fun _ _ => bP _ _, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [hx _ q, hx _ q, hx _ q', hx _ q', Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [eM, eM]
    linear_combination (ξ' (M (e.symm i) (j t) (monomial c' 1)) * ξ' (M (e.symm k) (l t) (monomial c 1))) * hc c' c

theorem nrm_of : GridRelationsBaseChange → RelationMatrixOfFrame := fun _ => nrm_main
end ProPGrothendieck.SurfaceActionLimitTower.C
