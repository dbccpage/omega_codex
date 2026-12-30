import Gln.Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.CoefficientMaps
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace KFiniteVectors.HarishChandraIrreducibility
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
variable {n : ℕ}
def G0 (n : ℕ) : Subgroup (GL (Fin n) ℝ) := Subgroup.closure (range fun X => matrixExpGL X 1)
instance : (G0 n).Normal := ⟨fun a ha g => by
  induction ha using Subgroup.closure_induction with
  | mem x h => obtain ⟨X, rfl⟩ := h; exact Subgroup.subset_closure ⟨_, expG_conj X g 1⟩
  | one => simp
  | mul x y _ _ a b => simpa [mul_assoc] using mul_mem a b
  | inv x _ a => simpa [mul_assoc] using inv_mem a⟩
def SignMatrixSubgroup (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g | ∃ D : Fin n → ℝ, (∀ i, D i * D i = 1) ∧ g.val = diagonal D}
  one_mem' := ⟨1, by simp, by simp [diagonal_one']⟩
  mul_mem' := by
    rintro a b ⟨D, h, e⟩ ⟨D', h', e'⟩
    exact ⟨fun i => D i * D' i, fun i => by rw [mul_mul_mul_comm, h, h', one_mul],
      by rw [Units.val_mul, e, e', diagonal_mul_diagonal]⟩
  inv_mem' := by
    rintro a ⟨D, h, e⟩
    exact ⟨D, h, Units.inv_eq_of_mul_eq_one_left (by rw [e, diagonal_mul_diagonal]; simp [h])⟩
theorem finite_SG : Finite (SignMatrixSubgroup n) := by
  refine Set.Finite.of_finite_image (f := Units.val) ((Set.Finite.pi' (t := fun _ : Fin n => ({1, -1} : Set ℝ))
    fun _ => Set.toFinite _).image diagonal |>.subset ?_) Units.val_injective.injOn
  rintro _ ⟨g, ⟨D, h, e⟩, rfl⟩
  exact ⟨D, fun i => mul_self_eq_one_iff.1 (h i), e.symm⟩
theorem mem_KU_of_mem_SG {d} (h : d ∈ SignMatrixSubgroup n) : d ∈ UnitaryMaximalCompact ℝ (Fin n) := by
  obtain ⟨D, h, e⟩ := h
  rw [mem_unitaryMaximalCompact, e, diagonal_conjTranspose, diagonal_mul_diagonal]; simp [h]
theorem mem_sign_sup_identityComponent (g : GL (Fin n) ℝ) : g ∈ SignMatrixSubgroup n ⊔ G0 n := by
  have he : ∀ X, matrixExpGL X 1 ∈ SignMatrixSubgroup n ⊔ G0 n := fun X => Subgroup.mem_sup_right (Subgroup.subset_closure ⟨X, rfl⟩)
  refine diagonal_transvection_induction_of_det_ne_zero (fun M => ∀ g : GL (Fin n) ℝ, g.val = M → g ∈ SignMatrixSubgroup n ⊔ G0 n) _
    g.det_ne_zero (fun D hD g e => ?_) (fun t g e => ?_) (fun A B hA hB a b g e => ?_) g rfl
  · have d : ∀ i, |D i| ≠ 0 := fun i z => hD (by
      rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using z))
    have e1 : (matrixExpGL (diagonal fun i => Real.log |D i|) 1).val = diagonal fun i => |D i| := by
      rw [expG_val, RCLike.ofReal_one, one_smul, Matrix.exp_diagonal]
      congr 1; funext i
      rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ, Real.exp_log ((abs_nonneg _).lt_of_ne' (d i))]
    rw [← mul_inv_cancel_left (matrixExpGL (diagonal fun i => Real.log |D i|) 1) g]
    refine mul_mem (he _) (Subgroup.mem_sup_left ⟨fun i => D i / |D i|, fun i => ?_, ?_⟩)
    · rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_self_ne_zero.2 (abs_ne_zero.1 (d i)))]
    · rw [Units.val_mul, Units.inv_mul_eq_iff_eq_mul, e, e1, diagonal_mul_diagonal]
      congr 1; funext i; rw [mul_div_cancel₀ _ (d i)]
  · rw [show g = matrixExpGL (single t.i t.j t.c) 1 from Units.ext ?_]
    · exact he _
    rw [e, expG_val, RCLike.ofReal_one, one_smul, NormedSpace.exp_eq_tsum ℝ]
    simp only
    rw [tsum_eq_sum (s := Finset.range 2) fun m hm => ?_]
    · simp [Finset.sum_range_succ, TransvectionStruct.toMatrix, transvection]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m from not_lt.1 (mt Finset.mem_range.2 hm))
      rw [pow_add, sq, single_mul_single_of_ne _ _ _ _ t.hij.symm]; simp
  · rw [show g = .mkOfDetNeZero A hA * .mkOfDetNeZero B hB from Units.ext e]
    exact mul_mem (a _ rfl) (b _ rfl)
theorem exists_sign_inv_mul_mem_identityComponent (g : GL (Fin n) ℝ) : ∃ d : SignMatrixSubgroup n, d.1⁻¹ * g ∈ G0 n := by
  have := mem_sign_sup_identityComponent g
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at this
  obtain ⟨d, hd, b, hb, rfl⟩ := this
  exact ⟨⟨d, hd⟩, by simpa using hb⟩
variable (σ : URep (GL (Fin n) ℝ))
theorem z_comm {Z Z' : Module.End ℂ (KFiniteVectorSpace σ)} (h : ∀ X u, Z (DL σ X u) = DL σ X (Z u))
    (h' : ∀ u v, ⟪Z' v, u⟫_ℂ = ⟪v, Z u⟫_ℂ) {k} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) (h0 : k ∈ G0 n) (u) :
    Z (kV σ hk u) = kV σ hk (Z u) := by
  have inv : ∀ g ∈ G0 n, ∀ a a' : σ.E, (∀ u : KFiniteVectorSpace σ, ⟪a, u.1⟫_ℂ = ⟪a', (Z u).1⟫_ℂ) →
      ∀ u : KFiniteVectorSpace σ, ⟪a, σ.ρ g u.1⟫_ℂ = ⟪a', σ.ρ g (Z u).1⟫_ℂ := fun g hg => by
    have ex : ∀ X, ∀ a a' : σ.E, (∀ u : KFiniteVectorSpace σ, ⟪a, u.1⟫_ℂ = ⟪a', (Z u).1⟫_ℂ) →
        ∀ u : KFiniteVectorSpace σ, ⟪a, σ.ρ (matrixExpGL X 1) u.1⟫_ℂ = ⟪a', σ.ρ (matrixExpGL X 1) (Z u).1⟫_ℂ := fun X a a' e u => by
      refine UnitaryTraceComparison.Arc.exp_eq σ σ X u a (Z u) a' fun m => (e _).trans ?_
      have : Z ((DL σ X ^ m) u) = (DL σ X ^ m) (Z u) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
      rw [this]
    induction hg using Subgroup.closure_induction'' with
    | mem x hx => obtain ⟨X, rfl⟩ := hx; exact ex X
    | inv_mem x hx =>
      obtain ⟨X, rfl⟩ := hx
      rw [show (matrixExpGL X 1)⁻¹ = matrixExpGL (-X) 1 from (expG_neg X 1).symm.trans (Units.ext (by simp [expG_val]))]
      exact ex _
    | one => simp
    | mul x y _ _ p q =>
      intro a a' e u
      rw [(ur σ).mul, (ur σ).mul, ← inv_inv x, ← in_inv, ← in_inv]
      exact q _ _ (fun u => by rw [in_inv, in_inv, inv_inv]; exact p a a' e u) u
  exact ext_inner_left ℂ fun v => (h' _ v).symm.trans (inv k h0 (Z' v).1 v.1 (fun u => h' u v) u)
theorem exists_finiteDimensional_commuting_operators_image (u : KFiniteVectorSpace σ) : ∃ W : Submodule ℂ (KFiniteVectorSpace σ), FiniteDimensional ℂ W ∧ ∀ Z Z' : Module.End ℂ (KFiniteVectorSpace σ),
    (∀ X u, Z (DL σ X u) = DL σ X (Z u)) → (∀ u v, ⟪Z' v, u⟫_ℂ = ⟪v, Z u⟫_ℂ) → Z u ∈ W := by
  have : FiniteDimensional ℂ (sp σ u.1) := u.2
  have := finite_SG (n := n)
  choose d hd using exists_sign_inv_mul_mem_identityComponent (n := n)
  have m : ∀ k : UnitaryMaximalCompact ℝ (Fin n), (d k).1⁻¹ * k ∈ UnitaryMaximalCompact ℝ (Fin n) := fun k => mul_mem (inv_mem (mem_KU_of_mem_SG (d k).2)) k.2
  let Φ : (SignMatrixSubgroup n → sp σ u.1 →ₗ[ℂ] ℂ) →ₗ[ℂ] (UnitaryMaximalCompact ℝ (Fin n) → ℂ) :=
    { toFun := fun l k => l (d k) ⟨_, kSpan_invariant σ _ _ (m k) _ (mem_kSpan_self σ _)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨W, fd, b⟩ := exists_finiteDimensional_of_coefficient_mem (generalLinearMatrixGroup₂ ℝ n) σ (LinearMap.range Φ)
  refine ⟨W.comap (KFiniteVectorSpace σ).subtype, Module.Finite.of_injective ((KFiniteVectorSpace σ).subtype.restrict (q := W) fun x hx => hx)
    fun a b e => Subtype.ext (Subtype.ext (congrArg (fun x : W => x.1) e)), fun Z Z' h h' => b _ fun y =>
    ⟨fun s => innerₛₗ ℂ (σ.ρ s.1⁻¹ y) ∘ₗ (KFiniteVectorSpace σ).subtype ∘ₗ Z ∘ₗ Submodule.inclusion (fd_V σ (kSpan_invariant σ u.1)),
      funext fun k => ?_⟩⟩
  show ⟪σ.ρ _ y, (Z (kV σ (m k) u)).1⟫_ℂ = ⟪y, σ.ρ k (Z u).1⟫_ℂ
  rw [z_comm σ h h' (m k) (hd k), in_inv, inv_inv]
  show ⟪y, σ.ρ _ (σ.ρ _ _)⟫_ℂ = _
  rw [← (ur σ).mul, mul_inv_cancel_left]
theorem smooth_of_eq_integral_test_function [MeasurableSpace (GL (Fin n) ℝ)] [BorelSpace (GL (Fin n) ℝ)] (μ : Measure (GL (Fin n) ℝ))
    [μ.IsHaarMeasure] {α c : GL (Fin n) ℝ → ℂ} {a : (Fin n × RealBasisIndex ℝ → Fin n × RealBasisIndex ℝ → ℝ) → ℂ} (a1 : ContDiff ℝ ∞ a)
    (a2 : ∀ g, α g = a (rl g.val)) (a3 : HasCompactSupport α) (hc : Continuous c)
    (a4 : ∀ y, c y = ∫ x, α x * c (y * x) ∂μ) : SmoothG c := by
  classical
  let G : (Fin n → Fin n → ℝ) → GL (Fin n) ℝ := fun x => if h : (of x).det ≠ 0 then .mkOfDetNeZero _ h else 1
  have Ge : ∀ g, G (ent g) = g := fun g => (dif_pos (ent_mem g)).trans (Units.ext rfl)
  refine ⟨fun x => c (G x), fun x hx => ContDiffAt.contDiffWithinAt ?_, fun g => congrArg c (Ge g).symm⟩
  obtain ⟨N, n1, n2⟩ := exists_compact_mem_nhds (G x)
  have cΩ : IsCompact (N * tsupport α) := n1.mul a3.isCompact
  let Lg : GL (Fin n) ℝ → (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) := fun g => LinearMap.toContinuousLinearMap
    { toFun := fun Y i j => (Matrix.of Y * g.val) i j
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun c x => Matrix.smul_mul c (Matrix.of x) g.val }
  have cL : Continuous Lg := continuous_clm_apply.2 fun Y =>
    Continuous.matrix_mul (A := fun _ => Matrix.of Y) continuous_const Units.continuous_val
  have sm := contDiff_infty.2 fun m => par_smooth μ cΩ cL m (a := fun Y => a (rlC Y))
    (c := c) (a1.comp (rlC (𝕜 := ℝ) (n := n)).contDiff) hc
  have iv : ContDiffAt ℝ ∞ (fun x : Fin n → Fin n → ℝ => fun i j => (of x)⁻¹ i j) x := contDiffAt_pi.2 fun i =>
    contDiffAt_pi.2 fun j => by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
      refine (contDiff_det_matrixOf.contDiffAt.inv hx).mul (contDiff_det_of_entries fun a b => ?_).contDiffAt
      simp only [updateRow_apply, of_apply]; split_ifs <;> fun_prop
  refine (sm.contDiffAt.comp x iv).congr_of_eventuallyEq ?_
  have cG : ContinuousAt G x := val_emb.isInducing.continuousAt_iff.2 (continuousAt_id.congr
    (Eventually.mono (isOpen_invertibleMatrixSet.mem_nhds hx) fun y hy => by simp only [G, Function.comp, dif_pos hy]; rfl))
  filter_upwards [cG.preimage_mem_nhds n2, isOpen_invertibleMatrixSet.mem_nhds hx] with y h1 h2
  have e : ∀ g, a (rlC (Lg g fun i j => (of y)⁻¹ i j)) = α ((G y)⁻¹ * g) := fun g => by
    rw [a2]; simp only [G, dif_pos (show (of y).det ≠ 0 from h2)]
    show a (rl ((of y)⁻¹ * g.val)) = a (rl _)
    congr 2; simp
  simp only [Function.comp, e]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_, ← integral_mul_left_eq_self _ (G y), a4]
  · simp
  · rw [image_eq_zero_of_notMem_tsupport fun h => hg (mem_mul.2 ⟨_, h1, _, h, by simp⟩), zero_mul]
end KFiniteVectors.HarishChandraIrreducibility
