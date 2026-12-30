import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.MatrixGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.KFiniteCuspForms
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.IrreducibleFactor
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.NumberFieldFlath
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))
abbrev KFiniteVectorSpace : Submodule ℂ σ.E := KFiniteSubmodule (ur σ) (UnitaryMaximalCompact 𝕜 (Fin n) : Set _)
abbrev Mx (𝕜 : Type) (n : ℕ) := Matrix (Fin n) (Fin n) 𝕜
theorem ex_D (u : KFiniteVectorSpace σ) : ∃ D : Mx 𝕜 n →ₗ[ℝ] KFiniteVectorSpace σ, ∀ X, HasDerivAt (fun t => σ.ρ (matrixExpGL X t) u.1) (D X).1 0 := by
  obtain ⟨D, h1, h2⟩ := derivK (generalLinearMatrixGroup₂ 𝕜 n) σ (u := u.1) u.2
  refine ⟨LinearMap.codRestrict ((KFiniteVectorSpace σ).restrictScalars ℝ) (D.comp rl) fun X => h1 _, fun X => h2 _ _ (expG_zero X) ?_⟩
  have := (rlC (𝕜 := 𝕜) (n := n)).hasFDerivAt.comp_hasDerivAt 0
    (ent_deriv 1 X)
  simp only [one_mul, Units.val_one] at this
  exact this
def D0 (u : KFiniteVectorSpace σ) : Mx 𝕜 n →ₗ[ℝ] KFiniteVectorSpace σ := (ex_D σ u).choose
theorem D0_d (u : KFiniteVectorSpace σ) (X) : HasDerivAt (fun t => σ.ρ (matrixExpGL X t) u.1) (D0 σ u X).1 0 := (ex_D σ u).choose_spec X
def DL : Mx 𝕜 n →ₗ[ℝ] KFiniteVectorSpace σ →ₗ[ℂ] KFiniteVectorSpace σ := LinearMap.mk₂' ℝ ℂ (fun X u => D0 σ u X) (fun _ _ _ => map_add _ _ _)
  (fun _ _ _ => map_smul _ _ _)
  (fun X a b => Subtype.ext ((D0_d σ _ X).unique (by simpa using (D0_d σ a X).fun_add (D0_d σ b X))))
  fun c X a => Subtype.ext ((D0_d σ _ X).unique (by simpa using (D0_d σ a X).fun_const_smul c))
theorem hasDerivAt_lieAction (X) (u : KFiniteVectorSpace σ) : HasDerivAt (fun t => σ.ρ (matrixExpGL X t) u.1) (DL σ X u).1 0 := D0_d σ u X
theorem hasDerivAt_rho_expG (X) (u : KFiniteVectorSpace σ) (s : ℝ) : HasDerivAt (fun t => σ.ρ (matrixExpGL X t) u.1) (σ.ρ (matrixExpGL X s) (DL σ X u).1) s := by
  have h := hasDerivAt_lieAction σ X u
  rw [← sub_self s] at h
  have := ((rL σ (matrixExpGL X s)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (h.comp_sub_const s s)
  refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
  show _ = σ.ρ _ (σ.ρ _ _)
  rw [← (ur σ).mul, ← expG_add, add_sub_cancel]
def Ad (g : GL (Fin n) 𝕜) : Mx 𝕜 n →ₗ[ℝ] Mx 𝕜 n where
  toFun X := g.val * X * (g⁻¹).val
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by simp
theorem in_inv (g) (x y : σ.E) : ⟪σ.ρ g x, y⟫_ℂ = ⟪x, σ.ρ g⁻¹ y⟫_ℂ := by
  rw [← (σ.ρ g).inner_map_map x, ← (ur σ).mul, mul_inv_cancel, (ur σ).one]
theorem D_conj (g X) (u v : KFiniteVectorSpace σ) : ⟪(DL σ (Ad g X) v).1, σ.ρ g u.1⟫_ℂ = -⟪v.1, σ.ρ g (DL σ X u).1⟫_ℂ := by
  have h1 := (hasDerivAt_lieAction σ (Ad g X) v).inner ℂ (hasDerivAt_const (0 : ℝ) (σ.ρ g u.1))
  have h := hasDerivAt_lieAction σ X u
  rw [← neg_zero] at h
  have h2 := (hasDerivAt_const (0 : ℝ) v.1).inner ℂ (((rL σ g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (h.scomp 0 (hasDerivAt_neg 0)))
  have := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => by
    show ⟪σ.ρ (matrixExpGL (g.val * X * (g⁻¹).val) t) _, _⟫_ℂ = ⟪_, σ.ρ g (σ.ρ _ _)⟫_ℂ
    rw [in_inv, expG_conj, ← (ur σ).mul, ← (ur σ).mul, expG_neg]; congr 3; group))
  simpa [rL] using this
theorem Ad_one (X : Mx 𝕜 n) : Ad 1 X = X := by simp [Ad]
theorem D_skew (X) (u v : KFiniteVectorSpace σ) : ⟪DL σ X v, u⟫_ℂ = -⟪v, DL σ X u⟫_ℂ := by
  simpa [Ad_one, (ur σ).one] using D_conj σ 1 X u v
theorem rho_mem_VK_of_mem_KU {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) {u : σ.E} (hu : u ∈ KFiniteVectorSpace σ) : σ.ρ k u ∈ KFiniteVectorSpace σ :=
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => σ.ρ k u) '' UnitaryMaximalCompact 𝕜 (Fin n))) := hu
  Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => σ.ρ k u) '' UnitaryMaximalCompact 𝕜 (Fin n)))
    (Submodule.span_mono (by rintro _ ⟨k', h, rfl⟩; exact ⟨k' * k, mul_mem h hk, (ur σ).mul _ _ _⟩))
def kV {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (u : KFiniteVectorSpace σ) : KFiniteVectorSpace σ := ⟨σ.ρ k u.1, rho_mem_VK_of_mem_KU σ hk u.2⟩
theorem lieAction_comm_bracket (X Y) (u : KFiniteVectorSpace σ) : DL σ Y (DL σ X u) = DL σ (Y * X - X * Y) u + DL σ X (DL σ Y u) := by
  refine ext_inner_left ℂ fun v => ?_
  let L := LinearMap.toContinuousLinearMap ((KFiniteVectorSpace σ).subtype.restrictScalars ℝ ∘ₗ ((DL σ).flip v))
  have a : HasDerivAt (fun t => Ad (matrixExpGL Y t) X) (Y * X - X * Y) 0 := hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have e : ∀ a b, HasDerivAt (fun t => ((matrixExpGL Y t)⁻¹).val a b) (-Y a b) 0 := fun a b => by
      have h := exp_deriv Y 0 a b
      rw [← neg_zero] at h
      simpa [expG_zero, ← expG_neg, Function.comp_def] using h.scomp 0 (hasDerivAt_neg 0)
    simp only [Ad, LinearMap.coe_mk, AddHom.coe_mk, mul_apply]
    refine (HasDerivAt.fun_sum fun b _ => (HasDerivAt.fun_sum fun a _ => (exp_deriv Y 0 i a).mul_const _).fun_mul
      (e b j)).congr_deriv ?_
    simp [expG_zero, one_apply, Finset.sum_add_distrib, mul_apply, sub_eq_add_neg]
  have h1 := (L.hasFDerivAt.comp_hasDerivAt 0 a).inner ℂ (hasDerivAt_lieAction σ Y u)
  have h2 := ((hasDerivAt_const (0 : ℝ) v.1).inner ℂ (hasDerivAt_lieAction σ Y (DL σ X u))).neg
  have := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => D_conj σ _ X u v))
  simp only [Function.comp, expG_zero, Ad_one, (ur σ).one, inner_zero_left, add_zero] at this
  have b1 := D_skew σ X (DL σ Y u) v
  have b2 := D_skew σ (Y * X - X * Y) u v
  rw [inner_add_right]
  exact neg_injective (this.symm.trans ((congrArg₂ (· + ·) b1 b2).trans (by ring)))
theorem D_K {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (X) (u : KFiniteVectorSpace σ) : kV σ hk (DL σ X u) = DL σ (Ad k X) (kV σ hk u) :=
  ext_inner_left ℂ fun v => neg_injective ((D_conj σ k X u v).symm.trans (D_skew σ _ (kV σ hk u) v))
abbrev MatrixRealBasisIndex (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := Fin n × Fin n × RealBasisIndex 𝕜
def bb (i : MatrixRealBasisIndex 𝕜 n) : Mx 𝕜 n := Matrix.single i.1 i.2.1 (Bk 𝕜 i.2.2)
def BB (X Y : Mx 𝕜 n) : ℝ := RCLike.re (X * Y).trace
theorem traceForm_comm₂ (X Y : Mx 𝕜 n) : BB X Y = BB Y X := by rw [BB, trace_mul_comm, BB]
theorem BB_Ad_left_eq_Ad_inv_right (g : GL (Fin n) 𝕜) (X Y : Mx 𝕜 n) : BB (Ad g X) Y = BB X (Ad g⁻¹ Y) := by
  simp only [BB, Ad, LinearMap.coe_mk, AddHom.coe_mk, inv_inv]
  rw [mul_assoc, mul_assoc, trace_mul_comm]; simp only [mul_assoc]
theorem sum_traceForm_smul_basis (X : Mx 𝕜 n) : ∑ j, BB X (bb j)ᴴ • bb j = X := Matrix.ext fun a b => by
  have : ∀ j : MatrixRealBasisIndex 𝕜 n, BB X (bb j)ᴴ = ⟪Bk 𝕜 j.2.2, X j.1 j.2.1⟫_ℝ := fun j => by
    rw [BB, bb, conjTranspose_single, trace_mul_single, real_inner_eq_re_inner 𝕜, RCLike.inner_apply]; simp
  simp only [this]
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, bb, Matrix.smul_apply, single_apply]
  rw [Finset.sum_eq_single a (fun _ _ h => by simp [h]) (by simp), Finset.sum_eq_single b (fun _ _ h => by simp [h]) (by simp)]
  simpa using (Bk 𝕜).sum_repr' (X a b)
theorem casimirSum_adjoint_invariant {Z : Type} [AddCommGroup Z] [Module ℝ Z] (β : Mx 𝕜 n →ₗ[ℝ] Mx 𝕜 n →ₗ[ℝ] Z) (g : GL (Fin n) 𝕜) :
    ∑ i, β (Ad g (bb i)ᴴ) (Ad g (bb i)) = ∑ j, β (bb j) (bb j)ᴴ := by
  have : ∀ i, β (Ad g (bb i)ᴴ) (Ad g (bb i)) = ∑ j, β (bb j) (Ad g (BB (Ad g⁻¹ (bb j)ᴴ) (bb i)ᴴ • bb i)) := fun i => by
    conv_lhs => rw [← sum_traceForm_smul_basis (Ad g (bb i)ᴴ)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, BB_Ad_left_eq_Ad_inv_right, traceForm_comm₂ (bb i)ᴴ]
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sum, ← map_sum, sum_traceForm_smul_basis]; simp [Ad, mul_assoc]
def LieActionComposite : Mx 𝕜 n →ₗ[ℝ] Mx 𝕜 n →ₗ[ℝ] Module.End ℂ (KFiniteVectorSpace σ) := (LinearMap.mul ℝ _).compl₁₂ (DL σ) (DL σ)
def Om : Module.End ℂ (KFiniteVectorSpace σ) := ∑ j, LieActionComposite σ (bb j) (bb j)ᴴ
theorem inner_Om_rho_eq_inner_rho_Om (g) (u v : KFiniteVectorSpace σ) : ⟪(Om σ v).1, σ.ρ g u.1⟫_ℂ = ⟪v.1, σ.ρ g (Om σ u).1⟫_ℂ := by
  have e : ∀ X : Mx 𝕜 n, X = Ad g (Ad g⁻¹ X) := fun X => by simp [Ad, mul_assoc]
  conv_rhs => rw [Om, ← casimirSum_adjoint_invariant _ g⁻¹]
  simp only [Om, LinearMap.sum_apply, Submodule.coe_sum, sum_inner, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ⟪(DL σ _ (DL σ _ v)).1, _⟫_ℂ = ⟪_, σ.ρ g (DL σ _ (DL σ _ u)).1⟫_ℂ
  have k : ∀ X (u v : KFiniteVectorSpace σ), ⟪(DL σ X v).1, σ.ρ g u.1⟫_ℂ = -⟪v.1, σ.ρ g (DL σ (Ad g⁻¹ X) u).1⟫_ℂ := fun X u v => by
    rw [← D_conj, ← e]
  rw [k, k, neg_neg]
def sp (u : σ.E) : Submodule ℂ σ.E := Submodule.span ℂ ((fun k => σ.ρ k u) '' UnitaryMaximalCompact 𝕜 (Fin n))
theorem kSpan_invariant (u : σ.E) : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x ∈ sp σ u, σ.ρ k x ∈ sp σ u := fun k hk =>
  (Submodule.span_le (p := (sp σ u).comap (rL σ k).toLinearMap)).2 (by
    rintro _ ⟨k', h, rfl⟩; exact Submodule.subset_span ⟨k * k', mul_mem hk h, (ur σ).mul _ _ _⟩)
theorem mem_kSpan_self (u : σ.E) : u ∈ sp σ u := Submodule.subset_span ⟨1, one_mem _, (ur σ).one u⟩
theorem fd_V {U : Submodule ℂ σ.E} [FiniteDimensional ℂ U] (h : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x ∈ U, σ.ρ k x ∈ U) : U ≤ KFiniteVectorSpace σ :=
  fun x hx => Submodule.finiteDimensional_of_le (S₂ := U) (Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact h k hk x hx))
theorem proj_K {U : Submodule ℂ σ.E} [U.HasOrthogonalProjection] (h : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x ∈ U, σ.ρ k x ∈ U)
    {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (x) : U.starProjection (σ.ρ k x) = σ.ρ k (U.starProjection x) :=
  proj_comm U (rL σ k) (h k hk) (fun y hy => (Submodule.mem_orthogonal _ _).2 fun z hz => by
    show ⟪z, σ.ρ k y⟫_ℂ = 0
    rw [← inv_inv k, ← in_inv]; exact hy _ (h _ (inv_mem hk) z hz)) x
theorem exists_bounded_equivariant_extension {U : Submodule ℂ σ.E} [FiniteDimensional ℂ U] (h : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x ∈ U, σ.ρ k x ∈ U)
    (T : U →ₗ[ℂ] σ.E) (hT : ∀ k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (x : U), T ⟨_, h k hk x.1 x.2⟩ = σ.ρ k (T x)) :
    ∃ c : σ.E →L[ℂ] σ.E, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x, c (σ.ρ k x) = σ.ρ k (c x)) ∧ ∀ x : U, c x.1 = T x :=
  ⟨LinearMap.toContinuousLinearMap T ∘L U.orthogonalProjectionOnto, fun k hk x =>
    (congrArg T (Subtype.ext (proj_K σ h hk x))).trans (hT k hk _), fun x => by simp⟩
theorem casimirOperator_comm_compact {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (u : KFiniteVectorSpace σ) : Om σ (kV σ hk u) = kV σ hk (Om σ u) :=
  ext_inner_left ℂ fun v => by
    have a := inner_Om_rho_eq_inner_rho_Om σ 1 (kV σ hk u) v
    simp only [(ur σ).one] at a
    exact a.symm.trans (inner_Om_rho_eq_inner_rho_Om σ k u v)
theorem casimirOperator_eq_smul : ∃ c : ℂ, ∀ v, Om σ v = c • v := by
  obtain ⟨u, u0, hu⟩ := ex_kf σ _ (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n))
  obtain ⟨W, fd, hW⟩ := exists_finiteDimensional_commutant_orbit (generalLinearMatrixGroup₂ 𝕜 n) σ hu
  have : FiniteDimensional ℂ (sp σ u) := hu
  let L := Submodule.span ℂ (range fun m : ℕ => (Om σ ^ m) ⟨u, hu⟩)
  have : FiniteDimensional ℂ L := by
    have : FiniteDimensional ℂ (W.comap (KFiniteVectorSpace σ).subtype) :=
      Module.Finite.of_injective ((KFiniteVectorSpace σ).subtype.restrict (q := W) fun x hx => hx) fun a b e =>
        Subtype.ext (Subtype.ext (congrArg (fun x : W => x.1) e))
    refine Submodule.finiteDimensional_of_le (S₂ := W.comap (KFiniteVectorSpace σ).subtype) (Submodule.span_le.2 ?_)
    rintro _ ⟨m, rfl⟩
    obtain ⟨c, c1, c2⟩ := exists_bounded_equivariant_extension σ (kSpan_invariant σ u) ((KFiniteVectorSpace σ).subtype ∘ₗ (Om σ ^ m) ∘ₗ Submodule.inclusion (fd_V σ (kSpan_invariant σ u)))
      fun k hk x => by
        have : ∀ (m : ℕ) y, (Om σ ^ m) (kV σ hk y) = kV σ hk ((Om σ ^ m) y) := fun m y => by
          induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, casimirOperator_comm_compact]; rfl
        exact congrArg Subtype.val (this m ⟨x.1, _⟩)
    have := hW c c1
    rwa [c2 ⟨u, mem_kSpan_self σ u⟩] at this
  have st : ∀ x ∈ L, Om σ x ∈ L := (Submodule.span_le (p := L.comap (Om σ))).2 (by
    rintro _ ⟨m, rfl⟩; exact Submodule.subset_span ⟨m + 1, by simp [pow_succ']⟩)
  have : Nontrivial L := ⟨⟨⟨u, hu⟩, Submodule.subset_span ⟨0, rfl⟩⟩, 0, fun e => u0 (congrArg (·.1.1) e)⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((Om σ).restrict st)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have e : Om σ x.1 = c • x.1 := congrArg Subtype.val hx.apply_eq_smul
  refine ⟨conj c, fun v => Subtype.ext (sub_eq_zero.1 (total σ (range fun g => σ.ρ g x.1.1) ?_ ⟨1, (ur σ).one _⟩
    (fun z => hx.2 (Subtype.ext (Subtype.ext z))) ?_))⟩
  · rintro g _ ⟨h, rfl⟩; exact Submodule.subset_span ⟨g * h, (ur σ).mul _ _ _⟩
  · rintro _ ⟨g, rfl⟩
    rw [← inner_conj_symm, inner_sub_left, inner_Om_rho_eq_inner_rho_Om, e]
    simp [inner_smul_left]
end LocalHarmonicAnalysis.NumberFieldFlath
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.NumberFieldFlath
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem skew_bd {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : Module.End ℂ V)
    (h : ∀ u v, ⟪T v, u⟫_ℂ = -⟪v, T u⟫_ℂ) {N C : ℝ} (hN : 0 < N) {w} (hw : ∀ m, ‖(T ^ m) w‖ ≤ C * N ^ m) :
    ‖T w‖ ≤ N * ‖w‖ := by
  by_contra! c
  have w0 : 0 < ‖w‖ := norm_pos_iff.2 (by rintro rfl; simp at c)
  set r := ‖T w‖ / ‖w‖
  have r1 : N < r := (lt_div_iff₀ w0).2 c
  have r0 := hN.trans r1
  have k : ∀ m, 0 < ‖(T ^ m) w‖ ∧ r * ‖(T ^ m) w‖ ≤ ‖(T ^ (m + 1)) w‖ := fun m => by
    induction m with
    | zero => exact ⟨w0, by simp [r, w0.ne']⟩
    | succ m ih =>
      have p := (mul_pos r0 ih.1).trans_le ih.2
      refine ⟨p, le_of_mul_le_mul_left ?_ ih.1⟩
      have : ‖(T ^ (m + 1)) w‖ ^ 2 ≤ ‖(T ^ m) w‖ * ‖(T ^ (m + 1 + 1)) w‖ := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
        refine (RCLike.re_le_norm _).trans ?_
        rw [pow_succ' T (m + 1), pow_succ' T m, Module.End.mul_apply, h, norm_neg]
        exact norm_inner_le_norm _ _
      nlinarith [ih.2]
  have k2 : ∀ m, r ^ m * ‖w‖ ≤ ‖(T ^ m) w‖ := fun m => by
    induction m with
    | zero => simp
    | succ m ih => exact le_trans (by rw [pow_succ', mul_assoc]; gcongr) (k m).2
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖w‖) ((one_lt_div hN).2 r1)
  rw [div_pow, div_lt_div_iff₀ w0 (by positivity)] at hm
  linarith [k2 m, hw m]
theorem eq_zero_of_derivatives_factorial_bound {f : ℕ → ℝ → ℂ} (hd : ∀ m t, HasDerivAt (f m) (f (m + 1) t) t) {C R : ℝ} (hR : 0 < R)
    (hb : ∀ m t, ‖f m t‖ ≤ C * R ^ m * m !) {s : ℝ} (h0 : ∀ m, f m s = 0) {t} (h1 : s ≤ t) (h2 : t ≤ s + 1 / (4 * R)) (m) :
    f m t = 0 := by
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 0 0)
  have k : ∀ k m, ∀ x ∈ Icc s t, ‖f m x‖ ≤ C * R ^ (m + k) * (m + k)! / k ! * (x - s) ^ k := fun k => by
    induction k with
    | zero => exact fun m x _ => by simpa using hb m x
    | succ k ih =>
      intro m
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := f (m + 1))
        (B' := fun x => C * R ^ (m + 1 + k) * (m + 1 + k)! / k ! * (x - s) ^ k)
        (fun x _ => (hd m x).continuousAt.continuousWithinAt) (fun x _ => (hd m x).hasDerivWithinAt) (by simp [h0])
        (fun x => ?_) fun x hx => ih (m + 1) x (Ico_subset_Icc_self hx)
      refine (((hasDerivAt_id x).sub_const s).fun_pow (k + 1)).const_mul _ |>.congr_deriv ?_
      rw [Nat.factorial_succ k, show m + (k + 1) = m + 1 + k by ring]
      simp only [id]; push_cast; field_simp
  have lim : Tendsto (fun k : ℕ => C * (2 * R) ^ m * m ! * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
      (C * (2 * R) ^ m * m !)
  refine norm_le_zero_iff.1 (ge_of_tendsto' lim fun j => (k j m t ⟨h1, le_rfl⟩).trans ?_)
  have a : ((m + j)! : ℝ) / j ! ≤ 2 ^ (m + j) * m ! := by
    rw [div_le_iff₀ (by positivity), ← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul, Nat.cast_mul]
    gcongr
    exact_mod_cast Nat.choose_le_two_pow _ _
  have b : (t - s) ^ j ≤ (1 / (4 * R)) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) _
  calc _ ≤ C * R ^ (m + j) * (2 ^ (m + j) * m !) * (1 / (4 * R)) ^ j := by
        rw [mul_div_assoc]; gcongr
    _ = C * (2 * R) ^ m * m ! * (2 * R * (1 / (4 * R))) ^ j := by rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring
    _ = _ := by congr 2; field_simp; norm_num
theorem eq_zero_of_factorial_deriv_bound {f : ℕ → ℝ → ℂ} (hd : ∀ m t, HasDerivAt (f m) (f (m + 1) t) t) {C R : ℝ} (hR : 0 < R)
    (hb : ∀ m t, ‖f m t‖ ≤ C * R ^ m * m !) (h0 : ∀ m, f m 0 = 0) : f 0 1 = 0 := by
  have : ∀ j : ℕ, ∀ t, 0 ≤ t → t ≤ j * (1 / (4 * R)) → ∀ m, f m t = 0 := fun j => by
    induction j with
    | zero => exact fun t a b m => by rw [le_antisymm (by simpa using b) a, h0]
    | succ j ih =>
      intro t a b
      by_cases c : t ≤ j * (1 / (4 * R))
      · exact ih t a c
      · exact eq_zero_of_derivatives_factorial_bound hd hR hb (ih _ (by positivity) le_rfl) (not_le.1 c).le (by push_cast at b; linarith)
  obtain ⟨j, hj⟩ := exists_nat_ge (4 * R)
  exact this j 1 zero_le_one (by rwa [mul_one_div, one_le_div (by positivity)]) 0
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))
def yy (i : MatrixRealBasisIndex 𝕜 n) : Mx 𝕜 n := (2⁻¹ : ℝ) • (bb i - (bb i)ᴴ)
theorem expG_yy_mem_KU (i : MatrixRealBasisIndex 𝕜 n) (t : ℝ) : matrixExpGL (yy i) t ∈ UnitaryMaximalCompact 𝕜 (Fin n) := mem_unitaryMaximalCompact.2 (by
  have : ((t : 𝕜) • yy i)ᴴ = ((-t : ℝ) : 𝕜) • yy i := by
    have : (yy i)ᴴ = -yy i := by simp [yy, ← smul_neg]
    simp [this]
  rw [expG_val, ← Matrix.exp_conjTranspose, this, ← expG_val, ← expG_val, ← Units.val_mul, ← expG_add]
  simp [expG_zero])
theorem lin_bd {R V W : Type} [RCLike R] [NormedAddCommGroup V] [NormedSpace R V] [FiniteDimensional R V]
    [NormedAddCommGroup W] [NormedSpace R W] (L : V →ₗ[R] W) : ∃ C, 0 ≤ C ∧ ∀ x, ‖L x‖ ≤ C * ‖x‖ :=
  ⟨_, norm_nonneg _, (LinearMap.toContinuousLinearMap L).le_opNorm⟩
theorem fd_bd (u : KFiniteVectorSpace σ) : ∃ C, 0 ≤ C ∧ ∀ (X : Mx 𝕜 n) (w : KFiniteVectorSpace σ), w.1 ∈ sp σ u.1 → ‖DL σ X w‖ ≤ C * ‖X‖ * ‖w‖ := by
  have : FiniteDimensional ℂ (sp σ u.1) := u.2
  choose A a0 a1 using fun j : MatrixRealBasisIndex 𝕜 n => lin_bd (DL σ (bb j) ∘ₗ Submodule.inclusion (fd_V σ (kSpan_invariant σ u.1)))
  choose B b0 b1 using fun j : MatrixRealBasisIndex 𝕜 n => lin_bd (W := ℝ) (V := Mx 𝕜 n) (R := ℝ)
    { toFun := fun X => BB X (bb j)ᴴ
      map_add' := fun X Y => by simp [BB, add_mul]
      map_smul' := fun c X => by simp [BB, RCLike.smul_re] }
  refine ⟨∑ j, B j * A j, Finset.sum_nonneg fun j _ => mul_nonneg (b0 j) (a0 j), fun X w hw => ?_⟩
  conv_lhs => rw [← sum_traceForm_smul_basis X]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, LinearMap.smul_apply, norm_smul]
  exact (mul_le_mul (b1 j X) (a1 j ⟨w.1, hw⟩) (norm_nonneg _) (mul_nonneg (b0 j) (norm_nonneg _))).trans_eq (by
    show _ * (_ * ‖w‖) = _; ring)
theorem DL_yy_mem_sp (i) (u : σ.E) [FiniteDimensional ℂ (sp σ u)] (w : KFiniteVectorSpace σ) (hw : w.1 ∈ sp σ u) : (DL σ (yy i) w).1 ∈ sp σ u :=
  (sp σ u).closed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_lieAction σ (yy i) w))
    (.of_forall fun t => (sp σ u).smul_of_tower_mem _ (sub_mem (kSpan_invariant σ u _ (expG_yy_mem_KU i _) _ hw) (kSpan_invariant σ u _ (expG_yy_mem_KU i _) _ hw)))
def Gr (N : ℝ) (w : KFiniteVectorSpace σ) : Prop := ∀ i, ∃ C, ∀ m, ‖(DL σ (yy i) ^ m) w‖ ≤ C * N ^ m
theorem gr_ex (u : KFiniteVectorSpace σ) : ∃ N, 0 < N ∧ Gr σ N u := by
  obtain ⟨C, C0, h⟩ := fd_bd σ u
  have : FiniteDimensional ℂ (sp σ u.1) := u.2
  obtain ⟨B, hB⟩ := (finite_range fun i : MatrixRealBasisIndex 𝕜 n => ‖yy i‖).bddAbove
  refine ⟨C * |B| + 1, by positivity, fun i => ⟨‖u‖, fun m => ?_⟩⟩
  have : ((DL σ (yy i) ^ m) u).1 ∈ sp σ u.1 ∧ ‖(DL σ (yy i) ^ m) u‖ ≤ ‖u‖ * (C * |B| + 1) ^ m := by
    induction m with
    | zero => exact ⟨mem_kSpan_self σ _, by simp⟩
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨DL_yy_mem_sp σ i _ _ ih.1, (h _ _ ih.1).trans ?_⟩
      have := (hB ⟨i, rfl⟩).trans (le_abs_self B)
      calc _ ≤ (C * |B| + 1) * (‖u‖ * (C * |B| + 1) ^ m) := by gcongr; exacts [by nlinarith, ih.2]
        _ = _ := by ring
  exact this.2
theorem gr_step : ∃ c0 : ℝ, 0 ≤ c0 ∧ ∀ N, 0 < N → ∀ u, Gr σ N u → ∀ X, Gr σ (N + c0) (DL σ X u) := by
  choose ad ad0 ad1 using fun i : MatrixRealBasisIndex 𝕜 n => lin_bd (LinearMap.mulLeft ℝ (yy i) - LinearMap.mulRight ℝ (yy i))
  obtain ⟨B, hB⟩ := (finite_range ad).bddAbove
  refine ⟨|B|, abs_nonneg _, fun N hN u hu X i => ?_⟩
  obtain ⟨C, C0, h⟩ := fd_bd σ u
  have : FiniteDimensional ℂ (sp σ u.1) := u.2
  have k : ∀ m X (w : KFiniteVectorSpace σ), w.1 ∈ sp σ u.1 → (∃ C, ∀ m, ‖(DL σ (yy i) ^ m) w‖ ≤ C * N ^ m) →
      ‖(DL σ (yy i) ^ m) (DL σ X w)‖ ≤ C * ‖X‖ * ‖w‖ * (N + |B|) ^ m := fun m => by
    induction m with
    | zero => exact fun X w a _ => by simpa using h X w a
    | succ m ih =>
      rintro X w a ⟨C', b⟩
      have b1 := skew_bd _ (D_skew σ _) hN b
      have b2 : ‖yy i * X - X * yy i‖ ≤ |B| * ‖X‖ := (ad1 i X).trans
        (mul_le_mul_of_nonneg_right ((hB ⟨i, rfl⟩).trans (le_abs_self B)) (norm_nonneg _))
      rw [pow_succ, Module.End.mul_apply, lieAction_comm_bracket, map_add]
      refine (norm_add_le _ _).trans ((add_le_add (ih _ w a ⟨C', b⟩) (ih X _ (DL_yy_mem_sp σ i _ _ a)
        ⟨C' * N, fun m => by simpa [pow_succ, mul_assoc, mul_comm N] using b (m + 1)⟩)).trans ?_)
      calc _ ≤ C * (|B| * ‖X‖) * ‖w‖ * (N + |B|) ^ m + C * ‖X‖ * (N * ‖w‖) * (N + |B|) ^ m := by gcongr
        _ = _ := by ring
  exact ⟨_, fun m => k m X u (mem_kSpan_self σ _) (hu i)⟩
theorem gr_bd (X : Mx 𝕜 n) : ∃ R : ℝ, 0 < R ∧ ∀ N, 0 < N → ∀ u, Gr σ N u → ‖DL σ X u‖ ≤ R * (1 + N) * ‖u‖ := by
  obtain ⟨c, hc⟩ := casimirOperator_eq_smul σ
  set A : ℝ := Fintype.card (MatrixRealBasisIndex 𝕜 n) + ‖c‖ + 1
  refine ⟨(∑ j, |BB X (bb j)ᴴ|) * (A + 1) + 1, by positivity, fun N hN u hu => ?_⟩
  have y : ∀ i, ‖DL σ (yy i) u‖ ≤ N * ‖u‖ := fun i => let ⟨C, h⟩ := hu i; skew_bd _ (D_skew σ _) hN h
  let p : MatrixRealBasisIndex 𝕜 n → KFiniteVectorSpace σ := fun i => DL σ (bb i - yy i) u
  have e1 : ∀ i, DL σ (bb i) u = p i + DL σ (yy i) u := fun i => by simp [p]
  have e2 : ∀ i, DL σ (bb i)ᴴ u = p i - DL σ (yy i) u := fun i => by
    have : (bb i)ᴴ = bb i - yy i - yy i := by rw [sub_sub, yy, ← add_smul]; norm_num
    rw [this, map_sub]; rfl
  have s : ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ‖DL σ (yy i) u‖ ^ 2 + ‖c‖ * ‖u‖ ^ 2 := by
    have h1 : RCLike.re ⟪Om σ u, u⟫_ℂ = ∑ i, (‖DL σ (yy i) u‖ ^ 2 - ‖p i‖ ^ 2) := by
      simp only [Om, LinearMap.sum_apply, sum_inner, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show RCLike.re ⟪DL σ _ (DL σ _ u), u⟫_ℂ = _
      rw [D_skew, e1, e2, inner_sub_left, inner_add_right, inner_add_right]
      simp only [map_neg, map_sub, map_add, inner_self_eq_norm_sq, inner_re_symm (p i)]; ring
    have h2 : -RCLike.re ⟪Om σ u, u⟫_ℂ ≤ ‖c‖ * ‖u‖ ^ 2 := (neg_le_abs _).trans ((RCLike.abs_re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans_eq (by rw [hc, norm_smul]; ring)))
    rw [h1, Finset.sum_sub_distrib] at h2; linarith
  have pb : ∀ i, ‖p i‖ ≤ A * (1 + N) * ‖u‖ := fun i => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      ((Finset.single_le_sum (f := fun i => ‖p i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (s.trans ?_))
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => ‖DL σ (yy i) u‖ ^ 2) ((N * ‖u‖) ^ 2)
      fun i _ => pow_le_pow_left₀ (norm_nonneg _) (y i) 2
    rw [nsmul_eq_mul, Finset.card_univ] at this
    have a1 : (Fintype.card (MatrixRealBasisIndex 𝕜 n) : ℝ) * N ^ 2 + ‖c‖ ≤ (A * (1 + N)) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card (MatrixRealBasisIndex 𝕜 n) := by positivity
      have h3 : A * (1 + N) ^ 2 ≤ (A * (1 + N)) ^ 2 := by
        rw [mul_pow]; gcongr; nlinarith [norm_nonneg c, show A = Fintype.card (MatrixRealBasisIndex 𝕜 n) + ‖c‖ + 1 from rfl]
      refine le_trans ?_ h3
      simp only [A]; nlinarith [norm_nonneg c, mul_nonneg this hN.le, mul_nonneg (norm_nonneg c) hN.le,
        mul_nonneg (norm_nonneg c) (sq_nonneg N)]
    nlinarith [mul_le_mul_of_nonneg_right a1 (sq_nonneg ‖u‖)]
  conv_lhs => rw [← sum_traceForm_smul_basis X]
  rw [map_sum, LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j => |BB X (bb j)ᴴ| * ((A + 1) * (1 + N) * ‖u‖))
    fun j _ => ?_).trans ?_)
  · rw [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, e1]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
    nlinarith [pb j, y j, norm_nonneg u]
  · rw [← Finset.sum_mul]; nlinarith [norm_nonneg u, mul_nonneg (by positivity : 0 ≤ 1 + N) (norm_nonneg u)]
theorem exp_orth (X : Mx 𝕜 n) (u : KFiniteVectorSpace σ) (v : σ.E) (h : ∀ m, ⟪v, ((DL σ X ^ m) u).1⟫_ℂ = 0) : ⟪v, σ.ρ (matrixExpGL X 1) u.1⟫_ℂ = 0 := by
  obtain ⟨N, hN, hu⟩ := gr_ex σ u
  obtain ⟨c0, c00, hc⟩ := gr_step σ
  obtain ⟨R, hR, hb⟩ := gr_bd σ X
  have k : ∀ m : ℕ, Gr σ (N + m * c0) ((DL σ X ^ m) u) ∧ ‖(DL σ X ^ m) u‖ ≤ ‖u‖ * (R * (1 + N + c0)) ^ m * m ! := fun m => by
    induction m with
    | zero => exact ⟨by simpa using hu, by simp⟩
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨by simpa [add_mul, add_assoc] using hc _ (by positivity) _ ih.1 X, (hb _ (by positivity) _ ih.1).trans ?_⟩
      have : 1 + (N + m * c0) ≤ (1 + N + c0) * (m + 1) := by nlinarith [show (0 : ℝ) ≤ m by positivity]
      calc _ ≤ R * ((1 + N + c0) * (m + 1)) * (‖u‖ * (R * (1 + N + c0)) ^ m * m !) := by gcongr; exact ih.2
        _ = _ := by rw [Nat.factorial_succ]; push_cast; ring
  refine eq_zero_of_factorial_deriv_bound (f := fun m t => ⟪v, σ.ρ (matrixExpGL X t) ((DL σ X ^ m) u).1⟫_ℂ) (C := ‖v‖ * ‖u‖) (R := R * (1 + N + c0))
    (fun m t => ?_) (by positivity) (fun m t => (norm_inner_le_norm _ _).trans ?_) fun m => by
      simpa [expG_zero] using h m
  · simpa [pow_succ'] using (hasDerivAt_const t v).inner ℂ (hasDerivAt_rho_expG σ X ((DL σ X ^ m) u) t)
  · rw [LinearIsometryEquiv.norm_map, mul_assoc, mul_assoc, ← mul_assoc ‖u‖]
    exact mul_le_mul_of_nonneg_left (k m).2 (norm_nonneg _)
end LocalHarmonicAnalysis.NumberFieldFlath
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.NumberFieldFlath
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))
theorem gl_gen {P : GL (Fin n) 𝕜 → Prop} (hK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), P k) (he : ∀ X, P (matrixExpGL X 1))
    (hm : ∀ a b, P a → P b → P (a * b)) (g) : P g := by
  refine diagonal_transvection_induction_of_det_ne_zero (fun M => ∀ g : GL (Fin n) 𝕜, g.val = M → P g) _ g.det_ne_zero
    (fun D hD g e => ?_) (fun t g e => ?_) (fun A B hA hB a b g e => ?_) g rfl
  · have d : ∀ i, (‖D i‖ : 𝕜) ≠ 0 := fun i z => hD (by
      rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using z))
    have e1 : (matrixExpGL (diagonal fun i => ((Real.log ‖D i‖ : ℝ) : 𝕜)) 1).val = diagonal fun i => (‖D i‖ : 𝕜) := by
      rw [expG_val, RCLike.ofReal_one, one_smul, Matrix.exp_diagonal]
      congr 1; funext i
      rw [Pi.coe_exp, RCLike.ofReal, ← NormedSpace.algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
        Real.exp_log (by simpa using d i)]
    rw [← mul_inv_cancel_left (matrixExpGL (diagonal fun i => ((Real.log ‖D i‖ : ℝ) : 𝕜)) 1) g]
    refine hm _ _ (he _) (hK _ (mem_unitaryMaximalCompact.2 ?_))
    have : ((matrixExpGL (diagonal fun i => ((Real.log ‖D i‖ : ℝ) : 𝕜)) 1)⁻¹ * g).val = diagonal fun i => D i / ‖D i‖ := by
      rw [Units.val_mul, Units.inv_mul_eq_iff_eq_mul, e, e1, diagonal_mul_diagonal]
      congr 1; funext i; rw [mul_div_cancel₀ _ (d i)]
    rw [this, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    have := d i
    simp only [Pi.star_apply, RCLike.star_def, map_div₀, RCLike.conj_ofReal]
    rw [div_mul_div_comm, RCLike.conj_mul]; field_simp
  · rw [show g = matrixExpGL (single t.i t.j t.c) 1 from Units.ext ?_]
    · exact he _
    rw [e, expG_val, RCLike.ofReal_one, one_smul, NormedSpace.exp_eq_tsum 𝕜]
    simp only
    rw [tsum_eq_sum (s := Finset.range 2) fun m hm => ?_]
    · simp [Finset.sum_range_succ, TransvectionStruct.toMatrix, transvection]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m from not_lt.1 (mt Finset.mem_range.2 hm))
      rw [pow_add, sq, single_mul_single_of_ne _ _ _ _ t.hij.symm]; simp
  · rw [show g = .mkOfDetNeZero A hA * .mkOfDetNeZero B hB from Units.ext e]
    exact hm _ _ (a _ rfl) (b _ rfl)
theorem adm_fd {U : Submodule ℂ σ.E} [FiniteDimensional ℂ U] (h : U ≤ KFiniteVectorSpace σ) : ∃ W : Submodule ℂ σ.E, FiniteDimensional ℂ W ∧
    ∀ c : σ.E →L[ℂ] σ.E, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x, c (σ.ρ k x) = σ.ρ k (c x)) → ∀ u ∈ U, c u ∈ W := by
  let b := Module.finBasis ℂ U
  choose W h1 h2 using fun i => exists_finiteDimensional_commutant_orbit (generalLinearMatrixGroup₂ 𝕜 n) σ (u := (b i).1) (h (b i).2)
  refine ⟨⨆ i, W i, inferInstance, fun c hc u hu => ?_⟩
  rw [show u = ∑ i, b.repr ⟨u, hu⟩ i • (b i).1 from
    (congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)).symm.trans (by simp only [Submodule.coe_sum, Submodule.coe_smul]), map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i (h2 i c hc))
theorem kFinite_submodule_eq_top_of_invariant (Q : Submodule ℂ (KFiniteVectorSpace σ)) (hK : ∀ k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)), ∀ u ∈ Q, kV σ hk u ∈ Q)
    (hD : ∀ X, ∀ u ∈ Q, DL σ X u ∈ Q) (h0 : Q ≠ ⊥) : Q = ⊤ := by
  let Q' := Q.map (KFiniteVectorSpace σ).subtype
  have QK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x ∈ Q', σ.ρ k x ∈ Q' := by rintro k hk _ ⟨u, hu, rfl⟩; exact ⟨_, hK k hk u hu, rfl⟩
  have inv : ∀ g, ∀ v ∈ Q'ᗮ, σ.ρ g⁻¹ v ∈ Q'ᗮ := gl_gen
    (fun k hk v hv => (Submodule.mem_orthogonal _ _).2 fun u hu => by rw [← in_inv]; exact hv _ (QK k hk u hu))
    (fun X v hv => (Submodule.mem_orthogonal _ _).2 (by
      rintro _ ⟨u, hu, rfl⟩
      rw [← in_inv, inner_eq_zero_symm]
      refine exp_orth σ X u v fun m => inner_eq_zero_symm.1 (hv _ ⟨_, ?_, rfl⟩)
      induction m with
      | zero => exact hu
      | succ m ih => rw [pow_succ']; exact hD _ _ ih))
    fun a b ha hb v hv => by rw [_root_.mul_inv_rev, (ur σ).mul]; exact hb _ (ha v hv)
  have o : Q'ᗮ = ⊥ := (σ.irr _ (Submodule.isClosed_orthogonal _) fun g v hv => by
    simpa using inv g⁻¹ v hv).resolve_right fun e => h0 (eq_bot_iff.2 fun u hu => Subtype.ext
      (inner_self_eq_zero.1 ((e.ge (Submodule.mem_top (x := u.1))) _ ⟨u, hu, rfl⟩)))
  refine eq_top_iff.2 fun w _ => ?_
  have : FiniteDimensional ℂ (sp σ w.1) := w.2
  obtain ⟨W, fd, hW⟩ := adm_fd σ (fd_V σ (kSpan_invariant σ w.1))
  let L := Submodule.span ℂ {y | ∃ c : σ.E →L[ℂ] σ.E, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x, c (σ.ρ k x) = σ.ρ k (c x)) ∧
    ∃ x ∈ sp σ w.1, y = c x}
  have : FiniteDimensional ℂ L := Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 (by
    rintro _ ⟨c, hc, x, hx, rfl⟩; exact hW c hc x hx))
  have LK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x ∈ L, σ.ρ k x ∈ L := fun k hk =>
    (Submodule.span_le (p := L.comap (rL σ k).toLinearMap)).2 (by
      rintro _ ⟨c, hc, x, hx, rfl⟩; exact Submodule.subset_span ⟨c, hc, _, kSpan_invariant σ _ k hk x hx, (hc k hk x).symm⟩)
  have Lc : ∀ B : σ.E →L[ℂ] σ.E, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x, B (σ.ρ k x) = σ.ρ k (B x)) → ∀ y ∈ L, B y ∈ L := fun B hB =>
    (Submodule.span_le (p := L.comap B.toLinearMap)).2 (by
      rintro _ ⟨c, hc, x, hx, rfl⟩
      exact Submodule.subset_span ⟨B ∘L c, fun k hk x => (congrArg B (hc k hk x)).trans (hB k hk _), x, hx, rfl⟩)
  let A := Q' ⊓ L
  have : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le inf_le_right
  have wL : w.1 ∈ L := Submodule.subset_span ⟨1, fun _ _ _ => rfl, _, mem_kSpan_self σ _, rfl⟩
  have zL : w.1 - A.starProjection w.1 ∈ L := sub_mem wL (A.starProjection_apply_mem _).2
  have z : w.1 - A.starProjection w.1 ∈ Q'ᗮ := (Submodule.mem_orthogonal _ _).2 (by
    rintro _ ⟨q, hq, rfl⟩
    have : FiniteDimensional ℂ (sp σ q.1) := q.2
    have le : sp σ q.1 ≤ Q' := Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact QK k hk _ ⟨q, hq, rfl⟩)
    have m : (sp σ q.1).starProjection (w.1 - A.starProjection w.1) ∈ A :=
      ⟨le ((sp σ q.1).starProjection_apply_mem _), Lc _ (fun k hk => proj_K σ (kSpan_invariant σ _) hk) _ zL⟩
    have e := A.sub_starProjection_mem_orthogonal w.1 _ m
    set y := w.1 - A.starProjection w.1
    have e2 := (sp σ q.1).sub_starProjection_mem_orthogonal y
    have p0 : (sp σ q.1).starProjection y = 0 := by
      have := e2 _ ((sp σ q.1).starProjection_apply_mem y)
      rw [inner_sub_right, e, zero_sub, neg_eq_zero] at this
      exact inner_self_eq_zero.1 this
    simpa [p0] using e2 _ (mem_kSpan_self σ q.1))
  rw [o, Submodule.mem_bot, sub_eq_zero] at z
  obtain ⟨u, hu, e⟩ := (A.starProjection_apply_mem w.1).1
  rwa [show w = u from Subtype.ext (z.trans e.symm)]
structure Ch (χ : GL (Fin n) 𝕜 → ℂ) : Prop where
  sm : SmoothG χ
  mul : ∀ a b, χ (a * b) = χ a * χ b
  K : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), χ k = 1
variable {χ : GL (Fin n) 𝕜 → ℂ}
theorem Ch.ne (h : Ch χ) (g) : χ g ≠ 0 := fun e => by simpa [e, h.K 1 (one_mem _)] using h.mul g g⁻¹
theorem Ch.d (h : Ch χ) (X) : HasDerivAt (fun t => χ (matrixExpGL X t)) (lD X χ 1) 0 := by simpa using hasDerivAt_lD_of_smoothG h.sm X 1
def cf (χ : GL (Fin n) 𝕜 → ℂ) (a : σ.E) : KFiniteVectorSpace σ →ₗ[ℂ] (GL (Fin n) 𝕜 → ℂ) where
  toFun u g := χ g * ⟪a, σ.ρ g u.1⟫_ℂ
  map_add' u v := by funext g; simp [mul_add]
  map_smul' c u := by funext g; simp [mul_left_comm]
theorem matrixCoefficient_injective (h : Ch χ) {a : σ.E} (ha : a ≠ 0) : Injective (cf σ χ a) := (injective_iff_map_eq_zero _).2 fun u e =>
  Subtype.ext (total σ (range fun g => σ.ρ g a) (by
    rintro g _ ⟨h, rfl⟩; exact Submodule.subset_span ⟨g * h, (ur σ).mul _ _ _⟩) ⟨1, (ur σ).one _⟩ ha (by
    rintro _ ⟨g, rfl⟩; rw [in_inv]; exact (mul_eq_zero.1 (congrFun e g⁻¹)).resolve_left (h.ne _)))
theorem rt_cf_eq_cf_kV (h : Ch χ) (a) {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (u) : rt k (cf σ χ a u) = cf σ χ a (kV σ hk u) := funext fun g => by
  show χ (g * k) * _ = χ g * ⟪a, σ.ρ g (σ.ρ k u.1)⟫_ℂ
  rw [h.mul, h.K k hk, mul_one, (ur σ).mul]
theorem lD_cf_eq_cf_DL_add (h : Ch χ) (a) (X) (u) : lD X (cf σ χ a u) = cf σ χ a (DL σ X u + lD X χ 1 • u) := funext fun g => by
  have := ((h.d X).fun_mul ((hasDerivAt_const (0 : ℝ) (σ.ρ g⁻¹ a)).inner ℂ (hasDerivAt_lieAction σ X u))).const_mul (χ g)
  refine lD_eq_of_hasDerivAt ((this.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_)
  · show χ (g * _) * ⟪a, σ.ρ (g * _) u.1⟫_ℂ = χ g * (_ * ⟪σ.ρ g⁻¹ a, _⟫_ℂ)
    rw [h.mul, in_inv, inv_inv, (ur σ).mul, mul_assoc]
  · show _ = χ g * _
    simp only [in_inv σ g⁻¹, inv_inv]
    simp [expG_zero, h.K 1 (one_mem _), add_comm]
theorem irrGK_range_coefficient (h : Ch χ) {a : σ.E} (ha : a ≠ 0) : IsIrreducibleAdmissibleLieKModule (LinearMap.range (cf σ χ a)) := by
  have inj := matrixCoefficient_injective σ h ha
  refine ⟨?_, fun e => ?_, fun Q le hQ => ?_, fun W le fd hW => ?_⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨smoothG_mul h.sm (coef_smooth σ u.2 a), ?_, fun k hk => ⟨_, (rt_cf_eq_cf_kV σ h a hk u).symm⟩, fun X => ⟨_, (lD_cf_eq_cf_DL_add σ h a X u).symm⟩⟩
    have : FiniteDimensional ℂ (sp σ u.1) := u.2
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (cf σ χ a ∘ₗ Submodule.inclusion (fd_V σ (kSpan_invariant σ u.1))))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨⟨_, kSpan_invariant σ _ k hk _ (mem_kSpan_self σ _)⟩, (rt_cf_eq_cf_kV σ h a hk u).symm⟩
  · obtain ⟨u, u0, hu⟩ := ex_kf σ _ (isCompact_unitaryMaximalCompact (𝕜 := 𝕜) (ι := Fin n))
    exact u0 (congrArg Subtype.val (inj ((e.le ⟨⟨u, hu⟩, rfl⟩).trans (map_zero _).symm)))
  · by_cases e : Q.comap (cf σ χ a) = ⊥
    · refine .inl (eq_bot_iff.2 fun f hf => ?_)
      obtain ⟨u, rfl⟩ := le hf
      rw [show u = 0 from e.le hf, map_zero]; exact zero_mem _
    · refine .inr (le_antisymm le ?_)
      rintro _ ⟨u, rfl⟩
      refine (kFinite_submodule_eq_top_of_invariant σ _ (fun k hk u hu => ?_) (fun X u hu => ?_) e).ge (Submodule.mem_top (x := u))
      · exact Submodule.mem_comap.2 (rt_cf_eq_cf_kV σ h a hk u ▸ (hQ _ hu).2.2.1 k hk)
      · have := (hQ _ hu).2.2.2 X
        rw [show lieDerivativeAlong _ X _ = _ from lD_cf_eq_cf_DL_add σ h a X u, map_add, map_smul] at this
        exact (Q.add_mem_iff_left (Q.smul_mem _ hu)).1 this
  · obtain ⟨s, hs⟩ := (cf σ χ a).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
    have hs' : ∀ u, s (cf σ χ a u) = u := DFunLike.congr_fun hs
    let U := W.map ((KFiniteVectorSpace σ).subtype ∘ₗ s)
    have mU : ∀ x ∈ U, ∃ u : KFiniteVectorSpace σ, cf σ χ a u ∈ W ∧ u.1 = x := by
      rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, rfl⟩ := le hf; exact ⟨u, hf, by simp [hs']⟩
    have UK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ x ∈ U, σ.ρ k x ∈ U := fun k hk x hx => by
      obtain ⟨u, a1, rfl⟩ := mU x hx
      exact ⟨_, hW k hk _ a1, by simp [rt_cf_eq_cf_kV σ h a hk, hs', kV]⟩
    obtain ⟨W', fd', h'⟩ := adm_fd σ (fd_V σ UK)
    have : FiniteDimensional ℂ (W'.comap (KFiniteVectorSpace σ).subtype) :=
      Module.Finite.of_injective ((KFiniteVectorSpace σ).subtype.restrict (q := W') fun x hx => hx) fun a b e =>
        Subtype.ext (Subtype.ext (congrArg (fun x : W' => x.1) e))
    refine ⟨(W'.comap (KFiniteVectorSpace σ).subtype).map (cf σ χ a), inferInstance, fun T t1 t2 f hf => ?_⟩
    obtain ⟨c, c1, c2⟩ := exists_bounded_equivariant_extension σ UK ((KFiniteVectorSpace σ).subtype ∘ₗ s ∘ₗ T ∘ₗ cf σ χ a ∘ₗ Submodule.inclusion (fd_V σ UK))
      fun k hk x => by
        obtain ⟨u, a1, e⟩ := mU _ x.2
        obtain ⟨v, hv⟩ := t1 _ a1
        have e1 : Submodule.inclusion (fd_V σ UK) x = u := Subtype.ext e.symm
        have e2 : Submodule.inclusion (fd_V σ UK) ⟨_, UK k hk x.1 x.2⟩ = kV σ hk u := Subtype.ext (congrArg (σ.ρ k) e.symm)
        simp only [LinearMap.comp_apply, e1, e2, ← rt_cf_eq_cf_kV σ h a hk, t2 k hk _ a1, ← hv]
        rw [rt_cf_eq_cf_kV σ h a hk, hs', hs']; rfl
    obtain ⟨u, rfl⟩ := le hf
    obtain ⟨v, hv⟩ := t1 _ hf
    have m : u.1 ∈ U := ⟨_, hf, by simp [hs']⟩
    have := h' c c1 _ m
    rw [c2 ⟨_, m⟩] at this
    refine ⟨v, show (KFiniteVectorSpace σ).subtype v ∈ W' from ?_, hv⟩
    simpa only [LinearMap.comp_apply, show Submodule.inclusion (fd_V σ UK) ⟨_, m⟩ = u from rfl, ← hv, hs'] using this
end LocalHarmonicAnalysis.NumberFieldFlath
end
end
