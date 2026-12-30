import Gln.ForMathlib.Compatibility02.Zeta
later_mathlib

open Module
open scoped BigOperators Pointwise

namespace Module.End

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {A : End ℂ V}

section Order

variable {m : ℕ} [NeZero m] [Fintype (rootsOfUnity m ℂ)] (hA : A ^ m = 1)
include hA

open Classical in
theorem exists_toMatrix_eq_diagonal :
    ∃ b : Basis (Σ ζ : rootsOfUnity m ℂ, Fin (finrank ℂ (A.eigenspace ζ.1))) ℂ V,
      LinearMap.toMatrix b b A = .diagonal fun i => (i.fst.1 : ℂ) := by
  have semisimple : A.IsSemisimple := isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.X_pow_sub_one_separable_iff.2 (NeZero.ne (m : ℂ))).squarefree (by simp [hA])
  have spans : ⨆ ζ : rootsOfUnity m ℂ, A.eigenspace ζ.1 = ⊤ := by
    refine top_unique (semisimple.iSup_eigenspace_eq_top.ge.trans (iSup_le fun μ v hv => ?_))
    obtain rfl | ne := eq_or_ne v 0
    · exact zero_mem _
    have root : μ ^ m = 1 :=
      smul_left_injective ℂ ne (by simp [← HasEigenvector.pow_apply ⟨hv, ne⟩, hA])
    exact Submodule.mem_iSup_of_mem (rootsOfUnity.mkOfPowEq μ root) hv
  have internal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (A.eigenspaces_iSupIndep.comp rootsOfUnity.coe_injective) spans
  let b := internal.collectedBasis fun ζ => finBasis ℂ (A.eigenspace ζ.1)
  have eigen (i) : A (b i) = (i.fst.1 : ℂ) • b i :=
    mem_eigenspace_iff.1 (internal.collectedBasis_mem _ i)
  refine ⟨b, Matrix.ext fun i j => ?_⟩
  simp +contextual [LinearMap.toMatrix_apply, eigen, Matrix.diagonal_apply, Finsupp.single_apply,
    eq_comm]

theorem trace_eq_sum_finrank_eigenspace :
    LinearMap.trace ℂ V A = ∑ z : rootsOfUnity m ℂ, finrank ℂ (A.eigenspace z.1) * (z.1 : ℂ) := by
  classical
  obtain ⟨b, diagonal⟩ := exists_toMatrix_eq_diagonal hA
  simp [LinearMap.trace_eq_matrix_trace ℂ b, diagonal, Fintype.sum_sigma]

theorem sum_finrank_inf_eigenspace {W : Submodule ℂ V} (hW : ∀ v ∈ W, A v ∈ W) :
    ∑ z : rootsOfUnity m ℂ, finrank ℂ ↥(W ⊓ A.eigenspace z.1) = finrank ℂ W := by
  obtain ⟨b, -⟩ := exists_toMatrix_eq_diagonal (A := A.restrict hW) (m := m) <| by
    ext
    simp [pow_restrict m hW, hA]
  rw [finrank_eq_card_basis b, Fintype.card_sigma]
  congr! 1 with z
  rw [Submodule.inf_genEigenspace A W hW, Submodule.finrank_map_subtype_eq, Fintype.card_fin]

end Order

theorem inv_det_one_sub_smul_eq_exp (hA : IsOfFinOrder A) {z : ℂ} (hz : ‖z‖ < 1) :
    (LinearMap.det (1 - z • A))⁻¹ =
      Complex.exp (∑' j : ℕ, LinearMap.trace ℂ V (A ^ j) * z ^ j / j) := by
  classical
  have : NeZero (orderOf A) := ⟨hA.orderOf_pos.ne'⟩
  have := Fintype.ofFinite (rootsOfUnity (orderOf A) ℂ)
  obtain ⟨b, eq⟩ := exists_toMatrix_eq_diagonal (pow_orderOf_eq_one A)
  obtain ⟨ζ, diagonal, norm_eq⟩ : ∃ ζ, LinearMap.toMatrix b b A = .diagonal ζ ∧ ∀ i, ‖ζ i‖ = 1 :=
    ⟨_, eq, fun i => Complex.norm_eq_one_of_mem_rootsOfUnity i.fst.2⟩
  have norm_lt (i) : ‖ζ i * z‖ < 1 := by simpa [norm_eq]
  have det_eq : LinearMap.det (1 - z • A) = ∏ i, (1 - ζ i * z) := by
    simp [← LinearMap.det_toMatrix b, diagonal, ← Matrix.diagonal_smul, ← Matrix.diagonal_one,
      mul_comm z]
  have trace_eq (j : ℕ) : LinearMap.trace ℂ V (A ^ j) * z ^ j = ∑ i, (ζ i * z) ^ j := by
    simp [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.toMatrix_pow, diagonal,
      Matrix.diagonal_pow, Finset.sum_mul, mul_pow]
  have series : HasSum (fun j : ℕ => LinearMap.trace ℂ V (A ^ j) * z ^ j / j)
      (∑ i, -Complex.log (1 - ζ i * z)) := by
    simpa only [trace_eq, Finset.sum_div] using
      hasSum_sum fun i _ => Complex.hasSum_taylorSeries_neg_log (norm_lt i)
  rw [series.tsum_eq, det_eq, Complex.exp_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_neg, Complex.exp_log (isUnit_one_sub_of_norm_lt_one (norm_lt i)).ne_zero]

end Module.End

theorem MonoidHom.expect_comp_of_surjective {G Γ : Type*} [Group G] [Fintype G] [Group Γ]
    [Fintype Γ] {r : G →* Γ} (onto : Function.Surjective r) (f : Γ → ℂ) :
    𝔼 σ, f (r σ) = 𝔼 τ, f τ := by
  have left : ∀ τ, 𝔼 σ, f (τ * r σ) = 𝔼 σ, f (r σ) :=
    onto.forall.2 fun ρ => Fintype.expect_equiv (.mulLeft ρ) _ _ (by simp)
  have right (σ) : 𝔼 τ, f (τ * r σ) = 𝔼 τ, f τ :=
    Fintype.expect_equiv (.mulRight _) _ _ fun _ => rfl
  simpa [left, right] using Finset.expect_comm .univ .univ fun τ σ => f (τ * r σ)

theorem Subgroup.expect_comp_of_map_eq {G Γ : Type*} [Group G] [Group Γ] {r : G →* Γ}
    {U : Subgroup G} {V : Subgroup Γ} [Fintype U] [Fintype V] (map_eq : U.map r = V) (f : Γ → ℂ) :
    𝔼 σ : U, f (r σ) = 𝔼 τ : V, f τ := by
  subst map_eq
  exact MonoidHom.expect_comp_of_surjective (r.subgroupMap_surjective U) (f ·)

namespace Subgroup

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G)

open Classical in
noncomputable def inducedClassFun (φ : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then φ ⟨_, h⟩ else 0

@[simp] theorem inducedClassFun_conj (φ : H → ℂ) (g x : G) :
    H.inducedClassFun φ (x * g * x⁻¹) = H.inducedClassFun φ g := by
  classical
  exact congrArg (HMul.hMul _) (Fintype.sum_equiv (.mulLeft x⁻¹) _ _ fun y => by simp [mul_assoc])

theorem expect_inducedClassFun_mul [Fintype H] (φ : H → ℂ) {θ : G → ℂ}
    (hθ : ∀ g x, θ (x * g * x⁻¹) = θ g) :
    𝔼 g, H.inducedClassFun φ g * θ g = 𝔼 h : H, φ h * θ h := by
  classical
  have sum_conj (x : G) :
      ∑ g, (if h : x⁻¹ * g * x ∈ H then φ ⟨_, h⟩ else 0) * θ g = ∑ h : H, φ h * θ h := by
    refine (Fintype.sum_of_injective (fun h : H => x * h * x⁻¹) (fun _ _ => by simp) _ _
      (fun g hg => ?_) fun h => ?_).symm
    · rw [dif_neg fun mem => hg ⟨⟨_, mem⟩, by group⟩, zero_mul]
    · simp [hθ, ← mul_assoc]
  simp only [Fintype.expect_eq_sum_div_card, inducedClassFun, mul_assoc (Nat.card H : ℂ)⁻¹,
    ← Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => sum_conj x]
  simp [field]

theorem expect_inducedClassFun [Fintype H] (φ : H → ℂ) : 𝔼 g, H.inducedClassFun φ g = 𝔼 h, φ h := by
  simpa using H.expect_inducedClassFun_mul φ (θ := 1) fun _ _ => rfl

end Subgroup

namespace MonoidHom

variable {G : Type*} [Group G] [Fintype G]

open Classical in
theorem expect_coe_units (ψ : G →* ℂˣ) : 𝔼 g, (ψ g : ℂ) = if ψ = 1 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_iff (by simp)]
  simpa [DFunLike.ext_iff] using sum_hom_units ((Units.coeHom ℂ).comp ψ)

theorem sum_mul_pow_eq_inducedClassFun (χ ψ : G →* ℂˣ) :
    ∑ j ∈ .range ψ.ker.index, (fun g => ((χ * ψ ^ (j + 1)) g : ℂ)) =
      ψ.ker.inducedClassFun (χ ·) := by
  classical
  ext g
  have root : (ψ g : ℂ) ^ ψ.ker.index = 1 := by simpa [Units.ext_iff] using ψ.ker.pow_index_mem g
  have geometric :
      ∑ j ∈ .range ψ.ker.index, (ψ g : ℂ) ^ (j + 1) = if ψ g = 1 then ψ.ker.index else 0 := by
    split_ifs with trivial <;> simp [trivial, pow_succ, ← Finset.sum_mul, geom_sum_eq, root]
  have index_eq : (ψ.ker.index : ℂ) = (Nat.card ψ.ker : ℂ)⁻¹ * Fintype.card G := by
    rw [Fintype.card_eq_nat_card, ← ψ.ker.card_mul_index, Nat.cast_mul,
      inv_mul_cancel_left₀ (mod_cast Nat.card_pos.ne')]
  simp [← Finset.sum_mul, geometric, index_eq, Subgroup.inducedClassFun, mul_comm (χ g : ℂ),
    mul_assoc]

end MonoidHom

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

noncomputable abbrev fixedSpace (H : Subgroup G) : Submodule ℂ V := invariants (ρ.comp H.subtype)

section FixedSpace

variable {ρ} {H H' : Subgroup G} {v : V}

theorem mem_fixedSpace : v ∈ ρ.fixedSpace H ↔ H ≤ GeneralLemmas.vectorStabilizer ρ v :=
  ⟨fun mem h hh => mem ⟨h, hh⟩, fun le h => le h.2⟩

theorem fixedSpace_anti (le : H ≤ H') : ρ.fixedSpace H' ≤ ρ.fixedSpace H :=
  fun _ hv => mem_fixedSpace.2 (le.trans (mem_fixedSpace.1 hv))

theorem fixedSpace_sup : ρ.fixedSpace (H ⊔ H') = ρ.fixedSpace H ⊓ ρ.fixedSpace H' := by
  ext v
  simp only [Submodule.mem_inf, mem_fixedSpace, sup_le_iff]

variable (ρ) in
theorem fixedSpace_conj (g : G) (H : Subgroup G) :
    ρ.fixedSpace (MulAut.conj g • H) = (ρ.fixedSpace H).map (ρ g) := by
  rw [← Submodule.map_comap_eq_of_surjective (ρ.apply_bijective g).2 (ρ.fixedSpace _)]
  congr 1
  ext v
  simp only [Submodule.mem_comap, mem_fixedSpace, GeneralLemmas.vectorStabilizer_conj]
  exact Subgroup.pointwise_smul_le_pointwise_smul_iff

variable (ρ) in
theorem finrank_fixedSpace_conj (g : G) (H : Subgroup G) :
    finrank ℂ (ρ.fixedSpace (MulAut.conj g • H)) = finrank ℂ (ρ.fixedSpace H) :=
  ρ.fixedSpace_conj g H ▸ (LinearEquiv.ofBijective _ (ρ.apply_bijective g)).finrank_map_eq _

variable (ρ) in
theorem apply_mem_fixedSpace {g : G} (hg : MulAut.conj g • H = H) :
    ∀ v ∈ ρ.fixedSpace H, ρ g v ∈ ρ.fixedSpace H := fun _ hv =>
  hg ▸ (ρ.fixedSpace_conj g H).ge (Submodule.mem_map_of_mem hv)

end FixedSpace

theorem expect_trace_mul [FiniteDimensional ℂ V] [Fintype G] {T : End ℂ V} {A : End ℂ ρ.invariants}
    (hA : ∀ x, (A x : V) = T x) : 𝔼 g, LinearMap.trace ℂ V (T * ρ g) = LinearMap.trace ℂ _ A := by
  let _ : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero (by simp)
  let p := ρ.isProj_averageMap.codRestrict
  have right_inverse : (A ∘ₗ p) ∘ₗ ρ.invariants.subtype = A := by ext; simp [p]
  have average : ρ.invariants.subtype ∘ₗ A ∘ₗ p = T * ρ.averageMap := by ext; simp [p, hA]
  rw [← right_inverse, LinearMap.trace_comp_comm', average]
  simp [averageMap, GroupAlgebra.average, Finset.mul_sum, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul]

variable [FiniteDimensional ℂ V]

theorem finrank_fixedSpace_add_le (H H' : Subgroup G) :
    finrank ℂ (ρ.fixedSpace H) + finrank ℂ (ρ.fixedSpace H') ≤
      finrank ℂ (ρ.fixedSpace (H ⊓ H')) + finrank ℂ (ρ.fixedSpace (H ⊔ H')) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, fixedSpace_sup, add_le_add_iff_right]
  exact Submodule.finrank_mono (sup_le (fixedSpace_anti inf_le_left) (fixedSpace_anti inf_le_right))

variable [Fintype G]

theorem expect_character : 𝔼 g, ρ.character g = finrank ℂ ρ.invariants := by
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp)
  simp [← ρ.card_inv_mul_sum_char_eq_finrank, Fintype.expect_eq_sum_div_card, inv_mul_eq_div]

theorem expect_inducedClassFun_one_mul_character (H : Subgroup G) :
    𝔼 g, H.inducedClassFun 1 g * ρ.character g = finrank ℂ (ρ.fixedSpace H) := by
  have := Fintype.ofFinite H
  rw [H.expect_inducedClassFun_mul 1 ρ.char_conj, ← expect_character]
  simp [character]

end Representation
