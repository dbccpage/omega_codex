import Gln.ForMathlib.Derivation.Unramified
later_mathlib

open MulAction TensorProduct

variable {A E : Type*} [CommRing A] [CommRing E] [Algebra A E] {τ : E →ₗ[A] A} {u b : E}

variable (τ u) in
def LinearMap.HasDualBases : Prop :=
  ∃ (n : ℕ) (a c : Fin n → E), ∑ i, a i * c i = u ∧ ∀ b, ∑ i, τ (c i * b) • a i = u * b

namespace LinearMap.HasDualBases

variable (h : τ.HasDualBases u)
include h

theorem sq_smul_derivation {M : Type*} [AddCommGroup M] [Module A M] [Module E M]
    [IsScalarTower A E M] (d : Derivation A E M) (b : E) : u ^ 2 • d b = 0 := by
  obtain ⟨n, a, c, sum, dual⟩ := h
  have symmetric (b) : ∑ j, a j ⊗ₜ[A] (u * (c j * b)) =
      ∑ i, (u * (c i * b)) ⊗ₜ a i := by
    simp only [← dual, tmul_sum, sum_tmul, smul_tmul]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  let t := ∑ j, a j ⊗ₜ[A] (u * (c j * 1))
  have product : Algebra.TensorProduct.lmul' A t = u ^ 2 := by
    simp [t, mul_left_comm _ u, ← Finset.mul_sum, sum, sq]
  have balanced : (1 ⊗ₜ b) * t = (b ⊗ₜ 1) * t := by
    conv_rhs => rw [show t = _ from symmetric 1]
    simpa [t, Finset.mul_sum, mul_comm b, mul_assoc] using symmetric b
  simpa [d.tensorProductTo_mul, d.tensorProductTo_tmul, product] using
    congr(d.tensorProductTo $balanced)

theorem D_apply_eq_zero {R : Type*} [CommRing R] [Algebra A R] (j : E →ₐ[A] R)
    (unit : IsUnit (j u)) (b : E) : KaehlerDifferential.D A R (j b) = 0 := by
  algebraize [j.toRingHom]
  let d := (KaehlerDifferential.D A R).compAlgebraMap E
  have multiple : j (u ^ 2) • d b = 0 := h.sq_smul_derivation d b
  rwa [map_pow, (unit.pow 2).smul_eq_zero] at multiple

theorem finite_and_etale (unit : IsUnit u) : Module.Finite A E ∧ Algebra.Etale A E := by
  have : Algebra.FormallyUnramified A E :=
    .of_derivation_eq_zero (Derivation.ext (h.D_apply_eq_zero (.id A E) unit))
  obtain ⟨n, a, c, -, dual⟩ := h
  obtain ⟨v, inverse⟩ := unit.exists_right_inv
  let i : E →ₗ[A] Fin n → A := .pi fun i ↦ τ ∘ₗ .mulLeft A (c i * v)
  let s := Fintype.linearCombination A a
  have retract (b) : s (i b) = b := by
    simpa [s, i, Fintype.linearCombination_apply, ← mul_assoc, inverse] using dual (v * b)
  have : Module.Finite A E := .of_surjective s (Function.RightInverse.surjective retract)
  have : Module.Projective A E := .of_split i s (LinearMap.ext retract)
  have := Module.finitePresentation_of_projective A E
  exact ⟨‹_›, .of_formallyUnramified_of_flat⟩

end LinearMap.HasDualBases

variable {C : Type*} [CommRing C] [Algebra A C] {j : E →ₐ[A] C} (integral : j.IsIntegral)
  {S : Submonoid E}
include integral

open Algebra.TensorProduct in
theorem AlgHom.exists_productMap_eq_zero {χ : E →ₐ[A] C}
    (differ : ∀ 𝔮 : Ideal C, 𝔮.IsPrime → (∀ u ∈ S, j u ∉ 𝔮) → ∃ b, χ b - j b ∉ 𝔮) :
    ∃ e, productMap j χ e = 0 ∧ lmul' A e ∈ S := by
  by_contra! notMem
  set μ := productMap j χ
  let δ := lmul' (S := E) A
  obtain ⟨P, _, le, disjoint⟩ := ((RingHom.ker μ).map δ).exists_le_prime_disjoint S <|
    Set.disjoint_left.2 fun u hu ↦ by
      obtain ⟨e, zero, rfl⟩ :=
        Ideal.mem_image_of_mem_map_of_surjective δ (fun b ↦ ⟨b ⊗ₜ 1, by simp [δ]⟩) hu
      exact notMem e zero
  have : μ.IsIntegral := .tower_top includeLeftRingHom _ (by convert integral; ext; simp [μ])
  algebraize [μ.toRingHom]
  obtain ⟨𝔮, -, prime, under⟩ := (P.comap δ).exists_ideal_over_prime_of_isIntegral (⊥ : Ideal C)
    (Ideal.map_le_iff_le_comap.1 le)
  have mem_iff (e) : μ e ∈ 𝔮 ↔ δ e ∈ P := SetLike.ext_iff.1 under e
  have off (u) (hu : u ∈ S) (mem : j u ∈ 𝔮) : False :=
    disjoint.notMem_of_mem_right hu (by simpa [μ, δ, mem] using mem_iff (u ⊗ₜ 1))
  obtain ⟨b, notMem⟩ := differ 𝔮 prime off
  have difference : μ (1 ⊗ₜ b) - μ (b ⊗ₜ 1) ∈ 𝔮 := by
    rw [← map_sub, mem_iff, map_sub]
    simp [δ]
  exact notMem (by simpa [μ] using difference)

theorem MulSemiringAction.exists_hasDualBases {G X : Type*} [Group G] [MulSemiringAction G C]
    [SMulCommClass G A C] [Algebra.IsInvariant A C G] [FaithfulSMul A C] [MulAction G X] {x : X}
    (injective : Function.Injective j) (finite : (orbit G x).Finite)
    (fixed : ∀ b, stabilizer G x ≤ stabilizer G (j b))
    (free : ∀ 𝔮 : Ideal C, 𝔮.IsPrime → (∀ u ∈ S, j u ∉ 𝔮) → ∀ g : G,
      (∀ b, g • j b - j b ∈ 𝔮) → g • x = x) :
    ∃ τ : E →ₗ[A] A, (∃ u ∈ S, τ.HasDualBases u) ∧
      ∀ b, algebraMap A C (τ b) ∈ AddSubgroup.closure (orbit G (j b)) := by
  classical
  have := finite.fintype
  choose g hg using fun y : orbit G x ↦ mem_orbit_iff.1 y.2
  let χ (y) := (toAlgHom A C (g y)).comp j
  have permutes (h : G) (y b) : h • χ y b = χ (h • y) b := by
    have same : ((g (h • y))⁻¹ * h * g y) • j b = j b :=
      fixed b (by simp [mul_smul, inv_smul_eq_iff, hg])
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at same
  have invariant (b) (h : G) : h • ∑ y, χ y b = ∑ y, χ y b := by
    simp only [Finset.smul_sum, permutes]
    exact Equiv.sum_comp (toPerm h) (χ · b)
  obtain ⟨τ, trace⟩ : ∃ τ : E →ₗ[A] A, ∀ b, algebraMap A C (τ b) = ∑ y, χ y b := by
    have mem (b) : ∃ r, Algebra.linearMap A C r = (∑ y, (χ y).toLinearMap) b := by
      simpa using Algebra.IsInvariant.isInvariant (A := A) _ (invariant b)
    refine ⟨.codRestrictOfInjective _ _ (FaithfulSMul.algebraMap_injective A C) mem, fun b ↦ ?_⟩
    simpa using LinearMap.codRestrictOfInjective_comp_apply _ _ _ mem b
  let μ (y) := Algebra.TensorProduct.productMap j (χ y)
  have separate (y : {y : orbit G x // y ≠ x}) :
      ∃ e, μ y e = 0 ∧ Algebra.TensorProduct.lmul' A e ∈ S := by
    refine j.exists_productMap_eq_zero integral fun 𝔮 prime off ↦ ?_
    by_contra! agree
    have stays : g y • x = x := free 𝔮 prime off (g y) agree
    exact y.2 ((hg y).symm.trans stays)
  choose e zero mem using separate
  obtain ⟨n, a, c, eq : ∏ y, e y = ∑ i, a i ⊗ₜ c i⟩ := exists_sum_tmul_eq (∏ y, e y)
  have diagonal : ∑ i, a i * c i ∈ S := by
    simpa [← map_prod, eq] using prod_mem (t := .univ) fun y _ ↦ mem y
  have graph (y : {y : orbit G x // y ≠ x}) : ∑ i, j (a i) * χ y (c i) = 0 := calc
    _ = ∏ z, μ y (e z) := by simp [← map_prod, eq, μ]
    _ = 0 := Finset.prod_eq_zero (Finset.mem_univ y) (zero y)
  let y₀ : orbit G x := ⟨x, mem_orbit_self x⟩
  have own (b) : χ y₀ b = j b := fixed b (hg y₀)
  have dual (b) : ∑ i, τ (c i * b) • a i = (∑ i, a i * c i) * b := injective <|
    calc j (∑ i, τ (c i * b) • a i) = ∑ y, (∑ i, j (a i) * χ y (c i)) * χ y b := by
          simp [Algebra.smul_def, trace, Finset.mul_sum, Finset.sum_comm (γ := Fin n), mul_comm,
            mul_left_comm]
      _ = (∑ i, j (a i) * χ y₀ (c i)) * χ y₀ b :=
          Fintype.sum_eq_single y₀ fun y ne ↦ by simp [graph ⟨y, Subtype.coe_ne_coe.2 ne⟩]
      _ = j ((∑ i, a i * c i) * b) := by simp [own]
  have conjugates (b) : algebraMap A C (τ b) ∈ AddSubgroup.closure (orbit G (j b)) := by
    rw [trace]
    exact sum_mem fun y _ ↦ AddSubgroup.subset_closure ⟨g y, rfl⟩
  exact ⟨τ, ⟨∑ i, a i * c i, diagonal, n, a, c, rfl, dual⟩, conjugates⟩

omit [Algebra A C] integral in
theorem MulSemiringAction.exists_hasDualBases_of_finite {G : Type*} [Group G] [Finite G]
    [MulSemiringAction G C] {S : Submonoid C}
    (free : ∀ 𝔮 : Ideal C, 𝔮.IsPrime → (∀ u ∈ S, u ∉ 𝔮) → ∀ g : G,
      (∀ c, g • c - c ∈ 𝔮) → ∀ c : C, g • c = c) :
    ∃ τ : C →ₗ[FixedPoints.subalgebra ℤ C G] FixedPoints.subalgebra ℤ C G,
      ∃ u ∈ S, τ.HasDualBases u :=
  have : Algebra.IsInvariant (FixedPoints.subalgebra ℤ C G) C G := ⟨fun b h ↦ ⟨⟨b, h⟩, rfl⟩⟩
  (exists_hasDualBases (G := G) (j := .id _ C) (x := id) (fun _ ↦ isIntegral_algebraMap)
    Function.injective_id (Set.finite_range _) (fun b _ ↦ (congrFun · b))
    fun 𝔮 prime off g close ↦ funext (free 𝔮 prime off g close)).imp fun _ ↦ And.left

omit [Algebra A C] integral in
theorem MulSemiringAction.etale_of_free {G : Type*} [Group G] [Finite G] [MulSemiringAction G C]
    (free : ∀ (P : Ideal C) [P.IsPrime] (g : G), (∀ c, c - g • c ∈ P) → g = 1) :
    Algebra.Etale (FixedPoints.subalgebra ℤ C G) C := by
  have fixes (P : Ideal C) [P.IsPrime] (g : G) (close : ∀ c, g • c - c ∈ P) (c : C) :
      g • c = c := by
    rw [free P g fun c ↦ sub_mem_comm_iff.1 (close c), one_smul]
  obtain ⟨τ, u, rfl : u = 1, dual⟩ := exists_hasDualBases_of_finite (S := ⊥) fun P _ _ ↦ fixes P
  exact (dual.finite_and_etale isUnit_one).2
