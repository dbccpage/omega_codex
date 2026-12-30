import Gln.ForMathlib.Lie.CompactGroups.Proof.Averaging
import Gln.ForMathlib.Lie.CompactGroups.Proof.Closed
import Gln.ForMathlib.Lie.CompactGroups.Proof.Exponential
import Gln.ForMathlib.Lie.CompactGroups.Proof.Roots

open NormedSpace
open scoped Matrix commutatorElement

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

variable {n : Type*} [Fintype n] [DecidableEq n]

section
variable {𝔨 : LieSubalgebra ℝ (Matrix n n ℝ)} (skew : ∀ X ∈ 𝔨, Xᵀ = -X)
  (center : ∀ Z ∈ 𝔨, (∀ X ∈ 𝔨, ⁅X, Z⁆ = 0) → Z = 0)

include skew center

open scoped Matrix.Norms.Operator in
theorem exists_exp_eq_of_mem_reachable {g : Matrix n n ℝ} (hg : g ∈ reachable (𝔨 : Set (Matrix n n ℝ))) :
    ∃ T ∈ 𝔨, exp T = g :=
  exists_exp_eq_of_isCompact (isCompact_reachable skew center) (reachable_le_orthogonalGroup skew) (subset_antisymm
    (fun _ hX t => exp_mem (𝔨.smul_mem t hX)) (lieAlgebraOf_reachable_subset.trans (LieSubalgebra.lieSpan_eq 𝔨).le)) hg

end

section
variable {G : Submonoid (Matrix n n ℝ)} (compact : IsCompact (G : Set (Matrix n n ℝ)))
  (connected : IsPreconnected (G : Set (Matrix n n ℝ))) (orth : G ≤ Matrix.orthogonalGroup n ℝ)

include compact connected orth

open scoped Matrix.Norms.Operator in
private theorem exists_lieSubalgebra_exp : ∃ 𝔤 : LieSubalgebra ℝ (Matrix n n ℝ), ↑𝔤 = lieAlgebraOf G ∧
    ∀ g ∈ G, ∃ T ∈ 𝔤, exp T = g := by
  have units (g) (h : g ∈ G) : IsUnit g := (Unitary.toUnits ⟨_, orth h⟩).isUnit
  obtain ⟨𝔤, h𝔤⟩ := exists_lieSubalgebra compact.isClosed fun g => inverse_mem compact units
  exact ⟨𝔤, h𝔤, fun g hg => exists_exp_eq_of_isCompact compact orth h𝔤
    ((reachable_eq_of_rank compact connected units h𝔤.le (h𝔤.ge.trans LieSubalgebra.subset_lieSpan)).ge hg)⟩

open scoped Matrix.Norms.Operator in
theorem exists_exp_mul_exp_central : ∃ 𝔨 : LieSubalgebra ℝ (Matrix n n ℝ), ↑𝔨 ⊆ lieAlgebraOf G ∧
    (∀ Z ∈ 𝔨, (∀ X ∈ 𝔨, ⁅X, Z⁆ = 0) → Z = 0) ∧
    ∀ g ∈ G, ∃ X ∈ 𝔨, ∃ Z ∈ lieAlgebraOf G, (∀ h ∈ G, Commute Z h) ∧ exp X * exp Z = g := by
  obtain ⟨𝔤, h𝔤, onto⟩ := exists_lieSubalgebra_exp compact connected orth
  have skew (X) (hX : X ∈ 𝔤) : Xᵀ = -X := transpose_eq_neg fun t => orth (h𝔤.le hX t)
  let 𝔷 : Submodule ℝ (Matrix n n ℝ) := 𝔤.toSubmodule ⊓ ⨅ X ∈ 𝔤, LinearMap.ker (LieAlgebra.ad ℝ _ X)
  have h𝔷 (Z) : Z ∈ 𝔷 ↔ Z ∈ 𝔤 ∧ ∀ X ∈ 𝔤, ⁅X, Z⁆ = 0 := by simp [𝔷]
  let 𝔨 : LieSubalgebra ℝ (Matrix n n ℝ) :=
    { 𝔤.toSubmodule ⊓ traceInner.orthogonal 𝔷 with
      lie_mem' := fun {X Y} hX hY => ⟨𝔤.lie_mem hX.1 hY.1, fun Z hZ => show ⟪Z, ⁅X, Y⁆⟫ = 0 by
        rw [← neg_eq_zero, ← traceInner_lie (skew X hX.1), ((h𝔷 Z).1 hZ).2 X hX.1, map_zero, LinearMap.zero_apply]⟩ }
  have split {T} (hT : T ∈ 𝔤) : ∃ X ∈ 𝔨, ∃ Z ∈ 𝔷, X + Z = T := by
    obtain ⟨P, h₁, -, h₂⟩ := exists_projection 𝔷
    exact ⟨T - P T, ⟨sub_mem hT (h₁ T).1, h₂ T⟩, _, h₁ T, sub_add_cancel ..⟩
  refine ⟨𝔨, fun X hX => h𝔤.le hX.1, fun W hW h => traceInner_self_eq_zero.1 (hW.2 W ((h𝔷 W).2 ⟨hW.1, fun T hT => ?_⟩)),
    fun g hg => ?_⟩
  · obtain ⟨X, hX, Z, hZ, rfl⟩ := split hT
    rw [add_lie, h X hX, ← lie_skew, ((h𝔷 Z).1 hZ).2 W hW.1, neg_zero, add_zero]
  · obtain ⟨T, hT, rfl⟩ := onto g hg
    obtain ⟨X, hX, Z, hZ, rfl⟩ := split hT
    have comm {Y} (hY : Y ∈ 𝔤) : Commute Y Z := sub_eq_zero.1 (((h𝔷 Z).1 hZ).2 Y hY)
    refine ⟨X, hX, Z, h𝔤.le hZ.1, fun h hh => ?_, (Matrix.exp_add_of_commute _ _ (comm hX.1)).symm⟩
    obtain ⟨Y, hY, rfl⟩ := onto h hh
    exact (comm hY).symm.exp_right

end

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  (ρ : G →* Matrix n n ℝ) (hρ : Continuous ρ)

include hρ

private theorem exists_orthogonal : ∃ (Q : GL n ℝ) (σ : G →* Matrix n n ℝ), (∀ g, ρ g = (Q⁻¹).val * σ g * Q.val) ∧
    IsCompact (MonoidHom.mrange σ : Set (Matrix n n ℝ)) ∧ IsPreconnected (MonoidHom.mrange σ : Set (Matrix n n ℝ)) ∧
      MonoidHom.mrange σ ≤ Matrix.orthogonalGroup n ℝ := by
  obtain ⟨Q, hQ⟩ := exists_conj_mem_orthogonalGroup ρ hρ
  have cont : Continuous fun g => Q.val * ρ g * (Q⁻¹).val := by fun_prop
  exact ⟨Q, ⟨⟨fun g => Q.val * ρ g * (Q⁻¹).val, by simp⟩, by simp [mul_assoc]⟩, by simp [mul_assoc],
    isCompact_range cont, isPreconnected_range cont, by rintro _ ⟨g, rfl⟩; exact hQ g⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G] hρ in
private theorem conj_mem_lieAlgebraOf_mrange {Q : GL n ℝ} {σ : G →* Matrix n n ℝ} (h : ∀ g, ρ g = (Q⁻¹).val * σ g * Q.val)
    {X : Matrix n n ℝ} (hX : X ∈ lieAlgebraOf (MonoidHom.mrange σ)) :
    (Q⁻¹).val * X * Q.val ∈ lieAlgebraOf (MonoidHom.mrange ρ) := fun t => by
  obtain ⟨g, hg⟩ := hX t
  exact ⟨g, by rw [h, hg, ← Matrix.exp_units_conj', mul_smul_comm, smul_mul_assoc]⟩

theorem exists_exp_eq_map (g : G) : ∃ X ∈ lieAlgebraOf (MonoidHom.mrange ρ), exp X = ρ g := by
  obtain ⟨Q, σ, h, compact, connected, orth⟩ := exists_orthogonal ρ hρ
  obtain ⟨𝔤, h𝔤, onto⟩ := exists_lieSubalgebra_exp compact connected orth
  obtain ⟨X, hX, e⟩ := onto _ ⟨g, rfl⟩
  exact ⟨_, conj_mem_lieAlgebraOf_mrange ρ h (h𝔤.le hX), by rw [h, ← e, Matrix.exp_units_conj']⟩

theorem exists_subgroup_subset_commutatorSet (inj : Function.Injective ρ) : ∃ K : Subgroup G,
    ↑K ⊆ commutatorSet G ∧ ∀ g, ∃ k ∈ K, ∃ Z ∈ lieAlgebraOf (MonoidHom.mrange ρ),
      (∀ h, Commute Z (ρ h)) ∧ ρ k * exp Z = ρ g := by
  obtain ⟨Q, σ, h, compact, connected, orth⟩ := exists_orthogonal ρ hρ
  obtain ⟨𝔨, le, center, split⟩ := exists_exp_mul_exp_central compact connected orth
  have skew (X) (hX : X ∈ 𝔨) : Xᵀ = -X := transpose_eq_neg fun t => orth (le hX t)
  have inv (g) : σ g⁻¹ = (σ g)ᵀ := by
    rw [← one_mul (σ g⁻¹), ← show (σ g)ᵀ * σ g = 1 from (orth ⟨g, rfl⟩).1, mul_assoc, ← map_mul, mul_inv_cancel,
      map_one, mul_one]
  have sub : reachable (𝔨 : Set (Matrix n n ℝ)) ≤ MonoidHom.mrange σ := by
    open scoped Matrix.Norms.Operator in exact reachable_le le
  refine ⟨{ (reachable (𝔨 : Set (Matrix n n ℝ))).comap σ with
    inv_mem' := fun {g} hg => show σ g⁻¹ ∈ _ from inv g ▸ transpose_mem_reachable skew hg }, fun k hk => ?_, fun g => ?_⟩
  · obtain ⟨T, hT, e⟩ := exists_exp_eq_of_mem_reachable skew center hk
    obtain ⟨_, ha, _, hb, e'⟩ := exists_exp_eq_commutator skew center hT
    obtain ⟨a, rfl⟩ := sub ha
    obtain ⟨b, rfl⟩ := sub hb
    exact ⟨a, b, inj (by rw [h, h, ← e, ← e', commutatorElement_def, map_mul, map_mul, map_mul, inv, inv])⟩
  · obtain ⟨X, hX, Z, hZ, comm, e⟩ := split _ ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := sub (exp_mem hX)
    refine ⟨k, show σ k ∈ _ from hk ▸ exp_mem hX, _, conj_mem_lieAlgebraOf_mrange ρ h hZ, fun a => ?_, ?_⟩
    · have := (comm _ ⟨a, rfl⟩).eq
      simp only [h, Commute, SemiconjBy, mul_assoc, Units.mul_inv_cancel_left]
      rw [← mul_assoc Z, this, mul_assoc]
    · rw [Matrix.exp_units_conj']
      simp only [h, hk, ← e, mul_assoc, Units.mul_inv_cancel_left]

end Science.CompactGroups
