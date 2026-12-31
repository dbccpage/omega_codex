import Gln.ForMathlib.Lie.CompactGroups.Proof.Structure
import Gln.ForMathlib.Lie.MatrixGroups.Defs

open NormedSpace
open scoped Matrix commutatorElement

namespace Science.CompactGroups

open CharacterRegularity (expGL)
open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

section Abstract

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G]
  [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul ℝ A]
  [T2Space A]

open scoped Matrix.Norms.Operator in
private theorem exists_mul_center (ρ : G →* A) (hρ : Continuous ρ) (inj : Function.Injective ρ) :
    ∃ K : Subgroup G, ↑K ⊆ commutatorSet G ∧ ∀ g, ∃ k ∈ K, ∃ z ∈ Subgroup.center G, k * z = g ∧
      (Finite (Subgroup.center G) → z = 1) := by
  let L := Algebra.leftMulMatrix (Module.finBasis ℝ A)
  let σ := L.toRingHom.toMonoidHom.comp ρ
  have injσ : Function.Injective σ := fun _ _ h => inj (Algebra.leftMulMatrix_injective (Module.finBasis ℝ A) h)
  obtain ⟨K, hK, split⟩ := exists_subgroup_subset_commutatorSet σ
    (L.toLinearMap.continuous_of_finiteDimensional.comp hρ) injσ
  refine ⟨K, hK, fun g => ?_⟩
  obtain ⟨k, hk, Z, hZ, comm, e⟩ := split g
  choose z hz using hZ
  have mem (t) : z t ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun h => injσ (by
    rw [map_mul, map_mul, hz]
    exact ((comm h).smul_left t).exp_left.symm.eq)
  refine ⟨k, hk, z 1, mem 1, injσ (by rw [map_mul, hz, one_smul, e]), fun fin => injσ ?_⟩
  have := ((Set.toFinite (Subgroup.center G : Set G)).image σ).isDiscrete
  rw [hz, map_one, ← exp_zero (𝔸 := Matrix _ _ ℝ), ← zero_smul ℝ Z]
  exact isPreconnected_univ.constant_of_mapsTo this (f := fun t : ℝ => exp (t • Z))
    (continuous_exp.comp (continuous_id.smul continuous_const)).continuousOn (fun t _ => ⟨_, mem t, hz t⟩) trivial trivial

theorem commutatorSet_eq_commutator (ρ : G →* A) (hρ : Continuous ρ) (inj : Function.Injective ρ) :
    commutatorSet G = commutator G := by
  obtain ⟨K, hK, split⟩ := exists_mul_center ρ hρ inj
  rw [commutator_eq_closure]
  refine subset_antisymm Subgroup.subset_closure (subset_trans ((Subgroup.closure_le K).2 ?_) hK)
  rintro _ ⟨g, h, rfl⟩
  obtain ⟨k, hk, z, hz, rfl, -⟩ := split g
  obtain ⟨l, hl, w, hw, rfl, -⟩ := split h
  have : ⁅k * z, l * w⁆ = k * l * k⁻¹ * l⁻¹ := by
    rw [commutatorElement_def, mul_assoc, ← mul_inv_rev, Commute.mul_mul_mul_comm (Subgroup.mem_center_iff.1 hz l).symm,
      Commute.mul_mul_mul_comm (Subgroup.mem_center_iff.1 hw k).symm, Subgroup.mem_center_iff.1 hz w]
    group
  exact this ▸ mul_mem (mul_mem (mul_mem hk hl) (inv_mem hk)) (inv_mem hl)

theorem exists_commutator_of_finite_center [Finite (Subgroup.center G)] (ρ : G →* A) (hρ : Continuous ρ)
    (inj : Function.Injective ρ) (g : G) : ∃ a b : G, ⁅a, b⁆ = g := by
  obtain ⟨K, hK, split⟩ := exists_mul_center ρ hρ inj
  obtain ⟨k, hk, z, -, rfl, h⟩ := split g
  rw [h ‹_›, mul_one]
  exact hK hk

end Abstract

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem expGL_mem {G : Subgroup (GL n ℝ)} {X : Matrix n n ℝ}
    (h : X ∈ lieAlgebraOf (MonoidHom.mrange ((Units.coeHom _).comp G.subtype))) (t : ℝ) : expGL (t • X) ∈ G :=
  let ⟨g, hg⟩ := h t
  (Units.ext hg : g.1 = expGL (t • X)) ▸ g.2

theorem exists_expGL_eq {G : Subgroup (GL n ℝ)} (compact : IsCompact (G : Set (GL n ℝ)))
    (connected : IsPreconnected (G : Set (GL n ℝ))) {g : GL n ℝ} (hg : g ∈ G) :
    ∃ X : Matrix n n ℝ, (∀ t : ℝ, expGL (t • X) ∈ G) ∧ expGL X = g := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 compact
  have : PreconnectedSpace G := Subtype.preconnectedSpace connected
  obtain ⟨X, hX, e⟩ := exists_exp_eq_map ((Units.coeHom _).comp G.subtype)
    (Units.continuous_val.comp continuous_subtype_val) ⟨g, hg⟩
  exact ⟨X, expGL_mem hX, Units.ext e⟩

private theorem eq_zero_of_center {𝔨 : LieSubalgebra ℝ (Matrix n n ℝ)} (center : LieAlgebra.center ℝ 𝔨 = ⊥) :
    ∀ Z ∈ 𝔨, (∀ X ∈ 𝔨, ⁅X, Z⁆ = 0) → Z = 0 := fun Z hZ h =>
  congrArg Subtype.val ((LieSubmodule.eq_bot_iff _).1 center ⟨Z, hZ⟩ fun X => Subtype.ext (h X X.2))

open scoped Matrix.Norms.Operator in
theorem exists_commutator_of_isSemisimple {G : Subgroup (GL n ℝ)} (compact : IsCompact (G : Set (GL n ℝ)))
    (connected : IsPreconnected (G : Set (GL n ℝ))) (𝔤 : LieSubalgebra ℝ (Matrix n n ℝ))
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ ∀ t : ℝ, expGL (t • X) ∈ G) [LieAlgebra.IsSemisimple ℝ 𝔤] {g : GL n ℝ} (hg : g ∈ G) :
    ∃ a ∈ G, ∃ b ∈ G, ⁅a, b⁆ = g := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 compact
  have : PreconnectedSpace G := Subtype.preconnectedSpace connected
  obtain ⟨K, hK, split⟩ := exists_subgroup_subset_commutatorSet ((Units.coeHom _).comp G.subtype)
    (Units.continuous_val.comp continuous_subtype_val) (Units.val_injective.comp Subtype.val_injective)
  obtain ⟨k, hk, Z, hZ, comm, e⟩ := split ⟨g, hg⟩
  obtain ⟨a, b, rfl⟩ := hK hk
  obtain rfl : Z = 0 := eq_zero_of_center (LieAlgebra.center_eq_bot ℝ 𝔤) Z ((h𝔤 Z).2 (expGL_mem hZ)) fun X hX =>
    (hasDerivAt_conj X Z).unique ((hasDerivAt_const 0 Z).congr_of_eventuallyEq (.of_forall fun t => by
      have : Z * exp (t • X) = exp (t • X) * Z := comm ⟨_, (h𝔤 X).1 hX t⟩
      exact (congrArg (· * _) this.symm).trans ((mul_assoc ..).trans ((congrArg (Z * ·)
        (smul_neg t X ▸ CharacterRegularity.exp_mul_exp_neg_eq_one (t • X))).trans (mul_one Z)))))
  rw [exp_zero, mul_one] at e
  exact ⟨a, a.2, b, b.2, Units.ext e⟩

variable {𝔨 : LieSubalgebra ℝ (Matrix n n ℝ)}

private theorem transpose_eq_of_le (skew : 𝔨 ≤ LieAlgebra.Orthogonal.so n ℝ) : ∀ X ∈ 𝔨, Xᵀ = -X :=
  fun _ hX => (LieAlgebra.Orthogonal.mem_so ..).1 (skew hX)

private theorem val_mem_reachable {g : GL n ℝ} (hg : g ∈ Subgroup.closure (expGL '' (𝔨 : Set (Matrix n n ℝ)))) :
    g.val ∈ reachable (𝔨 : Set (Matrix n n ℝ)) := by
  induction hg using Subgroup.closure_induction'' with
  | mem _ h => obtain ⟨X, hX, rfl⟩ := h; exact exp_mem hX
  | inv_mem _ h => obtain ⟨X, hX, rfl⟩ := h; exact exp_mem (neg_mem hX)
  | one => exact one_mem _
  | mul _ _ _ _ a b => exact mul_mem a b

theorem coe_closure_expGL (skew : 𝔨 ≤ LieAlgebra.Orthogonal.so n ℝ) (center : LieAlgebra.center ℝ 𝔨 = ⊥) :
    (Subgroup.closure (expGL '' (𝔨 : Set (Matrix n n ℝ))) : Set (GL n ℝ)) = expGL '' (𝔨 : Set (Matrix n n ℝ)) :=
  subset_antisymm (fun _ hg => (exists_exp_eq_of_mem_reachable (transpose_eq_of_le skew) (eq_zero_of_center center)
    (val_mem_reachable hg)).imp fun _ h => ⟨h.1, Units.ext h.2⟩) Subgroup.subset_closure

theorem isCompact_closure_expGL (skew : 𝔨 ≤ LieAlgebra.Orthogonal.so n ℝ) (center : LieAlgebra.center ℝ 𝔨 = ⊥) :
    IsCompact (Subgroup.closure (expGL '' (𝔨 : Set (Matrix n n ℝ))) : Set (GL n ℝ)) := by
  open scoped Matrix.Norms.Operator in
  refine (Units.isOpenEmbedding_val (R := Matrix n n ℝ)).isInducing.isCompact_iff.2 ?_
  suffices Units.val '' _ = (reachable (𝔨 : Set (Matrix n n ℝ)) : Set (Matrix n n ℝ)) from
    this ▸ isCompact_reachable (transpose_eq_of_le skew) (eq_zero_of_center center)
  refine subset_antisymm (by rintro _ ⟨g, hg, rfl⟩; exact val_mem_reachable hg) fun g hg => ?_
  obtain ⟨T, hT, rfl⟩ := exists_exp_eq_of_mem_reachable (transpose_eq_of_le skew) (eq_zero_of_center center) hg
  exact ⟨_, Subgroup.subset_closure ⟨T, hT, rfl⟩, rfl⟩

theorem exists_commutator_of_mem_closure (skew : 𝔨 ≤ LieAlgebra.Orthogonal.so n ℝ)
    (center : LieAlgebra.center ℝ 𝔨 = ⊥) {g : GL n ℝ}
    (hg : g ∈ Subgroup.closure (expGL '' (𝔨 : Set (Matrix n n ℝ)))) :
    ∃ a ∈ Subgroup.closure (expGL '' (𝔨 : Set (Matrix n n ℝ))),
      ∃ b ∈ Subgroup.closure (expGL '' (𝔨 : Set (Matrix n n ℝ))), ⁅a, b⁆ = g := by
  have sk := transpose_eq_of_le skew
  obtain ⟨T, hT, rfl⟩ := (coe_closure_expGL skew center).le hg
  obtain ⟨_, ha, _, hb, e⟩ := exists_exp_eq_commutator sk (eq_zero_of_center center) hT
  obtain ⟨X, hX, rfl⟩ := exists_exp_eq_of_mem_reachable sk (eq_zero_of_center center) ha
  obtain ⟨Y, hY, rfl⟩ := exists_exp_eq_of_mem_reachable sk (eq_zero_of_center center) hb
  rw [transpose_exp (sk X hX), transpose_exp (sk Y hY)] at e
  exact ⟨_, Subgroup.subset_closure ⟨X, hX, rfl⟩, _, Subgroup.subset_closure ⟨Y, hY, rfl⟩, Units.ext e⟩

end Science.CompactGroups
