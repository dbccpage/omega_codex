import Mathlib

noncomputable section
namespace GroupIndex
open scoped Classical

variable {M A B : Type} [CommGroup M] [CommGroup A] [CommGroup B]

theorem subgroup_fg_of_commGroup_fg [Group.FG M] (H : Subgroup M) : H.FG := by
  rw [Subgroup.fg_iff_add_fg]
  have : Module.Finite ℤ (Additive M) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have h := Submodule.fg_toAddSubgroup (IsNoetherian.noetherian (AddSubgroup.toIntSubmodule H.toAddSubgroup))
  simpa using h

theorem fg_of_ker_fg_of_range_fg (f : A →* B) (hk : f.ker.FG) (hr : f.range.FG) : Group.FG A := by
  obtain ⟨S, hS⟩ := hr
  obtain ⟨T, hT⟩ := hk
  have hSr : (S : Set B) ⊆ f.range := hS ▸ Subgroup.subset_closure
  choose g hg using fun s : S => hSr s.2
  refine ⟨⟨T ∪ Finset.univ.image g, ?_⟩⟩
  rw [Finset.coe_union, Subgroup.closure_union, hT, sup_comm, ← Subgroup.comap_map_eq,
    MonoidHom.map_closure, eq_top_iff]
  intro x _
  rw [Subgroup.mem_comap]
  have hx : f x ∈ Subgroup.closure (S : Set B) := hS ▸ ⟨x, rfl⟩
  refine Subgroup.closure_mono ?_ hx
  intro s hs
  exact ⟨g ⟨s, hs⟩, by simp, hg ⟨s, hs⟩⟩

theorem fg_of_subgroup_fg_of_index_ne_zero (H : Subgroup M) (hf : H.FG) (h : H.index ≠ 0) : Group.FG M := by
  have : H.FiniteIndex := ⟨h⟩
  have : Finite (M ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  exact fg_of_ker_fg_of_range_fg (QuotientGroup.mk' H) (by rwa [QuotientGroup.ker_mk']) (subgroup_fg_of_commGroup_fg _)

theorem index_range_mk_comp {E M : Type} [CommGroup E] [CommGroup M] (f : E →* M) (A : Subgroup M) :
    ((QuotientGroup.mk' A).comp f).range.index = (f.range ⊔ A).index := by
  rw [MonoidHom.range_comp, Subgroup.index_map, QuotientGroup.ker_mk',
    MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective A), Subgroup.index_top, mul_one]

theorem relIndex_ne_zero_of_pow_mem [Group.FG M] {n : ℕ} (hn : n ≠ 0) {H K : Subgroup M} (h : ∀ x ∈ K, x ^ n ∈ H) :
    H.relIndex K ≠ 0 := fun h0 =>
  (Subgroup.isFiniteRelIndex_map_powMonoidHom_of_fg (subgroup_fg_of_commGroup_fg K) hn).relIndex_ne_zero
    (Subgroup.relIndex_eq_zero_of_le_left (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) h0)

theorem card_ker_mul_card_range {G : Type} [CommGroup G] (f : G →* G) :
    Nat.card f.ker * Nat.card f.range = Nat.card G := by
  rw [← Subgroup.index_ker, Subgroup.card_mul_index]

theorem card_mul_relIndex {H K : Subgroup M} (h : H ≤ K) : Nat.card H * H.relIndex K = Nat.card K := by
  rw [← Subgroup.relIndex_bot_left, ← Subgroup.relIndex_bot_left K, Subgroup.relIndex_mul_relIndex _ _ _ bot_le h]

theorem relIndex_prod_prod (H K : Subgroup A) (H' K' : Subgroup B) :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let e := K.prodEquiv K'
  have : (H.prod H').subgroupOf (K.prod K')
      = ((H.subgroupOf K).prod (H'.subgroupOf K')).comap (e : K.prod K' →* K × K') := rfl
  rw [Subgroup.relIndex, this, Subgroup.index_comap_of_surjective _ e.surjective, Subgroup.index_prod]
  rfl

theorem index_eq_relIndex_ker_mul_relIndex_range {G D : Type} [CommGroup G] [CommGroup D] (f : G →* D) (H : Subgroup G) :
    H.index = H.relIndex f.ker * (H.map f).relIndex f.range := by
  rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map, top_sup_eq, Subgroup.relIndex_top_right,
    ← Subgroup.relIndex_sup_left f.ker H, Subgroup.relIndex_mul_index le_sup_left]

theorem le_of_relIndex_le_relIndex {G : Type} [Group G] {A B C : Subgroup G} (hAB : A ≤ B) (hBC : B ≤ C)
    (h0 : A.relIndex C ≠ 0) (h : A.relIndex C ≤ B.relIndex C) : B ≤ A := by
  have e := Subgroup.relIndex_mul_relIndex A B C hAB hBC
  rw [← e] at h h0
  have hB : 0 < B.relIndex C := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
  have h1 : A.relIndex B ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using h) hB
  exact Subgroup.relIndex_eq_one.mp (le_antisymm h1 (Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)))

theorem relIndex_mul_index_sup_and_relIndex_inf_mul {G : Type} [CommGroup G] (P E D : Subgroup G) (hP : P ≤ D) :
    D.relIndex E * (D ⊔ E).index = D.index ∧ P.relIndex (D ⊓ E) * D.relIndex E = P.relIndex E := by
  constructor
  · rw [← Subgroup.relIndex_sup_left E D, Subgroup.relIndex_mul_index le_sup_left]
  · rw [Subgroup.relIndex_inf_mul_relIndex, inf_of_le_left hP]

theorem card_isConj_mul_card_centralizer {G : Type} [Group G] (σ : G) :
    Nat.card {ρ : G // IsConj σ ρ} * Nat.card (Subgroup.centralizer {σ}) = Nat.card G := by
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer,
    ← Nat.card_congr (Equiv.subtypeEquivRight (p := fun ρ => ρ ∈ MulAction.orbit (ConjAct G) σ)
      (q := fun ρ => IsConj σ ρ) fun ρ => by rw [ConjAct.mem_orbit_conjAct, isConj_comm]),
    ← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) σ)

end GroupIndex
