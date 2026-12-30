import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G

theorem exists_finset_card_le_finrank_separating {K X : Type} [Field K] (A : Submodule K (X → K)) [Finite A] :
    ∃ T : Finset X, T.card ≤ Module.finrank K A ∧ ∀ f ∈ A, (∀ t ∈ T, f t = 0) → f = 0 := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hfin : Module.Finite K A := Module.Finite.of_finite
  let Sep : Finset X → Prop := fun T => ∀ f ∈ A, (∀ t ∈ T, f t = 0) → f = 0
  have hex : ∃ n, ∃ T : Finset X, T.card = n ∧ Sep T := by
    let pick : A → Finset X := fun f =>
      if h : f.1 = 0 then ∅ else {Classical.choose (Function.ne_iff.1 h)}
    refine ⟨_, Finset.univ.biUnion pick, rfl, ?_⟩
    intro f hf hz
    by_contra h
    have hmem : Classical.choose (Function.ne_iff.1 h) ∈ Finset.univ.biUnion pick := by
      rw [Finset.mem_biUnion]
      refine ⟨⟨f, hf⟩, Finset.mem_univ _, ?_⟩
      simp only [pick, dif_neg h, Finset.mem_singleton]
    exact Classical.choose_spec (Function.ne_iff.1 h) (hz _ hmem)
  obtain ⟨T, hTc, hT⟩ := Nat.find_spec hex
  refine ⟨T, ?_, hT⟩
  have hmin : ∀ t ∈ T, ∃ f ∈ A, (∀ s ∈ T.erase t, f s = 0) ∧ f ≠ 0 := by
    intro t ht
    have hlt : (T.erase t).card < Nat.find hex := by
      rw [← hTc]; exact Finset.card_erase_lt_of_mem ht
    have hn := Nat.find_min hex hlt
    by_contra hno
    push Not at hno
    exact hn ⟨T.erase t, rfl, hno⟩
  choose F hFA hFz hF0 using hmin
  have hFt : ∀ t (ht : t ∈ T), F t ht t ≠ 0 := by
    intro t ht h0
    apply hF0 t ht
    apply hT _ (hFA t ht)
    intro s hs
    by_cases hst : s = t
    · rw [hst]; exact h0
    · exact hFz t ht s (Finset.mem_erase.2 ⟨hst, hs⟩)
  let g : T → A := fun t => ⟨F t.1 t.2, hFA t.1 t.2⟩
  have hli : LinearIndependent K g := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h1 := congrArg (fun v : A => (v : X → K) i.1) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · exact (mul_eq_zero.1 h1).resolve_right (hFt i.1 i.2)
    · intro j _ hji
      have : i.1 ∈ T.erase j.1 := Finset.mem_erase.2 ⟨fun h => hji (Subtype.ext h).symm, i.2⟩
      simp [g, hFz j.1 j.2 i.1 this]
    · intro h; exact absurd hi h
  have := hli.fintype_card_le_finrank
  simpa using this

theorem exists_elements_separating_characters {l : ℕ} [hl : Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (hd : CgD l (⊤ : Subgroup G) d) :
    ∃ x : Fin d → G, ∀ χ₁ χ₂ : CgChar l (⊤ : Subgroup G),
      (∀ i, χ₁.1 ⟨x i, Subgroup.mem_top _⟩ = χ₂.1 ⟨x i, Subgroup.mem_top _⟩) → χ₁ = χ₂ := by
  classical
  let ev : CgChar l (⊤ : Subgroup G) → (G → ZMod l) :=
    fun χ g => Multiplicative.toAdd (χ.1 ⟨g, Subgroup.mem_top g⟩)
  have hev : Function.Injective ev := by
    intro χ₁ χ₂ h
    apply Subtype.ext
    ext ⟨g, hg⟩
    have := congrFun h g
    exact this
  let A : Submodule (ZMod l) (G → ZMod l) :=
    { carrier := Set.range ev
      add_mem' := by
        rintro _ _ ⟨χ₁, rfl⟩ ⟨χ₂, rfl⟩
        refine ⟨⟨χ₁.1 * χ₂.1, ?_⟩, ?_⟩
        · apply Subgroup.isOpen_mono (H₁ := χ₁.1.ker ⊓ χ₂.1.ker)
          · intro g hg
            simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hg ⊢
            simp [hg.1, hg.2]
          · exact χ₁.2.inter χ₂.2
        · funext g; simp [ev]
      zero_mem' := by
        refine ⟨⟨1, ?_⟩, ?_⟩
        · have : ((1 : (⊤ : Subgroup G) →* Multiplicative (ZMod l)).ker : Set (⊤ : Subgroup G)) =
              Set.univ := by ext; simp
          rw [this]; exact isOpen_univ
        · funext g; simp [ev]
      smul_mem' := by
        rintro c _ ⟨χ, rfl⟩
        refine ⟨⟨χ.1 ^ c.val, ?_⟩, ?_⟩
        · apply Subgroup.isOpen_mono (H₁ := χ.1.ker)
          · intro g hg
            simp only [MonoidHom.mem_ker] at hg ⊢
            simp [hg]
          · exact χ.2
        · funext g
          simp only [ev, MonoidHom.pow_apply, toAdd_pow, Pi.smul_apply, smul_eq_mul]
          rw [nsmul_eq_mul, ZMod.natCast_zmod_val] }
  have hcardC : Nat.card (CgChar l (⊤ : Subgroup G)) = l ^ d := hd
  have hfinC : Finite (CgChar l (⊤ : Subgroup G)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardC]; exact pow_ne_zero _ hl.out.ne_zero)
  have hAfin : Finite A := (Set.finite_range ev).to_subtype
  have hAcard : Nat.card A = l ^ d := by
    rw [← hcardC]
    exact Nat.card_range_of_injective hev
  have hrank : Module.finrank (ZMod l) A = d := by
    have hmf : Module.Finite (ZMod l) A := Module.Finite.of_finite
    have h := Module.natCard_eq_pow_finrank (K := ZMod l) (V := A)
    rw [hAcard, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hl.out.two_le h).symm
  obtain ⟨T, hTc, hT⟩ := exists_finset_card_le_finrank_separating A
  rw [hrank] at hTc
  let x : Fin d → G := fun i =>
    if h : i.1 < T.card then (T.equivFin.symm ⟨i.1, h⟩ : G) else 1
  refine ⟨x, fun χ₁ χ₂ h => hev ?_⟩
  have hsub : ev χ₁ - ev χ₂ ∈ A := A.sub_mem ⟨χ₁, rfl⟩ ⟨χ₂, rfl⟩
  have h0 := hT _ hsub (fun t ht => by
    let k := T.equivFin ⟨t, ht⟩
    have hk : x ⟨k.1, lt_of_lt_of_le k.2 hTc⟩ = t := by
      simp only [x, dif_pos k.2]
      simp [k]
    have := h ⟨k.1, lt_of_lt_of_le k.2 hTc⟩
    rw [hk] at this
    simp only [Pi.sub_apply, ev]
    rw [this, sub_self])
  exact sub_eq_zero.1 h0

end G
end PadicSections
