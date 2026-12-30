import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.InertiaProPrimePart

noncomputable section

namespace PadicSections
namespace G

def LadicCongruenceElementEqOne : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (H : Subgroup (HE.GK (RatFunc (ZMod p)))),
    IsOpen (H : Set (HE.GK (RatFunc (ZMod p)))) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (V : H →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((V g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)) →
  ∀ x : H, (∀ N : Subgroup H, IsOpen (N : Set H) → ∃ k : ℕ, Nat.Coprime k l ∧ ∃ n ∈ N, V x ^ k = V n) →
    V x = 1

theorem eq_one_of_inertAt_top₂ {C : Type} [Field C] (g : HE.GK C) (hg : HE.InertAt g ⊤) : g = 1 := by
  ext a
  have h := hg.2 a (ValuationSubring.mem_top _)
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at h
  rcases h with h | h
  · rw [AlgEquiv.one_apply]; exact sub_eq_zero.mp h
  · exact absurd (ValuationSubring.mem_top _) h

theorem pullbackUnramified_of_padicCongruenceImageTrivial (hPL : LadicCongruenceElementEqOne) : PullbackUnramified := by
  intro h1a h1d p l _ _ hpl F K' _ _ _ _ _ hK th a hin H hHo E _ _ _ _ _ V hVc hVi hVl s ta hta hs hinert
  apply hPL p l H hHo E V hVc hVl ⟨th ta, hta⟩
  intro N hN
  set N' : Subgroup (HE.GK K') :=
    { carrier := {g | ∃ h : th g ∈ H, (⟨th g, h⟩ : H) ∈ N}
      one_mem' := ⟨by rw [map_one]; exact H.one_mem, by
        have : (⟨th 1, by rw [map_one]; exact H.one_mem⟩ : H) = 1 := Subtype.ext (map_one th)
        rw [this]; exact N.one_mem⟩
      mul_mem' := by
        rintro g g' ⟨hg, hgN⟩ ⟨hg', hgN'⟩
        refine ⟨by rw [map_mul]; exact H.mul_mem hg hg', ?_⟩
        have : (⟨th (g * g'), by rw [map_mul]; exact H.mul_mem hg hg'⟩ : H) = ⟨th g, hg⟩ * ⟨th g', hg'⟩ :=
          Subtype.ext (map_mul th g g')
        rw [this]; exact N.mul_mem hgN hgN'
      inv_mem' := by
        rintro g ⟨hg, hgN⟩
        refine ⟨by rw [map_inv]; exact H.inv_mem hg, ?_⟩
        have : (⟨th g⁻¹, by rw [map_inv]; exact H.inv_mem hg⟩ : H) = (⟨th g, hg⟩ : H)⁻¹ :=
          Subtype.ext (map_inv th g)
        rw [this]; exact N.inv_mem hgN } with hN'def
  have hN'o : IsOpen (N' : Set (HE.GK K')) := by
    have hHp : IsOpen (th ⁻¹' (H : Set (HE.GK (RatFunc (ZMod p))))) := hin.cont.isOpen_preimage _ hHo
    have hcont : Continuous (fun g : th ⁻¹' (H : Set (HE.GK (RatFunc (ZMod p)))) =>
        (⟨th g.1, g.2⟩ : H)) := Continuous.subtype_mk (hin.cont.comp continuous_subtype_val) _
    have := hHp.isOpenMap_subtype_val _ (hN.preimage hcont)
    convert this using 1
    ext g
    constructor
    · rintro ⟨hg, hgN⟩; exact ⟨⟨g, hg⟩, hgN, rfl⟩
    · rintro ⟨⟨g', hg'⟩, hgN, rfl⟩; exact ⟨hg', hgN⟩
  obtain ⟨z, hzcl, hzpro, k, hk, hkN⟩ := proLPartModOpenSubgroup_holds K' l (Fact.out) ta N' hN'o
  set Hp : Subgroup (HE.GK K') := H.comap th with hHp
  have hHpc : IsClosed (Hp : Set (HE.GK K')) :=
    Subgroup.isClosed_of_isOpen _ (hin.cont.isOpen_preimage _ hHo)
  have hzH : th z ∈ H := by
    have : closure (Subgroup.zpowers ta : Set (HE.GK K')) ⊆ Hp :=
      closure_minimal (Subgroup.zpowers_le.mpr (show ta ∈ Hp from hta)) hHpc
    exact this hzcl
  set C : Set (HE.GK K') :=
    ⋂ a : HE.Cl K', (fun g : HE.GK K' => g a) ⁻¹'
      {b | (b ∈ s ↔ a ∈ s) ∧ (a ∈ s → s.valuation (b - a) < 1)} with hCdef
  have hC : IsClosed C := isClosed_iInter fun a => isClosed_preimage_eval a _
  have hsub : (Subgroup.zpowers ta : Set (HE.GK K')) ⊆ C := by
    intro x hx
    have hxi : x ∈ inertiaSubgroupAtValuationSubring s :=
      (Subgroup.zpowers_le.mpr (show ta ∈ inertiaSubgroupAtValuationSubring s from hinert)) hx
    exact Set.mem_iInter.mpr fun a => ⟨hxi.1 a, hxi.2 a⟩
  have hzC : z ∈ C := closure_minimal hsub hC hzcl
  have hzi : HE.InertAt z s :=
    ⟨fun a => (Set.mem_iInter.mp hzC a).1, fun a ha => (Set.mem_iInter.mp hzC a).2 ha⟩
  have hVz : V ⟨th z, hzH⟩ = 1 := by
    by_cases h1 : th z = 1
    · have : (⟨th z, hzH⟩ : H) = 1 := Subtype.ext h1
      rw [this, map_one]
    · obtain ⟨W, -, hW⟩ := h1a p l (Fact.out) hpl F K' hK th a hin l s z (Fact.out) (Ne.symm hpl) hs
        hzpro hzi h1
      have hWt : W ≠ ⊤ := by
        rintro rfl; exact h1 (eq_one_of_inertAt_top₂ _ hW)
      exact hVi ⟨th z, hzH⟩ W hWt hW
  obtain ⟨hn, hnN⟩ := hkN
  refine ⟨k, hk, (⟨th ((ta ^ k)⁻¹ * z), hn⟩ : H)⁻¹, N.inv_mem hnN, ?_⟩
  have e : (⟨th z, hzH⟩ : H) = (⟨th ta, hta⟩ : H) ^ k * ⟨th ((ta ^ k)⁻¹ * z), hn⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_pow, map_mul, map_inv, map_pow]
    group
  rw [e, map_mul, map_pow] at hVz
  rw [map_inv]
  exact eq_inv_of_mul_eq_one_left hVz

end G
end PadicSections
