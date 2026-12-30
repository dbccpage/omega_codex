import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.SplittingRamificationStatement
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.CyclicStatement

noncomputable section

namespace PadicSections
namespace G

theorem nf0DenLRed_inert {K : Type} [Field K] (g x : HE.GK K) (w : ValuationSubring (HE.Cl K))
    (hg : HE.FrobAt g w) (hx : HE.FrobAt x w) : HE.InertAt (g⁻¹ * x) w := by
  have hgi : ∀ b, g⁻¹ b ∈ w ↔ b ∈ w := fun b => by
    have := hg.1 (g⁻¹ b)
    rw [show g (g⁻¹ b) = b from by simp] at this
    exact this.symm
  refine ⟨fun a => by rw [AlgEquiv.mul_apply, hgi, hx.1], fun a ha => ?_⟩
  rw [AlgEquiv.mul_apply]
  set y := g⁻¹ (x a) - a with hy
  have hxa : x a ∈ w := (hx.1 a).2 ha
  have hyw : y ∈ w := w.sub_mem ((hgi _).2 hxa) ha
  have hgy : g y = x a - g a := by simp [hy]
  have hlt : w.valuation (g y) < 1 := by
    rw [hgy, show x a - g a = (x a - a ^ Nat.card (IsLocalRing.ResidueField (HE.below w))) -
      (g a - a ^ Nat.card (IsLocalRing.ResidueField (HE.below w))) by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hx.2 a ha) (hg.2 a ha))
  by_contra hne
  have hle : w.valuation y ≤ 1 := (w.valuation_le_one_iff y).2 hyw
  have h1 : w.valuation y = 1 := le_antisymm hle (not_lt.1 hne)
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  have hyi : y⁻¹ ∈ w := (w.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
  have hgyi : (g y)⁻¹ ∈ w := by
    have := (hg.1 y⁻¹).2 hyi; rwa [map_inv₀] at this
  have hgy0 : g y ≠ 0 := by simpa using hy0
  have hv0 : w.valuation (g y) ≠ 0 := by simpa using hgy0
  have := (w.valuation_le_one_iff _).2 hgyi
  rw [map_inv₀] at this
  have h2 : 1 ≤ w.valuation (g y) := by
    by_contra hc
    push Not at hc
    exact absurd this (not_le.2 (one_lt_inv₀ (zero_lt_iff.2 hv0) |>.2 hc))
  exact absurd hlt (not_lt.2 h2)

def Nf0DenFrob : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : Subgroup (HE.GK K)), IsOpen (N : Set (HE.GK K)) →
    N.Normal → ∀ (h : HE.GK K) (S : Set (ValuationSubring K)), S.Finite →
    ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u ∉ S ∧ ∃ j : ℕ, 1 ≤ j ∧
      ∀ g : HE.GK K, HE.FrobAt g u → h⁻¹ * g ^ j ∈ N

theorem nf0DenFrob_of (hC : Nf0Cyc) (hR : Nf0Ram) : Nf0DenFrob := by
  intro K _ _ N hN hNn h S hS
  obtain ⟨T, hT, hTR⟩ := hR K N hN hNn
  have hcyc : ∀ g ∈ N ⊔ Subgroup.zpowers h, ∃ k : ℤ, h ^ k * g ∈ N := by
    intro g hg
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
    obtain ⟨n, hn, z, hz, rfl⟩ := hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    refine ⟨-k, ?_⟩
    have := hNn.conj_mem n hn (h ^ (-k))
    simpa [zpow_neg, mul_assoc] using this
  obtain ⟨w, hw, hwT, x, -, hxF, j, hj, hxj⟩ := hC K (N ⊔ Subgroup.zpowers h) N hN le_sup_left
    (fun g _ y hy => hNn.conj_mem y hy g) h (Subgroup.mem_sup_right (Subgroup.mem_zpowers h))
    hcyc (T ∪ S) (hT.union hS)
  refine ⟨w, hw, fun h' => hwT (Or.inr h'), j, hj, fun g hg => ?_⟩
  have hi : g⁻¹ * x ∈ N := hTR w hw (fun h' => hwT (Or.inl h')) _ (nf0DenLRed_inert g x w hg hxF)
  have := hNn
  have e1 : (g : HE.GK K ⧸ N) = (x : HE.GK K ⧸ N) := by
    rw [QuotientGroup.eq]; exact hi
  rw [← QuotientGroup.eq_one_iff] at hxj ⊢
  simpa [e1] using hxj

theorem nf0DenL_of_frob (hF : Nf0DenFrob) : Nf0DenL := by
  intro l n hl hn K _ _ E _ _ _ _ _ _ E' _ _ _ _ _ _ π π' c c' S hH
  refine ⟨⊤, isOpen_univ, inferInstance, ?_⟩
  intro N hN hNn g _
  obtain ⟨u, hu, huS, j, hj, hu'⟩ := hF K N hN hNn g S hH.2.2.2.2.2.2.2.1
  obtain ⟨t, be, hFr, hMt⟩ := hH.2.2.2.2.2.2.2.2 u hu huS
  refine ⟨(t, be, GenusZeroNumberField.nrm u), ⟨u, hu, huS, hFr, rfl, hMt⟩, j, hj, 1, ?_, ?_⟩
  · exact ⟨1, 1, map_one _, map_one _, fun x _ => by simp, fun x _ => by simp⟩
  · simpa using hu' t hFr

theorem nf0DenL_of (hC : Nf0Cyc) (hR : Nf0Ram) : Nf0DenL := nf0DenL_of_frob (nf0DenFrob_of hC hR)

end G
end PadicSections
