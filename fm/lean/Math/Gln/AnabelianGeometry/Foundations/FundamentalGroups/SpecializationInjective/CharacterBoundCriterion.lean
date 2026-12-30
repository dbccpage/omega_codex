import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.Frattini

noncomputable section

namespace PadicSections
namespace G

theorem injective_of_card_characters_le (l : ℕ) (hl : l.Prime) {G' G : Type} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] [CompactSpace G'] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G]
    (hsep : ∀ g : G', g ≠ 1 → ∃ N : Subgroup G', N.Normal ∧ IsOpen (N : Set G') ∧ g ∉ N ∧
      ∃ a : ℕ, N.index = l ^ a)
    (ρ : G' →* G) (hc : Continuous ρ) (hs : Function.Surjective ρ)
    (hcnt : ∀ (H : Subgroup G') (Hb : Subgroup G), IsOpen (H : Set G') → IsOpen (Hb : Set G) →
      H.index = Hb.index →
      Finite {f : H →* Multiplicative (ZMod l) | IsOpen (f.ker : Set H)} ∧
      Nat.card {f : H →* Multiplicative (ZMod l) | IsOpen (f.ker : Set H)} ≤
        Nat.card {f : Hb →* Multiplicative (ZMod l) | IsOpen (f.ker : Set Hb)}) :
    Function.Injective ρ := by
  have hK : ρ.ker = ⊥ := by
    apply closed_kernel_frattini_step l hl G' hsep ρ.ker
    intro H hHo hKH f hfo k hk
    let Hb : Subgroup G := H.map ρ
    have hcm : Hb.comap ρ = H := by
      rw [Subgroup.comap_map_eq]; exact sup_eq_left.2 hKH
    have hidx : H.index = Hb.index := by
      have := Subgroup.index_comap_of_surjective Hb hs
      rw [hcm] at this; exact this
    have : Finite (G' ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
    have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : Hb.FiniteIndex := ⟨by rw [← hidx]; exact Subgroup.FiniteIndex.index_ne_zero⟩
    have hHc : IsClosed (H : Set G') := Subgroup.isClosed_of_isOpen H hHo
    have hHbc : IsClosed (Hb : Set G) := by
      rw [Subgroup.coe_map]; exact (hHc.isCompact.image hc).isClosed
    have hHbo : IsOpen (Hb : Set G) := Subgroup.isOpen_of_isClosed_of_finiteIndex Hb hHbc
    obtain ⟨hfinH, hcle⟩ := hcnt H Hb hHo hHbo hidx
    let ρH : H →* Hb := (ρ.comp H.subtype).codRestrict Hb (fun x => ⟨x, x.2, rfl⟩)
    have hρHs : Function.Surjective ρH := by
      rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hρHc : Continuous ρH :=
      Continuous.subtype_mk (hc.comp continuous_subtype_val) _
    let Φ : {f : Hb →* Multiplicative (ZMod l) | IsOpen (f.ker : Set Hb)} →
        {f : H →* Multiplicative (ZMod l) | IsOpen (f.ker : Set H)} :=
      fun f => ⟨f.1.comp ρH, by
        show IsOpen ((f.1.comp ρH).ker : Set H)
        rw [← MonoidHom.comap_ker, Subgroup.coe_comap]
        exact (f.2 : IsOpen (f.1.ker : Set Hb)).preimage hρHc⟩
    have hΦi : Function.Injective Φ := by
      intro f f' h
      apply Subtype.ext
      have h2 : f.1.comp ρH = f'.1.comp ρH := congrArg Subtype.val h
      exact (MonoidHom.cancel_right hρHs).1 h2
    have hΦb := hΦi.bijective_of_nat_card_le hcle
    obtain ⟨f', hf'⟩ := hΦb.2 ⟨f, hfo⟩
    have e1 : f ⟨k, hKH hk⟩ = f'.1 (ρH ⟨k, hKH hk⟩) := by
      have := congrArg (fun u => u.1 ⟨k, hKH hk⟩) hf'
      exact this.symm
    have e2 : ρH ⟨k, hKH hk⟩ = 1 := Subtype.ext (MonoidHom.mem_ker.1 hk)
    rw [e1, e2, map_one]
  exact (MonoidHom.ker_eq_bot_iff ρ).1 hK

end G
end PadicSections
