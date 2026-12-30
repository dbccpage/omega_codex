import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.Defs
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.CharacterIndexCount

namespace PadicSections
namespace G

theorem GrdOne2A0Grp_fin {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (l : ℕ) (hl : l.Prime)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (X : Set G) (hXH : X ⊆ H)
    (hfin : Finite {f : H →* Multiplicative (ZMod l) // IsOpen (f.ker : Set H) ∧
      ∀ x : H, (x : G) ∈ X → f x = 1}) :
    IsOpen (powerCommutatorClosureWith l H X : Set G) ∧ (powerCommutatorClosureWith l H X).relIndex H =
      Nat.card {f : H →* Multiplicative (ZMod l) // IsOpen (f.ker : Set H) ∧
        ∀ x : H, (x : G) ∈ X → f x = 1} := by
  classical
  set S0 : Set G := {x | ∃ h ∈ H, x = h ^ l} ∪ {x | ∃ a ∈ H, ∃ b ∈ H, x = a * b * a⁻¹ * b⁻¹} ∪ X
    with hS0
  have hK : powerCommutatorClosureWith l H X = (Subgroup.closure S0).topologicalClosure := rfl
  set K := powerCommutatorClosureWith l H X with hKdef
  have hHc : IsClosed (H : Set G) := H.isClosed_of_isOpen hH
  have hS0H : S0 ⊆ H := by
    rintro x ((⟨h, hh, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | hx)
    · exact H.pow_mem hh l
    · exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
    · exact hXH hx
  have hS0K : S0 ⊆ K := fun x hx => by
    rw [hK]; exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  have hKH : K ≤ H := by
    rw [hK]; exact Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 hS0H) hHc
  have hKc : IsClosed (K : Set G) := by rw [hK]; exact Subgroup.isClosed_topologicalClosure _
  have hpowl : ∀ a : Multiplicative (ZMod l), a ^ l = 1 := fun a => by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hkill : ∀ f : H →* Multiplicative (ZMod l), IsOpen (f.ker : Set H) →
      (∀ x : H, (x : G) ∈ X → f x = 1) → ∀ x : H, (x : G) ∈ K → f x = 1 := by
    intro f hfo hfX
    have hgen : ∀ x ∈ S0, ∀ hx : x ∈ H, f ⟨x, hx⟩ = 1 := by
      rintro x ((⟨h, hh, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | hxX) hx
      · have e : (⟨h ^ l, hx⟩ : H) = ⟨h, hh⟩ ^ l := Subtype.ext (by simp)
        rw [e, map_pow]; exact hpowl _
      · have e : (⟨a * b * a⁻¹ * b⁻¹, hx⟩ : H) =
            ⟨a, ha⟩ * ⟨b, hb⟩ * (⟨a, ha⟩)⁻¹ * (⟨b, hb⟩)⁻¹ := Subtype.ext (by simp)
        rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f ⟨a, ha⟩) (f ⟨b, hb⟩)]
        group
      · exact hfX ⟨x, hx⟩ hxX
    set Kf : Subgroup G := f.ker.map H.subtype with hKf
    have hKfo : IsOpen (Kf : Set G) := by
      rw [hKf, Subgroup.coe_map]
      exact hH.isOpenMap_subtype_val _ hfo
    have hsubsetField : S0 ⊆ Kf := fun x hx =>
      (Subgroup.mem_map).2 ⟨⟨x, hS0H hx⟩, (MonoidHom.mem_ker).2 (hgen x hx _), rfl⟩
    have hKKf : K ≤ Kf := by
      rw [hK]
      exact Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 hsubsetField)
        (Kf.isClosed_of_isOpen hKfo)
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (Subgroup.mem_map).1 (hKKf hx)
    have : y = x := Subtype.ext hyx
    rw [← this]; exact (MonoidHom.mem_ker).1 hy
  have hcnt : ∀ W : Subgroup G, IsOpen (W : Set G) → K ≤ W →
      Nat.card {f : H →* Multiplicative (ZMod l) // (IsOpen (f.ker : Set H) ∧
        ∀ x : H, (x : G) ∈ X → f x = 1) ∧ ∀ x : H, (x : G) ∈ W → f x = 1} = W.relIndex H :=
    fun W hWo hKW => card_characters_trivial_eq_relIndex l hl H hH X W hWo
      (fun h hh => hKW (hS0K (Or.inl (Or.inl ⟨h, hh, rfl⟩))))
      (fun a ha b hb => hKW (hS0K (Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩))))
      (fun x hx => hKW (hS0K (Or.inr hx)))
  have hbound : ∀ W : Subgroup G, IsOpen (W : Set G) → K ≤ W → W.relIndex H ≤
      Nat.card {f : H →* Multiplicative (ZMod l) // IsOpen (f.ker : Set H) ∧
        ∀ x : H, (x : G) ∈ X → f x = 1} := by
    intro W hWo hKW
    rw [← hcnt W hWo hKW]
    refine Nat.card_le_card_of_injective (fun f => ⟨f.1, f.2.1⟩) ?_
    intro f g h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext h
  have hne : ∀ W : Subgroup G, IsOpen (W : Set G) → W.relIndex H ≠ 0 := by
    intro W hWo
    have hWo' : IsOpen ((W.subgroupOf H : Subgroup H) : Set H) := hWo.preimage continuous_subtype_val
    haveI : Finite (H ⧸ W.subgroupOf H) := Subgroup.quotient_finite_of_isOpen' H _ hH hWo'
    exact (Nat.card_pos (α := H ⧸ W.subgroupOf H)).ne'
  let T : Set ℕ := {n | ∃ W : Subgroup G, IsOpen (W : Set G) ∧ K ≤ W ∧ W ≤ H ∧ W.relIndex H = n}
  have hTne : T.Nonempty := ⟨_, H, hH, hKH, le_rfl, rfl⟩
  have hTbdd : BddAbove T := ⟨_, by
    rintro n ⟨W, hWo, hKW, -, rfl⟩; exact hbound W hWo hKW⟩
  obtain ⟨W0, hW0o, hKW0, hW0H, hW0i⟩ := Nat.sSup_mem hTne hTbdd
  have hmin : ∀ W : Subgroup G, IsOpen (W : Set G) → K ≤ W → W0 ≤ W := by
    intro W hWo hKW
    have hW1o : IsOpen ((W0 ⊓ W : Subgroup G) : Set G) := by
      rw [Subgroup.coe_inf]; exact hW0o.inter hWo
    have hle : (W0 ⊓ W).relIndex H ≤ W0.relIndex H := by
      rw [hW0i]
      exact le_csSup hTbdd ⟨W0 ⊓ W, hW1o, le_inf hKW0 hKW, inf_le_left.trans hW0H, rfl⟩
    have hmul := Subgroup.relIndex_mul_relIndex (W0 ⊓ W) W0 H inf_le_left hW0H
    have hne1 := hne _ hW1o
    have hne0 := hne _ hW0o
    have ha : (W0 ⊓ W).relIndex W0 ≠ 0 := fun h0 => hne1 (by rw [← hmul, h0, zero_mul])
    have h1 : (W0 ⊓ W).relIndex W0 = 1 := by
      have hh : (W0 ⊓ W).relIndex W0 * W0.relIndex H ≤ 1 * W0.relIndex H := by
        rw [one_mul, hmul]; exact hle
      exact le_antisymm (Nat.le_of_mul_le_mul_right hh (Nat.pos_of_ne_zero hne0))
        (Nat.one_le_iff_ne_zero.2 ha)
    exact ((Subgroup.relIndex_eq_one).1 h1).trans inf_le_right
  have hKeq : K = W0 := by
    apply le_antisymm hKW0
    have hs := ProfiniteGrp.closedSubgroup_eq_sInf_open (⟨K, hKc⟩ : ClosedSubgroup G)
    change K = sInf {N : Subgroup G | IsOpen (N : Set G) ∧ K ≤ N} at hs
    intro x hx
    rw [hs]
    exact Subgroup.mem_sInf.2 (fun N hN => hmin N hN.1 hN.2 hx)
  have hKo : IsOpen (K : Set G) := by rw [hKeq]; exact hW0o
  refine ⟨hKo, ?_⟩
  rw [← hcnt K hKo le_rfl]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun f =>
    ⟨fun h => h.1, fun h => ⟨h, hkill f h.1 h.2⟩⟩))

theorem GrdOne2A0Grp_holds : PowerCommutatorQuotientCharacterCount := by
  intro G _ _ _ _ _ _ l m hl H hH X hXH hcard
  have hcard' : Nat.card {f : H →* Multiplicative (ZMod l) // IsOpen (f.ker : Set H) ∧
      ∀ x : H, (x : G) ∈ X → f x = 1} = l ^ m := hcard
  have hfin : Finite {f : H →* Multiplicative (ZMod l) // IsOpen (f.ker : Set H) ∧
      ∀ x : H, (x : G) ∈ X → f x = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hcard']; exact pow_ne_zero _ hl.ne_zero)
  obtain ⟨h1, h2⟩ := GrdOne2A0Grp_fin l hl H hH X hXH hfin
  exact ⟨h1, h2.trans hcard'⟩

end G
end PadicSections
