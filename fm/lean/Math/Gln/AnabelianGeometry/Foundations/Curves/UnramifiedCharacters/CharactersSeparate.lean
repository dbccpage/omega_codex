import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.GroupPart

namespace PadicSections
namespace G

theorem GrdOne2A0Sep_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (l : ℕ) (hl : l.Prime)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (X : Set G) (hXH : X ⊆ H)
    (hfin : Finite {f : H →* Multiplicative (ZMod l) // IsOpen (f.ker : Set H) ∧
      ∀ x : H, (x : G) ∈ X → f x = 1}) (σ : G) (hσ : σ ∈ H)
    (hall : ∀ f : H →* Multiplicative (ZMod l), IsOpen (f.ker : Set H) →
      (∀ x : H, (x : G) ∈ X → f x = 1) → f ⟨σ, hσ⟩ = 1) :
    σ ∈ powerCommutatorClosureWith l H X := by
  classical
  obtain ⟨hKo, -⟩ := GrdOne2A0Grp_fin l hl H hH X hXH hfin
  set K := powerCommutatorClosureWith l H X with hKdef
  have hgen : ∀ x, x ∈ ({x | ∃ h ∈ H, x = h ^ l} ∪
      {x | ∃ a ∈ H, ∃ b ∈ H, x = a * b * a⁻¹ * b⁻¹} ∪ X) → x ∈ K := fun x hx =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  have hHc : IsClosed (H : Set G) := H.isClosed_of_isOpen hH
  have hKH : K ≤ H := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) hHc
    rintro x ((⟨h, hh, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | hx)
    · exact H.pow_mem hh l
    · exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
    · exact hXH hx
  set V := K ⊔ Subgroup.zpowers σ with hVdef
  have hKV : K ≤ V := le_sup_left
  have hVo : IsOpen (V : Set G) := Subgroup.isOpen_mono hKV hKo
  have hVH : V ≤ H := sup_le hKH ((Subgroup.zpowers_le).2 hσ)
  have hcK := card_characters_trivial_eq_relIndex l hl H hH X K hKo
    (fun h hh => hgen _ (Or.inl (Or.inl ⟨h, hh, rfl⟩)))
    (fun a ha b hb => hgen _ (Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩)))
    (fun x hx => hgen _ (Or.inr hx))
  have hcV := card_characters_trivial_eq_relIndex l hl H hH X V hVo
    (fun h hh => hKV (hgen _ (Or.inl (Or.inl ⟨h, hh, rfl⟩))))
    (fun a ha b hb => hKV (hgen _ (Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩))))
    (fun x hx => hKV (hgen _ (Or.inr hx)))
  have hup : ∀ f : H →* Multiplicative (ZMod l), IsOpen (f.ker : Set H) →
      (∀ x : H, (x : G) ∈ X → f x = 1) → (∀ x : H, (x : G) ∈ K → f x = 1) →
      ∀ x : H, (x : G) ∈ V → f x = 1 := by
    intro f hfo hfX hfK
    set Kf : Subgroup G := f.ker.map H.subtype with hKf
    have hKKf : K ≤ Kf := fun x hx =>
      (Subgroup.mem_map).2 ⟨⟨x, hKH hx⟩, (MonoidHom.mem_ker).2 (hfK ⟨x, hKH hx⟩ hx), rfl⟩
    have hσKf : σ ∈ Kf :=
      (Subgroup.mem_map).2 ⟨⟨σ, hσ⟩, (MonoidHom.mem_ker).2 (hall f hfo hfX), rfl⟩
    have hVKf : V ≤ Kf := sup_le hKKf ((Subgroup.zpowers_le).2 hσKf)
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (Subgroup.mem_map).1 (hVKf hx)
    have : y = x := Subtype.ext hyx
    rw [← this]; exact (MonoidHom.mem_ker).1 hy
  have heq : K.relIndex H = V.relIndex H := by
    rw [← hcK, ← hcV]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun f =>
      ⟨fun h => ⟨h.1, hup f h.1.1 h.1.2 h.2⟩, fun h => ⟨h.1, fun x hx => h.2 x (hKV hx)⟩⟩))
  have hne : V.relIndex H ≠ 0 := by
    have hVo' : IsOpen ((V.subgroupOf H : Subgroup H) : Set H) :=
      hVo.preimage continuous_subtype_val
    haveI : Finite (H ⧸ V.subgroupOf H) := Subgroup.quotient_finite_of_isOpen' H _ hH hVo'
    exact (Nat.card_pos (α := H ⧸ V.subgroupOf H)).ne'
  have hmul := Subgroup.relIndex_mul_relIndex K V H hKV hVH
  have h1 : K.relIndex V = 1 := by
    rw [heq] at hmul
    have h2 : K.relIndex V * V.relIndex H = 1 * V.relIndex H := by rw [one_mul]; exact hmul
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) h2
  exact (Subgroup.relIndex_eq_one).1 h1 (Subgroup.mem_sup_right (Subgroup.mem_zpowers σ))

end G
end PadicSections
