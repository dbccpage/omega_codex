import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCharacters.DualGroupCard

namespace PadicSections
namespace G

theorem card_characters_trivial_eq_relIndex {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (l : ℕ) (hl : l.Prime) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (X : Set G) (V : Subgroup G) (hVo : IsOpen (V : Set G))
    (hP : ∀ h ∈ H, h ^ l ∈ V) (hC : ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ V) (hX : X ⊆ V) :
    Nat.card {f : H →* Multiplicative (ZMod l) // (IsOpen (f.ker : Set H) ∧
      ∀ x : H, (x : G) ∈ X → f x = 1) ∧ ∀ x : H, (x : G) ∈ V → f x = 1} = V.relIndex H := by
  have hn : (V.subgroupOf H).Normal := by
    refine ⟨fun v hv h => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hv ⊢
    have e : ((h * v * h⁻¹ : H) : G) = ((h : G) * v * (h : G)⁻¹ * (v : G)⁻¹) * v := by
      push_cast; group
    rw [e]
    exact V.mul_mem (hC h h.2 v v.2) hv
  have hVo' : IsOpen ((V.subgroupOf H : Subgroup H) : Set H) := hVo.preimage continuous_subtype_val
  haveI : Finite (H ⧸ V.subgroupOf H) := Subgroup.quotient_finite_of_isOpen' H _ hH hVo'
  have hc : ∀ a b : H ⧸ V.subgroupOf H, a * b = b * a := by
    intro a b
    induction a using QuotientGroup.induction_on with
    | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have e : (((a * b)⁻¹ * (b * a) : H) : G) =
        (b : G)⁻¹ * (a : G)⁻¹ * ((b : G)⁻¹)⁻¹ * ((a : G)⁻¹)⁻¹ := by
      push_cast; group
    rw [e]
    exact hC _ (H.inv_mem b.2) _ (H.inv_mem a.2)
  have he : ∀ a : H ⧸ V.subgroupOf H, a ^ l = 1 := by
    intro a
    induction a using QuotientGroup.induction_on with
    | H a =>
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    push_cast
    exact hP _ a.2
  have hd := GrdOne2A0Dual_card (Q := H ⧸ V.subgroupOf H) l hl hc he
  have eq : {f : H →* Multiplicative (ZMod l) // (IsOpen (f.ker : Set H) ∧
      ∀ x : H, (x : G) ∈ X → f x = 1) ∧ ∀ x : H, (x : G) ∈ V → f x = 1} ≃
      (H ⧸ V.subgroupOf H →* Multiplicative (ZMod l)) :=
    { toFun := fun f => QuotientGroup.lift (V.subgroupOf H) f.1
        (fun x hx => (MonoidHom.mem_ker).2 (f.2.2 x hx))
      invFun := fun φ => ⟨φ.comp (QuotientGroup.mk' (V.subgroupOf H)),
        ⟨Subgroup.isOpen_mono (fun x hx => by
            rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
              (QuotientGroup.eq_one_iff x).2 hx, map_one]) hVo',
          fun x hx => by
            rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
              (QuotientGroup.eq_one_iff x).2 (hX hx), map_one]⟩,
        fun x hx => by
          rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff x).2 hx, map_one]⟩
      left_inv := fun f => by
        apply Subtype.ext
        ext x
        rfl
      right_inv := fun φ => by
        ext q
        rfl }
  rw [Nat.card_congr eq, hd]
  rfl

end G
end PadicSections
