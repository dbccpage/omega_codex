import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.ValuationMembership

namespace PadicSections
namespace G
namespace HR

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem unramifiedOff_of_ringEquiv (S : Set (HPlace k L)) (s : L ≃+* L)
    (hk : ∀ c : k, ∃ c' : k, s (algebraMap k L c) = algebraMap k L c')
    (hS : ∀ V ∈ S, ∃ V' ∈ S, V'.1 = V.1.comap s.symm.toRingHom)
    (E E' : IntermediateField L A) (e : E ≃+* E')
    (he : ∀ x : L, e (algebraMap L E x) = algebraMap L E' (s x))
    (hE : twUnramOff k L A S E) : twUnramOff k L A S E' := by
  intro W hW hc hnS
  have he' : ∀ x : L, e.symm (algebraMap L E' x) = algebraMap L E (s.symm x) := by
    intro x; rw [RingEquiv.symm_apply_eq, he, RingEquiv.apply_symm_apply]
  set W' : ValuationSubring E := W.comap e.toRingHom with hW'
  have mW : ∀ y : E, y ∈ W' ↔ e y ∈ W := fun y => ValuationSubring.mem_comap
  have h1 : W' ≠ ⊤ := by
    intro h; apply hW; ext y
    simp only [ValuationSubring.mem_top, iff_true]
    have := (mW (e.symm y)).1 (h ▸ ValuationSubring.mem_top _)
    simpa using this
  have h2 : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W' := by
    intro c; rw [mW, he]; obtain ⟨c', hc'⟩ := hk c; rw [hc']; exact hc c'
  have h3 : ¬ twOverSet k L S E W' := by
    rintro ⟨V, hV, hVe⟩
    obtain ⟨V', hV'S, hV'⟩ := hS V hV
    refine hnS ⟨V', hV'S, ?_⟩
    rw [hV']; ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hVe, ValuationSubring.mem_comap,
      mW, he]
    show _ ↔ algebraMap L E' (s (s.symm x)) ∈ W
    rw [RingEquiv.apply_symm_apply]
  have hI := hE W' h1 h2 h3
  ext σ
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hσ
    let σ' : E ≃ₐ[L] E :=
      { (e.trans σ.toRingEquiv).trans e.symm with
        commutes' := fun x => by
          change e.symm (σ (e (algebraMap L E x))) = algebraMap L E x
          rw [he, σ.commutes, he', RingEquiv.symm_apply_apply] }
    have hσ'e : ∀ y : E, e (σ' y) = σ (e y) := fun y => by
      change e (e.symm (σ (e y))) = σ (e y); simp
    have hmem : σ' ∈ galoisInertiaSet L E W' := by
      refine ⟨fun y => ?_, fun y hy => ?_⟩
      · rw [mW, mW, hσ'e]; exact hσ.1 (e y)
      · have hb := hσ.2 (e y) ((mW y).1 hy)
        rw [valuationSubring_lt_one_iff_inv_notMem] at hb ⊢
        rcases hb with hb | hb
        · left; apply e.injective; rw [map_sub, hσ'e, hb, map_zero]
        · right; rw [mW, map_inv₀, map_sub, hσ'e]; exact hb
    rw [hI] at hmem
    have h1' : σ' = 1 := hmem
    ext y
    have := hσ'e (e.symm y)
    rw [h1'] at this
    simpa using this.symm
  · rintro rfl
    refine ⟨fun _ => Iff.rfl, fun y _ => ?_⟩
    simp

end HR
end G
end PadicSections
