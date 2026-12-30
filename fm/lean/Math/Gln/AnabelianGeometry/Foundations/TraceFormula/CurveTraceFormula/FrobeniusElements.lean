import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.PartStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteFixedPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.FrobeniusPullback

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusElementExistence₃

open B PadicSections.G.CurveTraceFormula

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem q_ne_one {S : Set (HPlace k L)} {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S}
    (hF : twFrob Q ph) : Q ≠ 1 := by
  obtain ⟨d, hd, hQ⟩ := hF.1
  intro h
  rw [hQ] at h
  rcases Nat.pow_eq_one.1 h with h | h
  · exact CharP.ringChar_ne_one h
  · omega

theorem q_ne_zero {S : Set (HPlace k L)} {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S}
    (hF : twFrob Q ph) : Q ≠ 0 := by
  intro h
  have := hF.2.2.2.1 0
  rw [h, pow_zero] at this
  simp at this

theorem exists_lies_and_keeps_of_fixesPlace (hb : twBase k L A l) {S : Set (HPlace k L)} {Q : ℕ}
    (ph : twT k L A l S ≃+* twT k L A l S) (hF : twFrob Q ph) (x : HPlace k L) :
    ∃ (W : towerPlace k L A l S) (g : towerGaloisGroup₂ k L A l S),
      phFix ph x → lies W x ∧ keeps ph g W := by
  have : IsAlgClosed k := hb.1
  obtain ⟨W0, hW0⟩ := exists_towerPlace_comap_eq (A := A) (l := l) S x
  by_cases hx : phFix ph x
  swap
  · exact ⟨W0, 1, fun h => absurd h hx⟩
  have hQ0 : 0 < Q := Nat.pos_of_ne_zero (q_ne_zero hF)
  have hmem : ∀ y : L, algebraMap L (twT k L A l S) y ∈ W0.1 ↔ y ∈ x.1 := by
    intro y
    rw [← hW0]; exact Iff.rfl
  let Wp : towerPlace k L A l S := ⟨W0.1.comap ph.symm.toRingHom,
    valuationSubring_comap_ringEquiv_ne_top₂ ph.symm W0.1 W0.2.1, fun c => by
      obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hQ0
      show ph.symm (algebraMap L _ (algebraMap k L c)) ∈ W0.1
      have e : ph (algebraMap L _ (algebraMap k L d)) = algebraMap L _ (algebraMap k L c) := by
        rw [hF.2.2.2.1 d, ← map_pow, ← map_pow, hd]
      rw [← e, RingEquiv.symm_apply_apply]
      exact W0.2.2 d⟩
  have hWp : Wp.1.comap (algebraMap L _) = x.1 := by
    ext y
    obtain ⟨y', hy'⟩ := hF.2.2.1 y
    show ph.symm (algebraMap L _ y) ∈ W0.1 ↔ y ∈ x.1
    rw [hy', hmem]
    apply hx y' y
    rw [← hy', RingEquiv.apply_symm_apply]
  obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l S hb Wp W0 (hWp.trans hW0.symm)
  refine ⟨W0, g, fun _ => ⟨hW0, fun a => ?_⟩⟩
  rw [hg (g (ph a)), AlgEquiv.symm_apply_apply]
  show ph.symm (ph a) ∈ W0.1 ↔ a ∈ W0.1
  rw [RingEquiv.symm_apply_apply]

end FrobeniusElementExistence₃

open FrobeniusElementExistence₃ in
theorem fixedPlacesFiniteFrobenius_holds : PadicSections.G.TraceFormulaParts.FirstPartProposition := by
  intro k L A _ _ _ _ _ l _ S O _ _ _ _ _ R _ _ _ _ Q ph ρ Φ hH
  obtain ⟨hk, -, hLf, hA, hAlg, hl0, -, -, hF, -, -⟩ := hH
  have := hk
  have hb : twBase k L A l := ⟨hk, hLf, hA, hAlg, Fact.out, hl0⟩
  refine ⟨?_, ?_⟩
  · exact (FixedPlacesFinite₂.fix_finite hLf ph Q (q_ne_one hF) hF.2.1 hF.2.2.2.1 hF.2.2.2.2.1).subset
      (fun x hx => hx.2)
  · have h := fun x => exists_lies_and_keeps_of_fixesPlace hb ph hF x
    choose W gx hW using h
    exact ⟨W, gx, fun x _ hx => hW x hx⟩

end G
end PadicSections
