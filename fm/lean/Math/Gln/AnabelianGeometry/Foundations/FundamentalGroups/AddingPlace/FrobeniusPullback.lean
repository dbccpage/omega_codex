import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceTranslate
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.Statement

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem ringEquiv_trans_one_toRingEquiv {S : Set (HPlace k L)} (φ : twT k L A l S ≃+* twT k L A l S) :
    φ.trans (1 : towerGaloisGroup₂ k L A l S).toRingEquiv = φ := by
  ext a; rfl

theorem valuationSubring_comap_ringEquiv_ne_top₂ {E : Type} [Field E] (φ : E ≃+* E) (W : ValuationSubring E)
    (h : W ≠ ⊤) : W.comap φ.toRingHom ≠ ⊤ := by
  intro h'
  apply h
  ext a
  refine ⟨fun _ => ValuationSubring.mem_top a, fun _ => ?_⟩
  have : φ.symm a ∈ W.comap φ.toRingHom := h' ▸ ValuationSubring.mem_top _
  simpa using this

def towerPlaceFrobeniusPullback {S : Set (HPlace k L)} {Q : ℕ} (φ : twT k L A l S ≃+* twT k L A l S)
    (hφ : twFrob Q φ) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap φ.toRingHom, valuationSubring_comap_ringEquiv_ne_top₂ φ W.1 W.2.1, fun c => by
    show φ (algebraMap L _ (algebraMap k L c)) ∈ W.1
    rw [hφ.2.2.2.1 c]; exact W.1.pow_mem (W.2.2 c) Q⟩

theorem exists_place_over_fixed_by_pow_trans (hPF : frobeniusPowFixesPlace) (hTr : TowerTransitiveOnPlaces) (hC : frobeniusConjIsHomeomorph)
    {S : Set (HPlace k L)} {Q : ℕ} (ph : twT k L A l S ≃+* twT k L A l S)
    (hT : twTowHyp k L A l S) (hF : ∀ n, 1 ≤ n → twFrob (Q ^ n) (ph ^ n)) (x : HPlace k L) :
    ∃ (n : ℕ) (ga : towerGaloisGroup₂ k L A l S) (W0 : towerPlace k L A l S), 1 ≤ n ∧
      W0.1.comap (algebraMap L _) = x.1 ∧
      W0.1.comap ((ph ^ n).trans ga.toRingEquiv).toRingHom = W0.1 := by
  obtain ⟨n, hn, hfix⟩ := hPF k L A l S Q ph hT (hF 1 (le_refl 1) |> fun h => by simpa using h) x
  have hFn := hF n hn
  obtain ⟨W0, hW0⟩ := exists_towerPlace_comap_eq (A := A) (l := l) S x
  let W1 := towerPlaceFrobeniusPullback (ph ^ n) hFn W0
  have hW1 : W1.1.comap (algebraMap L _) = W0.1.comap (algebraMap L _) := by
    rw [hW0]; ext y
    obtain ⟨y', hy'⟩ := hFn.2.1 y
    show (ph ^ n) (algebraMap L _ y) ∈ W0.1 ↔ y ∈ x.1
    rw [hy', hfix y y' hy']
    show algebraMap L _ y' ∈ W0.1.comap (algebraMap L _) ↔ _
    rw [hW0]
    exact Iff.rfl
  obtain ⟨g, hg⟩ := hTr k L A l S (twTowHyp_twBase hT) W0 W1 hW1.symm
  obtain ⟨c, hc⟩ := hC k L A l S (Q ^ n) (ph ^ n) hT hFn
  refine ⟨n, c g, W0, hn, hW0, ?_⟩
  ext b
  show (c g) ((ph ^ n) b) ∈ W0.1 ↔ b ∈ W0.1
  rw [hc g, RingEquiv.symm_apply_apply]
  have := hg (g b)
  rw [AlgEquiv.symm_apply_apply] at this
  exact this

end

end G
end PadicSections

end
