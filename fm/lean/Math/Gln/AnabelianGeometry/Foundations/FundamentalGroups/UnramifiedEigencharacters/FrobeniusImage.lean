import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedEigencharacters.KummerUniqueness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedEigencharacters.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerFrobenius.LayerRestriction

noncomputable section

namespace PadicSections
namespace G

open B

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem isKummerCharacter_frobenius_image (hb : twBase k L A l) (z : ℕ → k) (hz : twRoots k l z) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (hF : twFrob Q ph)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hst : ptStab H ph) (c : ℕ) (ch : H →* Multiplicative (ZMod (l ^ c)))
    (heig : ∀ g g' : H, twIsConj ph (g : towerGaloisGroup₂ k L A l S) (g' : towerGaloisGroup₂ k L A l S) → ch g' = ch g ^ Q)
    (f : towerLayerField H) (hrel : IsLayerKummerCharacter z c H f ch) :
    IsLayerKummerCharacter z c H (restrictAutToLayer H ph hst f) ch := by
  haveI : NeZero (l ^ c) := ⟨pow_ne_zero _ hb.2.2.2.2.1.ne_zero⟩
  intro g y' hy'
  replace hy' : y' ^ (l ^ c) = ph (f : twT k L A l S) := hy'
  have hg0H : frobeniusInvConj ph hF.2.1 g ∈ H := frobeniusInvConj_mem hb ph hF.2.1 H hH hst g g.2
  set g0 : H := ⟨frobeniusInvConj ph hF.2.1 g, hg0H⟩ with hg0
  have hconj : twIsConj ph (g0 : towerGaloisGroup₂ k L A l S) g := twIsConj_frobeniusInvConj ph hF.2.1 g
  have hy : (ph.symm y') ^ (l ^ c) = (f : twT k L A l S) := by
    rw [← map_pow, hy', RingEquiv.symm_apply_apply]
  have e1 := hrel g0 (ph.symm y') hy
  have e2 := heig g0 g hconj
  set z' := algebraMap L (twT k L A l S) (algebraMap k L (z c)) with hz'
  set a := (Multiplicative.toAdd (ch g0)).val with ha
  have hz1 : z' ^ (l ^ c) = 1 := by
    rw [hz', ← map_pow, ← map_pow, (hz c).1.pow_eq_one, map_one, map_one]
  have hbv : (Multiplicative.toAdd (ch g)).val = (Q * a) % (l ^ c) := by
    have h3 : Multiplicative.toAdd (ch g) = ((Q * a : ℕ) : ZMod (l ^ c)) := by
      rw [e2, toAdd_pow, nsmul_eq_mul, ha, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [h3, ZMod.val_natCast]
  calc (g : towerGaloisGroup₂ k L A l S) y' = ph ((g0 : towerGaloisGroup₂ k L A l S) (ph.symm y')) := hconj y'
    _ = ph (z' ^ a * ph.symm y') := by rw [e1]
    _ = (ph z') ^ a * y' := by rw [map_mul, map_pow, RingEquiv.apply_symm_apply]
    _ = z' ^ (Q * a) * y' := by rw [hz', hF.2.2.2.1, ← pow_mul]
    _ = z' ^ (Multiplicative.toAdd (ch g)).val * y' := by rw [hbv, ← pow_eq_pow_mod _ hz1]

end G
end PadicSections

end
