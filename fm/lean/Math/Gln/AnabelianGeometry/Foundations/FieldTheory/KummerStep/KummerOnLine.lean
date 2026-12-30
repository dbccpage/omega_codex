import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerStep.Exponents

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR PrimeIndexKummerExtension ReducedKummerIrreducibility TowerCharacterKummerExponents MoebiusChainField ChainFixerTower Polynomial

theorem towerCharacterIsKummer_of (hKu : ChainFixerCharacterIsKummer) : TowerCharacterIsKummer := by
  intro K _ l n a hl hl0 hn ha ζ hζ χ hko
  set z : AlgebraicClosure (RatFunc (HE.Cl K)) :=
    algebraMap (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) RatFunc.X with hzdef
  have hfx : ∀ σ : MarkedLineGaloisGroup l a, σ ∈ fx l a z := fun σ hz => by
    have e : (⟨z, hz⟩ : MarkedLineTower l a) = algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) RatFunc.X := rfl
    rw [e]; exact σ.commutes _
  let ch : fx l a z →* Multiplicative (ZMod l) := χ.comp (fx l a z).subtype
  have hcho : IsOpen (ch.ker : Set (fx l a z)) := by
    have e : (ch.ker : Set (fx l a z)) = (fun σ : fx l a z => (σ : MarkedLineGaloisGroup l a)) ⁻¹' (χ.ker : Set (MarkedLineGaloisGroup l a)) := by
      ext σ; simp [ch]
    rw [e]; exact hko.preimage continuous_subtype_val
  obtain ⟨y, s, m', hs, hm', hy, hrel⟩ := hKu (HE.Cl K) l n a inferInstance hl hl0 hn ha z
    (Set.range a) Chain.base ζ hζ ch hcho
  refine ⟨y, mOf a s m', fun i => ?_, ?_, fun σ => hrel ⟨σ, hfx σ⟩⟩
  · unfold mOf
    split
    · split
      · exact hm' _
      · exact hl.pos
    · exact hl.pos
  · apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hy, fP_mOf a ha.1 s hs m']
    show _ = algebraMap (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) _
    rw [map_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [map_pow, map_sub]

end G
end PadicSections
