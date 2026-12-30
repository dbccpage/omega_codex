import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.CompatibleRoots
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.PrimePowerStatement

noncomputable section

namespace PadicSections
namespace G

open MoebiusChainField ChainFixerTower GenusZeroSpecialisation HR B ChainFixerKummerGenerator

theorem existsKummerGeneratorModPrimePow_holds : ExistsKummerGeneratorModPrimePow := by
  intro k _ l n a hk hl hl0 hn ha z S hz b N hb hN ze hze ch hker
  subst hN
  haveI := hk
  obtain ⟨zz, hzz, hzb⟩ := roots_through hl hl0 hb ze hze
  have hB := towerBase_ratFunc (k' := k) l hl hl0
  have hK := towerKummerTheory_holds k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a) hB zz hzz
    (fx l a z) (isOpen_fx_subgroup a z) b
  obtain ⟨f, hfU, hrel⟩ := hK.2.1 ch hker
  obtain ⟨y, hy⟩ := hK.1 f hfU
  refine ⟨y, ?_, fun σ => ?_⟩
  · rintro rfl
    rw [zero_pow (pow_ne_zero _ hl.ne_zero)] at hy
    apply f.ne_zero
    exact Subtype.ext hy.symm
  · rw [hrel σ y hy, hzb]
    rfl

end G
end PadicSections
