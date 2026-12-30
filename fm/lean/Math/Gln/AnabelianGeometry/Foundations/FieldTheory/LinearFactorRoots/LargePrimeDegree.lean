import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearFactorRoots.NoRoot

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace KummerRootNotMem

variable (p : ℕ) [hp : Fact p.Prime]

theorem not_mem (L : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))))
    [FiniteDimensional (RatFunc (ZMod p)) L] (q : ℕ) (hq : q.Prime)
    (hqL : Module.finrank (RatFunc (ZMod p)) L < q) {c : HE.Cl (RatFunc (ZMod p))}
    (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p) (w : HE.Cl (RatFunc (ZMod p)))
    (hw : w ^ q = HE.ratFuncVariableInClosure (F := ZMod p) - c) :
    w ∉ IntermediateField.adjoin (HE.kz (F := ZMod p) p) (L : Set (HE.Cl (RatFunc (ZMod p)))) := by
  intro hwA
  let K := HE.kz (F := ZMod p) p
  let A := IntermediateField.adjoin K (L : Set (HE.Cl (RatFunc (ZMod p))))
  have hrank : Module.rank K A ≤ Module.rank (RatFunc (ZMod p)) L :=
    IntermediateField.adjoin_rank_le_of_isAlgebraic_right K L
  have hfin : Module.finrank K A ≤ Module.finrank (RatFunc (ZMod p)) L :=
    Cardinal.toNat_le_toNat hrank (Module.rank_lt_aleph0 _ _)
  have : FiniteDimensional K A :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans_lt (Module.rank_lt_aleph0 _ _))
  have hzc : HE.ratFuncVariableInClosure (F := ZMod p) - c ∈ K :=
    K.sub_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ hc)
  let a : K := ⟨HE.ratFuncVariableInClosure (F := ZMod p) - c, hzc⟩
  have hirr : Irreducible (X ^ q - C a) := by
    apply X_pow_sub_C_irreducible_of_prime hq
    intro b hb
    apply LinearFactorNoRoot.no_root p q hq.two_le hc b.2
    have := congrArg Subtype.val hb
    simpa [a] using this
  have hroot : aeval w (X ^ q - C a) = 0 := by simp [a, hw]
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C a hq.ne_zero)
  have hint : IsIntegral K w := ⟨_, monic_X_pow_sub_C a hq.ne_zero, hroot⟩
  have hdeg : Module.finrank K (IntermediateField.adjoin K {w}) = q := by
    rw [IntermediateField.adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]
  have hle : IntermediateField.adjoin K {w} ≤ A := IntermediateField.adjoin_simple_le_iff.2 hwA
  have := IntermediateField.finrank_le_of_le_right hle
  omega

end KummerRootNotMem
end G
end PadicSections
