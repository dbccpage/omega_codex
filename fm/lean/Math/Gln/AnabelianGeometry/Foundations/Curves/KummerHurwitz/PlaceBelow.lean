import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.PlaceOrbit
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerUnramified
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.KummerRestriction

namespace PadicSections
namespace G

open B

section
variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

def KummerPlaceBelow {l : ℕ} (hl : 0 < l) {f : F} {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) (W : HPlace k E) : HPlace k F :=
  ⟨W.1.comap (algebraMap F E), fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact W.2.1 c,
    PadicSections.Y.comap_ne_top_of_kummer W hl hy.symm hadj⟩

theorem kummerPlaceBelow_over {l : ℕ} (hl : 0 < l) {f : F} {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) (W : HPlace k E) :
    FunctionFieldPlaceLiesOver W (KummerPlaceBelow hl hy hadj W) := rfl

theorem placeLiesOver_unique_below {W : HPlace k E} {V V' : HPlace k F} (h : FunctionFieldPlaceLiesOver W V)
    (h' : FunctionFieldPlaceLiesOver W V') : V = V' := Subtype.ext (h.symm.trans h')

end

section
variable {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field E] [Algebra F E]
  [Algebra k E] [IsScalarTower k F E]

def KummerCoverOfAdjoinedRoot {l : ℕ} {f : F} {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) (hE : IsFunField k E) : KummerCover k F l f :=
  { E := E, y := y, pow := hy, gen := hadj, ff := hE }

theorem divisor_algebraMap_apply_eq_of_liesOver (hF : IsFunField k F) (hE : IsFunField k E) {l : ℕ} (hl : 0 < l)
    (hlk : (l : k) ≠ 0) {f : F} {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F} (hD : IsDivOf k F f D)
    {V : HPlace k F} (hdvd : (l : ℤ) ∣ D V) {W : HPlace k E} (hW : FunctionFieldPlaceLiesOver W V)
    {x : F} {Dx : HDiv k F} {DxE : HDiv k E} (hx : IsDivOf k F x Dx)
    (hxE : IsDivOf k E (algebraMap F E x) DxE) : DxE W = Dx V := by
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
  have hu : IsUnif W (algebraMap F E t) :=
    kummerUnramified_of kummerCoverDegree_holds k F hF l f D V hlk hl hD hdvd (KummerCoverOfAdjoinedRoot hy hadj hE) W hW t ht
  have e1 := hxE W _ hu
  have e2 := valuation_algebraMap_eq_zpow_of_liesOver₂ hW ht (hx V t ht)
  exact eq_of_zpow_eq_of_lt_one (Voc_unif_ne_zero W hu) hu.1 (e1.symm.trans e2)

theorem unique_placeOver_and_order_eq_mul (hF : IsFunField k F) (hE : IsFunField k E) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) {f : F} {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F} (hD : IsDivOf k F f D)
    {V : HPlace k F} (hnd : ¬ (l : ℤ) ∣ D V) :
    ∃ W0 : HPlace k E, FunctionFieldPlaceLiesOver W0 V ∧ (∀ W : HPlace k E, FunctionFieldPlaceLiesOver W V → W = W0) ∧
      ∀ {x : F} {Dx : HDiv k F} {DxE : HDiv k E}, IsDivOf k F x Dx →
        IsDivOf k E (algebraMap F E x) DxE → DxE W0 = l * Dx V := by
  have hcop : IsCoprime (D V) (l : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hl).coprime_iff_not_dvd.2 hnd).symm
  obtain ⟨W0, hW0, huq, hram⟩ :=
    kummerTotallyRamifiedExists_of kummerCoverDegree_holds k F hF l f D V hlk hl.pos hD hcop (KummerCoverOfAdjoinedRoot hy hadj hE)
  refine ⟨W0, hW0, huq, fun {x Dx DxE} hx hxE => ?_⟩
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
  obtain ⟨s, hs⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hE W0
  have e0 := hram t s ht hs
  have e1 := hxE W0 s hs
  have e2 := valuation_algebraMap_eq_zpow_of_liesOver₂ hW0 ht (hx V t ht)
  change W0.1.valuation (algebraMap F E t) = W0.1.valuation s ^ l at e0
  change W0.1.valuation (algebraMap F E x) = W0.1.valuation (algebraMap F E t) ^ Dx V at e2
  rw [e0, ← zpow_natCast, ← zpow_mul] at e2
  exact eq_of_zpow_eq_of_lt_one (Voc_unif_ne_zero W0 hs) hs.1 (e1.symm.trans e2)

end

end G
end PadicSections
