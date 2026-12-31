import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRealisation.RationalFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.RootCounts
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.ConstantFieldFinite

noncomputable section
namespace PadicSections
namespace G
namespace KummerTransferRootRatio
open HE

variable {p : ℕ} [hp : Fact p.Prime] (l : ℕ) {K : Type} [Field K] (D : Datum K)

theorem charP_of_natCast_eq_zero_datum (hp0 : (p : D.Om) = 0) : CharP D.Om p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0

def levelConstantsSubfield₂ (m b : ℕ) (hp0 : (p : D.Om) = 0) : Subfield D.Om :=
  LevelCompositumField l D m b ⊓ @LevelConstantsFiniteness.constantsSubfield K _ p hp D (charP_of_natCast_eq_zero_datum D hp0)

theorem mem_levelConstantSubfield_iff (m b : ℕ) (hp0 : (p : D.Om) = 0) (c : D.Om) :
    c ∈ levelConstantsSubfield₂ l D m b hp0 ↔ c ∈ LevelConstants p l D m b := Iff.rfl

variable {l D}

def ek (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (m b : ℕ) (hp0 : (p : D.Om) = 0) :
    levelConstantsSubfield₂ l D m b hp0 →+* RatFuncZModClosure p where
  toFun c := e1 c
  map_one' := he1.2.2.1
  map_mul' x y := (he1.2.2.2 _ x.2.2 _ y.2.2).2
  map_zero' := by
    have h0 : (0 : D.Om) ∈ algebraicConstants p D := (0 : levelConstantsSubfield₂ l D m b hp0).2.2
    have := (he1.2.2.2 _ h0 _ h0).1
    rw [add_zero] at this
    simpa using this
  map_add' x y := (he1.2.2.2 _ x.2.2 _ y.2.2).1

variable (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (m b : ℕ) (hp0 : (p : D.Om) = 0)

theorem constantsEmbedding_apply₂ (c : levelConstantsSubfield₂ l D m b hp0) : ek e1 he1 m b hp0 c = e1 c := rfl

theorem levelConstantsEmbedding_mem_kSet (c : levelConstantsSubfield₂ l D m b hp0) : ek e1 he1 m b hp0 c ∈ kSet (K := RatFunc (ZMod p)) p :=
  he1.2.1 c.2.2

theorem range_ek : Set.range (ek (l := l) e1 he1 m b hp0) = e1 '' LevelConstants p l D m b := by
  ext z
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, c.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩

theorem cMapE1_map (r : Polynomial (levelConstantsSubfield₂ l D m b hp0)) :
    (cMapE1 p D e1 (r.map (levelConstantsSubfield₂ l D m b hp0).subtype)).eval (cX p) =
      Polynomial.eval₂ (ek e1 he1 m b hp0) (cX p) r := by
  unfold cMapE1
  rw [Polynomial.eval_finsetSum, Polynomial.support_map_of_injective _ Subtype.val_injective,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Polynomial.eval_monomial, Polynomial.coeff_map]
  rfl

theorem bivariateTransport_map (P : Polynomial (Polynomial (levelConstantsSubfield₂ l D m b hp0)))
    (g : Polynomial (levelConstantsSubfield₂ l D m b hp0) →+* RatFuncZModClosure p)
    (hg : ∀ r, g r = Polynomial.eval₂ (ek e1 he1 m b hp0) (cX p) r) :
    bivariateTransport e1 (P.map (Polynomial.mapRingHom (levelConstantsSubfield₂ l D m b hp0).subtype)) = P.map g := by
  ext n
  rw [coeff_bivariateTransport, Polynomial.coeff_map, Polynomial.coeff_map, hg, Polynomial.coe_mapRingHom]
  exact cMapE1_map e1 he1 m b hp0 _

end KummerTransferRootRatio
end G
end PadicSections
