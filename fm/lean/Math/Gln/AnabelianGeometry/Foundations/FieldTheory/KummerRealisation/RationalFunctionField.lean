import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRealisation.RationalFunctionMap

noncomputable section
namespace PadicSections
namespace G
namespace KummerTransferRootRatio
open HE

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (ek : k →+* RatFuncZModClosure p)
    (hk : ∀ c, ek c ∈ kSet (K := RatFunc (ZMod p)) p)

theorem fieldRange_fl_eq_adjoin (S : Set (RatFuncZModClosure p)) (hS : Set.range ek = S) :
    (fl ek hk).fieldRange = (IntermediateField.adjoin (RatFunc (ZMod p)) S).toSubfield := by
  set M := IntermediateField.adjoin (RatFunc (ZMod p)) S
  have hXM : cX p ∈ M := IntermediateField.algebraMap_mem _ _
  have hev : ∀ q : Polynomial k, Polynomial.eval₂ ek (cX p) q ∈ M := by
    intro q
    rw [Polynomial.eval₂_eq_sum_range]
    refine IntermediateField.sum_mem _ (fun i _ => IntermediateField.mul_mem _ ?_ (pow_mem hXM i))
    exact IntermediateField.subset_adjoin _ _ (hS ▸ ⟨q.coeff i, rfl⟩)
  apply le_antisymm
  · rintro _ ⟨r, rfl⟩
    rw [← RatFunc.num_div_denom r, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap]
    exact IntermediateField.div_mem _ (hev _) (hev _)
  · rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    have hX : cX p ∈ (fl ek hk).fieldRange :=
      ⟨algebraMap (Polynomial k) (RatFunc k) Polynomial.X, by rw [ratFuncMap_algebraMap, Polynomial.eval₂_X]⟩
    rintro x (⟨r, rfl⟩ | hx)
    · let Sub := (fl ek hk).fieldRange.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))
      have hXs : (RatFunc.X : RatFunc (ZMod p)) ∈ Sub := hX
      have polarization_condition : ∀ q : Polynomial (ZMod p), algebraMap _ (RatFunc (ZMod p)) q ∈ Sub := by
        intro q
        induction q using Polynomial.induction_on with
        | C a =>
          rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
          exact natCast_mem _ _
        | add f g hf hg => rw [map_add]; exact Subfield.add_mem _ hf hg
        | monomial n a ih =>
          rw [pow_succ, ← mul_assoc, map_mul]
          refine Subfield.mul_mem _ ih ?_
          rw [RatFunc.algebraMap_X]; exact hXs
      have : r ∈ Sub := by
        rw [← RatFunc.num_div_denom r]
        exact Subfield.div_mem _ (polarization_condition _) (polarization_condition _)
      exact this
    · rw [← hS] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c), by rw [ratFuncMap_algebraMap, Polynomial.eval₂_C]⟩

def eqv (S : Set (RatFuncZModClosure p)) (hS : Set.range ek = S) :
    RatFunc k ≃+* IntermediateField.adjoin (RatFunc (ZMod p)) S :=
  (fl ek hk).rangeRestrictFieldEquiv.trans (RingEquiv.subfieldCongr (fieldRange_fl_eq_adjoin ek hk S hS))

theorem eqv_apply (S : Set (RatFuncZModClosure p)) (hS : Set.range ek = S) (r : RatFunc k) :
    ((eqv ek hk S hS r : IntermediateField.adjoin (RatFunc (ZMod p)) S) : RatFuncZModClosure p) = fl ek hk r := rfl

end KummerTransferRootRatio
end G
end PadicSections
