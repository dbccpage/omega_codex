import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.ClosureGaloisGroup

noncomputable section
namespace PadicSections
namespace G
namespace KummerTransferRootRatio
open HE

theorem inj_eval {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (ek : k →+* RatFuncZModClosure p)
    (hk : ∀ c, ek c ∈ kSet (K := RatFunc (ZMod p)) p) :
    Function.Injective (Polynomial.eval₂RingHom ek (cX p)) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  by_contra hne
  let T := IntermediateField.adjoin (ZMod p) (Set.range ek)
  have hint : ∀ x ∈ Set.range ek, IsIntegral (ZMod p) x := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨n, hn, h⟩ := hk c
    have hlt : (1 : ℕ) < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
    refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub
      rw [Polynomial.degree_X]; exact_mod_cast hlt
    · simp [h]
  have : Algebra.IsAlgebraic (ZMod p) T := IntermediateField.isAlgebraic_adjoin hint
  let ekT : k →+* T := (ek.codRestrict T.toSubalgebra.toSubsemiring (fun c =>
    IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
  have h1 : IsAlgebraic T (cX p) := by
    refine ⟨q.map ekT, ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff ekT.injective).mpr hne
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hc : (algebraMap T (RatFuncZModClosure p)).comp ekT = ek := RingHom.ext fun c => rfl
      rw [hc]; simpa using hq
  have h2 : IsAlgebraic (ZMod p) (cX p) := h1.restrictScalars (ZMod p)
  have h3 : IsAlgebraic (ZMod p) (RatFunc.X : RatFunc (ZMod p)) := by
    unfold cX at h2
    exact (isAlgebraic_algebraMap_iff (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).injective).mp h2
  have h4 : Transcendental (ZMod p) (RatFunc.X : RatFunc (ZMod p)) := by
    rw [← RatFunc.algebraMap_X]
    exact (transcendental_algebraMap_iff (IsFractionRing.injective _ _)).mpr
      (Polynomial.transcendental_X (ZMod p))
  exact h4 h3


variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (ek : k →+* RatFuncZModClosure p)
    (hk : ∀ c, ek c ∈ kSet (K := RatFunc (ZMod p)) p)

def fl : RatFunc k →+* RatFuncZModClosure p := IsFractionRing.lift (inj_eval ek hk)

theorem ratFuncMap_algebraMap (r : Polynomial k) :
    fl ek hk (algebraMap (Polynomial k) (RatFunc k) r) = Polynomial.eval₂ ek (cX p) r :=
  IsFractionRing.lift_algebraMap _ _

end KummerTransferRootRatio
end G
end PadicSections
