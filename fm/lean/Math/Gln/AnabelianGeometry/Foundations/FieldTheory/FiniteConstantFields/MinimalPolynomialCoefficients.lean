import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstantFields.MultiplicativeGenerator

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusAutomorphismLift

open Polynomial HE LineArithmeticStep ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

instance algL (L₀ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) :
    Algebra.IsAlgebraic L₀ (RatFuncZModClosure p) :=
  Algebra.IsAlgebraic.tower_top (K := RatFunc (ZMod p)) L₀

instance normL (L₀ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) : Normal L₀ (RatFuncZModClosure p) :=
  haveI : IsAlgClosure L₀ (RatFuncZModClosure p) := ⟨inferInstance, algL p L₀⟩
  IsAlgClosure.normal L₀ (RatFuncZModClosure p)

theorem coeff_mem (L₀ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) {M : ℕ} (hM : 1 ≤ M)
    {δ : RatFuncZModClosure p} (hδ : δ ^ (p ^ M) = δ) (n : ℕ) :
    (((minpoly L₀ δ).coeff n : L₀) : RatFuncZModClosure p) ∈ kF p := by
  have hq : (X ^ (p ^ M) - X : Polynomial L₀) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero L₀ (by omega) (Fact.out : p.Prime).one_lt
  have hdvd : minpoly L₀ δ ∣ (X ^ (p ^ M) - X : Polynomial L₀) :=
    minpoly.dvd L₀ δ (by simp [hδ])
  set f := (minpoly L₀ δ).map (algebraMap L₀ (RatFuncZModClosure p))
  have hmon : f.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral δ)).map _
  have hlift : f ∈ Polynomial.lifts (kF p).subtype := by
    refine (IsAlgClosed.splits f).mem_lift_of_roots_mem_range hmon _ (fun a ha => ?_)
    have ha0 : f.eval a = 0 := (Polynomial.mem_roots hmon.ne_zero).mp ha
    have hd : f ∣ (X ^ (p ^ M) - X : Polynomial L₀).map (algebraMap L₀ (RatFuncZModClosure p)) :=
      Polynomial.map_dvd _ hdvd
    obtain ⟨r, hr⟩ := hd
    have : a ^ (p ^ M) = a := by
      have h2 := congrArg (Polynomial.eval a) hr
      simp [Polynomial.eval_mul, ha0, sub_eq_zero] at h2
      exact h2
    exact ⟨⟨a, M, hM, this⟩, rfl⟩
  obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts f).mp hlift n
  have hcf : f.coeff n = (((minpoly L₀ δ).coeff n : L₀) : RatFuncZModClosure p) := Polynomial.coeff_map _ _
  rw [← hcf, ← hc]
  exact c.2

theorem root_frob (L₀ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) (t : ℕ) {M : ℕ}
    (hM : 1 ≤ M) (hfix : ∀ x ∈ L₀, x ∈ kA p → x ^ (p ^ t) = x)
    {δ : RatFuncZModClosure p} (hδ : δ ^ (p ^ M) = δ) :
    minpoly L₀ (δ ^ (p ^ t)) = minpoly L₀ δ := by
  have hint : IsIntegral L₀ δ := Algebra.IsIntegral.isIntegral δ
  symm
  refine minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) ?_ (minpoly.monic hint)
  set φ := iterateFrobenius (RatFuncZModClosure p) p t
  set f := (minpoly L₀ δ).map (algebraMap L₀ (RatFuncZModClosure p))
  have hφ : ∀ x, φ x = x ^ (p ^ t) := fun x => by simp [φ, iterateFrobenius_def]
  have hfm : f.map φ = f := by
    ext n
    rw [Polynomial.coeff_map, hφ]
    simp only [f, Polynomial.coeff_map]
    exact hfix _ ((minpoly L₀ δ).coeff n).2 (coeff_mem p L₀ hM hδ n)
  have h0 : f.eval δ = 0 := by
    simp only [f, Polynomial.eval_map_algebraMap, minpoly.aeval]
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  change f.eval (δ ^ (p ^ t)) = 0
  rw [← hφ, ← hfm, Polynomial.eval_map,
    Polynomial.eval₂_at_apply, h0, map_zero]

theorem existsFrobeniusLiftFixingField_holds : ChebotarevStepInputs.ExistsFrobeniusLiftFixingField := by
  intro p _ L₀ t M hM hfix
  obtain ⟨δ, hδ, hgen⟩ := FixedUnitsGenerator.exists_gen p hM
  have he := root_frob p L₀ t hM hfix hδ
  obtain ⟨f, hf⟩ := (Normal.minpoly_eq_iff_mem_orbit (RatFuncZModClosure p)).mp he
  have hfδ : f δ = δ ^ (p ^ t) := hf
  refine ⟨f.restrictScalars (RatFunc (ZMod p)), fun z hz => ?_, fun x hx => ?_⟩
  · exact f.commutes ⟨z, hz⟩
  · by_cases h0 : x = 0
    · subst h0
      simp [(Fact.out : p.Prime).ne_zero]
    obtain ⟨k, rfl⟩ := hgen x hx h0
    change f (δ ^ k) = (δ ^ k) ^ (p ^ t)
    rw [map_pow, hfδ, ← pow_mul, ← pow_mul, mul_comm]

end FrobeniusAutomorphismLift
end G
end PadicSections
