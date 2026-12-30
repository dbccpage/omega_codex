import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerAutomorphism.Degree

noncomputable section

namespace PadicSections
namespace G
namespace KummerRootMoved

open Polynomial HE ConstantResidueUnique KummerConstantCompositum

theorem not_mem (p : ℕ) [Fact p.Prime] (L₀ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p))
    [FiniteDimensional (RatFunc (ZMod p)) L₀] (n : ℕ) (hn : 0 < n)
    (hlt : Module.finrank (RatFunc (ZMod p)) L₀ < n)
    (P Q : Polynomial (kF p)) (w₀ : kF p) (hQ : Q.eval w₀ ≠ 0) (hP : P ≠ 0)
    (hcop : n.Coprime (P.rootMultiplicity w₀)) (y : RatFuncZModClosure p)
    (hy : y ^ n * Q.eval₂ (kF p).subtype (cX p) = P.eval₂ (kF p).subtype (cX p)) :
    y ∉ IntermediateField.adjoin (RationalFunctionImage p) (L₀ : Set (RatFuncZModClosure p)) := by
  intro hyE
  have hfr := KummerExtensionFinrank.finrank_eq p n hn P Q w₀ hQ hP hcop y hy
  have : FiniteDimensional (RationalFunctionImage p) (IntermediateField.adjoin (RationalFunctionImage p) {y}) :=
    Module.finite_of_finrank_pos (by omega)
  have hle : IntermediateField.adjoin (RationalFunctionImage p) {y} ≤
      IntermediateField.adjoin (RationalFunctionImage p) (L₀ : Set (RatFuncZModClosure p)) :=
    IntermediateField.adjoin_simple_le_iff.mpr hyE
  have h1 := LinearMap.rank_le_of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)
  have : Algebra.IsAlgebraic (RatFunc (ZMod p)) L₀ := Algebra.IsAlgebraic.of_finite _ _
  have h2 := IntermediateField.adjoin_rank_le_of_isAlgebraic_right (RationalFunctionImage p) L₀
  rw [← Module.finrank_eq_rank, hfr] at h1
  rw [← Module.finrank_eq_rank (R := RatFunc (ZMod p)) (M := L₀)] at h2
  have h3 := h1.trans h2
  have h4 : n ≤ Module.finrank (RatFunc (ZMod p)) L₀ := by exact_mod_cast h3
  omega

theorem move (p : ℕ) [Fact p.Prime] (E : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p))
    (y : RatFuncZModClosure p) (hyE : y ∉ E) (n : ℕ) (hnp : ¬ p ∣ n) (hy0 : y ≠ 0) (hyn : y ^ n ∈ E) :
    ∃ τ : RatFuncZModGaloisGroup p, (∀ z ∈ E, τ z = z) ∧ τ y ≠ y := by
  have hint : IsIntegral E y :=
    (Algebra.IsIntegral.isIntegral (R := RatFunc (ZMod p)) y).tower_top
  have hnE : (n : E) ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap E (RatFuncZModClosure p)) h0
    rw [map_natCast, map_zero, CharP.cast_eq_zero_iff (RatFuncZModClosure p) p] at h1
    exact hnp h1
  have ha : (⟨y ^ n, hyn⟩ : E) ≠ 0 := by
    intro h0
    have h1 := congrArg Subtype.val h0
    exact pow_ne_zero n hy0 h1
  have hsep := separable_X_pow_sub_C (⟨y ^ n, hyn⟩ : E) hnE ha
  have hdvd : minpoly E y ∣ X ^ n - C (⟨y ^ n, hyn⟩ : E) := by
    apply minpoly.dvd
    simp
  have hms : (minpoly E y).Separable := hsep.of_dvd hdvd
  have hsp : ((minpoly E y).map (algebraMap E (RatFuncZModClosure p))).Splits := IsAlgClosed.splits _
  have hcard := card_rootSet_eq_natDegree hms hsp
  have hd1 : (minpoly E y).natDegree ≠ 1 := by
    intro h1
    obtain ⟨z, hz⟩ := minpoly.natDegree_eq_one_iff.mp h1
    exact hyE (hz ▸ z.2)
  have hd0 := minpoly.natDegree_pos hint
  have hexists : ∃ y' ∈ (minpoly E y).rootSet (RatFuncZModClosure p), y' ≠ y := by
    by_contra hno
    push Not at hno
    have : Fintype.card ((minpoly E y).rootSet (RatFuncZModClosure p)) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => Subtype.ext ((hno a a.2).trans (hno b b.2).symm)
    omega
  obtain ⟨y', hy', hne⟩ := hexists
  rw [mem_rootSet] at hy'
  have heq : minpoly E y = minpoly E y' :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hy'.2 (minpoly.monic hint)
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := E) (E := RatFuncZModClosure p)).mp heq.symm
  refine ⟨σ.restrictScalars (RatFunc (ZMod p)), fun z hz => ?_, ?_⟩
  · exact σ.commutes ⟨z, hz⟩
  · show σ y ≠ y
    have : σ • y = y' := hσ
    rw [← AlgEquiv.smul_def, this]
    exact hne

end KummerRootMoved

open KummerConstantCompositum ConstantResidueUnique HE in
theorem tau_holds : ChebotarevStepInputs.ExistsAutomorphismMovingRadical := by
  intro p l _ hl hpl L₀ _ b hlt P Q w₀ hQ hmul y hy
  have hn : 0 < l ^ b := pow_pos hl.pos b
  have hP : P ≠ 0 := by
    rintro rfl
    exact hmul (by simp)
  have hcop : (l ^ b).Coprime (P.rootMultiplicity w₀) :=
    Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd hl).mpr hmul)
  have hQ0 : Q ≠ 0 := fun h => hQ (by simp [h])
  have hQe := ev_ne p hQ0
  have hPe := ev_ne p hP
  set E0 := IntermediateField.adjoin (RationalFunctionImage p) (L₀ : Set (RatFuncZModClosure p)) with hE0
  have hyE := KummerRootMoved.not_mem p L₀ (l ^ b) hn hlt P Q w₀ hQ hP hcop y hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne', zero_mul] at hy
    exact hPe hy.symm
  have hyn : y ^ (l ^ b) ∈ E0.restrictScalars (RatFunc (ZMod p)) := by
    rw [IntermediateField.mem_restrictScalars]
    have : y ^ (l ^ b) = P.eval₂ (kF p).subtype (cX p) / Q.eval₂ (kF p).subtype (cX p) := by
      rw [eq_div_iff hQe, hy]
    rw [this]
    exact E0.algebraMap_mem (⟨_, KummerExtensionFinrank.quot_mem p P Q⟩ : RationalFunctionImage p)
  have hnp : ¬ p ∣ l ^ b := by
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl).mp
      ((Fact.out : p.Prime).dvd_of_dvd_pow h))
  obtain ⟨τ, hτ, hτy⟩ := KummerRootMoved.move p (E0.restrictScalars (RatFunc (ZMod p))) y
    (by rw [IntermediateField.mem_restrictScalars]; exact hyE) (l ^ b) hnp hy0 hyn
  refine ⟨τ, fun z hz => hτ z ?_, fun x hx => hτ x ?_, hτy⟩
  · rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin _ _ hz
  · rw [IntermediateField.mem_restrictScalars]
    exact E0.algebraMap_mem (⟨x, mem_fieldRange_psi_of_mem_kF p hx⟩ : RationalFunctionImage p)

end G
end PadicSections
