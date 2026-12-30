import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevOnLine.FiniteOrbits
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.SeparableRoots
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootMultiplicity
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.ConstantExtensions

noncomputable section

namespace PadicSections
namespace G
namespace ConstantFixingAutomorphism

open Polynomial HE LineArithmeticStep ConstantResidueUnique ChebotarevFiniteFieldSplit

variable (p : ℕ) [Fact p.Prime]

theorem const_fix (L₀ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p))
    [FiniteDimensional (RatFunc (ZMod p)) L₀] {x : RatFuncZModClosure p} (hxL : x ∈ L₀) (hxk : x ∈ kA p)
    {t : ℕ} (ht : (Module.finrank (RatFunc (ZMod p)) L₀).factorial ∣ t) : x ^ (p ^ t) = x := by
  obtain ⟨n, hn, hx⟩ := hxk
  have hp := (Fact.out : p.Prime)
  have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  have hint : IsIntegral (ZMod p) x := by
    refine ⟨X ^ (p ^ n) - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hpn), ?_⟩
    simp [hx]
  have hdeg := natDegree_minpoly_le_finrank_ratFunc p L₀ x hint hxL
  have h1 := pow_prime_pow_factorial_eq_self p x hint _ hdeg
  exact FrobeniusPeriodicSubfield.pow_dvd (F := RatFuncZModClosure p) p h1 ht

theorem range_fin {w : RatFuncZModClosure p} (hw : w ∈ kF p) : {x : RatFuncZModClosure p | ∃ j, w ^ (p ^ j) = x}.Finite := by
  obtain ⟨n, hn, hwn⟩ := hw
  refine Set.Finite.subset ((Finset.range n).finite_toSet.image (fun k => w ^ (p ^ k))) ?_
  rintro x ⟨j, rfl⟩
  exact ⟨j % n, by simp [Nat.mod_lt _ (by omega : 0 < n)], (FrobeniusConjugatePoints.pow_mod p w n hwn j).symm⟩

theorem fix_pow {σ : RatFuncZModGaloisGroup p} {t M : ℕ} (hσ : ∀ x : RatFuncZModClosure p, x ^ (p ^ M) = x → σ x = x ^ (p ^ t))
    (htM : t ∣ M) {c : RatFuncZModClosure p} (hc : c ^ (p ^ t) = c) : σ c = c := by
  rw [hσ c (FrobeniusPeriodicSubfield.pow_dvd (F := RatFuncZModClosure p) p hc htM), hc]

theorem Ph_cX_mem_separableClosure (q s : ℕ) {w₀ : RatFuncZModClosure p} (hw₀ : w₀ ∈ kF p) {w₁ : Option (RatFuncZModClosure p)}
    (hw₁ : ∀ w ∈ w₁, w ∈ kF p) :
    FrobeniusConjugateProduct q s w₀ w₁ (cX p) ∈ separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p) := by
  have hX : cX p ∈ separableClosure (RatFunc (ZMod p)) (RatFuncZModClosure p) := SeparableRootExtension.alg_sep p RatFunc.X
  unfold FrobeniusConjugateProduct fz
  refine prod_mem fun j _ => div_mem (sub_mem (SeparableRootExtension.mem_separableClosure_of_mem_kF p (pow_mem hw₀ _)) hX) ?_
  rcases w₁ with _ | w
  · exact one_mem _
  · exact sub_mem (SeparableRootExtension.mem_separableClosure_of_mem_kF p (pow_mem (hw₁ w rfl) _)) hX

theorem tau_ex (hT : ChebotarevStepInputs.ExistsAutomorphismMovingRadical) {l : ℕ} (hl : l.Prime) (hpl : p ≠ l)
    (L₀ : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p)) [FiniteDimensional (RatFunc (ZMod p)) L₀]
    {b : ℕ} (hlt : Module.finrank (RatFunc (ZMod p)) L₀ < l ^ b) {q s : ℕ} (hs1 : 1 ≤ s)
    (hls : ¬ l ∣ s) {w₀ : RatFuncZModClosure p} (hw₀ : w₀ ∈ kF p) {w₁ : Option (RatFuncZModClosure p)}
    (hw₁ : ∀ w ∈ w₁, w ∈ kF p) (hq0 : w₀ ^ (q ^ s) = w₀) (hq1 : ∀ w ∈ w₁, w ^ (q ^ s) = w)
    (hne : ∀ w ∈ w₁, ∀ j : ℕ, w₀ ^ (q ^ j) ≠ w) {y : RatFuncZModClosure p}
    (hy : y ^ (l ^ b) = FrobeniusConjugateProduct q s w₀ w₁ (cX p)) :
    ∃ τ : RatFuncZModGaloisGroup p, (∀ z ∈ L₀, τ z = z) ∧ (∀ x ∈ kF p, τ x = x) ∧ τ y ≠ y := by
  obtain ⟨w₁', rfl⟩ : ∃ w₁' : Option (kF p), w₁'.map Subtype.val = w₁ := by
    rcases w₁ with _ | w
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨w, hw₁ w rfl⟩, rfl⟩
  set w₀' : kF p := ⟨w₀, hw₀⟩
  have hs : ∀ w ∈ w₁', (w : RatFuncZModClosure p) ^ (q ^ s) = w := fun w hw =>
    hq1 w (Option.mem_map_of_mem _ hw)
  have hne' : ∀ w ∈ w₁', ∀ j : ℕ, (w₀' : RatFuncZModClosure p) ^ (q ^ j) ≠ w := fun w hw j =>
    hne w (Option.mem_map_of_mem _ hw) j
  refine hT p l hl hpl L₀ b hlt (QuotientRootMultiplicity.PP p q s w₀') (QuotientRootMultiplicity.FrobeniusOrbitPolynomial p q s w₁') w₀'
    (QuotientRootMultiplicity.QQ_eval_ne_zero p q s w₀' w₁' hs hne') (QuotientRootMultiplicity.not_dvd_rootMultiplicity_PP p w₀' hs1 hq0 hls) y ?_
  rw [hy]
  exact QuotientRootMultiplicity.Ph_mul_eval_frobeniusOrbitPolynomial p q s w₀' w₁'

end ConstantFixingAutomorphism
end G
end PadicSections
