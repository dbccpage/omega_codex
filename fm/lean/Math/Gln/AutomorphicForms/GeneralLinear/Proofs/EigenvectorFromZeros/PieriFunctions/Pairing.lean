import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeOnWhittaker

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PieriAlongRay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {m : ℕ}

theorem esymm_cons (x : ℂ) (s : Multiset ℂ) (i : ℕ) : (x ::ₘ s).esymm (i + 1) = s.esymm (i + 1) + x * s.esymm i := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Function.comp_def, Multiset.sum_map_mul_left]

def finsetIndicatorWeight (I : Finset (Fin m)) : Fin m → ℤ := fun j => if j ∈ I then 1 else 0
def HasFiniteSupportOnWeights (c : (Fin m → ℤ) → ℂ) : Prop := (Function.support c).Finite
def HasAntitoneSupport (c : (Fin m → ℤ) → ℂ) : Prop := ∀ t, c t ≠ 0 → Antitone t

theorem Es_eq_ite_sum_powersetCard (i : ℕ) (c : (Fin m → ℤ) → ℂ) (l : Fin m → ℤ) :
    ElementaryShiftOnSequences i c l = if Antitone l then ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin m)), c (l - finsetIndicatorWeight I) else 0 := rfl

theorem fs_shift {c : (Fin m → ℤ) → ℂ} (h : HasFiniteSupportOnWeights c) (v : Fin m → ℤ) : HasFiniteSupportOnWeights fun l => c (l - v) :=
  Set.Finite.preimage (f := fun l => l - v) (fun _ _ _ _ e => sub_left_injective e) h

theorem hasFiniteSupportOnWeights_esymmOperator {c : (Fin m → ℤ) → ℂ} (h : HasFiniteSupportOnWeights c) (i : ℕ) : HasFiniteSupportOnWeights (ElementaryShiftOnSequences i c) := by
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet (Finset.powersetCard i (Finset.univ : Finset (Fin m))))
    fun I _ => fs_shift h (finsetIndicatorWeight I)) fun l hl => ?_
  rw [Function.mem_support, Es_eq_ite_sum_powersetCard] at hl
  split_ifs at hl with ha
  · obtain ⟨I, hI, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    exact Set.mem_biUnion (Finset.mem_coe.2 hI) h0
  · exact absurd rfl hl

theorem summable_mul_of_hasFiniteSupportOnWeights {c : (Fin m → ℤ) → ℂ} (h : HasFiniteSupportOnWeights c) (f : (Fin m → ℤ) → ℂ) : Summable fun t => c t * f t :=
  summable_of_finite_support (h.subset fun t ht e => ht (by simp [e]))

theorem pairing_esymmOperator_pieri {a : Multiset ℂ} {p : (Fin m → ℤ) → ℂ} (hP : Pieri a p) {c : (Fin m → ℤ) → ℂ} (h : HasFiniteSupportOnWeights c) (d : HasAntitoneSupport c) (i : ℕ) :
    ∑' l, ElementaryShiftOnSequences i c l * p l = a.esymm i * ∑' t, c t * p t := by
  have h1 : ∀ l, ElementaryShiftOnSequences i c l * p l = ∑ I ∈ Finset.powersetCard i (Finset.univ : Finset (Fin m)), c (l - finsetIndicatorWeight I) * p l := fun l => by
    rw [Es_eq_ite_sum_powersetCard]
    split_ifs with ha
    · rw [Finset.sum_mul]
    · simp [hP.zero l ha]
  have h2 : ∀ I : Finset (Fin m), ∑' l, c (l - finsetIndicatorWeight I) * p l = ∑' t, c t * p (t + finsetIndicatorWeight I) := fun I => by
    rw [← (Equiv.subRight (finsetIndicatorWeight I)).tsum_eq fun t => c t * p (t + finsetIndicatorWeight I)]
    simp
  simp only [h1]
  rw [Summable.tsum_finsetSum fun I _ => summable_mul_of_hasFiniteSupportOnWeights (fs_shift h (finsetIndicatorWeight I)) p]
  simp only [h2]
  rw [← Summable.tsum_finsetSum fun I _ => summable_mul_of_hasFiniteSupportOnWeights h _, ← tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [← Finset.mul_sum]
  by_cases c0 : c t = 0
  · simp [c0]
  by_cases hi : i ≤ m
  · have := hP.rule t (d t c0) i hi
    rw [show (∑ I ∈ Finset.powersetCard i Finset.univ, p (t + finsetIndicatorWeight I)) = _ from this]; ring
  · rw [Finset.powersetCard_eq_empty.2 (by simpa using hi), Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hP.card]; omega)]
    simp

end GeneralLinearForms.Proofs₂.PieriAlongRay
