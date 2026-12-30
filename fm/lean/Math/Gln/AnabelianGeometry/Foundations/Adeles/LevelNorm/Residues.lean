import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.MultiplicationRank

namespace PadicSections
namespace G

open Classical

theorem residueOrZero_of_mem {F : Type} [Field F] (O : ValuationSubring F) {x : F}
    (h : x ∈ O) : residueOrZero₂ O x = IsLocalRing.residue O ⟨x, h⟩ := dif_pos h

theorem residueOrZero_add {F : Type} [Field F] (O : ValuationSubring F) {x y : F}
    (hx : x ∈ O) (hy : y ∈ O) :
    residueOrZero₂ O (x + y) = residueOrZero₂ O x + residueOrZero₂ O y := by
  rw [residueOrZero_of_mem O hx, residueOrZero_of_mem O hy,
    residueOrZero_of_mem O (add_mem hx hy), ← map_add]
  rfl

theorem residueOrZero_mul {F : Type} [Field F] (O : ValuationSubring F) {x y : F}
    (hx : x ∈ O) (hy : y ∈ O) :
    residueOrZero₂ O (x * y) = residueOrZero₂ O x * residueOrZero₂ O y := by
  rw [residueOrZero_of_mem O hx, residueOrZero_of_mem O hy,
    residueOrZero_of_mem O (mul_mem hx hy), ← map_mul]
  rfl

theorem residueOrZero_sum {F ι : Type} [Field F] (O : ValuationSubring F)
    (s : Finset ι) (f : ι → F) (hf : ∀ i, f i ∈ O) :
    residueOrZero₂ O (∑ i ∈ s, f i) = ∑ i ∈ s, residueOrZero₂ O (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, residueOrZero_of_mem O O.zero_mem]
    exact map_zero _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residueOrZero_add O (hf a) (sum_mem fun i _ => hf i), ih]

theorem residueOrZero_algebraMap_mul {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (O : ValuationSubring K) (O' : ValuationSubring K') (h : O'.comap (algebraMap K K') = O)
    (a : O) {x : K'} (hx : x ∈ O') :
    residueOrZero₂ O' (algebraMap K K' a * x) =
      residueFieldMapOver₂ O O' h (IsLocalRing.residue O a) * residueOrZero₂ O' x := by
  have ha : algebraMap K K' a ∈ O' := (valuationSubringMapOver O O' h a).2
  rw [residueOrZero_mul O' ha hx]
  congr 1
  rw [residueOrZero_of_mem O' ha, residueFieldMapOver₂,
    IsLocalRing.ResidueField.map_residue]
  rfl

theorem uniformizer_ne_zero_of_unramifiedSetting {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (O : ValuationSubring K) (t : K) (S : Finset (ValuationSubring K'))
    (hset : isUnramifiedDVRSetting O t S) : t ≠ 0 := by
  obtain ⟨-, -, hdvr, -, -, hmin, -⟩ := hset
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h1 : O.valuation (p : K) < 1 :=
    (ValuationSubring.valuation_lt_one_iff O p).mp
      ((IsLocalRing.mem_maximalIdeal _).mpr hp.not_isUnit)
  intro ht
  have h2 := hmin p h1
  rw [ht, map_zero, le_zero_iff, map_eq_zero] at h2
  exact hp.ne_zero (Subtype.ext h2)

end G
end PadicSections
