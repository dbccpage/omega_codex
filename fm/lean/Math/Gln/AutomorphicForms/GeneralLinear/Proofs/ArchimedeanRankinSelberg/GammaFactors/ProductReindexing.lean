import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GammaFactors.TensorProduct

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

def gc (w : ℂ) : ℂ := (Gammaℂ w)⁻¹
def sg' (k : ℤ) : ℂ := if 0 ≤ k then 1 else (-1) ^ k
def kk (x q : ℤ × ℂ) : ℤ := (x.1.natAbs : ℤ) + q.1
def ShiftedExponentSum (x q : ℤ × ℂ) (s : ℂ) : ℂ := s + x.2 + q.2

theorem signFactor_ne_zero (k : ℤ) : sg' k ≠ 0 := by
  unfold sg'; split_ifs
  · exact one_ne_zero
  · exact zpow_ne_zero _ (by norm_num)

theorem tw (hgr : St_gr) (S : ℂ) (k : ℤ) : gc (S + (k : ℂ) / 2) * gc (1 - S + ((|k| : ℤ) : ℂ) / 2) = sg' k * (gc (1 - S + (k : ℂ) / 2) * gc (S + ((|k| : ℤ) : ℂ) / 2)) := by
  unfold sg'
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · push_neg at h
    rw [abs_of_neg h]
    have := hgr S k
    simp only [gc]
    push_cast
    have e1 : 1 - S + -(k : ℂ) / 2 = 1 - S - (k : ℂ) / 2 := by ring
    have e2 : S + -(k : ℂ) / 2 = S - (k : ℂ) / 2 := by ring
    rw [e1, e2, this]; ring

section
variable (p : Multiset (ℤ × ℂ)) (hp2 : p.map (fun x => (-x.1, x.2)) = p)
include hp2

theorem sym (g : ℤ × ℂ → ℂ) : (p.map g).prod = (p.map fun q => g (-q.1, q.2)).prod := by
  conv_lhs => rw [← hp2]
  rw [Multiset.map_map]; rfl

theorem rgx (x : ℤ × ℂ) (s : ℂ) : (p.map fun q => gc (s + (((|(x + q).1| : ℤ) : ℂ) / 2 + (x + q).2))).prod = (p.map fun q => gc (ShiftedExponentSum x q s + ((|kk x q| : ℤ) : ℂ) / 2)).prod := by
  rcases le_or_gt 0 x.1 with h | h
  · refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
    have : kk x q = (x + q).1 := by simp [kk, abs_of_nonneg h]
    rw [this]; simp only [ShiftedExponentSum, Prod.snd_add]; congr 1; ring
  · rw [sym p hp2]
    refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
    have : |kk x q| = |(x + (-q.1, q.2)).1| := by
      have h1 : kk x q = -(x + (-q.1, q.2)).1 := by simp [kk, abs_of_neg h]; ring
      rw [h1, abs_neg]
    rw [this]; simp only [ShiftedExponentSum, Prod.snd_add]; congr 1; ring

theorem prod_dualGammaComplex_eq (x : ℤ × ℂ) (s : ℂ) : (p.map fun q => gc (1 - s + (((|(-(x + q).1)| : ℤ) : ℂ) / 2 + -(x + q).2))).prod = (p.map fun q => gc (1 - ShiftedExponentSum x q s + ((|kk x q| : ℤ) : ℂ) / 2)).prod := by
  rcases le_or_gt 0 x.1 with h | h
  · refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
    have : kk x q = (x + q).1 := by simp [kk, abs_of_nonneg h]
    rw [this, abs_neg]; simp only [ShiftedExponentSum, Prod.snd_add]; congr 1; ring
  · rw [sym p hp2]
    refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
    have h1 : kk x q = -(x + (-q.1, q.2)).1 := by simp [kk, abs_of_neg h]; ring
    rw [h1]; simp only [ShiftedExponentSum, Prod.snd_add]; congr 1; ring

theorem ax (X : List CharacterEntry) (hp1 : pR p = (X : Multiset CharacterEntry).map Prod.snd) (x : ℤ × ℂ) (s : ℂ) :
    ((X : Multiset CharacterEntry).map fun y => gc (s + x.2 + (x.1.natAbs : ℂ) / 2 + y.2)).prod = (p.map fun q => gc (ShiftedExponentSum x q s + (kk x q : ℂ) / 2)).prod := by
  have : ((X : Multiset CharacterEntry).map fun y => gc (s + x.2 + (x.1.natAbs : ℂ) / 2 + y.2)) = ((X : Multiset CharacterEntry).map Prod.snd).map fun m => gc (s + x.2 + (x.1.natAbs : ℂ) / 2 + m) := by
    rw [Multiset.map_map]; rfl
  rw [this, ← hp1, pR, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
  simp only [Function.comp, ShiftedExponentSum, kk]; congr 1; push_cast; rw [Nat.cast_natAbs]; ring

theorem bx (X : List CharacterEntry) (hp1 : pR p = (X : Multiset CharacterEntry).map Prod.snd) (x : ℤ × ℂ) (s : ℂ) :
    ((X : Multiset CharacterEntry).map fun y => gc (1 - s - x.2 + (x.1.natAbs : ℂ) / 2 - y.2)).prod = (p.map fun q => gc (1 - ShiftedExponentSum x q s + (kk x q : ℂ) / 2)).prod := by
  have : ((X : Multiset CharacterEntry).map fun y => gc (1 - s - x.2 + (x.1.natAbs : ℂ) / 2 - y.2)) = ((X : Multiset CharacterEntry).map Prod.snd).map fun m => gc (1 - s - x.2 + (x.1.natAbs : ℂ) / 2 - m) := by
    rw [Multiset.map_map]; rfl
  rw [this, ← hp1, pR, Multiset.map_map, sym p hp2]
  refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
  simp only [Function.comp, ShiftedExponentSum, kk]; congr 1; push_cast; rw [Nat.cast_natAbs]; ring
end

end GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison
