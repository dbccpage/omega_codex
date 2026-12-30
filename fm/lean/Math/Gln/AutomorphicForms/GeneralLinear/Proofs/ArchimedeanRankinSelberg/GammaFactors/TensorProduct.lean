import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Continuation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem dbl (h : CharacterEntry → ℂ) (A B : Multiset CharacterEntry) :
    (((A ×ˢ B).map fun p => p.1 + p.2).map h).prod = (A.map fun x => (B.map fun y => h (x + y)).prod).prod := by
  induction A using Multiset.induction with
  | empty => simp
  | cons a A ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.map_add, Multiset.prod_add, ih, Multiset.map_cons, Multiset.prod_cons]
    simp [Multiset.map_map, Function.comp_def]

def hL (s : ℂ) (x : CharacterEntry) : ℂ := exp ((s + x.2) ^ 2) * iL ℝ (x.1, s + x.2)
def hR (s : ℂ) (x : CharacterEntry) : ℂ := exp ((s + x.2) ^ 2) * iR ℝ (x.1, s + x.2)
def p1 (x : ℤ × ℂ) : CharacterEntry := ((x.1.natAbs : ℤ) + 1, x.2 - (x.1.natAbs : ℂ) / 2)
def p2 (x : ℤ × ℂ) : CharacterEntry := (0, x.2 + (x.1.natAbs : ℂ) / 2)

theorem blk (G : CharacterEntry → ℂ) (L : List (ℤ × ℂ)) : (((bL L : List CharacterEntry) : Multiset CharacterEntry).map G).prod = (L.map fun x => G (p1 x) * G (p2 x)).prod := by
  induction L with
  | nil => simp [bL]
  | cons x L ih =>
    have : bL (x :: L) = p1 x :: p2 x :: bL L := by simp [bL, pr, p1, p2]
    rw [this, List.map_cons, List.prod_cons, ← ih]
    simp [mul_assoc]

theorem gen (h : CharacterEntry → ℂ) (L : List (ℤ × ℂ)) (B : Multiset CharacterEntry) :
    (((((bL L : List CharacterEntry) : Multiset CharacterEntry) ×ˢ B).map fun p => p.1 + p.2).map h).prod = (L.map fun x => (B.map fun y => h (p1 x + y) * h (p2 x + y)).prod).prod := by
  rw [dbl, blk]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [Multiset.prod_map_mul]

theorem one (h : CharacterEntry → ℂ) (x : ℤ × ℂ) (y : CharacterEntry) :
    (((((pr x : List CharacterEntry) : Multiset CharacterEntry) ×ˢ ({y} : Multiset CharacterEntry)).map fun p => p.1 + p.2).map h).prod = h (p1 x + y) * h (p2 x + y) := by
  have := gen h [x] {y}
  simpa [bL] using this

theorem ELp (L : List (ℤ × ℂ)) (B : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductLeft ℝ (entrySums (bL L) B) s = (L.map fun x => (B.map fun y => GaussianGammaProductLeft ℝ (entrySums (pr x) {y}) s).prod).prod := by
  have e : ∀ x y, GaussianGammaProductLeft ℝ (entrySums (pr x) {y}) s = hL s (p1 x + y) * hL s (p2 x + y) := fun x y => one (hL s) x y
  simp only [e]
  exact gen (hL s) L B

theorem ERp (L : List (ℤ × ℂ)) (B : Multiset CharacterEntry) (s : ℂ) : GaussianGammaProductRight ℝ (entrySums (bL L) B) s = (L.map fun x => (B.map fun y => GaussianGammaProductRight ℝ (entrySums (pr x) {y}) s).prod).prod := by
  have e : ∀ x y, GaussianGammaProductRight ℝ (entrySums (pr x) {y}) s = hR s (p1 x + y) * hR s (p2 x + y) := fun x y => one (hR s) x y
  simp only [e]
  exact gen (hR s) L B

theorem rgp (F : ℤ × ℂ → ℂ) (L : List (ℤ × ℂ)) (p : Multiset (ℤ × ℂ)) : ((tR (L : Multiset (ℤ × ℂ)) p).map F).prod = (L.map fun x => (p.map fun q => F (x + q)).prod).prod := by
  induction L with
  | nil => simp [tR]
  | cons x L ih =>
    have : tR ((x :: L : List (ℤ × ℂ)) : Multiset (ℤ × ℂ)) p = p.map (x + ·) + tR (L : Multiset (ℤ × ℂ)) p := by
      simp [tR, ← Multiset.cons_coe]
    rw [this, Multiset.map_add, Multiset.prod_add, ih, List.map_cons, List.prod_cons, Multiset.map_map]
    rfl

end GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison
