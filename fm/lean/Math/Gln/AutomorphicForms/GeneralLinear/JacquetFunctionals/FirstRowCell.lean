import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BruhatCellSections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def FirstRowUnipotentEntries : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), (∀ (x : Fin n → 𝕜) (a b : Fin (n + 1)), (ur x).val a b = (if a = b then 1 else 0) + if a = 0 then Fin.cases (motive := fun _ => 𝕜) 0 x b else 0) ∧
  (∀ x y : Fin n → 𝕜, ur x * ur y = ur (x + y)) ∧ (∀ x : Fin n → 𝕜, (ur x)⁻¹ = ur (-x)) ∧
  (∀ (g : GL (Fin (n + 1)) 𝕜) (a : Fin (n + 1)) (b : Fin n), (g * (sg (n + 1))⁻¹).val a b.castSucc = g.val a b.succ) ∧ (∀ (g : GL (Fin (n + 1)) 𝕜) (a : Fin (n + 1)), (g * (sg (n + 1))⁻¹).val a (Fin.last n) = g.val a 0) ∧
  (∀ (g : GL (Fin (n + 1)) 𝕜) (a : Fin n) (b : Fin (n + 1)), (sg (n + 1) * g).val a.castSucc b = g.val a.succ b) ∧ ∀ (g : GL (Fin (n + 1)) 𝕜) (b : Fin (n + 1)), (sg (n + 1) * g).val (Fin.last n) b = g.val 0 b
def FirstRowCellCoordinates : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (g : GL (Fin (n + 1)) 𝕜), g.val (Fin.last n) 0 ≠ 0 →
  (∀ a b : Fin n, (chh g).val a b = g.val a.castSucc b.succ - cx g b * g.val a.castSucc 0) ∧ (chh g).val.det * g.val (Fin.last n) 0 = (g * (sg (n + 1))⁻¹).val.det ∧
  (∀ (y : GL (Fin (n + 1)) 𝕜) (t : Fin (n + 1) → 𝕜ˣ), Uni y → (y * dg t * g).val (Fin.last n) 0 = (t (Fin.last n)).val * g.val (Fin.last n) 0 ∧ cx (y * dg t * g) = cx g ∧
    ∃ y' : GL (Fin n) 𝕜, Uni y' ∧ chh (y * dg t * g) = y' * dg (fun i => t i.castSucc) * chh g) ∧
  (∀ y : Fin n → 𝕜, (g * ur y).val (Fin.last n) 0 = g.val (Fin.last n) 0 ∧ cx (g * ur y) = cx g + y ∧ chh (g * ur y) = chh g)
def FirstRowCellCoordinates₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (h : GL (Fin n) 𝕜) (x : Fin n → 𝕜), (up (Nat.le_succ n) h * sg (n + 1) * ur x).val (Fin.last n) 0 = 1 ∧ cx (up (Nat.le_succ n) h * sg (n + 1) * ur x) = x ∧
  chh (up (Nat.le_succ n) h * sg (n + 1) * ur x) = h
def CharacterSmoothMultiplicative : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (x : CharacterEntry) (s : ℂ), ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : 𝕜 => if h : v = 0 then 0 else ch x (Units.mk0 v h) * mp v s) {v | v ≠ 0} ∧
  (∀ u v : 𝕜ˣ, ch x (u * v) = ch x u * ch x v) ∧ (∀ u v : 𝕜, u ≠ 0 → v ≠ 0 → mp (u * v) s = mp u s * mp v s) ∧ ch x (1 : 𝕜ˣ) = 1 ∧ mp (1 : 𝕜) s = 1 ∧
  ∀ (s' : ℂ) (v : 𝕜), mp v (s + s') = mp v s * mp v s'

end GeneralLinearForms.JacquetFunctionals
