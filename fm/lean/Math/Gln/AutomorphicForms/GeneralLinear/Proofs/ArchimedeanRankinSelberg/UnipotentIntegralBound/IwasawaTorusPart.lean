import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.InnerIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TelescopingExponentProduct₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def eU (n : ℕ) (L : List CharacterEntry) (i : ℕ) : ℝ := if i < n then (L.getD (n - 1 - i) 0).2.re + (n : ℝ) / 2 - i else (L.getD n 0).2.re - (n : ℝ) / 2
def cE (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (j : Fin n) : ℝ := (dd 𝕜 : ℝ) / 2 * (eU n L (j.val + 1) - eU n L j.val)
def PP (L : List CharacterEntry) (x : Fin n → 𝕜) : ℝ := ∏ j : Fin n, (1 + ∑ k : {k : Fin n // k ≤ j}, ‖x k.1‖ ^ 2) ^ cE 𝕜 n L j

theorem realDegree_pos₁₂ : 0 < (dd 𝕜 : ℝ) := by
  have : 0 < dd 𝕜 := Module.finrank_pos
  exact_mod_cast this

theorem cond (L : List CharacterEntry) (hl : L.length = n + 1) (hp : L.Pairwise (fun x y => y.2.re < x.2.re)) (j : Fin n) :
    ∑ k : {k : Fin n // j ≤ k}, cE 𝕜 n L k.1 < -((n : ℝ) - j.val) * (dd 𝕜 : ℝ) / 2 := by
  unfold cE
  rw [← Finset.mul_sum, sum_telescope_ge_index n (eU n L) j]
  have h1 : eU n L n = (L.getD n 0).2.re - (n : ℝ) / 2 := by rw [eU, if_neg (lt_irrefl _)]
  have h2 : eU n L j.val = (L.getD (n - 1 - j.val) 0).2.re + (n : ℝ) / 2 - j.val := by rw [eU, if_pos j.2]
  have h3 : (L.getD n 0).2.re < (L.getD (n - 1 - j.val) 0).2.re := by
    have hj := j.2
    rw [List.getD_eq_getElem _ _ (by omega : n < L.length), List.getD_eq_getElem _ _ (by omega : n - 1 - j.val < L.length)]
    exact (List.pairwise_iff_getElem.1 hp) _ _ _ _ (by omega)
  rw [h1, h2]
  have := realDegree_pos₁₂ (𝕜 := 𝕜)
  nlinarith

theorem prodE (hhsu : ArchimedeanRankinSelberg.IwasawaTorusProductFormula) (L : List CharacterEntry) (x : Fin n → 𝕜) (y : GL (Fin (n + 1)) 𝕜) (t : Fin (n + 1) → 𝕜ˣ) (o : GL (Fin (n + 1)) 𝕜) (hy : Uni y) (ho : IsUnitaryGL o)
    (h : sg (n + 1) * ur x = y * dg t * o) : ∏ i, md (t i).val ^ eK n L i = PP L x := by
  have H := hhsu 𝕜 n x y t o hy ho h
  have hpos : ∀ i, 0 < ‖(t i).val‖ := fun i => norm_pos_iff.2 (t i).ne_zero
  have e1 : ∀ i, md (t i).val ^ eK n L i = (‖(t i).val‖ ^ 2) ^ ((dd 𝕜 : ℝ) / 2 * eU n L i.val) := fun i => by
    rw [md, pw _ (hpos i)]; rfl
  simp only [e1]
  rw [tel n (fun i => ‖(t i).val‖ ^ 2) (fun i => (dd 𝕜 : ℝ) / 2 * eU n L i.val) (fun j => ∏ a : {a : Fin (n + 1) // j ≤ a}, ‖(t a.1).val‖ ^ 2)
    (fun i => Finset.prod_pos fun a _ => by have := hpos a.1; positivity) (prodL n fun a => ‖(t a).val‖ ^ 2) (fun j => prod_subtype_castSucc_le n (fun a => ‖(t a).val‖ ^ 2) j)]
  have h0 : ∏ a : {a : Fin (n + 1) // (0 : Fin (n + 1)) ≤ a}, ‖(t a.1).val‖ ^ 2 = 1 := by
    rw [H 0]
    rw [Finset.sum_eq_zero (fun k _ => absurd k.2 (by simp)), add_zero]
  rw [h0, Real.one_rpow, one_mul, PP]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [H j.succ, sum_subtype_lt_succ n (fun k => ‖x k‖ ^ 2) j, cE]
  congr 1
  simp only [Fin.val_succ, Fin.val_castSucc]; ring

end GeneralLinearForms.Proofs₂.TelescopingExponentProduct₂
