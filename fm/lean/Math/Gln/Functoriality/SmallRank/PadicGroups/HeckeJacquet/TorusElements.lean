import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.InertPlace
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex OddFormMatrix evO ixE Split LocalOddUnitary chosenPlaceAbove₂)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac UnitaryBaseChange.LocalDoubleCosetMatching UnitaryBaseChange.ContractingHeckeOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.JacquetHeckeEigenvector
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def uP (k : ℤ) : (SemilocalCompletion v)ˣ := (MulEquiv.piUnits (M := fun w : Ov v => Fv E w.1)).symm fun w => unif w.1 ^ k
theorem evalPlaceAbove_uniformizerPow (k : ℤ) (w : Ov v) : evO w (uP (v := v) k).val = (unif w.1 ^ k).val := rfl
theorem uP_zero : uP (v := v) 0 = 1 := by
  simp only [uP, zpow_zero]; exact map_one _
theorem μ3_anti {i : ℕ} (hi : i ≤ n) (a a' : ℕ) : Antitone (μ3 n i a a') := fun x y h => by
  have h' : (x : ℕ) ≤ y := h
  simp only [μ3]
  split_ifs <;> omega
theorem μ3_rev {i : ℕ} (hi : i ≤ n) {a a' : ℕ} (ha : 1 ≤ a) (ha' : 1 ≤ a') {x y : Fin (2 * n + 1)} {x' y' : Fin (2 * n + 1)}
    (hx : (x' : ℕ) = 2 * n - x) (hy : (y' : ℕ) = 2 * n - y) (h : μ3 n i a a' x = μ3 n i a a' y) :
    μ3 n i a a' x' = μ3 n i a a' y' := by
  have := x.2; have := y.2
  simp only [μ3] at h ⊢
  split_ifs at h ⊢ <;> omega
def τ3 (n i : ℕ) (v : V E) (p : ℕ × ℕ) (x : OddUnitaryIndex n) : (SemilocalCompletion v)ˣ := uP (μ3 n i p.1 p.2 (ixE n x))
def t3 (n i : ℕ) (v : V E) (p : ℕ × ℕ) : LocalInvolutionMatrixUnits n v := dH (τ3 n i v p)
theorem toLocalGL_torusElement_eq_cocharElement (i : ℕ) (p : ℕ × ℕ) : toH (chosenPlaceAbove₂ v) (t3 n i v p) = SymplecticTransfer.tμ _ _ (μ3 n i p.1 p.2) := by
  rw [t3, toGeneralLinear_diagonalUnit]
  refine Units.ext ?_
  show (diagonal _ : Matrix _ _ _) = diagonal _
  congr 1; funext a
  simp [τ3, evalPlaceAbove_uniformizerPow]
section ns
variable (hv : ¬ Split v)
include hv
theorem norm_uP (k : ℤ) : ‖(uP (v := v) k).val‖ = UnitaryLift.residueCardAbove v ^ (-k) := by
  rw [UnitaryLift.semilocalCompletion_norm_eq_of_not_split hv (chosenPlaceAbove₂ v), evalPlaceAbove_uniformizerPow, norm_unif_zpow]; rfl
theorem uP_inj {k l : ℤ} (h : ‖(uP (v := v) k).val‖ = ‖(uP (v := v) l).val‖) : k = l := by
  rw [norm_uP hv, norm_uP hv] at h
  exact neg_injective (zpow_right_injective₀ (zero_lt_one.trans (one_lt_residueCard₇ _)) (one_lt_residueCard₇ _).ne' h)
theorem kind_t3 {i : ℕ} (hi : i ≤ n) {j : ℕ} (hj : 1 ≤ j) {p : ℕ × ℕ} (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) :
    Kind (PrincipalLevelSubgroup n v j) (t3 n i v p) := by
  refine Or.inr ⟨τ3 n i v p, rfl, Or.inr ⟨⟨j, hj, rfl⟩, fun a b hab => ?_, fun a b e => ?_, ?_, fun a b e => ?_⟩⟩
  · simp only [τ3]
    rw [norm_uP hv, norm_uP hv]
    exact zpow_le_zpow_right₀ (one_lt_residueCard₇ _).le (neg_le_neg (μ3_anti hi _ _ hab))
  · simp only [τ3] at e ⊢
    rw [uP_inj hv e]
  · have : μ3 n i p.1 p.2 (ixE n (.inr ())) = 0 := by
      have hn : ((ixE n (.inr ()) : Fin (2 * n + 1)) : ℕ) = n := rfl
      simp only [μ3, hn]
      split_ifs <;> omega
    simp only [τ3, this, uP_zero]
  · simp only [τ3] at e ⊢
    have e' := uP_inj hv (congrArg (fun x : (SemilocalCompletion v)ˣ => ‖x.val‖) e)
    have := μ3_rev hi h1 h2 (indexEquiv_swap_val a) (indexEquiv_swap_val b) e'
    have e2 : ∀ x : OddUnitaryIndex n, Sum.map Sum.swap id x = sw n x := fun _ => rfl
    rw [e2, e2, this]
end ns
theorem δnh_μ3 (hv : ¬ Split v) {i : ℕ} (hi : i ≤ n) :
    δnh (chosenPlaceAbove₂ v).1 (μ3 n i 1 1) = UnitaryLift.δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) ^ 2 := by
  set Q := qv (chosenPlaceAbove₂ v).1 with hQ
  let f : Fin (2 * n + 1) → ℝ := fun p => Q ^ (-((((2 * n + 1 : ℕ) : ℝ) - 1) / 2 - ((p : ℕ) : ℝ)) * ((μ3 n i 1 1 p : ℤ) : ℝ))
  let g : Fin n → ℝ := fun a => Q ^ (-((n : ℤ) - ((a : ℕ) : ℤ)) * om n i a)
  have k1 : ∀ a : Fin n, μ3 n i 1 1 (ixE n (.inl (.inl a))) = om n i a := fun a => by
    have ha : ((ixE n (.inl (.inl a)) : Fin (2 * n + 1)) : ℕ) = a := rfl
    have := a.2
    simp only [μ3, om, ha]
    split_ifs <;> omega
  have k2 : ∀ a : Fin n, μ3 n i 1 1 (ixE n (.inl (.inr a))) = -om n i a := fun a => by
    have ha : ((ixE n (.inl (.inr a)) : Fin (2 * n + 1)) : ℕ) = 2 * n - a := rfl
    have := a.2
    simp only [μ3, om, ha]
    split_ifs <;> omega
  have f1 : ∀ a, f (ixE n (.inl (.inl a))) = g a := fun a => by
    have ha : ((ixE n (.inl (.inl a)) : Fin (2 * n + 1)) : ℕ) = a := rfl
    simp only [f, g, k1, ha]
    rw [← Real.rpow_intCast]; congr 1; push_cast; ring
  have f2 : ∀ a, f (ixE n (.inl (.inr a))) = g a := fun a => by
    have ha : ((ixE n (.inl (.inr a)) : Fin (2 * n + 1)) : ℕ) = 2 * n - a := rfl
    have hc : ((2 * n - (a : ℕ) : ℕ) : ℝ) = 2 * n - (a : ℕ) := by
      rw [Nat.cast_sub (by have := a.2; omega)]; push_cast; rfl
    simp only [f, g, k2, ha]
    rw [← Real.rpow_intCast, hc]; congr 1; push_cast; ring
  have f3 : ∀ u, f (ixE n (.inr u)) = 1 := fun u => by
    have hn : ((ixE n (.inr u) : Fin (2 * n + 1)) : ℕ) = n := rfl
    have : μ3 n i 1 1 (ixE n (.inr u)) = 0 := by
      simp only [μ3, hn]
      split_ifs <;> omega
    simp only [f, this]; simp
  have hG : UnitaryLift.δG (UnitaryLift.omV (chosenPlaceAbove₂ v) n i) = ∏ a, g a := by
    rw [UnitaryLift.δG, UnitaryLift.prod_placesOver_of_not_split hv (chosenPlaceAbove₂ v)]
    simp only [UnitaryLift.omV, Pi.single_eq_same, g]
    rfl
  calc δnh (chosenPlaceAbove₂ v).1 (μ3 n i 1 1) = ∏ p, f p := rfl
    _ = ∏ x : OddUnitaryIndex n, f (ixE n x) := (Equiv.prod_comp (ixE n) f).symm
    _ = (∏ a, f (ixE n (.inl (.inl a)))) * (∏ a, f (ixE n (.inl (.inr a)))) * ∏ u, f (ixE n (.inr u)) := by
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    _ = _ := by simp only [f1, f2, f3, hG]; simp [sq]
end UnitaryBaseChange.JacquetHeckeEigenvector
