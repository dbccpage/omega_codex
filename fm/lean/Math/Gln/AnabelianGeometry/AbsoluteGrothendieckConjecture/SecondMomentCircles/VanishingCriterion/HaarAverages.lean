import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.DigitsAndCells
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.RootsOfUnity

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def latticeResidues (n : ℕ) (x : Lat p ι) : ι → Fin (p ^ n) := fun i => ⟨padicDigits n (x i), padicDigits_lt n (x i)⟩

def latticeResidueLift (n : ℕ) (a : ι → Fin (p ^ n)) : Lat p ι := fun i => (((a i : ℕ) : ℤ_[p]))

theorem latticeReduction_lift (n : ℕ) (a : ι → Fin (p ^ n)) : latticeResidues n (latticeResidueLift (p := p) n a) = a :=
  funext fun i => Fin.ext (padicDigits_natCast_of_lt n _ (a i).2)

theorem latticeReduction_eq_iff (n : ℕ) (x y : Lat p ι) :
    latticeResidues n x = latticeResidues n y ↔ ∀ i, ‖x i - y i‖ ≤ InvPrimePow₂ p n := by
  simp only [funext_iff, Fin.ext_iff, latticeResidues]
  exact forall_congr' fun i => padicDigits_eq_iff n _ _

theorem norm_sub_lift_latticeReduction_le (n : ℕ) (x : Lat p ι) : ∀ i, ‖x i - latticeResidueLift n (latticeResidues n x) i‖ ≤ InvPrimePow₂ p n :=
  fun i => norm_sub_padicDigits_le n (x i)

theorem level_mono₂ {Y : Type} (f : Lat p ι → Y) (n m : ℕ) (h : Lev p f n) (hm : n ≤ m) :
    Lev p f m := by
  intro x y hxy
  apply h
  intro i
  refine (hxy i).trans ?_
  exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)

def levelAverage (n : ℕ) (f : Lat p ι → ℂ_[p]) : ℂ_[p] :=
  ((p : ℂ_[p]) ^ (n * Fintype.card ι))⁻¹ * ∑ a : ι → Fin (p ^ n), f (latticeResidueLift n a)

def digitResidueEquiv (n : ℕ) : Fin (p ^ (n + 1)) ≃ Fin p × Fin (p ^ n) :=
  (finCongr (pow_succ' p n)).trans finProdFinEquiv.symm

theorem digitResidueEquiv_val (n : ℕ) (c : Fin (p ^ (n + 1))) :
    (c : ℕ) = ((digitResidueEquiv n c).2 : ℕ) + p ^ n * ((digitResidueEquiv n c).1 : ℕ) := by
  show (c : ℕ) = ((finProdFinEquiv.symm (finCongr (pow_succ' p n) c)).2 : ℕ) +
    p ^ n * ((finProdFinEquiv.symm (finCongr (pow_succ' p n) c)).1 : ℕ)
  generalize hy : finProdFinEquiv.symm (finCongr (pow_succ' p n) c) = y
  have h := congrArg Fin.val (congrArg finProdFinEquiv hy)
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem levelAverage_succ (n : ℕ) (f : Lat p ι → ℂ_[p]) (hf : Lev p f n) : levelAverage (n + 1) f = levelAverage n f := by
  classical
  let e : (ι → Fin (p ^ (n + 1))) ≃ (ι → Fin p) × (ι → Fin (p ^ n)) :=
    (Equiv.piCongrRight fun _ => digitResidueEquiv n).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  have hsum : ∑ c : ι → Fin (p ^ (n + 1)), f (latticeResidueLift (n + 1) c) =
      ∑ x : (ι → Fin p) × (ι → Fin (p ^ n)), f (latticeResidueLift n x.2) := by
    refine Fintype.sum_equiv e _ _ (fun c => ?_)
    apply hf
    intro i
    show ‖((c i : ℕ) : ℤ_[p]) - ((((digitResidueEquiv n (c i)).2 : ℕ) : ℤ_[p]))‖ ≤ InvPrimePow₂ p n
    rw [digitResidueEquiv_val n (c i)]
    push_cast
    rw [add_sub_cancel_left, norm_mul, norm_pow, PadicInt.norm_p]
    calc ((p : ℝ)⁻¹) ^ n * ‖(((digitResidueEquiv n (c i)).1 : ℕ) : ℤ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ n * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
      _ = InvPrimePow₂ p n := by rw [mul_one, inv_pow]; show _ = (p : ℝ) ^ (-(n : ℤ)); rw [zpow_neg, zpow_natCast]
  have hcard : (Fintype.card (ι → Fin p) : ℂ_[p]) = (p : ℂ_[p]) ^ Fintype.card ι := by
    simp [Fintype.card_fun, Fintype.card_fin]
  rw [levelAverage, levelAverage, hsum]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hcard]
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [show (n + 1) * Fintype.card ι = n * Fintype.card ι + Fintype.card ι by ring, pow_add]
  field_simp

theorem levelAverage_eq_of_level (f : Lat p ι → ℂ_[p]) (n m : ℕ) (hn : Lev p f n) (hm : Lev p f m) :
    levelAverage n f = levelAverage m f := by
  have key : ∀ n, Lev p f n → ∀ j, levelAverage (n + j) f = levelAverage n f := by
    intro n hn j
    induction j with
    | zero => rfl
    | succ j ih => rw [← add_assoc, levelAverage_succ _ _ (level_mono₂ f n _ hn (by omega)), ih]
  have h1 := key n hn (max n m - n)
  have h2 := key m hm (max n m - m)
  rw [show n + (max n m - n) = max n m by omega] at h1
  rw [show m + (max n m - m) = max n m by omega] at h2
  rw [← h1, h2]

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
