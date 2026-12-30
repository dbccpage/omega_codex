import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ConvergentPowerSeries
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.Holomorphy

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.D
variable {g : ℕ} {R : Type} [CommRing R]

abbrev UnorderedIndexPair (g : ℕ) := Sym2 (Fin g)
def vv (p : UnorderedIndexPair g) : Fin g → ℤ := Sym2.lift ⟨fun a b => Pi.single a 1 + Pi.single b 1, fun _ _ => add_comm _ _⟩ p
def lf (p : UnorderedIndexPair g) (x : Fin g → R) : R := ∑ i, (vv p i : R) * x i
def MatrixOfPairWeights (w : UnorderedIndexPair g → R) : Mat R g := of fun i j => ∑ p, w p * ((vv p i : R) * vv p j)
def Co (Ω : Mat R g) (w : UnorderedIndexPair g → R) : Prop := ∀ x, x ⬝ᵥ Ω *ᵥ x = ∑ p, w p * lf p x ^ 2

theorem pairLinearForm_mk (a b : Fin g) (x : Fin g → R) : lf s(a, b) x = x a + x b := by
  simp [lf, vv, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem hasCoordinates_symmetricMatrix (w : UnorderedIndexPair g → R) : Co (MatrixOfPairWeights w) w := fun x => by
  simp only [dotProduct, mulVec, MatrixOfPairWeights, of_apply, lf, sq, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by ring

theorem Co.add {Ω Ω' : Mat R g} {w w'} (a : Co Ω w) (b : Co Ω' w') : Co (Ω + Ω') (w + w') := fun x => by
  rw [add_mulVec, dotProduct_add, a x, b x, ← Finset.sum_add_distrib]
  simp [add_mul]

theorem exists_co (Ω : Mat ℂ g) : ∃ w, Co Ω w := by
  refine ⟨∑ i, ∑ j, (Pi.single s(i, j) (Ω i j / 2) - Pi.single s(i, i) (Ω i j / 8) - Pi.single s(j, j) (Ω i j / 8)), fun x => ?_⟩
  simp only [dotProduct, mulVec, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, pairLinearForm_mk]
  ring

theorem symmMatrixOfPairs_isSymm (w : UnorderedIndexPair g → R) : (MatrixOfPairWeights w).IsSymm := by
  ext i j; simp [MatrixOfPairWeights, mul_comm]

theorem symmMatrixOfPairs_im (w : UnorderedIndexPair g → ℂ) : (MatrixOfPairWeights w).map im = MatrixOfPairWeights fun p => (w p).im := by
  ext i j; simp [MatrixOfPairWeights]

theorem sieg_of {Ω : Mat ℂ g} (s : Ω.IsSymm) (h : ∀ v : Fin g → ℝ, v ≠ 0 → 0 < v ⬝ᵥ Ω.map im *ᵥ v) : Sieg Ω := by
  refine ⟨s, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => by simpa using h v hv⟩
  ext i j; simp [s.apply]

theorem siegel_symmMatrixOfPairs {w : UnorderedIndexPair g → ℂ} (h : ∀ p, 0 < (w p).im) : Sieg (MatrixOfPairWeights w) := by
  refine sieg_of (symmMatrixOfPairs_isSymm w) fun v hv => ?_
  rw [symmMatrixOfPairs_im, hasCoordinates_symmetricMatrix]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine Finset.sum_pos' (fun p _ => mul_nonneg (h p).le (sq_nonneg _)) ⟨s(i, i), Finset.mem_univ _, mul_pos (h _) ?_⟩
  rw [pairLinearForm_mk, ← two_mul]
  exact sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hi)

variable (β : CharacteristicVector₂ (g + g))
def nu (l : Fin g → ℤ) : Fin g → ℤ := fun i => 4 * l i + (β (Fin.castAdd g i) : ℕ)
def ex (l : Fin g → ℤ) : UnorderedIndexPair g →₀ ℕ := Finsupp.equivFunOnFinite.symm fun p => (lf p (nu β l)).natAbs ^ 2
def ph (l : Fin g → ℤ) : ℂ := exp (Real.pi * I * (((2 : ℂ) • zc l + rc (fs (ch β))) ⬝ᵥ rc (sn (ch β))))

theorem ex_fin (d : UnorderedIndexPair g →₀ ℕ) : {l | ex β l = d}.Finite := by
  refine (Set.finite_Icc (fun i => -(d s(i, i) : ℤ) - 3) fun i => (d s(i, i) : ℤ) + 3).subset ?_
  rintro l rfl
  have k : ∀ i, ((ex β l s(i, i) : ℕ) : ℤ) = (nu β l i + nu β l i) ^ 2 := fun i => by simp [ex, pairLinearForm_mk]
  have b : ∀ i, ((β (Fin.castAdd g i) : ℕ) : ℤ) < 4 := fun i => by exact_mod_cast (β _).2
  have c : ∀ i, 0 ≤ ((β (Fin.castAdd g i) : ℕ) : ℤ) := fun i => by positivity
  constructor <;> intro i <;> simp only [k] <;> have := b i <;> have := c i <;>
    have e : nu β l i = 4 * l i + (β (Fin.castAdd g i) : ℕ) := rfl
  · nlinarith [sq_nonneg (nu β l i + 1), sq_nonneg (nu β l i)]
  · nlinarith [sq_nonneg (nu β l i - 1), sq_nonneg (nu β l i)]

theorem phase_pow_thirtyTwo (l : Fin g → ℤ) : ph β l ^ 32 = 1 := by
  rw [ph, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨∑ i, (8 * l i + (β (Fin.castAdd g i) : ℕ)) * (β (Fin.natAdd g i) : ℕ), ?_⟩
  simp only [dotProduct, Finset.mul_sum, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zc, rc, fs, sn, ch]; ring

theorem phase_mem_algebraicNumbers (l : Fin g → ℤ) : ph β l ∈ Qb := by
  rw [mem_algebraicClosure_iff]
  exact IsAlgebraic.of_pow (by norm_num : 0 < 32) (by rw [phase_pow_thirtyTwo]; exact isAlgebraic_one)

def th : MvPowerSeries (UnorderedIndexPair g) ℂ := fun d => ∑ l ∈ (ex_fin β d).toFinset, ph β l
def expCoordinates (w : UnorderedIndexPair g → ℂ) : UnorderedIndexPair g → ℂ := fun p => exp (Real.pi * I * w p / 16)

theorem th_mem (d) : MvPowerSeries.coeff d (th β) ∈ Qb := sum_mem fun l _ => phase_mem_algebraicNumbers β l

theorem rep_th {Ω : Mat ℂ g} {w} (h : Sieg Ω) (c : Co Ω w) : Rep (th β) (expCoordinates w) (nul Ω β) := by
  obtain ⟨H, hH, hr⟩ := h.exists_reg
  have s := (Summable.of_norm_bounded (gaussian_sum_bound hH (fs (ch β))).1.summable
    fun l => norm_theta_term_le_prod_gaussianWeight (by linarith) hr (fs (ch β)) (sn (ch β)) l).hasSum
  have := fib s (ex β) (fun d => (ex_fin β d).toFinset) (by simp)
  unfold Rep
  convert this using 2 with d
  swap
  · rfl
  change (∑ l ∈ _, _) * _ = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have e : ex β l = d := by simpa using hl
  rw [mul_add, exp_add, mul_comm, ← e, c, Finset.mul_sum, Complex.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [expCoordinates, ← Complex.exp_nat_mul]
  congr 1
  have k : ((ex β l p : ℕ) : ℂ) = ((lf p (nu β l) : ℤ) : ℂ) ^ 2 := by
    have : ((ex β l p : ℕ) : ℤ) = lf p (nu β l) ^ 2 := by simp [ex]
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
  have k2 : ((lf p (nu β l) : ℤ) : ℂ) = 4 * lf p (zc l + rc (fs (ch β))) := by
    simp only [lf, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [nu, zc, rc, fs, ch]; ring
  rw [k, k2]; ring

end MumfordTateTateForms.LG.LevelRing.D
