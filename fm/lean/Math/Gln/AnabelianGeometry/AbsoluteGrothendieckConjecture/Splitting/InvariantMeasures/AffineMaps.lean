import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
namespace AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def AllCoordsDvdPow {h : ℕ} (s : ℕ) (e : Fin h → ℤ_[p]) : Prop := ∀ i, (p : ℤ_[p]) ^ s ∣ e i
def HasExactValuation {h : ℕ} (v : ℕ) (e : Fin h → ℤ_[p]) : Prop := AllCoordsDvdPow v e ∧ ¬ AllCoordsDvdPow (v + 1) e
def IsOneModPrime {h : ℕ} (A : Matrix (Fin h) (Fin h) ℤ_[p]) : Prop :=
  ∀ (s : ℕ) (e : Fin h → ℤ_[p]), AllCoordsDvdPow s e → AllCoordsDvdPow (s + 1) (e ᵥ* A - e)
def IsAffineWithLinearPart {h : ℕ} (T : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]) (A : Matrix (Fin h) (Fin h) ℤ_[p]) : Prop :=
  ∀ y w, T (y + w) = T y + w ᵥ* A

variable {h : ℕ}

theorem pPowDvd_add {s : ℕ} {e e' : Fin h → ℤ_[p]} (h1 : AllCoordsDvdPow s e) (h2 : AllCoordsDvdPow s e') : AllCoordsDvdPow s (e + e') :=
  fun i => by simpa using dvd_add (h1 i) (h2 i)

theorem pPowDvd_sub {s : ℕ} {e e' : Fin h → ℤ_[p]} (h1 : AllCoordsDvdPow s e) (h2 : AllCoordsDvdPow s e') : AllCoordsDvdPow s (e - e') :=
  fun i => by simpa using dvd_sub (h1 i) (h2 i)

theorem pPowDvd_of_le {s t : ℕ} {e : Fin h → ℤ_[p]} (hst : s ≤ t) (he : AllCoordsDvdPow t e) : AllCoordsDvdPow s e :=
  fun i => (pow_dvd_pow _ hst).trans (he i)

theorem pPowDvd_smul {s : ℕ} (c : ℤ_[p]) {e : Fin h → ℤ_[p]} (he : AllCoordsDvdPow s e) : AllCoordsDvdPow s (c • e) :=
  fun i => by simpa using dvd_mul_of_dvd_right (he i) c

theorem pPowDvd_succ_p_smul {s : ℕ} {e : Fin h → ℤ_[p]} (he : AllCoordsDvdPow s e) : AllCoordsDvdPow (s + 1) ((p : ℤ_[p]) • e) :=
  fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, pow_succ']
    exact mul_dvd_mul_left _ (he i)

theorem pPowDvd_zero (s : ℕ) : AllCoordsDvdPow s (0 : Fin h → ℤ_[p]) := fun i => by simp

theorem pPowDvd_sum {s : ℕ} {ι : Type} (t : Finset ι) (e : ι → Fin h → ℤ_[p]) (he : ∀ x ∈ t, AllCoordsDvdPow s (e x)) :
    AllCoordsDvdPow s (∑ x ∈ t, e x) := fun i => by
  rw [Finset.sum_apply]
  exact Finset.dvd_sum fun x hx => he x hx i

theorem pPowDvd_vecMul {s : ℕ} {e : Fin h → ℤ_[p]} (A : Matrix (Fin h) (Fin h) ℤ_[p]) (he : AllCoordsDvdPow s e) :
    AllCoordsDvdPow s (e ᵥ* A) := fun i => by
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (he j) _

theorem congrOneModP_of_dvd (A : Matrix (Fin h) (Fin h) ℤ_[p]) (hA : ∀ i j, (p : ℤ_[p]) ∣ A i j - (1 : Matrix (Fin h) (Fin h) ℤ_[p]) i j) :
    IsOneModPrime A := by
  intro s e he i
  have e1 : e ᵥ* A - e = e ᵥ* (A - 1) := by rw [Matrix.vecMul_sub, Matrix.vecMul_one]
  rw [e1]
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.dvd_sum fun j _ => by rw [pow_succ]; exact mul_dvd_mul (he j) (by simpa using hA j i)

theorem congrOneModP_mul {A B : Matrix (Fin h) (Fin h) ℤ_[p]} (hA : IsOneModPrime A) (hB : IsOneModPrime B) : IsOneModPrime (A * B) := by
  intro s e he
  have e1 : e ᵥ* (A * B) - e = ((e ᵥ* A) ᵥ* B - e ᵥ* A) + (e ᵥ* A - e) := by
    rw [Matrix.vecMul_vecMul]; abel
  rw [e1]
  exact pPowDvd_add (hB s _ (pPowDvd_vecMul A he)) (hA s e he)

theorem congrOneModP_pow {A : Matrix (Fin h) (Fin h) ℤ_[p]} (hA : IsOneModPrime A) (n : ℕ) : IsOneModPrime (A ^ n) := by
  induction n with
  | zero => intro s e _; rw [pow_zero, Matrix.vecMul_one, sub_self]; exact pPowDvd_zero _
  | succ n ih => rw [pow_succ]; exact congrOneModP_mul ih hA

theorem affine_iterate {T : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]} {A : Matrix (Fin h) (Fin h) ℤ_[p]}
    (hT : IsAffineWithLinearPart T A) (n : ℕ) : IsAffineWithLinearPart (T^[n]) (A ^ n) := by
  induction n with
  | zero => intro y w; simp
  | succ n ih =>
    intro y w
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hT, Matrix.vecMul_vecMul, ← pow_succ]

theorem affine_iterate_sub_eq_sum {T : (Fin h → ℤ_[p]) → Fin h → ℤ_[p]} {A : Matrix (Fin h) (Fin h) ℤ_[p]}
    (hT : IsAffineWithLinearPart T A) (y : Fin h → ℤ_[p]) (n : ℕ) :
    T^[n] y - y = ∑ i ∈ Finset.range n, (T y - y) ᵥ* A ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : T^[n] y = y + (T^[n] y - y) := by abel
    rw [Function.iterate_succ_apply', e1, hT, ih, Finset.sum_range_succ', pow_zero, Matrix.vecMul_one,
      Matrix.sum_vecMul]
    simp only [Matrix.vecMul_vecMul, ← pow_succ]
    abel

end
end AbsoluteGrothendieck.WeightTowerSplitting.InvariantMeasures
