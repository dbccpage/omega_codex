import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Chains.Duality
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
variable {p : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} (κ : X.KroneckerData R)
  {S : Set (Pl K)} {la : (Af K)ˣ → R} (lev : IsLev p S) (ch : (p : R) = 0) (h : IsClassFn S la) (k : KillsJ S la)
include lev ch h k

theorem zetaOne_second (g g' : (Af K)ˣ) : zetaOne κ S (fun x => la (x * g * g') - la (x * g) - la (x * g') + la x) = 0 := by
  have nil : IsNilpotent (p : R) := ch ▸ .zero
  have c := RankOneMeasure.classFn_translates X lev.finite h (zetaOne κ S)
  have t := RankOneMeasure.classFn_mul h
  obtain ⟨F, hF⟩ : ∃ F : (Af K)ˣ → R, ∀ g, zetaOne κ S (fun x => la (x * g)) = F g := ⟨_, fun _ => rfl⟩
  simp only [hF] at c
  have a (v) (nv : v ∉ S) (g) : F g - F (unif v * g) = F 1 - F (unif v * 1) := by
    have := RankOneMeasure.const_of_unif X (RankOneMeasure.lev_insert lev v)
      (RankOneMeasure.classFn_translates X (lev.finite.insert v) (RankOneMeasure.classFn_insert h v) (zetaOne κ (insert v S))) (fun q nq g => by
        simpa only [mul_assoc, mul_comm g] using
          RankOneMeasure.zetaOne_unif κ lev ch (t g) (fun x y => by simpa only [mul_right_comm _ g] using k (x * g) y) nv nq) g
    simpa only [RankOneMeasure.zetaOne_insert κ lev nil (t _) nv, mul_assoc, hF] using this
  have b := RankOneMeasure.const_of_unif X lev (RankOneMeasure.classFn_op (RankOneMeasure.classFn_mul c g') c (· - ·)) (fun v nv x => by
    rw [mul_comm x, mul_assoc]; linear_combination a v nv x - a v nv (x * g')) g
  have sub {l l' : (Af K)ˣ → R} (h : IsClassFn S l) (h' : IsClassFn S l') : zetaOne κ S (fun x => l x - l' x) = zetaOne κ S l - zetaOne κ S l' := by
    simpa [neg_add_eq_sub, Pi.sub_def] using zetaOne_lin κ lev nil h' h (-1)
  have := sub (RankOneMeasure.classFn_op (t (g * g')) (t g) (· - ·)) (RankOneMeasure.classFn_op (t (1 * g')) (t 1) (· - ·))
  rw [sub (t _) (t _), sub (t _) (t _)] at this
  simp only [hF, b, sub_self] at this
  simpa only [one_mul, mul_one, mul_assoc, ← sub_add] using this

theorem zetaOne_translate {g : (Af K)ˣ} {m : ℕ} (hm : ¬ p ∣ m) (per : ∀ x, la (x * g ^ m) = la x) :
    zetaOne κ S (fun x => la (x * g)) = zetaOne κ S la := by
  have nil : IsNilpotent (p : R) := ch ▸ .zero
  have t := RankOneMeasure.classFn_mul h
  have sub {l l' : (Af K)ˣ → R} (h : IsClassFn S l) (h' : IsClassFn S l') : zetaOne κ S (fun x => l x - l' x) = zetaOne κ S l - zetaOne κ S l' := by
    simpa [neg_add_eq_sub, Pi.sub_def] using zetaOne_lin κ lev nil h' h (-1)
  have a (n : ℕ) : zetaOne κ S (fun x => la (x * g ^ n)) - zetaOne κ S la = n * (zetaOne κ S (fun x => la (x * g)) - zetaOne κ S la) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := zetaOne_second κ lev ch h k (g ^ n) g
      simp only [sub_add, mul_assoc, ← pow_succ] at this
      rw [sub (RankOneMeasure.classFn_op (t _) (t _) (· - ·)) (RankOneMeasure.classFn_op (t _) h (· - ·)), sub (t _) (t _), sub (t _) h] at this
      push_cast
      linear_combination this + ih
  have u : IsUnit (m : R) := isCoprime_zero_left.1 (ch ▸ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm).cast)
  simpa only [per, sub_self, u.mul_right_eq_zero, sub_eq_zero] using (a m).symm

end ArtinAllFields.Zeta
