import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.Identities
import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.StepChange

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Real
open Integers (placesOver PrimePlace locDist)
variable {S : Finset Nat.Primes} {f g : ℕ → ℝ} {b c ε η : ℝ}

def avg (S : Finset Nat.Primes) (f : ℕ → ℝ) : ℝ := ∑ q ∈ S, log q / q / weight S * f q

theorem avg_sub : avg S (fun q => f q - g q) = avg S f - avg S g := by simp [avg, mul_sub]

theorem avg_add : avg S (fun q => f q + g q) = avg S f + avg S g := by simp [avg, mul_add, Finset.sum_add_distrib]

section
variable (n : S.Nonempty)
include n

theorem avg_const (c) : avg S (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, ← Finset.sum_div, ← weight, div_self (weight_pos n).ne', one_mul]

theorem avg_mono (l : ∀ q ∈ S, f q ≤ g q) : avg S f ≤ avg S g :=
  Finset.sum_le_sum fun q m => mul_le_mul_of_nonneg_left (l q m) (div_pos (log_div_pos q) (weight_pos n)).le

theorem avg_le (l : ∀ q ∈ S, f q ≤ c) : avg S f ≤ c := (avg_mono n l).trans_eq (avg_const n c)

theorem le_avg (l : ∀ q ∈ S, c ≤ f q) : c ≤ avg S f := (avg_const n c).ge.trans (avg_mono n l)

theorem abs_avg_sub_le : |avg S f - avg S g| ≤ avg S fun q => |f q - g q| := by
  rw [abs_sub_le_iff, ← avg_sub, ← avg_sub]
  exact ⟨avg_mono n fun _ _ => le_abs_self _, avg_mono n fun _ _ => (le_abs_self _).trans_eq (abs_sub_comm ..)⟩

theorem abs_sub_avg_le {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {v : ℝ} {V : ℕ → ℝ} (h : Integrates f v) (k : ∀ q, Integrates (F q) (V q)) (p : 0 ≤ b)
    (l : ∀ t, |f t - avg S (F · t)| ≤ η) (o : ∀ t q, t < -b ∨ b < t → F q t = f t) : |v - avg S V| ≤ 2 * b * η := by
  have I : Integrates (fun t => avg S (F · t)) (avg S V) := .sum S fun q => (k q).mul _
  have e (t) (m : t < -b ∨ b < t) : avg S (F · t) = f t := by simp only [o t _ m, avg_const n]
  exact abs_sub_le_iff.2 ⟨(h.sub I).le_of_bounded p (fun t => (abs_sub_le_iff.1 (l t)).1) fun t m => by simp [e t m],
    (I.sub h).le_of_bounded p (fun t => (abs_sub_le_iff.1 (l t)).2) fun t m => by simp [e t m]⟩

theorem abs_pair_sub_avg {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : GaussianFoundations.Flag α} {y' z' : ℕ → GaussianFoundations.Flag α} (h : y.HasFiniteBoundedLaw b)
    (k : z.HasFiniteBoundedLaw b) (h' : ∀ q, (y' q).HasFiniteBoundedLaw b) (k' : ∀ q, (z' q).HasFiniteBoundedLaw b) (l : ∀ s t, |rk (y s ⊓ z t) - avg S fun q => rk (y' q s ⊓ z' q t)| ≤ η) :
    |pair y z - avg S fun q => pair (y' q) (z' q)| ≤ 16 * b ^ 2 * η := by
  have p := h.nonneg
  have two {a c η : ℝ} {f g : ℕ → ℝ} (s : ℝ) (u : |a - avg S f| ≤ η) (v : |c - avg S g| ≤ η) :
      |(a - if s ≤ 0 then c else 0) - avg S fun q => f q - if s ≤ 0 then g q else 0| ≤ 2 * η := by
    by_cases m : s ≤ 0 <;> simp only [m, ite_true, ite_false, sub_zero, avg_sub] <;> grind
  have one (t) := abs_sub_avg_le n (integrates_meanOn y (z t)) (fun q => integrates_meanOn (y' q) (z' q t)) p
    (fun s => two s (l s t) (by simpa [h.eq_top, fun q => (h' q).eq_top le_rfl] using l (-b) t)) fun s q o => by
      rcases o with o | o
      · simp [h.eq_top o.le, (h' q).eq_top o.le, show s ≤ 0 by linarith]
      · simp [h.eq_bot o, (h' q).eq_bot o, (p.trans_lt o).not_ge]
  refine (abs_sub_avg_le n (integrates_pair y z) (fun q => integrates_pair (y' q) (z' q)) p
    (fun t => two t (one t) (by simpa [k.eq_top, fun q => (k' q).eq_top le_rfl] using one (-b))) fun s q o => ?_).trans_eq (by ring)
  rcases o with o | o
  · simp [k.eq_top o.le, (k' q).eq_top o.le, show s ≤ 0 by linarith]
  · simp [k.eq_bot o, (k' q).eq_bot o, (p.trans_lt o).not_ge]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {u : Z} {X X' : L.Sub Unit} {N N' : ℕ → L.Sub Unit}
  {A A' : L.SubspaceFlag} {F F' : ℕ → L.SubspaceFlag} {τ : Aut L}

theorem MeanLE.avg_le (h : MeanLE P S ε fun ω => f ω.1) (n : S.Nonempty) : avg S f ≤ ε := by
  obtain ⟨δ, i, a, s⟩ := h
  simp only [avg, div_mul_eq_mul_div _ (weight S), ← Finset.sum_div, div_le_iff₀ (weight_pos n)]
  exact (Finset.sum_le_sum fun q m => mul_le_mul_of_nonneg_left
    (by simpa using integral_mono_ae (integrable_const (f q)) (i q m) (a q m)) (log_div_pos q).le).trans s

theorem tr_smul_of_mem_gate (m : τ ∈ P.Gate) (r : P.Rat X) : P.c.tr u (τ • X) = τ • P.c.tr u X :=
  ((P.c.tr u).map_relImage (R := Aut.graph τ) (P.rat_of_const m.1) r).trans (by rw [P.c.tr_const m.1]; rfl)

structure Agrees (P : Plane L Z) (S : Finset Nat.Primes) (ε : ℝ) (u : Z) (X : L.Sub Unit) (N : ℕ → L.Sub Unit) : Prop where
  nonempty : S.Nonempty
  const (q) : P.Const (N q)
  existsRationalApproximant : ∃ Y, P.Rat Y ∧ Bdl Y ∧ ht Y ≤ ε * weight S ∧ P.c.tr u Y = X ∧ MeanLE P S ε fun ω => locDist ω.2 (order P 1 ω) Y (N ω.1)

namespace Agrees

theorem self (n : S.Nonempty) (e : 0 ≤ ε) (c : P.Const X) : Agrees P S ε u X fun _ => X :=
  have k := P.neutral_of_const c
  ⟨n, fun _ => c, X, P.rat_of_const c, k.1, k.2.trans_le (mul_nonneg e (weight_pos n).le), P.c.tr_const c,
    (MeanLE.const 0).mono' one_pos e fun _ r o => by simp [r.locDist_eq o]⟩

variable (h : Agrees P S ε u X N)
include h

theorem nonneg : 0 ≤ ε := let ⟨_, _, _, _, _, m⟩ := h.existsRationalApproximant; m.le h.nonempty fun _ _ => .of_forall fun _ => Integers.locDist_nonneg ..

theorem mono (k : ε ≤ η) : Agrees P S η u X N :=
  let ⟨Y, r, b, l, e, m⟩ := h.existsRationalApproximant; ⟨h.1, h.2, Y, r, b, l.trans (mul_le_mul_of_nonneg_right k (weight_pos h.1).le), e, m.weaken k⟩

theorem rat : P.Rat X := let ⟨_, r, _, _, e, _⟩ := h.existsRationalApproximant; e ▸ P.c.alg_tr u r

theorem tr (u') : Agrees P S ε (u * u') (P.c.tr u' X) N :=
  let ⟨Y, r, b, l, e, m⟩ := h.existsRationalApproximant; ⟨h.1, h.2, Y, r, b, l, by simp [← e], m⟩

theorem gate (g : τ ∈ P.Gate) : Agrees P S ε u (τ • X) fun q => τ • N q := by
  obtain ⟨Y, r, b, l, rfl, m⟩ := h.existsRationalApproximant
  exact ⟨h.1, fun q => by simpa using Aut.mem_emb g.1 (h.2 q), τ • Y, by simpa using Aut.mem_emb (P.rat_of_const g.1) r, by simpa,
    (Aut.ht_smul τ b).trans_le l, tr_smul_of_mem_gate g r, by simpa using m⟩

theorem abs_rk_inf (k : Agrees P S ε u X' N') : |rk (X ⊓ X') - avg S fun q => rk (N q ⊓ N' q)| ≤ 4 * ε := by
  obtain ⟨Y, r, b, l, rfl, m⟩ := h.existsRationalApproximant
  obtain ⟨Y', r', b', l', rfl, m'⟩ := k.existsRationalApproximant
  rw [← (P.c.tr u).map_inf r r', P.c.rk_tr, ← avg_const h.1 (rk (Y ⊓ Y'))]
  have c : MeanLE P S (2 * ε) _ := .cost_meanLE_of_liouville ((cost_lengthBound_inf b b').le (by linarith [ht_nonneg (Bdl.inf b b'), ht_nonneg (Bdl.sup b b')])) one_pos
  refine (abs_avg_sub_le h.1).trans (MeanLE.avg_le ((c.add (m.add m')).mono' one_pos (by linarith) fun ω g o => ?_) h.1)
  simp only [g.locDist_eq o]
  set R := redAt ω.2 (order P 1 ω)
  have a := (abs_rk_sub_le _ _).trans (dist_inf_inf (R Y) (R Y') (R (N ω.1)) (R (N' ω.1)))
  have d := rk_mono (R.inf_le Y Y')
  rw [← redAt_inf (P.neutral_of_const (h.2 _)) (P.neutral_of_const (k.2 _))] at a
  rw [Spec.rk_eq] at a d
  rw [abs_le] at a ⊢; constructor <;> linarith [a.1, a.2]

theorem dist_le (k : Agrees P S ε u X' N') (l : ∀ q ∈ S, dist (N q) (N' q) ≤ η) : dist X X' ≤ η + 16 * ε := by
  have e (X Y : L.Sub Unit) : dist X Y = rk (X ⊓ X) + rk (Y ⊓ Y) - rk (X ⊓ Y) - rk (X ⊓ Y) := by
    simp only [inf_idem, dist_eq_rk]; linarith [rk_sup_add_inf X Y]
  have := avg_le (f := fun q => dist (N q) (N' q)) h.1 l
  simp only [e, avg_sub, avg_add] at this ⊢
  linarith [(abs_le.1 (h.abs_rk_inf h)).2, (abs_le.1 (k.abs_rk_inf k)).2, (abs_le.1 (h.abs_rk_inf k)).1]

end Agrees

structure Fitted (P : Plane L Z) (S : Finset Nat.Primes) (b ε : ℝ) (u : Z) (A : L.SubspaceFlag) (F : ℕ → L.SubspaceFlag) : Prop where
  fewHypothesis : A.HasFiniteBoundedLaw b
  few' (q) : (F q).HasFiniteBoundedLaw b
  inW : A.In P.IsSubspaceOfW
  agrees (t) : Agrees P S ε u (A t) (F · t)

namespace Fitted

theorem self (n : S.Nonempty) (e : 0 ≤ ε) (f : A.HasFiniteBoundedLaw b) (c : A.In P.ConstW) : Fitted P S b ε u A fun _ => A :=
  ⟨f, fun _ => f, fun t => (c t).2, fun t => .self n e (c t).1⟩

variable (h : Fitted P S b ε u A F)
include h

theorem nonempty : S.Nonempty := (h.agrees 0).1

theorem nonneg : 0 ≤ ε := (h.agrees 0).nonneg

theorem mono (l : ε ≤ η) : Fitted P S b η u A F := ⟨h.1, h.2, h.3, fun t => (h.4 t).mono l⟩

theorem ind (l : 1 ≤ b) (t) : Fitted P S b ε u (ind (A t)) fun q => ind (F q t) := by
  refine ⟨(indicator_few_one _).mono l, fun _ => (indicator_few_one _).mono l, fun s => ?_, fun s => ?_⟩ <;> simp only [ind_apply] <;> split_ifs
  exacts [Class.top _, h.inW t, Class.bot _, .self h.nonempty h.nonneg (Class.top _), h.agrees t, .self h.nonempty h.nonneg (Class.bot _)]

theorem abs_pair (k : Fitted P S b ε u A' F') : |pair A A' - avg S fun q => pair (F q) (F' q)| ≤ 64 * b ^ 2 * ε :=
  (abs_pair_sub_avg h.nonempty h.fewHypothesis k.fewHypothesis h.few' k.few' fun s t => (h.agrees s).abs_rk_inf (k.agrees t)).trans_eq (by ring)

theorem abs_pair_const (f : A'.HasFiniteBoundedLaw b) (c : A'.In (P.Const ·)) : |pair A A' - avg S fun q => pair (F q) A'| ≤ 64 * b ^ 2 * ε :=
  (abs_pair_sub_avg h.nonempty h.fewHypothesis f h.few' (fun _ => f) fun s t =>
    (h.agrees s).abs_rk_inf (.self h.nonempty h.nonneg (c t))).trans_eq (by ring)

theorem le_pair (k : Fitted P S b ε u A' F') (l : ∀ q ∈ S, c ≤ pair (F q) (F' q)) : c - 64 * b ^ 2 * ε ≤ pair A A' := by
  linarith [(abs_le.1 (h.abs_pair k)).1, le_avg (f := fun q => pair (F q) (F' q)) h.nonempty l]

theorem norm_sq_le (l : ∀ q ∈ S, ‖F q‖ ^ 2 ≤ c) : ‖A‖ ^ 2 ≤ c + 64 * b ^ 2 * ε := by
  have := (abs_le.1 (h.abs_pair h)).2
  simp only [pair_self] at this; linarith [avg_le (f := fun q => ‖F q‖ ^ 2) h.nonempty l]

theorem abs_mean_le (l : ∀ q ∈ S, (F q).mean = 0) : |A.mean| ≤ 8 * b * ε := by
  have := abs_sub_avg_le (η := 4 * ε) h.nonempty (integrates_mean A) (fun q => integrates_mean (F q)) h.fewHypothesis.nonneg
    (fun t => by simpa [avg_sub, avg_const h.nonempty] using (h.agrees t).abs_rk_inf (h.agrees t)) fun t q o => by
      rcases o with o | o
      · rw [h.fewHypothesis.eq_top o.le, (h.few' q).eq_top o.le]
      · rw [h.fewHypothesis.eq_bot o, (h.few' q).eq_bot o]
  rw [avg, Finset.sum_eq_zero fun q m => by rw [l q m, mul_zero], sub_zero] at this; linarith

end Fitted
end FiniteCoverTheory.Generic
