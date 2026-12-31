import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.PowerSeriesWeights

namespace ArthurParameters.Spectator.Surface

open PowerSeries
open scoped Polynomial

noncomputable section

variable {k : Type} [Field k] {M Q i j n : ℕ}

variable (k) in
structure Lines where
  (Z Λ : Finset k)
  κ : ℕ
  pos : 0 < κ
  card : Z.card = κ + 1
  zero : 0 ∉ Z
  poly : k[X]
  natDegree : poly.natDegree = Λ.card
  taylor : ∀ c ∈ Λ, Polynomial.taylor c poly = poly
  coeff_zero : poly.coeff 0 = 0
  derivative : Polynomial.derivative poly = 1

namespace Lines

variable (L : Lines k)

abbrev LineSeriesProduct : Type := Ser k × (L.Z → Ser k)

instance : CommRing L.LineSeriesProduct := Prod.instCommRing
instance : Algebra k L.LineSeriesProduct := Prod.algebra ..

def t : L.LineSeriesProduct := (C .X, fun z => algebraMap k _ z + X)
def b : L.LineSeriesProduct := (Polynomial.aeval X L.poly, fun _ => C L.poly)
def a : L.LineSeriesProduct := L.b * L.t
def w : L.LineSeriesProduct := L.b ^ (L.κ + 1) * Polynomial.aeval L.t (vanish L.Z)

theorem coeff_one : L.poly.coeff 1 = 1 := by simpa [Polynomial.coeff_derivative] using congr(($L.derivative).coeff 0)

theorem poly_ne : L.poly ≠ 0 := fun h => by simpa [h] using L.coeff_one

theorem exists_b : ∃ e, L.b.1 = X * e ∧ constantCoeff e = 1 := by
  obtain ⟨e, h⟩ : (.X : k[X]) ^ 2 ∣ L.poly - Polynomial.X := Polynomial.X_pow_dvd_iff.2 fun d l => by interval_cases d <;> simp [L.coeff_zero, L.coeff_one]
  exact ⟨X * Polynomial.aeval X e + 1, by simp [b, eq_add_of_sub_eq h]; ring, by simp⟩

theorem aeval_fst (p : k[X]) : (Polynomial.aeval L.t p).1 = C p := by
  rw [Polynomial.aeval_prod_apply]
  exact (Polynomial.aeval_algHom_apply (⟨C, fun _ => PowerSeries.algebraMap_apply.symm⟩ : k[X] →ₐ[k] Ser k) Polynomial.X p).trans (congrArg C (Polynomial.aeval_X_left_apply p))

abbrev low (j : ℤ) : Submodule k (Ser k) := wt (L.Λ.card * L.κ) (L.Λ.card * j)

theorem low_mono {i j : ℤ} {f : Ser k} (h : f ∈ L.low i) (l : i ≤ j) : f ∈ L.low j := wt_mono h (by gcongr)

theorem mul_low {i j l : ℤ} {f g : Ser k} (hf : f ∈ L.low i) (hg : g ∈ L.low j) (e : i + j ≤ l) : f * g ∈ L.low l :=
  mul_wt hf hg (by rw [← mul_add]; gcongr)

theorem pow_low {j : ℤ} {f : Ser k} (h : f ∈ L.low j) (n : ℕ) : f ^ n ∈ L.low (n * j) := wt_mono (pow_wt h n) (by linarith)

theorem X_low : X ∈ L.low (-L.κ) := wt_mono X_wt (by simp)

theorem const_low (c : k) : algebraMap k _ c ∈ L.low 0 := wt_mono (algebraMap_wt c) (by simp)

theorem b_low : C L.poly ∈ L.low 1 := C_wt (by simp [L.natDegree])

theorem t_low (c : k) : algebraMap k _ c + X ∈ L.low 0 := add_mem (L.const_low c) (L.low_mono L.X_low (by simp))

theorem mem_low {f : Ser k} : f ∈ L.low j ↔ ∀ m, (coeff m f).natDegree ≤ L.Λ.card * (j + L.κ * m) := by
  simp only [low, ← Nat.cast_mul, mem_wt, mul_add, mul_assoc]

def light (j : ℕ) : Submodule k L.LineSeriesProduct where
  carrier := {x | ∀ z, x.2 z ∈ L.low j}
  zero_mem' _ := zero_mem _
  add_mem' a b z := add_mem (a z) (b z)
  smul_mem' c _ a z := Submodule.smul_mem _ c (a z)

variable {L} {x y : L.LineSeriesProduct}

theorem light_mono (h : x ∈ L.light i) (l : i ≤ j) : x ∈ L.light j := fun z => L.low_mono (h z) (by omega)
theorem mul_light (hx : x ∈ L.light i) (hy : y ∈ L.light j) : x * y ∈ L.light (i + j) := fun z => L.mul_low (hx z) (hy z) le_rfl
theorem one_light : 1 ∈ L.light j := fun _ => wt_mono one_wt (by positivity)
theorem pow_light (h : x ∈ L.light j) (n : ℕ) : x ^ n ∈ L.light (n * j) := fun z => L.pow_low (h z) n

variable (L)

theorem w_light : L.w ∈ L.light 1 := fun z => by
  classical
  have : L.w.2 z = C L.poly ^ (L.κ + 1) * ∏ c ∈ L.Z, (algebraMap k _ (z - c) + X) := by
    simp [w, b, t, vanish, Prod.snd_prod, sub_add_eq_add_sub]
  rw [this, ← Finset.mul_prod_erase _ _ z.2, sub_self, map_zero, zero_add]
  exact L.mul_low (L.pow_low L.b_low _) (L.mul_low L.X_low (Finset.prod_induction _ (· ∈ L.low 0) (fun _ _ a b => L.mul_low a b le_rfl)
    (by simpa using L.const_low 1) fun _ _ => L.t_low _) le_rfl) (by simp)

def null (M : ℕ) : Ideal L.LineSeriesProduct where
  carrier := {x | X ^ ((L.κ + 1) * M) ∣ x.1 ∧ ∀ z, X ^ M ∣ x.2 z}
  zero_mem' := by simp
  add_mem' a b := ⟨a.1.add b.1, fun z => (a.2 z).add (b.2 z)⟩
  smul_mem' _ _ a := ⟨a.1.mul_left _, fun z => (a.2 z).mul_left _⟩

def glued (M : ℕ) : Subalgebra k L.LineSeriesProduct where
  carrier := {x | x.1 ∈ wt 1 0 ∧ ∀ z : L.Z, toNode (x.2 z) - across z.1 x.1 ∈ box k M ((L.κ + 1) * M)}
  algebraMap_mem' c := ⟨algebraMap_wt c, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun z => by simpa [add_sub_add_comm] using add_mem (a.2 z) (b.2 z)⟩
  mul_mem' a b := ⟨mul_wt a.1 b.1 le_rfl, fun z => by simpa using Ideal.mul_sub_mul_mem _ (a.2 z) (b.2 z)⟩

def fixed (M : ℕ) : Subalgebra k L.LineSeriesProduct where
  carrier := {x | x ∈ L.glued M ∧ ∀ z (c : L.Λ), X ^ M ∣ x.2 z - shift c.1 (x.2 z)}
  algebraMap_mem' c := ⟨algebraMap_mem _ c, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun z c => by simpa [add_sub_add_comm] using (a.2 z c).add (b.2 z c)⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun z c => by simpa using dvd_mul_sub_mul (a.2 z c) (b.2 z c)⟩

theorem across_b (c : k) : across c L.b.1 = toNode (C L.poly) := by
  rw [← L.aeval_fst, Polynomial.aeval_prod_apply, b]
  simp only [← Polynomial.aeval_algHom_apply, across_X, t]

theorem b_wt : L.b.1 ∈ wt 1 (-1) := by
  change Polynomial.aeval (X : Ser k) L.poly ∈ _
  rw [Polynomial.aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain rfl | h := eq_or_ne i 0
  · simp [L.coeff_zero]
  · exact Submodule.smul_mem _ _ (wt_mono (pow_wt X_wt i) (by omega))

theorem form_fixed {p : k[X]} (h : p.natDegree ≤ n) : L.b ^ n * Polynomial.aeval L.t p ∈ L.fixed M := by
  refine ⟨⟨mul_wt (pow_wt L.b_wt n) (L.aeval_fst p ▸ C_wt le_rfl) (by omega), fun z => ?_⟩, fun z c => ?_⟩
  all_goals simp only [Polynomial.aeval_prod_apply, Polynomial.aeval_pi_apply₂, Prod.snd_mul, Prod.fst_mul, Prod.pow_fst, Prod.pow_snd, Pi.mul_apply,
    Pi.pow_apply, map_mul, map_pow, across_b, ← Polynomial.aeval_algHom_apply, t, across_C]
  · simp [b]
  · simp [b, L.taylor c c.2]

def R (j : ℕ) : Submodule k L.LineSeriesProduct := .span k {1, L.a, L.b, L.w} ^ j

variable {L}

theorem mul_R (hx : x ∈ L.R i) (hy : y ∈ L.R j) (l : i + j ≤ n) : x * y ∈ L.R n :=
  have : L.R i * L.R j ≤ L.R n := (pow_add ..).ge.trans (pow_le_pow_right' (Submodule.one_le.2 (Submodule.subset_span (.inl rfl))) l)
  this (Submodule.mul_mem_mul hx hy)

theorem pow_R (x : L.LineSeriesProduct) (n : ℕ) (h : x ∈ ({1, L.a, L.b, L.w} : Set _) := by simp) : x ^ n ∈ L.R n :=
  Submodule.pow_mem_pow _ (Submodule.subset_span h) n

theorem of_R (h : x ∈ L.R j) : x ∈ L.light j ∧ ∀ M, x ∈ L.fixed M := by
  have one (M) : Submodule.span k {1, L.a, L.b, L.w} ≤ L.light 1 ⊓ (L.fixed M).toSubmodule := Submodule.span_le.2 <| by
    rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨one_light, one_mem (L.fixed M)⟩
    · exact ⟨fun z => L.mul_low L.b_low (L.t_low z) le_rfl, by simpa [a] using L.form_fixed (M := M) Polynomial.natDegree_X_le⟩
    · exact ⟨fun _ => L.b_low, by simpa using L.form_fixed (M := M) (n := 1) (p := 1)⟩
    · exact ⟨L.w_light, L.form_fixed (by rw [natDegree_vanish, L.card])⟩
  unfold R at h
  induction h using Submodule.pow_induction_on_right' with
  | algebraMap c => exact ⟨fun _ => L.const_low c, fun _ => algebraMap_mem _ c⟩
  | add _ _ _ _ _ a b => exact ⟨Submodule.add_mem _ a.1 b.1, fun M => Subalgebra.add_mem _ (a.2 M) (b.2 M)⟩
  | mul_mem i x _ a y h =>
    have b (M) := Submodule.mem_inf.1 (one M h)
    exact ⟨mul_light (i := i) (j := 1) a.1 (b 0).1, fun M => (L.fixed M).mul_mem (a.2 M) (b M).2⟩

theorem form_R {p : k[X]} (h : p.natDegree ≤ n) : L.b ^ n * Polynomial.aeval L.t p ∈ L.R n := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine sum_mem fun i hi => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((Finset.mem_range_succ_iff.1 hi).trans h)
  rw [mul_smul_comm, show L.b ^ (i + m) * L.t ^ i = L.a ^ i * L.b ^ m by rw [a]; ring]
  exact Submodule.smul_mem _ _ (mul_R (pow_R _ _) (pow_R _ _) le_rfl)

section

variable (hx : x ∈ L.fixed M) (hw : x ∈ L.light j)
include hx

theorem coeff_eq (z : L.Z) (hn : n < M) (hi : i < (L.κ + 1) * M) : (coeff n (x.2 z)).coeff i = (Polynomial.taylor z.1 (coeff i x.1)).coeff n := by
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 (hx.1.2 z n hn) i hi

include hw

theorem coeff_snd (h : X ^ i ∣ x.1) (hi : i ≤ (L.κ + 1) * M) (hn : n < M) (l : j + L.κ * n < i) (z : L.Z) : coeff n (x.2 z) = 0 := by
  have N : 0 < L.Λ.card := L.natDegree ▸ Polynomial.le_natDegree_of_ne_zero (L.coeff_one ▸ one_ne_zero)
  refine eq_zero_of_vanish (vanish_dvd (M := i) fun c hc m hm => ?_) ((L.mem_low.1 (hw z) n).trans_lt (Nat.mul_lt_mul_of_pos_left l N))
  have := X_pow_dvd_iff.1 (hx.2 z ⟨c, hc⟩) n hn
  rw [map_sub, sub_eq_zero, coeff_shift] at this
  rw [← this, coeff_eq hx z hn (by omega), X_pow_dvd_iff.1 h m hm]
  simp

theorem exists_vanish_dvd (h : X ^ i ∣ x.1) (hi : i < (L.κ + 1) * M) : ∃ n, i ≤ j + L.κ * n ∧ vanish L.Z ^ n ∣ coeff i x.1 := by
  have E : ∃ n, i ≤ j + L.κ * n := ⟨i, by nlinarith [L.pos]⟩
  have key (n) (a : n ≤ M) (b : n ≤ Nat.find E) : vanish L.Z ^ n ∣ coeff i x.1 := vanish_dvd fun z hz m l => by
    rw [← coeff_eq hx ⟨z, hz⟩ (by omega) hi, coeff_snd hx hw h hi.le (by omega) (not_le.1 (Nat.find_min E (by omega)))]
    rfl
  refine ⟨_, Nat.find_spec E, (le_total _ M).elim (key _ · le_rfl) fun l => ?_⟩
  rw [eq_zero_of_vanish (key M le_rfl l) (by have := (mem_wt (j := 0)).1 hx.1.1 i; rw [L.card]; omega)]
  exact dvd_zero _

omit hx hw in
theorem dvd_succ {f : Ser k} (h : X ^ i ∣ f) (e : coeff i f = 0) : X ^ (i + 1) ∣ f :=
  X_pow_dvd_iff.2 (Nat.forall_lt_succ_right.2 ⟨X_pow_dvd_iff.1 h, e⟩)

theorem rigid (h : X ^ ((L.κ + 1) * j + 1) ∣ x.1) (l : j < M) : x ∈ L.null M := by
  have key : ∀ i ≤ (L.κ + 1) * M, X ^ i ∣ x.1 := fun i hi => by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain c | c := le_or_gt i ((L.κ + 1) * j)
      · exact (pow_dvd_pow _ (by omega)).trans h
      obtain ⟨n, hn, d⟩ := exists_vanish_dvd hx hw (ih (by omega)) hi
      refine dvd_succ (ih (by omega)) (eq_zero_of_vanish d (((mem_wt (j := 0)).1 hx.1.1 i).trans_lt ?_))
      have : j < n := by by_contra! _; nlinarith
      rw [L.card]; linarith
  exact ⟨key _ le_rfl, fun z => X_pow_dvd_iff.2 fun n hn => coeff_snd hx hw (key _ le_rfl) le_rfl hn (by nlinarith) z⟩

theorem exists_poly (l : j < M) (hQ : ∀ i ≤ (L.κ + 1) * j, .X ^ Q ∣ coeff i x.1) : ∃ p ∈ L.R j, X ^ ((L.κ + 1) * j + 1) ∣ (x - p).1 ∧ ∃ p' ∈ L.R j, p = L.a ^ Q * p' := by
  suffices ∀ i ≤ (L.κ + 1) * j + 1, ∃ p ∈ L.R j, X ^ i ∣ (x - p).1 ∧ ∃ p' ∈ L.R j, p = L.a ^ Q * p' from this _ le_rfl
  intro i hi
  induction i with
  | zero => exact ⟨0, zero_mem _, by simp, 0, by simp⟩
  | succ i ih =>
    obtain ⟨p, hp, d, p', hp', e⟩ := ih (by omega)
    by_cases z : coeff i (x - p).1 = 0
    · exact ⟨p, hp, dvd_succ d z, p', hp', e⟩
    have fix := sub_mem hx ((of_R hp).2 M)
    obtain ⟨n, hn, v⟩ := exists_vanish_dvd fix (sub_mem hw (of_R hp).1) d (by nlinarith)
    have co : IsCoprime .X (vanish L.Z) := .prod_right fun c hc => by
      simpa [Function.onFun] using Polynomial.pairwise_coprime_X_sub_C Function.injective_id (ne_of_mem_of_not_mem hc L.zero).symm
    obtain ⟨g, hg⟩ := (co.pow (m := Q)).mul_dvd (by
      rw [Prod.fst_sub, map_sub, show p.1 = C (.X ^ Q) * (L.b.1 ^ Q * p'.1) by simp [e, a, t]; ring, coeff_C_mul]
      exact (hQ i (by omega)).sub (dvd_mul_right ..)) v
    have deg := (mem_wt (j := 0)).1 fix.1.1 i
    rw [hg, mul_eq_zero, not_or] at z
    rw [hg, Polynomial.natDegree_mul z.1 z.2, Polynomial.natDegree_mul (left_ne_zero_of_mul z.1) (right_ne_zero_of_mul z.1)] at deg
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X, natDegree_vanish, L.card] at deg
    obtain ⟨m, hm⟩ : ∃ m, i = Q + n * (L.κ + 1) + m := Nat.exists_eq_add_of_le (by omega)
    have mem {s} := mul_R (n := s) (pow_R L.w n) (form_R (p := g) (n := m) (by omega))
    refine ⟨p + L.a ^ Q * _, add_mem hp (mul_R (pow_R _ _) (mem le_rfl) (by linarith)), ?_, _, add_mem hp' (mem (by linarith)), by rw [e, mul_add]⟩
    rw [← sub_sub, show L.a ^ Q * _ = L.b ^ i * Polynomial.aeval L.t (coeff i (x - p).1) by
      rw [hg, hm, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X, a, w]; ring]
    obtain ⟨u, hu, one⟩ := L.exists_b
    obtain ⟨f, hf⟩ := d
    rw [Prod.fst_sub (x - p), Prod.fst_mul, aeval_fst, Prod.pow_fst, hu, hf, mul_pow, mul_assoc, ← mul_sub, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 (by simp [one, coeff_X_pow_mul']))

end

end Lines

end

end ArthurParameters.Spectator.Surface
