import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Defs
namespace ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
open Submodule
variable {Λ D U : Type} [CommRing Λ] [CommRing D] [Algebra Λ D]
local notation "ψ" => algebraMap Λ D

def loc (𝔤 : Ideal Λ) [h : 𝔤.IsPrime] (m : D) (N : Submodule Λ D) : Submodule Λ D where
  carrier := {f | ∃ s ∉ 𝔤, ∃ n ∈ N, m ∣ ψ s * f - n}
  zero_mem' := ⟨1, h.one_notMem, 0, N.zero_mem, by simp⟩
  add_mem' := by
    rintro f g ⟨s, hs, n, hn, e⟩ ⟨t, ht, n', hn', e'⟩
    refine ⟨s * t, h.mul_notMem hs ht, t • n + s • n', N.add_mem (N.smul_mem _ hn) (N.smul_mem _ hn'),
      ((e.mul_left (ψ t)).add (e'.mul_left (ψ s))).trans (dvd_of_eq ?_)⟩
    simp only [Algebra.smul_def, map_mul]; ring
  smul_mem' := by
    rintro r f ⟨s, hs, n, hn, e⟩
    refine ⟨s, hs, r • n, N.smul_mem _ hn, (e.mul_left (ψ r)).trans (dvd_of_eq ?_)⟩
    simp only [Algebra.smul_def]; ring

def Asc (𝔤 : Ideal Λ) (m x y : D) : Prop := ∃ s ∉ 𝔤, ∃ s' ∉ 𝔤, m ∣ ψ s * x - ψ s' * y

scoped macro "dvd_by " t:term : tactic => `(tactic|
  (refine Dvd.dvd.trans $t (dvd_of_eq ?_)
   (try simp only [Algebra.smul_def, map_mul, map_add, map_sub, _root_.map_neg, _root_.map_pow,
     _root_.map_one, _root_.map_zero, map_natCast, Function.comp_apply, Pi.mul_apply]) <;> ring))

variable {𝔤 𝔶 : Ideal Λ} [h𝔤 : 𝔤.IsPrime] {m m' p f g d c c' x y z x' y' : D} {N N' M M' : Submodule Λ D}
  {k j : ℕ}

theorem le_loc : N ≤ loc 𝔤 m N := fun f hf => ⟨1, h𝔤.one_notMem, f, hf, by simp⟩

theorem mem_of_congr {s : Λ} (hs : s ∉ 𝔤) (hg : g ∈ loc 𝔤 m N) (e : m ∣ ψ s * f - g) :
    f ∈ loc 𝔤 m N := by
  obtain ⟨t, ht, n, hn, e'⟩ := hg
  refine ⟨s * t, h𝔤.mul_notMem hs ht, n, hn, ?_⟩
  dvd_by (e.mul_left (ψ t)).add e'

theorem loc_le (h : N ≤ loc 𝔤 m N') : loc 𝔤 m N ≤ loc 𝔤 m N' :=
  fun _ ⟨_, hs, _, hn, e⟩ => mem_of_congr hs (h hn) e

theorem loc_mono (h : N ≤ N') : loc 𝔤 m N ≤ loc 𝔤 m N' := loc_le (h.trans le_loc)

theorem loc_weak [𝔶.IsPrime] (le : 𝔤 ≤ 𝔶) (h : m ∣ m') : loc 𝔶 m' N ≤ loc 𝔤 m N :=
  fun _ ⟨s, hs, n, hn, e⟩ => ⟨s, fun x => hs (le x), n, hn, h.trans e⟩

theorem mem_single : f ∈ loc 𝔤 m (Λ ∙ x) ↔ ∃ s ∉ 𝔤, ∃ r, m ∣ ψ s * f - ψ r * x := by
  change (∃ s ∉ 𝔤, ∃ n ∈ Λ ∙ x, _) ↔ _
  simp only [mem_span_singleton, exists_exists_eq_and, Algebra.smul_def]

theorem mem_single_mul : f ∈ loc 𝔤 m ((Λ ∙ d) * N) ↔ ∃ s ∉ 𝔤, ∃ n ∈ N, m ∣ ψ s * f - d * n := by
  change (∃ s ∉ 𝔤, ∃ n ∈ (Λ ∙ d) * N, _) ↔ _
  simp only [mem_span_singleton_mul, exists_exists_and_eq_and]

theorem single_mul (x y : D) : (Λ ∙ (x * y)) = (Λ ∙ x) * (Λ ∙ y) := by
  rw [span_mul_span, Set.singleton_mul_singleton]

theorem single_pow (x : D) (j : ℕ) : (Λ ∙ (x ^ j)) = (Λ ∙ x) ^ j := by
  rw [span_pow, Set.singleton_pow]

theorem map_mul_mem (r : Λ) (h : f ∈ N) : ψ r * f ∈ N := Algebra.smul_def r f ▸ N.smul_mem r h

theorem mul_mem_loc (hf : f ∈ loc 𝔤 m N) (hg : g ∈ loc 𝔤 m M) : f * g ∈ loc 𝔤 m (N * M) := by
  obtain ⟨s, hs, n, hn, e⟩ := hf
  obtain ⟨t, ht, n', hn', e'⟩ := hg
  refine ⟨s * t, h𝔤.mul_notMem hs ht, _, mul_mem_mul hn hn', ?_⟩
  dvd_by (e.mul_left (ψ t * g)).add (e'.mul_left n)

theorem mul_le_loc (h : N ≤ loc 𝔤 m N') (h' : M ≤ loc 𝔤 m M') : N * M ≤ loc 𝔤 m (N' * M') :=
  mul_le.2 fun _ a _ b => mul_mem_loc (h a) (h' b)

theorem pow_le_loc (h : N ≤ loc 𝔤 m N') (j : ℕ) : N ^ j ≤ loc 𝔤 m (N' ^ j) := by
  induction j with
  | zero => exact le_loc
  | succ j ih => rw [_root_.pow_succ, _root_.pow_succ]; exact mul_le_loc ih h

theorem left_mem (d : D) (h : f ∈ loc 𝔤 m N) : d * f ∈ loc 𝔤 m ((Λ ∙ d) * N) :=
  mul_mem_loc (le_loc (mem_span_singleton_self d)) h

theorem cancel [IsDomain D] (hp : Prime p) (hd : ¬ p ∣ d) (h : d * f ∈ loc 𝔤 (p ^ k) ((Λ ∙ d) * N)) :
    f ∈ loc 𝔤 (p ^ k) N := by
  obtain ⟨s, hs, n, hn, e⟩ := mem_single_mul.1 h
  refine ⟨s, hs, n, hn, hp.pow_dvd_of_dvd_mul_left k hd ?_⟩
  dvd_by e

theorem single_mul_le {γ : U → D} (h : ∀ a, c * γ a ∈ N) : (Λ ∙ c) * span Λ (Set.range γ) ≤ N := by
  rw [span_mul_span, span_le]
  rintro _ ⟨_, rfl, _, ⟨a, rfl⟩, rfl⟩
  exact h a

theorem transfer (h : (Λ ∙ c) * M ≤ loc 𝔤 m ((Λ ∙ c') * M')) (hf : f ∈ loc 𝔤 m ((Λ ∙ d) * M ^ j)) :
    c ^ j * f ∈ loc 𝔤 m ((Λ ∙ (d * c' ^ j)) * M' ^ j) := by
  refine loc_le ?_ (left_mem (c ^ j) hf)
  have := mul_le_loc (le_loc (N := Λ ∙ d)) (pow_le_loc h j)
  rwa [single_mul, single_pow, single_pow, mul_left_comm, mul_assoc, ← mul_pow, ← mul_pow]

theorem transfer_back [IsDomain D] (hp : Prime p) (hc : ¬ p ∣ c) (h : (Λ ∙ c') * M' ≤ loc 𝔤 (p ^ k) ((Λ ∙ c) * M))
    (hf : c ^ j * f ∈ loc 𝔤 (p ^ k) ((Λ ∙ (d * c' ^ j)) * M' ^ j)) :
    f ∈ loc 𝔤 (p ^ k) ((Λ ∙ d) * M ^ j) := by
  refine cancel hp (fun e => hc (hp.dvd_of_dvd_pow e)) (loc_le ?_ hf)
  have := mul_le_loc (le_loc (N := Λ ∙ d)) (pow_le_loc h j)
  rwa [single_mul, single_pow, single_pow, mul_left_comm, mul_assoc, ← mul_pow, ← mul_pow]

theorem nakayama (fg : N.FG) (h : N ≤ loc 𝔤 m (M ⊔ 𝔤 • N)) : N ≤ loc 𝔤 m M := by
  classical
  obtain ⟨T, rfl⟩ := fg
  induction T using Finset.induction with
  | empty => simp
  | insert x T _ ih =>
    rw [Finset.coe_insert, span_insert] at h ⊢
    have hx : (Λ ∙ x) ≤ loc 𝔤 m (M ⊔ 𝔤 • span Λ (T : Set D)) := by
      obtain ⟨s, hs, n, hn, e⟩ := h (mem_sup_left (mem_span_singleton_self x))
      rw [Submodule.smul_sup, sup_left_comm] at hn
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 hn
      obtain ⟨a, ha, rfl⟩ := mem_smul_span_singleton.1 hu
      refine (span_singleton_le_iff_mem _ _).2 ⟨s - a, fun e => hs (by simpa using 𝔤.add_mem e ha), v, hv, ?_⟩
      dvd_by e
    have hT := ih ((le_sup_right.trans h).trans (loc_le (by
      rw [Submodule.smul_sup, sup_left_comm]; exact sup_le (smul_le_right.trans hx) le_loc)))
    exact sup_le (hx.trans (loc_le (sup_le le_loc (smul_le_right.trans hT)))) hT

def Sat (𝔤 : Ideal Λ) (p : D) (M : Submodule Λ D) : Prop :=
  ∀ x ∈ M, p ∣ x → ∃ s ∉ 𝔤, ∃ y ∈ M, ψ s * x = p * y

theorem Sat.div [IsDomain D] (h : Sat 𝔤 p M) (hp : Prime p) (hd : ¬ p ∣ d)
    (hf : p * f ∈ loc 𝔤 (p ^ (k + 1)) ((Λ ∙ d) * M)) : f ∈ loc 𝔤 (p ^ k) ((Λ ∙ d) * M) := by
  obtain ⟨s, hs, n, hn, u, e⟩ := mem_single_mul.1 hf
  obtain ⟨t, ht, y, hy, e'⟩ := h n hn ((hp.dvd_or_dvd (a := d)
    ⟨ψ s * f - p ^ k * u, by linear_combination -e⟩).resolve_left hd)
  refine mem_single_mul.2 ⟨s * t, h𝔤.mul_notMem hs ht, y, hy, ψ t * u, mul_left_cancel₀ hp.ne_zero ?_⟩
  rw [map_mul]; linear_combination ψ t * e + d * e'

theorem Sat.div_pow [IsDomain D] (h : Sat 𝔤 p M) (hp : Prime p) (hd : ¬ p ∣ d)
    (hf : p ^ j * f ∈ loc 𝔤 (p ^ (k + j)) ((Λ ∙ d) * M)) : f ∈ loc 𝔤 (p ^ k) ((Λ ∙ d) * M) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => exact ih (h.div hp hd (by rwa [← mul_assoc, ← _root_.pow_succ']))

theorem Asc.of_dvd (h : m ∣ x - y) : Asc 𝔤 m x y := ⟨1, h𝔤.one_notMem, 1, h𝔤.one_notMem, by simpa⟩

omit h𝔤 in
theorem Asc.symm : Asc 𝔤 m x y → Asc 𝔤 m y x := fun ⟨s, hs, t, ht, e⟩ => ⟨t, ht, s, hs, dvd_sub_comm.1 e⟩

omit h𝔤 in
theorem Asc.weak (h : Asc 𝔤 m' x y) (e : m ∣ m') : Asc 𝔤 m x y :=
  let ⟨s, hs, t, ht, e'⟩ := h; ⟨s, hs, t, ht, e.trans e'⟩

theorem Asc.trans : Asc 𝔤 m x y → Asc 𝔤 m y z → Asc 𝔤 m x z := by
  rintro ⟨s, hs, s', hs', e⟩ ⟨t, ht, t', ht', e'⟩
  refine ⟨_, h𝔤.mul_notMem hs ht, _, h𝔤.mul_notMem hs' ht', ?_⟩
  dvd_by (e.mul_left (ψ t)).add (e'.mul_left (ψ s'))

theorem Asc.mul : Asc 𝔤 m x y → Asc 𝔤 m x' y' → Asc 𝔤 m (x * x') (y * y') := by
  rintro ⟨s, hs, s', hs', e⟩ ⟨t, ht, t', ht', e'⟩
  refine ⟨_, h𝔤.mul_notMem hs ht, _, h𝔤.mul_notMem hs' ht', ?_⟩
  dvd_by (e.mul_left (ψ t * x')).add (e'.mul_left (ψ s' * y))

theorem Asc.mul_left (h : Asc 𝔤 m x y) (c : D) : Asc 𝔤 m (c * x) (c * y) :=
  (Asc.of_dvd (by simp)).mul h

theorem Asc.unit {s : Λ} (hs : s ∉ 𝔤) : Asc 𝔤 m (ψ s * x) x := ⟨1, h𝔤.one_notMem, s, hs, by simp⟩

theorem Asc.mem : Asc 𝔤 m x y → x ∈ loc 𝔤 m (Λ ∙ y) := fun ⟨s, hs, t, _, e⟩ => mem_single.2 ⟨s, hs, t, e⟩

omit h𝔤 in
theorem Asc.cancel (hp : Prime p) (hc : ¬ p ∣ c) : Asc 𝔤 p (c * x) (c * y) → Asc 𝔤 p x y := by
  rintro ⟨s, hs, t, ht, e⟩
  refine ⟨s, hs, t, ht, (hp.dvd_or_dvd ?_).resolve_left hc⟩
  dvd_by e

theorem mem_trans (h : f ∈ loc 𝔤 m (Λ ∙ x)) (h' : x ∈ loc 𝔤 m N) : f ∈ loc 𝔤 m N :=
  loc_le ((span_singleton_le_iff_mem _ _).2 h') h

theorem mem_span_pow {γ : U → D} : f ∈ span Λ (Set.range γ) ^ j ↔
    ∃ Q : MvPolynomial U Λ, Q.IsHomogeneous j ∧ Q.eval₂ ψ γ = f := by
  have : span Λ (Set.range γ) ^ j =
      (MvPolynomial.homogeneousSubmodule U Λ j).map (MvPolynomial.aeval γ).toLinearMap := by
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X, map_span, ← Set.range_comp]
    congr 3; ext a; simp
  rw [this]; rfl

theorem mem_span_iff {γ : U → D} : f ∈ span Λ (Set.range γ) ↔
    ∃ r : U →₀ Λ, (r.sum fun a x => ψ x * γ a) = f := by
  simp only [Finsupp.mem_span_range_iff_exists_finsupp, Algebra.smul_def]

end ArtinAllFields.EisensteinContinuation₃.ContinuationLaws
