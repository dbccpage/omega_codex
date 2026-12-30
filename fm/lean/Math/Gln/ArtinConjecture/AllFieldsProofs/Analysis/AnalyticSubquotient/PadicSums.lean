import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter

namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvPsum
variable {p : ℕ} {B R κ : Type} [Ring B] [CommRing R] [Algebra R B]

theorem natCast_pow_mul_comm (p e : ℕ) (b : B) : (p : B) ^ e * b = b * (p : B) ^ e :=
  ((Nat.cast_commute p b).pow_left e).eq

theorem dvd_mul_left' {e : ℕ} {a : B} (c : B) (h : (p : B) ^ e ∣ a) : (p : B) ^ e ∣ c * a := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨c * d, by rw [← mul_assoc, ← natCast_pow_mul_comm p e c, mul_assoc]⟩

theorem dvd_of_le {e e' : ℕ} {a : B} (hle : e ≤ e') (h : (p : B) ^ e' ∣ a) : (p : B) ^ e ∣ a :=
  (pow_dvd_pow _ hle).trans h

variable (R) in
theorem mem_smul_top_of_dvd {e : ℕ} {y : B} (h : (p : B) ^ e ∣ y) :
    y ∈ (Ideal.span {(p : R)}) ^ e • (⊤ : Submodule R B) := by
  obtain ⟨d, rfl⟩ := h
  rw [Ideal.span_singleton_pow]
  have : (p : B) ^ e * d = ((p : R) ^ e) • d := by rw [Algebra.smul_def, map_pow, map_natCast]
  rw [this]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

theorem dvd_of_mem_smul_top {e : ℕ} {y : B} (h : y ∈ (Ideal.span {(p : R)}) ^ e • (⊤ : Submodule R B)) :
    (p : B) ^ e ∣ y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨d, -, rfl⟩ := h
  exact ⟨d, by rw [Algebra.smul_def, map_pow, map_natCast]⟩

theorem eq_zero_of_dvd (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {y : B} (h : ∀ e : ℕ, (p : B) ^ e ∣ y) : y = 0 :=
  hB.toIsHausdorff.haus' y fun n => SModEq.zero.2 (mem_smul_top_of_dvd R (h n))

theorem eq_of_dvd (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {y y' : B} (h : ∀ e : ℕ, (p : B) ^ e ∣ y - y') : y = y' :=
  sub_eq_zero.1 (eq_zero_of_dvd hB h)

variable (p) in
def HasPadicSum (x : κ → B) (y : B) : Prop := ∀ e : ℕ, ∀ᶠ s in atTop, (p : B) ^ e ∣ y - ∑ i ∈ s, x i

variable (p) in
def IsPadicNull (x : κ → B) : Prop := ∀ e : ℕ, ∀ᶠ i in cofinite, (p : B) ^ e ∣ x i

theorem exists_spec (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {x : κ → B} (hx : IsPadicNull p x) : ∃ y, HasPadicSum p x y := by
  classical
  have hf (n : ℕ) : {i | ¬ (p : B) ^ n ∣ x i}.Finite := Filter.eventually_cofinite.1 (hx n)
  let T : ℕ → Finset κ := fun n => (hf n).toFinset
  have hT {n : ℕ} {i : κ} (hi : i ∉ T n) : (p : B) ^ n ∣ x i := by
    simpa [T] using hi
  have mono {m n : ℕ} (h : m ≤ n) : T m ⊆ T n := fun i hi => by
    by_contra hn
    exact (by simpa [T] using hi : ¬ (p : B) ^ m ∣ x i) (dvd_of_le h (hT hn))
  have tail {m : ℕ} {s : Finset κ} (h : T m ⊆ s) : (p : B) ^ m ∣ ∑ i ∈ s, x i - ∑ i ∈ T m, x i := by
    rw [← Finset.sum_sdiff h, add_sub_cancel_right]
    exact Finset.dvd_sum fun i hi => hT (Finset.mem_sdiff.1 hi).2
  let f : ℕ → B := fun n => ∑ i ∈ T n, x i
  obtain ⟨L, hL⟩ := hB.toIsPrecomplete.prec' f fun {m n} h => by
    rw [SModEq.sub_mem]
    refine mem_smul_top_of_dvd R ?_
    rw [← neg_sub]
    exact (tail (mono h)).neg_right
  refine ⟨L, fun e => (eventually_ge_atTop (T e)).mono fun s hs => ?_⟩
  have h1 : (p : B) ^ e ∣ f e - L := dvd_of_mem_smul_top (SModEq.sub_mem.1 (hL e))
  have : L - ∑ i ∈ s, x i = -(f e - L) - (∑ i ∈ s, x i - ∑ i ∈ T e, x i) := by simp only [f]; abel
  rw [this]
  exact dvd_sub h1.neg_right (tail hs)

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvPsum

namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvPsum
variable {p : ℕ} {B R κ ι : Type} [Ring B] [CommRing R] [Algebra R B]
open ArtinAllFields.EF.An

theorem psum_spec (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {x : κ → B} (hx : IsPadicNull p x) : HasPadicSum p x (psum p x) := by
  show HasPadicSum p x (Classical.epsilon fun y => HasPadicSum p x y)
  exact Classical.epsilon_spec (exists_spec hB hx)

theorem spec_unique (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {x : κ → B} {y y' : B} (h : HasPadicSum p x y) (h' : HasPadicSum p x y') : y = y' :=
  eq_of_dvd hB fun e => by
    obtain ⟨s, hs, hs'⟩ := ((h e).and (h' e)).exists
    have : y - y' = (y - ∑ i ∈ s, x i) - (y' - ∑ i ∈ s, x i) := by abel
    rw [this]; exact dvd_sub hs hs'

theorem psum_eq (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {x : κ → B} {y : B} (h : HasPadicSum p x y) : psum p x = y := by
  have : HasPadicSum p x (psum p x) := by
    show HasPadicSum p x (Classical.epsilon fun y => HasPadicSum p x y)
    exact Classical.epsilon_spec ⟨y, h⟩
  exact spec_unique hB this h

theorem psum_sub_dvd (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {x : κ → B} (hx : IsPadicNull p x) {e : ℕ} (S : Finset κ)
    (hS : ∀ i ∉ S, (p : B) ^ e ∣ x i) : (p : B) ^ e ∣ psum p x - ∑ i ∈ S, x i := by
  classical
  obtain ⟨s, hs, hs'⟩ := ((psum_spec hB hx e).and (eventually_ge_atTop S)).exists
  have : psum p x - ∑ i ∈ S, x i = (psum p x - ∑ i ∈ s, x i) + (∑ i ∈ s, x i - ∑ i ∈ S, x i) := by abel
  have hsd : ∑ i ∈ s, x i - ∑ i ∈ S, x i = ∑ i ∈ s \ S, x i := by rw [← Finset.sum_sdiff hs', add_sub_cancel_right]
  rw [this, hsd]
  exact dvd_add hs (Finset.dvd_sum fun i hi => hS i (Finset.mem_sdiff.1 hi).2)

theorem psum_dvd (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {x : κ → B} (hx : IsPadicNull p x) {e : ℕ}
    (hS : ∀ i, (p : B) ^ e ∣ x i) : (p : B) ^ e ∣ psum p x := by
  simpa using psum_sub_dvd hB hx ∅ fun i _ => hS i

theorem IsPadicNull.mul_left {x : κ → B} (hx : IsPadicNull p x) (c : κ → B) : IsPadicNull p fun i => c i * x i :=
  fun e => (hx e).mono fun _ h => dvd_mul_left' _ h

theorem IsPadicNull.mul_right {x : κ → B} (hx : IsPadicNull p x) (c : κ → B) : IsPadicNull p fun i => x i * c i :=
  fun e => (hx e).mono fun _ h => h.mul_right _

theorem IsPadicNull.sub {x x' : κ → B} (hx : IsPadicNull p x) (hx' : IsPadicNull p x') : IsPadicNull p fun i => x i - x' i :=
  fun e => ((hx e).and (hx' e)).mono fun _ h => dvd_sub h.1 h.2

theorem IsPadicNull.sum {x : ι → κ → B} (S : Finset ι) (hx : ∀ q ∈ S, IsPadicNull p (x q)) : IsPadicNull p fun i => ∑ q ∈ S, x q i :=
  fun e => (Filter.eventually_all_finset S |>.2 fun q hq => hx q hq e).mono fun _ h => Finset.dvd_sum h

theorem psum_mul_left (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {x : κ → B} (hx : IsPadicNull p x) (c : B) :
    psum p (fun i => c * x i) = c * psum p x :=
  psum_eq hB fun e => (psum_spec hB hx e).mono fun s h => by
    rw [← Finset.mul_sum, ← mul_sub]; exact dvd_mul_left' _ h

theorem psum_mul_right (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {x : κ → B} (hx : IsPadicNull p x) (c : B) :
    psum p (fun i => x i * c) = psum p x * c :=
  psum_eq hB fun e => (psum_spec hB hx e).mono fun s h => by
    rw [← Finset.sum_mul, ← sub_mul]; exact h.mul_right _

theorem psum_sub (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {x x' : κ → B} (hx : IsPadicNull p x) (hx' : IsPadicNull p x') :
    psum p (fun i => x i - x' i) = psum p x - psum p x' :=
  psum_eq hB fun e => ((psum_spec hB hx e).and (psum_spec hB hx' e)).mono fun s h => by
    have : psum p x - psum p x' - ∑ i ∈ s, (x i - x' i) = (psum p x - ∑ i ∈ s, x i) - (psum p x' - ∑ i ∈ s, x' i) := by
      rw [Finset.sum_sub_distrib]; abel
    rw [this]; exact dvd_sub h.1 h.2

theorem psum_finset_sum (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {x : ι → κ → B} (S : Finset ι) (hx : ∀ q ∈ S, IsPadicNull p (x q)) :
    psum p (fun i => ∑ q ∈ S, x q i) = ∑ q ∈ S, psum p (x q) :=
  psum_eq hB fun e => (Filter.eventually_all_finset S |>.2 fun q hq => psum_spec hB (hx q hq) e).mono fun s h => by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]; exact Finset.dvd_sum h

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvPsum

namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvPsum
variable {p : ℕ} {B R κ ι : Type} [Ring B] [CommRing R] [Algebra R B]
open ArtinAllFields.EF.An

theorem finite_bad {x : κ → B} (hx : IsPadicNull p x) (e : ℕ) : {i | ¬ (p : B) ^ e ∣ x i}.Finite :=
  Filter.eventually_cofinite.1 (hx e)

theorem psum_null (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {b : ι → κ → B} {u : ι → B}
    (hu : IsPadicNull p u) (hb : ∀ i, IsPadicNull p (b i)) : IsPadicNull p fun k => psum p (fun i => b i k * u i) := by
  classical
  intro e
  let Γ := (finite_bad hu e).toFinset
  refine ((Filter.eventually_all_finset Γ).2 fun i _ => hb i e).mono fun k hk => ?_
  refine psum_dvd hB (hu.mul_left fun i => b i k) fun i => ?_
  by_cases hi : i ∈ Γ
  · exact (hk i hi).mul_right _
  · exact dvd_mul_left' _ (by simpa [Γ] using hi)

theorem psum_comp (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {a : κ → B} {b : ι → κ → B} {u w : ι → B}
    (hu : IsPadicNull p u) (hb : ∀ i, IsPadicNull p (b i)) (hab : ∀ i k, Commute (a k) (b i k))
    (hw : ∀ i, HasPadicSum p (fun k => b i k * a k) (w i)) :
    psum p (fun k => a k * psum p (fun i => b i k * u i)) = psum p (fun i => w i * u i) := by
  classical
  have hv := psum_null hB hu hb
  refine eq_of_dvd hB fun e => ?_
  let Γ := (finite_bad hu e).toFinset
  have hΓ {i : ι} (hi : i ∉ Γ) : (p : B) ^ e ∣ u i := by simpa [Γ] using hi
  have hfin : {k | ¬ ∀ i ∈ Γ, (p : B) ^ e ∣ b i k}.Finite :=
    Filter.eventually_cofinite.1 ((Filter.eventually_all_finset Γ).2 fun i _ => hb i e)
  let A := hfin.toFinset
  have hA {k : κ} (hk : k ∉ A) : ∀ i ∈ Γ, (p : B) ^ e ∣ b i k := by simpa [A] using hk
  set v : κ → B := fun k => psum p (fun i => b i k * u i) with hvdef
  set X1 := ∑ k ∈ A, a k * v k
  set X2 := ∑ k ∈ A, a k * ∑ i ∈ Γ, b i k * u i
  set X3 := ∑ i ∈ Γ, (∑ k ∈ A, b i k * a k) * u i
  set X4 := ∑ i ∈ Γ, w i * u i
  have e1 : (p : B) ^ e ∣ psum p (fun k => a k * v k) - X1 :=
    psum_sub_dvd hB (hv.mul_left a) A fun k hk => dvd_mul_left' _ <|
      psum_dvd hB (hu.mul_left fun i => b i k) fun i => by
        by_cases hi : i ∈ Γ
        · exact (hA hk i hi).mul_right _
        · exact dvd_mul_left' _ (hΓ hi)
  have e2 : (p : B) ^ e ∣ X1 - X2 := by
    simp only [X1, X2, ← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.dvd_sum fun k _ => dvd_mul_left' _ <|
      psum_sub_dvd hB (hu.mul_left fun i => b i k) Γ fun i hi => dvd_mul_left' _ (hΓ hi)
  have e3 : (p : B) ^ e ∣ X4 - X3 := by
    simp only [X3, X4, ← Finset.sum_sub_distrib, ← sub_mul]
    refine Finset.dvd_sum fun i hi => Dvd.dvd.mul_right ?_ _
    obtain ⟨s, hs, hs'⟩ := ((hw i e).and (eventually_ge_atTop A)).exists
    have hsd : ∑ k ∈ s, b i k * a k - ∑ k ∈ A, b i k * a k = ∑ k ∈ s \ A, b i k * a k := by
      rw [← Finset.sum_sdiff hs', add_sub_cancel_right]
    have : w i - ∑ k ∈ A, b i k * a k = (w i - ∑ k ∈ s, b i k * a k) + (∑ k ∈ s, b i k * a k - ∑ k ∈ A, b i k * a k) := by abel
    rw [this, hsd]
    exact dvd_add hs (Finset.dvd_sum fun k hk => (hA (Finset.mem_sdiff.1 hk).2 i hi).mul_right _)
  have e4 : (p : B) ^ e ∣ psum p (fun i => w i * u i) - X4 :=
    psum_sub_dvd hB (hu.mul_left w) Γ fun i hi => dvd_mul_left' _ (hΓ hi)
  have hX : X2 = X3 := by
    simp only [X2, X3, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, (hab i k).eq, mul_assoc]
  have : psum p (fun k => a k * v k) - psum p (fun i => w i * u i) =
      (psum p (fun k => a k * v k) - X1) + (X1 - X2) - (X4 - X3) - (psum p (fun i => w i * u i) - X4) := by
    rw [hX]; abel
  rw [this]
  exact dvd_sub (dvd_sub (dvd_add e1 e2) e3) e4

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvPsum
