import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalConjugationBounds
open Polynomial

variable {p : ℕ} [Fact p.Prime]

abbrev vK (p : ℕ) [Fact p.Prime] : AbsoluteValue (PadicAlgCl p) ℝ := NormedField.toAbsoluteValue (PadicAlgCl p)

theorem isNonarchimedean_vK : IsNonarchimedean (vK p) := PadicAlgCl.isNonarchimedean p

abbrev G1 (q : (PadicAlgCl p)[X]) : ℝ := q.gaussNorm (vK p) 1

theorem norm_natCast_coprime (N : ℕ) (h : p.Coprime N) : ‖(N : PadicAlgCl p)‖ = 1 := by
  have e : ((N : ℚ_[p]) : PadicAlgCl p) = (N : PadicAlgCl p) := map_natCast _ N
  rw [← e, PadicAlgCl.norm_extends p]
  exact Padic.norm_natCast_eq_one_iff.2 h

theorem norm_eval_le (q : (PadicAlgCl p)[X]) (z : PadicAlgCl p) (B : ℝ)
    (h : ∀ j, ‖q.coeff j‖ * ‖z‖ ^ j ≤ B) (hB : 0 ≤ B) : ‖q.eval z‖ ≤ B := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun j _ => ?_
  rw [norm_mul, norm_pow]
  exact h j

theorem circ_le (q : (PadicAlgCl p)[X]) (z : PadicAlgCl p) (hz : ‖z‖ ≤ 1) : ‖q.eval z‖ ≤ G1 q := by
  refine norm_eval_le q z _ (fun j => ?_) (gaussNorm_nonneg (vK p) q zero_le_one)
  have h1 := le_gaussNorm (vK p) q zero_le_one j
  simp only [one_pow, mul_one] at h1
  calc ‖q.coeff j‖ * ‖z‖ ^ j ≤ ‖q.coeff j‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz) (norm_nonneg _)
    _ = vK p (q.coeff j) := by rw [mul_one]; rfl
    _ ≤ _ := h1

theorem av (d : (PadicAlgCl p)[X]) (c : PadicAlgCl p) (i : ℕ) :
    ∃ u : PadicAlgCl p, ‖u‖ = 1 ∧ ‖d.coeff i‖ * ‖c‖ ^ i ≤ ‖d.eval (c * u)‖ := by
  by_cases hi : d.natDegree < i
  · exact ⟨1, norm_one, by rw [coeff_eq_zero_of_natDegree_lt hi, norm_zero, zero_mul]; exact norm_nonneg _⟩
  push Not at hi
  set m := d.natDegree + 1 with hm
  set N := p * m + 1 with hN
  have hN0 : 0 < N := Nat.succ_pos _
  have hmN : m < N := by
    have := (Fact.out : p.Prime).two_le
    nlinarith
  have hcop : p.Coprime N := by
    rw [hN, Nat.coprime_mul_left_add_right]; exact Nat.coprime_one_right p
  have : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) N
  have hζ1 : ‖ζ‖ = 1 := by
    have : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0.ne').1 this
  have hζk : ∀ k : ℕ, ‖ζ ^ k‖ = 1 := fun k => by rw [norm_pow, hζ1, one_pow]
  by_contra hcon
  push Not at hcon
  set B := ‖d.coeff i‖ * ‖c‖ ^ i with hB
  have hlt : ∀ k : ℕ, ‖d.eval (c * ζ ^ k) * ζ ^ (k * (N - i))‖ < B := fun k => by
    rw [norm_mul, hζk, mul_one]; exact hcon _ (hζk k)
  have hBpos : 0 < B := lt_of_le_of_lt (norm_nonneg _) (hlt 0)
  set S := ∑ k ∈ Finset.range N, d.eval (c * ζ ^ k) * ζ ^ (k * (N - i)) with hS
  have hSle : ‖S‖ < B := by
    have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.2 hN0⟩
    let C := (Finset.range N).sup' hne fun k => ‖d.eval (c * ζ ^ k) * ζ ^ (k * (N - i))‖
    have hC : C < B := (Finset.sup'_lt_iff hne).2 fun k _ => hlt k
    refine lt_of_le_of_lt ?_ hC
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (le_trans (norm_nonneg _) (Finset.le_sup' (fun k => ‖d.eval (c * ζ ^ k) * ζ ^ (k * (N - i))‖)
        (Finset.mem_range.2 hN0))) fun k hk => Finset.le_sup' (fun k => ‖d.eval (c * ζ ^ k) * ζ ^ (k * (N - i))‖) hk
  have hSeq : S = (N : PadicAlgCl p) * (d.coeff i * c ^ i) := by
    have inner : ∀ j ∈ Finset.range m,
        ∑ k ∈ Finset.range N, (ζ ^ (j + (N - i))) ^ k = if j = i then (N : PadicAlgCl p) else 0 := by
      intro j hj
      have hj' : j < m := Finset.mem_range.1 hj
      have hiN : i < N := by omega
      split_ifs with hji
      · subst hji
        have : ζ ^ (j + (N - j)) = 1 := by rw [Nat.add_sub_cancel' hiN.le]; exact hζ.pow_eq_one
        simp [this]
      · have hw : ζ ^ (j + (N - i)) ≠ 1 := by
          rw [Ne, hζ.pow_eq_one_iff_dvd]
          rintro ⟨t, ht⟩
          have h1 : 0 < j + (N - i) := by omega
          have h2 : j + (N - i) < 2 * N := by omega
          rcases t with _ | _ | t
          · omega
          · apply hji; omega
          · nlinarith
        rw [geom_sum_eq hw, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]
    have expand : ∀ k : ℕ, d.eval (c * ζ ^ k) * ζ ^ (k * (N - i)) =
        ∑ j ∈ Finset.range m, d.coeff j * c ^ j * (ζ ^ (j + (N - i))) ^ k := by
      intro k
      rw [eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, show (j + (N - i)) * k = k * j + k * (N - i) by ring, pow_add]
      ring
    rw [hS, Finset.sum_congr rfl fun k _ => expand k, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j hj => by rw [inner j hj]]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range m) i, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le hi))]
    ring
  have : ‖S‖ = B := by
    rw [hSeq, norm_mul, norm_natCast_coprime N hcop, one_mul, norm_mul, norm_pow]
  linarith

theorem circ_ge (q : (PadicAlgCl p)[X]) : ∃ u : PadicAlgCl p, ‖u‖ = 1 ∧ G1 q ≤ ‖q.eval u‖ := by
  obtain ⟨i, hi⟩ := exists_eq_gaussNorm (vK p) 1 q
  obtain ⟨u, hu, h⟩ := av q 1 i
  refine ⟨u, hu, ?_⟩
  rw [one_mul, norm_one, one_pow, mul_one] at h
  rw [G1, hi, one_pow, mul_one]
  exact h

abbrev Cir (p : ℕ) [Fact p.Prime] : Type := Bool × {u : PadicAlgCl p // ‖u‖ = 1}

def pt (c : PadicAlgCl p) (x : Cir p) : PadicAlgCl p := if x.1 then c * x.2.1 else x.2.1

theorem norm_pt (c : PadicAlgCl p) (x : Cir p) : ‖pt c x‖ = if x.1 then ‖c‖ else 1 := by
  unfold pt; split_ifs <;> simp [norm_mul, x.2.2]

theorem pt_ne (c : PadicAlgCl p) (hc : c ≠ 0) (x : Cir p) : pt c x ≠ 0 := by
  intro h
  have := norm_pt c x
  rw [h, norm_zero] at this
  split_ifs at this
  · exact hc (norm_eq_zero.1 this.symm)
  · exact zero_ne_one this

theorem norm_pt_le (c : PadicAlgCl p) (hc1 : ‖c‖ ≤ 1) (x : Cir p) : ‖pt c x‖ ≤ 1 := by
  rw [norm_pt]; split_ifs <;> simp [hc1]

theorem norm_pt_ge (c : PadicAlgCl p) (hc1 : ‖c‖ ≤ 1) (x : Cir p) : ‖c‖ ≤ ‖pt c x‖ := by
  rw [norm_pt]; split_ifs <;> simp [hc1]

theorem nc (y : PadicAlgCl p) : ‖algebraMap (PadicAlgCl p) ℂ_[p] y‖ = ‖y‖ := by
  show ‖(y : ℂ_[p])‖ = ‖y‖
  simp

def lf (c : PadicAlgCl p) (q : (PadicAlgCl p)[X]) (N : ℕ) (x : Cir p) : ℂ_[p] :=
  algebraMap (PadicAlgCl p) ℂ_[p] (q.eval (pt c x) / pt c x ^ N)

theorem norm_laurentFunction (c : PadicAlgCl p) (q : (PadicAlgCl p)[X]) (N : ℕ) (x : Cir p) :
    ‖lf c q N x‖ = ‖q.eval (pt c x)‖ / ‖pt c x‖ ^ N := by
  rw [lf, nc, norm_div, norm_pow]

theorem laurentFunction_add (c : PadicAlgCl p) (hc : c ≠ 0) (q r : (PadicAlgCl p)[X]) (N M : ℕ) :
    lf c q N + lf c r M = lf c (q * X ^ M + r * X ^ N) (N + M) := by
  funext x
  have h := pt_ne c hc x
  simp only [Pi.add_apply, lf, ← map_add, eval_add, eval_mul, eval_pow, eval_X]
  congr 1
  field_simp
  ring

theorem laurentFunction_mul (c : PadicAlgCl p) (q r : (PadicAlgCl p)[X]) (N M : ℕ) :
    lf c q N * lf c r M = lf c (q * r) (N + M) := by
  funext x
  simp only [Pi.mul_apply, lf, ← map_mul, eval_mul]
  congr 1
  rw [pow_add]
  ring

theorem lf_sub_lf_eq (c : PadicAlgCl p) (hc : c ≠ 0) (q r : (PadicAlgCl p)[X]) (N M : ℕ) :
    lf c q N - lf c r M = lf c (q * X ^ M - r * X ^ N) (N + M) := by
  funext x
  have h := pt_ne c hc x
  simp only [Pi.sub_apply, lf, ← map_sub, eval_sub, eval_mul, eval_pow, eval_X]
  congr 1
  field_simp
  ring

theorem norm_lf_le_div_pow (c : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ ≤ 1) (q : (PadicAlgCl p)[X]) (N : ℕ) (x : Cir p) :
    ‖lf c q N x‖ ≤ G1 q / ‖c‖ ^ N := by
  rw [norm_laurentFunction]
  have hcp : 0 < ‖c‖ := norm_pos_iff.2 hc
  exact div_le_div₀ (gaussNorm_nonneg (vK p) q zero_le_one) (circ_le q _ (norm_pt_le c hc1 x))
    (pow_pos hcp N) (pow_le_pow_left₀ hcp.le (norm_pt_ge c hc1 x) N)

def carrierA (c : PadicAlgCl p) : Set (Cir p → ℂ_[p]) :=
  {f | ∀ ε > 0, ∃ (q : (PadicAlgCl p)[X]) (N : ℕ), ∀ x, ‖f x - lf c q N x‖ ≤ ε}

theorem carrierA_bdd (c : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ ≤ 1) {f : Cir p → ℂ_[p]}
    (hf : f ∈ carrierA c) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨q, N, h⟩ := hf 1 one_pos
  refine ⟨1 + G1 q / ‖c‖ ^ N, by
    have := gaussNorm_nonneg (vK p) q zero_le_one
    have : 0 < ‖c‖ ^ N := pow_pos (norm_pos_iff.2 hc) N
    positivity, fun x => ?_⟩
  calc ‖f x‖ = ‖(f x - lf c q N x) + lf c q N x‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - lf c q N x‖ + ‖lf c q N x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (h x) (norm_lf_le_div_pow c hc hc1 q N x)

def alg (c : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ ≤ 1) : Subalgebra (PadicAlgCl p) (Cir p → ℂ_[p]) where
  carrier := carrierA c
  mul_mem' := by
    intro f g hf hg ε hε
    obtain ⟨Bf, hBf0, hBf⟩ := carrierA_bdd c hc hc1 hf
    obtain ⟨Bg, hBg0, hBg⟩ := carrierA_bdd c hc hc1 hg
    set δ := min 1 (ε / (Bf + Bg + 1)) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδε : δ * (Bf + Bg + 1) ≤ ε := by
      have := min_le_right 1 (ε / (Bf + Bg + 1))
      rw [← hδ] at this
      calc δ * (Bf + Bg + 1) ≤ ε / (Bf + Bg + 1) * (Bf + Bg + 1) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
    obtain ⟨q, N, hq⟩ := hf δ hδ0
    obtain ⟨r, M, hr⟩ := hg δ hδ0
    refine ⟨q * r, N + M, fun x => ?_⟩
    rw [← laurentFunction_mul]
    have hlr : ‖lf c r M x‖ ≤ Bg + 1 := by
      calc ‖lf c r M x‖ = ‖g x - (g x - lf c r M x)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖g x‖ + ‖g x - lf c r M x‖ := norm_sub_le _ _
        _ ≤ Bg + 1 := add_le_add (hBg x) ((hr x).trans hδ1)
    have e : (f * g) x - (lf c q N * lf c r M) x =
        f x * (g x - lf c r M x) + (f x - lf c q N x) * lf c r M x := by
      simp only [Pi.mul_apply]; ring
    rw [e]
    calc ‖f x * (g x - lf c r M x) + (f x - lf c q N x) * lf c r M x‖
        ≤ ‖f x‖ * ‖g x - lf c r M x‖ + ‖f x - lf c q N x‖ * ‖lf c r M x‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ Bf * δ + δ * (Bg + 1) := add_le_add (mul_le_mul (hBf x) (hr x) (norm_nonneg _) hBf0)
          (mul_le_mul (hq x) hlr (norm_nonneg _) hδ0.le)
      _ = δ * (Bf + Bg + 1) := by ring
      _ ≤ ε := hδε
  add_mem' := by
    intro f g hf hg ε hε
    obtain ⟨q, N, hq⟩ := hf (ε / 2) (half_pos hε)
    obtain ⟨r, M, hr⟩ := hg (ε / 2) (half_pos hε)
    refine ⟨q * X ^ M + r * X ^ N, N + M, fun x => ?_⟩
    rw [← laurentFunction_add c hc]
    have e : (f + g) x - (lf c q N + lf c r M) x = (f x - lf c q N x) + (g x - lf c r M x) := by
      simp only [Pi.add_apply]; ring
    rw [e]
    calc _ ≤ ‖f x - lf c q N x‖ + ‖g x - lf c r M x‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hq x) (hr x)
      _ = ε := add_halves ε
  algebraMap_mem' := by
    intro a ε hε
    refine ⟨C a, 0, fun x => ?_⟩
    have : algebraMap (PadicAlgCl p) (Cir p → ℂ_[p]) a x = lf c (C a) 0 x := by
      simp [lf]
    rw [this, sub_self, norm_zero]
    exact hε.le

theorem laurentFunction_mem (c : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ ≤ 1) (q : (PadicAlgCl p)[X]) (N : ℕ) :
    lf c q N ∈ alg c hc hc1 :=
  fun ε hε => ⟨q, N, fun x => by rw [sub_self, norm_zero]; exact hε.le⟩

theorem alg_closed (c : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ ≤ 1) (f : Cir p → ℂ_[p])
    (hf : ∀ ε > 0, ∃ a ∈ alg c hc hc1, ∀ x, ‖f x - a x‖ ≤ ε) : f ∈ alg c hc hc1 := by
  intro ε hε
  obtain ⟨a, ha, h1⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨q, N, h2⟩ := ha (ε / 2) (half_pos hε)
  refine ⟨q, N, fun x => ?_⟩
  calc ‖f x - lf c q N x‖ = ‖(f x - a x) + (a x - lf c q N x)‖ := by ring_nf
    _ ≤ ‖f x - a x‖ + ‖a x - lf c q N x‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (h1 x) (h2 x)
    _ = ε := add_halves ε

theorem norm_laurentFunction_unitCircle (c : PadicAlgCl p) (s : (PadicAlgCl p)[X]) (K : ℕ) (u : {u : PadicAlgCl p // ‖u‖ = 1}) :
    ‖lf c s K (false, u)‖ = ‖s.eval u.1‖ := by
  rw [norm_laurentFunction]
  simp [pt, u.2]

theorem zero_of_outer (c : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ ≤ 1) {f : Cir p → ℂ_[p]}
    (hf : f ∈ alg c hc hc1) (h0 : ∀ u : {u : PadicAlgCl p // ‖u‖ = 1}, f (false, u) = 0) : f = 0 := by
  have hcp : 0 < ‖c‖ := norm_pos_iff.2 hc
  funext x
  rcases x with ⟨b, u₀⟩
  cases b
  · exact h0 u₀
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  obtain ⟨q, N, hq⟩ := hf ε hε
  set δ := ε * ‖c‖ ^ N with hδdef
  have hδ : 0 < δ := mul_pos hε (pow_pos hcp N)
  have hδε : δ ≤ ε := mul_le_of_le_one_right hε.le (pow_le_one₀ (norm_nonneg _) hc1)
  obtain ⟨q', N', hq'⟩ := hf δ hδ
  have hG : G1 q' ≤ δ := by
    obtain ⟨u, hu, hge⟩ := circ_ge q'
    have := hq' (false, ⟨u, hu⟩)
    rw [h0 ⟨u, hu⟩, zero_sub, norm_neg, norm_laurentFunction_unitCircle] at this
    exact hge.trans this
  have hq'c : ∀ j, ‖q'.coeff j‖ ≤ δ := fun j => by
    have := le_gaussNorm (vK p) q' zero_le_one j
    rw [one_pow, mul_one] at this
    exact this.trans hG
  set d := q * X ^ N' - q' * X ^ N with hd
  have hdn : ∀ y, ‖lf c d (N + N') y‖ ≤ ε := fun y => by
    rw [hd, ← lf_sub_lf_eq c hc]
    have e : (lf c q N - lf c q' N') y = (f y - lf c q' N' y) - (f y - lf c q N y) := by
      simp only [Pi.sub_apply]; ring
    rw [e]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact max_le ((hq' y).trans hδε) (hq y)
  have hdc : ∀ j, ‖d.coeff j‖ * ‖c‖ ^ j ≤ ε * ‖c‖ ^ (N + N') := fun j => by
    obtain ⟨u, hu, hge⟩ := av d c j
    have := hdn (true, ⟨u, hu⟩)
    rw [norm_laurentFunction] at this
    have hpt : pt c (true, ⟨u, hu⟩) = c * u := rfl
    rw [hpt, norm_mul, hu, mul_one, div_le_iff₀ (pow_pos hcp _)] at this
    exact hge.trans this
  have hqc : ∀ i, ‖q.coeff i‖ * ‖c‖ ^ i ≤ ε * ‖c‖ ^ N := fun i => by
    have e : q.coeff i = d.coeff (i + N') + (if N ≤ i + N' then q'.coeff (i + N' - N) else 0) := by
      rw [hd, coeff_sub, coeff_mul_X_pow, coeff_mul_X_pow']
      ring
    have h1 : ‖d.coeff (i + N')‖ * ‖c‖ ^ i ≤ ε * ‖c‖ ^ N := by
      have := hdc (i + N')
      rw [pow_add, pow_add] at this
      have hN' : 0 < ‖c‖ ^ N' := pow_pos hcp _
      refine le_of_mul_le_mul_right ?_ hN'
      calc ‖d.coeff (i + N')‖ * ‖c‖ ^ i * ‖c‖ ^ N' = ‖d.coeff (i + N')‖ * (‖c‖ ^ i * ‖c‖ ^ N') := by ring
        _ ≤ ε * (‖c‖ ^ N * ‖c‖ ^ N') := this
        _ = ε * ‖c‖ ^ N * ‖c‖ ^ N' := by ring
    have h2 : ‖(if N ≤ i + N' then q'.coeff (i + N' - N) else 0)‖ * ‖c‖ ^ i ≤ ε * ‖c‖ ^ N := by
      split_ifs
      · calc ‖q'.coeff (i + N' - N)‖ * ‖c‖ ^ i ≤ δ * 1 :=
            mul_le_mul (hq'c _) (pow_le_one₀ (norm_nonneg _) hc1) (by positivity) hδ.le
          _ = ε * ‖c‖ ^ N := by rw [mul_one]
      · rw [norm_zero, zero_mul]; exact hδ.le
    rw [e]
    calc ‖d.coeff (i + N') + (if N ≤ i + N' then q'.coeff (i + N' - N) else 0)‖ * ‖c‖ ^ i
        ≤ max ‖d.coeff (i + N')‖ ‖(if N ≤ i + N' then q'.coeff (i + N' - N) else 0)‖ * ‖c‖ ^ i :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)
      _ = max (‖d.coeff (i + N')‖ * ‖c‖ ^ i) (‖(if N ≤ i + N' then q'.coeff (i + N' - N) else 0)‖ * ‖c‖ ^ i) :=
          max_mul_of_nonneg _ _ (by positivity)
      _ ≤ _ := max_le h1 h2
  have hv : ‖lf c q N (true, u₀)‖ ≤ ε := by
    rw [norm_laurentFunction]
    have hpt : pt c (true, u₀) = c * u₀.1 := rfl
    rw [hpt, norm_mul, u₀.2, mul_one, div_le_iff₀ (pow_pos hcp _)]
    refine norm_eval_le q _ _ (fun j => ?_) hδ.le
    rw [norm_mul, u₀.2, mul_one]
    exact hqc j
  calc ‖f (true, u₀)‖ = ‖(f (true, u₀) - lf c q N (true, u₀)) + lf c q N (true, u₀)‖ := by rw [sub_add_cancel]
    _ ≤ max ‖f (true, u₀) - lf c q N (true, u₀)‖ ‖lf c q N (true, u₀)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ ε := max_le (hq _) hv

theorem alg_domain (c : PadicAlgCl p) (hc : c ≠ 0) (hc1 : ‖c‖ ≤ 1) : IsDomain (alg c hc hc1) := by
  have one₀ : (false, (⟨1, norm_one⟩ : {u : PadicAlgCl p // ‖u‖ = 1})) = (false, ⟨1, norm_one⟩) := rfl
  have hne : Nontrivial (alg c hc hc1) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : alg c hc hc1 => (f : Cir p → ℂ_[p]) (false, ⟨1, norm_one⟩)) h
    simp at this⟩⟩
  refine @NoZeroDivisors.to_isDomain _ _ hne ⟨fun {a b} hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have ha' : ∃ u, (a : Cir p → ℂ_[p]) (false, u) ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (Subtype.ext (zero_of_outer c hc hc1 a.2 h))
  have hb' : ∃ u, (b : Cir p → ℂ_[p]) (false, u) ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (Subtype.ext (zero_of_outer c hc hc1 b.2 h))
  obtain ⟨u₁, hu₁⟩ := ha'
  obtain ⟨u₂, hu₂⟩ := hb'
  have hα : 0 < ‖(a : Cir p → ℂ_[p]) (false, u₁)‖ := norm_pos_iff.2 hu₁
  have hβ : 0 < ‖(b : Cir p → ℂ_[p]) (false, u₂)‖ := norm_pos_iff.2 hu₂
  obtain ⟨q, N, hq⟩ := a.2 _ (half_pos hα)
  obtain ⟨r, M, hr⟩ := b.2 _ (half_pos hβ)
  have low : ∀ (f : Cir p → ℂ_[p]) (s : (PadicAlgCl p)[X]) (K : ℕ) (u : {u : PadicAlgCl p // ‖u‖ = 1}),
      (∀ y, ‖f y - lf c s K y‖ ≤ ‖f (false, u)‖ / 2) → 0 < ‖f (false, u)‖ → ‖f (false, u)‖ ≤ G1 s := by
    intro f s K u hs hpos
    have h1 := IsUltrametricDist.norm_add_le_max (f (false, u) - lf c s K (false, u)) (lf c s K (false, u))
    rw [sub_add_cancel] at h1
    have h2 : ‖f (false, u) - lf c s K (false, u)‖ < ‖f (false, u)‖ := (hs _).trans_lt (half_lt_self hpos)
    have h3 : ‖f (false, u)‖ ≤ ‖lf c s K (false, u)‖ := by
      rcases le_max_iff.1 h1 with h | h
      · linarith
      · exact h
    rw [norm_laurentFunction_unitCircle] at h3
    exact h3.trans (circ_le s _ (le_of_eq u.2))
  have hA := low _ q N u₁ hq hα
  have hB := low _ r M u₂ hr hβ
  have hApos : 0 < G1 q := lt_of_lt_of_le hα hA
  have hBpos : 0 < G1 r := lt_of_lt_of_le hβ hB
  have hmul : G1 (q * r) = G1 q * G1 r := gaussNorm_mul isNonarchimedean_vK one_pos q r
  obtain ⟨u, hu, hge⟩ := circ_ge (q * r)
  set x : Cir p := (false, ⟨u, hu⟩) with hx
  have hx0 : (a : Cir p → ℂ_[p]) x * (b : Cir p → ℂ_[p]) x = 0 := by
    have := congrArg (fun f : alg c hc hc1 => (f : Cir p → ℂ_[p]) x) hab
    simpa using this
  have hlq : ‖lf c q N x‖ ≤ G1 q := by rw [hx, norm_laurentFunction_unitCircle]; exact circ_le q u hu.le
  have hlr : ‖lf c r M x‖ ≤ G1 r := by rw [hx, norm_laurentFunction_unitCircle]; exact circ_le r u hu.le
  have hprod : G1 q * G1 r ≤ ‖lf c q N x * lf c r M x‖ := by
    rw [norm_mul, hx, norm_laurentFunction_unitCircle, norm_laurentFunction_unitCircle, ← norm_mul, ← eval_mul, ← hmul]
    exact hge
  have hbx : ‖(b : Cir p → ℂ_[p]) x‖ ≤ G1 r := by
    have h1 := IsUltrametricDist.norm_add_le_max ((b : Cir p → ℂ_[p]) x - lf c r M x) (lf c r M x)
    rw [sub_add_cancel] at h1
    refine h1.trans (max_le ((hr x).trans ?_) hlr)
    linarith
  have e : lf c q N x * lf c r M x = -(((a : Cir p → ℂ_[p]) x - lf c q N x) * (b : Cir p → ℂ_[p]) x +
      lf c q N x * ((b : Cir p → ℂ_[p]) x - lf c r M x)) := by
    linear_combination hx0
  have t1 : ‖((a : Cir p → ℂ_[p]) x - lf c q N x) * (b : Cir p → ℂ_[p]) x‖ < G1 q * G1 r := by
    rw [norm_mul]
    calc _ ≤ ‖(a : Cir p → ℂ_[p]) (false, u₁)‖ / 2 * G1 r := mul_le_mul (hq x) hbx (norm_nonneg _) (by linarith)
      _ < G1 q * G1 r := mul_lt_mul_of_pos_right (by linarith) hBpos
  have t2 : ‖lf c q N x * ((b : Cir p → ℂ_[p]) x - lf c r M x)‖ < G1 q * G1 r := by
    rw [norm_mul]
    calc _ ≤ G1 q * (‖(b : Cir p → ℂ_[p]) (false, u₂)‖ / 2) := mul_le_mul hlq (hr x) (norm_nonneg _) hApos.le
      _ < G1 q * G1 r := mul_lt_mul_of_pos_left (by linarith) hApos
  have : ‖lf c q N x * lf c r M x‖ < G1 q * G1 r := by
    rw [e, norm_neg]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt t1 t2)
  linarith

end ArtinAllFieldsProofs.DiagonalConjugationBounds
