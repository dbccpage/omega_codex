import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Defs
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {ι κ κ' X Y Z : Type} [Fintype ι] [Fintype κ] [Fintype κ']
  {R R' : Subring ℂ_[p]}

omit [Fact p.Prime] in
theorem Ser.coe_nat (n : ℕ) : ((n : PInvertedNaturals p) : ℚ) = n := rfl
attribute [local simp] Ser.coe_nat

theorem existsUnique_addChar (r : ℕ → ℂ_[p]) (h : ∀ n, r (n + 1) ^ p = r n) :
    ∃! t : AddChar (PInvertedNaturals p) ℂ_[p], ∀ n : ℕ, t (ppow p (-n)) = r n := by
  have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : ∀ n k, r (n + k) ^ p ^ k = r n := fun n k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, h, ih]
  choose N m hm using fun a : PInvertedNaturals p => (a.2 : ∃ n m : ℕ, (a : ℚ) * p ^ n = m)
  have key : ∀ (a : PInvertedNaturals p) (n k : ℕ), (a : ℚ) * p ^ n = k → r (N a) ^ m a = r n ^ k := fun a n k hk => by
    rw [← h1 (N a) n, ← h1 n (N a), ← pow_mul, ← pow_mul, add_comm]
    congr 1; qify; rw [← hm, ← hk]; ring
  refine ⟨⟨fun a => r (N a) ^ m a, by simpa using key 0 0 0 (by simp), fun a b => ?_⟩, fun n => ?_, fun t ht => ?_⟩
  · rw [key (a + b) (N a + N b) (p ^ N b * m a + p ^ N a * m b) (by push_cast; rw [← hm, ← hm]; ring),
      pow_add, pow_mul, pow_mul, h1, add_comm, h1]
  · simpa using key (ppow p (-n)) n 1 (by simp [ppow, p0])
  · ext a
    change t a = r (N a) ^ m a
    rw [← ht, ← AddChar.map_nsmul_eq_pow]
    congr 1; ext; simp [ppow, ← hm, p0]

theorem norm_addChar (t : AddChar (PInvertedNaturals p) ℂ_[p]) (a : PInvertedNaturals p) : ‖t a‖ = ‖t 1‖ ^ ((a : ℚ) : ℝ) := by
  obtain ⟨n, m, h⟩ := a.2
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (pow_ne_zero n (Fact.out : p.Prime).ne_zero)).1 ?_
  have : ((a : ℚ) : ℝ) * (p ^ n : ℕ) = m := by simpa using congrArg (Rat.cast (K := ℝ)) h
  rw [← Real.rpow_mul_natCast (norm_nonneg _), this, Real.rpow_natCast, ← norm_pow, ← norm_pow,
    ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow]
  congr 2; ext; simp [← h, mul_comm]

namespace Ser
variable {u v : ℂ_[p]} {ρ ε : ℝ}

theorem add_le' (h : ‖u‖ ≤ ε) (k : ‖v‖ ≤ ε) : ‖u + v‖ ≤ ε := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
theorem sub_le' (h : ‖u‖ ≤ ε) (k : ‖v‖ ≤ ε) : ‖u - v‖ ≤ ε := by
  rw [sub_eq_add_neg]; exact add_le' h (by simpa using k)
theorem add_lt' (h : ‖u‖ < ε) (k : ‖v‖ < ε) : ‖u + v‖ < ε :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)
theorem sub_lt' (h : ‖u‖ < ε) (k : ‖v‖ < ε) : ‖u - v‖ < ε := by
  rw [sub_eq_add_neg]; exact add_lt' h (by simpa using k)
theorem hasSum_norm_le {σ : Type} {w : σ → ℂ_[p]} (h : HasSum w u) (hε : 0 ≤ ε) (k : ∀ s, ‖w s‖ ≤ ε) : ‖u‖ ≤ ε :=
  h.tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε k
theorem hasSum_norm_lt {σ : Type} [Nonempty σ] {w : σ → ℂ_[p]} (h : HasSum w u) (k : ∀ s, ‖w s‖ < ε) : ‖u‖ < ε := by
  refine mem_ball_zero_iff.1 ((IsUltrametricDist.isClosed_ball _ _).mem_of_tendsto h (.of_forall fun s => ?_))
  exact mem_ball_zero_iff.2 (Finset.sum_induction w (‖·‖ < ε) (fun _ _ => add_lt')
    (by simpa using (norm_nonneg _).trans_lt (k (Classical.arbitrary σ))) fun s _ => k s)

theorem norm_p_pos : 0 < ‖(p : ℂ_[p])‖ := by simpa using (Fact.out : p.Prime).ne_zero
theorem norm_p_lt : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem exists_rho (h : ρ < 1) : ∃ r, 0 < r ∧ r < 1 ∧ ρ ≤ r :=
  ⟨max ρ (1 / 2), by positivity, max_lt h (by norm_num), le_max_left _ _⟩

theorem le_of_lt_rho {C d : ℝ} (h0 : 0 < ρ) (h : ∀ r : ℝ, 0 < r → r < ρ → C * r ^ d ≤ ε) : C * ρ ^ d ≤ ε := by
  refine le_of_tendsto (x := 𝓝[<] ρ)
    (((Real.continuousAt_rpow_const ρ d (.inl h0.ne')).tendsto.const_mul C).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT h0] with r hr using h r hr.1 hr.2

variable (p) in
theorem exists_norm_btwn {r : ℝ} (h0 : 0 < r) (h : r < ρ) : ∃ z : ℂ_[p], r < ‖z‖ ∧ ‖z‖ < ρ := by
  have hρ := h0.trans h
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℂ_[p]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖ ((one_lt_div h0).2 h)
  obtain ⟨d, -, h1, h2, -⟩ := rescale_to_shell hc (pow_pos hρ n) (one_ne_zero (α := ℂ_[p]))
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq d (n := n) (Nat.pos_of_ne_zero (by rintro rfl; linarith))
  simp only [smul_eq_mul, mul_one, norm_pow] at h1 h2
  refine ⟨z, lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (lt_of_lt_of_le ?_ h2), lt_of_pow_lt_pow_left₀ n hρ.le h1⟩
  rw [div_pow] at hn
  rw [lt_div_iff₀ (by positivity)] at hn ⊢; linarith

theorem exponent_nonneg₂ (a : PInvertedNaturals p) : (0 : ℝ) ≤ ((a : ℚ) : ℝ) := Rat.cast_nonneg.2 (PInvertedNaturals.nonneg a)

theorem exponent_exists_add_of_le {a b : PInvertedNaturals p} (h : a ≤ b) : ∃ d, b = a + d := by
  obtain ⟨n, m, ha⟩ := a.2
  obtain ⟨n', m', hb⟩ := b.2
  have h' : (a : ℚ) ≤ b := h
  refine ⟨⟨b - a, n + n', m' * p ^ n - m * p ^ n', ?_⟩, by ext; simp⟩
  rw [Nat.cast_sub]
  · push_cast; rw [← ha, ← hb]; ring
  · qify; rw [← ha, ← hb, mul_right_comm]; gcongr

theorem exists_addChar {d : PInvertedNaturals p} (hd : d ≠ 0) (z : ℂ_[p]) : ∃ t : AddChar (PInvertedNaturals p) ℂ_[p], t d = z := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨n, m, h⟩ := d.2
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (n := m)
    (Nat.pos_of_ne_zero (by rintro rfl; simp [hd, hp.ne_zero] at h))
  choose s hs using fun z : ℂ_[p] => IsAlgClosed.exists_pow_nat_eq z hp.pos
  obtain ⟨t, ht, -⟩ := existsUnique_addChar (fun n => s^[n] w) fun n => by rw [Function.iterate_succ_apply', hs]
  refine ⟨t.compAddMonoidHom (AddMonoidHom.mulRight ((p : PInvertedNaturals p) ^ n)), ?_⟩
  rw [← show _ = w from ht 0, ← AddChar.map_nsmul_eq_pow, AddChar.compAddMonoidHom_apply]
  congr 1; ext; simp [ppow, h]

theorem exists_sep {a b : PInvertedNaturals p} (h : a ≠ b) : ∃ t : AddChar (PInvertedNaturals p) ℂ_[p], (∀ d, ‖t d‖ = 1) ∧ ‖t a - t b‖ = 1 := by
  wlog hab : b ≤ a
  · simpa only [norm_sub_rev] using this h.symm (le_of_not_ge hab)
  obtain ⟨d, rfl⟩ := exponent_exists_add_of_le hab
  have hd : d ≠ 0 := by rintro rfl; simp at h
  obtain ⟨z, hz⟩ : ∃ z : ℂ_[p], z * (z - 1) = 1 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : ℂ_[p]) two_pos
    exact ⟨(1 + s) / 2, by linear_combination hs / 4⟩
  have hn : ‖z‖ * ‖z - 1‖ = 1 := by rw [← norm_mul, hz, norm_one]
  have l1 : ‖z‖ ≤ 1 := by
    by_contra H
    exact H (sub_add_cancel z 1 ▸ add_le' (u := z - 1) (v := 1) (by nlinarith) (by simp))
  have l2 := sub_le' l1 norm_one.le
  have e1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  obtain ⟨t, rfl⟩ := exists_addChar hd z
  have t1 : ‖t 1‖ = 1 := (Real.rpow_left_inj (norm_nonneg _) zero_le_one (z := ((d : ℚ) : ℝ)) (by simpa using hd)).1
    (by rw [← norm_addChar, e1, Real.one_rpow])
  have ht : ∀ d, ‖t d‖ = 1 := fun d => by rw [norm_addChar, t1, Real.one_rpow]
  refine ⟨t, ht, ?_⟩
  rw [t.map_add_eq_mul, ← mul_sub_one, norm_mul]; simpa [ht] using hn

omit [Fact p.Prime] in
theorem deg_add (a b : ι → PInvertedNaturals p) : deg (a + b) = deg a + deg b := by simp [deg, Finset.sum_add_distrib]
theorem deg_pos {a : ι → PInvertedNaturals p} (h : a ≠ 0) : 0 < deg a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun _ _ => exponent_nonneg₂ _) ⟨i, by simp, (exponent_nonneg₂ _).lt_of_ne' (by simpa using hi)⟩
end Ser

namespace Disc
variable {D : Disc p ι X} {E : Disc p κ Y} {F : Disc p κ' Z} {f g : X → ℂ_[p]} {c : (ι → PInvertedNaturals p) → ℂ_[p]}
  {φ : X → Y} {ρ ε : ℝ}
open Ser

theorem _root_.ArtinSoluble.C.Rec.Ser.exists_pt (D : Disc p ι X) {r : ℝ} (h0 : 0 < r) (h : r < ρ) (h1 : ρ ≤ 1) :
    ∃ x, D.rad x ≤ ρ ∧ ∀ a, r ^ deg a ≤ ‖D.mon a x‖ := by
  obtain ⟨z, z0, z1⟩ := exists_norm_btwn p h0 h
  obtain ⟨t, rfl⟩ := exists_addChar one_ne_zero z
  obtain ⟨x, hx⟩ := D.surj (fun _ => t) fun _ => z1.trans_le h1
  refine ⟨x, (pi_norm_le_iff_of_nonneg (h0.trans h).le).2 fun i => by rw [hx]; exact z1.le, fun a => ?_⟩
  rw [deg, Real.rpow_sum_of_pos h0, mon, norm_prod, hx]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  rw [norm_addChar]; exact Real.rpow_le_rpow h0.le z0.le (exponent_nonneg₂ _)

theorem nonempty (D : Disc p ι X) : Nonempty X := (exists_pt D (r := 1 / 2) (by norm_num) (by norm_num) le_rfl).nonempty
theorem rad_lt (D : Disc p ι X) (x : X) : D.rad x < 1 := (pi_norm_lt_iff one_pos).2 (D.lt x)
theorem _root_.ArtinSoluble.C.Rec.Ser.norm_T_le (x : X) (i : ι) : ‖D.T x i 1‖ ≤ D.rad x := norm_le_pi_norm (fun i => D.T x i 1) i
theorem _root_.ArtinSoluble.C.Rec.Ser.mon_zero : D.mon 0 = 1 := by ext; simp [mon]
theorem _root_.ArtinSoluble.C.Rec.Ser.mon_add (a b : ι → PInvertedNaturals p) : D.mon (a + b) = D.mon a * D.mon b := by
  ext; simp [mon, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]
theorem _root_.ArtinSoluble.C.Rec.Ser.mon_single [DecidableEq ι] (i : ι) (a : PInvertedNaturals p) : D.mon (Pi.single i a) = fun x => D.T x i a := by
  ext x; rw [mon, Fintype.prod_eq_single i (fun j h => by simp [h])]; simp

theorem _root_.ArtinSoluble.C.Rec.Ser.norm_term_le {x : X} (h : D.rad x ≤ ρ) (r : ℂ_[p]) (a : ι → PInvertedNaturals p) : ‖r * D.mon a x‖ ≤ ‖r‖ * ρ ^ deg a := by
  rw [norm_mul, deg, Real.rpow_sum_of_nonneg ((norm_nonneg _).trans h) (fun _ _ => exponent_nonneg₂ _), mon, norm_prod]
  gcongr with i
  rw [norm_addChar]; exact Real.rpow_le_rpow (norm_nonneg _) ((norm_T_le x i).trans h) (exponent_nonneg₂ _)

theorem _root_.ArtinSoluble.C.Rec.Ser.term_le (s : Finset (ι → PInvertedNaturals p)) (a : ι → PInvertedNaturals p) (ha : a ∉ s)
    (h : ∀ x, D.rad x ≤ ρ → ‖c a * D.mon a x + ∑ b ∈ s, c b * D.mon b x‖ ≤ ε) {x : X} (hx : D.rad x ≤ ρ) :
    ‖c a * D.mon a x‖ ≤ ε := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simpa using h x hx
  | insert b s hb ih =>
    rw [Finset.mem_insert, not_or] at ha
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha.1
    obtain ⟨t, t1, ht⟩ := exists_sep hi
    have := ih (c := fun d => (t (d i) - t (b i)) * c d) ha.2 fun y hy => by
      have e : ∀ j, ‖((if j = i then t else 1) * D.T y j) 1‖ = ‖D.T y j 1‖ := fun j => by split_ifs <;> simp [t1]
      obtain ⟨z, hz⟩ := D.surj (fun j => (if j = i then t else 1) * D.T y j) fun j => (e j).trans_lt (D.lt y j)
      have hm : ∀ d, D.mon d z = t (d i) * D.mon d y := fun d => by
        simp only [mon, hz, AddChar.mul_apply, Finset.prod_mul_distrib]
        rw [Fintype.prod_eq_single i (fun j h => by simp [h])]; simp
      have h1 := h z ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hy)).2 fun j => by
        rw [hz, e]; exact (norm_T_le y j).trans hy)
      have h2 := h y hy
      rw [← one_mul ‖_‖, ← t1 (b i), ← norm_mul] at h2
      refine le_of_eq_of_le (congrArg _ ?_) (sub_le' h1 h2)
      have k : ∀ d, (t (d i) - t (b i)) * c d * D.mon d y = c d * D.mon d z - t (b i) * (c d * D.mon d y) :=
        fun d => by rw [hm]; ring
      simp only [k, Finset.sum_insert hb, Finset.sum_sub_distrib, ← Finset.mul_sum, hm b]; ring
    simpa [ht] using this

theorem _root_.ArtinSoluble.C.Rec.Ser.poly_ind {P : (X → ℂ_[p]) → Prop} (h1 : ∀ r ∈ R, ∀ a, P (r • D.mon a))
    (h2 : ∀ f g, P f → P g → P (f + g)) (hf : f ∈ D.poly R) : P f := by
  rw [poly, Subring.mem_closure_iff] at hf
  have key : ∀ g ∈ Submonoid.closure (Function.const X '' R ∪ Set.range D.mon), ∃ r ∈ R, ∃ a, g = r • D.mon a := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem g hg =>
      rcases hg with ⟨r, hr, rfl⟩ | ⟨a, rfl⟩
      exacts [⟨r, hr, 0, by ext; simp [mon_zero]⟩, ⟨1, one_mem _, a, by simp⟩]
    | one => exact ⟨1, one_mem _, 0, by simp [mon_zero]⟩
    | mul _ _ _ _ h k =>
      obtain ⟨r, hr, a, rfl⟩ := h
      obtain ⟨s, hs, b, rfl⟩ := k
      exact ⟨r * s, mul_mem hr hs, a + b, by ext; simp [mon_add]; ring⟩
  induction hf using AddSubgroup.closure_induction'' with
  | mem g hg => obtain ⟨r, hr, a, rfl⟩ := key g hg; exact h1 r hr a
  | neg_mem g hg => obtain ⟨r, hr, a, rfl⟩ := key g hg; simpa using h1 _ (neg_mem hr) a
  | zero => simpa using h1 0 (zero_mem _) 0
  | add _ _ _ _ h k => exact h2 _ _ h k

theorem _root_.ArtinSoluble.C.Rec.Ser.poly_bound (hf : f ∈ D.poly R) : ∃ B > 0, ∀ x, ‖f x‖ ≤ B := by
  refine poly_ind (P := fun f => ∃ B > 0, ∀ x, ‖f x‖ ≤ B) (fun r _ a => ?_) ?_ hf
  · exact ⟨‖r‖ + 1, by positivity, fun x => (norm_term_le (D.rad_lt x).le r a).trans (by simp)⟩
  · rintro f g ⟨B, hB, h⟩ ⟨C, hC, k⟩
    exact ⟨B + C, by positivity, fun x => norm_add_le_of_le (h x) (k x)⟩

theorem _root_.ArtinSoluble.C.Rec.Ser.approx_bound (hf : D.Approx (D.poly R) f) (h : ρ < 1) : ∃ B > 0, ∀ x, D.rad x ≤ ρ → ‖f x‖ ≤ B := by
  obtain ⟨g, hg, k⟩ := hf ρ h 1 one_pos
  obtain ⟨B, hB, l⟩ := poly_bound hg
  exact ⟨1 + B, by positivity, fun x hx => by simpa using norm_add_le_of_le (k x hx) (l x)⟩

theorem _root_.ArtinSoluble.C.Rec.Ser.approx_self {S : Set (X → ℂ_[p])} (h : f ∈ S) : D.Approx S f :=
  fun _ _ _ hε => ⟨f, h, fun _ _ => by simpa using hε.le⟩

theorem _root_.ArtinSoluble.C.Rec.Ser.approx_seq {S : Set (X → ℂ_[p])} (h : D.Approx S f) : ∃ g : ℕ → X → ℂ_[p], (∀ n, g n ∈ S) ∧
    ∀ ρ < 1, ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, D.rad x ≤ ρ → ‖f x - g n x‖ ≤ ε := by
  choose g hg k using fun n : ℕ => h (1 - 1 / (n + 1)) (sub_lt_self _ (by positivity)) (1 / (n + 1)) (by positivity)
  refine ⟨g, hg, fun ρ hρ ε hε => ?_⟩
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [this.eventually_le_const hε, this.eventually_le_const (sub_pos.2 hρ)] with n h1 h2 x hx
  exact (k n x (by linarith)).trans h1

theorem mem_holIn : f ∈ D.holIn R ↔ D.Approx (D.poly R) f := by
  refine ⟨fun h => ?_, fun h => Subring.subset_closure h⟩
  induction h using Subring.closure_induction with
  | mem _ h => exact h
  | zero => exact approx_self (zero_mem _)
  | one => exact approx_self (one_mem _)
  | add f g _ _ hf hg =>
    intro ρ hρ ε hε
    obtain ⟨u, hu, h⟩ := hf ρ hρ ε hε
    obtain ⟨v, hv, k⟩ := hg ρ hρ ε hε
    exact ⟨u + v, add_mem hu hv, fun x hx => by simpa [add_sub_add_comm] using add_le' (h x hx) (k x hx)⟩
  | neg f _ hf =>
    intro ρ hρ ε hε
    obtain ⟨u, hu, h⟩ := hf ρ hρ ε hε
    exact ⟨-u, neg_mem hu, fun x hx => by simpa only [Pi.neg_apply, neg_sub_neg, norm_sub_rev] using h x hx⟩
  | mul f g _ _ hf hg =>
    intro ρ hρ ε hε
    obtain ⟨B, B0, hB⟩ := approx_bound hg hρ
    obtain ⟨u, hu, h⟩ := hf ρ hρ (ε / B) (by positivity)
    obtain ⟨C, C0, hC⟩ := poly_bound hu
    obtain ⟨v, hv, k⟩ := hg ρ hρ (ε / C) (by positivity)
    refine ⟨u * v, mul_mem hu hv, fun x hx => ?_⟩
    rw [show (f * g) x - (u * v) x = (f x - u x) * g x + (g x - v x) * u x by simp only [Pi.mul_apply]; ring]
    exact add_le' ((norm_mul_le_of_le (h x hx) (hB x hx)).trans_eq (by field_simp))
      ((norm_mul_le_of_le (k x hx) (hC x)).trans_eq (by field_simp))

theorem Approx.mem (h : D.Approx (D.holIn R) f) : f ∈ D.holIn R := mem_holIn.2 fun ρ hρ ε hε => by
  obtain ⟨u, hu, h⟩ := h ρ hρ ε hε
  obtain ⟨v, hv, k⟩ := mem_holIn.1 hu ρ hρ ε hε
  exact ⟨v, hv, fun x hx => by simpa using add_le' (h x hx) (k x hx)⟩
theorem holIn_mono (h : R ≤ R') : D.holIn R ≤ D.holIn R' := Subring.closure_mono fun _ hf ρ hρ ε hε =>
  (hf ρ hρ ε hε).imp fun _ k => ⟨Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono h)) k.1, k.2⟩
theorem mem_hol (h : f ∈ D.holIn R) : f ∈ D.hol := holIn_mono le_top h
theorem poly_le : D.poly R ≤ D.holIn R := fun _ h => mem_holIn.2 (approx_self h)
theorem const_mem {c : ℂ_[p]} (h : c ∈ R) : (fun _ => c) ∈ D.holIn R := poly_le (Subring.subset_closure (.inl ⟨c, h, rfl⟩))
theorem mon_mem (a : ι → PInvertedNaturals p) : D.mon a ∈ D.holIn R := poly_le (Subring.subset_closure (.inr ⟨a, rfl⟩))
theorem T_mem (i : ι) (a : PInvertedNaturals p) : (fun x => D.T x i a) ∈ D.holIn R := by
  classical
  rw [← mon_single]; exact mon_mem _
theorem tendsto_of_T (hf : f ∈ D.hol) {S : Type} {l : Filter S} {x : S → X} {y : X}
    (h : ∀ i a, Tendsto (fun s => D.T (x s) i a) l (𝓝 (D.T y i a))) : Tendsto (fun s => f (x s)) l (𝓝 (f y)) := by
  obtain ⟨ρ, hy, hρ⟩ := exists_between (D.rad_lt y)
  have hr : Tendsto (fun s => D.rad (x s)) l (𝓝 (D.rad y)) := (tendsto_pi_nhds.2 fun i => h i 1).norm
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨g, hg, k⟩ := mem_holIn.1 hf ρ hρ ε hε
  have := poly_ind (P := fun g => Tendsto (fun s => g (x s)) l (𝓝 (g y)))
    (fun r _ a => (tendsto_finsetProd _ fun i _ => h i (a i)).const_mul r) (fun _ _ => .add) hg
  filter_upwards [hr.eventually_le_const hy, Metric.nhds_basis_closedBall.tendsto_right_iff.1 this ε hε] with s h1 h2
  rw [mem_closedBall_iff_norm] at h2 ⊢
  simpa using sub_le' (add_le' (k _ h1) h2) (k y hy.le)

end Disc
end ArtinSoluble.C.Rec
