import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Analysis
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.AbstractStatement
section
open Filter Topology Set Complex
noncomputable section
namespace CyclicBaseChange.L
open PhragmenLindelofStrip

theorem pL : PhragmenLindelofBound₂ := by
  intro R hR
  refine ⟨R + 10, fun g K D hg hP hK hD hb s hs => ?_⟩
  have hR7 : (7 : ℝ) ≤ R := by exact_mod_cast hR
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hs' : ‖s - 2‖ ≤ 5 := by simpa [dist_eq_norm] using hs
  have hre : |s.re - 2| ≤ 5 := by
    have := (Complex.abs_re_le_norm (s - 2)).trans hs'
    simpa using this
  obtain ⟨l, u⟩ := abs_le.1 hre
  have hD2 : (2 : ℝ) ^ D ≤ K :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) D).trans hD
  have h := strip (R := (R : ℝ)) (by linarith) g D hg hP (by linarith) hD2 hb
    (s := s) (by linarith) (by linarith)
  have hw : ‖s + (((R : ℝ) + 1 : ℝ) : ℂ)‖ ≤ ((R + 8 : ℕ) : ℝ) := by
    have e : s + (((R : ℝ) + 1 : ℝ) : ℂ) = (s - 2) + (((R : ℝ) + 3 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    push_cast
    linarith
  have h3 : ((R + 8 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (R + 8) := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have h4 : ‖s + (((R : ℝ) + 1 : ℝ) : ℂ)‖ ^ D ≤ K ^ (R + 8) := by
    calc ‖s + (((R : ℝ) + 1 : ℝ) : ℂ)‖ ^ D ≤ ((3 : ℝ) ^ (R + 8)) ^ D :=
          pow_le_pow_left₀ (norm_nonneg _) (hw.trans h3) D
      _ = ((3 : ℝ) ^ D) ^ (R + 8) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ K ^ (R + 8) := pow_le_pow_left₀ (by positivity) hD _
  calc ‖g s‖ ≤ K ^ 2 * ‖s + (((R : ℝ) + 1 : ℝ) : ℂ)‖ ^ D := h
    _ ≤ K ^ 2 * K ^ (R + 8) := by gcongr
    _ = K ^ (R + 10) := by rw [← pow_add]; congr 1; ring

theorem core (j : Jen) (p : PhragmenLindelofBound₂) : Core := by
  intro R hR
  obtain ⟨A, hA⟩ := p R hR
  obtain ⟨A0, hA0, hJ⟩ := j
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = A0 * ((A : ℝ) + 1) := ⟨_, rfl⟩
  have hB : 0 < B := by rw [hBdef]; positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (2 * B + 1) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]; linarith
  have hδB : δ * (2 * B + 1) = 1 := by
    rw [hδdef]; field_simp
  refine ⟨δ / 8, by positivity, fun g h K β D hg hh hP hK hD hb h2 hn hAnt hf => ?_⟩
  by_contra hlt
  push Not at hlt
  have hL : 1 ≤ Real.log K := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log K := ⟨_, rfl⟩
  rw [← hLdef] at hL hlt
  have hL0 : 0 < L := by linarith
  have hβ1 : β ≤ 1 := by
    by_contra hc
    push Not at hc
    refine hn β (by simpa using hc) ?_
    rw [hf]
    simp
  have hcL : δ / 8 / L ≤ 1 / 4 := by
    rw [div_le_iff₀ hL0]
    nlinarith
  have hβ34 : 3 / 4 ≤ β := by linarith
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = δ / L := ⟨_, rfl⟩
  have hy : 0 < y := by rw [hydef]; positivity
  have hyL : y * L = δ := by rw [hydef]; field_simp
  have hy1 : y ≤ 1 := by
    rw [hydef, div_le_one hL0]; linarith
  have hc8 : δ / 8 / L = y / 8 := by rw [hydef]; ring
  rw [hc8] at hlt
  have hσ1 : 1 < 1 + y := by linarith
  have hσ2 : 1 + y ≤ 2 := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hbound : ∀ s ∈ Metric.closedBall (2 : ℂ) 5, ‖g s‖ ≤ K ^ (A + 1) := fun s hs =>
    (hA g K D hg hP hK hD hb s hs).trans (pow_le_pow_right₀ hK1 (Nat.le_succ A))
  have hM : 3 ≤ K ^ (A + 1) :=
    hK.trans (le_self_pow₀ hK1 (Nat.succ_ne_zero A))
  have hjen := hJ g h (K ^ (A + 1)) β (1 + y) 4 hg hh hM hbound h2 hn hf hβ34 hβ1 hσ1 hσ2
  have hld := ld g hg hn hAnt (1 + y) hσ1
  have hlog : A0 * Real.log (K ^ (A + 1)) = B * L := by
    rw [Real.log_pow, hBdef, hLdef]; push_cast; ring
  rw [hlog] at hjen
  have e1 : 1 + y - 1 = y := by ring
  rw [e1] at hld
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = 1 + y - β := ⟨_, rfl⟩
  rw [← hxdef] at hjen
  have hx : 0 < x := by rw [hxdef]; linarith
  have hxy : x < 9 / 8 * y := by rw [hxdef]; linarith
  have hj2 : 4 / x ≤ 3 / y + B * L := by
    have : (((4 : ℕ) : ℝ)) / x = 4 / x := by norm_num
    rw [this] at hjen
    linarith
  have hBy : B * L < 1 / 2 / y := by
    rw [lt_div_iff₀ hy]
    have : B * L * y = B * δ := by rw [← hyL]; ring
    rw [this]
    nlinarith
  have h5 : 4 / x < 7 / 2 / y := by
    have : 7 / 2 / y = 3 / y + 1 / 2 / y := by ring
    linarith
  rw [div_lt_div_iff₀ hx hy] at h5
  nlinarith

end CyclicBaseChange.L

end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace TensorTopShiftCount

theorem tens_add_l (s s' t : Multiset ℂ) : tens (s + s') t = tens s t + tens s' t := by
  simp [tens, Multiset.add_bind]
theorem tens_add_r (s t t' : Multiset ℂ) : tens s (t + t') = tens s t + tens s t' := by
  simp [tens, Multiset.map_add, Multiset.bind_add]
theorem multiset_conj_add (s t : Multiset ℂ) : cj (s + t) = cj s + cj t := by simp [cj, Multiset.map_add]
theorem card_tens (s t : Multiset ℂ) : (tens s t).card = s.card * t.card := by
  simp [tens, Multiset.card_bind]
theorem card_sc (c : ℂ) (t : Multiset ℂ) : (sc c t).card = t.card := by simp [sc]
theorem card_multiset_conj (t : Multiset ℂ) : (cj t).card = t.card := by simp [cj]
theorem lev_add (s t : Multiset ℂ) (r : ℝ) : lev (s + t) r = lev s r + lev t r := by
  simp [lev, Multiset.filter_add, Multiset.map_add]
theorem lev_zero (r : ℝ) : lev 0 r = 0 := by simp [lev]
theorem lev_bind {β : Type} (M : Multiset β) (f : β → Multiset ℂ) (r : ℝ) :
    lev (M.bind f) r = M.bind fun b => lev (f b) r := by
  induction M using Multiset.induction_on with
  | empty => simp [lev_zero]
  | cons b M ih => simp [lev_add, ih]
theorem lev_sc {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (T : Multiset ℂ) :
    lev (sc (c : ℂ) T) (c * r) = lev T r := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [lev, sc, Multiset.filter_map, Multiset.map_map, Function.comp_def]
  have : (T.filter fun a => ‖(c : ℂ) * a‖ = c * r) = T.filter fun a => ‖a‖ = r := by
    apply Multiset.filter_congr
    intro a _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact ⟨fun h => mul_left_cancel₀ hc.ne' h, fun h => by rw [h]⟩
  rw [this]
  apply Multiset.map_congr rfl
  intro a _
  push_cast
  field_simp
theorem lev_eq_zero {T : Multiset ℂ} {r : ℝ} (h : ∀ a ∈ T, ‖a‖ ≠ r) : lev T r = 0 := by
  have : T.filter (fun a => ‖a‖ = r) = 0 := Multiset.filter_eq_nil.2 h
  simp [lev, this]
theorem unitNorm_normLevel {T : Multiset ℂ} {r : ℝ} (hr : 0 < r) : IsUnitaryMultiset (lev T r) := by
  intro z hz
  simp only [lev, Multiset.mem_map, Multiset.mem_filter] at hz
  obtain ⟨a, ⟨_, ha⟩, rfl⟩ := hz
  rw [norm_div, ha, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
theorem sc_lev {T : Multiset ℂ} {r : ℝ} (hr : 0 < r) : sc (r : ℂ) (lev T r) = T.filter fun a => ‖a‖ = r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [lev, sc, Multiset.map_map, Function.comp_def]
  conv_rhs => rw [← Multiset.map_id (T.filter fun a => ‖a‖ = r)]
  apply Multiset.map_congr rfl
  intro a _
  simp only [id]
  field_simp
def IsConjInverseClosed (T : Multiset ℂ) : Prop := cj T = T.map (·⁻¹)
theorem map_conj_inv_eq_self {T : Multiset ℂ} (h : IsConjInverseClosed T) : T.map (fun z => (conj z)⁻¹) = T := by
  have : (cj T).map (·⁻¹) = (T.map (·⁻¹)).map (·⁻¹) := by rw [show cj T = _ from h]
  simpa [cj, Multiset.map_map, Function.comp_def] using this
theorem conj_inv_mem_of_isConjInverseClosed {T : Multiset ℂ} (h : IsConjInverseClosed T) {a : ℂ} (ha : a ∈ T) : (conj a)⁻¹ ∈ T := by
  rw [← map_conj_inv_eq_self h]; exact Multiset.mem_map_of_mem _ ha
theorem lev_inv {T : Multiset ℂ} (h : IsConjInverseClosed T) {a : ℝ} (ha : 0 < a) : lev T a⁻¹ = lev T a := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  conv_lhs => rw [← map_conj_inv_eq_self h]
  simp only [lev, Multiset.filter_map, Multiset.map_map, Function.comp_def]
  have : (T.filter fun z => ‖(conj z)⁻¹‖ = a⁻¹) = T.filter fun z => ‖z‖ = a := by
    apply Multiset.filter_congr
    intro z _
    rw [norm_inv, Complex.norm_conj, inv_inj]
  rw [this]
  apply Multiset.map_congr rfl
  intro z hz
  have hz' := (Multiset.mem_filter.1 hz).2
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz'; exact ha.ne hz'
  have hcz : conj z ≠ 0 := by simpa using hz0
  have hzz : z * conj z = (a : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz']; push_cast; ring
  push_cast
  field_simp
  linear_combination -hzz
theorem multiset_powerSum_add (s t : Multiset ℂ) (m : ℕ) : pw (s + t) m = pw s m + pw t m := by
  simp [pw, Multiset.map_add]
theorem multiset_powerSum_scale (c : ℂ) (t : Multiset ℂ) (m : ℕ) : pw (sc c t) m = c ^ m * pw t m := by
  induction t using Multiset.induction_on with
  | empty => simp [pw, sc]
  | cons a t ih =>
    simp only [pw, sc, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih, mul_pow]; ring
theorem norm_multiset_powerSum_le {T : Multiset ℂ} {b : ℝ} (hb : 0 ≤ b) (m : ℕ) (h : ∀ a ∈ T, ‖a‖ ≤ b) :
    ‖pw T m‖ ≤ T.card * b ^ m := by
  induction T using Multiset.induction_on with
  | empty => simp [pw]
  | cons a t ih =>
    have h1 := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    have h2 : ‖a ^ m‖ ≤ b ^ m := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h a (Multiset.mem_cons_self a t)) m
    simp only [pw, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at h1 ⊢
    push_cast
    have := norm_add_le (a ^ m) (t.map (· ^ m)).sum
    linarith
theorem norm_pw_lev_sq_le_of_norm_le {T : Multiset ℂ} {R b : ℝ} (hR : 0 < R) (hb : 0 ≤ b) (j : ℕ) (hn : ∀ a ∈ T, ‖a‖ = R ∨ ‖a‖ ≤ b) :
    (R ^ j) ^ 2 * ‖pw (lev T R) j‖ ^ 2 ≤ 2 * ‖pw T j‖ ^ 2 + 2 * ((T.card : ℝ) * b ^ j) ^ 2 := by
  have h1 := Multiset.filter_add_not (fun z => ‖z‖ = R) T
  rw [← sc_lev hR] at h1
  have h2 : pw T j = (R : ℂ) ^ j * pw (lev T R) j + pw (T.filter fun z => ¬ ‖z‖ = R) j := by
    conv_lhs => rw [← h1]
    rw [multiset_powerSum_add, multiset_powerSum_scale]
  have h3 : ‖pw (T.filter fun z => ¬ ‖z‖ = R) j‖ ≤ T.card * b ^ j := by
    refine (norm_multiset_powerSum_le hb j ?_).trans ?_
    · intro a ha
      have := Multiset.mem_filter.1 ha
      rcases hn a this.1 with h4 | h4
      · exact absurd h4 this.2
      · exact h4
    · have : ((T.filter fun z => ¬ ‖z‖ = R).card : ℝ) ≤ T.card := by
        exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)
      exact mul_le_mul_of_nonneg_right this (by positivity)
  have h4 : R ^ j * ‖pw (lev T R) j‖ ≤ ‖pw T j‖ + T.card * b ^ j := by
    have h5 : (R : ℂ) ^ j * pw (lev T R) j = pw T j - pw (T.filter fun z => ¬ ‖z‖ = R) j := by rw [h2]; ring
    have h6 : ‖(R : ℂ) ^ j * pw (lev T R) j‖ = R ^ j * ‖pw (lev T R) j‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [← h6, h5]
    exact (norm_sub_le _ _).trans (by linarith)
  have h7 : 0 ≤ R ^ j * ‖pw (lev T R) j‖ := by positivity
  have h8 : (0 : ℝ) ≤ ‖pw T j‖ := norm_nonneg _
  have h9 : (0 : ℝ) ≤ (T.card : ℝ) * b ^ j := by positivity
  have h10 := mul_self_le_mul_self h7 h4
  nlinarith [sq_nonneg (‖pw T j‖ - (T.card : ℝ) * b ^ j)]
theorem rpow_exponent_eq_of_one_lt {Q x y : ℝ} (hQ : 1 < Q) (h : Q ^ x = Q ^ y) : x = y :=
  (Real.strictMono_rpow_of_base_gt_one hQ).injective h
theorem card_lev_le (T : Multiset ℂ) (r : ℝ) : (lev T r).card ≤ T.card := by
  simpa [lev] using Multiset.card_le_card (Multiset.filter_le _ _)
theorem card_lev {T : Multiset ℂ} {X : Multiset ℝ} {Q : ℝ} (f : ℝ) (hQ : 1 < Q)
    (h : T.map (‖·‖) = X.map (Q ^ ·)) : (lev T (Q ^ f)).card = X.count f := by
  have h1 : (lev T (Q ^ f)).card = (T.map (‖·‖)).countP (· = Q ^ f) := by
    rw [Multiset.countP_map]; simp [lev]
  rw [h1, h, Multiset.countP_map, Multiset.count_eq_card_filter_eq]
  congr 1
  apply Multiset.filter_congr
  intro x _
  exact ⟨fun g => (rpow_exponent_eq_of_one_lt hQ g).symm, fun g => by rw [g]⟩
theorem lev_split {T : Multiset ℂ} (hc : IsConjInverseClosed T) {r : ℝ} (hr : 1 < r) :
    ∃ W, T = sc (r : ℂ) (lev T r) + W + sc ((r⁻¹ : ℝ) : ℂ) (lev T r) ∧ ∀ a ∈ W, (conj a)⁻¹ ∈ W := by
  have hr0 : 0 < r := by linarith
  have hne : r⁻¹ ≠ r := by
    intro h
    have := inv_lt_one_of_one_lt₀ hr
    linarith
  refine ⟨(T.filter fun z => ¬ ‖z‖ = r).filter fun z => ¬ ‖z‖ = r⁻¹, ?_, ?_⟩
  · have h1 := Multiset.filter_add_not (fun z => ‖z‖ = r) T
    have h2 := Multiset.filter_add_not (fun z => ‖z‖ = r⁻¹) (T.filter fun z => ¬ ‖z‖ = r)
    have h3 : ((T.filter fun z => ¬ ‖z‖ = r).filter fun z => ‖z‖ = r⁻¹) = T.filter fun z => ‖z‖ = r⁻¹ := by
      rw [Multiset.filter_filter]
      apply Multiset.filter_congr
      intro z _
      exact ⟨fun g => g.1, fun g => ⟨g, by rw [g]; exact hne⟩⟩
    have h4 : sc ((r⁻¹ : ℝ) : ℂ) (lev T r) = T.filter fun z => ‖z‖ = r⁻¹ := by
      rw [← lev_inv hc hr0]; exact sc_lev (inv_pos.2 hr0)
    rw [sc_lev hr0, h4, ← h3]
    conv_lhs => rw [← h1, ← h2]
    abel
  · intro a ha
    simp only [Multiset.mem_filter] at ha ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha
    refine ⟨⟨conj_inv_mem_of_isConjInverseClosed hc h1, ?_⟩, ?_⟩
    · rw [norm_inv, Complex.norm_conj]
      intro g; apply h3; rw [← g, inv_inv]
    · rw [norm_inv, Complex.norm_conj, inv_inj]; exact h2
theorem two_le {T : Multiset ℂ} (hc : IsConjInverseClosed T) {r : ℝ} (hr : 1 < r) : 2 * (lev T r).card ≤ T.card := by
  obtain ⟨W, h, _⟩ := lev_split hc hr
  have := congrArg Multiset.card h
  simp only [Multiset.card_add, card_sc] at this
  omega
theorem sh6 {T : Multiset ℂ} (hc : IsConjInverseClosed T) {r : ℝ} (hr : 1 < r) (h6 : T.card = 2 * (lev T r).card) :
    T = sc (r : ℂ) (lev T r) + 0 + sc ((r⁻¹ : ℝ) : ℂ) (lev T r) := by
  obtain ⟨W, h, _⟩ := lev_split hc hr
  have h1 := congrArg Multiset.card h
  simp only [Multiset.card_add, card_sc] at h1
  have h2 : W = 0 := Multiset.card_eq_zero.1 (by omega)
  rw [h2] at h; exact h
theorem sh7 {T : Multiset ℂ} (hc : IsConjInverseClosed T) {r : ℝ} (hr : 1 < r) (h0 : ∀ a ∈ T, a ≠ 0)
    (h7 : T.card = 2 * (lev T r).card + 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ T = sc (r : ℂ) (lev T r) + {u} + sc ((r⁻¹ : ℝ) : ℂ) (lev T r) := by
  obtain ⟨W, h, hW⟩ := lev_split hc hr
  have h1 := congrArg Multiset.card h
  simp only [Multiset.card_add, card_sc] at h1
  obtain ⟨u, rfl⟩ := Multiset.card_eq_one.1 (show W.card = 1 by omega)
  refine ⟨u, ?_, h⟩
  have h2 := hW u (Multiset.mem_singleton_self u)
  rw [Multiset.mem_singleton] at h2
  have h3 : ‖u‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    apply h0; rw [h]; simp
  have h4 : ‖u‖⁻¹ = ‖u‖ := by
    have := congrArg norm h2
    rwa [norm_inv, Complex.norm_conj] at this
  have h5 : ‖u‖ * ‖u‖ = 1 := by
    nth_rewrite 1 [← h4]
    exact inv_mul_cancel₀ h3
  nlinarith [norm_nonneg u]
theorem mem_tens {s s' : Multiset ℂ} {z : ℂ} (hz : z ∈ tens s (cj s')) : ∃ a ∈ s, ∃ b ∈ s', ‖z‖ = ‖a‖ * ‖b‖ := by
  simp only [tens, cj, Multiset.mem_bind, Multiset.mem_map] at hz
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := hz
  exact ⟨a, ha, b, hb, by simp⟩
theorem norm_eq_of_mem_scale_unitNorm {c : ℝ} (hc : 0 < c) {W : Multiset ℂ} (hW : IsUnitaryMultiset W) {z : ℂ} (hz : z ∈ sc (c : ℂ) W) : ‖z‖ = c := by
  simp only [sc, Multiset.mem_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  rw [norm_mul, hW u hu, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_one]
theorem lev_gap {S W : Multiset ℂ} {x : ℝ} (hx : 0 < x) (hS : ∀ a ∈ S, ‖a‖ = x) (hW : ∀ a ∈ W, ‖a‖ < x) :
    (lev (tens (S + W) (cj (S + W))) (x * x)).card ≤ S.card * S.card := by
  have h1 : lev (tens S (cj W)) (x * x) = 0 := lev_eq_zero fun z hz => by
    obtain ⟨a, ha, b, hb, h⟩ := mem_tens hz
    rw [h, hS a ha]
    exact (mul_lt_mul_of_pos_left (hW b hb) hx).ne
  have h2 : lev (tens W (cj S)) (x * x) = 0 := lev_eq_zero fun z hz => by
    obtain ⟨a, ha, b, hb, h⟩ := mem_tens hz
    rw [h, hS b hb]
    exact (mul_lt_mul_of_pos_right (hW a ha) hx).ne
  have h3 : lev (tens W (cj W)) (x * x) = 0 := lev_eq_zero fun z hz => by
    obtain ⟨a, ha, b, hb, h⟩ := mem_tens hz
    rw [h]
    have := mul_lt_mul'' (hW a ha) (hW b hb) (norm_nonneg _) (norm_nonneg _)
    exact this.ne
  rw [multiset_conj_add, tens_add_l, tens_add_r, tens_add_r, lev_add, lev_add, lev_add, h1, h2, h3]
  simp only [add_zero]
  refine (card_lev_le _ _).trans ?_
  rw [card_tens, card_multiset_conj]
theorem lev_top {U : Multiset ℂ} {u : ℂ} {x : ℝ} (hx : 1 < x) (hU : IsUnitaryMultiset U) (hu : ‖u‖ = 1) (hc : U.card = 3) :
    (lev (tens (sc (x : ℂ) U + {u} + sc ((x⁻¹ : ℝ) : ℂ) U) (cj (sc (x : ℂ) U + {u} + sc ((x⁻¹ : ℝ) : ℂ) U))) (x * x)).card ≤ 9 := by
  have hx0 : 0 < x := by linarith
  rw [add_assoc]
  refine (lev_gap hx0 (fun a ha => norm_eq_of_mem_scale_unitNorm hx0 hU ha) ?_).trans ?_
  · intro a ha
    rcases Multiset.mem_add.1 ha with h | h
    · rw [Multiset.mem_singleton.1 h, hu]; exact hx
    · rw [norm_eq_of_mem_scale_unitNorm (inv_pos.2 hx0) hU h]
      have := inv_lt_one_of_one_lt₀ hx
      linarith
  · rw [card_sc, hc]
theorem norm_t {U : Multiset ℂ} {u : ℂ} {x y : ℝ} (hx : 1 ≤ x) (hy : 0 < y) (hyx : y ≤ x) (hU : IsUnitaryMultiset U) (hu : ‖u‖ = 1) {a : ℂ}
    (ha : a ∈ sc (x : ℂ) U + {u} + sc (y : ℂ) U) : ‖a‖ ≤ x := by
  have hx0 : 0 < x := by linarith
  rcases Multiset.mem_add.1 ha with h | h
  · rcases Multiset.mem_add.1 h with h | h
    · exact (norm_eq_of_mem_scale_unitNorm hx0 hU h).le
    · rw [Multiset.mem_singleton.1 h, hu]; exact hx
  · rw [norm_eq_of_mem_scale_unitNorm hy hU h]; exact hyx
theorem pt1 {U : Multiset ℂ} {u : ℂ} {x y : ℝ} (hx : 72 ≤ x) (hy : 0 ≤ y) (hu : ‖u‖ = 1)
    (hg : 1 / 36 ≤ ‖pw U 1‖) : x ^ 2 ≤ 5184 * ‖pw (sc (x : ℂ) U + {u} + sc (y : ℂ) U) 1‖ ^ 2 := by
  have h1 : pw (sc (x : ℂ) U + {u} + sc (y : ℂ) U) 1 = ((x + y : ℝ) : ℂ) * pw U 1 + u := by
    rw [multiset_powerSum_add, multiset_powerSum_add, multiset_powerSum_scale, multiset_powerSum_scale]; simp [pw]; ring
  rw [h1]
  have h2 : ‖((x + y : ℝ) : ℂ) * pw U 1‖ = (x + y) * ‖pw U 1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h3 : ‖((x + y : ℝ) : ℂ) * pw U 1‖ ≤ ‖((x + y : ℝ) : ℂ) * pw U 1 + u‖ + ‖u‖ := by
    simpa using norm_sub_le (((x + y : ℝ) : ℂ) * pw U 1 + u) u
  rw [h2, hu] at h3
  have h4 : x * (1 / 36) ≤ (x + y) * ‖pw U 1‖ :=
    mul_le_mul (by linarith) hg (by norm_num) (by linarith)
  have h5 : x / 72 ≤ ‖((x + y : ℝ) : ℂ) * pw U 1 + u‖ := by linarith
  have h6 : 0 ≤ x / 72 := by linarith
  have h7 := mul_self_le_mul_self h6 h5
  nlinarith
theorem pt3 {U : Multiset ℂ} {u : ℂ} {x y Q : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hu : ‖u‖ = 1)
    (hU : IsUnitaryMultiset U) (hc : U.card = 3) (h5 : 5 / 2 ≤ ‖pw U 3‖) (hQ : 8 ≤ Q) (hxQ : Q ≤ x ^ 3) :
    4 * Q ^ 2 ≤ ‖pw (sc (x : ℂ) U + {u} + sc (y : ℂ) U) 3‖ ^ 2 := by
  have h1 : pw (sc (x : ℂ) U + {u} + sc (y : ℂ) U) 3 = (x : ℂ) ^ 3 * pw U 3 + (u ^ 3 + (y : ℂ) ^ 3 * pw U 3) := by
    rw [multiset_powerSum_add, multiset_powerSum_add, multiset_powerSum_scale, multiset_powerSum_scale]; simp [pw]; ring
  rw [h1]
  have h2 : ‖(x : ℂ) ^ 3 * pw U 3‖ = x ^ 3 * ‖pw U 3‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have h3 : ‖pw U 3‖ ≤ 3 := by
    have := norm_multiset_powerSum_le (T := U) zero_le_one 3 (fun a ha => (hU a ha).le)
    rw [hc] at this; simpa using this
  have h4 : ‖u ^ 3 + (y : ℂ) ^ 3 * pw U 3‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, hu, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy]
    have : y ^ 3 ≤ 1 := pow_le_one₀ hy hy1
    have h6 : y ^ 3 * ‖pw U 3‖ ≤ 1 * 3 := mul_le_mul this h3 (norm_nonneg _) (by norm_num)
    norm_num; linarith
  have h6 : ‖(x : ℂ) ^ 3 * pw U 3‖ ≤ ‖(x : ℂ) ^ 3 * pw U 3 + (u ^ 3 + (y : ℂ) ^ 3 * pw U 3)‖ + ‖u ^ 3 + (y : ℂ) ^ 3 * pw U 3‖ := by
    have := norm_sub_le ((x : ℂ) ^ 3 * pw U 3 + (u ^ 3 + (y : ℂ) ^ 3 * pw U 3)) (u ^ 3 + (y : ℂ) ^ 3 * pw U 3)
    rwa [add_sub_cancel_right] at this
  rw [h2] at h6
  have h7 : x ^ 3 * (5 / 2) ≤ x ^ 3 * ‖pw U 3‖ := mul_le_mul_of_nonneg_left h5 (by positivity)
  have h8 : 2 * Q ≤ ‖(x : ℂ) ^ 3 * pw U 3 + (u ^ 3 + (y : ℂ) ^ 3 * pw U 3)‖ := by linarith
  have h9 := mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 2 * Q) h8
  nlinarith
end TensorTopShiftCount
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace TensorTopShiftCount
theorem exists_gap (X : Multiset ℝ) (f : ℝ) (h : ∀ x ∈ X, x ≤ f) : ∃ f' < f, ∀ x ∈ X, x = f ∨ x ≤ f' := by
  induction X using Multiset.induction_on with
  | empty => exact ⟨f - 1, by linarith, by simp⟩
  | cons a X ih =>
    obtain ⟨f', h1, h2⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rcases (h a (Multiset.mem_cons_self a X)).lt_or_eq with h3 | h3
    · refine ⟨max f' a, max_lt h1 h3, fun x hx => ?_⟩
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact Or.inr (le_max_right _ _)
      · exact (h2 x hx).imp id fun g => g.trans (le_max_left _ _)
    · refine ⟨f', h1, fun x hx => ?_⟩
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact Or.inl h3
      · exact h2 x hx
theorem exists_top (X : Multiset ℝ) (h : X ≠ 0) : ∃ f ∈ X, ∀ x ∈ X, x ≤ f := by
  have hn : X.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
    exact ⟨a, Multiset.mem_toFinset.2 ha⟩
  obtain ⟨f, h1, h2⟩ := Finset.exists_max_image X.toFinset id hn
  exact ⟨f, Multiset.mem_toFinset.1 h1, fun x hx => h2 x (Multiset.mem_toFinset.2 hx)⟩
theorem filter_card_le {β : Type} (Y : Multiset β) (p : β → Prop) (h : β → ℕ) (hp : ∀ b ∈ Y, p b → 3 ≤ h b) :
    3 * (Y.filter p).card ≤ (Y.map h).sum := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons b Y ih =>
    have h1 := ih fun c hc => hp c (Multiset.mem_cons_of_mem hc)
    by_cases hb : p b
    · have := hp b (Multiset.mem_cons_self b Y) hb
      rw [Multiset.filter_cons_of_pos _ hb]
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
    · rw [Multiset.filter_cons_of_neg _ hb]
      simp only [Multiset.map_cons, Multiset.sum_cons]
      omega
variable (A : Sys)
theorem q1 (v : A.P) : 1 < A.q v := by have := A.plc.1 v; linarith
theorem q0 (v : A.P) : 0 < A.q v := by have := A.plc.1 v; linarith
theorem J_nonneg {φ : A.P → ℝ} (h : ∀ v, 0 ≤ φ v) (v : A.P) : 0 ≤ A.J φ v := by
  unfold Sys.J; split_ifs
  · exact h v
  · exact le_rfl
theorem rp2 {Q : ℝ} (hQ : 0 < Q) (c d : ℝ) : (Q ^ c) ^ 2 * Q ^ d = Q ^ (2 * c + d) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le, ← Real.rpow_add hQ]; congr 1; push_cast; ring
theorem trans {ψ χ : A.P → ℝ} {c c' C K : ℝ} (hcc : c' < c) (hK : 0 ≤ K) (hψ : ∀ v, 0 ≤ ψ v)
    (hS : Summable fun v => A.J χ v * A.q v ^ (-(1 + 2 * c)))
    (hb : ∀ᶠ v in cofinite, (A.q v ^ c) ^ 2 * ψ v ≤ C * χ v + K * (A.q v ^ c') ^ 2) :
    Summable fun v => A.J ψ v * A.q v ^ (-1 : ℝ) := by
  have hP := A.plc.2 (1 + 2 * (c - c')) (by linarith)
  refine Summable.of_norm_bounded_eventually ((hS.mul_left C).add (hP.mul_left K)) ?_
  filter_upwards [hb] with v hv
  have hQ := q0 A v
  have e1 : (A.q v ^ c) ^ 2 * A.q v ^ (-(1 + 2 * c)) = A.q v ^ (-1 : ℝ) := by
    rw [rp2 hQ]; congr 1; ring
  have e2 : (A.q v ^ c') ^ 2 * A.q v ^ (-(1 + 2 * c)) = A.q v ^ (-(1 + 2 * (c - c'))) := by
    rw [rp2 hQ]; congr 1; ring
  have hw : 0 < A.q v ^ (-(1 + 2 * c)) := Real.rpow_pos_of_pos hQ _
  rw [Real.norm_of_nonneg (mul_nonneg (J_nonneg A hψ v) (Real.rpow_pos_of_pos hQ _).le)]
  unfold Sys.J
  split_ifs
  · have h1 := mul_le_mul_of_nonneg_right hv hw.le
    calc ψ v * A.q v ^ (-1 : ℝ) = (A.q v ^ c) ^ 2 * ψ v * A.q v ^ (-(1 + 2 * c)) := by rw [← e1]; ring
      _ ≤ (C * χ v + K * (A.q v ^ c') ^ 2) * A.q v ^ (-(1 + 2 * c)) := h1
      _ = C * (χ v * A.q v ^ (-(1 + 2 * c))) + K * A.q v ^ (-(1 + 2 * (c - c'))) := by rw [← e2]; ring
  · simp only [zero_mul, mul_zero, zero_add]
    exact mul_nonneg hK (Real.rpow_pos_of_pos hQ _).le
theorem log3 {P : Type} {q : P → ℝ} (hq : ∀ v, 2 ≤ q v) {φ D β : P → ℝ}
    (hφ : Mean q φ 1 (1 / 2))
    (hD : ∀ s : ℝ, 1 < s → Summable fun v => D v * q v ^ (-(3 * s)))
    (hD2 : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), ∑' v, D v * q v ^ (-(3 * s)) ≤ 7 / 4 * Real.log (s - 1)⁻¹)
    (hβ : Summable fun v => β v * q v ^ (-1 : ℝ)) (hβ0 : ∀ v, 0 ≤ β v)
    (hpt : ∀ v, 4 * q v ^ 2 * φ v ≤ D v + 4 * q v ^ 2 * β v) : False := by
  have hs1 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (1 : ℝ) < s := hs
      show 0 < s - 1
      linarith
  have hL : Tendsto (fun s : ℝ => Real.log (s - 1)⁻¹) (𝓝[>] 1) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hs1)
  have h3 : Tendsto (fun s : ℝ => 3 * s - 2) (𝓝[>] 1) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => 3 * s - 2) (𝓝 1) (𝓝 (3 * 1 - 2)) :=
        ((continuous_const.mul continuous_id).sub continuous_const).tendsto 1
      norm_num at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have : 1 < s := hs
      show 1 < 3 * s - 2
      linarith
  have ev1 : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), (15 / 32 : ℝ) <
      (∑' v, φ v * q v ^ (-(3 * s - 2))) / Real.log (3 * s - 2 - 1)⁻¹ :=
    (hφ.2.comp h3).eventually (lt_mem_nhds (by norm_num))
  set c := ∑' v, β v * q v ^ (-1 : ℝ) with hc
  have hc0 : 0 ≤ c := tsum_nonneg fun v =>
    mul_nonneg (hβ0 v) (Real.rpow_pos_of_pos (by linarith [hq v]) _).le
  have ev2 := hL.eventually_gt_atTop (8 * (4 * c + 2 * Real.log 3 + 1))
  obtain ⟨s, e1, e2, e3, hs⟩ := (ev1.and (ev2.and (hD2.and self_mem_nhdsWithin))).exists
  have hs : 1 < s := hs
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog : Real.log (3 * s - 2 - 1)⁻¹ = Real.log (s - 1)⁻¹ - Real.log 3 := by
    have h5 : 3 * s - 2 - 1 = 3 * (s - 1) := by ring
    have h6 : s - 1 ≠ 0 := (sub_pos.2 hs).ne'
    rw [h5, mul_inv, Real.log_mul (by norm_num) (inv_ne_zero h6), Real.log_inv 3]
    ring
  rw [hlog] at e1
  have hpos : 0 < Real.log (s - 1)⁻¹ - Real.log 3 := by linarith
  have e1' := (lt_div_iff₀ hpos).1 e1
  have hσ : 1 < 3 * s - 2 := by linarith
  have Sa := hφ.1 _ hσ
  have term : ∀ v, 4 * (φ v * q v ^ (-(3 * s - 2))) ≤ D v * q v ^ (-(3 * s)) + 4 * (β v * q v ^ (-1 : ℝ)) := by
    intro v
    have hQ : 0 < q v := by linarith [hq v]
    have e : q v ^ 2 * q v ^ (-(3 * s)) = q v ^ (-(3 * s - 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hQ]; congr 1; push_cast; ring
    have hw : 0 < q v ^ (-(3 * s)) := Real.rpow_pos_of_pos hQ _
    have h1 := mul_le_mul_of_nonneg_right (hpt v) hw.le
    have h2 : q v ^ (-(3 * s - 2)) ≤ q v ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hq v]) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h2 (hβ0 v)
    calc 4 * (φ v * q v ^ (-(3 * s - 2))) = 4 * q v ^ 2 * φ v * q v ^ (-(3 * s)) := by rw [← e]; ring
      _ ≤ (D v + 4 * q v ^ 2 * β v) * q v ^ (-(3 * s)) := h1
      _ = D v * q v ^ (-(3 * s)) + 4 * (β v * q v ^ (-(3 * s - 2))) := by rw [← e]; ring
      _ ≤ _ := by linarith
  have hle := Summable.tsum_le_tsum term (Sa.mul_left 4) ((hD s hs).add (hβ.mul_left 4))
  rw [tsum_mul_left, Summable.tsum_add (hD s hs) (hβ.mul_left 4), tsum_mul_left] at hle
  linarith
theorem x_le [Infinite A.P] {T : A.P → Multiset ℂ} {X : Multiset ℝ} {f : ℝ}
    (hX : ∀ᶠ v in cofinite, (T v).map (‖·‖) = X.map (A.q v ^ ·)) (hB : Bd A.q T f) : ∀ x ∈ X, x ≤ f := by
  intro x hx
  obtain ⟨v, h1, h2⟩ := (hX.and hB).exists
  have h3 : A.q v ^ x ∈ (T v).map (‖·‖) := by rw [h1]; exact Multiset.mem_map_of_mem _ hx
  obtain ⟨a, ha, h4⟩ := Multiset.mem_map.1 h3
  have h5 := h2 a ha
  rw [h4] at h5
  exact (Real.rpow_le_rpow_left_iff (q1 A v)).1 h5
theorem mem_x {T : Multiset ℂ} {X : Multiset ℝ} {Q : ℝ} (hv : T.map (‖·‖) = X.map (Q ^ ·)) {a : ℂ} (ha : a ∈ T) :
    ∃ x ∈ X, ‖a‖ = Q ^ x := by
  have h3 : ‖a‖ ∈ X.map (Q ^ ·) := by rw [← hv]; exact Multiset.mem_map_of_mem _ ha
  obtain ⟨x, hx, h4⟩ := Multiset.mem_map.1 h3
  exact ⟨x, hx, h4.symm⟩
theorem bd_of_le {T : A.P → Multiset ℂ} {X : Multiset ℝ} {f : ℝ}
    (hX : ∀ᶠ v in cofinite, (T v).map (‖·‖) = X.map (A.q v ^ ·)) (h : ∀ x ∈ X, x ≤ f) : Bd A.q T f := by
  filter_upwards [hX] with v hv a ha
  obtain ⟨x, hx, h3⟩ := mem_x hv ha
  rw [h3]
  exact Real.rpow_le_rpow_of_exponent_le (q1 A v).le (h x hx)
theorem inf (h1 : MeanC) (h2 : MeanA) (A : Sys) : Infinite A.P := by
  by_contra hf
  rw [not_infinite_iff_finite] at hf
  have hm := (h2 A).2.1
  obtain ⟨-, -, -, h4, -, -, h7, -⟩ := h1 A.P A.q A.plc (A.J fun _ => 1) (A.J fun _ => 1) 1 (1 / 2) 0
  have hz := h7 (summable_of_finite_support (Set.toFinite _))
  have := h4 hm hz (Eventually.of_forall fun _ => le_rfl)
  norm_num at this
theorem top_aux (h1 : MeanC) (h2 : MeanA) (h3 : P7) [Infinite A.P] (ρ : A.C) (f : ℝ) (hf : 0 < f)
    (hB : Bd A.q (A.sa ρ) f) {X : Multiset ℝ}
    (hX : ∀ᶠ v in cofinite, (A.sa ρ v).map (‖·‖) = X.map (A.q v ^ ·)) (hn : X.count f = 1 ∨ X.count f = 2) : False := by
  obtain ⟨f', hf', hg⟩ := exists_gap X f (x_le A hX hB)
  have hc := ((h2 A).2.2 ρ)
  have hcn : ∀ᶠ v in cofinite, (A.sa ρ v).card = X.card ∧ ∀ a ∈ A.sa ρ v, ‖a‖ = A.q v ^ f ∨ ‖a‖ ≤ A.q v ^ f' := by
    filter_upwards [hX] with v hv
    refine ⟨by simpa using congrArg Multiset.card hv, fun a ha => ?_⟩
    obtain ⟨x, hx, h4⟩ := mem_x hv ha
    rcases hg x hx with h5 | h5
    · left; rw [h4, h5]
    · right; rw [h4]; exact Real.rpow_le_rpow_of_exponent_le (q1 A v).le h5
  have hK : (0 : ℝ) ≤ 2 * (X.card : ℝ) ^ 2 := by positivity
  have S1 : Summable fun v => A.J (fun v => ‖pw (lev (A.sa ρ v) (A.q v ^ f)) 1‖ ^ 2) v * A.q v ^ (-1 : ℝ) := by
    refine trans A (c := f) (c' := f') (C := 2) (K := 2 * (X.card : ℝ) ^ 2) hf' hK (fun v => by positivity)
      (hc.1 (1 + 2 * f) (by linarith)) ?_
    filter_upwards [hcn] with v hv
    have := norm_pw_lev_sq_le_of_norm_le (Real.rpow_pos_of_pos (q0 A v) f) (Real.rpow_pos_of_pos (q0 A v) f').le 1 hv.2
    rw [hv.1] at this
    simp only [pow_one] at this
    linarith
  have S2 : Summable fun v => A.J (fun v => ‖pw (lev (A.sa ρ v) (A.q v ^ f)) 2‖ ^ 2) v * A.q v ^ (-1 : ℝ) := by
    refine trans A (c := 2 * f) (c' := 2 * f') (C := 2) (K := 2 * (X.card : ℝ) ^ 2) (by linarith) hK (fun v => by positivity)
      (hc.2.1 f hf.le hB (1 + 2 * (2 * f)) (by linarith)) ?_
    filter_upwards [hcn] with v hv
    have := norm_pw_lev_sq_le_of_norm_le (Real.rpow_pos_of_pos (q0 A v) f) (Real.rpow_pos_of_pos (q0 A v) f').le 2 hv.2
    rw [hv.1] at this
    have e : ∀ y : ℝ, A.q v ^ (2 * y) = (A.q v ^ y) ^ 2 := by
      intro y
      rw [← Real.rpow_natCast, ← Real.rpow_mul (q0 A v).le]; congr 1; push_cast; ring
    rw [e, e]
    linarith
  have S3 : Summable fun v => A.J (fun _ => 1) v * A.q v ^ (-1 : ℝ) := by
    refine Summable.of_norm_bounded_eventually (S1.add S2) ?_
    filter_upwards [hX] with v hv
    have hw : 0 < A.q v ^ (-1 : ℝ) := Real.rpow_pos_of_pos (q0 A v) _
    have hU : (lev (A.sa ρ v) (A.q v ^ f)).card = 1 ∨ (lev (A.sa ρ v) (A.q v ^ f)).card = 2 := by
      rw [card_lev f (q1 A v) hv]; exact hn
    have hd := h3.2 _ hU (unitNorm_normLevel (Real.rpow_pos_of_pos (q0 A v) f))
    rw [Real.norm_of_nonneg (mul_nonneg (J_nonneg A (fun _ => zero_le_one) v) hw.le)]
    unfold Sys.J
    split_ifs
    · unfold dd at hd
      nlinarith
    · simp
  obtain ⟨-, -, -, h4, -, -, h7, -⟩ := h1 A.P A.q A.plc (A.J fun _ => 1) (A.J fun _ => 1) 1 (1 / 2) 0
  have := h4 (h2 A).2.1 (h7 S3) (Eventually.of_forall fun _ => le_rfl)
  norm_num at this
theorem top (h1 : MeanC) (h2 : MeanA) (h3 : P7) : TopR := by
  intro A ρ f hf hB
  have := inf h1 h2 A
  obtain ⟨X, hX⟩ := A.ex ρ
  have hcard : ∀ᶠ v in cofinite, (lev (A.sa ρ v) (A.q v ^ f)).card = X.count f := by
    filter_upwards [hX] with v hv
    exact card_lev f (q1 A v) hv
  by_cases h0 : X.count f = 0
  · left
    filter_upwards [hcard] with v hv
    exact Multiset.card_eq_zero.1 (hv.trans h0)
  · by_cases h12 : X.count f = 1 ∨ X.count f = 2
    · exact (top_aux A h1 h2 h3 ρ f hf hB hX h12).elim
    · right
      filter_upwards [hcard] with v hv
      omega
end TensorTopShiftCount
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
namespace TensorTopShiftCount
variable (A : Sys)
theorem x_card [Infinite A.P] {ρ : A.C} {X : Multiset ℝ}
    (hX : ∀ᶠ v in cofinite, (A.sa ρ v).map (‖·‖) = X.map (A.q v ^ ·)) : X.card = A.rk ρ := by
  obtain ⟨v, hv, hl⟩ := (hX.and (A.loc ρ)).exists
  have := congrArg Multiset.card hv
  simp only [Multiset.card_map] at this
  rw [← this]; exact hl.1
theorem x_ne [Infinite A.P] {ρ : A.C} {X : Multiset ℝ}
    (hX : ∀ᶠ v in cofinite, (A.sa ρ v).map (‖·‖) = X.map (A.q v ^ ·)) : X ≠ 0 := by
  intro h
  have h1 := x_card A hX
  have h2 := A.pos ρ
  rw [h] at h1
  simp only [Multiset.card_zero] at h1
  omega
theorem three_le_count_max_exponent (h : TopR) [Infinite A.P] {ρ : A.C} {X : Multiset ℝ} {f : ℝ}
    (hX : ∀ᶠ v in cofinite, (A.sa ρ v).map (‖·‖) = X.map (A.q v ^ ·)) (hfX : f ∈ X) (hf : 0 < f)
    (hmax : ∀ x ∈ X, x ≤ f) : 3 ≤ X.count f := by
  have hb := bd_of_le A hX hmax
  have hcard : ∀ᶠ v in cofinite, (lev (A.sa ρ v) (A.q v ^ f)).card = X.count f := by
    filter_upwards [hX] with v hv
    exact card_lev f (q1 A v) hv
  have hpos : 0 < X.count f := Multiset.count_pos.2 hfX
  rcases h A ρ f hf hb with h0 | h3
  · obtain ⟨v, g1, g2⟩ := (h0.and hcard).exists
    rw [g1] at g2
    simp only [Multiset.card_zero] at g2
    omega
  · obtain ⟨v, g1, g2⟩ := (h3.and hcard).exists
    omega
theorem shape' (h : TopR) : Shape := by
  intro A ρ
  by_cases hI : Infinite A.P
  swap
  · rw [not_infinite_iff_finite] at hI
    have hb : Bd A.q (A.sa ρ) 0 := by
      unfold Bd; rw [cofinite_eq_bot]; exact eventually_bot
    exact ⟨fun _ => Or.inl hb, fun _ => Or.inl hb⟩
  obtain ⟨X, hX⟩ := A.ex ρ
  obtain ⟨f, hfX, hmax⟩ := exists_top X (x_ne A hX)
  by_cases hf : f ≤ 0
  · have hb := bd_of_le A hX (fun x hx => (hmax x hx).trans hf)
    exact ⟨fun _ => Or.inl hb, fun _ => Or.inl hb⟩
  push_neg at hf
  have h3 := three_le_count_max_exponent A h hX hfX hf hmax
  have hr : ∀ v, 1 < A.q v ^ f := fun v => Real.one_lt_rpow (q1 A v) hf
  have hev : ∀ᶠ v in cofinite, IsConjInverseClosed (A.sa ρ v) ∧ (∀ a ∈ A.sa ρ v, a ≠ 0) ∧ (A.sa ρ v).card = A.rk ρ ∧
      (lev (A.sa ρ v) (A.q v ^ f)).card = X.count f := by
    filter_upwards [hX, A.loc ρ] with v hv hl
    exact ⟨hl.2.2.1, fun a ha => (hl.2.1 a ha).1, hl.1, card_lev f (q1 A v) hv⟩
  have h2n : 2 * X.count f ≤ A.rk ρ := by
    obtain ⟨v, hc, _, hk, hl⟩ := hev.exists
    have := two_le hc (hr v)
    omega
  refine ⟨fun h6 => Or.inr ⟨f, ?_⟩, fun h7 => Or.inr ⟨f, hf, ?_⟩⟩
  · unfold Sys.Pure
    refine ⟨hf, ?_⟩
    filter_upwards [hev] with v hv
    obtain ⟨hc, _, hk, hl⟩ := hv
    refine ⟨lev (A.sa ρ v) (A.q v ^ f), ?_⟩
    unfold Sys.Sh
    refine ⟨by omega, unitNorm_normLevel (Real.rpow_pos_of_pos (q0 A v) f), by intro a ha; simp at ha, ?_⟩
    rw [Real.rpow_neg (q0 A v).le]
    exact sh6 hc (hr v) (by omega)
  · filter_upwards [hev] with v hv
    obtain ⟨hc, h0, hk, hl⟩ := hv
    obtain ⟨u, hu, ht⟩ := sh7 hc (hr v) h0 (by omega)
    refine ⟨lev (A.sa ρ v) (A.q v ^ f), u, ?_⟩
    unfold Sys.Sh
    refine ⟨by omega, unitNorm_normLevel (Real.rpow_pos_of_pos (q0 A v) f), ?_, ?_⟩
    · intro a ha
      rw [Multiset.mem_singleton.1 ha]; exact hu
    · rw [Real.rpow_neg (q0 A v).le]
      exact ht
theorem e_lt (h1 : MeanC) (h2 : MeanA) (h3 : P7) (π : A.C) (e : ℝ) (he : 0 < e)
    (hSh : ∀ᶠ v in cofinite, ∃ U u, A.Sh π e U {u} v) : e < 1 / 3 := by
  by_contra hcon
  push_neg at hcon
  have hm := h2 A
  have hc := hm.2.2 π
  obtain ⟨-, -, -, -, -, -, -, hqt⟩ := h1 A.P A.q A.plc (A.J fun _ => 1) (A.J fun _ => 1) 1 0 0
  have norms_le_uniformBound : ∀ᶠ v in cofinite, 72 ≤ A.q v ^ e ∧ 8 ≤ A.q v :=
    (((tendsto_rpow_atTop he).comp hqt).eventually_ge_atTop 72).and (hqt.eventually_ge_atTop 8)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A.P → ℝ, ∀ v, ψ v = if ‖pw (A.sa π v) 3‖ ^ 2 < 4 * A.q v ^ 2 then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hψ0 : ∀ v, 0 ≤ ψ v := by
    intro v; rw [hψ]; split_ifs <;> norm_num
  have hS : Summable fun v => A.J ψ v * A.q v ^ (-1 : ℝ) := by
    refine trans A (c := e) (c' := e - 1) (C := 5184) (K := 0) (by linarith) le_rfl hψ0
      (hc.1 (1 + 2 * e) (by linarith)) ?_
    filter_upwards [hSh, norms_le_uniformBound] with v hv hb
    obtain ⟨U, u, hcU, hUn, hw, heq⟩ := hv
    have hu : ‖u‖ = 1 := hw u (Multiset.mem_singleton_self u)
    have hQ := q0 A v
    have hy0 : 0 ≤ A.q v ^ (-e) := (Real.rpow_pos_of_pos hQ _).le
    have hy1 : A.q v ^ (-e) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (q1 A v).le (by linarith)
    rw [hψ]
    by_cases hp : ‖pw (A.sa π v) 3‖ ^ 2 < 4 * A.q v ^ 2
    · rw [if_pos hp]
      have hg : 1 / 36 ≤ ‖pw U 1‖ := by
        by_contra hg
        push_neg at hg
        have h5 := (h3.1 U hcU hUn).2
        have hxQ : A.q v ≤ (A.q v ^ e) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
          conv_lhs => rw [← Real.rpow_one (A.q v)]
          refine Real.rpow_le_rpow_of_exponent_le (q1 A v).le ?_
          push_cast; linarith
        have h6 := pt3 (Real.rpow_pos_of_pos hQ e) hy0 hy1 hu hUn hcU (by linarith) hb.2 hxQ
        rw [← heq] at h6
        linarith
      have h7 := pt1 hb.1 hy0 hu hg
      rw [← heq] at h7
      linarith
    · rw [if_neg hp]
      simp only [mul_zero, zero_mul, add_zero]
      positivity
  refine log3 A.plc.1 (φ := A.J fun _ => 1) (D := A.J fun v => ‖pw (A.sa π v) 3‖ ^ 2) (β := A.J ψ)
    hm.2.1 hc.2.2.1 ?_ hS (J_nonneg A hψ0) ?_
  · filter_upwards [hc.2.2.2 (1 / 12) (by norm_num)] with s hs
    linarith
  · intro v
    by_cases hη : A.η v = -1
    · simp only [Sys.J, if_pos hη]
      rw [hψ]
      by_cases hp : ‖pw (A.sa π v) 3‖ ^ 2 < 4 * A.q v ^ 2
      · rw [if_pos hp]; nlinarith [sq_nonneg ‖pw (A.sa π v) 3‖]
      · rw [if_neg hp]; push_neg at hp; linarith
    · simp [Sys.J, if_neg hη]
theorem mem_top (h4 : TopR) [Infinite A.P] {π : A.C} {e : ℝ} {Y : Multiset (A.C × ℝ)} {p : A.C × ℝ} (he : 0 < e)
    (hSh : ∀ᶠ v in cofinite, ∃ U u, A.Sh π e U {u} v) (hIs : A.IsShiftedDecomposition π Y) (hle : ∀ p ∈ Y, p.2 ≤ e)
    (hY2 : ∀ f, 0 ≤ f → ∀ p ∈ Y, (∀ p' ∈ Y, p'.2 ≤ p.2) → Bd A.q (A.sa p.1) f → p.2 ≤ f)
    (hp : p ∈ Y) (hpe : p.2 = e) : ∀ᶠ v in cofinite, 3 ≤ (lev (A.sa p.1 v) (A.q v ^ e)).card := by
  obtain ⟨X, hX⟩ := A.ex p.1
  obtain ⟨f0, hf0, hmax⟩ := exists_top X (x_ne A hX)
  have hb := bd_of_le A hX (f := max f0 0) (fun x hx => (hmax x hx).trans (le_max_left _ _))
  have g1 : e ≤ max f0 0 := by
    rw [← hpe]
    exact hY2 _ (le_max_right _ _) p hp (fun p' hp' => by rw [hpe]; exact hle p' hp') hb
  have g2 : e ≤ f0 := by
    rcases le_max_iff.1 g1 with h | h
    · exact h
    · linarith
  have g3 : f0 ≤ e := by
    obtain ⟨v, hv1, hv2, hv3⟩ := (hX.and (hIs.and hSh)).exists
    obtain ⟨U, u, hcU, hUn, hw, heq⟩ := hv3
    have hu : ‖u‖ = 1 := hw u (Multiset.mem_singleton_self u)
    have hQ := q0 A v
    have hx : 1 ≤ A.q v ^ e := Real.one_le_rpow (q1 A v).le he.le
    have hyx : A.q v ^ (-e) ≤ A.q v ^ e := Real.rpow_le_rpow_of_exponent_le (q1 A v).le (by linarith)
    have h5 : A.q v ^ f0 ∈ (A.sa p.1 v).map (‖·‖) := by
      rw [hv1]; exact Multiset.mem_map_of_mem _ hf0
    obtain ⟨a, ha, hna⟩ := Multiset.mem_map.1 h5
    have hz : ((A.q v ^ p.2 : ℝ) : ℂ) * a ∈ A.saI Y v := by
      simp only [Sys.saI, Multiset.mem_bind]
      exact ⟨p, hp, Multiset.mem_map_of_mem _ ha⟩
    rw [hv2] at hz
    obtain ⟨b, hb1, c, hc1, hn⟩ := mem_tens hz
    rw [heq] at hb1 hc1
    have k1 := norm_t hx (Real.rpow_pos_of_pos hQ _) hyx hUn hu hb1
    have k2 := norm_t hx (Real.rpow_pos_of_pos hQ _) hyx hUn hu hc1
    have hxp : 0 < A.q v ^ e := Real.rpow_pos_of_pos hQ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hQ _).le, hpe, hna] at hn
    have k3 : A.q v ^ e * A.q v ^ f0 ≤ A.q v ^ e * A.q v ^ e := by
      rw [hn]; exact mul_le_mul k1 k2 (norm_nonneg _) hxp.le
    exact (Real.rpow_le_rpow_left_iff (q1 A v)).1 (le_of_mul_le_mul_left k3 hxp)
  have hfe : f0 = e := le_antisymm g3 g2
  rw [hfe] at hf0 hmax
  have h3 := three_le_count_max_exponent A h4 hX hf0 he hmax
  filter_upwards [hX] with v hv
  rw [card_lev e (q1 A v) hv]
  exact h3
theorem card_part (h4 : TopR) [Infinite A.P] (π : A.C) (e : ℝ) (he : 0 < e)
    (hSh : ∀ᶠ v in cofinite, ∃ U u, A.Sh π e U {u} v) :
    ∃ Y, A.IsShiftedDecomposition π Y ∧ (∀ p ∈ Y, p.2 ≤ e) ∧ (A.mem Y e).card ≤ 3 := by
  obtain ⟨Y, hY1, hY2⟩ := A.ten π
  have hBd : Bd A.q (A.sa π) e := by
    filter_upwards [hSh] with v hv a ha
    obtain ⟨U, u, hcU, hUn, hw, heq⟩ := hv
    have hu : ‖u‖ = 1 := hw u (Multiset.mem_singleton_self u)
    rw [heq] at ha
    exact norm_t (Real.one_le_rpow (q1 A v).le he.le) (Real.rpow_pos_of_pos (q0 A v) _)
      (Real.rpow_le_rpow_of_exponent_le (q1 A v).le (by linarith)) hUn hu ha
  have hle : ∀ p ∈ Y, p.2 ≤ e := fun p hp => (le_abs_self _).trans (((hY2 e he.le).1 hBd) p hp)
  have hIs : A.IsShiftedDecomposition π Y := hY1
  refine ⟨Y, hIs, hle, ?_⟩
  have hall : ∀ᶠ v in cofinite, ∀ p ∈ Y.toFinset, p.2 = e → 3 ≤ (lev (A.sa p.1 v) (A.q v ^ e)).card := by
    refine (Filter.eventually_all_finset _).2 fun p hp => ?_
    by_cases hpe : p.2 = e
    · filter_upwards [mem_top A h4 he hSh hIs hle (fun f hf => (hY2 f hf).2) (Multiset.mem_toFinset.1 hp) hpe] with v hv _
      exact hv
    · exact Eventually.of_forall fun _ h => absurd h hpe
  obtain ⟨v, hv1, hv2, hv3⟩ := (hall.and (hIs.and hSh)).exists
  obtain ⟨U, u, hcU, hUn, hw, heq⟩ := hv3
  have hu : ‖u‖ = 1 := hw u (Multiset.mem_singleton_self u)
  have hx : 1 < A.q v ^ e := Real.one_lt_rpow (q1 A v) he
  have hx0 : 0 < A.q v ^ e := by linarith
  have c1 : (lev (A.saI Y v) (A.q v ^ e * A.q v ^ e)).card ≤ 9 := by
    rw [hv2, heq, Real.rpow_neg (q0 A v).le]
    exact lev_top hx hUn hu hcU
  have c2 : 3 * (Y.filter fun p => p.2 = e).card ≤ (lev (A.saI Y v) (A.q v ^ e * A.q v ^ e)).card := by
    unfold Sys.saI
    rw [lev_bind, Multiset.card_bind]
    refine filter_card_le Y _ _ fun p hp hpe => ?_
    show 3 ≤ (lev (sc ((A.q v ^ p.2 : ℝ) : ℂ) (A.sa p.1 v)) (A.q v ^ e * A.q v ^ e)).card
    rw [hpe, lev_sc hx0 hx0]
    exact hv1 p (Multiset.mem_toFinset.2 hp) hpe
  have c3 : (A.mem Y e).card = (Y.filter fun p => p.2 = e).card := by simp [Sys.mem]
  omega
end TensorTopShiftCount
end CyclicBaseChange.RamanujanGL6
end
end
section
open Filter Topology
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
theorem topR (h1 : MeanC) (h2 : MeanA) (h3 : P7) : TopR := TensorTopShiftCount.top h1 h2 h3
theorem shape (h : TopR) : Shape := TensorTopShiftCount.shape' h
theorem str7 (h1 : MeanC) (h2 : MeanA) (h3 : P7) (h4 : TopR) : TopShiftCountLeThree := by
  intro A π e he hSh
  have := TensorTopShiftCount.inf h1 h2 A
  exact ⟨TensorTopShiftCount.e_lt A h1 h2 h3 π e he hSh, TensorTopShiftCount.card_part A h4 π e he hSh⟩
end CyclicBaseChange.RamanujanGL6
end
end
