import Gln.GaussianModel.Arakelov.HermitianLineBundles.PeakSections
import Gln.GaussianModel.Arakelov.HermitianLineBundles.ToricSmallSections
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

set_option maxHeartbeats 600000
noncomputable section
namespace Arakelov.Locus
open MvPolynomial hiding funext funext_iff
open Filter Finset Real Analysis RamanujanBound
variable {σ ι A κ : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A] {Y : Locus σ ι A} {D E L : MetrisedLineBundle σ ι} {s : κ → A} {e e' ε : ℝ} {f : A}
  {τ : Maass.Scale} {N q : ℕ}

instance [Nontrivial A] : Nonempty Y.sphere := not_isEmpty_iff.1 fun h => one_ne_zero (eq_zero_of_ev (Y := Y) one_mem h.elim)

theorem IsBase.ne_zero (h : Y.IsBase D e s) (v) : ∃ k, Y.ev v (s k) ≠ 0 := (h.large v).imp fun _ l => norm_pos_iff.1 ((exp_pos _).trans_le l)

theorem exists_nat {a} (h : f ∈ Y.deg a) (n : f ≠ 0) : ∃ n : ι → ℕ, a = (n · : ι → ℚ) := by
  obtain ⟨p, h, rfl⟩ := h
  obtain ⟨α, c⟩ := (ne_zero_iff (p := p)).1 (by rintro e; simp [e] at n)
  exact ⟨_, (h c).symm.trans (funext (weight_apply _ α))⟩

theorem IsBase.exists_nat [Nontrivial A] (h : Y.IsBase D e s) : ∃ n : ι → ℕ, D.1 = (n · : ι → ℚ) :=
  (h.ne_zero (Classical.arbitrary _)).elim fun k n => Locus.exists_nat (h.sec k).mem (ne_zero_of_map n)

theorem exists_sec (c : Continuous fun v : Y.sphere => D.2 v) (h : f ∈ Y.deg D.1) : ∃ e, Y.Sec (D + .const e) f :=
  (isCompact_range (f := fun v => ‖Y.ev v f‖ * exp (-D.2 v)) (by fun_prop)).bddAbove.imp fun e l => ⟨by simpa, fun v => by
    simp only [Prod.snd_add, Pi.add_apply, MetrisedLineBundle.const_snd, exp_add]
    grw [← add_one_le_exp e, ← l ⟨v, rfl⟩]; simp only [exp_neg]; field_simp; simp [exp_nonneg]⟩

theorem IsBase.exists_toric [Nontrivial A] [Fintype κ] (h : Y.IsBase E e s) (k : Y.Positive D) (ample : ∀ i, 0 < D.1 i) (p : 0 < ε) :
    ∃ m > 0, ∃ (κ' : Type) (_ : Finite κ') (t : κ' → A), Y.Toric Sum.isLeft (Sum.elim s t) (cond · E (m • D)) (cond · e ((m : ℕ) * ε)) := by
  obtain ⟨K, hK⟩ := exists_span (fun k => (h.sec k).mem) h.ne_zero
  obtain ⟨m, m0, big, κ', _, t, ht⟩ : ∃ m : ℕ, 0 < m ∧ (∀ i, K < (m • D).1 i) ∧ ∃ (κ' : Type) (_ : Finite κ') (t : κ' → A), Y.IsBase (m • D) (m * ε) t := by
    obtain ⟨m, m0, _, _, _, h⟩ := k.base ε p
    obtain ⟨n, l, n0⟩ := ((eventually_all.2 fun i => (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (Nat.cast_pos.2 m0) (ample i))).eventually_gt_atTop K).and
      (eventually_gt_atTop 0)).exists
    exact ⟨n * m, by positivity, by simpa [mul_assoc] using l, _, ‹_›, _, (h.pow n).mono (by simp [mul_assoc])⟩
  obtain ⟨n, u, span⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Y.deg_fg (m • D).1)
  choose c sec using fun j => exists_sec (Y.cone.nsmul_mem k m).continuous (span.le (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨a, ha⟩ := h.exists_nat
  obtain ⟨b, hb⟩ := ht.exists_nat
  refine ⟨m, m0, _, inferInstance, Sum.elim t fun j => (exp (-c j) : ℂ) • u j, Sum.rec h.sec (Sum.rec ht.sec fun j =>
    ((sec j).smul (Complex.norm_of_nonneg (exp_nonneg _)).le).cast), ?_, fun j => by have := ample j; simp [ha]; positivity, fun g pos => ?_⟩
  · rintro (_ | _) v
    exacts [(ht.large v).imp' (.inr ∘ .inl) fun _ => .intro rfl, (h.large v).imp' .inl fun _ => .intro rfl]
  generalize m • D = D at big span hb
  set y := Sum.elim s (Sum.elim t fun j => (exp (-c j) : ℂ) • u j)
  let I (k n : ℕ) := (weightedHomogeneousSubmodule ℂ (wt Sum.isLeft) (cond · k n)).map (aeval y).toLinearMap
  have mul {k n k' n' f f'} : f ∈ I k n → f' ∈ I k' n' → f * f' ∈ I (k + k') (n + n') := by
    rintro ⟨F, h, rfl⟩ ⟨F', k, rfl⟩; exact ⟨F * F', fun α n => (h.mul k n).trans (by simp [funext_iff]), by simp⟩
  have var j : y j ∈ I j.isLeft.toNat j.isRight.toNat := ⟨X j, fun α n => (isWeightedHomogeneous_X ℂ _ j n).trans (by cases j <;> simp [funext_iff, wt]), by simp⟩
  have one : Y.deg (b ·) ≤ I 0 1 := by
    rw [← hb, ← span, Submodule.span_le, Set.range_subset_iff]
    exact fun j => (Submodule.smul_mem_iff _ (by simp)).1 (var (.inr (.inr j)))
  suffices ∀ k n : ℕ, Y.deg (fun i => k * a i + (n + 1) * b i) ≤ I k (n + 1) by
    obtain ⟨n, e⟩ := Nat.exists_eq_add_one.2 (pos false)
    convert this (g true) n using 3 <;> simp [funext_iff, e, ha, hb]
  intro k n
  induction k with
  | zero =>
    induction n with
    | zero => simpa using one
    | succ n ih =>
      refine le_trans ?_ (Submodule.mul_le.2 fun _ h _ k => mul (ih h) (one k))
      simpa [add_mul] using Y.deg_add_le ((n + 1) * b ·) b
  | succ k ih =>
    refine hK _ (fun i => (big i).trans_le ?_) _ fun j c m => ?_
    · simp only [hb]; norm_cast; nlinarith
    rw [mul_comm]
    exact mul (f := c) (n := n + 1) (n' := 0) (ih (by convert m using 2; ext; simp [ha]; ring)) (var (.inl j))

variable [LinearOrder κ] [Fintype κ]

variable (Y) in
def Exact (s : κ → A) (N : ℕ) (D L : MetrisedLineBundle σ ι) (e : ℝ) : Prop := ∀ c : Finset κ → A, (∀ U, Y.Sec (N • (D + #U • L)) (c U)) → Koszul.d s c = 0 →
  ∃ b : Finset κ → A, (∀ U, Y.Sec (N • (D + #U • L + .const e)) (b U)) ∧ Koszul.d s b = c

theorem Exact.mono (h : Y.Exact s N D L e) (l : e ≤ e') : Y.Exact s N D L e' :=
  fun c k z => (h c k z).imp fun _ h => ⟨fun U => (h.1 U).mono fun _ => by simp; gcongr, h.2⟩

theorem Exact.near (h : Y.Exact s N D L e) (k : D.1 = E.1) (l : ∀ v : Y.sphere, |D.2 v - E.2 v| ≤ e') : Y.Exact s N E L (e + 2 * e') := fun c sec z => by
  obtain ⟨b, sec, d⟩ := h ((exp (-(N * e')) : ℂ) • c) (fun U => ((sec U).smul (Complex.norm_of_nonneg (exp_nonneg _)).le).mono
    (fun v => by simp; nlinarith [abs_le.1 (l v), N.cast_nonneg (α := ℝ)]) (by simp [k])) (by simp [z])
  exact ⟨(exp (N * e') : ℂ) • b, fun U => ((sec U).smul (Complex.norm_of_nonneg (exp_nonneg _)).le).mono
    (fun v => by simp; nlinarith [abs_le.1 (l v), N.cast_nonneg (α := ℝ)]) (by simp [k]), by simp [d, Complex.exp_neg]⟩

theorem d_single (s : κ → A) (f : A) : Koszul.d s (Pi.single univ f) = 0 :=
  funext fun U => sum_eq_zero fun j _ => by simp [(ne_of_mem_of_not_mem' (mem_univ j) (notMem_erase j U)).symm]

theorem Exact.divide (h : Y.Exact s N (D - Fintype.card κ • L) L e) (k : Y.Sec (N • (D + .const e')) f) :
    ∃ g : κ → A, (∀ j, Y.Sec (N • (D - L + .const (e + e'))) (g j)) ∧ ∑ j, s j * g j = f := by
  obtain ⟨b, sec, d⟩ := h (Pi.single univ ((exp (-(N * e')) : ℂ) • f)) (fun U => by
    obtain rfl | n := eq_or_ne U univ
    · rw [Pi.single_eq_same]; exact (k.smul (Complex.norm_of_nonneg (exp_nonneg _)).le).cast
    · simp [n, Sec.zero]) (d_single ..)
  refine ⟨fun j => (exp (N * e') * Koszul.sign j univ : ℂ) • b (univ.erase j), fun j => ((sec _).smul (e := N * e') ?_).cast ?_, ?_⟩
  · obtain e | e := mul_self_eq_one_iff.1 (Koszul.sign_mul_self j univ) <;> simp [e, Complex.norm_exp]
  · rw [← card_univ, ← card_erase_add_one (mem_univ j)]; generalize #(univ.erase j) = n; bundles
  · simpa [Koszul.d_apply, -zsmul_eq_mul, smul_sum, mul_smul, Complex.exp_neg, Int.cast_smul_eq_zsmul, mul_smul_comm] using congr((exp (N * e') : ℂ) • $d univ)

theorem IsBase.exact (dvd : ∀ n > 0, ∀ᶠ i in τ.𝒰, n ∣ τ.N i) (h : Y.IsBase (q • L) (q * e) s) (q0 : 0 < q) (p : 0 < e) (hL : Y.Positive L) (ample : ∀ i, 0 < L.1 i)
    (hD : Y.Positive (D - L)) : ∀ᶠ i in τ.𝒰, Y.Exact (s · ^ (τ.N i / q)) (τ.N i) D L ((Fintype.card κ + 2) * e) := by
  obtain _ | _ := subsingleton_or_nontrivial A
  · exact .of_forall fun _ _ _ _ => ⟨0, fun _ => .zero, Subsingleton.elim ..⟩
  obtain ⟨m, m0, κ', _, t, h⟩ := h.exists_toric (hD.add (hL.smul (t := 2⁻¹) (by simp))) (fun i => add_pos_of_nonneg_of_pos (hD.nonneg i) (by simpa using ample i)) p
  obtain ⟨d, ⟨j⟩⟩ := Finite.exists_equiv_fin (κ ⊕ κ')
  obtain ⟨g₀, H⟩ := (h.comp j.symm).koszul (i := true) (j.injective.comp Sum.inl_injective) (j.surjective.forall.2 (by simp)) (show 0 ≤ q * e by positivity)
  filter_upwards [(τ.tendsto_N.const_mul_atTop' (r := Fintype.card κ + 2) (by simp)).eventually (H (e / 2 / (Fintype.card κ + 2)) (by positivity)),
    dvd (q * (2 * m * (g₀ + 1))) (by positivity)] with i H d c sec z
  obtain ⟨n, l, eq⟩ : ∃ n > g₀, τ.N i = q * (2 * m * n) := d.imp' ((g₀ + 1) * ·) fun n e =>
    ⟨Nat.le_mul_of_pos_right _ (pos_of_mul_pos_right (e ▸ τ.N_pos i) bot_le), by rw [e]; ring⟩
  have n0 : 0 < n := l.bot_lt
  rw [eq, Nat.mul_div_cancel_left _ q0] at z ⊢
  obtain ⟨b, sec, d⟩ := H (2 * m * n) (cond · (m * n) (2 * q * n)) c (by simp [*]) (by simp; nlinarith)
    (by simp [eq]; nlinarith [Nat.le_mul_of_pos_left (m * n) q0, Nat.le_mul_of_pos_left (q * n) m0, Nat.le_mul_of_pos_left (Fintype.card κ * m * n) q0])
    (fun U => (sec U).cast (by simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, eq]; bundles)) (by simpa using z)
  refine ⟨b, fun U => (sec U).cast ?_, by simpa using d⟩
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, eq]; bundles

theorem exists_dense (S : Set (MetrisedLineBundle σ ι)) (c : ∀ D ∈ S, Continuous fun v : Y.sphere => D.2 v) :
    ∃ T ⊆ S, T.Countable ∧ ∀ D ∈ S, ∀ ε > 0, ∃ E ∈ T, E.1 = D.1 ∧ ∀ v : Y.sphere, |E.2 v - D.2 v| ≤ ε := by
  let f a (D : {D ∈ S | D.1 = a}) : C(Y.sphere, ℝ) := ⟨_, c D D.2.1⟩
  choose t sub count dense using fun a => (TopologicalSpace.IsSeparable.of_separableSpace (.range (f a))).exists_countable_dense_subset
  choose g hg using fun a (x : t a) => sub a x.2
  have _ a := (count a).to_subtype
  refine ⟨.range fun p : Σ a, t a => g _ p.2, Set.range_subset_iff.2 fun _ => (g ..).2.1, Set.countable_range _, fun D m ε p => ?_⟩
  obtain ⟨x, i, l⟩ := Metric.mem_closure_iff.1 (dense _ ⟨⟨D, m, rfl⟩, rfl⟩) ε p
  rw [show x = _ from (hg _ ⟨x, i⟩).symm, dist_comm] at l
  exact ⟨_, ⟨⟨_, x, i⟩, rfl⟩, (g ..).2.2, (ContinuousMap.dist_le p.le).1 l.le⟩

end Arakelov.Locus
