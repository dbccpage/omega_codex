import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.RemoteTestProfile
import Gln.GaussianModel.Foundations.Zeros.Crossings.TwistInvariance

noncomputable section
namespace FiniteCoverTheory.Converse.Global
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass comass)

variable {L : Lin} [World L] {Z : Flow} {w : ℕ} {τ η c c' H : ℝ} {χ ψ : Z → ℝ} {X X' A : L.Sub Unit}

inductive Board.Span (B : Board L Z) (K : (Z → ℝ) → L.Sub Unit) (w : ℕ) (τ : ℝ) : L.Sub Unit → Prop
  | bot : B.Span K w τ ⊥
  | piece {χ : Z → ℝ} : B.Low w τ χ → Bdl (K χ) → B.Span K w τ (B.poly K ⊓ K χ)
  | sup {X X' : L.Sub Unit} : B.Span K w τ X → B.Span K w τ X' → B.Span K w τ (X ⊔ X')

theorem ht_inf_rel {ι : Type*} {s : Finset ι} {X : ι → L.Sub Unit} {c : ι → ℝ} (a : Bdl A) (h : ∀ i ∈ s, Bdl (X i ⊓ A) ∧ ht (X i ⊓ A) ≤ c i) :
    Bdl (s.inf X ⊓ A) ∧ ht (s.inf X ⊓ A) ≤ ht A + ∑ i ∈ s, c i := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at h; rw [Finset.inf_cons, inf_inf_distrib_right, Finset.sum_cons]
    exact ⟨Bdl.inf h.1.1 (ih h.2).1, by linarith [ht_inf_le h.1.1 (ih h.2).1, h.1.2, (ih h.2).2]⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (C : Motives.Curve D Z)

def Subadditive : Prop := ∀ ⦃φ ψ⦄, IsOpenProfile φ → IsOpenProfile ψ → C.energy (φ + ψ) ≤ 2 * (C.energy φ + C.energy ψ)

structure HasComassEnergyBound (ψ : Z → ℝ) (c : ℝ) : Prop where
  isOpen : IsOpenProfile ψ
  finite : C.energy ψ ≠ ⊤
  le : comass ψ + (C.energy ψ).toReal ≤ c

variable {C}

theorem HasComassEnergyBound.mono (h : HasComassEnergyBound C ψ c) (l : c ≤ c') : HasComassEnergyBound C ψ c' := ⟨h.1, h.2, h.3.trans l⟩

theorem HasComassEnergyBound.add (s : Subadditive C) (h : HasComassEnergyBound C ψ c) (k : HasComassEnergyBound C χ c') : HasComassEnergyBound C (ψ + χ) (2 * (c + c')) := by
  have f : 2 * (C.energy ψ + C.energy χ) ≠ ⊤ := by have := h.2; have := k.2; finiteness
  have := ENNReal.toReal_mono f (s h.1 k.1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add h.2 k.2, ENNReal.toReal_ofNat] at this
  exact ⟨h.1.add k.1, ne_top_of_le_ne_top f (s h.1 k.1), by
    linarith [Rules.comass_add h.1.profile k.1.profile, h.3, k.3, Rules.comass_nonneg (h.1.add k.1).profile]⟩

theorem smul_profile_comass_energy_bound (o : IsOpenProfile ψ) (e : C.energy ψ ≠ ⊤) (t : τ ∈ Icc 0 c) : HasComassEnergyBound C (τ • ψ) (c * comass ψ + c ^ 2 * (C.energy ψ).toReal) := by
  have k : C.energy (τ • ψ) = .ofReal (τ ^ 2) * C.energy ψ := t.1.eq_or_lt.elim (fun z => by
    have f := (C.bdl_K (w := 1) .zero (by simp)).1 (C.K_zero one_pos ▸ Class.top _)
    simpa [← z, C.K_zero, ENNReal.toReal_eq_zero_iff, f] using (C.ht_K (w := 1) .zero (by simp) f).symm) (C.energy_const_smul o)
  have ⟨⟨_, _⟩, _⟩ := And.intro t (Rules.comass_nonneg o.profile)
  exact ⟨o.smul t.1, by rw [k]; finiteness, by rw [k, Rules.comass_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]; gcongr⟩

theorem HasComassEnergyBound.ht_le (h : HasComassEnergyBound C ψ c) (m : mass ψ ∈ Ico (w - 1 : ℝ) w) : Bdl (C.K w ψ) ∧ ht (C.K w ψ) ≤ c / w :=
  ⟨(C.bdl_K h.1 m.2).2 h.2, by
    rw [le_div_iff₀' ((Rules.mass_nonneg h.1.profile).trans_lt m.2), C.ht_K h.1 m.2 h.2]; nlinarith [h.3, m.1, Rules.comass_nonneg h.1.profile]⟩

theorem HasComassEnergyBound.ht_inf_le (s : Subadditive C) (h : HasComassEnergyBound C ψ c) (k : HasComassEnergyBound C χ c') (d : ∀ z, 0 < ψ z → ¬0 < χ z) (l : mass ψ < w)
    (m : mass χ ∈ Ico (w - 1 : ℝ) w) : Bdl (C.K w ψ ⊓ C.K w χ) ∧ ht (C.K w ψ ⊓ C.K w χ) ≤ 2 * (c + c') / w := by
  have m0 := Rules.mass_nonneg h.1.profile
  have w0 := m0.trans_lt l
  rcases lt_or_ge (mass ψ + mass χ) w with a | a
  · rw [← (C.K_add h.1 k.1 d a).1]; exact (h.add s k).ht_le (by rw [Rules.mass_add h.1.profile k.1.profile]; exact ⟨by linarith [m.1], a⟩)
  have : C.K w ψ ⊓ C.K w χ = ⊥ := .symm <| eq_of_le_of_rk_le bot_le <| le_of_forall_pos_le_add fun ε p => by
    obtain ⟨x, l1, l2⟩ := exists_between (max_lt m.2 (sub_lt_self (w : ℝ) (mul_pos p w0)))
    rw [max_lt_iff] at l1
    obtain ⟨t, t1, (e : t * mass ψ + mass χ = x)⟩ := intermediate_value_Icc zero_le_one (f := (· * mass ψ + mass χ)) (by fun_prop) (a := 0)
      (show x ∈ _ by simpa using ⟨l1.1.le, l2.le.trans a⟩)
    have o := h.1.smul t1.1
    have e' : mass (t • ψ + χ) = x := by rwa [Rules.mass_add o.profile k.1.profile, Rules.mass_smul]
    grw [C.K_anti o h.1 l (smul_le_of_le_one_left h.1.1 t1.2), ← (C.K_add o k.1 (fun z p => d z (pos_of_mul_pos_right p t1.1)) (by simpa [e])).1,
      C.rk_K (o.add k.1) (e' ▸ l2), e', one_sub_div w0.ne', rk_bot, div_le_iff₀ w0]; linarith
  have p : 0 ≤ 2 * (c + c') := le_trans (by have := Rules.comass_nonneg (h.add s k).1.profile; positivity) (h.add s k).3
  simpa [this] using div_nonneg p w0.le

variable (C) in
theorem exists_bands (w : ℕ) (a : ℝ) (p : 0 < c) : ∃ ϑ : Fin 2 → Z → ℝ, (∀ z, 0 < ϑ 0 z → ¬0 < ϑ 1 z) ∧
    ∀ i, IsOpenProfile (ϑ i) ∧ mass (ϑ i) = 1 ∧ (∀ z, 0 < ϑ i z → Z.pos z ≤ a) ∧ ∀ x ∈ Icc (0 : ℝ) w, HasComassEnergyBound C (x • ϑ i) c := by
  let ϑ := constIndicatorProfile 1 (Z.pos ⁻¹' Ioo (-1) 0)
  have o : IsOpenProfile ϑ := isOpenProfile_slab_preimage_Ioo zero_le_one ..
  have e : C.energy ϑ ≠ ⊤ := C.energy_band (-1) 0 one_pos
  obtain ⟨t, k⟩ := eventually_atBot.1 (((tendsto_exp_atBot.mul_const (w * comass ϑ + w ^ 2 * (C.energy ϑ).toReal)).eventually_le_const (u := c)
    (by simpa)).and (eventually_le_atBot a))
  have pos {t z} (h : 0 < Z.shift (Z.real t) ϑ z) : Z.pos z - t ∈ Ioo (-1) 0 := by
    simpa only [mem_preimage, Z.pos_mul, Z.pos_inv, Z.pos_real, sub_eq_add_neg] using (slab_pos_iff_mem one_pos).1 h
  refine ⟨fun i => Z.shift (Z.real (t - i.1)) ϑ, fun z a b => by have := (pos a).1; have := (pos b).2; simp at *; linarith, fun i => ?_⟩
  replace k := k (t - i.1) (by simp)
  refine ⟨o.shift _, by simp [ϑ, Values.mass_constIndicatorProfile_preimage], fun z q => by linarith [(pos q).2], fun x m =>
    (smul_profile_comass_energy_bound (o.shift _) (by rw [C.energy_shift o]; finiteness) m).mono ?_⟩
  rw [C.energy_shift o, Rules.comass_shift, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Z.exp_pos _).le, Z.exp_real]; linarith

namespace Board
variable {B : Board L Z}

variable (B C) in
def price : ℝ := ∑ i, (2 * B.β * comass (B.ψ i) + (2 * B.β) ^ 2 * (C.energy (B.ψ i)).toReal)

theorem Span.bundle_of_span (s : B.Span (C.K w) w τ X) (h : B.Fits C) (n : 0 < w) : Bdl X := by
  induction s with
  | bot => exact Class.bot _
  | piece _ b => exact Bdl.inf (h.bdl_poly_K n) b
  | sup _ _ a b => exact Bdl.sup a b

namespace Fits
variable (h : B.Fits C) (s : Subadditive C) (n : 0 < w) (big : 2 * B.N * B.price C < H)
include h s n big

theorem ht_piece : ∃ c > 0, ∀ τ ∈ Ico (-B.top) B.top, ∀ χ, B.Low w τ χ → HasComassEnergyBound C χ c → Bdl (C.K w χ) ∧ ht (B.poly (C.K w) ⊓ C.K w χ) ≤ H / w := by
  obtain ⟨c, c0, l⟩ := exists_pos_mul_lt (sub_pos.2 big) (1 + Fintype.card B.I * (1 + 3 * B.N))
  refine ⟨c, c0, fun τ t χ low k => ?_⟩
  have m : mass χ ∈ Ico (w - 1 : ℝ) w := by rw [low.3]; constructor <;> linarith [t.1, t.2, B.top_lt]
  have a := k.ht_le m
  refine ⟨a.1, (ht_inf_rel a.1 fun i _ => ht_inf_rel a.1
    (c := fun _ => ht (C.K w χ) + 2 * (2 * B.β * comass (B.ψ i) + (2 * B.β) ^ 2 * (C.energy (B.ψ i)).toReal + c) / w) fun j r => ?_).2.trans ?_⟩
  · have g : B.β - B.g i j ∈ Icc 0 (2 * B.β) := by have := (B.stairs i).mem (Finset.mem_range.1 r).le; constructor <;> linarith [this.1, this.2]
    have b := (smul_profile_comass_energy_bound (B.isOpen_ψ i) (h.finite i) g).ht_inf_le s k (fun z p q => by
      linarith [(B.subset i ((slab_pos_iff_mem B.μ_pos).1 (pos_of_mul_pos_right p g.1))).1, low.2 z q]) ((h.back n).mass_smul_lt i g.2) m
    have e := (B.stairs i).neutral (B.g i (j + 1))
    have ind ψ := On.indep (C.on_K w ψ) (h.on i (B.g i (j + 1))) disjoint_compl_right
    rw [sup_comm, Cross.sup_inf_layer (ind _) (ind _)]
    exact ⟨Bdl.sup b.1 (Bdl.inf e.1 a.1), by linarith [ht_sup_le b.1 (Bdl.inf e.1 a.1), ht_inf_le e.1 a.1, e.2, b.2]⟩
  calc _ ≤ c / w + ∑ i, ((1 + 3 * B.N) * c + 2 * B.N * (2 * B.β * comass (B.ψ i) + (2 * B.β) ^ 2 * (C.energy (B.ψ i)).toReal)) / w :=
        add_le_add a.2 (Finset.sum_le_sum fun i _ => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; grw [a.2]; apply le_of_eq; ring)
    _ ≤ _ := by
      rw [← Finset.sum_div, ← add_div, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← price, Finset.card_univ, nsmul_eq_mul]; gcongr; linarith

theorem exists_span (p : η ∈ Ioc 0 B.top) : ∃ X : ℝ → L.Sub Unit, AntitoneOn X (Ico (-B.top) B.top) ∧ ∀ τ, -B.top ≤ τ → τ + η < B.top →
    B.Span (C.K w) w τ (X τ) ∧ η * ht (X τ) ≤ H ∧ (1 - 2 * B.top) * (B.count (C.K 1) 1 τ - B.count (C.K 1) 1 (τ + η)) ≤ η * rk (X τ) := by
  obtain ⟨c, c0, k⟩ := h.ht_piece s n big
  obtain ⟨ϑ, d, b⟩ := exists_bands C w (B.a - 1) (div_pos c0 four_pos)
  choose o one pos worth using b
  have ⟨⟨η0, η1⟩, top⟩ := And.intro p B.top_lt
  have w1 : (1 : ℝ) ≤ w := mod_cast n
  let Y (x τ : ℝ) := B.poly (C.K w) ⊓ (C.K w (x • ϑ 0) ⊓ C.K w ((w - B.top + τ - x) • ϑ 1))
  have piece {x τ} (m : x ∈ Icc 0 (w - 2 * B.top)) (t : τ ∈ Ico (-B.top) B.top) :
      B.Span (C.K w) w τ (Y x τ) ∧ ht (Y x τ) ≤ H / w ∧ w * rk (Y x τ) = B.count (C.K 1) 1 τ := by
    have y : w - B.top + τ - x ∈ Icc (0 : ℝ) w := by constructor <;> linarith [m.1, m.2, t.1, t.2]
    have a := (worth 0 x ⟨m.1, by linarith [m.2]⟩).add s (worth 1 _ y)
    have low : B.Low w τ _ := ⟨a.1, fun z q => (lt_or_ge 0 (ϑ 0 z)).elim (pos 0 z) fun l => pos 1 z (pos_of_mul_pos_right (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at q; nlinarith [m.1]) y.1), by
        simp [Rules.mass_add ((o 0).smul m.1).profile ((o 1).smul y.1).profile, one]⟩
    replace k := k τ t _ low (a.mono (by linarith))
    simp only [Y]
    rw [← (C.K_add ((o 0).smul m.1) ((o 1).smul y.1) (fun z a b => d z (pos_of_mul_pos_right a m.1) (pos_of_mul_pos_right b y.1))
      (by simp only [Rules.mass_smul, one]; linarith [t.2])).1]
    exact ⟨.piece low k.1, k.2, (h.rk_piece n t low).trans (h.count_eq n t)⟩
  have anti {x σ τ} (m : x ∈ Icc 0 (w - 2 * B.top)) (a : -B.top ≤ σ) (l : σ ≤ τ) (b : τ < B.top) :
      C.K w ((w - B.top + τ - x) • ϑ 1) ≤ C.K w ((w - B.top + σ - x) • ϑ 1) :=
    C.K_anti ((o 1).smul (by linarith [m.2])) ((o 1).smul (by linarith [m.2])) (by rw [Rules.mass_smul, one]; linarith [m.1])
      (smul_le_smul_of_nonneg_right (by linarith) (o 1).1)
  obtain ⟨M, M1, M2⟩ : ∃ M : ℕ, w - 2 * B.top ≤ M * η ∧ (M - 1) * η ≤ w - 2 * B.top := ⟨_, (div_le_iff₀ η0).1 (Nat.le_ceil _),
    (le_div_iff₀ η0).1 (sub_le_iff_le_add.2 (Nat.ceil_lt_add_one (div_nonneg (by linarith) η0.le)).le)⟩
  have mem {i} (l : i < M) : i * η ∈ Icc 0 (w - 2 * B.top) := ⟨by positivity, by nlinarith [show (i : ℝ) + 1 ≤ M from mod_cast l]⟩
  refine ⟨fun τ => (Finset.range M).sup fun i => Y (i * η) τ, fun σ a τ b l => Finset.sup_mono_fun fun i m =>
    inf_le_inf_left _ (inf_le_inf_left _ (anti (mem (Finset.mem_range.1 m)) a.1 l b.2)), fun τ a b => ?_⟩
  have t : τ ∈ Ico (-B.top) B.top := ⟨a, by linarith⟩
  have key : ∀ j ≤ M, letI X := (Finset.range j).sup fun i => Y (i * η) τ; B.Span (C.K w) w τ X ∧ ht X ≤ j * (H / w) ∧
      j * (B.count (C.K 1) 1 τ - B.count (C.K 1) 1 (τ + η)) ≤ w * rk X := by
    intro j l
    induction j with
    | zero => exact ⟨.bot, by simp [rk_bot]⟩
    | succ j ih =>
      have ⟨i1, i2, i3⟩ := ih (by lia); have ⟨y1, y2, y3⟩ := piece (mem l) t
      have le : (Finset.range j).sup (fun i => Y (i * η) τ) ≤ C.K w ((w - B.top + (τ + η) - j * η) • ϑ 1) := Finset.sup_le fun i m => by
        rw [Finset.mem_range] at m
        have a := mem l; have b := mem (m.trans l)
        exact inf_le_of_right_le (inf_le_of_right_le (C.K_anti ((o 1).smul (by linarith [a.2])) ((o 1).smul (by linarith [b.2]))
          (by rw [Rules.mass_smul, one]; linarith [b.1]) (smul_le_smul_of_nonneg_right (by nlinarith [show (i : ℝ) + 1 ≤ j from mod_cast m]) (o 1).1)))
      rw [Finset.range_add_one, Finset.sup_insert, Nat.cast_succ]
      generalize (Finset.range j).sup (fun i => Y (i * η) τ) = X at *
      have : Y (j * η) τ ⊓ X ≤ Y (j * η) (τ + η) := by simp only [Y]; order
      exact ⟨y1.sup i1, by linarith [ht_sup_le (y1.bundle_of_span h n) (i1.bundle_of_span h n)], by
        linarith [(piece (mem l) ⟨by linarith, b⟩).2.2, mul_le_mul_of_nonneg_left (rk_mono this) w.cast_nonneg,
          congrArg ((w : ℝ) * ·) (rk_sup_add_inf (Y (j * η) τ) X)]⟩
  obtain ⟨x1, x2, x3⟩ := key M le_rfl
  have y := piece (x := 0) ⟨le_rfl, by linarith⟩ t
  have H0 := (ht_nonneg (y.1.bundle_of_span h n)).trans y.2.1
  dsimp only
  generalize (Finset.range M).sup (fun i => Y (i * η) τ) = X at *
  refine ⟨x1, by grw [x2, ← mul_assoc, show η * M ≤ w by linarith, mul_div_cancel₀ _ (by positivity)], ?_⟩
  generalize B.count (C.K 1) 1 τ - B.count (C.K 1) 1 (τ + η) = Δ at *
  rcases le_total Δ 0 with l | l
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) l).trans (mul_nonneg η0.le (rk_nonneg _))
  have : w * (1 - 2 * B.top) ≤ M * η := by nlinarith
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right this l, mul_le_mul_of_nonneg_left x3 η0.le]) (one_pos.trans_le w1)

end Fits
end Board
end FiniteCoverTheory.Converse.Global
