import Gln.GaussianModel.Arakelov.Currents.Torsion
import Gln.GaussianModel.Arakelov.Currents.ModelMeasures
import Gln.GaussianModel.Arakelov.GradedModules.Basic
import Gln.GaussianModel.QuaternionForms.Length.Theorems
import Gln.GaussianModel.QuaternionForms.Length.Matrix.Module

noncomputable section
namespace Arakelov.Locus
open Filter Function MulOpposite Arakelov.Graded QuaternionForms
open Fintype (card)
open scoped ENNReal
variable {σ ι A B R E : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Ring B] [Ring R] [VField E] {Y : Locus σ ι A} {τ : Maass.Scale}
  {ℬ : Graded (MetrisedLineBundle σ ι) B} {r : ℕ} {x : ℬ.Axes r} {S T : ℬ.Mod (𝒪 E)ᵐᵒᵖ} {a b c : MetrisedLineBundle σ ι} {t : ℝ} {f : (σ → ℂ) → ℝ}

section
variable {M N : Type} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [AddCommGroup N] [Module (𝒪 E)ᵐᵒᵖ N]

variable (E M) in
def Embeds : Prop := ∃ (κ : Type) (_ : Finite κ) (i : M →ₗ[(𝒪 E)ᵐᵒᵖ] κ → 𝒪 E), Injective i

namespace Embeds

theorem of (h : Embeds E N) (i : M →ₗ[(𝒪 E)ᵐᵒᵖ] N) (k : Injective i) : Embeds E M := let ⟨_, f, j, h⟩ := h; ⟨_, f, j ∘ₗ i, h.comp k⟩

theorem pi {κ : Type} [Finite κ] {M : κ → Type} [∀ k, AddCommGroup (M k)] [∀ k, Module (𝒪 E)ᵐᵒᵖ (M k)] (h : ∀ k, Embeds E (M k)) : Embeds E (∀ k, M k) := by
  choose ν _ i h using h
  exact ⟨Sigma ν, inferInstance, .pi fun p => .proj p.2 ∘ₗ i p.1 ∘ₗ .proj p.1, fun _ _ e => funext fun k => h k (funext fun j => by exact congrFun e ⟨k, j⟩)⟩

theorem saturated (h : Embeds E M) : Saturated (⊥ : Submodule (𝒪 E)ᵐᵒᵖ M) := let ⟨_, _, i, h⟩ := h; saturated_bot.of_injective i h

theorem rk_ne_top (h : Embeds E M) (X Z : Submodule (𝒪 E)ᵐᵒᵖ M) : Rk X Z ≠ ∞ := let ⟨_, _, _, h⟩ := h
  ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top _) ((Rk.map_eq h X Z).ge.trans (Rk.mono_left le_top))

theorem share_le (h : Embeds E M) {X Z : Submodule (𝒪 E)ᵐᵒᵖ M} {ε} (l : Rk X Z < ε) : ∀ᶠ s in atTop, share (mulϖ s X) Z ≤ ε := by
  obtain ⟨κ, _, i, h⟩ := h
  obtain ⟨n, p, e⟩ := Levels.exists_onto (Saturated.fg (Rk.closed_closure (X.map i)))
  obtain ⟨W, mono, fg, sup⟩ := Bezout.exists_directed ((Z.map i).comap p)
  rw [← Rk.map_eq h, ← Rk.closure_left, ← e, Rk.map_left, sup, Rk.iSup_right mono.directed_le (i := ∅) (Rk_ne_top Module.Finite.fg_top _)] at l
  obtain ⟨k, l⟩ := iInf_lt_iff.1 l
  obtain ⟨q, onto, ⟨a, eq⟩, -⟩ := Levels.exists_surjective_comap_eq_piIdeal (fg k) (fg k)
  rw [← Rk.comap_eq onto, eq, Submodule.comap_top, ← Levels.piIdeal_top, Levels.gauge_piIdeal, Rk_top_img] at l
  filter_upwards [(ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ((tendsto_rks_atTop (a : E)).const_sub 1)) (by simp)).eventually_le_const l, eventually_ge_atTop 0] with s l s0
  rw [← Submodule.comap_map_eq_of_injective h Z, ← share_map_left, map_mulϖ]
  grw [Rk.le_closure (X.map i), ← e, ← map_mulϖ, share_map_left, sup, ← le_iSup W k, ← l]
  rw [← LinearMap.range_eq_top.2 onto, q.range_eq_map, ← map_mulϖ, share_map_left, eq, ← Levels.piIdeal_top, Levels.mulUniformizer_power, ← share_mulϖ_img s0, Levels.pw, Levels.pw, Mx.MatrixLaw.share_pi]
  simp

theorem level (h : Embeds E M) (X : Submodule (𝒪 E)ᵐᵒᵖ M) : Len X (mulϖ t X) = .ofReal t * Rk X ⊥ := by
  refine (Len.le_of_fg fun Z l g => ?_).antisymm ?_
  · grw [← l, ← h.saturated.Len_level g, sup_bot_eq]
  obtain ⟨κ, f, i, h⟩ := h
  rw [← Len.map_eq h, ← Rk.map_eq h, map_mulϖ, Submodule.map_bot, ← Rk.closure_left]
  generalize X.map i = X
  have g := Saturated.fg (Rk.closed_closure X)
  have lev t := sup_bot_eq (mulϖ t (Rk.closure X)) ▸ saturated_bot.Len_level g t
  refine ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_
  obtain ⟨s, l⟩ := (share_le ⟨κ, f, .id, injective_id⟩ ((Rk.closure_self X).trans_lt (ENNReal.div_pos (mod_cast p.ne' : (ε : ℝ≥0∞) ≠ 0) (ENNReal.ofReal_ne_top (r := t))))).exists
  have le := sup_le (mulϖ_le s _) (Rk.le_closure X)
  have e := (Len.add_of_le (mulϖ_le t _) (mulϖ_mono le_rfl le)).trans (Len.add_of_le le (mulϖ_le t _)).symm
  rw [saturated_bot.Len_mulϖ_eq, add_comm, ENNReal.add_right_inj (ne_top_of_le_ne_top (lev s ▸ ENNReal.mul_ne_top (by simp) (Rk_ne_top g _)) (Len.anti_right le_sup_left)), lev] at e
  grw [e, sup_comm _ X, Len.sup_left, Len_le_mul_share (X := mulϖ s _) (s := t) (le_sup_of_le_right (mulϖ_mono le_rfl le_sup_right))]
  exact add_le_add (Len.anti_right (mulϖ_mono le_rfl le_sup_left)) (by grw [← le_sup_left (a := X), l, ENNReal.mul_div_le])

end Embeds
end

variable (Y τ x R E) in
structure ScalarPowerAction extends Y.Acts τ x where
  π : ℝ → 𝒪 E
  within {b : ℝ} : 0 ≤ b → Within b b (π b : E)
  room : x.Room R
  copy (f : τ → A) : room.copy (ring f) = ring f
  regular : x.IsRegular
  dvd : ∀ n > 0, ∀ᶠ i in τ.𝒰, n ∣ τ.N i

variable (Y) in
structure Below (a b : MetrisedLineBundle σ ι) : Prop where
  left : a ∈ Y.bounded
  right : b ∈ Y.bounded
  fst : a.1 = b.1
  le (v : Y.sphere) : a.2 v ≤ b.2 v

@[simp] theorem const_mem : .const t ∈ Y.bounded := const_bounded t

@[simp] theorem degree_mem (a : ι → ℚ) : (a, 0) ∈ Y.bounded := Smooth.mem (.const 0)

@[simp] theorem unit_mem : .unit ∈ Y.bounded := ⟨_, unit_mem_ball⟩

theorem Below.trans (h : Y.Below a b) (k : Y.Below b c) : Y.Below a c := ⟨h.1, k.2, h.3.trans k.3, fun v => (h.4 v).trans (k.4 v)⟩

theorem below_add (m : a ∈ Y.bounded) (i : (0, f) ∈ Y.bounded) (l : ∀ v : Y.sphere, 0 ≤ f v) : Y.Below a (a + (0, f)) := ⟨m, add_mem m i, by simp, by simpa using l⟩

theorem below_const (m : a ∈ Y.bounded) (l : 0 ≤ t) : Y.Below a (a + .const t) := below_add m const_mem fun _ => l

theorem eventually_below (m : a ∈ Y.bounded) (i : b ∈ Y.bounded) (e : a.1 = b.1) : ∀ᶠ t in atTop, Y.Below a (b + .const t) ∧ 0 ≤ t :=
  (isCompact_range (continuous_bounded (sub_mem m i))).bddAbove.elim fun t h => .and ((eventually_ge_atTop t).mono fun _ l =>
    ⟨m, add_mem i const_mem, by simpa, fun v => sub_le_iff_le_add'.1 ((h ⟨v, rfl⟩).trans l)⟩) (eventually_ge_atTop 0)

variable (T a b) in
abbrev gap := Len ⊤ (T.act a b 1).range

variable (T) in
def rank (a : ι → ℚ) : ℝ := T.len Rk (a, 0)

variable (T) in
def volume (a : MetrisedLineBundle σ ι) : ℝ := limUnder atTop fun t => (gap T (a.1, 0) (a + .const t)).toReal - t * rank T a.1

variable (T) in
abbrev slice {e} (h : 1 ∈ ℬ.deg e) := (Mod.mul T 1 h).range.quot

theorem length_slice {e} (h : 1 ∈ ℬ.deg e) (k : a + e = b) : (slice T h).length Len b = gap T a b := by
  obtain rfl : a = -e + b := by simp [← k]
  exact Mod.Sub.length_quot ..

namespace ScalarPowerAction
variable (φ : Y.ScalarPowerAction R E τ x)

structure IsLattice (T : ℬ.Mod (𝒪 E)ᵐᵒᵖ) : Prop where
  scalar (a : MetrisedLineBundle σ ι) {t : ℝ} : 0 ≤ t → ∀ m, T.act a a (φ.ring (varpi A τ t)) m = op (φ.π t) • m
  embeds : ∀ a ∈ Y.bounded, Embeds E (T a)

theorem varpi_mem (h : Y.Below a (b + .const t)) : φ.ring (varpi A τ t) ∈ ℬ.deg (b - a) :=
  φ.mem ((small_varpi t).mono (fun v => by simpa using h.le v) (by simp [h.fst])) (sub_mem ((add_mem_cancel_right const_mem).1 h.2) h.1)

theorem varpi_mem_zero (l : 0 ≤ t) : φ.ring (varpi A τ t) ∈ ℬ.deg 0 := φ.mem ((small_varpi t).mono (by simp [l]))

@[simp] theorem varpi_zero : varpi A τ 0 = 1 := funext (by simp [varpi])

include φ in
theorem one_mem (h : Y.Below a b) : 1 ∈ ℬ.deg (b - a) := by simpa using φ.varpi_mem (h.trans (below_const h.2 le_rfl))

include φ in
theorem one_mem' (i : (0, f) ∈ Y.bounded) (l : ∀ v : Y.sphere, 0 ≤ f v) : 1 ∈ ℬ.deg (0, f) := by simpa using φ.one_mem (below_add (zero_mem _) i l)

namespace IsLattice
variable {φ}

theorem pi {κ : Type} [Finite κ] {T : κ → _} (h : ∀ k, φ.IsLattice (T k)) : φ.IsLattice (.pi T) :=
  ⟨fun a _ l _ => funext fun k => (h k).scalar a l _, fun a m => .pi fun k => (h k).embeds a m⟩

variable (h : φ.IsLattice T)
include h

theorem sub (i : S.Hom T) (k : ∀ a, Injective (i a)) : φ.IsLattice S := ⟨fun a _ l _ => k a (by rw [i.comm, h.scalar a l, map_smul]), fun a m => (h.embeds a m).of _ (k a)⟩

theorem mod (I : T.Sub) : φ.IsLattice I.mod := h.sub I.incl fun _ => Subtype.val_injective

theorem twist (m : c ∈ Y.bounded) : φ.IsLattice (T.twist c) := ⟨fun _ => h.scalar _, fun _ k => h.embeds _ (add_mem m k)⟩

theorem copy (m : c ∈ Y.bounded) : φ.IsLattice (T.comap φ.room.map (· + c)) :=
  ⟨fun _ _ l _ => by simp [φ.varpi_mem_zero l, φ.copy, h.scalar _ l], fun _ k => h.embeds _ (add_mem k m)⟩

theorem smul_eq_zero (i : a ∈ Y.bounded) (l : 0 ≤ t) {m : T a} : op (φ.π t) • m = 0 → m = 0 := Levels.mem_of_smul (h.embeds a i).saturated (φ.within l).unit

theorem injective (k : Y.Below a b) : Injective (T.act a b 1) := (injective_iff_map_eq_zero _).2 fun m z => by
  obtain ⟨t, j, l⟩ := (eventually_below k.2 k.1 k.3.symm).exists
  exact h.smul_eq_zero k.1 l (by simpa [z, h.scalar a l] using (T.act_act (φ.one_mem k) (φ.varpi_mem j) m).symm)

theorem range_const (i : a ∈ Y.bounded) (l : 0 ≤ t) : (T.act a (a + .const t) 1).range = mulϖ t ⊤ := by
  have k := below_const i l
  have p : φ.ring (varpi A τ (-t)) ∈ ℬ.deg (a + .const t - a) := Graded.cast (φ.mem (small_varpi _))
  have q : φ.ring (varpi A τ t) ∈ ℬ.deg (a - (a + .const t)) := φ.varpi_mem ⟨k.2, k.2, rfl, fun _ => le_rfl⟩
  ext m
  simp only [(φ.within l).mem_mulϖ, ← h.scalar _ l]
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨_, trivial, (T.act_act p (Graded.cast (φ.varpi_mem_zero l)) m).trans (by simp [← map_mul, ← varpi_add])⟩
  · rintro ⟨m, -, rfl⟩; exact ⟨_, (T.act_act q (φ.one_mem k) m).trans (by simp)⟩

theorem gap_add (μ : Gauge _) (p : Y.Below a b) (q : Y.Below b c) : μ ⊤ (T.act a c 1).range = μ ⊤ (T.act b c 1).range + μ ⊤ (T.act a b 1).range := by
  rw [← μ.top_map _ (h.injective q), ← LinearMap.range_comp]; congr 2; ext; simp [T.act_act (φ.one_mem p) (φ.one_mem q)]

theorem rk_eq (i : a ∈ Y.bounded) (j : b ∈ Y.bounded) (e : a.1 = b.1) : T.length Rk a = T.length Rk b := by
  suffices ∀ {a b}, Y.Below a b → T.length Rk a = T.length Rk b from (eventually_below i j e).exists.elim fun t k => (this k.1).trans (this (below_const j k.2)).symm
  intro a b k
  obtain ⟨t, j, l⟩ := (eventually_below k.2 k.1 k.3.symm).exists
  refine (Rk.le_of_map (T.act a b 1) (by simp) fun m _ => (map_eq_zero_iff _ (h.injective k)).1).antisymm (Rk.le_of_map (T.act b a (φ.ring (varpi A τ t))) (by simp) fun m _ (z : _ = _) => ?_)
  exact h.smul_eq_zero k.2 l (by simpa [z, h.scalar b l] using (T.act_act (φ.varpi_mem j) (φ.one_mem k) m).symm)

theorem gap_const (i : a ∈ Y.bounded) (l : 0 ≤ t) : gap T a (a + .const t) = .ofReal t * T.length Rk (a.1, 0) := by
  rw [gap, h.range_const i l, (h.embeds _ (add_mem i const_mem)).level, ← h.rk_eq (add_mem i const_mem) (degree_mem _) (by simp)]

theorem gap_ne_top (k : Y.Below a b) : gap T a b ≠ ∞ := by
  obtain ⟨t, j, l⟩ := (eventually_below k.2 k.1 k.3.symm).exists
  exact (ENNReal.add_ne_top.1 (((h.gap_add Len k j).symm.trans (h.gap_const k.1 l)).trans_ne (ENNReal.mul_ne_top (by simp) ((h.embeds _ (degree_mem _)).rk_ne_top _ _)))).2

theorem toReal_gap_const (i : a ∈ Y.bounded) (l : 0 ≤ t) : (gap T a (a + .const t)).toReal = t * rank T a.1 := by rw [h.gap_const i l, ENNReal.toReal_ofReal_mul _ _ l]; rfl

theorem volume_sub (k : Y.Below a b) : volume T b - volume T a = (gap T a b).toReal := by
  have add {a b c} (p : Y.Below a b) (q : Y.Below b c) : (gap T a c).toReal = (gap T b c).toReal + (gap T a b).toReal := by
    rw [gap, h.gap_add Len p q, ENNReal.toReal_add (h.gap_ne_top q) (h.gap_ne_top p)]
  have eq {a c} (p : Y.Below a c) (q : Y.Below (a.1, 0) c) : volume T a = (gap T (a.1, 0) c).toReal - (gap T a c).toReal :=
    (tendsto_nhds_of_eventually_eq ((eventually_below p.2 p.1 p.3.symm).mono fun t k => by rw [← h.toReal_gap_const p.1 k.2, add p k.1, add q k.1]; ring)).limUnder_eq
  obtain ⟨t, j, l⟩ := (eventually_below (degree_mem _) k.2 rfl).exists
  have i := below_const k.2 l
  rw [eq i j, eq (k.trans i) (k.3 ▸ j), add k i, k.3]; ring

theorem volume_const (i : a ∈ Y.bounded) (t) : volume T (a + .const t) = volume T a + t * rank T a.1 := by
  have j := add_mem i (const_mem (t := t))
  have p := (h.volume_sub (below_const j (abs_nonneg t))).trans (h.toReal_gap_const j (abs_nonneg t))
  have q := (h.volume_sub (below_const i (add_abs_nonneg t))).trans (h.toReal_gap_const i (add_abs_nonneg t))
  rw [show a + .const t + .const |t| = a + .const (t + |t|) by ext <;> simp [add_assoc]] at p
  simp at p; linarith

theorem len_slice (m : a ∈ Y.bounded) (i : (0, f) ∈ Y.bounded) (l) : (slice T (φ.one_mem' i l)).len Len ((0, f) + a) = fwdDiff (0, f) (volume T) a := by
  rw [fwdDiff, h.volume_sub (below_add m i l), Mod.len, length_slice _ (add_comm ..), add_comm]

theorem short (m : a ∈ Y.bounded) (i : (0, f) ∈ Y.bounded) (l) : Mod.Short (T.mul 1 (φ.one_mem' i l)) (Mod.Sub.proj (Mod.mul T 1 (φ.one_mem' i l)).range) a :=
  ⟨h.injective ⟨add_mem (neg_mem i) m, m, by simp, by simpa using l⟩, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩

theorem regular_slice {n : ℕ} (reg : T.Regular x (Y.ball (n + 1 : ℕ))) (i : (0, f) ∈ Y.ball 1) (l) : ((slice T (φ.one_mem' ⟨_, i⟩ l)).twist (0, f)).Regular x (Y.ball n) := fun a m =>
  Mod.Regular.twist (W := {(0, f) + a}) (W' := {a}) (.right (by rintro _ rfl V; exact h.short (add_mem ⟨_, ball_add i m⟩ (nsmul_mem (φ.unit ▸ unit_mem) _)) ⟨_, i⟩ l)
    (reg.twist (by rintro _ rfl; rw [neg_add_cancel_left]; exact ball_le m n.le_succ)) (reg.mono (by rintro _ rfl; exact add_comm a _ ▸ ball_succ m i))) (by simp) a rfl

end IsLattice
end ScalarPowerAction

variable (σ) in
def radius (r : ℕ) := 3 * (outer σ + (card σ + 2)) + 1 + margin σ r + 1

theorem ScalarPowerAction.IsLattice.isVolume {φ : Y.ScalarPowerAction R E τ x} (h : φ.IsLattice T) (reg : T.Regular x (Y.ball (radius σ r))) : Y.IsVolume (volume T) (rank T) := by
  refine ⟨fun _ m => h.volume_const ⟨_, m⟩, fun _ m _ i l => sub_nonneg.1 (by simp [h.volume_sub (below_add ⟨_, m⟩ ⟨_, i⟩ l)]),
    fun w le => ⟨card σ ^ (2 * (w + (card σ + 2)) + 1), by positivity, fun f V i k => ?_⟩⟩
  have l v := (k v).1
  have s : φ.Supports V ((slice T (φ.one_mem' ⟨_, i⟩ l)).twist (0, f)) := ⟨f, 0, i, by simpa using l, fun v => by simpa using (k v).2, fun a _ b e =>
    (Submodule.Quotient.mk_surjective _).forall.2 fun m => (Submodule.Quotient.mk_eq_zero _).2 ⟨T.act _ _ 1 m, (T.act_act_one (by rw [← e]; abel) m).trans (by simp)⟩⟩
  have H := s.lives (w := w) (μ := Len) φ.dvd rfl (h.regular_slice (reg.mono fun _ m => ball_le m (by simp only [radius]; omega)) i l) fun a m => by
    refine (length_slice _ (add_comm ..)).trans_ne ?_; rw [add_comm]; exact h.gap_ne_top (below_add ⟨_, m⟩ ⟨_, i⟩ l)
  have e {a} (m : a ∈ Y.bounded) := (h.len_slice m ⟨_, i⟩ l).symm
  refine ⟨fun D m => by rw [e ⟨_, m⟩, e ⟨_, nsmul_unit_mem _⟩]; exact H.le D m, fun n l F j c D m => .trans ?_ (H.diff n l F j c D m)⟩
  simp only [fwdDiff_iter_eq_sum_shift, e (Y.bounded.add_mem ⟨_, m⟩ (Y.bounded.nsmul_mem ⟨_, j⟩ _))]; rfl

end Arakelov.Locus
