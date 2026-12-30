import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.PolynomialAction
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags MeasureTheory NeutralBundleDegrees Surface Real
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} {K : Cells 𝒟 G} [Terms W K] [Group G] [Fintype G]

def Splitting (φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)) (ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)) (L : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (E : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (e : ℝ) : Prop :=
  ∀ z t, GaussianFoundations.Flag.excess z (av L) t ≤ GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map (av C) φ + GaussianFoundations.Flag.map z ψ) (av fun v => (GaussianFoundations.Flag.map (C v) φ + E v)) t + e

namespace Lift
variable {Q : Surface K} (g : Lift K) {S : Finset ℕ} {p p' : ℕ} {c e m t τ : ℝ} {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)}
  {U : GaussianFoundations.Flag (W.Sub Unit)} {B : Strip G} {c' : GaussianFoundations.Flag (W.Sub Unit)}

variable (Q) in
structure Fits (S : Finset ℕ) (p p' : ℕ) (c : ℝ) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (U : GaussianFoundations.Flag (W.Sub Unit)) : Prop where
  frame : Q.Frame S p p' c
  small : Q.Small S C
  spans : Q.Spans S p p' c C U
  fixed (v t) : right ((C v) t) ∈ g.fixed

structure Centred (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (c' : GaussianFoundations.Flag (W.Sub Unit)) : Prop where
  len_eq : GaussianFoundations.Flag.mean g.c₀ = 0
  neutral : Neutral c'
  central (v) : Central g.c₀ c' (C v)

theorem flat_horizontalVanishing (h : Q.Good p) (a : ℝ) : g.Flat (Q.horizontalVanishing p a) := ⟨g.left_mem _, eht_horizontalVanishing h a⟩

variable {g}

namespace Fits
variable (h : g.Fits Q S p p' c C U)
include h

theorem flat (t : ℝ) : g.Flat (U t) := ⟨h.spans.made _ (fun Y _ => g.left_mem Y) h.fixed t, neutral_iff.1 h.spans.neutral t⟩

theorem marks {ν : ℝ} (pos : 0 < ν) (σ : G) :
    g.Marks (turn (fun v => (GaussianFoundations.Flag.map (Q.base S p p' v) left + GaussianFoundations.Flag.map (C v) right)) ν σ) := by
  refine ⟨(h.frame.marked.isMarking.prod h.small.isMarking Host.isProd).turn ν σ, fun v => neutral_dil pos.le
    (neutral_flag_add (neutral_map Host.isEmb_left (h.frame.neutral_base _)) (neutral_map Host.isEmb_right (h.small.neutral _))),
    fun v => GaussianFoundations.Flag.ext fun t => ?_⟩
  rw [map_apply_of_isSpec (g.isEmb v).embed.toIsSpec, map_apply_of_isSpec g.emb.toIsSpec, turn, GaussianFoundations.Flag.smul_apply _ pos]
  exact step_add_mem_cone₂ (D := g.fixed) (fun t => by rw [map_apply_of_isSpec Host.left_embed.toIsSpec]; exact g.left_mem _)
    (fun t => by rw [map_apply_of_isSpec right_embed.toIsSpec]; exact h.fixed _ _) _ v

theorem splits (k : g.Centred C c') (thin : Thin B) {ν : ℝ} (pos : 0 < ν) (σ : G) (t : ℝ) :
    g.Splits (turn (fun v => (GaussianFoundations.Flag.map (Q.base S p p' v) left + GaussianFoundations.Flag.map (C v) right)) ν σ) (Q.stripVanishing B ⊔ U t) := by
  have o := (k.central (0, 1)).opposite
  have l : GaussianFoundations.Flag.mean c' = 0 := by simpa [k.len_eq] using congrArg GaussianFoundations.Flag.mean o
  have sum (x : GaussianFoundations.Flag (W.Sub Unit)) {y} (c : Central g.c₀ c' y) : Central g.c (GaussianFoundations.Flag.map c' right) (GaussianFoundations.Flag.map x left + GaussianFoundations.Flag.map y right) :=
    ⟨by rw [g.c_eq, ← right_embed.map_add, o, GaussianFoundations.Flag.map_zero _],
      by simpa [g.c_eq, (indep Host.isProd).pair_right, l, k.len_eq] using c.le⟩
  have op := (sum 0 (.zero o)).opposite
  have left (Y) : left Y ∈ Central.lattice op := by
    have := sum (GaussianFoundations.Flag.ind Y) (.zero o)
    rwa [GaussianFoundations.Flag.map_zero _, FiniteCoverTheory.Flags.coneAdd_zero₂, map_ind_of_isSpec Host.left_embed.toIsSpec] at this
  have cen : Central _ _ _ := (Central.lattice op).supClosed (left (Q.ker B)) <| h.spans.made _ (fun Y _ => left Y) (fun v t => by
    have := sum 0 ((k.central v).step t)
    rwa [GaussianFoundations.Flag.map_zero _, FiniteCoverTheory.Flags.flag_zero_add, map_ind_of_isSpec right_embed.toIsSpec] at this) t
  refine ⟨ht_sup_ne thin.eht_stripVanishing_ne_top (h.flat t).fin, g.fixed.supClosed (g.left_mem _) (h.flat t).mem, fun v => ?_⟩
  have := J_add_pair_le v (GaussianFoundations.Flag.ind (Q.stripVanishing B ⊔ U t)) (neutral_flag_add ((h.marks pos σ).neutral v) g.is.neutral_c)
    (neutral_map Host.isEmb_right k.neutral)
  rw [add_add_cancel_of_pair_add_pair op (by exact ((sum _ (k.central _)).dil pos.le).eq)] at this
  linarith [cen.eq]

theorem sup_eq (thin : Thin B) (le : B.mass ≤ m) (le' : m ≤ t) :
    Q.stripVanishing B ⊔ U t ⊓ Q.horizontalVanishing p' (t - m) = Q.stripVanishing B ⊔ U t := by
  have a := h.spans.gap_ker (t := t) thin (sub_nonneg.2 le') (le_max_of_le_left (by linarith))
  have b := h.spans.gap_ker (t := t) thin le_rfl (le_max_of_le_left (by linarith))
  rw [horizontalVanishing_of_nonpos h.frame.snd le_rfl, inf_top_eq] at b
  rw [FiniteCoverTheory.Flags.excess_eq_rank_sup_sub, sup_comm] at a b
  exact GaussianFoundations.eq_of_le_of_rk_le (sup_le_sup_left inf_le_left _) (by linarith)

theorem le_sum_strip (k : g.Centred C c') (thin : Thin B) (split : Splitting g.φ g.ψ g.L g.E₀ (turn C (exp B.lo) B.σ) e)
    (τ0 : 0 < τ) (le : B.mass ≤ m) (le' : m ≤ t) (low : t ≤ 3 / 4) {n : ℕ} (big : 1 < t + n * τ) :
    B.mass * ((∫ u in -g.s..g.s, GaussianFoundations.Flag.excess g.z (av g.L) u) - g.loss - 2 * g.s * (e + exp B.lo * (m + 2 * τ + 3 * Q.slack c B))) ≤
      ∑ j ∈ .range n, g.gain g.E 0 (U (t + j * τ) ⊓ Q.horizontalVanishing p' (t + j * τ - m) ⊓ (Q.stripVanishing B ⊔ U (t + (j + 1 : ℕ) * τ)))
        (U (t + j * τ) ⊓ Q.horizontalVanishing p' (t + j * τ - m)) := by
  have degT := h.frame.degree_strip_jets_le thin
  have elam : ((exp B.lo : ℝ) • lam C B) = GaussianFoundations.Flag.shift (av (turn C (exp B.lo) B.σ)) (exp B.lo) := by
    rw [lam, GaussianFoundations.Flag.smul_shift _ (exp_nonneg _), dil_translateAverage _ (exp_pos _), mul_one]
  have pos := exp_pos B.lo
  generalize exp B.lo = ν at *
  have m0 := thin.mass_pos
  have mt (j : ℕ) : m ≤ t + j * τ := le_add_of_le_of_nonneg le' (by positivity)
  have mk := h.marks pos B.σ
  have sp (j : ℕ) := h.splits k thin pos B.σ (t + j * τ)
  set N := turn (fun v => (GaussianFoundations.Flag.map (Q.base S p p' v) left + GaussianFoundations.Flag.map (C v) right)) ν B.σ with hN
  set V : ℕ → W.Sub Unit := fun j => Q.stripVanishing B ⊔ U (t + j * τ)
  set M := fun v => (GaussianFoundations.Flag.map (turn C ν B.σ v) g.φ + g.E₀ v) with hM
  have mT := h.frame.marked.isMarking.turn ν B.σ
  have mM : IsMarking K.Split M := ((h.small.isMarking.turn ν B.σ).push g.prod₀.left).map₂ g.marking₀ (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd)
  have star : g.star N = fun v => (GaussianFoundations.Flag.map (turn (Q.base S p p') ν B.σ v) left + GaussianFoundations.Flag.map (M v) right) := funext fun v => by
    rw [Gates.star, hN, turn_prod Host.isProd, g.emb.map_add, g.map_left_map_Phi, g.map_right_map_Phi, g.E_eq]
    simpa [GaussianFoundations.Flag.map_zero _] using
      (indep Host.isProd).map_add_map_add_map_add_map (turn (Q.base S p p') ν B.σ v) 0 (GaussianFoundations.Flag.map (turn C ν B.σ v) g.φ) (g.E₀ v)
  have anti : Antitone V := fun i j le => sup_le_sup_left (GaussianFoundations.Flag.antitone U (by gcongr)) _
  have nest (j) : Nest (V (j + 1)) (V j) := ⟨anti j.le_succ, (sp _).fin, (sp _).fin⟩
  have top : V 0 = ⊤ := by
    have b := h.spans.gap_ker (t := t) thin le_rfl (le_max_of_le_left (by linarith))
    rw [horizontalVanishing_of_nonpos h.frame.snd le_rfl, inf_top_eq, FiniteCoverTheory.Flags.excess_eq_rank_sup_sub, sup_comm, h.small.rho_eq_one low, thin.rk_stripVanishing] at b
    exact GaussianFoundations.eq_of_le_of_rk_le le_top (by simp only [V, Nat.cast_zero, zero_mul, add_zero, len_top, total_eq]; linarith)
  have bot : V n = Q.stripVanishing B := by simp only [V, step_eq_bot h.spans.inCap big, sup_bot_eq]
  have cyl {Z} (f : extendedHeight Z ≠ ∞) := degree_cylinder_eq Host.isProd mT mM (le_top (a := Q.ker B)) thin.ht_ker (by simp) ((ht_emb g.prod₀.right Z).trans_ne f)
  simp only [← star, ← g.cylinder_left_top, g.prod₀.right.embed.rk_eq, thin.len_ker, len_top, total_eq] at cyl
  have c₀ := cyl (Z := ⊥) (by simp)
  have c₁ := cyl (Z := ⊤) (by simp)
  rw [g.subquotientTensor_bot, g.ψ.bot, degree_bot₂, GaussianFoundations.rk_bot] at c₀
  rw [g.subquotientTensor_top le_top, g.ψ.top, len_top, total_eq] at c₁
  have price : ∫ x, ∑ j ∈ .range n, g.rise (g.star N) (V (j + 1)) (V j) (g.z x) ≤ B.mass * g.loss := by
    have p := pair_steps g.z (av g.L)
    simp only [g.is.mean_av_eq_zero_of_graded, ite_self, sub_zero] at p
    rw [loss, p.2, g.deg_eq.2, ← integral_sub p.1 g.deg_eq.1, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun j _ => g.integrable _ (by simp [Window.rise])
      (by simp [Window.rise, g.subquotientTensor_top, (nest j).le])) ((p.1.sub g.deg_eq.1).const_mul _) fun x => ?_
    have a := mk.sum_rise_le anti top sp (g.fin x) n
    have b := dg_add_mass_le (X := g.ψ (g.z x)) g.marking₀ mM (mM.map fun y => GaussianFoundations.rk (g.z x) * GaussianFoundations.Flag.mean y).toSupp fun v => by
      have := J_add_pair_le v (GaussianFoundations.Flag.ind (g.ψ (g.z x))) (m' := GaussianFoundations.Flag.map (turn C ν B.σ v) g.φ) (g.neutral_E₀ v)
        (neutral_map g.prod₀.left (neutral_dil pos.le (h.small.neutral _)))
      simpa only [hM, GaussianFoundations.Flag.mean_add, g.len_E₀, add_zero, g.prod₀.left.embed.mean, ← map_ind_of_isSpec g.prod₀.right.embed.toIsSpec,
        (indep g.prod₀).symm.pair_push, len_indic, add_comm (g.E₀ v)] using this
    rw [mass_const_mul, ← degree_top_eq_mass_mean] at b
    rw [← mk.dg_star_eq (sp n).mem, ← mk.dg_star_eq g.fixed.top_mem] at a
    change _ ≤ _ * dg _ (g.Φ (V n)) + _ + _ - _ at a
    rw [bot, c₀, c₁, cyl (g.fin x), thin.rk_stripVanishing] at a
    linear_combination a + B.mass * b
  rw [g.Φ.top] at c₁
  have main := g.le_sum_gain mk.marking (r := right) (θ := fun j => ν * (t + j * τ - m)) (n := n)
    (Λ := GaussianFoundations.Flag.shift (av M) (ν * (1 - B.mass))) (y₀ := (GaussianFoundations.Flag.map (GaussianFoundations.Flag.shift ((ν : ℝ) • lam C B) (-(ν * (m + 2 * τ)))) g.φ + GaussianFoundations.Flag.map g.z g.ψ))
    (U := GaussianFoundations.Flag.shift ((ν : ℝ) • (GaussianFoundations.Flag.ind (Q.stripVanishing B) ⊔ U)) (-(ν * (m + 2 * τ)))) right_embed nest top (fun i j le => by dsimp only; gcongr) m0.le
    (fun Z => by
      have := rk_sup_inf_of_isProd Host.isProd (le_top (a := Q.ker B)) Z
      rw [GaussianFoundations.Flag.Map.top, top_inf_eq, thin.len_ker, len_top, total_eq] at this
      rw [bot, g.Φ_left, this]; ring)
    (fun v => by
      have := h.frame.right_le thin pos B.σ ((ν⁻¹ : ℝ) • av M) (v / ν - (1 - B.mass))
      rw [add_sub_cancel, ← GaussianFoundations.Flag.smul_apply _ pos, flag_smul_add, ← map_smul_of_isSpec Host.left_embed.toIsSpec, ← map_smul_of_isSpec right_embed.toIsSpec,
        dil_inv_dil pos, dil_translateAverage _ pos, GaussianFoundations.Flag.smul_apply _ (inv_pos.2 pos)] at this
      rw [bot, g.Φ_left, star, averageProd Host.isProd mT mM, GaussianFoundations.Flag.shift_apply]
      convert this using 3
      field_simp)
    fun j => ⟨ν * (t + j * τ - m - τ), by nlinarith, by
      rw [GaussianFoundations.Flag.shift_apply, GaussianFoundations.Flag.smul_apply _ pos, show (ν * (t + j * τ - m - τ) - -(ν * (m + 2 * τ))) / ν = t + (j + 1 : ℕ) * τ by push_cast; field_simp; ring,
        GaussianFoundations.Flag.sup_apply, GaussianFoundations.Flag.ind_apply, ite_eq_right (by linarith [mt (j + 1)])]
      exact sup_le_sup_right (by split_ifs <;> simp) _⟩
  have near : GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map (GaussianFoundations.Flag.map (GaussianFoundations.Flag.shift ((ν : ℝ) • lam C B) (-(ν * (m + 2 * τ)))) g.φ + GaussianFoundations.Flag.map g.z g.ψ) right)
      (GaussianFoundations.Flag.map (GaussianFoundations.Flag.shift ((ν : ℝ) • (GaussianFoundations.Flag.ind (Q.stripVanishing B) ⊔ U)) (-(ν * (m + 2 * τ)))) g.Φ + GaussianFoundations.Flag.map g.z g.Ψ) 0 ≤ ν * (2 * (B.mass * Q.slack c B)) := by
    rw [right_embed.map_add, ← g.map_right_map_Phi, ← g.map_Psi_eq_map_map_right]
    refine (excess_add_add_le ..).trans ?_
    rw [gap_self, add_zero]
    refine (g.emb.excess _ _ 0).trans_le ?_
    rw [GaussianFoundations.Flag.map_shift, gap_shift, map_smul_of_isSpec right_embed.toIsSpec, FiniteCoverTheory.Flags.gap_dil _ _ pos.le]
    exact mul_le_mul_of_nonneg_left ((gap_mono_left le_sup_right _).trans ((gap_le_d1 ..).trans ((d1_comm ..).trans_le (h.spans.near thin)))) pos.le
  have far := intervalIntegral.integral_mono (μ := volume) (neg_le_self g.nonneg)
    (f := fun u => GaussianFoundations.Flag.excess g.z (av g.L) (-u) + (GaussianFoundations.Flag.mean (av M) + ν * (1 - m - 2 * τ) - e))
    (g := fun u => GaussianFoundations.Flag.mean (GaussianFoundations.Flag.shift (GaussianFoundations.Flag.map (GaussianFoundations.Flag.shift ((ν : ℝ) • lam C B) (-(ν * (m + 2 * τ)))) g.φ + GaussianFoundations.Flag.map g.z g.ψ) u ⊔ GaussianFoundations.Flag.shift (av M) (ν * (1 - B.mass))))
    ((((continuous_call' ..).comp continuous_neg).add continuous_const).intervalIntegrable ..)
    (Monotone.intervalIntegrable fun _ _ le => FiniteCoverTheory.Flags.strictMono_len.monotone (sup_le_sup_right (shift_le_shift le_rfl le) _)) fun u => by
      refine le_trans ?_ (FiniteCoverTheory.Flags.strictMono_len.monotone (sup_le_sup_left (shift_le_shift (s := ν + -(ν * (m + 2 * τ))) le_rfl (by nlinarith)) _))
      have := split g.z (-u)
      rw [call_left (av M), neg_neg, gap_eq_sup] at this
      rw [elam, GaussianFoundations.Flag.shift_shift, GaussianFoundations.Flag.map_shift, GaussianFoundations.Flag.shift_add, shift_right_comm, ← shift_sup, GaussianFoundations.Flag.mean_shift, rate_one]
      linarith
  rw [intervalIntegral.integral_add (by exact ((continuous_call' ..).comp continuous_neg).intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_comp_neg, neg_neg, intervalIntegral.integral_const, smul_eq_mul, mean_av mM, ← degree_top_eq_mass_mean] at far
  rw [bot, c₀, c₁] at main
  refine le_trans ?_ (Finset.sum_le_sum (f := fun j : ℕ => g.gain (g.star N) (ν * (t + j * τ - m)) (V (j + 1)) (V j)) fun j _ => ?_)
  · have s0 := g.nonneg
    linear_combination main + price + 2 * g.s * near + B.mass * far + 2 * g.s * degT + (by positivity : 0 ≤ 2 * g.s * ν * B.mass ^ 2)
  have f := (h.flat (t + j * τ)).inf (g.flat_horizontalVanishing h.frame.snd (t + j * τ - m))
  have n' : Nest (_ ⊓ V (j + 1)) _ := ⟨inf_le_left, ht_inf_ne f.fin (sp _).fin, f.fin⟩
  refine (g.gain_onto mk.marking (nest j) n' inf_le_right ?_).trans ?_
  · rw [sup_right_comm, h.sup_eq thin le (mt j)]
    exact sup_eq_left.2 (le_sup_right.trans (nest j).le)
  have := mk.gain_le (isMarking_over K.Split {p'} fun _ => ν * (t + j * τ - m)).toSupp n' f.ht fun v => by
    rw [hN, turn, GaussianFoundations.Flag.smul_apply _ pos]
    split_ifs with mem
    · rw [Finset.mem_singleton.1 mem, h.frame.base_snd, h.small.zero _ h.frame.snd_notMem, GaussianFoundations.Flag.map_zero _, FiniteCoverTheory.Flags.coneAdd_zero₂,
        map_apply_of_isSpec Host.left_embed.toIsSpec, mul_div_cancel_left₀ _ pos.ne']
      exact inf_le_right
    · rw [zero_div]
      exact inf_le_left.trans (h.spans.obeys _ (by linarith [mt j]))
  rwa [mass_over _ fun _ => ν * (t + j * τ - m), Finset.sum_singleton] at this

end Fits
end Lift
end FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
