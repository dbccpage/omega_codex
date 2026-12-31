import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.HullPointsCells
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.Cones
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.PointSystem
import Gln.AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations.Rounding

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc pr Indep finsetBoxSum)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open MumfordTateTateForms.AS (hd)
open PeriodBoundJetGap (Fld)
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}

section
variable {b : Base} {ι : ExponentialSizeIndexSets b} {F K : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (K j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {z z' : ∀ j, ι.ι j → (W j).M.F}
theorem tight_nr (t : Tight W z) (h : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ a, dist (z j a) (z' j a) ≤ ε) : Tight W z' := fun ε e =>
  (t (ε / 4) (by positivity)).imp fun r a => by
    filter_upwards [a, h (ε / 4) (by positivity)] with j a h s
    linarith [Fil.dist_clip_le_two_mul_of_within (x := z' j s) (Fil.within_clip_self (z j s) r), dist_triangle_left (z' j s) ((z j s).clip r) (z j s), a s, h s]
theorem par_nr (S : Sys W b K) (t : Tight W z) (h : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ a, dist (z j a) (z' j a) ≤ ε) : S.par z = S.par z' :=
  dist_le_zero.1 (le_of_forall_pos_le_add fun ε e => (abs_le_of_sq_le_sq' (le_of_tendsto (S.par_dist _ _ t (tight_nr t h)) ((h ε e).mono fun j a => by
    rw [div_le_iff₀' (ι.pos j), zero_add, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun s _ => pow_le_pow_left₀ dist_nonneg (a s) 2)) (by positivity)).2)
theorem tight_and_limit_finsetBoxSum (S : Sys W b K) {σ : Type} (s : Finset σ) {z : σ → ∀ j, ι.ι j → (W j).M.F} (t : ∀ α, Tight W (z α)) :
    Tight W (fun j a => finsetBoxSum s fun α => z α j a) ∧ S.par (fun j a => finsetBoxSum s fun α => z α j a) = finsetBoxSum s fun α => S.par (z α) := by
  unfold finsetBoxSum
  induction s.toList with
  | nil =>
    have t : Tight W (ι := ι) fun j _ => (0 : (W j).M.F) := tight_of (C := 0) (.of_forall fun _ _ => nrm_zero.le) fun j _ =>
      ⟨0, _, JetTheory.plus_F (JetTheory.Vars.loc_const ()), (HCone.zero_smul _).symm⟩
    exact ⟨t, by simpa using S.par_smul 0 _ t⟩
  | cons α l ih => exact ⟨(t α).box ih.1, (S.par_box _ _ (t α) ih.1).trans (congrArg _ ih.2)⟩
end
theorem iso_map_finsetBoxSum {X Y : Type} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {f : X → Y} (h : Iso f) {σ : Type} (s : Finset σ)
    (u : σ → X) : f (finsetBoxSum s u) = finsetBoxSum s fun α => f (u α) := by
  unfold finsetBoxSum
  induction s.toList with
  | nil => exact nrm_eq_zero.1 ((h.nrm_eq _).trans nrm_zero)
  | cons α l ih => exact (h.box _ _).trans (congrArg _ ih)
namespace Cx
variable (c : Cx A T x)
theorem H_top : Tendsto c.b.H₀ c.UU atTop :=
  ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp c.τ_top)).congr' (c.num.mono fun _ a => a.2.1.symm)
theorem eventually_log_le_tau_sq : ∀ᶠ j in c.UU, c.lg j ≤ c.τ j ^ 2 := by
  filter_upwards [c.tau_le_log_and_log_lt_tau_add_one, c.τ_top.eventually_ge_atTop 2] with j a e
  nlinarith [a.2, show (2 : ℝ) ≤ c.τ j by exact_mod_cast e]
theorem red_sh (v ι) : Sh (c.red v (ι := ι)) := c.g.toGlobalLocalConeSystem.red_lip v ι
variable {c} {ι : ExponentialSizeIndexSets c.b} {H : ℕ → ℕ}
theorem IsContextWindow.sc {v} (h : c.IsContextWindow v) : U.IsLogPrimeScale c.b (fun j => (v j).p) c.lg := ⟨c.tendsto_logScale_atTop₂, 2, by
  filter_upwards [h, c.Q_top.eventually_ge_atTop 7] with j h a
  have h := (mem_pr4.1 h).1
  refine ⟨a.trans h.1, (Real.log_le_log (Nat.cast_pos.2 (v j).p.2.pos) (?_ : _ ≤ (c.Q j : ℝ) ^ 2)).trans_eq (by simp [lg])⟩
  exact_mod_cast h.2.trans (by nlinarith)⟩
section
variable {X} (h : c.mo X ≤ Most c.b c.F (c.hb H)) {y y' : c.K.S.X ι}
include h
theorem red_box (a : y ∈ c.HeightIndexedElementSet H ι) (a' : y' ∈ c.HeightIndexedElementSet H ι) : ∀ᶠ v in c.mo X, c.red v (y ⊞₂ y') = c.red v y ⊞₂ c.red v y' :=
  (red_iso h a a').mono fun v e => map_box (c.red_sh v ι).1 (c.red_sh v ι).2.2 e
theorem red_boxF {σ : Type} (s : Finset σ) {y : σ → c.K.S.X ι} (a : ∀ α, y α ∈ c.HeightIndexedElementSet H ι) :
    finsetBoxSum s y ∈ c.HeightIndexedElementSet H ι ∧ ∀ᶠ v in c.mo X, c.red v (finsetBoxSum s y) = finsetBoxSum s fun α => c.red v (y α) := by
  have k := c.g.toGlobalLocalConeSystem.cn _ ι (c.heightBound_growthCondition H)
  unfold finsetBoxSum
  induction s.toList with
  | nil => exact ⟨k.zero, .of_forall fun v => nrm_eq_zero.1 (((c.red_sh v ι).2.1 _).trans nrm_zero)⟩
  | cons α l ih => exact ⟨k.box (a α) ih.1, ((red_box h (a α) ih.1).and ih.2).mono fun _ e => e.1.trans (congrArg _ e.2)⟩
end
theorem sc_mul {t : ℝ} (h : 0 < t) (r : ℝ) : U.sc t * r = r / √t := by
  rw [U.sc, NNReal.coe_inv, Real.coe_sqrt, Real.coe_toNNReal _ h.le, inv_mul_eq_div]
theorem pt_low {Γ : ℕ → Type} {Y : ∀ j, NameSampleSpace → Γ j} (a : ∀ j, Loc (Y j)) {C : ℝ} (h : ∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j) :
    (∀ p : c.Pl, Tight p.W (ι := ι) fun j _ => U.sc (c.lg j) • FZ (p.W j) (Y j)) ∧ c.K.pt ι Y ∈ c.HeightIndexedElementSet H ι ∧ ∀ v, c.red v (c.K.pt ι Y) = (c.pl v).pt ι Y := by
  have e : ∀ p : c.Pl, ∀ᶠ j in c.UU, nrm (U.sc (c.lg j) • FZ (p.W j) (Y j)) ≤ √C := fun p => by
    filter_upwards [h, c.tendsto_logScale_atTop₂.eventually_gt_atTop 0] with j h o
    rw [nrm_smul, sc_mul o, div_le_iff₀ (Real.sqrt_pos.2 o), ← Real.sqrt_mul' _ o.le]
    exact Real.le_sqrt_of_sq_le ((JetTheory.norm_sq_varFiltration (a j)).trans_le h)
  have t : ∀ p : c.Pl, Tight p.W (ι := ι) fun j _ => U.sc (c.lg j) • FZ (p.W j) (Y j) := fun p =>
    tight_of ((e p).mono fun _ a _ => a) fun j _ => ⟨_, _, JetTheory.plus_F (a j), rfl⟩
  exact ⟨t, c.g.toGlobalLocalConeSystem.par_mem _ _ _ (c.heightBound_growthCondition _) ⟨_, (e c.K).mono fun j e _ => ⟨⟨_, _, JetTheory.plus_F (a j), rfl⟩, e⟩⟩, fun v =>
    (c.g.toGlobalLocalConeSystem.red_par v _ _ (t c.K)).trans (congrArg _ (funext₂ fun j _ => (Fil.mapVal_smul _ _ _ _ _).trans (congrArg _ (A.reduceFiltration_F _ (JetTheory.plus_F (a j))))))⟩
end Cx

end JetModuleSystems.S
