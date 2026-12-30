import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Limit
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.IndexEmbeddings

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open U
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {ι κ : ExponentialSizeIndexSets c.b} {σ : Type} [Fintype σ]
abbrev pp (P : Win c.F) : ℕ → Nat.Primes := fun j => (P j).p
abbrev LargePrimeAuxType (ι : ExponentialSizeIndexSets c.b) := c.BoundedElements₂ (c.Q · ^ (2 * k + 1)) ι
theorem sc_of {X : ℕ → ℕ} {P : Win c.F} (i : ℕ) (h : ∀ᶠ j in c.UU, X j ≤ (P j).p.1 ∧ (P j).p.1 ≤ 2 * X j) (e : ∀ j, X j = c.Q j ^ (i + 1)) : IsLogPrimeScale c.b (pp P) c.lg := ⟨c.tendsto_logScale_atTop₃, (i + 2 : ℕ), by
  filter_upwards [h, c.Q_top.eventually_ge_atTop 7] with j h q
  have a := h
  rw [e] at a
  refine ⟨(q.trans (Nat.le_self_pow (by first | omega | (have := c.lam_ge; omega)) _)).trans a.1, ?_⟩
  rw [lg, ← Real.log_pow]
  refine Real.log_le_log (Nat.cast_pos.2 (P j).p.2.pos) ?_
  exact_mod_cast a.2.trans (by rw [pow_succ' _ (i + 1)]; exact Nat.mul_le_mul_right _ (by first | omega | (have := c.lam_ge; omega)))⟩
theorem WindowInRange.scale_at_large_prime {v} (h : c.WindowInRange v) : IsLogPrimeScale c.b (pp v) c.lg := sc_of 0 (h.bd.mono fun _ a => a.1) fun _ => (pow_one _).symm
theorem scP : ∀ᶠ P in c.mostP, IsLogPrimeScale c.b (pp P) c.lg := inP.mono fun _ h => sc_of (c.lam - 1) h fun j => congrArg (c.Q j ^ ·) (by have := c.lam_ge; omega)
theorem leP : c.mostP ≤ Most c.b c.F (c.hb (c.Q · ^ (2 * k + 1))) :=
  mostP_le ((c.Q_top.eventually_gt_atTop 0).mono fun _ p => Nat.pow_le_pow_right p (by first | omega | (have := c.lam_ge; omega)))
theorem redS (v : Win c.F) : JetModuleSystems.Sh (c.red v (ι := ι)) := c.g.toGlobalLocalConeSystem.red_lip v ι
theorem eventually_reduction_box_add {y y'} (a : y ∈ LargePrimeAuxType ι) (a' : y' ∈ LargePrimeAuxType ι) : ∀ᶠ P in c.mostP, c.red P (y ⊞₂ y') = c.red P y ⊞₂ c.red P y' :=
  (red_iso leP a a').mono fun P e => map_box (redS P).1 (redS P).2.2 e
theorem eventually_inner_reduction_eq {y y'} (a : y ∈ LargePrimeAuxType ι) (a' : y' ∈ LargePrimeAuxType ι) : ∀ᶠ P in c.mostP, ip (c.red P y) (c.red P y') = ip y y' := (red_iso leP a a').mono fun P e => by
  have := dist_sq_eq (c.red P y) (c.red P y')
  rw [e, dist_sq_eq, (redS P).2.1, (redS P).2.1] at this
  linarith
theorem weight_matrix_condition_at_place {v} (h : c.WindowInRange v) (i : ℕ) : c.BoundedElements₂ (fun j => c.wt (pw v 1) j * c.τ j ^ i) ι ⊆ LargePrimeAuxType ι := boundedElements_mono 1 (by
  filter_upwards [(h.weight_littleO i).lt, h.eventually_windowPower_bounds₂ (2 * k - 1), (D_Q' (c := c)).lt] with j a p d
  rw [show 2 * k - 1 + 1 = 2 * k by have := c.pos; omega] at p
  rw [one_mul, pow_succ]
  exact a.le.trans (Nat.mul_le_mul p.2.2 d.le)) ι
theorem Kit.kb (κ : c.Kit) {r} (h : r < 2 * k) : c.g.toGlobalLocalConeSystem.K (κ.H r) ι ⊆ LargePrimeAuxType ι := let ⟨v, i⟩ := (most_in (c := c)).exists
  (κ.H_le r h v ι i).trans (by simpa using weight_matrix_condition_at_place i 0)
theorem int_op (t : Mat (fun _ => ℤ) κ ι) (v : Win c.F) (q : IsQuasiIsomorphism₂ (k := (c.pl v).K) fun j => (t j).map (↑)) : IsQuasiIsomorphism₂ (k := c.F.L) (fun j => (t j).map (↑)) ∧
    ∀ y, c.red v (c.K.S.op (fun j => (t j).map (↑)) y) = (c.pl v).S.op (fun j => (t j).map (↑)) (c.red v y) := by
  have e : ∀ {R : ℕ → Type} [∀ j, CommRing (R j)] (f : ∀ j, 𝓞 (c.F.L j) →+* R j), (fun j => (t j).map ((↑) : ℤ → R j)) =
    fun j => ((t j).map ((↑) : ℤ → 𝓞 (c.F.L j))).map (f j) := fun f => funext fun j => Matrix.ext fun _ _ => (map_intCast (f j) _).symm
  rw [e fun j => (v j).ρ] at q ⊢
  rw [e fun j => algebraMap _ (c.F.L j)]
  exact (c.g.r.hD v).op ι κ _ q
theorem integral_matrix_condition (H : ℕ → ℕ) (t : Mat (fun _ => ℤ) κ ι) (C : ℕ) (q : IsQuasiIsomorphism₂ (k := c.F.L) fun j => (t j).map (↑))
    (h : ∀ᶠ j in c.UU, ∀ a a', |(t j a a' : ℝ)| ≤ Real.exp (C * H j)) (y) : c.K.S.op (fun j => (t j).map (↑)) y ∈ c.BoundedElements₂ H κ ↔ y ∈ c.BoundedElements₂ H ι := by
  have e : (fun j => (t j).map ((↑) : ℤ → c.F.L j)) = fun j => PeriodBoundConeSystems.up ((t j).map ((↑) : ℤ → 𝓞 (c.F.L j))) :=
    funext fun j => Matrix.ext fun _ _ => (map_intCast (algebraMap (𝓞 (c.F.L j)) (c.F.L j)) _).symm
  rw [e] at q ⊢
  refine c.g.toGlobalLocalConeSystem.int_mem _ _ _ _ C (c.heightBound_admissible H) q (h.mono fun j h a a' s => le_trans (le_of_eq ?_) ((h a a').trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_right _ _) C.cast_nonneg)))) y
  rw [← Complex.norm_intCast]
  exact congrArg _ (map_intCast (s.comp (algebraMap (𝓞 (c.F.L j)) (c.F.L j))) _)
namespace Rd
variable {y y' : c.K.S.X ι} {z z' : Mdl ι} (h : Rd y z)
include h
theorem congr (e : ∀ᶠ P in c.mostP, Tight _ (z' P) ∧ (c.pl P).S.par (z P) = (c.pl P).S.par (z' P)) : Rd y z' :=
  ⟨h.1, (h.2.and e).mono fun _ a => ⟨a.2.1, a.1.2.trans a.2.2⟩⟩
theorem nea (e : ∀ᶠ P in c.mostP, Tight _ (z' P) ∧ Nea (W := (c.pl P).W) (z P) (z' P)) : Rd y z' :=
  h.congr ((h.2.and e).mono fun _ a => ⟨a.2.1, limit_eq_of_near _ a.1.1 a.2.1 a.2.2⟩)
theorem smul (s : ℝ≥0) : Rd (s • y) fun P j a => s • z P j a := ⟨(c.isCone_boundCone _ _).smul s h.1, h.2.mono fun P a =>
  ⟨a.1.smul s, ((redS P).2.2 _ _).trans ((congrArg _ a.2).trans ((c.pl P).S.par_smul _ _ a.1).symm)⟩⟩
theorem reading_rename (g : ℕ → Ren) : Rd (c.K.S.ren g y) fun P j a => g j • z P j a := ⟨c.g.toGlobalLocalConeSystem.rename_mem₂ _ _ _ _ h.1, h.2.mono fun P a =>
  ⟨tight_renaming_smul a.1 (fun j _ => g j) fun _ s => s, (c.g.toGlobalLocalConeSystem.reduce_rename₂ _ _ _ _).trans ((congrArg _ a.2).trans ((c.pl P).S.partition_rename _ _ a.1))⟩⟩
theorem cp (ρ : RenamingFamily κ) : Rd (ι := ι.mul κ) (c.K.S.cp ρ y) fun P j a => ρ j a.2 • z P j a.1 := ⟨c.g.toGlobalLocalConeSystem.cp_mem _ _ _ _ (c.heightBound_admissible _) _ h.1, h.2.mono fun P a =>
  ⟨tight_renaming_smul (κ := ι.mul κ) a.1 (fun j s => ρ j s.2) fun _ s => s.1, (c.g.toGlobalLocalConeSystem.red_cp _ _ _ _ _).trans ((congrArg _ a.2).trans ((c.pl P).S.partition_copy _ _ a.1))⟩⟩
theorem cp1 : Rd (ι := ι.mul κ) (c.K.S.cp 1 y) fun P j a => z P j a.1 := by simpa using h.cp (1 : RenamingFamily κ)
theorem op {z' : Mdl κ} (t : Mat (fun _ => ℤ) κ ι) (C : ℕ) (b : ∀ᶠ j in c.UU, ∀ a a', |(t j a a' : ℝ)| ≤ Real.exp (C * (c.Q j ^ (2 * k + 1) : ℕ)))
    (e : ∀ᶠ P in c.mostP, IsQuasiIsomorphism₂ (k := (c.pl P).K) (fun j => (t j).map (↑)) ∧ Tight _ (z' P) ∧
      (c.pl P).S.op (fun j => (t j).map (↑)) ((c.pl P).S.par (z P)) = (c.pl P).S.par (z' P)) : Rd (c.K.S.op (fun j => (t j).map (↑)) y) z' :=
  let ⟨P, a⟩ := e.exists
  ⟨(integral_matrix_condition _ t C (int_op t P a.1).1 b y).2 h.1, (h.2.and e).mono fun P a => ⟨a.2.2.1, ((int_op t P a.2.1).2 y).trans ((congrArg _ a.1.2).trans a.2.2.2)⟩⟩
variable (h' : Rd y' z')
include h'
theorem dist : ∀ᶠ P in c.mostP, dist y y' = dist ((c.pl P).S.par (z P)) ((c.pl P).S.par (z' P)) :=
  ((red_iso leP h.1 h'.1).and (h.2.and h'.2)).mono fun _ a => by rw [← a.1, a.2.1.2, a.2.2.2]
theorem ip : ∀ᶠ P in c.mostP, ip y y' = ip ((c.pl P).S.par (z P)) ((c.pl P).S.par (z' P)) :=
  ((eventually_inner_reduction_eq h.1 h'.1).and (h.2.and h'.2)).mono fun _ a => by rw [← a.1, a.2.1.2, a.2.2.2]
theorem eq (e : ∀ᶠ P in c.mostP, (c.pl P).S.par (z P) = (c.pl P).S.par (z' P)) : y = y' :=
  let ⟨_, a⟩ := ((h.dist h').and e).exists; dist_eq_zero.1 (a.1.trans (dist_eq_zero.2 a.2))
theorem eq_of_eventually_near (e : ∀ᶠ P in c.mostP, Nea (W := (c.pl P).W) (z P) (z' P)) : y = y' :=
  h.eq h' ((e.and (h.2.and h'.2)).mono fun _ a => limit_eq_of_near _ a.2.1.1 a.2.2.1 a.1)
theorem le_inner_of_readings {s : ℝ} (e : ∀ᶠ P in c.mostP, ∀ᶠ u in ae ι, s ≤ HCone.ip (z P u.1 u.2) (z' P u.1 u.2)) : s ≤ HCone.ip y y' :=
  let ⟨_, a⟩ := ((h.ip h').and (e.and (h.2.and h'.2))).exists; (le_inner_limit_of_eventually_le _ a.2.2.1.1 a.2.2.2.1 a.2.1).trans a.1.ge
theorem inner_eq_of_tendsto {s : ℝ} (e : ∀ᶠ P in c.mostP, Tendsto (fun u : Pt ι => HCone.ip (z P u.1 u.2) (z' P u.1 u.2)) (ae ι) (𝓝 s)) : HCone.ip y y' = s :=
  let ⟨_, a⟩ := ((h.ip h').and (e.and (h.2.and h'.2))).exists; a.1.trans (inner_limit_eq_of_tendsto _ a.2.2.1.1 a.2.2.2.1 a.2.1)
theorem inner_le_inner_of_readings {u u' : c.K.S.X ι} {s s'} (g : Rd u s) (g' : Rd u' s') (e : ∀ᶠ P in c.mostP, ∀ ε > 0, ∀ᶠ a in ae ι,
    HCone.ip (z P a.1 a.2) (z' P a.1 a.2) ≤ HCone.ip (s P a.1 a.2) (s' P a.1 a.2) + ε) : HCone.ip y y' ≤ HCone.ip u u' :=
  let ⟨_, a, a', e, p, p', q, q'⟩ := ((h.ip h').and ((g.ip g').and (e.and (h.2.and (h'.2.and (g.2.and g'.2)))))).exists
  a.trans_le ((inner_limit_le_of_pointwise_le _ _ p.1 p'.1 q.1 q'.1 e).trans a'.ge)
theorem box : Rd (y ⊞₂ y') fun P j a => z P j a ⊞₂ z' P j a := ⟨(c.isCone_boundCone _ _).box h.1 h'.1, ((eventually_reduction_box_add h.1 h'.1).and (h.2.and h'.2)).mono fun P a =>
  ⟨a.2.1.1.box a.2.2.1, a.1.trans ((congrArg₂ _ a.2.1.2 a.2.2.2).trans ((c.pl P).S.par_box _ _ a.2.1.1 a.2.2.1).symm)⟩⟩
omit h h'
theorem uniq (h : Rd y z) (h' : Rd y' z) : y = y' := h.eq h' (.of_forall fun _ => rfl)
theorem zero : Rd (0 : c.K.S.X ι) fun _ _ _ => 0 := ⟨(c.isCone_boundCone _ _).zero, .of_forall fun P =>
  ⟨tight_zero, (nrm_eq_zero.1 (((redS P).2.1 _).trans nrm_zero)).trans (U.par_zero _).symm⟩⟩
theorem reading_finset_box {B : Type} (s : Finset B) {y : B → c.K.S.X ι} {z : B → Mdl ι} (h : ∀ α, Rd (y α) (z α)) : Rd (finsetBoxSum s y) fun P j a => finsetBoxSum s fun α => z α P j a := by
  unfold finsetBoxSum
  induction s.toList with
  | nil => exact zero
  | cons α l ih => exact (h α).box ih
theorem bS (N : ℕ) {y : ℕ → c.K.S.X ι} {z : ℕ → Mdl ι} (h : ∀ i < N, Rd (y i) (z i)) : Rd (boxSum y N) fun P j a => boxSum (z · P j a) N := by
  induction N with
  | zero => exact zero
  | succ N ih => exact (ih fun i l => h i (by first | omega | (have := c.lam_ge; omega))).box (h N (by first | omega | (have := c.lam_ge; omega)))
theorem sN (N : ℕ) {y : ℕ → c.K.S.X ι} {z : ℕ → Mdl ι} (h : ∀ i, Rd (y i) (z i)) : Rd (sN y N) fun P j a => sN (z · P j a) N := by
  simp only [JetTheory.sN, bS_eq]
  exact (bS N fun i _ => h i).smul _
theorem lim {y : ℕ → c.K.S.X ι} (a : ∀ N, y N ∈ LargePrimeAuxType ι) {ε : ℕ → ℝ} (t : Tendsto ε atTop (𝓝 0))
    (h : ∀ N, ∀ᶠ P in c.mostP, Tight _ (z P) ∧ Dist.dist (c.red P (y N)) ((c.pl P).S.par (z P)) ≤ ε N) : ∃ u, Tendsto y atTop (𝓝 u) ∧ Rd u z := by
  have : CauchySeq y := Metric.cauchySeq_iff.2 fun e p => let ⟨N, l⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (half_pos p)))
    ⟨N, fun i p i' p' => let ⟨_, u, v, w⟩ := ((red_iso leP (a i) (a i')).and ((h i).and (h i'))).exists
      u.symm.trans_lt ((dist_triangle_right _ _ _).trans_lt (by linarith [l i p, l i' p', v.2, w.2]))⟩
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete this
  exact ⟨u, hu, (c.isClosed_boundCone _ _).mem_of_tendsto hu (.of_forall a), (eventually_countable_forall.2 h).mono fun P h => ⟨(h 0).1,
    tendsto_nhds_unique (((redS P).1.continuous.tendsto u).comp hu) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun N => (h N).2) t))⟩⟩
theorem pt {Γ : ℕ → Type} {Y : ∀ j, NameSampleSpace → Γ j} (a : ∀ j, Loc (Y j)) {C : ℝ} (h : ∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j) :
    Rd (c.K.pt ι Y) fun _ j _ => U.sc (c.lg j) • FZ _ (Y j) := by
  have e : ∀ p : c.Pl, ∀ᶠ j in c.UU, nrm (U.sc (c.lg j) • FZ (p.W j) (Y j)) ≤ √C := fun p => by
    filter_upwards [h, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0] with j h o
    refine Real.le_sqrt_of_sq_le ?_
    rwa [nrm_smul, mul_pow, sc_sq o.le, JetTheory.norm_sq_varFiltration (a j), inv_mul_le_iff₀' o]
  have t : ∀ p : c.Pl, Tight p.W (ι := ι) fun j _ => U.sc (c.lg j) • FZ (p.W j) (Y j) := fun p =>
    tight_of ((e p).mono fun _ a _ => a) fun j _ => ⟨_, _, JetTheory.plus_F (a j), rfl⟩
  exact ⟨c.g.toGlobalLocalConeSystem.par_mem _ _ _ (c.heightBound_admissible _) ⟨_, (e c.K).mono fun j e _ => ⟨⟨_, _, JetTheory.plus_F (a j), rfl⟩, e⟩⟩, .of_forall fun v => ⟨t (c.pl v),
    (c.g.toGlobalLocalConeSystem.red_par v _ _ (t c.K)).trans (congrArg _ (funext₂ fun j _ => (Fil.mapVal_smul _ _ _ _ _).trans (congrArg _ (A.reduceFiltration_F _ (JetTheory.plus_F (a j))))))⟩⟩
end Rd
theorem HatI.hat {p w 𝓘} {V : IntegerVariableFamily ι σ} {E} (h : HatI p w 𝓘 V E) : ∀ᶠ u in ae ι, Hat (c.lg u.1) (E u.1 u.2) (V u.1 u.2) := h.2
theorem HatI.hh {p w 𝓘} {V : IntegerVariableFamily ι σ} {E} (h : HatI p w 𝓘 V E) : Hh p w c.lg V := h.hat.mono fun _ a => ⟨_, a⟩
theorem HatI.wh {p w 𝓘} {V : IntegerVariableFamily ι σ} {E} (h : HatI p w 𝓘 V E) (s : IsLogPrimeScale c.b p c.lg) : IsUniformHatOf c.lg E V := .of s h.hat
theorem hatI_of {p w} {V : IntegerVariableFamily ι σ} (h : Hh p w c.lg V) : ∃ E, HatI p w (fun _ => ∅) V E := by
  have : ∀ j s, ∃ E : σ → NameSampleSpace → ZMod ((p j).1 ^ w), JointlyUniform E ∧ ((∃ E : σ → NameSampleSpace → ZMod ((p j).1 ^ w), Hat (c.lg j) E (V j s)) → Hat (c.lg j) E (V j s)) := fun j s => by
    by_cases e : ∃ E : σ → NameSampleSpace → ZMod ((p j).1 ^ w), Hat (c.lg j) E (V j s)
    · exact e.imp fun _ a => ⟨a.1, fun _ => a⟩
    · obtain ⟨E, -, -, u, -⟩ := JetTheory.exists_fresh (σ → ZMod ((p j).1 ^ w)) ∅
      exact ⟨fun α ω => E ω α, u, fun a => absurd a e⟩
  choose E u a using this
  exact ⟨E, fun j s => ⟨u j s, (JetTheory.Vars.indep_const (u j s).1).mono (fun _ _ e => e) fun _ _ _ => funext fun y => absurd y.2 (Finset.notMem_empty _)⟩,
    (Eventually.mono h fun _ => a _ _ : ∀ᶠ y in ae ι, Hat (c.lg y.1) (E y.1 y.2) (V y.1 y.2))⟩
variable {V : U.IndexedVariables ι} {r : ℕ} {y y' : c.K.S.X ι}
theorem has_iff : Has V ↔ ∀ᶠ P in c.mostP, Hh (pp P) 1 c.lg fun j s (_ : Unit) => V j s :=
  ⟨fun h => Eventually.mono h fun _ ⟨_, a⟩ => a.hh, fun h => h.mono fun _ => hatI_of⟩
theorem Has.cp (h : Has V) : Has (ι := ι.mul κ) fun j s => V j s.1 := has_iff.2 ((has_iff.1 h).mono fun P a =>
  (ae_mul (ι := ι) (κ := κ)).eventually (p := fun u : Pt ι => ∃ E : Unit → NameSampleSpace → ZMod ((pp P u.1).1 ^ 1), Hat (c.lg u.1) E fun _ => V u.1 u.2) a)
theorem At.cp (h : At r V y) : At (ι := ι.mul κ) r (fun j s => V j s.1) (c.K.S.cp 1 y) := by
  unfold At at h ⊢
  exact h.cp1
theorem At.uniq (h : At r V y) (h' : At r V y') : y = y' := Rd.uniq h h'
theorem At.congr {V'} (h : At r V y) (e : ∀ᶠ j in c.UU, V j = V' j) : At r V' y := Rd.congr h (h.2.mono fun _ a =>
  ⟨a.1.congr (e.mono fun _ e => by simp only [e]), Sys.par_congr _ a.1 (e.mono fun _ e => by simp only [e])⟩)
abbrev bw (c : Rc A 𝕂 k ℛ 𝒞) (r : ℕ) (P : Win c.F) (j : ℕ) : JetWeights₂ Unit (P j).p.1 1 := U.cf _ 1 (c.wa r j) (c.wb r j) fun _ => 1
theorem at_iff : At r V y ↔ Rd y fun P j s => zk c.𝒮₁ _ (c.lg j) (c.bw r P j) fun _ => V j s := by simp only [At, singleJetSum_eq_integerJetSum]
theorem Kit.at (κ : c.Kit) (h : r < 2 * k) (a : AdmI c.lg (c.LP 10) V) : At r V (κ.st r V) := ⟨κ.kb h ((κ.y r).mem ι V), ((κ.atP r h).and scP).mono fun P s =>
  ⟨by simpa only [singleJetSum_eq_integerJetSum] using tight_intJetSum s.2 (fun _ => sum_jetCoeff_le_one _) fun j s (_ : Unit) => V j s, s.1 ι V a⟩⟩
end Rc

end TranscendenceDegreeOne.E
