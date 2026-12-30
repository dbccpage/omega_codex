import Gln.GaussianModel.FiniteCovers.Entropy.FlagIndependence
import Gln.GaussianModel.FiniteCovers.Entropy.LeadingDigits.SingleOffset

noncomputable section
namespace FiniteCoverTheory.Entropy.Model
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives ProbabilityTheory Function Offset Filter
open scoped BigOperators

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω A : Type} {α : Type*}

def lead (M : Model G Ω) (B : ℕ) (x : Ω → UnitAddCircle) : L.SubspaceFlag := Offset.limit G B fun s => x (M.lens.get s)

private theorem exists_separate (M : Model G Ω) (l : Lens Ω A) : ∃ (N : Model G Ω) (S V : Finset Reg),
    DependsOn (fun s => l.rest (N.lens.get s)) S ∧ DependsOn (fun s => l.get (N.lens.get s)) V ∧ Disjoint S V := by
  have := M.finite; have := (M.restrict l).finite; have := (M.restrict l).nonempty
  obtain ⟨o⟩ := M.nonempty
  have : Nonempty {ω // l.get ω = l.get o} := ⟨o, rfl⟩
  obtain ⟨S, _, u, -⟩ := exists_fresh G {ω // l.get ω = l.get o} ∅
  obtain ⟨V, _, v, D⟩ := exists_fresh G A S
  obtain ⟨P, a, b⟩ := u.exists_prod v D
  rw [← a] at u; rw [← b] at v
  refine ⟨P.restrict (.ofEquiv ⟨fun p => l.set p.2 p.1, fun ω => (⟨l.set (l.get o) ω, by simp⟩, l.get ω), fun ⟨⟨ω, e⟩, a⟩ => ?_, fun _ => by simp⟩),
    S, V, by simpa [restrict] using depends_map u.get (l.rest ·.1), by simpa [restrict] using depends_map v.get id, D⟩
  exact Prod.ext (Subtype.ext ((l.set_set ..).trans ((congrArg (l.set · ω) e.symm).trans (l.set_get ω)))) (l.get_set ..)

variable (M : Model G Ω) (B : ℕ) (x x' : Ω → UnitAddCircle) (k : Ω → α)

theorem converges_lead : Converges (fun n => Offset.cut G B (reg n) fun s => x (M.lens.get s)) atTop (M.lead B x) :=
  let ⟨_, w⟩ := M.exists_within; converges G B (depends_map w.get x)

theorem const_lead : (M.lead B x).In (C ·) := (M.converges_lead B x).isIn (C.ample.closed _) (.of_forall fun _ t => ((nearest ..).off t).1)
theorem sited_lead {T : Finset Reg} (d : DependsOn M.lens.get T) : (M.lead B x).In (On (G.sitesOf T) ·) := on_limit G B (depends_map d x)
theorem on_lead : (M.lead B x).In (On G.sites ·) :=
  let ⟨_, w⟩ := M.exists_within; fun t => On.mono (M.sited_lead B x w.get t) (Set.image_subset_range ..)

@[simp] theorem mean_lead : (M.lead B x).mean = 0 :=
  tendsto_nhds_unique_of_eventuallyEq (M.converges_lead B x).mean tendsto_const_nhds ((eventually_fresh M).mono fun _ ⟨_, h⟩ => h.mean_cut B x)

theorem parallel_lead : M.Parallel (M.lead B x) := tendsto_nhds_unique_of_eventuallyEq ((M.converges_lead B x).pair (.const _))
  ((M.converges_lead B x).pair (.const _)).neg ((eventually_fresh M).mono fun _ ⟨_, h⟩ => h.parallel B x)

theorem lead_restrict (l : Lens Ω A) (x : A → UnitAddCircle) : (M.restrict l).lead B x = M.lead B fun ω => x (l.get ω) := rfl

theorem smul_lead {M' : Model G Ω} {γ : Gates} (h : ∀ s, M'.lens.get (γ.1 s) = M.lens.get s) : G.gate γ • M.lead B x = M'.lead B x := by
  obtain ⟨⟨S, w⟩, T, g⟩ := And.intro M'.exists_within γ.2
  refine Converges.unique (Tendsto.congr' ?_ ((M.converges_lead B x).aut (G.gate γ))) (M'.converges_lead B x)
  filter_upwards [avoids T] with n a
  have := gate_inv_smul_cut G B (depends_map w.get x) g a
  simp only [h] at this; rw [← this, map_inv, smul_inv_smul]

theorem gate_smul_leadingDigit (γ : Equiv.Perm Ω) : M.gate γ • M.lead B x = M.lead B fun ω => x (γ.symm ω) :=
  M.smul_lead B x (M' := M.restrict (.ofEquiv γ.symm)) (γ := ⟨_, M.perm_mem γ⟩) (by simp [restrict])

theorem lead_add_const (a : UnitAddCircle) : (M.lead B fun ω => x ω + a) = M.lead B x := by
  obtain ⟨S, w⟩ := M.exists_within
  refine (M.converges_lead B _).unique ((M.converges_lead B x).of_near (squeeze_zero' (.of_forall fun _ => d2_nonneg ..) ?_
    ((tendsto_err B tendsto_mesh).trans_eq (by simp))))
  filter_upwards [avoids S] with n h
  simpa only [d2_comm, Finset.union_empty, Offset.cut] using
    d2_cut_proj G B (f := fun _ => a) (V := ∅) (depends_map w.get x) (fun _ _ _ => rfl) (by simp) h (by simp)

theorem norm_lead_le [NeZero B] : ‖M.lead B x‖ ≤ √(Real.logb 2 B) :=
  le_of_tendsto (M.converges_lead B x).norm ((eventually_fresh M).mono fun _ ⟨_, h⟩ => h.norm_cut B x)

theorem moment_lead_le [NeZero B] {φ} (h : IsYoung φ) :
    ∫⁻ t, .ofReal (φ t) ∂(M.lead B x).law ≤ ∫⁻ t, .ofReal (φ t) ∂gaussianReal 0 (Real.logb 2 B).toNNReal := by
  rw [← cost_differenceMean_zero _ h.continuous.measurable]
  exact h.cost_diffMean_le_of_tendsto (M.converges_lead B x).tendsto tendsto_const_nhds ((eventually_fresh M).mono fun _ ⟨_, f⟩ => f.cost_youngFunctional_cut_le_gaussian B x h)

theorem d2_lead_flag_le : d2 (M.lead B x) (M.flag fun ω => Digit.lead B (x ω)) ≤ 2 :=
  le_of_tendsto ((M.converges_lead B x).d2 (.const _)) ((eventually_fresh M).mono fun _ ⟨_, h⟩ => h.cut_near B x)

theorem d2_lead_le [Fintype Ω] : d2 (M.lead B x) (M.lead B x') ≤ 10 * (B * 𝔼 ω, dist (x ω) (x' ω)) ^ (3⁻¹ : ℝ) := by
  obtain ⟨S, w⟩ := M.exists_within
  have : 0 ≤ 𝔼 ω, dist (x ω) (x' ω) := Finset.expect_nonneg fun _ _ => dist_nonneg
  grw [← show (6 : ℝ) ≤ 10 by norm_num]
  refine le_of_tendsto_of_tendsto ((M.converges_lead B x).d2 (M.converges_lead B x')) (tendsto_err B tendsto_const_nhds) ((avoids S).mono fun n h => ?_)
  simpa only [Finset.union_empty, Offset.cut] using d2_proj_le G B w h x x' (k := fun _ => Offset.part ∅ 0) fun _ => part_iff.2 (by simp)

theorem pair_lead_nonneg : 0 ≤ pair (M.lead B x) (M.flag k) := ge_of_tendsto ((M.converges_lead B x).pair (.const _)) <|
  (eventually_fresh M).mono fun _ ⟨P, h⟩ => (h.le_pair B x (h.off_flag k)).trans' (h.flag_eq k ▸ P.pair_flag_nonneg ..)

variable {x k}

theorem le_pair_lead [Fintype Ω] {h : ℝ} (f : x.FactorsThrough k) (l : ∀ a, h ≤ ent fun ω => Digit.lead B (x ω + a)) :
    3 / 4 * h ≤ pair (M.lead B x) (M.flag k) :=
  ge_of_tendsto ((M.converges_lead B x).pair (.const _)) ((eventually_fresh M).mono fun _ ⟨_, h⟩ => h.le_pair_cut B f l)

theorem pair_lead_neg (f : x.FactorsThrough k) : pair (M.lead B x) (M.neg k) = 0 := by
  have := M.finite
  refine le_antisymm (M.pair_neg_nonpos fun M' r γ h => ?_) (ge_of_tendsto ((M.converges_lead B x).pair (.const _)) ?_)
  · rw [← r, lead_restrict, gate_smul_leadingDigit]; exact congrArg _ (funext fun a => f (by simpa using (h (γ.symm a)).symm))
  filter_upwards [eventually_fresh M] with n ⟨P, h⟩
  refine (h.le_pair B x (w := M.neg k) (off_add (h.off_flag k) (h.off_total _))).trans' ?_
  rw [← h.fst, neg_restrict, Rules.pair_of_joint (P.joint_flag_neg fun p q e => ?_), mean_flag, zero_mul]
  simp only [Offset.digit, @f p.1 q.1 (Prod.mk.inj e).1, Lens.rest_fst_eq_iff.1 (Prod.mk.inj e).2]

theorem lead_add (l : Lens Ω A) (f : x.FactorsThrough l.rest) {γ : Equiv.Perm Ω} {g : A → UnitAddCircle}
    (h : ∀ ω, l.get (γ ω) = l.get ω ∧ x (γ ω) = x ω + g (l.get ω)) {t : ℝ} (one : 1 ≤ t) :
    (M.lead B fun ω => x ω + g (l.get ω)) + t • M.flag l.get = M.lead B x + t • M.flag l.get := by
  obtain ⟨N, S, V, a, b, D⟩ := M.exists_separate l
  obtain ⟨δ, m⟩ := N.exists_moves M
  have := M.finite
  have e : G.gate ⟨_, N.perm_mem γ⟩⁻¹ • (N.lead B x + t • N.flag l.get) = N.lead B x + t • N.flag l.get :=
    limit_add G B (g := g) (fun _ _ e => f (a e)) b D ((N.lens.perm.codRestrict _ N.perm_mem).isOfFinOrder (isOfFinOrder_of_finite γ)) (by simp [h]) one
  rw [show G.gate ⟨_, N.perm_mem γ⟩⁻¹ = N.gate γ⁻¹ from rfl, aut_add, aut_smul, gate_smul_leadingDigit, gate_smul_flag_eq_flag_comp_symm] at e
  simpa only [aut_add, aut_smul, m.flag, N.smul_lead B _ m.get, Equiv.Perm.inv_def, Equiv.symm_symm, h] using congr(G.gate δ • $e)

end FiniteCoverTheory.Entropy.Model
