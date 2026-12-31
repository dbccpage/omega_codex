import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms.PoincareLemma
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
noncomputable section
open Filter Topology
open MvPolynomial (eval)
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {I R : Type} [CommRing R] [Algebra ℂ_[p] R] {k : ℤ} (x : Pt p R) (v : I → R)
namespace AnalyticGerms₂
open MvPolynomial (aeval)

abbrev nearOf : Filter (I → ℂ_[p]) := nearTo fun P => x (aeval v P)

def Gen : Prop := ∀ r, ∀ ε > 0, ∃ P Q : MvPolynomial I ℂ_[p], x (aeval v Q * r - aeval v P) < ε * x (aeval v Q)

theorem tendsto_nearOf : Tendsto (· ∘ v) x.near (nearOf x v) := tendsto_nearTo.2 fun P => by
  simpa [MvPolynomial.eval_rename, MvPolynomial.aeval_rename] using x.tendsto_eval (P.rename v)

variable {x v}

theorem gen_of_adjoin (h : Algebra.adjoin ℂ_[p] (.range v) = ⊤) : Gen x v := fun r ε e => by
  obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval ℂ_[p] v).le (h.ge (x := r) trivial)
  exact ⟨P, 1, by simpa⟩

theorem exists_tendsto {y : MvPolynomial I ℂ_[p] → ℝ} {F} (h : F ∈ germs (nearTo y)) : ∃ r, Tendsto (‖F ·‖) (nearTo y) (𝓝 r) := by
  obtain e | _ := (nearTo y).eq_or_neBot
  · simp [e]
  obtain ⟨N, m, -, h⟩ := mem_germs.1 h
  have T := (tendsto_nearTo (y := y) (Φ := fun u => u)).1 tendsto_id
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε e => ?_⟩)
  obtain ⟨g, ⟨P, Q, a⟩, k⟩ := h (ε / 4) (by positivity)
  have t := ((T P).div (T Q) (one_pos.trans_le (ge_of_tendsto (T Q) (eventually_of_mem m fun u m => (a u m).1))).ne').congr' (f₂ := (‖g ·‖))
    (eventually_of_mem m fun u m => by simp [a u m])
  refine ⟨_, image_mem_map ((eventually_of_mem m fun u m => (abs_norm_sub_norm_le _ _).trans (k u m)).and
    (Metric.tendsto_nhds.1 t (ε / 4) (by positivity))), ?_⟩
  simp only [Set.forall_mem_image, Real.dist_eq, abs_le, abs_lt]
  rintro u ⟨⟨_, _⟩, _, _⟩ v ⟨⟨_, _⟩, _, _⟩
  constructor <;> linarith

theorem rename_mem {ω} (h : ω ∈ forms (germs (nearOf x v))) : Form.rename v ω ∈ forms (germs x.near) := by
  obtain ⟨N, m, h, _, _, S⟩ := (thick_nearTo _).exists (forms_germs.1 h)
  rw [rename_eq]; exact S.subst_mem h x.thick (fun i => x.thick.coord (v i)) (tendsto_nearOf x v m)

theorem IsClosedGerm.rename {ω} (h : IsClosedGerm (nearOf x v) k ω) : IsClosedGerm x.near k (Form.rename v ω) :=
  ⟨rename_eq v ω ▸ subst_deg _ h.1, rename_mem h.2, ((tendsto_nearOf x v).eventually h.3).mono fun u e => by
    simp only [Function.comp_def] at e; simp only [rename_eq, d_subst, val_subst, CylinderFunction.X_apply, e, map_zero]⟩

namespace Gen
variable (g : Gen x v)
include g

theorem retract {N} (m : N ∈ x.near) {δ : ℝ} (pos : 0 < δ) : ∃ σ : R → CylinderFunction ℂ_[p] I, (∀ r, ⇑(σ r) ∈ germs (nearOf x v)) ∧ (∀ᶠ w in nearOf x v, (σ · w) ∈ N) ∧
    (∀ i, ∀ᶠ w in nearOf x v, ‖σ (v i) w - w i‖ < δ) ∧ ∀ r, ∀ᶠ u in x.near, ‖σ r (u ∘ v) - u r‖ < δ := by
  have T : Thick (nearOf x v) := thick_nearTo _
  have t := tendsto_nearOf x v
  have poly {J : Type} {f : J → _} (a : ∀ j, f j ∈ germs (nearOf x v)) (P) : (fun w => eval (f · w) P) ∈ germs (nearOf x v) := by
    induction P using MvPolynomial.induction_on <;> simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exacts [(germs _).algebraMap_mem _, (germs _).add_mem ‹_› ‹_›, (germs _).mul_mem ‹_› (a _)]
  have eq := x.near_eq.trans (nearTo_eq _)
  obtain ⟨V, hV, sub⟩ := eq.ge m
  obtain ⟨W, hW, closed, le⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hV)
  obtain ⟨M, m, le', s, d, S⟩ := x.thick.sat _ (eq.le (preimage_mem_comap hW))
  obtain ⟨ε, e0, e1⟩ := exists_between (lt_min pos S.pos)
  rw [lt_min_iff] at e1
  have ex (r) : ∃ F : CylinderFunction ℂ_[p] I, ⇑F ∈ germs (nearOf x v) ∧ ∀ᶠ u in x.near, ‖F (u ∘ v) - u r‖ < ε := by
    obtain ⟨P, Q, l⟩ := g r ε e0
    obtain ⟨c, c0, c1⟩ := exists_between (pos_of_mul_pos_right ((x.nonneg _).trans_lt l) e0.le)
    have q : ∀ᶠ w in nearOf x v, c ≤ ‖eval w Q‖ := (tendsto_nearTo.1 (tendsto_id (x := nearOf x v)) Q).eventually (le_mem_nhds c1)
    have a : (fun w => eval w P / eval w Q) ∈ germs (nearOf x v) := mul_mem (poly T.coord P) (germs_inv (poly T.coord Q) c0 q)
    obtain ⟨F, e⟩ := T.exists_cylinderFunction_of_mem_germs a
    refine ⟨F, germs_congr a e, ?_⟩
    filter_upwards [t.eventually e, t.eventually q, (x.tendsto_eval (Q.rename v * .X r - P.rename v)).eventually_lt
      ((x.tendsto_eval (Q.rename v)).const_mul ε) (by simpa [MvPolynomial.aeval_rename] using l)] with u e q l
    rw [← e, div_sub' (norm_pos_iff.1 (c0.trans_le q)), norm_div, div_lt_iff₀ (c0.trans_le q), norm_sub_rev]
    simpa [MvPolynomial.eval_rename] using l
  choose σ a near using ex
  refine ⟨σ, a, ?_, fun i => ?_, fun r => (near r).mono fun _ l => l.trans e1.1⟩
  · choose y hy using fun P => exists_tendsto (poly a P)
    have hy := (tendsto_pi_nhds (f := fun w P => ‖eval (σ · w) P‖)).2 hy
    refine (hy.eventually_mem (mem_interior_iff_mem_nhds.1 (le (closed.mem_of_tendsto (hy.comp t) ?_)))).mono fun _ m => sub m
    filter_upwards [m, s.eventually_all.2 fun r _ => near r] with u m l
    exact le' (S.mem u m _ fun r m => (l r m).trans e1.2)
  · obtain ⟨r, h⟩ := exists_tendsto (sub_mem (a (v i)) (T.coord i))
    exact h.eventually (gt_mem_nhds ((le_of_tendsto (h.comp t) ((near (v i)).mono fun _ l => l.le)).trans_lt e1.1))

theorem map_near (inj : v.Injective) : x.near.map (· ∘ v) = nearOf x v := le_antisymm (tendsto_nearOf x v) fun M m => by
  obtain ⟨N, m, le, s, δ, S⟩ := x.thick.sat _ m
  obtain ⟨σ, -, a, b, -⟩ := g.retract m S.pos
  filter_upwards [a, (s.finite_toSet.preimage inj.injOn).eventually_all.2 fun i _ => b i] with w a b
  refine Set.mem_of_eq_of_mem (Function.extend_comp inj w (σ · w)).symm (le (S.mem _ a _ fun r m => ?_))
  obtain ⟨i, rfl⟩ | n := em (∃ i, v i = r)
  · rw [inj.extend_apply, norm_sub_rev]; exact b i m
  · simp [Function.extend_apply' _ _ _ n, S.pos]

theorem surj {ω} (h : IsClosedGerm x.near k ω) : ∃ η, IsClosedGerm (nearOf x v) k η ∧ IsExactGerm x.near k (ω - Form.rename v η) := by
  obtain ⟨N, m, ⟨an, cl⟩, s, δ, S⟩ := x.thick.exists ((forms_germs.1 h.2).and (eventually_smallSets_forall.2 h.3))
  obtain ⟨σ, a, b, -, c⟩ := g.retract m (half_pos S.pos)
  refine ⟨_, ⟨subst_deg σ h.1, S.subst_mem an (thick_nearTo _) a b, b.mono fun w m => by simp only [d_subst, val_subst, cl _ m, map_zero]⟩, ?_⟩
  rw [rename_eq, subst_subst]
  exact S.near_id an h.1 cl x.thick m (fun r => (thick_nearTo _).comp (F := σ r) (Φ := (· ∘ v)) (a r) (tendsto_nearOf x v) fun i => x.thick.coord (v i)) fun r _ => c r

theorem ex_iff {ω} (h : IsClosedGerm (nearOf x v) k ω) : IsExactGerm x.near k (Form.rename v ω) ↔ IsExactGerm (nearOf x v) k ω := by
  have T : Thick (nearOf x v) := thick_nearTo _
  constructor <;> rintro ⟨η, dg, aη, e⟩
  · obtain ⟨N, m, ⟨an, cl⟩, s, δ, S⟩ := T.exists ((forms_germs.1 h.2).and (eventually_smallSets_forall.2 h.3))
    obtain ⟨N', m', ⟨aη, e⟩, _, _, S'⟩ := x.thick.exists ((forms_germs.1 aη).and (eventually_smallSets_forall.2 e))
    obtain ⟨σ, a, b, c, -⟩ := g.retract m' (half_pos S.pos)
    have ex : IsExactGerm (nearOf x v) k (subst σ (Form.rename v ω)) :=
      ⟨_, subst_deg σ dg, S'.subst_mem aη T a b, b.mono fun w m => by simp only [d_subst, val_subst, e _ m]⟩
    rw [rename_eq, subst_subst] at ex
    simpa only [sub_add_cancel] using (S.near_id an h.1 cl (σ := fun i => cylSubstitution σ (.X (v i))) T m (fun i => a (v i)) fun i _ => c i).add ex
  · exact ⟨Form.rename v η, rename_eq v η ▸ subst_deg _ dg, rename_mem aη, ((tendsto_nearOf x v).eventually e).mono fun u e => by
      simp only [Function.comp_def] at e; simp only [rename_eq, d_subst, val_subst, CylinderFunction.X_apply, e]⟩

end Gen
end AnalyticGerms₂
end ArtinSoluble.L.BerkovichSpaces
