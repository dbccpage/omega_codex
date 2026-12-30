import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.KoecherPrinciple.UltrametricNorm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Depth.Sections
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
namespace KoecherPrinciple₂
open Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {J : Type} [Fintype J] {x : Pt p (Hol (LegDisc Λ J))} {l : J → K} {ρ : ℝ}

theorem mor_sum (l : J → K) : (LegDisc Λ J).IsMor Λ.B1.D ⊤ fun y => ∑ j, l j • y j := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => PerfectoidCovers.mor_add) (PerfectoidCovers.mor_const 0) fun j _ => PerfectoidCovers.mor_smul _ (PerfectoidCovers.mor_legAt j)

variable (Λ) in
def xi (l : J → K) : Hol (LegDisc Λ J) := Hol.pull _ Λ.B1.D (fun y => ∑ j, l j • y j) (Hol.coord _ 0 1)

theorem ev_xi (y) : Hol.ev _ y (xi Λ l) = Λ.B1.D.T (∑ j, l j • y j) 0 1 := by rw [xi, Hol.ev_pull (mor_sum l), PerfectoidCovers.ev_coord]

def sz (x : Pt p (Hol (LegDisc Λ J))) (l : J → K) : ℝ := sg (x (xi Λ l))

open Classical in
def bs (j : J) : J → K := Pi.single j 1

theorem sum_basisVector (y : J → Λ.B1.X) (i) : ∑ j, bs (K := K) i j • y j = y i := by classical simp [bs, Pi.single_apply]

theorem xi_basisVector (j : J) : xi Λ (bs j) = Hol.coord _ j 1 := Hol.ext fun y => by rw [ev_xi, sum_basisVector, PerfectoidCovers.ev_coord]; rfl

theorem xi_gap (i j : J) (u : K) : xi Λ (bs i - u • bs j) = gap Λ i j u := Hol.ext fun y => by
  simp only [ev_xi, ev_gap, Pi.sub_apply, Pi.smul_apply, sub_smul, smul_assoc, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_basisVector]

theorem sz_act (u : J → Kˣ) : sz (x.comap (monomialPullback Λ u 1)) l = sz x fun j => u j * l j :=
  congrArg (fun a => sg (x a)) (Hol.ext fun y => by simp only [eval_actP, ev_xi, smul_smul, mul_comm, Equiv.Perm.one_apply])

theorem root_xi {C : Set (Pt p (Hol (LegDisc Λ J)))} (hC : IsCompact C) (l) : Root C (· (xi Λ l)) :=
  .of_roots hC fun n => (DepthOfSections.roots_coord Λ.B1.D 0 n).elim fun b e => ⟨_, by rw [xi, ← e, map_pow]⟩

section
variable (h : x ∈ spec (LegDisc Λ J))
include h

theorem xi_mem (l) : x (xi Λ l) ∈ Set.Ico 0 1 := ⟨x.nonneg _, DepthOfSections.coord_lt (Hol.mapsTo_pull (mor_sum l) h) 0⟩

theorem sz_cont (l) : ContinuousAt (sz · l) x := (continuousAt_invValuation (xi_mem h l)).comp (f := fun x : Pt p _ => x (xi Λ l)) (Pt.continuous_val _).continuousAt

theorem sz_eq_zero : sz x l = 0 ↔ x (xi Λ l) = 0 := by rw [← invValuation_strictMonoOn.injOn.eq_iff (xi_mem h l) (by simp), invValuation_zero, sz]

theorem sz_lt (hρ : ρ ∈ Set.Ioo 0 1) : sz x l < sg ρ ↔ x (xi Λ l) < ρ := invValuation_strictMonoOn.lt_iff_lt (xi_mem h l) (Set.mem_Ico_of_Ioo hρ)
theorem lt_sz (hρ : ρ ∈ Set.Ioo 0 1) : sg ρ < sz x l ↔ ρ < x (xi Λ l) := invValuation_strictMonoOn.lt_iff_lt (Set.mem_Ico_of_Ioo hρ) (xi_mem h l)

theorem isN : IsUltrametricSeminorm p (K := K) (sz x) := by
  have key {f g : Pt p (Hol (LegDisc Λ J)) → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x) (le : ∀ y, f (cpt _ y) ≤ g (cpt _ y)) : f x ≤ g x := by
    obtain ⟨ρ, hρ, h⟩ := Set.mem_iUnion₂.1 h; obtain ⟨r, a, b⟩ := exists_between hρ.2
    exact ContinuousWithinAt.closure_le (ball_subset_closure _ hρ.1 a b h) hf.continuousWithinAt hg.continuousWithinAt (Set.forall_mem_image.2 fun y _ => le y)
  have e (y l) : sz (cpt (LegDisc Λ J) y) l = sg (Λ.B1.D.rad (Fintype.linearCombination K y l)) := by rw [sz, cpt, Pt.of_apply, ev_xi, RadicalValuativeCriterion.rad_one]; rfl
  have c := sz_cont h; obtain ⟨n1, n2, n3⟩ := isUltrametricSeminorm_radius Λ
  refine ⟨fun l => key continuousAt_const (c l) ?_, fun a b => key (c _) ((c a).sup (c b)) ?_,
    fun u l => (key (c _) ((c l).const_mul _) ?_).antisymm (key ((c l).const_mul _) (c _) ?_)⟩
  all_goals intro y; simp only [e, map_add, map_smul, n1, n2, n3, le_rfl]
end

theorem mem_apart : x ∈ Apart Λ J ↔ x ∈ spec _ ∧ (∀ j, 0 < sz x (bs j)) ∧ ∀ i j, i ≠ j → ∀ u : K, 0 < sz x (bs i - u • bs j) := by
  refine and_assoc.trans (and_congr_right fun h => ?_)
  simp only [((isN h).nonneg _).lt_iff_ne', Ne, sz_eq_zero h, ← xi_basisVector, ← xi_gap]
  refine and_congr_right fun a => forall₃_congr fun i j _ => ⟨fun h u => ?_, fun h u => h u⟩
  obtain rfl | u0 := eq_or_ne u 0; exacts [by simpa using a i, h (.mk0 u u0)]

theorem isCompact_sz (B : ℝ) {A : Set ((J → K) → ℝ)} (hA : IsClosed A) (le : ∀ s ∈ A, ∀ j, s (bs j) ≤ B) : IsCompact {x ∈ spec (LegDisc Λ J) | sz x ∈ A} := by
  obtain ⟨ρ, hρ, e⟩ := exists_invValuation_eq (r := |B| + 1) (by positivity)
  have c := isCompact_ball (LegDisc Λ J) hρ.2
  have : ContinuousOn sz (ball (LegDisc Λ J) ρ) := fun x m => (continuousAt_pi.2 (sz_cont ((mem_ball_iff _ hρ).1 m).1)).continuousWithinAt
  convert c.of_isClosed_subset (this.preimage_isClosed_of_isClosed c.isClosed hA) Set.inter_subset_left using 1
  refine Set.ext fun x => and_congr_left fun m => ((mem_ball_iff _ hρ).trans (and_iff_left_of_imp fun h j => ?_)).symm
  rw [← xi_basisVector]; exact ((sz_lt h hρ).1 (by linarith [le _ m j, le_abs_self B])).le

theorem exists_gap {C} (hC : IsCompact C) (sub : C ⊆ Apart Λ J) : ∃ ε > 0, ∀ x ∈ C, ∀ i j, i ≠ j → ∀ u : K, ‖u‖ ≤ 1 → ε < sz x (bs i - u • bs j) := by
  have := LF.proper p K
  have : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ C ×ˢ Metric.closedBall (0 : K) 1, ∀ i j, i ≠ j → z.1 ∈ C → ε < sz z.1 (bs i - z.2 • bs j) := by
    refine (hC.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually fun (x, u) m => ?_
    simp only [eventually_all]; intro i j ne
    obtain ⟨h, -, pos⟩ := mem_apart.1 (sub m.1); specialize pos i j ne u
    have c (l) : ContinuousAt (fun z : ℝ × Pt p (Hol (LegDisc Λ J)) × K => sz z.2.1 l) (0, x, u) := (sz_cont h l).fst'.snd'
    have a : Continuous fun z : ℝ × Pt p (Hol (LegDisc Λ J)) × K => ab p (z.2.2 - u) := by simp only [ab_apply]; fun_prop
    filter_upwards [continuousAt_fst.eventually_lt (c _) pos, (a.continuousAt.mul (c (bs j))).eventually_lt (c (bs i - u • bs j)) (by simpa)] with z h1 h2 m
    have n := isN (sub m).1.1
    have := n.add (bs i - z.2.2 • bs j) ((z.2.2 - u) • bs j)
    rw [n.smul, sub_smul, sub_add_sub_cancel] at this
    exact h1.trans_le ((le_max_iff.1 this).resolve_right h2.not_ge)
  obtain ⟨ε, hε, h⟩ := this.exists_gt
  exact ⟨ε, hε, fun x m i j ne u hu => h (x, u) ⟨m, mem_closedBall_zero_iff.2 hu⟩ i j ne m⟩

end KoecherPrinciple₂
end ArtinSoluble.L.BerkovichSpaces
