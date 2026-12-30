import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.ThickBands.PairingStability
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms

noncomputable section
namespace FiniteCoverTheory.Converse.Thick
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)
open Probes.FlagTruncation (trunc trunc_lawSupportedIn_Icc dist_trunc_le)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Scene L Z} {η R r A : ℝ} {X N : L.Sub Unit} {U : Set Z} {V : L.SubspaceFlag}
  {m Ξ : Z → L.SubspaceFlag} {w : ℕ} {φ : Z → ℝ}

variable (S) in
def Apart (X N : L.Sub Unit) : Prop := ∀ w φ, exc X (N ⊔ S.c.kernel w φ) = (1 - rk N) * exc X (S.c.kernel w φ)

theorem apart_of_made {τ : Aut L} {T : Set Site} (made : S.Made m V) (g : On S.G.sites (Aut.graph τ)) (k : ∀ ζ, (τ • m ζ).In (On Tᶜ ·)) (i : S.InGaussianSubspaces N)
    (o : On T (τ • N)) (s) : Apart S (V s) N := fun w φ => by
  have l := isLat_class (ι := Unit) (On (L := L) (T ∩ S.G.sites)ᶜ)
  have poly (X : L.Sub Unit) (x : On (⋃ w, (S.c.factor w).sites) X) : On (T ∩ S.G.sites)ᶜ (τ • X) := by
    have := On.mono x S.off.subset_compl_left
    rw [Aut.smul_eq_self g this]; exact On.mono this (compl_subset_compl.2 inter_subset_right)
  have a := made (fun X => On (T ∩ S.G.sites)ᶜ (τ • X)) ⟨by simp, by simp, fun a b => by simpa using l.inf a b, fun a b => by simpa using l.sup a b⟩ poly
    (fun ζ t => On.mono (k ζ t) (compl_subset_compl.2 inter_subset_left)) s
  have b := poly _ (on_kernel S w φ)
  have n := On.inter o (Aut.on_smul g i)
  have x := (On.indep n (l.sup a b) disjoint_compl_right).rk_sup
  simp only [← Aut.smul_sup, Aut.rk_smul] at x
  rw [exc, exc, sup_left_comm, x, (indep_kernel S i w φ).rk_sup]; ring

theorem cellIn_trunc (c : CellIn S.InGaussianSubspaces Ξ) (R) : CellIn S.InGaussianSubspaces fun z => trunc R (Ξ z) := ⟨c.stepwise.comp _, fun z => (c.isIn z).comp (isLat_inW S) _⟩

theorem dist_cell_trunc (f : Fibred (S.c.kernel w) φ w S.InGaussianSubspaces) (p : 0 < mass φ) (c : CellIn S.InGaussianSubspaces Ξ) (n : ∀ z, ‖Ξ z‖ ≤ A) (r : 0 < R) :
    dist (cellFlag (S.c.kernel w) φ Ξ) (cellFlag (S.c.kernel w) φ fun z => trunc R (Ξ z)) ≤ A ^ 2 / R := by
  rw [f.dist_cellFlag c (cellIn_trunc c R)]
  exact meanOver_le f.profile p (c.stepwise.comp fun y => dist y (trunc R y)) (.of_forall fun z _ => by
    have := Flag.norm_nonneg (Ξ z); grw [dist_trunc_le r, n])

namespace Band
variable {B : Band S}

theorem Good.excess_jet_le_rank_add_mul_corank (g : B.Good η X) {N : Z → L.Sub Unit} (n : Stepwise N) (p : ∀ z, S.InGaussianSubspaces (N z)) (a : ∀ z, Apart S X (N z)) (u : Part B.ξ U) :
    exc (jet (B.K U) X) (jet (B.K U) (cellwise (S.c.kernel B.w) (constIndicatorProfile B.h U) N)) ≤
      (rk X + η) * (1 - rk (jet (B.K U) (cellwise (S.c.kernel B.w) (constIndicatorProfile B.h U) N))) := by
  have f := B.fibred u
  have k : exc X (cellwise (S.c.kernel B.w) (constIndicatorProfile B.h U) N) ≤ (rk X + η) * cork (cellwise (S.c.kernel B.w) (constIndicatorProfile B.h U) N) := by
    rw [f.cellwise_eq n, (f.splits (n.isPartition _)).corank_glue₂, Finset.mul_sum]
    refine (excess_mono₃ Finset.le_inf_const le_rfl).trans ((excess_finsetInf_le_sum₆ ..).trans (Finset.sum_le_sum fun Y m => ?_))
    obtain ⟨z, rfl⟩ := n.finite.mem_toFinset.1 m
    have o := isOpen_cellOf N (N z)
    have l : exc X (S.c.kernel B.w ((cellOf N (N z)).indicator (constIndicatorProfile B.h U))) ≤ (rk X + η) * cork (S.c.kernel B.w ((cellOf N (N z)).indicator (constIndicatorProfile B.h U))) := by
      rw [f.jetCorank_indicator_eq_mass_div o, ← mul_div_assoc, le_div_iff₀' f.pos]
      exact sub_nonneg.1 (lack_nonneg B.w_pos g.pos.le g.slim _ (f.profile.onOpen o).profile)
    have := sub_nonneg.2 (rk_le_one (N z))
    dsimp only [id]; grw [a z B.w _, l]; simp [cork, (indep_kernel S (p z) ..).rk_sup]; linarith
  refine le_of_mul_le_mul_left ?_ (show 0 < cork (B.K U) from f.jetCorank_eq_mass_div₂ ▸ div_pos (B.mass_pos u) f.pos)
  grw [Probes.corank_mul_excess_jet (le_cellwise ..), k, rk_jet, mul_left_comm, mul_one_sub, corank_mul_share, excess_of_ge₂ (le_cellwise ..)]
  simp [cork]

theorem Tight.apart (t : B.Tight η r V) (l : r ≤ R) (c : CellIn S.InGaussianSubspaces Ξ) (n : ∀ z, ‖Ξ z‖ ≤ A) (zero : ∀ z, (Ξ z).mean = 0)
    (a : ∀ z s t, Apart S (V s) (Ξ z t)) : OnParts B.ξ (fun U => -Flag.pair (B.on U V) (B.cylinderFlag U Ξ)) (46 * R ^ 2 * η + 2 * r * (A ^ 2 / R)) := by
  have T := t.mono le_rfl l
  have ⟨r0, R0, p⟩ := And.intro t.pos (And.intro T.pos (t.good 0).pos)
  refine ((T.mean.mul R).add (.const Z B.ξ (show 0 ≤ 4 * R ^ 2 * η + 2 * r * (A ^ 2 / R) by positivity))).mono (by linarith) fun U u => ?_
  have f := B.fibred u
  have c' := cellIn_trunc c R
  have d := dist_cell_trunc f (B.mass_pos u) c n R0
  have s := f.cellFlag_lawSupportedIn c' fun z => trunc_lawSupportedIn_Icc R0.le (Ξ z)
  have k (q : ℝ × ℝ) := (t.good q.1).excess_jet_le_rank_add_mul_corank (c'.stepwise.comp (· q.2)) (fun z => c'.isIn z _)
    (fun z => by rw [Probes.FlagTruncation.trunc_apply]; split_ifs; exacts [fun _ _ => by simp [exc], a _ _ _, fun _ _ => by simp]) u
  simp only [← f.cellFlag_apply c'] at k
  generalize (cellFlag (S.c.kernel B.w) (constIndicatorProfile B.h U) fun z => trunc R (Ξ z)) = C at *
  obtain ⟨i, e⟩ := integral_excess_levels (B.rk_top u) (T.upto_on U) s
  have x := integral_mono i (((integrable_rk V R).add (integrable_const η)).mul_prod ((integrable_const 1).sub (integrable_rk C R))) k
  rw [e, integral_prod_mul, integral_add' (integrable_rk ..) (integrable_const _), integral_sub' (integrable_const _) (integrable_rk ..),
    integral_rk (by simp) T.upto, integral_rk (B.rk_top u) s] at x
  simp only [integral_const, levels_univ R0.le, smul_eq_mul] at x
  have y : |V.mean * C.mean| ≤ r * (A ^ 2 / R) := by
    grw [abs_mul, show |V.mean| ≤ r by simpa [abs_le] using LawSupportedIn.mean_mem t.upto, ← d, ← abs_mean_sub_le, f.mean_cellFlag c]
    simp [zero, meanOver]
  have z := (Probes.abs_pair_sub (t.upto_on U) (B.cylinderFlag U Ξ) C).trans (mul_le_mul_of_nonneg_left d r0.le)
  have v := s.mean_mem.1
  rw [B.rk_top u] at v
  grw [← neg_le_abs]; linarith [(abs_le.1 y).1, (abs_le.1 z).1, mul_le_mul_of_nonneg_left v (mul_pos R0 p).le]

end Band
end FiniteCoverTheory.Converse.Thick
