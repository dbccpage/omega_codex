import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms.TaylorExpansion
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Logarithm
noncomputable section
open Filter Topology
open MvPolynomial (eval)
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] {N : Set (I → ℂ_[p])} {F G : CylinderFunction ℂ_[p] I} {δ : ℝ} {s : Finset I} {j : I}
namespace AnalyticGerms₂
open CylinderFunction (pd)

def intSum (j : I) (r : ℕ) : Module.End ℂ_[p] (CylinderFunction ℂ_[p] I) := ∑ n ∈ .range r, ((n + 1).factorial : ℂ_[p])⁻¹ • pd j ^ n

theorem intSum_apply (r u) : intSum j r F u = ∑ n ∈ .range r, (der (Pi.single j 1))^[n] F u / (n + 1).factorial := by
  have e (n) : ⇑((pd j)^[n] F) = (der (Pi.single j 1))^[n] F := Function.Semiconj.iterate_right (f := DFunLike.coe) (partialDeriv_eq_der_single · j) n F
  rw [← CylinderFunction.ev_apply, intSum, LinearMap.sum_apply, map_sum]
  simp [Module.End.pow_apply, e, inv_mul_eq_div]

variable (N j) in
def intGraph : Submodule ℂ_[p] (CylinderFunction ℂ_[p] I × CylinderFunction ℂ_[p] I) where
  carrier := {F | ∀ u ∈ N, Tendsto (intSum j · F.1 u) atTop (𝓝 (F.2 u))}
  zero_mem' := by simp
  add_mem' h k u m := by simpa using (h u m).add (k u m)
  smul_mem' c _ h u m := by simpa using (h u m).const_mul c

variable (S : Sat s δ N) (disc : ∀ u ∈ N, ∀ t : ℂ_[p], ‖t‖ < 2 → u + t • Pi.single j 1 ∈ N)
include S

theorem Sat.der_congr {F G : (I → ℂ_[p]) → ℂ_[p]} (h : N.EqOn F G) (v) : N.EqOn (der v F) (der v G) := fun u m =>
  let ⟨_, r0, k⟩ := S.line v
  EventuallyEq.deriv_eq (eventually_of_mem (Metric.ball_mem_nhds _ r0) fun t l => h (k u m t (mem_ball_zero_iff.1 l)))

include disc

theorem Sat.intGraph_partialDeriv_eq_sub {H : CylinderFunction ℂ_[p] I} (h : ⇑H ∈ alg N) (k : (F, G) ∈ intGraph N j) (e : N.EqOn F (pd j H)) {u} (m : u ∈ N) :
    G u = H (u + Pi.single j 1) - H u := tendsto_nhds_unique (k u m) <| by
  have e (n) : N.EqOn ((der (Pi.single j 1))^[n] F) ((der (Pi.single j 1))^[n + 1] H) := by
    induction n with
    | zero => rwa [partialDeriv_eq_der_single] at e
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (n + 1)]; exact S.der_congr ih _
  simpa [intSum_apply, e _ m] using ((hasSum_nat_add_iff' 1).2 ((taylor h h.1.choose_spec two_pos (disc u m)).2 1 (by simp))).tendsto_sum_nat

theorem Sat.exists_int (comm : ∀ i : I, Commute (pd (𝕜 := ℂ_[p]) i) (pd j)) : ∃ T : Module.End ℂ_[p] (CylinderFunction ℂ_[p] I),
    ∀ F : CylinderFunction ℂ_[p] I, ⇑F ∈ alg N → ⇑(T F) ∈ alg N ∧ ∀ i, (pd i F, pd i (T F)) ∈ intGraph N j := by
  have lift {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (Γ : Submodule ℂ_[p] (V × V)) : ∃ T : V →ₗ[ℂ_[p]] V, ∀ a b, (a, b) ∈ Γ → (a, T a) ∈ Γ := by
    let f := LinearMap.fst _ _ _ ∘ₗ Γ.subtype
    obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
    obtain ⟨T, rfl⟩ := r.exists_extend
    exact ⟨.snd _ _ _ ∘ₗ Γ.subtype ∘ₗ T, fun a b m => Set.mem_of_eq_of_mem (y := (T a).1)
      (Prod.ext (congrArg Subtype.val (LinearMap.congr_fun hr ⟨a, ⟨_, m⟩, rfl⟩)).symm rfl) (T a).2⟩
  obtain ⟨T, hT⟩ := lift (intGraph N j)
  refine ⟨T, fun F h => ?_⟩
  obtain ⟨B, b⟩ := h.1
  have mem (r) : ⇑(intSum j r F) ∈ alg N := by
    rw [funext (intSum_apply r), ← Finset.sum_fn]
    exact sum_mem fun n _ => (alg N).mul_mem (Function.Iterate.rec (· ∈ alg N) h (fun _ h => S.der_mem h _) n) (const _)
  obtain ⟨g, t⟩ : ∃ g, TendstoUniformlyOn (fun r u => intSum j r F u) g atTop N := by
    simp only [intSum_apply]
    refine ⟨_, tendstoUniformlyOn_tsum_nat ((C.Rec.MultiplicativeGroup.summable_bound (r := 2⁻¹) (by norm_num) (by norm_num) 1).mul_right B) fun n u m => ?_⟩
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, ← div_div, norm_div, div_eq_inv_mul, mul_assoc, inv_pow, Nat.cast_succ]
    gcongr
    exacts [C.Rec.MultiplicativeGroup.norm_inv_le n, (le_inv_mul_iff₀' (by positivity)).2 ((taylor h b two_pos (disc u m)).1 n)]
  have near := Metric.tendstoUniformlyOn_iff.1 t
  simp only [dist_eq_norm] at near
  have a : g ∈ alg N := limit fun ε e => let ⟨r, l⟩ := (near ε e).exists; ⟨_, mem r, fun u m => (l u m).le⟩
  have e (u) (m : u ∈ N) : g u = T F u := tendsto_nhds_unique (t.tendsto_at m)
    (hT F (.mk _ ⟨s, S.isCyl a⟩) (fun u m => by simpa [m] using t.tendsto_at m) u m)
  refine ⟨of_eq a e, fun i u m => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε l => ?_⟩
  obtain ⟨d, d0, H⟩ := S.der_near (Pi.single i 1) l
  filter_upwards [near d d0] with r l
  have c : Commute (pd i) (intSum (p := p) j r) := .sum_right _ _ _ fun n _ => ((comm i).pow_right n).smul_right _
  rw [mem_closedBall_iff_norm', ← Module.End.mul_apply (intSum j r), ← c, Module.End.mul_apply, partialDeriv_eq_der_single, partialDeriv_eq_der_single]
  exact H _ (of_eq a e) _ (mem r) (fun u m => e u m ▸ (l u m).le) u m

end AnalyticGerms₂
end ArtinSoluble.L.BerkovichSpaces
