import Gln.GaussianModel.Cohomology.Rank.ModuleDimension
import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleLength

namespace GaussianCohomology
open RamanujanBound
namespace Dimension
open Function Submodule Filter Topology
open scoped ENNReal
variable {R M ι κ : Type} [Ring R] [Norm R] [Neumann R] [AddCommGroup M] [Module R M] [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem entry_le (f : M →ₗ[R] κ → R) (x j) : .ofReal ‖f x j‖ ≤ rk f := by
  simpa [rk_ring] using (rk_comp_le_right (.proj j) _).trans (rk_comp_le_left f (.toSpanSingleton R M x))

theorem rk_le_entries [DecidableEq ι] (f : (ι → R) →ₗ[R] κ → R) : rk f ≤ ∑ p : ι × κ, .ofReal ‖f (Pi.single p.1 1) p.2‖ := by
  classical
  have : f = ∑ p : ι × κ, .single R (fun _ => R) p.2 ∘ₗ .toSpanSingleton R R (f (Pi.single p.1 1) p.2) ∘ₗ .proj p.1 := by
    ext i j; simp [Fintype.sum_prod_type, Pi.single_apply]
  conv_lhs => rw [this]
  exact (Finset.le_sum_of_subadditive rk rk_zero.le rk_add_le ..).trans (Finset.sum_le_sum fun p _ =>
    ((rk_comp_le_right ..).trans (rk_comp_le_left ..)).trans (by simp [rk_ring]))

theorem exists_limit (f : ℕ → (ι → R) →ₗ[R] κ → R) (h : ∑' n, rk (f n - f (n + 1)) ≠ ⊤) : ∃ g, Tendsto (fun n => rk (f n - g)) atTop (𝓝 0) := by
  classical
  choose A t using fun i j => Neumann.exists_limit (fun n => f n (Pi.single i 1) j)
    (by simpa using ENNReal.summable_toReal (ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun n => entry_le _ (Pi.single i 1) j)))
  refine ⟨(Matrix.of A).vecMulLinear, tendsto_nhds_bot_mono' ?_ fun _ => rk_le_entries _⟩
  simpa using tendsto_finsetSum .univ fun (p : ι × κ) _ => ENNReal.tendsto_ofReal (t p.1 p.2)

theorem exists_product (t : ℕ → Module.End R (ι → R)) (h : ∑' n, rk (1 - t n) ≠ ⊤) :
    ∃ g : ℕ → Module.End R (ι → R), (∀ n, t n * g (n + 1) = g n) ∧ rk (1 - g 0) ≤ ∑' n, rk (1 - t n) := by
  obtain ⟨T, T0, T1⟩ : ∃ T : ℕ → ℕ → Module.End R (ι → R), (∀ n, T 0 n = 1) ∧ ∀ m n, T (m + 1) n = t n * T m (n + 1) :=
    ⟨fun m => Nat.rec 1 (fun _ T n => t n * T (n + 1)) m, fun _ => rfl, fun _ _ => rfl⟩
  have step (m n) : rk (T m n - T (m + 1) n) ≤ rk (1 - t (m + n)) := by
    induction m generalizing n with
    | zero => simp [T0, T1]
    | succ m k => rw [T1, T1 (m + 1), ← mul_sub, Nat.succ_add_eq_add_succ]; exact (rk_comp_le_right ..).trans (k _)
  choose g l using fun n => exists_limit (T · n) (ne_top_of_le_ne_top h
    ((ENNReal.tsum_le_tsum (step · n)).trans (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n) fun n => rk (1 - t n))))
  refine ⟨g, fun n => ?_, ge_of_tendsto' (by simpa using (l 0).const_add (∑' n, rk (1 - t n))) fun m => (rk_triangle _ (T m 0) _).trans (add_le_add ?_ le_rfl)⟩
  · have : rk (t n * g (n + 1) - g n) ≤ 0 + 0 := ge_of_tendsto' ((l (n + 1)).add ((l n).comp (tendsto_add_atTop_nat 1))) fun m =>
      (rk_triangle _ (T (m + 1) n) _).trans (add_le_add (by rw [rk_sub_rev, T1, ← mul_sub]; exact rk_comp_le_right ..) le_rfl)
    exact LinearMap.ext fun x => funext fun j => sub_eq_zero.1 (Neumann.eq_zero ((Neumann.nonneg _).antisymm' (by simpa using (entry_le _ x j).trans this)))
  · refine le_trans ?_ (ENNReal.sum_le_tsum (.range m))
    induction m with
    | zero => simp [T0]
    | succ m k => rw [Finset.sum_range_succ]; exact (rk_triangle ..).trans (add_le_add k (step m 0))

theorem exists_killer (f : (ι → R) →ₗ[R] M) {c} (h : rk f < c) : ∃ t : Module.End R (ι → R), (∀ x, f (t x) = 0) ∧ rk (1 - t) ≤ c := by
  obtain ⟨l, e⟩ := exists_listSpan_eq (Module.Finite.fg_top (R := R) (M := ι → R))
  obtain ⟨m, h⟩ := iInf_lt_iff.1 ((iInf_sumOrders_range_le (l := l) f.ker.subtype).trans_lt (by rwa [range_subtype, ← rank_eq_orderSum_ker f e]))
  obtain ⟨t, a, b⟩ := exists_retraction_of_fg ((fg_listSpan (R := R) m).map f.ker.subtype)
  exact ⟨t, fun x => map_subtype_le _ _ (a x), (rank_eq_orderSum_ker _ e).trans_le ((sumOrders_anti fun x k => by simp [b x k]).trans h.le)⟩

omit [Neumann R] in
theorem tot_le {c} (h : ∀ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), rk f ≤ c) : tot R M ≤ c := tot_le_fg.trans <| iSup₂_le fun A a => by
  obtain ⟨n, f, rfl⟩ := (fg_iff_exists_fin_linearMap R M).1 a
  exact h n f

section
variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)] (f : ∀ n, V (n + 1) →ₗ[R] V n)

theorem solve (y : ∀ n, (ι → R) →ₗ[R] V n) (u : (ι → R) →ₗ[R] M)
    (h : ∀ v (x : ∀ n, V n), x 0 = 0 → (∀ n, x n - f n (x (n + 1)) = y n v) → u v = 0) : rk u ≤ ∑' n, tot R (V n ⧸ (f n).range) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε fin => ?_
  obtain ⟨δ, p, hδ⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have step (n) (z : (ι → R) →ₗ[R] V n) : ∃ (t : Module.End R (ι → R)) (z' : (ι → R) →ₗ[R] V (n + 1)), (∀ v, f n (z' v) = z (t v)) ∧
      rk (1 - t) ≤ tot R (V n ⧸ (f n).range) + δ n := by
    obtain ⟨t, a, b⟩ := exists_killer ((f n).range.mkQ ∘ₗ z) ((rk_le _).trans_lt (ENNReal.lt_add_right (ENNReal.ne_top_of_tsum_ne_top fin.ne n) (p n).ne'))
    obtain ⟨z', e⟩ := Module.projective_lifting_property (f n).rangeRestrict ((z ∘ₗ t).codRestrict _ fun v => (Quotient.mk_eq_zero _).1 (a v))
      (f n).surjective_rangeRestrict
    exact ⟨t, z', fun v => congr(($e v).1), b⟩
  choose t z e l using step
  obtain ⟨s, s0, s1⟩ : ∃ s : ∀ n, ((ι → R) →ₗ[R] V n) × Module.End R (ι → R), s 0 = (0, 1) ∧
      ∀ n, s (n + 1) = (z n ((s n).1 - y n ∘ₗ (s n).2), (s n).2 * t n ((s n).1 - y n ∘ₗ (s n).2)) :=
    ⟨fun n => Nat.rec (0, 1) (fun n s => (z n (s.1 - y n ∘ₗ s.2), s.2 * t n (s.1 - y n ∘ₗ s.2))) n, rfl, fun _ => rfl⟩
  have b := ((ENNReal.tsum_le_tsum fun n => l n ((s n).1 - y n ∘ₗ (s n).2)).trans ENNReal.tsum_add.le).trans_lt (ENNReal.add_lt_add_left fin.ne hδ)
  obtain ⟨g, w, k⟩ := exists_product _ b.ne_top
  have G (n v) : (s n).2 (g n v) = g 0 v := by
    induction n with
    | zero => simp [s0]
    | succ n k => rw [← k, ← w n, s1]; rfl
  refine (rk_le_of_ker (f := u) (g := 1 - g 0) fun v m => ?_).trans (k.trans b.le)
  replace m : v - g 0 v = 0 := LinearMap.mem_ker.1 m
  exact h v (fun n => (s n).1 (g n v)) (by simp [s0]) fun n => by
    rw [s1, e, ← Module.End.mul_apply, w]; simp [G, ← sub_eq_zero.1 m]

end

theorem tot_le_filtration {N : ℕ → Submodule R M} (a : Antitone N) (b : ⨅ n, N n = ⊥) : tot R (N 0) ≤ ∑' n, rk ((N (n + 1)).mkQ ∘ₗ (N n).subtype) := by
  refine tot_le fun m u => (solve (V := fun n => N n) (fun n => inclusion (a n.le_succ)) (Pi.single 0 u) u fun v x o e => ?_).trans
    (ENNReal.tsum_le_tsum fun n => (rk_of_surjective _ (mkQ_surjective _)).ge.trans (rk_le_of_ker (by simp [LinearMap.ker_comp, range_inclusion])))
  have k (n) : (u v).1 = -(x (n + 1)).1 := by
    induction n with
    | zero => simpa [o] using congr($(e 0).1).symm
    | succ n k => simpa [k, sub_eq_zero] using congr($(e (n + 1)).1)
  exact Subtype.ext (b.le ((Submodule.mem_iInf _).2 fun n => k n ▸ neg_mem (a n.le_succ (x (n + 1)).2)))

variable (R) in
noncomputable abbrev length : BigLength R where
  elen M := tot R M
  elength_zero z := have := ModuleCat.subsingleton_of_isZero z; tot_zero
  elength_add S s := by
    rw [tot_exact ((CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 s.exact), rk_of_injective _ s.moduleCat_injective_f,
      rk_of_surjective _ s.moduleCat_surjective_g]
  elength_le_iSup_fg _ := tot_le_fg
  elength_pi_le M := by
    let N (n : ℕ) : Submodule R (∀ n, M n) := .pi (.Iio n) fun _ => ⊥
    refine ((rk_of_injective (LinearMap.id.codRestrict (N 0) (by simp [N])) fun _ _ e => congr($e.1)).ge.trans (rk_le _)).trans
      ((tot_le_filtration (N := N) (fun _ _ l _ h i k => h i (k.trans_le l))
        (eq_bot_iff.2 fun x h => funext fun i => (Submodule.mem_iInf _).1 h (i + 1) i i.lt_succ_self)).trans (ENNReal.tsum_le_tsum fun n => ?_))
    exact (rk_le_of_ker (f := (N (n + 1)).mkQ ∘ₗ (N n).subtype) (g := LinearMap.proj n ∘ₗ (N n).subtype) fun x h =>
      (Quotient.mk_eq_zero (N (n + 1))).2 (Nat.forall_lt_succ_right.2 ⟨x.2, h⟩)).trans (rk_le _)
  elength_le_iSup_quot M N a b := by
    rw [tot_exact (LinearMap.exact_subtype_mkQ (N 0)), rk_of_injective _ (injective_subtype _)]
    refine (add_le_add (tot_le_filtration a b) (rk_le _)).trans ?_
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_add]
    refine iSup_mono fun n => ?_
    induction n with
    | zero => simp
    | succ n k =>
      rw [Finset.sum_range_succ_comm, add_assoc]
      refine le_trans (add_le_add le_rfl (k.trans (rk_of_surjective _ (factor_surjective (a n.le_succ))).ge)) (tot_exact (LinearMap.exact_iff.2 ?_)).ge
      simp [LinearMap.range_comp, ker_mapQ]
  elength_limOne_le M f := tot_le fun m u => by
    obtain ⟨y, rfl⟩ := Module.projective_lifting_property (mkQ _) u (mkQ_surjective _)
    refine solve (V := fun n => M n) f (fun n => LinearMap.proj (φ := fun n => M n) n ∘ₗ y) _ fun v x _ e => ?_
    exact (Quotient.mk_eq_zero _).2 ⟨x, funext e⟩

end Dimension

theorem exists_bigLength (R : Type) [Ring R] [Norm R] [Neumann R] : ∃ _ : BigLength R, ∀ M : ModuleCat.{0} R, elen M = Dimension.tot R M :=
  ⟨Dimension.length R, fun _ => rfl⟩

end GaussianCohomology
