import Gln.ForMathlib.Algebra.RealProducts

noncomputable section
namespace AnalyticNumberTheory
open Filter
open scoped Classical

variable {ι : Type*}

def expMonomial (a : ι → ℂ) (f : ι →₀ ℕ) : ℂ := f.prod fun i n => a i ^ n

theorem expMonomial_add (a : ι → ℂ) (f g : ι →₀ ℕ) : expMonomial a (f + g) = expMonomial a f * expMonomial a g :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem expMonomial_single (a : ι → ℂ) (i : ι) (n : ℕ) : expMonomial a (Finsupp.single i n) = a i ^ n :=
  Finsupp.prod_single_index (pow_zero _)

theorem summable_norm_of_summable_expMonomial (a : ι → ℂ) (h : Summable fun f => ‖expMonomial a f‖) :
    Summable fun i => ‖a i‖ :=
  (h.comp_injective (Finsupp.single_left_injective (b := 1) one_ne_zero)).congr fun i => by
    simp [expMonomial_single]

theorem norm_lt_one_of_summable_expMonomial (a : ι → ℂ) (h : Summable fun f => ‖expMonomial a f‖) (i : ι) : ‖a i‖ < 1 := by
  have := (h.comp_injective (Finsupp.single_injective i)).congr (g := fun n : ℕ => ‖a i‖ ^ n)
    fun n => by simp [expMonomial_single]
  simpa using summable_geometric_iff_norm_lt_one.1 this

theorem hasSum_expMonomial_support_subset (a : ι → ℂ) (h : Summable fun f => ‖expMonomial a f‖) (S : Finset ι) :
    HasSum (fun f : {f : ι →₀ ℕ // f.support ⊆ S} => expMonomial a f.1) (∏ i ∈ S, (1 - a i)⁻¹) := by
  induction S using Finset.induction with
  | empty =>
    have hu : ∀ f : {f : ι →₀ ℕ // f.support ⊆ ∅}, f.1 = 0 := fun f => by simpa using f.2
    have : Unique {f : ι →₀ ℕ // f.support ⊆ ∅} :=
      ⟨⟨⟨0, by simp⟩⟩, fun f => Subtype.ext (hu f)⟩
    convert hasSum_unique (fun f : {f : ι →₀ ℕ // f.support ⊆ ∅} => expMonomial a f.1) using 1
    simp [hu, expMonomial]
  | insert i S hi ih =>
    let e : ℕ × {f : ι →₀ ℕ // f.support ⊆ S} ≃ {f : ι →₀ ℕ // f.support ⊆ insert i S} :=
      { toFun := fun x => ⟨Finsupp.single i x.1 + x.2.1, fun j hj => by
          rcases Finset.mem_union.1 (Finsupp.support_add hj) with h' | h'
          · exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h')))
          · exact Finset.mem_insert_of_mem (x.2.2 h')⟩
        invFun := fun g => (g.1 i, ⟨g.1.erase i, fun j hj => by
          rw [Finsupp.support_erase, Finset.mem_erase] at hj
          exact (Finset.mem_insert.1 (g.2 hj.2)).resolve_left hj.1⟩)
        left_inv := fun x => by
          have h0 : x.2.1 i = 0 := Finsupp.notMem_support_iff.1 fun h' => hi (x.2.2 h')
          refine Prod.ext (by simp [h0]) (Subtype.ext ?_)
          ext j
          rcases eq_or_ne j i with rfl | hj <;> simp [*]
        right_inv := fun g => Subtype.ext (Finsupp.single_add_erase i g.1) }
    rw [Finset.prod_insert hi, ← e.hasSum_iff]
    have hfun : ((fun f : {f : ι →₀ ℕ // f.support ⊆ insert i S} => expMonomial a f.1) ∘ e) =
        fun x : ℕ × {f : ι →₀ ℕ // f.support ⊆ S} => a i ^ x.1 * expMonomial a x.2.1 := by
      funext x
      simp [e, expMonomial_add, expMonomial_single]
    have h1 : Summable fun f : {f : ι →₀ ℕ // f.support ⊆ insert i S} => expMonomial a f.1 :=
      h.of_norm.comp_injective (i := fun f : {f : ι →₀ ℕ // f.support ⊆ insert i S} => f.1)
        Subtype.val_injective
    have h2 : Summable fun x : ℕ × {f : ι →₀ ℕ // f.support ⊆ S} => a i ^ x.1 * expMonomial a x.2.1 :=
      hfun ▸ h1.comp_injective e.injective
    rw [hfun]
    have h3 := hasSum_geometric_of_norm_lt_one (norm_lt_one_of_summable_expMonomial a h i)
    exact HasSum.mul (f := fun n : ℕ => a i ^ n) (g := fun f : {f : ι →₀ ℕ // f.support ⊆ S} => expMonomial a f.1)
      h3 ih h2

theorem hasProd_exp_tsum_neg_log (a : ι → ℂ) (h : Summable fun f => ‖expMonomial a f‖) :
    HasProd (fun i => (1 - a i)⁻¹) (Complex.exp (∑' i, -Complex.log (1 - a i))) := by
  have h1 : Summable fun i => -Complex.log (1 - a i) := (summable_norm_of_summable_expMonomial a h).of_norm.clog_one_sub.neg
  have hne : ∀ i, 1 - a i ≠ 0 := fun i hi => by
    have := norm_lt_one_of_summable_expMonomial a h i
    rw [← sub_eq_zero.1 hi] at this
    simp at this
  refine (Tendsto.congr (fun S => ?_) ((Complex.continuous_exp.tendsto _).comp h1.hasSum))
  simp [Complex.exp_sum, Complex.exp_neg, Complex.exp_log (hne _)]

theorem exp_tsum_neg_log_eq_tsum_expMonomial (a : ι → ℂ) (h : Summable fun f => ‖expMonomial a f‖) :
    Complex.exp (∑' i, -Complex.log (1 - a i)) = ∑' f, expMonomial a f := by
  refine tendsto_nhds_unique (hasProd_exp_tsum_neg_log a h) ?_
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (S : Finset ι) f => {f : ι →₀ ℕ | f.support ⊆ S}.indicator (expMonomial a) f) (g := expMonomial a) h
    (fun f => tendsto_const_nhds.congr' <| (eventually_ge_atTop f.support).mono fun S hS =>
      (Set.indicator_of_mem (show f ∈ {g : ι →₀ ℕ | g.support ⊆ S} from hS) _).symm)
    (Eventually.of_forall fun S f => norm_indicator_le_norm_self _ _)
  refine this.congr fun S => ?_
  rw [← tsum_subtype]
  exact (hasSum_expMonomial_support_subset a h S).tsum_eq

theorem hasProd_tsum_expMonomial (a : ι → ℂ) (h : Summable fun f => ‖expMonomial a f‖) :
    HasProd (fun i => (1 - a i)⁻¹) (∑' f, expMonomial a f) ∧ (∑' f, expMonomial a f) ≠ 0 ∧
      ‖(∑' f, expMonomial a f)⁻¹‖ ≤ Real.exp (∑' i, ‖a i‖) := by
  have hp := hasProd_exp_tsum_neg_log a h
  rw [← exp_tsum_neg_log_eq_tsum_expMonomial a h]
  refine ⟨hp, Complex.exp_ne_zero _, ?_⟩
  refine le_of_tendsto' ((Tendsto.inv₀ hp (Complex.exp_ne_zero _)).norm) fun S => ?_
  rw [Finset.prod_inv_distrib, inv_inv, norm_prod]
  refine (prod_le_prod_of_nonneg (fun i _ => norm_nonneg _) fun i _ => ?_).trans
    ((Real.exp_sum S fun i => ‖a i‖).symm.le.trans
      (Real.exp_le_exp.2 ((summable_norm_of_summable_expMonomial a h).sum_le_tsum S fun i _ => norm_nonneg _)))
  calc ‖1 - a i‖ ≤ ‖a i‖ + 1 := (norm_sub_le _ _).trans_eq (by rw [norm_one, add_comm])
    _ ≤ Real.exp ‖a i‖ := Real.add_one_le_exp _

end AnalyticNumberTheory
