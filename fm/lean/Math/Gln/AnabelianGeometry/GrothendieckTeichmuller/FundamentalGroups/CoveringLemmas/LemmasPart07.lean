import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Polynomial Filter Topology Set

private theorem norm_leadingCoeff_mul_pow_le_norm_eval (p : ℂ[X]) (a : ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ b, p.eval b = 0 → ε ≤ ‖a - b‖) :
    ‖p.coeff p.natDegree‖ * ε ^ p.natDegree ≤ ‖p.eval a‖ := by
  have hs := IsAlgClosed.splits p
  have key : ∀ s : Multiset ℂ, (∀ b ∈ s, ε ≤ ‖a - b‖) →
      ε ^ s.card ≤ ‖(s.map (a - ·)).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b s ih =>
      intro hb
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
      exact mul_le_mul (hb b (by simp)) (ih fun c hc => hb c (by simp [hc])) (by positivity)
        (norm_nonneg _)
  rw [hs.eval_eq_prod_roots, norm_mul, coeff_natDegree]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [hs.natDegree_eq_card_roots]
  exact key _ fun b hb => h b (isRoot_of_mem_roots hb)

private theorem eventually_exists_root_near {X : Type} [TopologicalSpace X] {n : ℕ} {R : X → Polynomial ℂ}
    (hc : ∀ k, Continuous fun x => (R x).coeff k)
    (hd : ∀ x, (R x).natDegree = n ∧ (R x).Separable) {x : X} {a : ℂ} (ha : (R x).eval a = 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, ∃ b, (R y).eval b = 0 ∧ ‖a - b‖ < ε := by
  have h1 : Continuous fun y => ‖(R y).eval a‖ := by
    refine Continuous.norm ?_
    have : (fun y => (R y).eval a) = fun y => ∑ i ∈ Finset.range (n + 1), (R y).coeff i * a ^ i := by
      funext y; rw [eval_eq_sum_range, (hd y).1]
    rw [this]
    exact continuous_finsetSum _ fun i _ => (hc i).mul continuous_const
  have h2 : Continuous fun y => ‖(R y).coeff n‖ * ε ^ n := (hc n).norm.mul continuous_const
  have h3 : ‖(R x).eval a‖ < ‖(R x).coeff n‖ * ε ^ n := by
    rw [ha, norm_zero]
    refine mul_pos (norm_pos_iff.2 ?_) (pow_pos hε _)
    rw [← (hd x).1]
    exact leadingCoeff_ne_zero.2 (hd x).2.ne_zero
  filter_upwards [(isOpen_lt h1 h2).mem_nhds h3] with y hy
  by_contra! h
  have := norm_leadingCoeff_mul_pow_le_norm_eval (R y) a ε hε.le h
  rw [(hd y).1] at this
  exact absurd hy (not_lt.2 this)

private theorem finite_and_card_roots_of_separable {p : ℂ[X]} (h : p.Separable) :
    Finite {z // p.eval z = 0} ∧ Nat.card {z // p.eval z = 0} = p.natDegree := by
  classical
  have e : {z // p.eval z = 0} ≃ p.rootSet ℂ :=
    Equiv.subtypeEquivRight fun z => by simp [mem_rootSet, h.ne_zero]
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact card_rootSet_eq_natDegree h (IsAlgClosed.splits _)

theorem covering_second_lemma_holds  :
    SimpleRootsCovering := by
  intro X _ n R hc hd x0
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Fin n) ⟨inferInstance, ?_⟩
  have hfin : ∀ x, Finite {z // (R x).eval z = 0} := fun x => (finite_and_card_roots_of_separable (hd x).2).1
  have hcard : ∀ x, Nat.card {z // (R x).eval z = 0} = n :=
    fun x => (finite_and_card_roots_of_separable (hd x).2).2.trans (hd x).1
  have r : {z // (R x0).eval z = 0} ≃ Fin n := Finite.equivFinOfCardEq (hcard x0)
  obtain ⟨D, hD, hdis⟩ : ∃ D : Fin n → Set ℂ, (∀ j, (r.symm j).1 ∈ D j ∧ IsOpen (D j)) ∧
      ∀ i j z, z ∈ D i → z ∈ D j → i = j := by
    obtain ⟨D, hD, hp⟩ := (Set.finite_range fun j => (r.symm j).1).t2_separation
    refine ⟨fun j => D (r.symm j).1, fun j => hD _, fun i j z hi hj => ?_⟩
    by_contra hij
    exact Set.disjoint_left.1 (hp ⟨i, rfl⟩ ⟨j, rfl⟩
      fun h => hij (r.symm.injective (Subtype.ext h))) hi hj
  have near : ∀ x a (V : Set ℂ), (R x).eval a = 0 → V ∈ 𝓝 a →
      ∀ᶠ y in 𝓝 x, ∃ b, (R y).eval b = 0 ∧ b ∈ V := by
    intro x a V ha hV
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [eventually_exists_root_near hc hd ha hε] with y ⟨b, h1, h2⟩
    exact ⟨b, h1, hb (by rwa [Metric.mem_ball', dist_eq_norm])⟩
  let U : Set X := {y | ∀ j, ∃ b, (R y).eval b = 0 ∧ b ∈ D j}
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    refine eventually_all.2 fun j => ?_
    obtain ⟨b, h1, h2⟩ := hy j
    exact near y b _ h1 ((hD j).2.mem_nhds h2)
  have hf : Continuous fun w : {w : X × ℂ // (R w.1).eval w.2 = 0} => w.1.1 := by fun_prop
  refine ⟨U, fun j => ⟨_, (r.symm j).2, (hD j).1⟩, hU, hU.preimage hf, ?_⟩
  choose s hs hsD using fun (y : U) => y.2
  have hsur : ∀ (y : U) b, (R y).eval b = 0 → ∃ j, s y j = b := by
    intro y b hb
    have hb' : Function.Bijective fun j => (⟨s y j, hs y j⟩ : {z // (R y).eval z = 0}) := by
      refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun i j h => ?_, by simp [hcard]⟩
      have h' : s y i = s y j := congrArg Subtype.val h
      exact hdis i j _ (hsD y i) (h' ▸ hsD y j)
    obtain ⟨j, hj⟩ := hb'.2 ⟨b, hb⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  choose k hk using hsur
  have hkD : ∀ y b hb, b ∈ D (k y b hb) := fun y b hb => by
    have := hsD y (k y b hb); rwa [hk] at this
  have hsc : ∀ j, Continuous fun y => s y j := by
    intro j
    refine continuous_iff_continuousAt.2 fun y V hV => ?_
    have := continuous_subtype_val.continuousAt.eventually
      (near y.1 _ _ (hs y j) (inter_mem hV ((hD j).2.mem_nhds (hsD y j))))
    refine mem_map.2 ?_
    filter_upwards [this] with y' ⟨b, h1, h2, h3⟩
    have e := hk y' b h1
    rw [hdis _ _ _ (hkD y' b h1) h3] at e
    show s y' j ∈ V
    rwa [e]
  refine ⟨⟨⟨fun e => (⟨e.1.1.1, e.2⟩, k ⟨e.1.1.1, e.2⟩ e.1.1.2 e.1.2),
    fun q => ⟨⟨(q.1.1, s q.1 q.2), hs _ _⟩, q.1.2⟩, fun e => ?_, fun q => ?_⟩, ?_, ?_⟩, fun _ => rfl⟩
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (hk _ _ _)))
  · exact Prod.ext rfl (hdis _ _ _ (hkD _ _ _) (hsD _ _))
  · refine Continuous.prodMk (by fun_prop) (continuous_discrete_rng.2 fun j => ?_)
    have hg : Continuous fun e : (fun w : {w : X × ℂ // (R w.1).eval w.2 = 0} => w.1.1) ⁻¹' U =>
      e.1.1.2 := by fun_prop
    convert (hD j).2.preimage hg using 1
    ext e
    constructor
    · rintro rfl
      exact hkD _ _ _
    · exact fun h => hdis _ _ _ (hkD _ _ _) h
  · refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _) _
    exact continuous_prod_of_discrete_right.2 hsc

end PadicSections.GrothendieckTeichmullerTheory.T
