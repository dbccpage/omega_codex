import Gln.GaussianModel.Varieties.Transfer.SolutionsAsKernel
import Gln.GaussianModel.Arakelov.Transfer.SubspaceLattices

namespace Arakelov.Transfer
open Filter GaussianVarieties.Transfer
open MvPolynomial hiding funext
variable {K σ ι : Type} [Field K] [CharZero K] [Fintype σ] [Fintype ι] {J : ι → Finset (MvPolynomial σ K)} {s : Finset (MvPolynomial σ K)} {j₀ : σ}

set_option maxHeartbeats 400000 in
theorem exists_high (hJ : ∀ i, ∀ f ∈ J i, f ∈ forms σ K) (hs : ∀ f ∈ s, f ∈ forms σ K) (reg : X j₀ ∈ regular (.span (s : Set (MvPolynomial σ K)))) :
    ∃ c : ℕ, ∀ n e f, c * (∑ i, n i + 1) ≤ e → IsHomogeneous f e → f ∈ sat (power J n ⊔ .span s) → f ∈ power J n ⊔ .span s := by
  classical
  set I := Ideal.span (s : Set (MvPolynomial σ K))
  let ρ := aeval (R := MvPolynomial σ K) fun y : Σ i, J i => monomial (.single y.1 1) y.2.1
  have onto (n : ι →₀ ℕ) : power J n ≤ ρ.range.toSubmodule.comap (monomial n) := by
    induction n using steps with
    | zero => exact fun f _ => ⟨C f, by simp⟩
    | succ n i ih =>
      rw [power_succ, ← (power J n).span_eq, Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨F, e⟩ : ∃ F, ρ F = monomial n a := ih ha
      exact ⟨F * X ⟨i, b, hb⟩, show ρ _ = _ by rw [map_mul, e]; simp [ρ]⟩
  have into (F) (n : ι →₀ ℕ) : (ρ F).coeff n ∈ power J n := by
    induction F using MvPolynomial.induction_on generalizing n with
    | C a => obtain rfl | e := eq_or_ne 0 n; simp [power, Ideal.top_pow]; simp [coeff_C, e]
    | add _ _ a b => simpa using add_mem (a n) (b n)
    | mul_X G y ih =>
      rw [map_mul, aeval_X, coeff_mul_monomial']
      split_ifs with l
      · obtain ⟨n, rfl⟩ := le_iff_exists_add'.1 l
        rw [add_tsub_cancel_right, power_succ]; exact Ideal.mul_mem_mul (ih n) (Ideal.subset_span y.2.2)
      · simp
  let Z : Ideal (MvPolynomial (Σ i, J i) (MvPolynomial σ K)) := .span {C (X j₀)} ⊔ (I.map C).comap ρ
  obtain ⟨r, g, gen⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (Z.colon (.range fun j => C (X j))))
  obtain ⟨c, hg, hy⟩ := ((eventually_all.2 fun p => (eventually_all_finset (ρ (g p)).support).2 fun n _ => eventually_ge_atTop ((ρ (g p)).coeff n).totalDegree).and
    (eventually_all.2 fun y : Σ i, J i => eventually_ge_atTop y.2.1.totalDegree)).exists
  let Low (F : MvPolynomial (Σ i, J i) (MvPolynomial σ K)) := ∃ F', F - F' ∈ Z ∧ ∀ n : ι →₀ ℕ, ((ρ F').coeff n).totalDegree ≤ c * (n.degree + 1)
  have add {F G} : Low F → Low G → Low (F + G) := fun ⟨F', a, b⟩ ⟨G', x, y⟩ =>
    ⟨F' + G', by rw [add_sub_add_comm]; exact Z.add_mem a x, fun n => by simpa using (totalDegree_add ..).trans (max_le (b n) (y n))⟩
  have low (G p) : Low (G * g p) := by
    induction G using MvPolynomial.induction_on with
    | add _ _ a b => rw [add_mul]; exact add a b
    | C a =>
      induction a using MvPolynomial.induction_on with
      | add _ _ a b => simpa [add_mul] using add a b
      | C a => exact ⟨C (C a) * g p, by simp, fun n => by
          by_cases z : (ρ (g p)).coeff n = 0
          · simp [z]
          · simpa [smul_eq_C_mul] using (totalDegree_smul_le a _).trans ((hg p n (by simpa)).trans (Nat.le_mul_of_pos_right _ n.degree.succ_pos))⟩
      | mul_X a j _ =>
        have := Z.mul_mem_left (C a) (Submodule.mem_colon.1 (gen.le (Submodule.subset_span (Set.mem_range_self p))) _ (Set.mem_range_self j))
        exact ⟨0, by convert this using 1; simp; ring, by simp⟩
    | mul_X G y ih =>
      obtain ⟨F, a, b⟩ := ih
      refine ⟨F * X y, by convert Z.mul_mem_left (X y) a using 1; ring, fun n => ?_⟩
      rw [map_mul, aeval_X, coeff_mul_monomial']
      split_ifs with l
      · obtain ⟨n, rfl⟩ := le_iff_exists_add'.1 l
        grw [totalDegree_mul, b, hy y]; simp [mul_add]
      · simp
  have step (n : ι →₀ ℕ) (e f) (l : c * (n.degree + 1) ≤ e) (hom : IsHomogeneous f e) (h : ∀ j, X j * f ∈ power J n ⊔ I) : f ∈ power J n ⊔ I := by
    choose a ha b hb eq using fun j => Submodule.mem_sup.1 (h j)
    choose F hF using fun j => show ∃ F, ρ F = monomial n (a j) from onto n (ha j)
    obtain ⟨G, h⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 <| gen.ge <| Submodule.mem_colon (r := F j₀).2 <| Set.forall_mem_range.2 fun j =>
      Ideal.mem_span_singleton_sup.2 ⟨F j, _, mem_map_C_iff.2 fun m => by
        by_cases e : n = m <;> simp [hF, mul_comm _ (C _), e]
        convert sub_mem (I.mul_mem_left (X j₀) (hb j)) (I.mul_mem_left (X j) (hb j₀)) using 1
        linear_combination X j * eq j₀ - X j₀ * eq j, add_sub_cancel ..⟩
    obtain ⟨F', z, small⟩ : Low (F j₀) := h ▸ Finset.sum_induction _ _ @add ⟨0, by simp⟩ fun _ _ => low ..
    obtain ⟨H, H', m, e'⟩ := Ideal.mem_span_singleton_sup.1 z
    have : X j₀ * (f - (ρ H).coeff n) - (ρ F').coeff n ∈ I := by
      convert add_mem (mem_map_C_iff.1 m n) (hb j₀) using 1
      have := congr((ρ $e').coeff n); simp [hF, mul_comm _ (C _)] at this; linear_combination -this - eq j₀
    have := component_mem hs this (1 + e)
    rw [map_sub, component_mul (isHomogeneous_X ..), homogeneousComponent_eq_zero (1 + e) _ (by have := small n; omega), sub_zero, map_sub, homogeneousComponent_eq_self hom] at this
    refine (Submodule.sub_mem_iff_left _ ?_).1 (Ideal.mem_sup_right (reg _ this))
    simpa using mul_component_mem (k := 1) hJ hs (one_mem _) (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (into H n))) e
  refine ⟨c, Finsupp.equivFunOnFinite.surjective.forall.2 fun n e f l hom m => ?_⟩
  rw [mem_sat] at m
  choose k m using m
  induction k using WellFoundedLT.induction generalizing e f with | _ k ih
  refine step n e f (n.degree_eq_sum ▸ l) hom fun j => ?_
  obtain z | p := (k j).eq_zero_or_pos
  · exact Ideal.mem_of_dvd _ (by simp [z]) (m j)
  refine ih (Function.update k j (k j - 1)) (by simpa) _ _ (le_add_left l) ((isHomogeneous_X ..).mul hom) fun i => Ideal.mem_of_dvd _ ?_ (m i)
  obtain rfl | ne := eq_or_ne i j
  · rw [Function.update_self, ← mul_assoc, pow_sub_one_mul p.ne']
  · exact ⟨X j, by simp [ne]; ring⟩

open GaussianVarieties Topology Pointwise
open scoped Classical

theorem component_mark {X : Factor} {m : X.Mark} {u f} (h : f ∈ m.ideal u) (e) : homogeneousComponent e f ∈ m.ideal u := by
  choose P hP eq using fun t : Fin m.length => exists_gen m[t.1].1
  obtain ⟨T, hT⟩ := good_field (K := Qbar) (X := X)
  have mem (f) : f ∈ m.ideal u ↔ ∀ j, ∃ k : ℕ, .X j ^ k * f ∈ (power P fun t => ⌈m[t.1].2 * u⌉₊) ⊔ T.I ^ 1 := by
    rw [Factor.Mark.mem_ideal, Factor.Mark.product, ← Fin.prod_univ_fun_getElem]; simp only [power, eq, pow_one, hT]; rfl
  exact (mem _).2 fun j => ((mem _).1 h j).imp fun k h => mul_component_mem hP T.forms ⟨k, isHomogeneous_X_pow ..⟩ h e

theorem exists_step (c : ι → ℝ) (r : ι → ℕ) {θ : ℝ} (p : 0 < θ) : ∃ δ > (0 : ℝ), ∀ᶠ u : ℕ in atTop, ∀ t, 0 < c t → (⌈c t / δ⌉₊ + r t) * ⌈δ * u⌉₊ < ⌈(1 + θ) * c t * u⌉₊ := by
  obtain ⟨δ, small, (q : 0 < δ)⟩ := ((eventually_all.2 fun t => eventually_imp_distrib_left.2 fun h : 0 < c t => Setup.small (mul_pos p h) (r t + 1)).and self_mem_nhdsWithin).exists
  exact ⟨δ, q, eventually_all.2 fun t => eventually_imp_distrib_left.2 fun h => ((Ruler.Rate.part (U := ⟨atTop, id, tendsto_id, True⟩) q.le).mul _).lt (.part (by positivity)) (by
    grw [Nat.cast_add, Nat.ceil_lt_add_one (by positivity)]; linarith [small t h, div_mul_cancel₀ (c t) q.ne'])⟩

def IsHigh {X : Factor} (m : X.Mark) (moving : Bool) (G : Finset (MvPolynomial X.Var Qbar)) (D : ℕ) : Prop := ∀ η > 0, ∃ m' : X.Mark,
    m.Forall₂ (fun p q => p.1 = q.1 ∧ (0 < p.2 ↔ 0 < q.2) ∧ |p.2 - q.2| ≤ if moving then η else 0) m' ∧ ∃ δ > (0 : ℝ), ∃ s : Finset _,
      (∀ f ∈ s, f ∈ Submonoid.closure (G : Set _) ∧ f ∈ forms X.Var Qbar) ∧ ∀ᶠ u : ℕ in atTop, letI v := if moving then u else 1; letI n := if moving then ⌈δ * u⌉₊ else 1
        (∀ f ∈ s, f.totalDegree * n ≤ D * v) ∧ bracket n s ≤ m.ideal v ∧ ∀ e ≥ D * v, ∀ f ∈ m'.ideal v, homogeneousComponent e f ∈ bracket n s ⊔ ideal Qbar X.eqs

set_option maxHeartbeats 300000 in
theorem exists_powers {X : Factor} (m : X.Mark) (moving : Bool) : ∃ G, ∀ᶠ D : ℕ in atTop, IsHigh m moving G D := by
  cases moving
  · obtain ⟨s, hs, e⟩ := exists_gen (SetLike.coe (m.ideal 1))
    refine ⟨s, ((eventually_all_finset s).2 fun f _ => eventually_ge_atTop f.totalDegree).mono fun D h _ _ => ⟨m, by simp, 1, one_pos, s, fun f m => ⟨Submonoid.subset_closure m, hs f m⟩,
      .of_forall fun _ => ⟨by simpa, ?_⟩⟩⟩
    rw [show bracket _ s = gen _ by simpa [bracket] using e]
    exact ⟨Ideal.span_le.2 fun _ => And.left, fun e _ f m => Ideal.mem_sup_left (Ideal.subset_span ⟨component_mark m e, e, homogeneousComponent_isHomogeneous ..⟩)⟩
  choose P hP eq using fun t : Fin m.length => exists_gen m[t.1].1
  obtain ⟨T, hT⟩ := good_field (K := Qbar) (X := X)
  obtain ⟨C, high⟩ := exists_high hP T.forms (j₀ := 0) (by rw [← Setup.I, hT]; exact X_mem_regular _)
  obtain ⟨d, hd⟩ := (eventually_all.2 fun t => (eventually_all_finset (P t)).2 fun f _ => eventually_ge_atTop f.totalDegree).exists
  let B := ∑ t : Fin m.length, ⌈2 * m[t.1].2⌉₊
  refine ⟨Finset.univ.biUnion P, ((eventually_ge_atTop (d * B)).and (eventually_ge_atTop (C * (B + 1)))).mono fun D big η pos => ?_⟩
  obtain ⟨θ, near, p, one⟩ := ((m.finite_toSet.eventually_all.2 fun p _ => Setup.small pos |p.2|).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨δ, q, step⟩ := exists_step (fun t : Fin m.length => m[t.1].2) (P · |>.card) p
  let K (t : Fin m.length) := ⌈m[t.1].2 / δ⌉₊
  let H (s : Finset (MvPolynomial X.Var Qbar)) (e : ℕ) := ∀ f ∈ s, f ∈ Submonoid.closure (Finset.univ.biUnion P : Set _) ⊓ forms X.Var Qbar ∧ f.totalDegree ≤ d * e
  have mul {s s' e e'} (a : H s e) (b : H s' e') : H (s * s') (e + e') := Finset.forall_mem_image₂.2 fun f x g y =>
    ⟨mul_mem (a f x).1 (b g y).1, by grw [totalDegree_mul, (a f x).2, (b g y).2, mul_add]⟩
  have all (A : Finset _) : H (∏ t ∈ A, P t ^ K t) (∑ t ∈ A, K t) := by
    induction A using Finset.cons_induction with
    | empty => simp [H]
    | cons t _ _ ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      exact mul ((K t).rec (by simp [H]) fun _ h => mul (e' := 1) h fun f m => ⟨⟨Submonoid.subset_closure (by simpa using ⟨t, m⟩), hP t f m⟩, by simpa using hd t f m⟩) ih
  have prod (c : ℝ) (u) : Factor.Mark.ideal (X := X) (m.map fun p => (p.1, c * p.2)) u = sat ((power P fun t => ⌈c * m[t.1].2 * u⌉₊) ⊔ ideal Qbar X.eqs) := by
    ext; rw [Factor.Mark.mem_ideal, mem_sat, Factor.Mark.product, List.map_map, ← Fin.prod_univ_fun_getElem]; simp only [power, eq]; rfl
  refine ⟨m.map fun p => (p.1, (1 + θ) * p.2), ?_, δ, q, ∏ t, P t ^ K t, fun f h => Submonoid.mem_inf.1 (all .univ f h).1, ?_⟩
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun x h => ⟨rfl, (mul_pos_iff_of_pos_left (by linarith)).symm, by simpa [add_mul, abs_of_pos p, mul_comm θ] using (near x h).le⟩
  filter_upwards [eventually_gt_atTop 0, step] with u z l
  have le (t : Fin m.length) : ⌈(1 + θ) * m[t.1].2 * u⌉₊ ≤ ⌈2 * m[t.1].2⌉₊ * u := Nat.ceil_le.2 (by
    push_cast; gcongr ?_ * _; nlinarith [Nat.le_ceil (2 * m[t.1].2), ⌈2 * m[t.1].2⌉₊.cast_nonneg (α := ℝ)])
  have zero {t : Fin m.length} (h : ¬0 < m[t.1].2) : K t = 0 := Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) q.le)
  simp only [ite_true, map_prod, map_pow]
  refine ⟨fun f h => ?_, ?_, fun e l' f h => ?_⟩
  · grw [(all _ f h).2, ← big.1, mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul]; gcongr _ * ∑ _, ?_ with t
    by_cases h : 0 < m[t.1].2
    · grw [← le, ← l t h]; exact Nat.mul_le_mul_right _ le_self_add
    · simp [zero h]
  · rw [show m.ideal u = _ by simpa using prod 1 u]
    refine le_trans (le_sup_of_le_left (Finset.prod_le_prod fun t _ => ?_)) le_sat
    grw [bracket_le, ← pow_mul]
    refine Ideal.pow_le_pow_right (Nat.ceil_le.2 ?_)
    unfold K; grw [Nat.cast_mul, ← Nat.le_ceil (δ * u), ← Nat.le_ceil]; field_simp; rfl
  replace h := component_mark h e
  rw [prod] at h; rw [← hT] at h ⊢
  refine SetLike.le_def.1 (sup_le_sup_right (a := power P _) (Finset.prod_le_prod fun t _ => ?_) T.I) (high _ e _ (le_trans ?_ l') (homogeneousComponent_isHomogeneous ..) h)
  · by_cases h : 0 < m[t.1].2
    · exact (Ideal.pow_le_pow_right (l t h).le).trans (le_bracket _ (by positivity) _)
    · simp [zero h]
  · grw [← big.2, Finset.sum_le_sum fun t _ => le t, ← Finset.sum_mul, mul_assoc, add_one_mul]; gcongr; exact z

end Arakelov.Transfer
