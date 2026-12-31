import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.UpperBound
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.LowerBound
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Specialization
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Hurwitz.Branch
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.BoundedFunctionals
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Frames

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Polynomial Covers Filter Topology

variable {g : ℕ} {G : Type} [Group G] [Fintype G]

namespace Kobayashi
variable (S : Slice Qbar g G)

def branch : S.A[X] := S.chart.branchPolynomial.map (S.restrict : S.chart.A →+* S.A)

theorem isStable_branch : S.cover.IsStable g (branch S) :=
  let _ := Algebra.compHom S.chart.A (Rat.castHom Qbar)
  S.chart.isStable.map _

theorem factors_branch : Hurwitz.Factors (branch S) (S.restrict <| S.chart.branchPoint ·)
    (S.restrict <| S.chart.nodePoint ·) fun e => S.restrict (S.chart.parameter e ^ S.chart.index e) :=
  Hurwitz.Factors.map ⟨by rw [Fintype.prod_sum_type]; rfl, S.chart.isCoprime⟩ (S.restrict : S.chart.A →+* S.A)

theorem frame_mem (j) : S.frame j ∈ S.cover.quadratic := S.span_frame.le (Submodule.subset_span ⟨j, rfl⟩)

theorem boundary_mem_radical : C S.boundary ∈ (Ideal.span {branch S, (branch S).derivative}).radical := by
  rw [Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.2 fun P ⟨hP, _⟩ => by_contra fun h => ?_
  obtain ⟨K, _, φ, rfl⟩ : ∃ (K : Type) (_ : Field K) (φ : S.A[X] →+* K), RingHom.ker φ = P :=
    ⟨_, _, _, P.ker_algebraMap_residueField⟩
  have := (φ.comp (algebraMap Qbar _)).charZero_iff (RingHom.injective _) |>.1 inferInstance
  simp only [RingHom.mem_ker, Slice.boundary, map_prod, Finset.prod_eq_zero_iff, S.coordinate_node] at h
  have e (p : S.A[X]) : (p.map (φ.comp C)).eval (φ X) = φ p := by rw [eval_map, ← hom_eval₂, eval₂_C_X]
  refine (((factors_branch S).map (φ.comp C)).separable_iff.2 (by simp_all)).eval₂_derivative_ne_zero (.id K)
    ((e _).trans (hP (Ideal.subset_span (by simp)))) ?_
  rw [derivative_map]
  exact (e _).trans (hP (Ideal.subset_span (by simp)))

theorem exists_restriction {t : S.A →ₐ[Qbar] Qbar} {C : Curve g} {q : C.Frame} (h : S.HasFrame t q) :
    ∃ π : functions S.cover →+* C.F, (∀ a, π (algebraMap _ _ a) = algebraMap _ _ (t a)) ∧ π (abscissa _) = q.x ∧
      ∀ i hi, π ⟨S.frame i, hi⟩ = q.u i := by
  obtain ⟨-, j, hj, hx, hu⟩ := h
  have := (sheet (G := G) (A := Qbar) (1, ⟨0, (isStable_branch S).pos⟩)).domain_nontrivial
  have inj : Function.Injective j := j.toRingHom.injective
  have (r : functions S.cover) : ∃ f, j f = Series.map (t : S.A →+* Qbar) r.1 := by
    obtain ⟨p, hp, h⟩ := r.2.1
    exact hj.ge ⟨⟨_, hp.map (t : S.A →+* Qbar), by rw [← map_poly, ← map_mul]; exact S.cover.map_mem _ h⟩,
      map_mem_invariants _ r.2.2⟩
  choose π hπ using this
  refine ⟨⟨⟨⟨π, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp [← inj.eq_iff, hπ, hx, hu]

def frameTrace (j : Fin (3 * g - 3)) : S.A[X] := tracePoly (poly (branch S) * S.frame j)

theorem sheetTrace_sum {K : Type} [Field K] (t : S.A →+* K) (c : Fin (3 * g - 3) → K) :
    sheetTrace (poly ((branch S).map t) * ∑ j, c j • Series.map t (S.frame j)) =
      poly (∑ j, c j • (frameTrace S j).map t) := by
  let _ := Algebra.compHom S.A (Rat.castHom Qbar)
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, ← map_poly, ← map_mul, ← map_sheetTrace, frameTrace,
    sheetTrace_dualizing (S.cover.ring_le_dualizing ((isStable_branch S).poly_mul_mem (frame_mem S _).1.1))]

theorem linearIndependent_frameTrace (t : S.A →+* ℂ) : LinearIndependent ℂ fun j => (frameTrace S j).map t := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  have h := sheetTrace_sum S t c
  rw [hc, map_zero, sheetTrace_poly_mul, (isUnit_poly ((isStable_branch S).monic.map t)).mul_right_eq_zero] at h
  obtain ⟨_, p, -, hp⟩ := S.kodairaSpencer i
  have : residue (poly (p.map t) * ∑ j, c j • Series.map t (S.frame j)) = 0 := by
    rw [residue_apply, ← coeff_sheetTrace (1, ⟨0, (isStable_branch S).pos⟩), sheetTrace_poly_mul, h, mul_zero, map_zero]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, ← map_poly, ← map_mul, residue_map, (hp _).2] at this
  simpa [apply_ite t] using this

theorem exists_eval_frameTrace_ne_zero (t : S.A →+* ℂ) {a : ℂ} (ha : (X - C a) ^ 2 ∣ (branch S).map t) :
    ∃ j, ((frameTrace S j).map t).eval a ≠ 0 := by
  let _ := Algebra.compHom S.A (Rat.castHom Qbar)
  obtain ⟨q, hq, Q, e, hQ⟩ := ((isStable_branch S).map t).exists_quadratic 1
  rw [((isStable_branch S).quadratic_map t).2.2.eq_span, ← S.span_frame] at hq
  have := (Submodule.image_span_subset (mapₛₗ t) (.range S.frame) (.span ℂ (.range (Series.map t <| S.frame ·)))).2
    (Set.forall_mem_range.2 fun j => Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (Submodule.span_le.2 this hq)
  obtain rfl : Q = ∑ j, c j • (frameTrace S j).map t := Polynomial.ext fun k => by
    simp only [← coeff_poly_neg (G := G) (1, ⟨0, (isStable_branch S).pos⟩)]
    rw [← e, ← sheetTrace_sum, sheetTrace_poly_mul]; rfl
  obtain ⟨P, hP⟩ := ha
  by_contra! h
  simpa [hP, eval_finsetSum, h, sq] using hQ a

end Kobayashi

open Kobayashi

theorem Slice.exists_complex_bound (_hg : 2 ≤ g) (S : Slice Qbar g G) : ∃ s : Finset S.A, ∀ c : ℝ, ∀ m > 0, ∃ c' : ℝ,
    ∀ (ι : Qbar →+* ℂ) t (C : Curve g) (q : C.Frame), S.HasFrame t q → (∀ a ∈ s, ‖ι (t a)‖ ≤ c) →
      ∀ φ : Arc C.F ι, φ.IsDisc →
        ∀ i, ‖(differential ι 2 (q.u i) q.x φ).coeff 0‖ ^ (m : ℕ) * ‖ι (t S.boundary)‖ ≤ c' := by
  let _ := Algebra.compHom S.A (Rat.castHom Qbar)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := Qbar) (A := S.A)
  refine ⟨s, fun c m hm => ?_⟩
  suffices ∀ j, ∃ c' : ℕ, ∀ (ι : Qbar →+* ℂ) t (C : Curve g) (q : C.Frame), S.HasFrame t q →
      (∀ a ∈ s, ‖ι (t a)‖ ≤ c) → ∀ φ : Arc C.F ι, φ.IsDisc →
        ‖(differential ι 2 (q.u j) q.x φ).coeff 0‖ ^ m * ‖ι (t S.boundary)‖ ≤ c' by
    choose b hb using this
    exact (Finite.exists_le fun j => (b j : ℝ)).imp fun _ h ι t C q hq ht φ hφ j => (hb j ι t C q hq ht φ hφ).trans (h j)
  intro j
  by_contra! h
  choose ι t C q hq ht φ hφ h using h
  choose ψ hψ using fun i => DiscField.exists_ringHom (hφ i)
  choose π hπ hx hu using fun i => exists_restriction S (hq i)
  obtain ⟨N, hN⟩ := boundary_mem_radical S
  have hb (a : S.A) : ∃ b, ∀ i, ‖ι i (t i a)‖ ≤ b := by
    induction hs.ge (Algebra.mem_top (x := a)) using Algebra.adjoin_induction with
    | mem a ha => exact ⟨c, fun i => ht i a ha⟩
    | algebraMap a => exact (Rigidity.exists_bound_at_places a).imp fun _ ⟨_, h, _⟩ i => by simpa using h _
    | add _ _ _ _ h h' => exact ⟨_, fun i => by simpa only [map_add] using norm_add_le_of_le (h.choose_spec i) (h'.choose_spec i)⟩
    | mul _ _ _ _ h h' => exact ⟨_, fun i => by simpa only [map_mul] using norm_mul_le_of_le (h.choose_spec i) (h'.choose_spec i)⟩
  have hj : S.frame j ∈ functions S.cover := ⟨mem_fractions_of_mem_pow (frame_mem S j).1.1, (frame_mem S j).2⟩
  obtain ⟨b, hb⟩ := exists_eventually_norm_le (isStable_branch S) (β := S.boundary ^ (N + 1))
    (by rw [map_pow]; exact Ideal.pow_mem_of_pow_mem _ hN N.le_succ) (hyperfilter ℕ) (t := fun i => (ι i).comp (t i))
    (fun i => by simpa using (hq i).1) (fun a => (hb a).imp fun _ => .of_forall) (ψ := fun i => (ψ i).comp (π i))
    (fun i a => DiscField.series.injective (by rw [RingHom.comp_apply, hψ, hπ, (φ i).2, DiscField.series_const]; rfl))
    (q := ⟨_, hj⟩) (frame_mem S j).1
    (c := fun i => (differential (ι i) 2 ((q i).u j) (q i).x (φ i)).coeff 0)
    (fun i => by simp only [map_mul, map_pow, DiscField.series_derivative, RingHom.comp_apply, hψ, hx, hu, differential])
    (fun i e => (h i).not_ge (by simp [e, hm.ne'])) (m * (N + 1))
  obtain ⟨i, h1, h2⟩ := (hb.and ((((tendsto_pow_atTop N.add_one_ne_zero).comp (tendsto_atTop_mono (fun i => (h i).le)
    tendsto_natCast_atTop_atTop)).mono_left Nat.hyperfilter_le_atTop).eventually_gt_atTop b)).exists
  exact h2.not_ge (by simpa [mul_pow, pow_mul] using h1)

theorem Slice.exists_small_determinant (hg : 2 ≤ g) (S : Slice Qbar g G) (hS : S.centre S.boundary = 0)
    (ι : Qbar →+* ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset S.A, ∀ t (C : Curve g) (q q' : C.Frame) (M : Matrix _ _ Qbar),
      S.HasFrame t q → (∀ a ∈ s, ‖ι (t a - S.centre a)‖ < 1) → q'.InUnitBall ι →
      (∀ i, differential (.id Qbar) 2 (q'.u i) q'.x = ∑ j, M i j • differential _ 2 (q.u j) q.x) →
        ‖ι M.det‖ ≤ ε := by
  let _ := Algebra.compHom S.A (Rat.castHom Qbar)
  by_contra! h
  choose t _ q q' M hq ht hq' hM h using h
  replace ht (a : S.A) : Tendsto (fun s => ι.comp (t s : S.A →+* Qbar) a) atTop (𝓝 (ι.comp (S.centre : S.A →+* Qbar) a)) := by
    refine Metric.nhds_basis_ball_inv_nat_pos.tendsto_right_iff.2 fun N hN => ?_
    filter_upwards [eventually_ge_atTop {N * a}] with s hs
    rw [mem_ball_iff_norm, lt_div_iff₀' (by positivity)]
    simpa [← mul_sub] using ht s (N * a) (by simpa using hs)
  obtain ⟨a, ha⟩ : ∃ a, (X - C (ι a)) ^ 2 ∣ (branch S).map (ι.comp (S.centre : S.A →+* Qbar)) := by
    simp only [boundary, map_prod, Finset.prod_eq_zero_iff, S.coordinate_node] at hS
    obtain ⟨e, -, he⟩ := hS
    exact ⟨S.centre (S.restrict (S.chart.nodePoint e)), by simpa [Hurwitz.factor, he, (S.chart.index_pos e).ne'] using
      ((factors_branch S).map (ι.comp (S.centre : S.A →+* Qbar))).dvd (.inr e)⟩
  suffices Tendsto (fun s => ((M s).map ι).det) atTop (𝓝 0) from
    hε.not_ge (ge_of_tendsto' (tendsto_zero_iff_norm_tendsto_zero.1 this) fun s => by simpa [ι.map_det] using (h s).le)
  refine tendsto_det (fun s k j => ι (M s k j)) (linearIndependent_frameTrace S _) (exists_eval_frameTrace_ne_zero S _ ha)
    (v := fun s z j => (frameTrace S j).eval₂ (ι.comp (t s)) z)
    (fun z j => by rw [eval_map]; exact tendsto_eval₂ ht _ tendsto_const_nhds) fun δ hδ => ?_
  obtain ⟨ρ, hρ⟩ := exists_large_disc ht (isStable_branch S).monic ha (Fintype.card (G × Fin S.n)) hδ
  have : Countable Qbar := Set.countable_univ_iff.1
    ((Algebraic.countable ℚ Qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  have : ∃ᶠ z in 𝓝[≠] ι a, z ∉ Set.range ι := frequently_nhdsWithin_iff.2 <|
    (mem_closure_iff_frequently.1 ((Set.countable_range ι).dense_compl ℂ _)).mono fun z hz => ⟨hz, fun e => hz ⟨a, e.symm⟩⟩
  refine (this.and_eventually hρ).mono fun z ⟨hz, h⟩ => h.mono fun s ⟨h1, h2⟩ k => ?_
  obtain ⟨-, j, hj, hx, hu⟩ := hq s
  simp only [← eval₂_map] at h1 h2 ⊢
  have := norm_trace_le ((isStable_branch S).toIsAdmissible.map (t s : S.A →+* Qbar)) h2 (isStable_branch S).pos hz j
    (fun f => (hj.le ⟨f, rfl⟩).1) hx (u := ∑ j, M s k j • (q s).u j)
    (by rw [differential_sum_smul, ← (q s).differential_eq_sum hg (hM s k)]; exact fun φ hφ => hq' s φ hφ k)
    (Eq.trans (by simp [hu]) (sheetTrace_sum S (t s : S.A →+* Qbar) (M s k)))
  rw [norm_mul] at this
  simpa [eval₂_finsetSum] using (lt_of_mul_lt_mul_right (this.trans_lt h1) (norm_nonneg _)).le

end MainClauses.AnabelianReciprocity.Forms.Moduli
