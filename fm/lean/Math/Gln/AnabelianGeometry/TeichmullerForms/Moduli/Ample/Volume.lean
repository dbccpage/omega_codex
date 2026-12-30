import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Ample.Centres
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Ample.Wronskians

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
open Filter Topology Asymptotics Matrix Transfer Transfer.Analytic
open Hecke (ComplexPoint IsAnalytification)
open scoped ComplexOrder

variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {C C' : Coordinates F d} {ι : Qbar →+* ℂ}
  {R : AffineModel C} {W : IntermediateField Qbar F} {t e : Set F} {s f : F} {z : Point F}

theorem isBigO_det {I : Type*} {l : Filter I} {G H : I → Matrix (Fin d) (Fin d) ℂ}
    (hG : ∀ i, (G i).PosSemidef) (hH : ∀ i, (H i).PosSemidef)
    (h : (fun v => realForm (G v.1) v.2 v.2) =O[comap Prod.fst l] fun v => realForm (H v.1) v.2 v.2) :
    (fun i => (G i).det) =O[l] fun i => (H i).det := by
  obtain ⟨c, hc⟩ := h.bound
  refine .of_bound _ <| (eventually_comap.1 hc).mono fun i h =>
    det_le_pow_mul_det (c := c) (hG i) (hH i).1 fun ξ => ?_
  simpa only [Real.norm_of_nonneg (realForm_nonneg (hG i) ξ), Real.norm_of_nonneg (realForm_nonneg (hH i) ξ)]
    using h (i, ξ) rfl

theorem exists_flatMetric {y : Fin d → F} (hy : ∀ j, y j ∈ R.ring) (r : R.domain ι) :
    ∃ G : Matrix (Fin d) (Fin d) ℂ, G.PosSemidef ∧ ‖G.det‖ = ‖value (C.jacobian y) r‖ ^ 2 ∧
      ∀ ξ, realForm G ξ ξ = ∑ j, ‖diff (value (y j)) r ξ‖ ^ 2 := by
  let J : Matrix (Fin d) (Fin d) R.ring := of fun i j => ⟨_, R.D_mem i _ (hy j)⟩
  have e : value (C.jacobian y) r = (J.map (eval r)).det :=
    (congrArg (value · r) (R.ring.val.map_det J)).symm.trans ((eval r).map_det J)
  refine ⟨(J.map (eval r))ᵀᴴ * 1 * (J.map (eval r))ᵀ, PosSemidef.one.conjTranspose_mul_mul_same _,
    by simp only [mul_one, det_mul, det_conjTranspose, det_transpose, norm_mul, norm_star, e, sq], fun ξ => ?_⟩
  simp only [diff_value r (hy _)]
  rw [← realForm_mulVec_right, ← realForm_mulVec_left, realForm_one]
  rfl

section specialisation
variable {q : R.domain ι → ComplexPoint ι W t} (hq : IsCentreMap q) (ht : IsLinearSystem W t)
  {x : ComplexPoint ι W t} (hz : ∀ f ∈ z.stalk W t, f ∈ x.ring ∧ (x f = 0 → z f = 0))
include hq ht hz

theorem IsCentreMap.isTheta_size (he : IsFree W t e) (hu : R.Inverts e) (hs : z.InChart e s) :
    size e =Θ[comap q (𝓝 x)] fun r => ‖value s r‖ := by
  refine ⟨?_, .of_norm_le fun r => by simpa using norm_le_size r he.1.finite hs.1⟩
  have h (f) (hf : f ∈ he.1.finite.toFinset) : value f =O[comap q (𝓝 x)] value s := by
    rw [Set.Finite.mem_toFinset] at hf
    simpa only [value_div_mul hu hf hs.1 (he.1.ne_zero hs.1), one_mul] using
      ((hq.tendsto_value (div_mem_ring hu hf hs.1) (hz _ (he.div_mem_stalk ht hs hf)).1).isBigO_one ℂ).mul
        (isBigO_refl (value s) _)
  refine .trans (.of_norm_le fun r => ?_) (IsBigO.fun_sum fun f hf => (h f hf).norm_norm)
  obtain ⟨f, hf, e⟩ := exists_size_eq r he.1.finite he.1.nonempty
  rw [e, norm_norm]
  exact Finset.single_le_sum (f := (‖value · r‖)) (fun _ _ => norm_nonneg _) (by simpa)

theorem IsCentreMap.isBigO_diff (hC : C'.IsEtaleAt W t z) (hy : ∀ j, C'.x j ∈ R.ring) (hR : f ∈ R.ring)
    (hf : f ∈ z.stalk W t) : (fun v => diff (value f) v.1 v.2) =O[comap Prod.fst (comap q (𝓝 x))]
      fun v => √(∑ j, ‖diff (value (C'.x j)) v.1 v.2‖ ^ 2) := by
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨b, hb, h₀, hD⟩ := hs.exists_denominator ht (Set.finite_range (C'.D · f))
    (Set.range_subset_iff.2 fun j => hC.D_mem j f hf)
  rw [Set.forall_mem_range] at hD
  have hle := hq.chart_le s hs.1
  have hl {a} (ha : a ∈ chart W t s) := (hq.tendsto_value (hle ha) (hz _ (hs.mem_stalk ha)).1).comp
    (tendsto_comap (f := (Prod.fst : _ × (Fin d → ℂ) → _)))
  have hx := mt (hz b (hs.mem_stalk hb)).2 h₀
  have e (r : R.domain ι) (i) :
      value b r * value (C.D i f) r = ∑ j, value (b * C'.D j f) r * value (C.D i (C'.x j)) r := by
    have : (⟨b, hle hb⟩ * ⟨_, R.D_mem i f hR⟩ : R.ring) = ∑ j, ⟨_, hle (hD j)⟩ * ⟨_, R.D_mem i _ (hy j)⟩ := by
      ext
      simp [C'.derivation_apply (C.D i) f, Finset.mul_sum, mul_assoc, mul_comm (C'.D _ f)]
    replace := congrArg (eval r) this
    simp only [map_mul, map_sum] at this
    exact this
  refine EventuallyEq.trans_isBigO (f₂ := fun v =>
    ∑ j, value (b * C'.D j f) v.1 / value b v.1 * diff (value (C'.x j)) v.1 v.2) ?_ (.fun_sum fun j hj => ?_)
  · filter_upwards [(hl hb).eventually_ne hx] with v (hv : value b v.1 ≠ 0)
    refine mul_left_cancel₀ hv ?_
    simp only [diff_value _ hR, diff_value _ (hy _), Finset.mul_sum, ← mul_assoc, e, Finset.sum_mul,
      mul_div_cancel₀ _ hv]
    exact Finset.sum_comm
  · refine ((((hl (hD j)).div (hl hb) hx).isBigO_one ℂ).mul (isBigO_refl _ _)).trans (.of_norm_le fun v => ?_)
    rw [one_mul]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖diff (value (C'.x j)) v.1 v.2‖ ^ 2)
      (fun _ _ => by positivity) hj)

end specialisation

variable {p : ℕ} [Fact p.Prime] {A B : PeriodMap p F}

theorem isTheta_det {P : Hecke.PeriodMap (ComplexPoint ι A.X A.t) A.genus}
    {Q : Hecke.PeriodMap (ComplexPoint ι B.X B.t) B.genus} (hP : IsAnalytification A P)
    (hQ : IsAnalytification B Q) (hx : ∀ i, C.x i ∈ B.X) (hAB : ∀ z : Point F, z.stalk A.X A.t ⊆ z.stalk B.X B.t)
    {π : ComplexPoint ι B.X B.t → ComplexPoint ι A.X A.t} (hπ : ∀ x, ComplexPoint.LiesOver x (π x))
    {q : R.domain ι → ComplexPoint ι B.X B.t} (hq : IsCentreMap q) (hq' : IsCentreMap (π ∘ q))
    (hw : R.Inverts (wronskians C B.t)) :
    (fun r => (size B.t r ^ (d + 1)) ^ 2 * ‖(periodMetric P (π ∘ q) r + periodMetric Q q r).det‖) =Θ[⊤]
      fun r => size (wronskians C B.t) r ^ 2 := by
  have ht := B.isLinearSystem
  have := ComplexPoint.compactSpace (ι := ι) ht
  refine isTheta_top_of_compactSpace q fun x => ?_
  obtain ⟨a, ha⟩ := (π x).exists_inChart
  obtain ⟨z, hz, hS⟩ := x.exists_point ht (A.isLinearSystem.finite.image (· / a)).toFinset <| by
    simpa using fun f hf => (hπ x _ (ha.2 (div_mem_chart A.isLinearSystem ha.1 hf))).1
  have hza : z.InChart A.t a := ⟨ha.1, fun f hf =>
    Point.mem_ring_of_mem_stalk (hS _ ((Set.Finite.mem_toFinset _).2 ⟨f, hf, rfl⟩)).1⟩
  obtain ⟨s, hs⟩ := ht.exists_inChart z
  obtain ⟨C', hC, hy⟩ := B.exists_isEtaleAt C hs
  have hR (j) : C'.x j ∈ R.ring := by simpa [ht.ne_zero hs.1] using div_mem_ring hq.inverts (hy j) hs.1
  choose G hG hd e using exists_flatMetric (ι := ι) hR
  have hl := (tendsto_comap (f := q) (x := 𝓝 x)).comp (tendsto_comap (f := (Prod.fst : _ × (Fin d → ℂ) → _)))
  have p₁ := posSemidef_periodMetric P (π ∘ q)
  have p₂ := posSemidef_periodMetric Q q
  have key : (fun r => (periodMetric P (π ∘ q) r + periodMetric Q q r).det) =Θ[comap q (𝓝 x)]
      fun r => (G r).det := by
    refine ⟨isBigO_det (fun r => (p₁ r).add (p₂ r)) hG ?_, isBigO_det hG (fun r => (p₁ r).add (p₂ r)) ?_⟩ <;>
      simp only [realForm_add, e]
    · exact ((hq'.periodMetric_isBigO hP
        (((ComplexPoint.continuous_of_liesOver A.isLinearSystem hπ).tendsto x).comp hl) ha
        fun f hf => hq.isBigO_diff ht hz hC hR (hq'.chart_le a ha.1 hf) (hAB z (hza.mem_stalk hf))).add
        (hq.periodMetric_isBigO hQ hl ⟨hs.1, fun f hf => (hz f (hs.mem_stalk hf)).1⟩ fun f hf =>
          hq.isBigO_diff ht hz hC hR (hq.chart_le s hs.1 hf) (hs.mem_stalk hf))).congr_right
        fun _ => Real.sq_sqrt (by positivity)
    · refine (IsBigO.fun_sum fun j _ => hq.isBigO_periodMetric hQ hl (hR j) (hz _ (hC.x_mem j)).1).trans
        (.of_norm_le fun v => ?_)
      rw [Real.norm_of_nonneg (realForm_nonneg (p₂ _) _)]
      exact le_add_of_nonneg_left (realForm_nonneg (p₁ _) _)
  have hW := inChart_wronskians ht hx hs hC hy
  refine ((((hq.isTheta_size ht hz ht.isFree hq.inverts hs).pow _).pow 2).mul key.norm_left.norm_right).trans
    (EventuallyEq.trans_isTheta (.of_forall fun r => ?_)
      ((hq.isTheta_size ht hz (isFree_wronskians B hx) hw hW).pow 2).symm)
  obtain ⟨h₁, h₂⟩ := hq.inverts s hs.1
  have hJ : C.jacobian C'.x ∈ R.ring := by
    simpa [ht.ne_zero hs.1] using mul_mem (pow_mem h₂ (d + 1)) (hw _ hW.1).1
  have hp : value (s ^ (d + 1)) r = value s r ^ (d + 1) := map_pow (eval r) ⟨s, h₁⟩ _
  simp only [hd, value_mul r (pow_mem h₁ _) hJ, hp, norm_mul, norm_pow, mul_pow]

end MainClauses.AnabelianReciprocity.Forms.Moduli.Ample
