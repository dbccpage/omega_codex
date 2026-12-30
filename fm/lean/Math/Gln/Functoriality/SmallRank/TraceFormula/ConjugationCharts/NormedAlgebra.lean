import Mathlib
section
open scoped Topology
open Filter Set Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
section alg
variable {K L A : Type} [Field K] [CommRing L] [Algebra K L] [Ring A] [Algebra K A]
structure Alg (j : L →ₐ[K] A) (y : L) (π : A →ₗ[K] L) : Prop where
  one : π 1 = 1
  lin : ∀ l x, π (j l * x) = l * π x
  ad : ∀ z, π (j y * z - z * j y) = 0
  ker : ∀ x, j y * x = x * j y → j (π x) = x
def ad (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] (g : A) : Module.End K A :=
  LinearMap.mulLeft K g - LinearMap.mulRight K g
def TT (j : L →ₐ[K] A) (y : L) (π : A →ₗ[K] L) : Module.End K A := j.toLinearMap ∘ₗ π + ad K (j y)
variable {j : L →ₐ[K] A} {y : L} {π : A →ₗ[K] L}
theorem TT_apply (x) : TT j y π x = j (π x) + (j y * x - x * j y) := rfl
theorem Alg.pj (h : Alg j y π) (l) : π (j l) = l := by simpa [h.one] using h.lin l 1
theorem Alg.inj (h : Alg j y π) : Function.Injective (TT j y π) := (injective_iff_map_eq_zero _).2 fun x e => by
  have e2 := congrArg π e
  rw [TT_apply, map_add, h.pj, h.ad, add_zero, map_zero] at e2
  rw [TT_apply, e2, map_zero, zero_add, sub_eq_zero] at e
  rw [← h.ker x e, e2, map_zero]
def Alg.ChartTangentEquiv [FiniteDimensional K A] (h : Alg j y π) : A ≃ₗ[K] A :=
  .ofBijective (TT j y π) ⟨h.inj, LinearMap.injective_iff_surjective.1 h.inj⟩
end alg
theorem small {c ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0 : ℝ), c * s < ε := by
  have : Tendsto (fun s : ℝ => c * s) (𝓝 0) (𝓝 (c * 0)) := (by fun_prop : Continuous fun s : ℝ => c * s).tendsto 0
  rw [mul_zero] at this
  exact nhdsWithin_le_nhds (this.eventually_lt_const hε)
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
theorem iso {E : Type} [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E] [IsUltrametricDist E] {Ψ : E → E}
    (h : HasStrictFDerivAt Ψ (ContinuousLinearEquiv.refl K E : E →L[K] E) 0) (h0 : Ψ 0 = 0) : ∃ ρ > 0,
    (∀ x x', ‖x‖ ≤ ρ → ‖x'‖ ≤ ρ → ‖Ψ x - Ψ x'‖ = ‖x - x'‖) ∧ ∀ z, ‖z‖ ≤ ρ → ∃ x, Ψ x = z ∧ ‖x‖ = ‖z‖ := by
  have h1 := h.isLittleO.def (c := 1 / 2) (by norm_num)
  rw [nhds_prod_eq] at h1
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 h1
  obtain ⟨ρ, hρ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hs ht)
  have i (x x') (hx : ‖x‖ ≤ ρ) (hx' : ‖x'‖ ≤ ρ) : ‖Ψ x - Ψ x'‖ = ‖x - x'‖ := by
    have := hst (mk_mem_prod (hb (by simpa using hx)).1 (hb (show x' ∈ _ by simpa using hx')).2)
    simp only [mem_ofPred_eq, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply] at this
    by_cases e : x = x'
    · simp [e]
    have p := norm_pos_iff.2 (sub_ne_zero.2 e)
    have lt : ‖Ψ x - Ψ x' - (x - x')‖ < ‖x - x'‖ := by linarith
    rw [← sub_add_cancel (Ψ x - Ψ x') (x - x'), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne, max_eq_right lt.le]
  have h2 : Ψ '' Metric.closedBall 0 ρ ∈ 𝓝 0 := by
    have := h.map_nhds_eq_of_equiv; rw [h0] at this
    rw [← this]; exact image_mem_map (Metric.closedBall_mem_nhds _ hρ)
  obtain ⟨ρ', hρ', hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h2
  refine ⟨min ρ ρ', lt_min hρ hρ', fun x x' a b => i x x' (a.trans (min_le_left _ _)) (b.trans (min_le_left _ _)),
    fun z hz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hb' (show z ∈ _ by simpa using hz.trans (min_le_right _ _))
  exact ⟨x, rfl, by simpa [h0] using (i x 0 (by simpa using hx) (by simpa using hρ.le)).symm⟩
theorem continuous_charpoly_coeff {ι : Type} [Fintype ι] [DecidableEq ι] (i : ℕ) : Continuous fun M : Matrix ι ι K => M.charpoly.coeff i := by
  have (M : Matrix ι ι K) : M.charpoly.coeff i = MvPolynomial.eval (fun p => M p.1 p.2) ((Matrix.charpoly.univ K ι).coeff i) :=
    (Matrix.charpoly.univ_coeff_eval₂Hom ι (RingHom.id K) (fun p => M p.1 p.2) i).symm
  simp only [this]
  exact (MvPolynomial.continuous_eval _).comp (by fun_prop)
variable {L A : Type} [NormedCommRing L] [NormedAlgebra K L] [FiniteDimensional K L]
theorem uniq {y : L} (h : (Algebra.lmul K L y).charpoly.Separable) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ l l' : L, ‖l - y‖ ≤ s →
    ‖l' - y‖ ≤ s → (∀ p : K[X], aeval l p = 0 → aeval l' p = 0) → l = l' := by
  have := FiniteDimensional.complete K L
  let b := Module.finBasis K L
  let N := Module.finrank K L + 1
  let χ : L → K[X] := fun l => (Algebra.lmul K L l).charpoly
  have hd (l) : (χ l).natDegree < N := by simp [χ, N, LinearMap.charpoly_natDegree]
  have h0 (l) : aeval l (χ l) = 0 := Algebra.lmul_injective (R := K) (by
    rw [← aeval_algHom_apply, map_zero]; exact LinearMap.aeval_self_charpoly _)
  have hc (i) : Continuous fun l => (χ l).coeff i := by
    have e (l : L) : χ l = (Algebra.leftMulMatrix b l).charpoly := (LinearMap.charpoly_toMatrix _ b).symm
    simp only [e]
    exact (continuous_charpoly_coeff i).comp (Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional
  let Δ : L × L → L := fun p => ∑ i ∈ Finset.range N, (χ p.1).coeff i • ∑ a ∈ Finset.range i, p.1 ^ a * p.2 ^ (i - 1 - a)
  have cΔ : Continuous Δ := continuous_finset_sum _ fun i _ => ((hc i).comp continuous_fst).smul (by fun_prop)
  have u : IsUnit (Δ (y, y)) := by
    have : Δ (y, y) = aeval y (derivative (χ y)) := by
      conv_rhs => rw [(χ y).as_sum_range' N (hd y)]
      simp only [Δ, geom_sum₂_self, map_sum, derivative_monomial, aeval_monomial, Algebra.smul_def, map_mul,
        map_natCast, mul_assoc]
    obtain ⟨a, c, e⟩ := h
    have e2 := congrArg (aeval y) e
    rw [map_add, map_mul, h0, mul_zero, zero_add, map_mul, map_one] at e2
    rw [this]; exact IsUnit.of_mul_eq_one_right _ e2
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (cΔ.continuousAt (Units.isOpen.mem_nhds u))
  filter_upwards [small (c := 1) hε] with s hs l l' a a' e
  have u' : IsUnit (Δ (l, l')) := hb (show (l, l') ∈ _ by
    rw [← closedBall_prod_same]; constructor <;> rw [mem_closedBall_iff_norm] <;> linarith)
  refine sub_eq_zero.1 (u'.mul_right_eq_zero.1 ?_)
  have := h0 l
  rw [← e _ this, aeval_eq_sum_range' (hd l), aeval_eq_sum_range' (hd l), ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
  rw [Finset.sum_mul]; simpa only [Δ, smul_mul_assoc, geom_sum₂_mul, smul_sub] using this
variable [NormedRing A] [NormedAlgebra K A] [IsUltrametricDist A] [FiniteDimensional K A]
  {j : L →ₐ[K] A} {y : L} {π : A →ₗ[K] L} {C : ℝ}
def Nrm (j : L →ₐ[K] A) (π : A →ₗ[K] L) (C : ℝ) : Prop := 0 < C ∧ ∀ x, ‖x‖ = max (C * ‖π x‖) ‖x - j (π x)‖
theorem Nrm.nj (h : Alg j y π) (hn : Nrm j π C) (l) : ‖j l‖ = C * ‖l‖ := by
  rw [hn.2, h.pj, sub_self, norm_zero, max_eq_left (mul_nonneg hn.1.le (norm_nonneg _))]
theorem usub (a b : A) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
theorem eventually_centraliser_eq_range (h : Alg j y π) (hn : Nrm j π C) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ l, ‖l - y‖ ≤ s → ∀ x, j l * x = x * j l →
    j (π x) = x := by
  let S := h.ChartTangentEquiv.symm.toLinearMap.toContinuousLinearMap
  filter_upwards [small (c := ‖S‖ * C) one_pos] with s hs l hl x hx
  set w := x - j (π x) with hw
  have e1 : TT j y π w = w * j (l - y) - j (l - y) * w := by
    have : j l * w = w * j l := by rw [hw, mul_sub, sub_mul, hx, ← map_mul, ← map_mul, mul_comm l]
    have pw : π w = 0 := by rw [hw, map_sub, h.pj, sub_self]
    clear_value w
    rw [TT_apply, pw, map_zero, zero_add, map_sub, mul_sub, sub_mul, this]; abel
  have e2 : ‖TT j y π w‖ ≤ C * s * ‖w‖ := by
    have : ‖j (l - y)‖ ≤ C * s := by rw [hn.nj h]; exact mul_le_mul_of_nonneg_left hl hn.1.le
    rw [e1]
    refine (usub _ _).trans (max_le ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_))
    · rw [mul_comm]; gcongr
    · gcongr
  have e3 : ‖w‖ ≤ ‖S‖ * (C * s * ‖w‖) := by
    have := S.le_opNorm (TT j y π w)
    rw [show S (TT j y π w) = w from h.ChartTangentEquiv.symm_apply_apply w] at this
    exact this.trans (by gcongr)
  have : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm
def ChartNeighbourhood (h : Alg j y π) (ρ : ℝ) : Set Aˣ := {g | ‖h.ChartTangentEquiv.symm (g.val - j y)‖ ≤ ρ}
def TransversalBall (π : A →ₗ[K] L) (ρ : ℝ) : Set Aˣ := {v | ‖v.val - 1‖ ≤ ρ ∧ π v.val = 1}
theorem chart (h : Alg j y π) (hn : Nrm j π C) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
    (∃ ψ : Aˣ → Aˣ, ContinuousOn ψ (ChartNeighbourhood h (C * s)) ∧ ∀ g ∈ ChartNeighbourhood h (C * s), ψ g ∈ TransversalBall π (C * s) ∧
      ∃ l, ‖l - y‖ ≤ s ∧ (ψ g * g * (ψ g)⁻¹).val = j l) ∧
    ∀ v ∈ TransversalBall π (C * s), ∀ (g : Aˣ) l, ‖l - y‖ ≤ s → g.val = j l → v⁻¹ * g * v ∈ ChartNeighbourhood h (C * s) := by
  classical
  have := FiniteDimensional.complete K A
  let P : A →L[K] A := (j.toLinearMap ∘ₗ π).toContinuousLinearMap
  let Q : A →L[K] A := 1 - P
  let S := h.ChartTangentEquiv.symm.toLinearMap.toContinuousLinearMap
  have eQ (x) : Q x = x - j (π x) := rfl
  have eP (x) : P x = j (π x) := rfl
  let Φ : A → A := fun x => Ring.inverse (1 + Q x) * (j y + P x) * (1 + Q x)
  have d1 : HasStrictFDerivAt (fun x => 1 + Q x) Q 0 := Q.hasStrictFDerivAt.const_add 1
  have d2 : HasStrictFDerivAt (fun x => j y + P x) P 0 := P.hasStrictFDerivAt.const_add _
  have d3 := HasStrictFDerivAt.comp (0 : A) (g := Ring.inverse) (f := fun x => 1 + Q x)
    (by simpa using hasStrictFDerivAt_ringInverse (𝕜 := K) (1 : Aˣ)) d1
  have d4 := S.hasStrictFDerivAt.comp 0 (((d3.mul' d2).mul' d1).sub_const (j y))
  obtain ⟨ρ, hρ, i1, i2⟩ := iso (K := K) (Ψ := fun x => S (Φ x - j y)) (by
    refine d4.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    show S _ = x
    refine (congrArg S ?_).trans (h.ChartTangentEquiv.symm_apply_apply x)
    show _ = TT j y π x
    simp only [TT_apply, eQ, eP, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply]
    simp [TT_apply, eQ, eP]
    rw [mul_sub, sub_mul, ← map_mul, ← map_mul, mul_comm y]; abel) (by simp [Φ])
  filter_upwards [small (c := C) hρ, small (c := C) one_pos] with s s1 s2
  have nQ (x) : ‖Q x‖ ≤ ‖x‖ := (le_max_right _ _).trans_eq (hn.2 x).symm
  have nP (x) : C * ‖π x‖ ≤ ‖x‖ := (le_max_left _ _).trans_eq (hn.2 x).symm
  constructor
  · choose! ξ e1 e2 using i2
    let X : Aˣ → A := fun g => ξ (S (g.val - j y))
    have hX (g) (hg : g ∈ ChartNeighbourhood h (C * s)) : ‖X g‖ ≤ C * s := (e2 _ (le_trans hg s1.le)).trans_le hg
    have hΦ (g) (hg : g ∈ ChartNeighbourhood h (C * s)) : Φ (X g) = g.val :=
      sub_left_injective (h.ChartTangentEquiv.symm.injective (e1 _ (le_trans hg s1.le)))
    have hu (g) (hg : g ∈ ChartNeighbourhood h (C * s)) : IsUnit (1 + Q (X g)) := by
      convert (Units.oneSub (-Q (X g)) (by rw [norm_neg]; exact ((nQ _).trans (hX g hg)).trans_lt s2)).isUnit using 1
      simp
    let ψ : Aˣ → Aˣ := fun g => if u : IsUnit (1 + Q (X g)) then u.unit else 1
    have hψ (g) (hg : g ∈ ChartNeighbourhood h (C * s)) : (ψ g).val = 1 + Q (X g) := by simp [ψ, hu g hg]
    refine ⟨ψ, ?_, fun g hg => ⟨⟨?_, ?_⟩, y + π (X g), ?_, ?_⟩⟩
    · rw [Units.isOpenEmbedding_val.isEmbedding.continuousOn_iff]
      refine ContinuousOn.congr (f := fun g => 1 + Q (X g)) (continuousOn_const.add (Q.continuous.comp_continuousOn
        fun g hg => ?_)) hψ
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have : ContinuousWithinAt (fun g' : Aˣ => ‖S (g'.val - j y) - S (g.val - j y)‖) (ChartNeighbourhood h (C * s)) g :=
        Continuous.continuousWithinAt (by fun_prop)
      rw [ContinuousWithinAt, sub_self, norm_zero] at this
      refine this.congr' (eventually_nhdsWithin_of_forall fun g' hg' => ?_)
      have := i1 _ _ ((hX _ hg').trans s1.le) ((hX _ hg).trans s1.le)
      rw [hΦ _ hg, hΦ _ hg'] at this
      exact this
    · rw [hψ g hg, add_sub_cancel_left]; exact (nQ _).trans (hX g hg)
    · rw [hψ g hg, eQ, map_add, map_sub, h.pj, h.one, sub_self, add_zero]
    · rw [add_sub_cancel_left]; exact le_of_mul_le_mul_left ((nP _).trans (hX g hg)) hn.1
    · rw [Units.val_mul, Units.val_mul, ← hΦ g hg]
      simp only [Φ, ← hψ g hg, Ring.inverse_unit, eP]
      simp [← mul_assoc]
  · intro v hv g l hl e
    let x := j (l - y) + (v.val - 1)
    have a1 : π x = l - y := by rw [map_add, h.pj, map_sub, hv.2, h.one, sub_self, add_zero]
    have a2 : Q x = v.val - 1 := by rw [eQ, a1, add_sub_cancel_left]
    have a3 : ‖x‖ ≤ C * s := by
      rw [hn.2, ← eQ, a2, a1]; exact max_le (mul_le_mul_of_nonneg_left hl hn.1.le) hv.1
    have := i1 x 0 (a3.trans s1.le) (by simpa using hρ.le)
    have a4 : Φ x = (v⁻¹ * g * v).val := by simp [Φ, a2, eP, a1, e]
    simp only [a4] at this
    simp only [Φ, map_zero, add_zero, Ring.inverse_one, one_mul, mul_one, sub_self, sub_zero] at this
    exact this.trans_le a3
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
section sub
variable {B : Type} [Ring B]
def IsUltrametricRingNorm (r : RingNorm B) : Prop := ∀ x y, r (x + y) ≤ max (r x) (r y)
theorem sub_mem {r : RingNorm B} (hr : IsUltrametricRingNorm r) {s : ℝ} (hs : s < 1) {a b : B} (ha : r (a - 1) ≤ s) (hb : r (b - 1) ≤ s) :
    r (a * b - 1) ≤ s := by
  have e : a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) := by noncomm_ring
  have h0 : 0 ≤ s := (apply_nonneg r _).trans ha
  rw [e]
  refine (hr _ _).trans (max_le ((map_mul_le_mul r _ _).trans ?_) ((hr _ _).trans (max_le ha hb)))
  nlinarith [apply_nonneg r (a - 1), apply_nonneg r (b - 1)]
theorem inv_mem {r : RingNorm B} (hr : IsUltrametricRingNorm r) {s : ℝ} (hs : s < 1) {a c : B} (hac : a * c = 1) (ha : r (a - 1) ≤ s) :
    r (c - 1) ≤ s := by
  have e : c - 1 = -(a - 1) + (-(a - 1)) * (c - 1) := by
    rw [← sub_eq_zero]; noncomm_ring; rw [hac]; simp
  by_contra hlt
  push Not at hlt
  have h1 : r (c - 1) ≤ max (r (a - 1)) (r (a - 1) * r (c - 1)) := by
    conv_lhs => rw [e]
    refine (hr _ _).trans (max_le_max (by rw [map_neg_eq_map]) ((map_mul_le_mul r _ _).trans (by rw [map_neg_eq_map])))
  rcases le_max_iff.1 h1 with h | h
  · linarith
  · nlinarith [apply_nonneg r (a - 1)]
open scoped Classical in
def RingNormUnitBall (r : RingNorm B) (s : ℝ) : Subgroup Bˣ :=
  if h : 0 ≤ s ∧ s < 1 ∧ IsUltrametricRingNorm r then
    { carrier := {a | r (a.val - 1) ≤ s}
      mul_mem' := fun ha hb => by simpa using sub_mem h.2.2 h.2.1 ha hb
      one_mem' := by simp [h.1]
      inv_mem' := fun {a} ha => inv_mem h.2.2 h.2.1 a.mul_inv ha }
  else ⊤
theorem mem_ringNormUnitBall {r : RingNorm B} (hr : IsUltrametricRingNorm r) {s : ℝ} (h0 : 0 ≤ s) (hs : s < 1) (a : Bˣ) :
    a ∈ RingNormUnitBall r s ↔ r (a.val - 1) ≤ s := by
  rw [RingNormUnitBall, dif_pos ⟨h0, hs, hr⟩]; rfl
end sub
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {B E : Type} [Ring B] [Algebra K B] [FiniteDimensional K B]
  [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
theorem ex_rn (f : B →ₗ[K] E) (hf : Function.Injective f) : ∃ (r : RingNorm B) (C : ℝ), 0 < C ∧ IsUltrametricRingNorm r ∧ ∀ x, r x = C * ‖f x‖ := by
  letI : NormedAddCommGroup B := NormedAddCommGroup.induced B E f hf
  letI : NormedSpace K B := NormedSpace.induced K B E f
  let Φ : B →L[K] B →L[K] B := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mul K B)
  have hΦ (x y : B) : ‖f (x * y)‖ ≤ ‖Φ‖ * ‖f x‖ * ‖f y‖ := (Φ x).le_of_opNorm_le (Φ.le_opNorm x) y
  set C := max ‖Φ‖ 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨{ toFun := fun x => C * ‖f x‖, map_zero' := by simp, add_le' := fun x y => by
              rw [map_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hC.le
            neg' := fun x => by simp, mul_le' := fun x y => by
              have h2 : ‖Φ‖ ≤ C := le_max_left _ _
              calc C * ‖f (x * y)‖ ≤ C * (‖Φ‖ * ‖f x‖ * ‖f y‖) := mul_le_mul_of_nonneg_left (hΦ x y) hC.le
                _ ≤ C * (C * ‖f x‖ * ‖f y‖) := by gcongr
                _ = _ := by ring
            eq_zero_of_map_eq_zero' := fun x hx => hf (by
              rw [map_zero]; exact norm_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left hC.ne')) },
    C, hC, fun x y => ?_, fun x => rfl⟩
  show C * ‖f (x + y)‖ ≤ max (C * ‖f x‖) (C * ‖f y‖)
  rw [map_add, ← mul_max_of_nonneg _ _ hC.le]
  exact mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) hC.le
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped Topology ENNReal NNReal
open MeasureTheory Filter Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {A : Type} [NormedRing A] [NormedAlgebra K A]
  [FiniteDimensional K A] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
def lN (K : Type) [NontriviallyNormedField K] {A : Type} [NormedRing A] [NormedAlgebra K A] [MeasurableSpace A]
    (m0 : Measure A) : Measure A := m0.withDensity fun x => ENNReal.ofReal ‖Algebra.norm K x‖⁻¹
def mu0 (K : Type) [NontriviallyNormedField K] {A : Type} [NormedRing A] [NormedAlgebra K A] [MeasurableSpace A]
    [MeasurableSpace Aˣ] (m0 : Measure A) : Measure Aˣ := (lN K m0).comap Units.val
theorem measurableEmbedding_units_val [CompleteSpace A] : MeasurableEmbedding (Units.val : Aˣ → A) :=
  Units.isOpenEmbedding_val.measurableEmbedding
theorem cN : Continuous fun x : A => Algebra.norm K x := by
  let b := Module.finBasis K A
  have : (fun x : A => Algebra.norm K x) = fun x => (Algebra.leftMulMatrix b x).det :=
    funext fun x => Algebra.norm_eq_matrix_det b x
  rw [this]
  exact ((Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional).matrix_det
theorem unitsMeasure_apply (m0 : Measure A) (S : Set Aˣ) : mu0 K m0 S = lN K m0 (Units.val '' S) := by
  have := FiniteDimensional.complete K A
  exact measurableEmbedding_units_val.comap_apply _ _
theorem lN_eq_of_norm_const (m0 : Measure A) {E : Set A} (hE : MeasurableSet E) {q : ℝ} (h : ∀ x ∈ E, ‖Algebra.norm K x‖ = q) :
    lN K m0 E = ENNReal.ofReal q⁻¹ * m0 E := by
  rw [lN, withDensity_apply _ hE, setLIntegral_congr_fun hE (g := fun _ => ENNReal.ofReal q⁻¹) fun x hx => by rw [h x hx],
    setLIntegral_const, mul_comm]
theorem lN_eq_zero_of_null (m0 : Measure A) {E : Set A} (h : m0 E = 0) : lN K m0 E = 0 :=
  withDensity_absolutelyContinuous _ _ h
theorem lN_preimage_mul_left (m0 : Measure A) [m0.IsAddHaarMeasure]
    (hc : ∀ T : A ≃ₗ[K] A, m0.map T = ENNReal.ofReal ‖LinearMap.det (T : A →ₗ[K] A)‖⁻¹ • m0) (h : Aˣ) {E : Set A}
    (hE : MeasurableSet E) : lN K m0 ((h.val * ·) ⁻¹' E) = lN K m0 E := by
  let T : A ≃ₗ[K] A := (LinearEquiv.ofBijective (Algebra.lmul K A h.val)
    ⟨fun a b e => by simpa using congrArg (h⁻¹.val * ·) e, fun b => ⟨h⁻¹.val * b, by simp⟩⟩)
  have eT (x) : T x = h.val * x := rfl
  have dT : LinearMap.det (T : A →ₗ[K] A) = Algebra.norm K h.val := (Algebra.norm_apply _ _).symm
  have cT : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have nh : ‖Algebra.norm K h.val‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact (h.isUnit.map (Algebra.norm K)).ne_zero
  have md : Measurable fun x : A => ENNReal.ofReal ‖Algebra.norm K x‖⁻¹ := by
    exact (cN (K := K) (A := A)).norm.measurable.inv.ennreal_ofReal
  rw [lN, withDensity_apply _ (hE.preimage (by fun_prop)), withDensity_apply _ hE, ← lintegral_indicator hE,
    ← lintegral_indicator (hE.preimage (by fun_prop))]
  have e1 := hc T
  have : ∫⁻ x, E.indicator (fun x => ENNReal.ofReal ‖Algebra.norm K x‖⁻¹) x ∂m0.map T =
      ENNReal.ofReal ‖Algebra.norm K h.val‖⁻¹ * ∫⁻ x, E.indicator (fun x => ENNReal.ofReal ‖Algebra.norm K x‖⁻¹) x ∂m0 := by
    rw [e1, lintegral_smul_measure, dT]; rfl
  rw [lintegral_map (md.indicator hE) cT.measurable] at this
  have e2 (x) : E.indicator (fun x => ENNReal.ofReal ‖Algebra.norm K x‖⁻¹) (T x) = ENNReal.ofReal ‖Algebra.norm K h.val‖⁻¹ *
      ((h.val * ·) ⁻¹' E).indicator (fun x => ENNReal.ofReal ‖Algebra.norm K x‖⁻¹) x := by
    by_cases hx : h.val * x ∈ E
    · rw [indicator_of_mem (by rwa [eT]), indicator_of_mem (by exact hx), eT, map_mul, norm_mul, mul_inv,
        ENNReal.ofReal_mul (inv_nonneg.2 (norm_nonneg _))]
    · rw [indicator_of_notMem (by rwa [eT]), indicator_of_notMem (by exact hx), mul_zero]
  simp only [e2] at this
  rw [lintegral_const_mul _ ((md.indicator (hE.preimage (by fun_prop))))] at this
  refine (ENNReal.mul_right_inj ?_ ENNReal.ofReal_ne_top).1 this
  simpa using (norm_nonneg _).lt_of_ne' nh
theorem unitsMeasure_isHaarMeasure [IsUltrametricDist K] (m0 : Measure A) [m0.IsAddHaarMeasure] [ProperSpace A] [IsUltrametricDist A]
    (hc : ∀ T : A ≃ₗ[K] A, m0.map T = ENNReal.ofReal ‖LinearMap.det (T : A →ₗ[K] A)‖⁻¹ • m0) :
    (mu0 K m0).IsHaarMeasure := by
  have : (mu0 K m0).IsMulLeftInvariant := ⟨fun h => Measure.ext fun S hS => by
    have := FiniteDimensional.complete K A
    rw [Measure.map_apply (by fun_prop) hS, unitsMeasure_apply, unitsMeasure_apply, ← lN_preimage_mul_left m0 hc h (measurableEmbedding_units_val.measurableSet_image' hS)]
    congr 1; ext x; constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨h * g, hg, rfl⟩
    · rintro ⟨g, hg, e⟩; exact ⟨h⁻¹ * g, by simpa using hg, by rw [Units.val_mul, e]; simp⟩⟩
  have := FiniteDimensional.complete K A
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((cN (K := K) (A := A)).continuousAt (x := 1)
    |>.preimage_mem_nhds (Metric.ball_mem_nhds (Algebra.norm K (1 : A)) one_pos))
  set ρ := min ε (1 / 2)
  have hρ : 0 < ρ := lt_min hε (by norm_num)
  have hu (x : A) (hx : ‖x - 1‖ ≤ ρ) : IsUnit x := by
    have := (Units.oneSub (1 - x) (by rw [norm_sub_rev]; linarith [min_le_right ε (1 / 2 : ℝ)])).isUnit
    simpa using this
  set Q : Set Aˣ := {g | ‖g.val - 1‖ ≤ ρ}
  have eQ : Units.val '' Q = Metric.closedBall 1 ρ := by
    ext x; constructor
    · rintro ⟨g, hg, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm]; exact hg
    · intro hx; rw [Metric.mem_closedBall, dist_eq_norm] at hx; exact ⟨(hu x hx).unit, hx, rfl⟩
  have n1 (x) (hx : x ∈ Metric.closedBall (1 : A) ρ) : ‖Algebra.norm K x‖ = 1 := by
    have h1 := hb (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
    simp only [mem_preimage, Metric.mem_ball, map_one, dist_eq_norm] at h1
    rw [← sub_add_cancel (Algebra.norm K x) 1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm] <;> simp <;> linarith
  have mQ : mu0 K m0 Q = m0 (Metric.closedBall 1 ρ) := by
    rw [unitsMeasure_apply, eQ, lN_eq_of_norm_const m0 Metric.isClosed_closedBall.measurableSet n1]; simp
  have cQ : IsCompact Q := by
    exact Units.isOpenEmbedding_val.isEmbedding.isCompact_iff.2 (eQ ▸ isCompact_closedBall _ _)
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Q cQ ⟨1, mem_interior_iff_mem_nhds.2 ?_⟩ ?_ ?_
  · exact Filter.mem_of_superset (((IsUltrametricDist.isOpen_closedBall (1 : A) hρ.ne').preimage Units.continuous_val).mem_nhds
      (x := (1 : Aˣ)) (by simpa using hρ.le)) fun g hg => by simpa [Q, dist_eq_norm] using hg
  · rw [mQ]; exact (Metric.measure_closedBall_pos _ _ hρ).ne'
  · rw [mQ]; exact measure_closedBall_lt_top.ne
end SimpleTraceFormula.ConjugationCharts
end
end
