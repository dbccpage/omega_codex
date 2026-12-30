import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.GaussianBallPoint
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.PatchDivisor

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.𝔸 Set
open Grand.Limit hiding Tame
open Matrix hiding vec
open scoped SchwartzMap

variable {n k M : ℕ} {K : Complexify n k} {c : Chain n} {b : BlurredBall n n} {x : Point k} {φ : Vec k → ℝ}

namespace Complexify

variable (K)

def euc : Euc (Fin n) ≃L[ℝ] Vec k := ((WithLp.linearEquiv 2 ℝ _).trans K.e).toContinuousLinearEquiv

def schwartz (h : Bump φ) : 𝓢(Euc (Fin n), ℝ) :=
  HasCompactSupport.toSchwartzMap (f := φ ∘ K.euc) (h.compact.comp_homeomorph K.euc.toHomeomorph) (h.smooth.comp K.euc.contDiff)

theorem schwartz_apply (h : Bump φ) (v) : K.schwartz h v = φ (K.e v) := rfl

theorem integral_schwartz (h : Bump φ) (z : ∫ v, φ v = 0) : ∫ v, K.schwartz h v = 0 := by
  refine (K.euc.toHomeomorph.measurableEmbedding.integral_map (μ := volume) φ).symm.trans ?_
  rw [ContinuousLinearEquiv.coe_toHomeomorph, Measure.isAddLeftInvariant_eq_smul (volume.map K.euc) volume]
  simp [z]

theorem size_schwartz {X : Type} {φ : X → Vec k → ℝ} (h : Bumps φ) (l : ℕ) :
    ∃ C, ∀ x, Schwartz.size l (K.schwartz (h.bump x)) ≤ C := by
  obtain ⟨R, hR⟩ := h.radius
  choose C hC using h.deriv
  let A := K.euc.toContinuousLinearMap
  obtain ⟨B, pB, hB⟩ := ((Filter.eventually_ge_atTop 0).and ((Finset.Iic l).eventually_all.2 fun j _ =>
    Filter.eventually_ge_atTop ((1 + ‖K.euc.symm.toContinuousLinearMap‖ * R) ^ l * (C j * ‖A‖ ^ j)))).exists
  refine ⟨B, fun x => Schwartz.size_le_iff.2 fun j hj u => ?_⟩
  have le : ‖iteratedFDeriv ℝ j (K.schwartz (h.bump x)) u‖ ≤ ‖iteratedFDeriv ℝ j (φ x) (A u)‖ * ‖A‖ ^ j := by
    rw [show ⇑(K.schwartz (h.bump x)) = φ x ∘ A from rfl, A.iteratedFDeriv_comp_right (h.bump x).smooth _ (mod_cast le_top)]
    simpa using (iteratedFDeriv ℝ j (φ x) (A u)).norm_compContinuousLinearMap_le fun _ => A
  grw [le]
  by_cases z : iteratedFDeriv ℝ j (φ x) (A u) = 0
  · simpa [z]
  have : ‖A u‖ ≤ R := closure_minimal (t := {v | ‖v‖ ≤ R}) (hR x) (isClosed_le continuous_norm continuous_const)
    (support_iteratedFDeriv_subset j z)
  have l : ‖u‖ ≤ ‖K.euc.symm.toContinuousLinearMap‖ * R := by
    simpa [A] using K.euc.symm.toContinuousLinearMap.le_opNorm_of_le this
  have := (norm_nonneg _).trans l
  refine le_trans ?_ (hB j (by simpa))
  gcongr
  exact hC ..

end Complexify

namespace Represents

variable (h : Represents K b.toBallForms x) (hb : c.IsSmoothedChain b)
include h hb

theorem mass_eq (hφ : Bump φ) (hM : M ≠ 0) (t : Fin n → ℤ) (r : ℝ) :
    c.mass 1 r (Test.cell (K.schwartz hφ) (b.fin fun i => t i) M) = cellBall M (K.f t) φ x (r / c.z) := by
  have M0 : (M : ℚ) ≠ 0 := by simpa
  have mem (s : Fin n → ℚ) : b.fin s - b.fin (fun i => t i) ∈ lattice (Fin n) M ↔
      ∃ m : Fin n → ℤ, (fun i => ((t + M • m) i : ℚ)) = s := by
    rw [← map_sub, b.fin_mem_lattice]
    exact exists_congr fun m => by simp [funext_iff, eq_sub_iff_add_eq', eq_comm]
  have inj : Function.Injective fun (m : Fin n → ℤ) i => ((t + M • m) i : ℚ) := fun m m' e => by
    simpa [funext_iff, hM] using e
  rw [c.mass_apply, hb.measure_eq, ← ((b.flow _).hasSum_integral _).tsum_eq, ← inj.tsum_eq, cellBall, ← K.f.toEquiv.tsum_eq]
  · refine tsum_congr fun m => ?_
    have := (mem _).2 ⟨m, rfl⟩
    rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_nsmul, ← map_add]
    generalize t + M • m = s at this
    simp only [BallForms.m, Rat.cast_intCast, Chain.SmoothedBallAction.quad_flow, h.quad, K.comm, atomTerm, alphaAt]
    congr 1
    refine .trans ?_ (((h.flow (r / c.z)).integral_blur (F := fun v => φ (address x (K.f s) + v))
      (hφ.smooth.continuous.comp (by fun_prop))).trans (by simp only [Infinity.blur, rescale, Complex.coe_smul]))
    congr with v
    rw [Test.cell_apply _ _ M0, ite_eq_left (by exact this), K.schwartz_apply, address, ← K.comm, ← h.pos, ← map_add]; rfl
  · refine fun s ne => (mem s).1 (by_contra fun no => ne (mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => ?_))))
    exact (Test.cell_apply _ _ M0 _).trans (ite_eq_right no)

theorem green_eq (hφ : Bump φ) (zero : ∫ v, φ v = 0) (hM : M ≠ 0) (t : Fin n → ℤ) :
    Integrable (cellIntegrand M (K.f t) φ x) ∧
      c.G (Test.cell (K.schwartz hφ) (b.fin fun i => t i) M) = c.z * cellGreen M (K.f t) φ x := by
  classical
  have M0 : (M : ℚ) ≠ 0 := by simpa
  have z := hb.z_pos
  obtain ⟨i, e⟩ := Entry.hasTotal_mass c 1 (φ := Test.cell (K.schwartz hφ) (b.fin fun i => t i) M)
    (by rw [Test.integral_cell _ _ M0, K.integral_schwartz hφ zero, smul_zero])
  have at0 : Test.cell (K.schwartz hφ) (b.fin fun i => t i) M 0 = if ∃ s : Atom k, K.f t + M • s = 0 then φ 0 else 0 := by
    rw [Test.cell_apply _ _ M0]
    refine if_congr ?_ (by simp [K.schwartz_apply]) rfl
    rw [map_zero, zero_sub, ← map_neg, b.fin_mem_lattice, K.f.surjective.exists]
    refine exists_congr fun m => ?_
    rw [← map_nsmul, ← map_add, K.f.map_eq_zero_iff, neg_eq_iff_add_eq_zero, funext_iff, funext_iff]
    exact forall_congr' fun i => by rw [← Int.cast_inj (α := ℚ)]; simp
  have (r : ℝ) : c.mass 1 r (Test.cell (K.schwartz hφ) (b.fin fun i => t i) M) -
      Test.cell (K.schwartz hφ) (b.fin fun i => t i) M 0 * (Iic 0).indicator 1 r = cellIntegrand M (K.f t) φ x (r / c.z) := by
    rw [h.mass_eq hb hφ hM, at0, cellIntegrand]
    by_cases l : r ≤ 0 <;> simp [l, div_le_iff₀ z]
  simp only [this, hb.tailPart_eq_zero, LinearMap.zero_apply, sub_zero] at i e
  exact ⟨(integrable_comp_div_iff _ z.ne').1 i, by rw [← e, Measure.integral_comp_div, abs_of_pos z]; rfl⟩

theorem tame : Tame x where
  p_ne e := hb.q'_ne_zero (BallForms.eq_of_form_eq b.q'_nonneg.1 isHermitian_zero fun t => by simp [h.blur, e])
  alpha_ne t ne e := by
    obtain ⟨t, rfl⟩ := K.f.surjective t
    have := hb.quad_pos (t := fun i => t i) (by simpa [funext_iff] using K.f.map_ne_zero_iff.1 ne)
    rw [alphaAt] at e
    simp [h.quad, K.comm, e] at this
  integrable _ hM t _ hφ z := K.f.apply_symm_apply t ▸ (h.green_eq hb hφ z hM _).1

theorem mirror_z (ne : detAt x ≠ 0) : c.mirror.z = c.z / (‖detAt x‖ ^ 2 * (1 + ‖yAt x‖ ^ 2)) := by
  rw [hb.mirror_z, h.det_block ne, sqrt_sq (by positivity)]

end Represents

def OnLeaf (K : Complexify n k) (c : Chain n) (M : ℕ) (y : Fin n → Fin n → 𝔸f) (x : Point k) : Prop :=
  ∃ b : BlurredBall n n, c.IsSmoothedChain b ∧ Represents K b.toBallForms x ∧ HasCells b M y

variable {P : Type} [Divisors P] {c : P → Chain n} (hc : HasUnits c) [NeZero M] {y : Fin n → Fin n → 𝔸f}
  (hy : ∀ i, y i ∈ lattice (Fin n) 1)
include hc hy

theorem HasUnits.leafUnits (K : Complexify n k) {X : Type} {U : X → Point k → ℝ} (h : LeafUnits M U) :
    ∃ V : X → P → ℝ, IsFamily V ∧ ∀ p x, OnLeaf K (c p) M y x → ∀ a, V a p = (c p).z * U a x := by
  induction h with
  | const h =>
    obtain ⟨u, hu, e⟩ := hc.exists_z
    refine ⟨_, .of_unit hu h.choose_spec, fun p x ⟨b, hb, _⟩ a => ?_⟩
    have := hb.z_pos
    rw [e] at this ⊢
    rw [max_eq_left (le_of_lt (by simpa using this)), mul_comm]
  | cell t h =>
    obtain ⟨t, rfl⟩ := K.f.surjective t
    refine ⟨_, hc.cells _ (K.size_schwartz h) M 1 (fun _ => ∑ i, t i • y i) fun _ =>
      sum_mem fun i _ => zsmul_mem (by simpa using hy i) _, fun p x ⟨b, hb, r, cells⟩ a => ?_⟩
    rw [← (r.green_eq hb (h.bump a) (h.integral a) (NeZero.ne M) t).2]
    have m : b.fin (fun i => t i) - ∑ i, t i • y i ∈ lattice (Fin n) M := by
      rw [show (fun i => (t i : ℚ)) = ∑ i, t i • Pi.single i 1 by ext; simp [Pi.single_apply], map_sum, ← Finset.sum_sub_distrib]
      exact sum_mem fun i _ => by rw [map_zsmul, ← smul_sub]; exact zsmul_mem (cells i) _
    congr 1; ext u
    classical
    simp only [Test.cell_apply _ _ (NeZero.ne (M : ℚ))]
    exact if_congr (by rw [← add_mem_cancel_right (y := finite u - b.fin _) m, sub_add_sub_cancel]) rfl rfl
  | add _ _ h h' =>
    obtain ⟨_, f, e⟩ := h
    obtain ⟨_, f', e'⟩ := h'
    exact ⟨_, f.add f', fun p x m a => by simp only [e p x m, e' p x m, mul_add]⟩

theorem HasUnits.leafConvex (K : Complexify n k) {S : Set (Point k)} {h : Point k → ℝ} (conv : LeafConvex M S h) :
    ∃ H : P → ℝ, IsConvex H ∧ ∀ p, ∀ x ∈ S, OnLeaf K (c p) M y x → H p = (c p).z * h x := by
  obtain ⟨U, hU, touch⟩ := conv
  obtain ⟨V, f, e⟩ := hc.leafUnits hy K hU
  refine ⟨_, f.convex, fun p x m on => ?_⟩
  refine IsGreatest.csSup_eq ⟨⟨⟨x, m⟩, (e p x on _).trans (congrArg _ (touch ⟨x, m⟩).1)⟩, forall_mem_range.2 fun a => ?_⟩
  rw [e p x on]
  exact mul_le_mul_of_nonneg_left ((touch a).2 x m) (c p).z_nonneg

end FormsAsCovers.Infinity.Patch
