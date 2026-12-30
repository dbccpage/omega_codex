import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.PadicPlaces
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Holomorphic.Osgood
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Convergence

namespace Abc.ThetaFunction

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ →
    k} {θ : RatVector n → k}
  {a b c l : RatVector n}

omit [Fintype n] [DecidableEq n] in
theorem mem_integralLattice_iff_forall_int : a ∈ integralLattice n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧
    ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [integralLattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    eq_comm]

omit [DecidableEq n] in
theorem exists_int_dotProduct {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (hv : ∀ i, ∃ z : ℤ,
    v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using hv
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem exists_int_symplecticForm (ha : a ∈ integralLattice n) (hb : b ∈ integralLattice n) :
    ∃ z : ℤ, ratSymplectic a b = z := by
  obtain ⟨s, hs⟩ :=
    exists_int_dotProduct (mem_integralLattice_iff_forall_int.1 ha).1
    (mem_integralLattice_iff_forall_int.1 hb).2
  obtain ⟨t, ht⟩ :=
    exists_int_dotProduct (mem_integralLattice_iff_forall_int.1 ha).2
    (mem_integralLattice_iff_forall_int.1 hb).1
  exact ⟨s - t, by rw [ratSymplectic, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem nsmul_mem_integralLattice_of_dvd {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ integralLattice n) :
    N • a ∈ integralLattice n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem exists_sub_characteristic_mem (hm : m ≠ 0) (h : m • c ∈ integralLattice n) :
    ∃ b : LevelIndex n m, c - ratCharacteristic b ∈ integralLattice n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((mem_integralLattice_iff_forall_int.1 h).1 i)
  choose t ht using fun i => this _ ((mem_integralLattice_iff_forall_int.1 h).2 i)
  exact ⟨(s, t), mem_integralLattice_iff_forall_int.2 ⟨hs, ht⟩⟩

theorem character_intCast_mul (h : IsThetaValues r e θ) (z : ℤ) (s : ℚ) :
    e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end Abc.ThetaFunction

section

open Abc.Galois
namespace Abc.ThetaFunction

open Complex Polynomial Matrix

theorem exists_norm_eq_zpow_of_numberField {q : ℕ} [Fact q.Prime] (ε : AlgNumbers →+* PadicAlgCl q)
    (K : AlgNumberField) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K AlgNumbers)
  obtain ⟨π, hπ⟩ := (Place.primeOfEmbedding j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((Place.primeOfEmbedding j).valuation K w), ?_⟩⟩
  · rw [← Place.valuation_le_one_iff_norm_le_one, map_inv₀, hπ, ← WithZero.exp_neg,
      ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact Place.norm_eq_uniformizer_zpow j hπ hw

section
variable {n : Type}

theorem mem_integralLattice_iff_exists_intCast {a : RatVector n} :
    a ∈ integralLattice n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem realVector_injective : Function.Injective (toRealVector : RatVector n → RealVector n) :=
  fun _a _b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem mem_integralLattice_iff_realVector_eq {a : RatVector n} :
    a ∈ integralLattice n ↔ ∃ l, toRealVector a = latticeVector l :=
  mem_integralLattice_iff_exists_intCast.trans (exists_congr fun l => by
    rw [← realVector_injective.eq_iff]
    exact Eq.congr_right (by ext <;> simp [toRealVector, latticeVector]))

theorem exists_realVector_eq_of_rational {x : RealVector n} (h : IsRationalVector x) :
    ∃ a, toRealVector a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [toRealVector, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [toRealVector, ← this, m0]

variable [Fintype n]

theorem exists_nsmul_mem_integralLattice (a : RatVector n) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ integralLattice n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem exists_int_symplecticForm_and_dotProduct {a b : RatVector n} (ha : a ∈ integralLattice n)
    (hb : b ∈ integralLattice n) :
    ∃ s t : ℤ, ratSymplectic a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := mem_integralLattice_iff_exists_intCast.1 ha
  obtain ⟨y, rfl⟩ := mem_integralLattice_iff_exists_intCast.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by
    simp [ratSymplectic, dotProduct], by simp [dotProduct]⟩

end

end Abc.ThetaFunction

end

section

section

open Abc.Holomorphic
namespace Abc.ThetaFunction

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : RealVector n → ℂ}

theorem analyticOnNhd_riemannTheta {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (hΩ : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, IsPeriodMatrix (Ω u)) :
      AnalyticOnNhd ℂ (fun u => riemannTheta (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold riemannTheta
  refine analyticOnNhd_tsum_of_locally_bounded hU (fun l => ?_) fun u hu => ?_
  · refine differentiable_expPiI.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (hΩ i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := exists_mul_sq_sum_abs_le_of_posDef (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((hΩ i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), summable_exp_neg_sum_abs.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact norm_thetaTerm_le (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem analyticOnNhd_holomorphicCoordinate {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (hΩ : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, IsPeriodMatrix (Ω u)) (m : ℕ) :
      AnalyticOnNhd ℂ (fun u => holomorphicCoordinate m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => periodPoint (Ω u) (realCharacteristic b) i) U := by
    intro i
    simp only [periodPoint, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (hΩ i j).mul_const _).add_const _
  unfold holomorphicCoordinate
  refine AnalyticOnNhd.mul (analyticOnNhd_of_differentiableOn hU ?_)
    (analyticOnNhd_riemannTheta hU hΩ ?_ h)
  · refine differentiable_expPiI.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem IsPeriodMatrix.exists_continuousLinearEquiv_periodMap (h : IsPeriodMatrix Ω) :
    ∃ P : RealVector n ≃L[ℝ] (n → ℂ), ⇑P = periodPoint Ω := by
  let L : RealVector n →ₗ[ℝ] (n → ℂ) :=
    { toFun := periodPoint Ω
      map_add' := periodMap_add
      map_smul' := fun c a => by
        rw [periodMap_smul]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : periodPoint Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← im_mulVec_complexOfReal]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [periodPoint, complexOfReal] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [periodPoint, h2, complexOfReal, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (RealVector n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem levelTranslate_levelTranslate (k : ℝ) (a b : RealVector n) (F : RealVector n → ℂ) :
    levelTranslate k a (levelTranslate k b F) = expPiI (k * realSymplectic b a) • levelTranslate k
      (a + b) F := by
  funext x
  simp only [levelTranslate, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← expPiI_add, ← expPiI_add, realSymplectic_add_left,
    realSymplectic_add_right, add_assoc x]
  congr 2
  push_cast; ring

theorem IsHolomorphicSection.levelTranslate (h : IsPeriodMatrix Ω) (hF : IsHolomorphicSection Ω k F)
    (b : RealVector n) : IsHolomorphicSection Ω k (ThetaFunction.levelTranslate k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z =>
    expPiI (k * (2 * (complexOfReal b.1 ⬝ᵥ z) + complexOfReal b.1 ⬝ᵥ periodPoint Ω b)) * f
      (z + periodPoint Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (differentiable_expPiI.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [ThetaFunction.levelTranslate]
    rw [e, periodMap_add, ← mul_assoc, ← mul_assoc, ← expPiI_add, ← expPiI_add]
    congr 2
    rw [Prod.fst_add, complexOfReal_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_periodMap_swap h.1 a b, realSymplectic_swap a b]
    push_cast; ring

theorem IsHolomorphicSection.continuous (hF : IsHolomorphicSection Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (periodPoint Ω) := by
    refine continuous_pi fun i => ?_
    simp only [periodPoint, complexOfReal, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (differentiable_expPiI.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, complexOfReal]; fun_prop

theorem IsHolomorphicSection.add {G : RealVector n → ℂ} (hF : IsHolomorphicSection Ω k F)
    (hG : IsHolomorphicSection Ω k G) : IsHolomorphicSection Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem IsHolomorphicSection.smul (hF : IsHolomorphicSection Ω k F) (c : ℂ) :
    IsHolomorphicSection Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem IsHolomorphicSection.mul_ne_zero (h : IsPeriodMatrix Ω) {k' : ℝ} {G : RealVector n →
    ℂ} (hF : IsHolomorphicSection Ω k F) (hG : IsHolomorphicSection Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have hfa : f (periodPoint Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [expPiI_ne_zero, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    analyticOnNhd_of_differentiableOn isOpen_univ hg.differentiableOn
  have hev : g =ᶠ[nhds (periodPoint Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hfa] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hev
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem IsHolomorphicSection.prod (h : IsPeriodMatrix Ω) {α n' : Type} [Fintype α] [Fintype n']
    [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, IsPeriodMatrix (W i)) {l : α → ℝ} {G : α → RealVector n' →
      ℂ}
    (hG : ∀ i, IsHolomorphicSection (W i) (l i) (G i)) (T : α → RealVector n →ₗ[ℝ] RealVector n')
      (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, periodPoint (W i) (T i a) = M i *ᵥ periodPoint Ω a)
    (hs : ∀ a b, ∑ i, l i * realSymplectic (T i a) (T i b) = k * realSymplectic a b) :
    IsHolomorphicSection Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  let v : RealVector n → n → ℂ :=
    fun a => ∑ i, (l i : ℂ) • (complexOfReal (T i a).1 ᵥ* M i) - (k : ℂ) • complexOfReal a.1
  have hv : ∀ a b, v a ⬝ᵥ periodPoint Ω b =
      ∑ i, (l i : ℂ) * (complexOfReal (T i a).1 ⬝ᵥ periodPoint (W i) (T i b)) - k *
        (complexOfReal a.1 ⬝ᵥ periodPoint Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ periodPoint Ω b = v b ⬝ᵥ periodPoint Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (realSymplectic (T i a) (T i b) : ℝ) = k *
      (realSymplectic a b : ℝ) := by
      exact_mod_cast hs a b
    rw [hv, hv, dotProduct_periodMap_swap h.1 a b]
    simp only [fun i => dotProduct_periodMap_swap (hW i).1 (T i a) (T i b), mul_add,
      Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (periodPoint Ω a) = v a ⬝ᵥ periodPoint Ω a := by
    intro a
    change _ = ∑ j, v a j * periodPoint Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => expPiI (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (differentiable_expPiI.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← expPiI_sum, ← mul_assoc, ← expPiI_add, hq, hv]
    simp only [hM]
    congr 2
    ring

theorem IsPeriodMatrix.isHolomorphicSection_realTheta (h : IsPeriodMatrix Ω) :
    IsHolomorphicSection Ω 1 (realTheta Ω) := by
  refine ⟨riemannTheta Ω, ?_, fun a => by simp [realTheta]⟩
  have := analyticOnNhd_riemannTheta (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem IsPeriodMatrix.levelTranslate_latticeVector_realTheta (h : IsPeriodMatrix Ω) (l : (n →
    ℤ) × (n → ℤ)) :
    levelTranslate 1 (latticeVector l) (realTheta Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • realTheta Ω := by
  funext a
  simp only [levelTranslate, realTheta, Pi.smul_apply, smul_eq_mul]
  rw [periodMap_add, riemannTheta_add_period h.1, ← expPiI_intCast, ← mul_assoc, ← mul_assoc,
    ← mul_assoc,
    ← expPiI_add, ← expPiI_add, ← expPiI_add]
  congr 2
  have e : complexOfReal (latticeVector l).1 ⬝ᵥ periodPoint Ω (latticeVector l) =
      complexOfReal (latticeVector l).1 ⬝ᵥ Ω *ᵥ complexOfReal (latticeVector l).1 +
        ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [periodPoint, dotProduct_add]; simp [complexOfReal, latticeVector, dotProduct]
  rw [Prod.fst_add, complexOfReal_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add,
    dotProduct_periodMap_swap h.1 a (latticeVector l), realSymplectic_swap a (latticeVector l), e,
      two_smul, dotProduct_add]
  push_cast; ring

theorem realTheta_neg (a : RealVector n) : realTheta Ω (-a) = realTheta Ω a := by
  simp only [realTheta, periodMap_neg, riemannTheta_neg, Prod.fst_neg, complexOfReal_neg,
    neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem IsPeriodMatrix.thetaCoordinate_eq_smul_holomorphicCoordinate (h : IsPeriodMatrix Ω) (m : ℕ)
    (a : RealVector n) :
    thetaCoordinate m Ω a = expPiI
      (m ^ 2 * (complexOfReal a.1 ⬝ᵥ periodPoint Ω a)) • holomorphicCoordinate m Ω
      (periodPoint Ω a) := by
  funext b
  simp only [thetaCoordinate, holomorphicCoordinate, levelTranslate, realTheta, Pi.smul_apply,
    smul_eq_mul]
  have e := dotProduct_periodMap_swap h.1 ((m : ℝ) • a) (realCharacteristic b)
  rw [periodMap_add, ← mul_assoc, ← mul_assoc, ← expPiI_add, ← expPiI_add, Prod.fst_add,
    complexOfReal_add, add_dotProduct, dotProduct_add, dotProduct_add, e,
    realSymplectic_swap ((m : ℝ) • a) (realCharacteristic b), periodMap_smul, Prod.smul_fst,
      complexOfReal_smul]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem IsPeriodMatrix.thetaCoordinate_add_latticeVector (h : IsPeriodMatrix Ω) {m : ℕ}
    (hm : Even m) (a : RealVector n) (l : (n → ℤ) × (n → ℤ)) :
    thetaCoordinate m Ω (a + latticeVector l) = expPiI (m ^ 2 * realSymplectic a
      (latticeVector l)) • thetaCoordinate m Ω a := by
  funext b
  have e1 : (m : ℝ) • latticeVector l = latticeVector ((m : ℤ) • l) := by
    ext i <;> simp [latticeVector]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have e3 := congrFun (h.levelTranslate_latticeVector_realTheta ((m : ℤ) • l))
    ((m : ℝ) • a + realCharacteristic b)
  rw [e2, one_smul, ← e1] at e3
  obtain ⟨N, hN⟩ :
    ∃ N : ℤ, (m : ℝ) * realSymplectic (realCharacteristic b) (latticeVector l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • realCharacteristic b = latticeVector (fun i => (b.1 i : ℤ), fun i =>
        (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [latticeVector, realCharacteristic] <;> field_simp
      exact ⟨_, by rw [← realSymplectic_smul_left, this, realSymplectic_latticeVector]⟩
  simp only [thetaCoordinate, levelTranslate, Pi.smul_apply, smul_eq_mul] at e3 ⊢
  rw [← e3, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← expPiI_add,
    ← expPiI_add]
  congr 1
  rw [← mul_one (expPiI (_ + _ + _)), ← expPiI_two_mul_intCast N, ← expPiI_add]
  congr 1
  simp only [realSymplectic_add_right, realSymplectic_smul_left, realSymplectic_smul_right,
    realSymplectic_swap a (latticeVector l),
      realSymplectic_swap (realCharacteristic b) (latticeVector l)]
  have : (N : ℂ) = (m : ℂ) * (realSymplectic (realCharacteristic b) (latticeVector l) : ℝ) := by
    exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem dense_isRationalVector : Dense {a : RealVector n | IsRationalVector a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [latticeVector] <;> field_simp

end Abc.ThetaFunction

end

namespace Abc.ThetaFunction

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem exponential_nat_mul (t : ℂ) (n : ℕ) : expPiI (n * t) = expPiI t ^ n := by
  rw [expPiI, expPiI, ← exp_nat_mul, mul_left_comm]

end Abc.ThetaFunction

end
