import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.IteratedDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.EigenvalueEquation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Basic

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem d0_const_actA (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (g : padicComplexPowerSeries p h) : constantCoeff (inertiaPowerSeriesAction p act σ g) = σ • constantCoeff g := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.action_eq_seriesActionRingHom, AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.seriesActionRingHom₂, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
    AbsoluteGrothendieck.MultivariableSenOperator.Leaf.constantCoeff_subst_of_constantCoeff_eq_zero (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.actionOnVariable_hasSubst act σ)
      (AbsoluteGrothendieck.GaussPointSenTheory.SenOperator.actionOnVariable_const act σ),
    ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
  rfl

def isFiniteCoeffForm (φ : padicComplexPowerSeries p h → ℂ_[p]) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (J : ι → (Fin h →₀ ℕ)) (a : ι → ℂ_[p]),
    ∀ f, φ f = ∑ x ∈ s, a x * coeff (J x) f

def isCoeffwiseFiniteOperator (T : padicComplexPowerSeries p h → padicComplexPowerSeries p h) : Prop := ∀ I, isFiniteCoeffForm (fun f => coeff I (T f))

theorem isFiniteCoeffForm_comp {φ : padicComplexPowerSeries p h → ℂ_[p]} {T : padicComplexPowerSeries p h → padicComplexPowerSeries p h}
    (hφ : isFiniteCoeffForm φ) (hT : isCoeffwiseFiniteOperator T) : isFiniteCoeffForm (fun f => φ (T f)) := by
  classical
  obtain ⟨ι, s, J, a, hφ⟩ := hφ
  choose κ t J' b hT using fun x : ι => hT (J x)
  refine ⟨Σ x : ι, κ x, s.sigma t, fun y => J' y.1 y.2, fun y => a y.1 * b y.1 y.2, fun f => ?_⟩
  dsimp only
  rw [hφ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := hT x f
  dsimp only at this
  rw [this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

theorem isCoeffwiseFiniteOperator_comp {S T : padicComplexPowerSeries p h → padicComplexPowerSeries p h} (hS : isCoeffwiseFiniteOperator S)
    (hT : isCoeffwiseFiniteOperator T) : isCoeffwiseFiniteOperator (fun f => S (T f)) :=
  fun I => isFiniteCoeffForm_comp (φ := fun f => coeff I (S f)) (hS I) hT

theorem isCoeffwiseFiniteOperator_id : isCoeffwiseFiniteOperator (fun f : padicComplexPowerSeries p h => f) :=
  fun I => ⟨Unit, {()}, fun _ => I, fun _ => 1, fun f => by simp⟩

theorem isCoeffwiseFiniteOperator_add {S T : padicComplexPowerSeries p h → padicComplexPowerSeries p h} (hS : isCoeffwiseFiniteOperator S)
    (hT : isCoeffwiseFiniteOperator T) : isCoeffwiseFiniteOperator (fun f => S f + T f) := by
  classical
  intro I
  obtain ⟨ι, s, J, a, hs⟩ := hS I
  obtain ⟨κ, t, J', b, ht⟩ := hT I
  refine ⟨ι ⊕ κ, s.disjSum t, Sum.elim J J', Sum.elim a b, fun f => ?_⟩
  have h1 := hs f
  have h2 := ht f
  dsimp only at h1 h2 ⊢
  rw [map_add, h1, h2, Finset.sum_disjSum]
  simp

theorem isCoeffwiseFiniteOperator_sum {ι : Type*} (s : Finset ι) (T : ι → padicComplexPowerSeries p h → padicComplexPowerSeries p h)
    (hT : ∀ i, isCoeffwiseFiniteOperator (T i)) : isCoeffwiseFiniteOperator (fun f => ∑ i ∈ s, T i f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro I
    exact ⟨Unit, ∅, fun _ => I, fun _ => 0, fun f => by simp⟩
  | insert x s hx ih =>
    have := isCoeffwiseFiniteOperator_add (hT x) ih
    simpa [Finset.sum_insert hx] using this

theorem isCoeffwiseFiniteOperator_C_mul (a : ℂ_[p]) {T : padicComplexPowerSeries p h → padicComplexPowerSeries p h} (hT : isCoeffwiseFiniteOperator T) :
    isCoeffwiseFiniteOperator (fun f => C a * T f) := by
  intro I
  obtain ⟨ι, s, J, b, hs⟩ := hT I
  refine ⟨ι, s, J, fun x => a * b x, fun f => ?_⟩
  have h1 := hs f
  dsimp only at h1 ⊢
  rw [coeff_C_mul, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem isCoeffwiseFiniteOperator_pderiv (i : Fin h) : isCoeffwiseFiniteOperator (fun f : padicComplexPowerSeries p h => pderiv (R := ℂ_[p]) i f) :=
  fun I => ⟨Unit, {()}, fun _ => I + Finsupp.single i 1, fun _ => (I i : ℂ_[p]) + 1,
    fun f => by simp [coeff_pderiv, mul_comm]⟩

theorem isCoeffwiseFiniteOperator_X (i : Fin h) : isCoeffwiseFiniteOperator (fun f : padicComplexPowerSeries p h => X i * f) := by
  classical
  intro I
  by_cases hI : Finsupp.single i 1 ≤ I
  · refine ⟨Unit, {()}, fun _ => I - Finsupp.single i 1, fun _ => 1, fun f => ?_⟩
    dsimp only
    rw [X, coeff_monomial_mul, if_pos hI]
    simp
  · refine ⟨Unit, ∅, fun _ => I, fun _ => 0, fun f => ?_⟩
    dsimp only
    rw [X, coeff_monomial_mul, if_neg hI]
    simp

theorem isCoeffwiseFiniteOperator_logCoordDeriv {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (k : Fin (d + 1 + e)) :
    isCoeffwiseFiniteOperator (fun f => logCoordDeriv p c up k f) := by
  unfold logCoordDeriv multiplicativeInvariantDeriv
  refine isCoeffwiseFiniteOperator_sum _ _ fun i => isCoeffwiseFiniteOperator_C_mul _ ?_
  have : (fun f : padicComplexPowerSeries p (d + 1 + e) => (1 + X i) * pderiv (R := ℂ_[p]) i f) =
      fun f => pderiv (R := ℂ_[p]) i f + X i * pderiv (R := ℂ_[p]) i f := by
    funext f; ring
  rw [this]
  exact isCoeffwiseFiniteOperator_add (isCoeffwiseFiniteOperator_pderiv i)
    (isCoeffwiseFiniteOperator_comp (isCoeffwiseFiniteOperator_X i) (isCoeffwiseFiniteOperator_pderiv i))

theorem isCoeffwiseFiniteOperator_W {d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (w : List (Fin (d + 1 + e))) :
    isCoeffwiseFiniteOperator (fun f => iteratedLogCoordDeriv c up w f) := by
  induction w with
  | nil => exact isCoeffwiseFiniteOperator_id
  | cons k w ih =>
    simp only [iteratedLogCoordDeriv_cons]
    exact isCoeffwiseFiniteOperator_comp (isCoeffwiseFiniteOperator_logCoordDeriv c up k) ih

theorem isFiniteCoeffForm_tend {α : Type*} {l : Filter α} {φ : padicComplexPowerSeries p h → ℂ_[p]} (hφ : isFiniteCoeffForm φ)
    (q : α → ℂ_[p]) (F : α → padicComplexPowerSeries p h) (f g : padicComplexPowerSeries p h)
    (hlim : ∀ I, Tendsto (fun x => q x * (coeff I (F x) - coeff I f)) l (𝓝 (coeff I g))) :
    Tendsto (fun x => q x * (φ (F x) - φ f)) l (𝓝 (φ g)) := by
  obtain ⟨ι, s, J, a, hs⟩ := hφ
  have e1 : ∀ x, q x * (φ (F x) - φ f) =
      ∑ y ∈ s, a y * (q x * (coeff (J y) (F x) - coeff (J y) f)) := by
    intro x
    rw [hs, hs, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp only [e1, hs g]
  exact tendsto_finsetSum _ fun y _ => (hlim (J y)).const_mul (a y)

theorem d0_scalar (hD0 : AbsoluteGrothendieck.SenDataFromTilt.J.diffQuotientLimitZero p) (Hc : Subgroup (padicInertiaSubgroup p))
    (hHc : IsOpen (Hc : Set (padicInertiaSubgroup p))) (m e : ℂ_[p]) (n : ℕ)
    (hfix : ∀ σ ∈ Hc, inertiaCyclotomicCharVal p σ = 1 → σ • m = m)
    (hlim : Tendsto (fun σ => ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
        ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ n * σ • m - m))
      (𝓝[{σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 e)) :
    e = n * m := by
  set S : Set (padicInertiaSubgroup p) := {σ | σ ∈ Hc ∧ inertiaCyclotomicCharVal p σ ≠ 1} with hS
  have hev : ∀ᶠ σ in 𝓝[S] (1 : padicInertiaSubgroup p), σ ∈ S := self_mem_nhdsWithin
  have ha := (AbsoluteGrothendieck.SenDataFromTilt.J.tendsto_coe_inertiaCyclotomicCharVal_one (p := p)).mono_left (nhdsWithin_le_nhds (s := S))
  have hsum : Tendsto (fun σ : padicInertiaSubgroup p => ∑ j ∈ Finset.range n,
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ j) (𝓝[S] 1) (𝓝 (n : ℂ_[p])) := by
    have := tendsto_finsetSum (Finset.range n) fun j _ => ha.pow j
    simpa using this
  have hX0 : Tendsto (fun σ => ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
      ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ n * σ • m - m) - e) (𝓝[S] 1) (𝓝 0) := by
    simpa using hlim.sub_const e
  have hY : Tendsto (fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ n *
      (((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (σ • m - m) - (e - n * m)))
      (𝓝[S] 1) (𝓝 0) := by
    have hlim2 : Tendsto (fun σ : padicInertiaSubgroup p =>
        (((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ *
          ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ n * σ • m - m) - e) +
        (1 - (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ n) * e -
        ((∑ j ∈ Finset.range n, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ j) -
          (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ n * n) * m) (𝓝[S] 1) (𝓝 0) := by
      have h1 := (hX0.add (((tendsto_const_nhds (x := (1 : ℂ_[p]))).sub (ha.pow n)).mul
        (tendsto_const_nhds (x := e)))).sub ((hsum.sub ((ha.pow n).mul
          (tendsto_const_nhds (x := (n : ℂ_[p]))))).mul (tendsto_const_nhds (x := m)))
      simpa using h1
    refine hlim2.congr' ?_
    filter_upwards [hev] with σ hσ
    rw [AbsoluteGrothendieck.SenDataFromTilt.J.differenceQuotient_geom_sum_identity _ _ _ _ _ n (AbsoluteGrothendieck.SenDataFromTilt.J.coe_inertiaCyclotomicCharVal_ne_one σ hσ.2) (by rw [map_sub, map_one])]
  have hY' : Tendsto (fun σ : padicInertiaSubgroup p => ‖((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (σ • m - m) -
      (e - n * m)‖) (𝓝[S] 1) (𝓝 0) := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 hY)
    refine this.congr fun σ => ?_
    rw [norm_mul, norm_pow, AbsoluteGrothendieck.SenDataFromTilt.J.norm_coe_inertiaCyclotomicCharVal, one_pow, one_mul]
  have h0 := hD0 Hc m (e - n * m) hHc hfix hY'
  exact sub_eq_zero.1 h0

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
