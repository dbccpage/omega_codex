import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.OrderZeroJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Jets

set_option linter.unusedSimpArgs false
namespace AbsoluteGrothendieck.WeightTowerSplitting.Pt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
noncomputable section
open AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂
variable {p : ℕ} [Fact p.Prime]

theorem taylorCoeffAt_zA_zero {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) :
    taylorCoeffAt (fun i => ζ i - 1) (zA p f) 0 = ev p ζ f := by
  rw [taylorCoeffAt_zero₂]
  unfold FreeProPHodgeTateWeights.B.evalCpPowerSeries DeterminantFactorization.ev FreeProPHodgeTateWeights.B.evalPadicIntSeries
  congr 1

theorem taylorCoeffAt_zero_eq_evA₂ {h : ℕ} (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) :
    taylorCoeffAt (fun i => ζ i - 1) f 0 = evA p ζ f := by
  rw [taylorCoeffAt_zero₂]
  unfold FreeProPHodgeTateWeights.B.evalCpPowerSeries evA
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show _ = shift p ζ f 0
  unfold shift
  congr 1
  funext J
  simp

variable (A : ChainFormData p) {act : OpenInertiaAction p A.h} {U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h)}
  {N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]} {T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)}

theorem pt_c2 (hA0 : A.Act0 act U N T) :
    ∀ ζ, Tor p ζ → ∀ (k : ℤ) (x z : Fin A.R → ℂ_[p]), A.EigR act U ζ k x → A.dz ζ ⬝ᵥ z = 0 →
      x ⬝ᵥ (T.map (evA p ζ) *ᵥ z) = k * (x ⬝ᵥ z) := by
  intro ζ hζ k x z0 hx hz0
  have hS := hA0.1
  have hp : p ≠ 2 := by have := hA0.1.1.1; omega
  obtain ⟨n, hn⟩ := id hζ
  set zz : Fin A.h → ℂ_[p] := fun i => ζ i - 1 with hzzdef
  have hzz : ∀ i, (1 + zz i) ^ (p ^ n) = 1 := fun i => by simp [zz, hn i]
  obtain ⟨m, hzm⟩ := AbsoluteGrothendieck.OpenSubgroupModule.Sen.tor_rad hzz
  have hrad : torsionPointRadius p m ∈ admissibleNormRadii ℂ_[p] p := rho_mem_admissibleNormRadii₂ m
  have hr0 : 0 < torsionPointRadius p m := (AbsoluteGrothendieck.OpenSubgroupModule.Sen.radius_pos_and_lt_one (p := p) m).1
  let π := AbsoluteGrothendieck.OpenSubgroupModule.Sen.jetLinearMap A.R hzm 0
  let e0 := zeroMultiIndex A.h
  have memC : ∀ a : Fin A.R → ℂ_[p], (fun l => (MvPowerSeries.C (a l) : padicComplexPowerSeries p A.h)) ∈
      AbsoluteGrothendieck.OpenSubgroupModule.Sen.convergentVectors p A.h A.R (torsionPointRadius p m) := fun a i => AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf.C_mem_openDiscConvergentSubring (a i) _ hrad
  have J1 : ∀ a : Fin A.R → ℂ_[p], (fun r => π ⟨_, memC a⟩ (r, e0)) = a := fun a => funext fun r =>
    taylorCoeffAt_C_zero₃ zz (a r)
  have J2 : ∀ a : Fin A.R → ℂ_[p], (fun r => π (AbsoluteGrothendieck.OpenSubgroupModule.Sen.senOperatorConvergent hS m ⟨_, memC a⟩) (r, e0)) =
      T.map (evA p ζ) *ᵥ a := fun a => funext fun r => by
    show taylorCoeffAt zz (OpenSubgroupModule.SenOperatorOnVectors p N T (fun l => MvPowerSeries.C (a l)) r) 0 = _
    unfold OpenSubgroupModule.SenOperatorOnVectors
    rw [AbsoluteGrothendieck.OpenSubgroupModule.Sen.eulerDerivation_C₂, zero_add, Matrix.mulVec, dotProduct, taylorCoeffAt_sum₂ hr0 hzm _ _
      (fun l => Subring.mul_mem _ (hS.2.2.1 _ hrad _ _) (MvPowerSeries.isRestricted_C _ _))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, taylorCoeffAt_C_mul, mul_comm, taylorCoeffAt_zero_eq_evA₂]
    rfl
  obtain ⟨H1, o1, -, e1⟩ := hx.2
  obtain ⟨K, oK, lK, hK⟩ := AbsoluteGrothendieck.OpenSubgroupModule.Sen.exists_open_subgroup_congruenceLevel hA0.1.1 (n + 1)
  obtain ⟨H4, o4, f4⟩ := pt_fix hp A.h n
  have J3 : ∀ σ ∈ K, ∀ v, (fun r => π (AbsoluteGrothendieck.OpenSubgroupModule.Sen.actionConvergent act U m σ v) (r, e0)) =
      (U σ).map (ev p ζ) *ᵥ fun l => (σ : padicAbsGaloisGroup p) • π v (l, e0) := fun σ hσ v => funext fun r => by
    show AbsoluteGrothendieck.OpenSubgroupModule.Sen.jetLinearMap A.R hzm 0 (AbsoluteGrothendieck.OpenSubgroupModule.Sen.actionConvergent act U m σ v) (r, zeroMultiIndex A.h) = _
    rw [AbsoluteGrothendieck.OpenSubgroupModule.Sen.jetL_act hzm 0 hzz (hK σ hσ) v, twistedActionJetMap_order_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show cocycleOverPadicComplex p U σ r l = zA p (U σ r l) from rfl, taylorCoeffAt_zA_zero]
    rfl
  let Q : Submodule ℂ_[p] (Fin A.R × multiIndexDegLe A.h 0 → ℂ_[p]) :=
    { carrier := {y | A.dz ζ ⬝ᵥ (fun r => y (r, e0)) = 0 ∧ x ⬝ᵥ (fun r => y (r, e0)) = 0}
      add_mem' := fun {a b} ha hb => by
        have e : (fun r => (a + b) (r, e0)) = (fun r => a (r, e0)) + fun r => b (r, e0) := rfl
        simp only [Set.mem_setOf_eq, e, dotProduct_add] at ha hb ⊢
        rw [ha.1, hb.1, ha.2, hb.2]; simp
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        have e : (fun r => (c • a) (r, e0)) = c • fun r => a (r, e0) := rfl
        simp only [Set.mem_setOf_eq, e, dotProduct_smul] at ha ⊢
        rw [ha.1, ha.2]; simp }
  have memQ : ∀ y, y ∈ Q ↔ A.dz ζ ⬝ᵥ (fun r => y (r, e0)) = 0 ∧ x ⬝ᵥ (fun r => y (r, e0)) = 0 :=
    fun y => Iff.rfl
  have fdz : ∀ σ ∈ H4, (fun r => (σ : padicAbsGaloisGroup p) • A.dz ζ r) = A.dz ζ := fun σ hσ =>
    funext fun r => f4 σ hσ ζ hn _
  have hact : ∀ σ ∈ H1 ⊓ K ⊓ H4, ∀ v, π v ∈ Q → π (AbsoluteGrothendieck.OpenSubgroupModule.Sen.actionConvergent act U m σ v) ∈ Q := by
    intro σ hσ v hv
    obtain ⟨⟨h1, hk⟩, h4⟩ := hσ
    rw [memQ] at hv ⊢
    have hsy : A.dz ζ ⬝ᵥ (fun l => (σ : padicAbsGaloisGroup p) • π v (l, e0)) = 0 := by
      rw [← fdz σ h4, ← pt_smul_dot, hv.1, pt_s0]
    rw [J3 σ hk v, dotProduct_mulVec, dotProduct_mulVec, pt_row_d A hA0 hζ hn (lK hk) (hK σ hk),
      e1 σ h1 _ hsy, ← pt_smul_dot, hv.2, pt_s0, mul_zero]
    exact ⟨hsy, rfl⟩
  obtain ⟨hQ1, hQ2⟩ := AbsoluteGrothendieck.OpenSubgroupModule.Sen.jet_eigenvector_mod_subspace hS m π (AbsoluteGrothendieck.OpenSubgroupModule.Sen.jetL_bd hzm 0) Q
    ((o1.inter oK).inter o4) hact
  have J1' : ∀ a r, π ⟨_, memC a⟩ (r, e0) = a r := fun a r => taylorCoeffAt_C_zero₃ zz (a r)
  have J2' : ∀ a r, π (AbsoluteGrothendieck.OpenSubgroupModule.Sen.senOperatorConvergent hS m ⟨_, memC a⟩) (r, e0) = (T.map (evA p ζ) *ᵥ a) r :=
    fun a r => congrFun (J2 a) r
  by_cases hxz : x ⬝ᵥ z0 = 0
  · have h := hQ1 ⟨_, memC z0⟩ (by
      rw [memQ]; simp only [J1']; exact ⟨hz0, hxz⟩)
    rw [memQ] at h
    simp only [J2'] at h
    rw [h.2, hxz, mul_zero]
  · set u0 := (x ⬝ᵥ z0)⁻¹ • z0 with hu0
    have hu0d : A.dz ζ ⬝ᵥ u0 = 0 := by rw [hu0, dotProduct_smul, hz0, smul_zero]
    have hu0x : x ⬝ᵥ u0 = 1 := by rw [hu0, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hxz]
    have h2 := hQ2 ⟨_, memC u0⟩ k (H1 ⊓ K ⊓ H4) ((o1.inter oK).inter o4) (fun σ hσ => by
      obtain ⟨⟨h1, hk⟩, h4⟩ := hσ
      rw [memQ]
      have e : (fun r => (π (AbsoluteGrothendieck.OpenSubgroupModule.Sen.actionConvergent act U m σ ⟨_, memC u0⟩) -
          chi p (σ : padicAbsGaloisGroup p) ^ k • π ⟨_, memC u0⟩) (r, e0)) =
          (U σ).map (ev p ζ) *ᵥ (fun l => (σ : padicAbsGaloisGroup p) • u0 l) - chi p (σ : padicAbsGaloisGroup p) ^ k • u0 := by
        funext r
        have := congrFun (J3 σ hk ⟨_, memC u0⟩) r
        simp only [J1'] at this
        simp only [Pi.sub_apply, Pi.smul_apply, J1', this]
      have hsy : A.dz ζ ⬝ᵥ (fun l => (σ : padicAbsGaloisGroup p) • u0 l) = 0 := by
        rw [← fdz σ h4, ← pt_smul_dot, hu0d, pt_s0]
      rw [e]
      constructor
      · rw [dotProduct_sub, dotProduct_smul, dotProduct_mulVec, pt_row_d A hA0 hζ hn (lK hk) (hK σ hk), hsy, hu0d,
          smul_zero, sub_zero]
      · rw [dotProduct_sub, dotProduct_smul, dotProduct_mulVec, e1 σ h1 _ hsy, ← pt_smul_dot, hu0x, pt_s1,
          smul_eq_mul, mul_one, sub_self])
    rw [memQ] at h2
    have e2 : (fun r => (π (AbsoluteGrothendieck.OpenSubgroupModule.Sen.senOperatorConvergent hS m ⟨_, memC u0⟩) - (k : ℂ_[p]) • π ⟨_, memC u0⟩) (r, e0)) =
        T.map (evA p ζ) *ᵥ u0 - (k : ℂ_[p]) • u0 := by
      funext r
      simp only [Pi.sub_apply, Pi.smul_apply, J1', J2']
    rw [e2] at h2
    have hTu := h2.2
    rw [dotProduct_sub, dotProduct_smul, hu0x, smul_eq_mul, mul_one, sub_eq_zero] at hTu
    set z' := z0 - (x ⬝ᵥ z0) • u0 with hz'
    have hz'd : A.dz ζ ⬝ᵥ z' = 0 := by rw [hz', dotProduct_sub, dotProduct_smul, hz0, hu0d, smul_zero, sub_zero]
    have hz'x : x ⬝ᵥ z' = 0 := by rw [hz', dotProduct_sub, dotProduct_smul, hu0x, smul_eq_mul, mul_one, sub_self]
    have h3 := hQ1 ⟨_, memC z'⟩ (by rw [memQ]; simp only [J1']; exact ⟨hz'd, hz'x⟩)
    rw [memQ] at h3
    simp only [J2'] at h3
    have hlin : T.map (evA p ζ) *ᵥ z0 = T.map (evA p ζ) *ᵥ z' + (x ⬝ᵥ z0) • (T.map (evA p ζ) *ᵥ u0) := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, hz', sub_add_cancel]
    rw [hlin, dotProduct_add, dotProduct_smul, h3.2, hTu, smul_eq_mul]
    ring

end
end AbsoluteGrothendieck.WeightTowerSplitting.Pt
