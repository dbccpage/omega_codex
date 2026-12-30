import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.LiftMatrices

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology Matrix
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr GenusZeroDataExist ClassesOfPoint Lift ClassDuality DualityThetaCompatibility GenusZeroSectionGivesBlock KernelClassesInvariant
  StepsExist StepProperties Deep MultiplicityDrops FamilyContainsLevel TransportPreservesMultiplicity TransportsAndPairsExist NoUniversalUnramifiedNorm CofinalityStatement LevelEtaRankOne IsChow AbelRelationGenusZero ChowFormGenusZero OldEtaComponentsGrowthBound
open AbsoluteGrothendieck.TransportRankOne (latticeMapMatrix₂ iA)
open AbsoluteGrothendieck.TransportRankOne.Tra (inertiaConjEquiv κ_coe isCj_kappa isOpen_image_inertiaConjEquiv isOpen_preimage_inertiaConjEquiv isLocallyConstant_toZModPow_of_isHom₂ fin_castAdd_zero_eq₂ psh_eq psh_th continuous_padicInt_linearEquiv
  ab_conj_eq_of_isHom rowCombinationLinearMap vM_qM_padicInt_cast mapRescaleRingHom rescaleMap_es rescaleMap_C rescaleMap_X rescaleMap_injective rescaleMap_rescaleMap_symm hol_rescaleMap Th_map_rescaleMap coeff_rescaleMap
  onS_pshC onS_th_sub_one rankOneBaseCp_iota_eq₂ finrank_eq_of_semilinear_bijective hol_mulVec Th_mulVec_of_intertwines)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galois_smul_mul_padicComplex₃ (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b := smul_mul' σ a b
theorem galois_smul_sub_padicComplex (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a - b) = σ • a - σ • b := smul_sub σ a b
theorem galois_smul_sum_padicComplex {ι : Type} (σ : padicAbsGaloisGroup p) (s : Finset ι) (a : ι → ℂ_[p]) : σ • ∑ i ∈ s, a i = ∑ i ∈ s, σ • a i :=
  Finset.smul_sum
theorem galois_smul_smul_padicComplex (σ τ : padicAbsGaloisGroup p) (a : ℂ_[p]) : σ • τ • a = (σ * τ) • a := (mul_smul σ τ a).symm
theorem galois_smul_eq_zero_iff_padicComplex (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) : σ • a = 0 ↔ a = 0 := smul_eq_zero_iff_eq σ
theorem galois_smul_inv_smul_padicComplex₂ (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) : σ • σ⁻¹ • a = a := smul_inv_smul σ a
theorem tr_chi_fix (σ σ' : padicAbsGaloisGroup p) : σ • chi p σ' = chi p σ' := SenEquivariantTransport.iota_fix σ _
theorem tr_chi_conj (σ : padicAbsGaloisGroup p) (τ : padicInertiaSubgroup p) : chi p (inertiaConjEquiv σ τ : padicAbsGaloisGroup p) = chi p (τ : padicAbsGaloisGroup p) :=
  congrArg (GaussFieldAbelConverse.zc p) (SenEquivariantTransport.cyclotomicChar_conj (isCj_kappa σ) τ)
theorem inertiaConj_smul_smul (σ : padicAbsGaloisGroup p) (τ : padicInertiaSubgroup p) (a : ℂ_[p]) :
    (inertiaConjEquiv σ τ : padicAbsGaloisGroup p) • σ • a = σ • (τ : padicAbsGaloisGroup p) • a := by
  rw [κ_coe, galois_smul_smul_padicComplex, galois_smul_smul_padicComplex, inv_mul_cancel_right]

section
variable {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} (y : Sym M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)

def tr_Tw (H : Subgroup (padicInertiaSubgroup p)) : Prop := IsOpen (H : Set (padicInertiaSubgroup p)) ∧
  ∀ τ ∈ H, τ ∈ act.G ∧ inertiaConjEquiv y.σ τ ∈ act1.G ∧ y.u τ ∈ M.V ∧ ∃ (t0 : X.H0) (t1 : X1.H0), (t0 : padicInertiaSubgroup p) = τ ∧
    (t1 : padicInertiaSubgroup p) = inertiaConjEquiv y.σ τ ∧ ∀ v ∈ M.V, X1.ρ t1 (y.φ v) = y.φ (y.u τ * X.ρ t0 v * (y.u τ)⁻¹)

theorem tr_tw_ex : ∃ H, tr_Tw y act act1 H := by
  obtain ⟨H, h1, h2, -, h4⟩ := y.tw
  refine ⟨H ⊓ act.G ⊓ act1.G.comap (inertiaConjEquiv y.σ).toMonoidHom,
    (h1.inter act.G_open).inter (isOpen_preimage_inertiaConjEquiv y.σ act1.G_open), fun τ hτ => ?_⟩
  obtain ⟨hu, t1, e, h5⟩ := h4 ⟨τ, h2 hτ.1.1⟩ hτ.1.1
  exact ⟨hτ.1.2, hτ.2, hu, ⟨τ, h2 hτ.1.1⟩, t1, rfl, Subtype.ext (by rw [e, κ_coe]), h5⟩

variable {y act act1} {H : Subgroup (padicInertiaSubgroup p)} (hH : tr_Tw y act act1 H) (hP : Pair p X.ρ M.V act M.ab)
include hH hP

theorem tr_tw_ab {τ : padicInertiaSubgroup p} (hτ : τ ∈ H) : ∃ (t0 : X.H0) (t1 : X1.H0), (t0 : padicInertiaSubgroup p) = τ ∧
    (t1 : padicInertiaSubgroup p) = inertiaConjEquiv y.σ τ ∧ ∀ v ∈ M.V, M1.ab (X1.ρ t1 (y.φ v)) = y.q (M.ab (X.ρ t0 v)) := by
  obtain ⟨g1, -, hu, t0, t1, e0, e1, h5⟩ := hH.2 τ hτ
  refine ⟨t0, t1, e0, e1, fun v hv => ?_⟩
  have hρ := (hP.2.1 t0 (e0 ▸ g1) v).mpr hv
  rw [h5 v hv, y.hq _ (M.V.mul_mem (M.V.mul_mem hu hρ) (M.V.inv_mem hu)), ab_conj_eq_of_isHom (ab := M.ab) hP.2.2.1 hu hρ]

theorem symmetry_intertwines_actions (hP1 : Pair p X1.ρ M1.V act1 M1.ab) : IntertwinesAlong₂ p act act1 (inertiaConjEquiv y.σ) (latticeMapMatrix₂ p y.q) H := by
  refine ⟨hH.1, fun τ hτ => ⟨(hH.2 τ hτ).1, (hH.2 τ hτ).2.1, fun a => ?_⟩⟩
  obtain ⟨t0, t1, e0, e1, h5⟩ := tr_tw_ab hH hP hτ
  have hL : (act1 (inertiaConjEquiv y.σ τ)).toLinearMap ∘ₗ rowCombinationLinearMap (latticeMapMatrix₂ p y.q) =
      rowCombinationLinearMap (latticeMapMatrix₂ p y.q) ∘ₗ (act τ).toLinearMap := by
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    obtain ⟨v, hv, hab⟩ := hP.2.2.2.1 (Pi.single i 1)
    have he : (LinearMap.single ℚ_[p] (fun _ : Fin M.h => ℚ_[p]) i) 1 = fun k => ((M.ab v k : ℤ_[p]) : ℚ_[p]) := by
      rw [hab, coe_pi_single_one]; rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he]
    show act1 (inertiaConjEquiv y.σ τ) (vM p (latticeMapMatrix₂ p y.q) _) = vM p (latticeMapMatrix₂ p y.q) (act τ _)
    have e2 := funext (hP.2.2.2.2 t0 (e0 ▸ (hH.2 τ hτ).1) v hv)
    have e3 := funext (hP1.2.2.2.2 t1 (e1 ▸ (hH.2 τ hτ).2.1) _ (y.bij.mapsTo hv))
    rw [← e1, ← e0]
    refine Eq.trans ?_ (congrArg _ e2)
    rw [vM_qM_padicInt_cast, vM_qM_padicInt_cast, ← y.hq v hv, ← h5 v hv]
    exact e3.symm
  exact LinearMap.congr_fun hL a

theorem tr_N_fix {z : Pt M} {z1 : Pt M1} (hz : z.Grp act.G) (hz1 : z1.Grp act1.G)
    {N : Matrix (Fin (M1.d + 1)) (Fin (M.d + 1)) ℂ_[p]} (hN : y.Lat z z1 N) {τ : padicInertiaSubgroup p} (hτ : τ ∈ H) (l j) :
    (inertiaConjEquiv y.σ τ : padicAbsGaloisGroup p) • N l j = N l j := by
  obtain ⟨t0, t1, e0, e1, h5⟩ := tr_tw_ab hH hP hτ
  have hχ : ∀ σ : padicAbsGaloisGroup p, chi p σ ≠ 0 := fun σ e => by
    have : ‖chi p σ‖ = 1 := by rw [chi, ← rankOneBaseCp_iota_eq₂, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm, PadicInt.norm_units]
    rw [e, norm_zero] at this
    exact zero_ne_one this
  have key := Fintype.linearIndependent_iff.1 z.c_ind
    (fun j => (y.σ * (τ : padicAbsGaloisGroup p))⁻¹ • ((inertiaConjEquiv y.σ τ : padicAbsGaloisGroup p) • N l j - N l j)) (funext fun i => by
      obtain ⟨v, hv, hab⟩ := hP.2.2.2.1 (Pi.single i 1)
      have g1 := hz1.2.2.2 t1 (e1 ▸ (hH.2 τ hτ).2.1) _ (y.bij.mapsTo hv) l
      have g2 := fun j => hz.2.2.2 t0 (e0 ▸ (hH.2 τ hτ).1) v hv j
      have g3 : ∀ j, form (z.c j) (M.ab v) = z.c j i := fun j => by
        rw [hab]; simp [form, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p)]
      rw [h5 v hv, y.hq v hv, hN.2.2, hN.2.2, e1, tr_chi_conj] at g1
      simp only [g2, g3, e0, galois_smul_mul_padicComplex₃, tr_chi_fix, galois_smul_sum_padicComplex, inertiaConj_smul_smul] at g1
      simp only [galois_smul_smul_padicComplex] at g1
      rw [Finset.sum_apply, Pi.zero_apply, ← galois_smul_eq_zero_iff_padicComplex (y.σ * (τ : padicAbsGaloisGroup p)), galois_smul_sum_padicComplex]
      simp only [Pi.smul_apply, smul_eq_mul, galois_smul_mul_padicComplex₃, galois_smul_inv_smul_padicComplex₂, sub_mul, Finset.sum_sub_distrib]
      refine mul_left_cancel₀ (mul_ne_zero (hχ y.σ) (hχ τ)) ?_
      simp only [mul_left_comm _ (chi p (τ : padicAbsGaloisGroup p)), ← Finset.mul_sum] at g1
      linear_combination -g1) j
  exact sub_eq_zero.1 ((galois_smul_eq_zero_iff_padicComplex _ _).1 key)

theorem tr_equiv {c up U c1 up1 U1} (hD : Up.TransportRankOne.Data p M.up act c up U) (hD1 : Up.TransportRankOne.Data p M1.up act1 c1 up1 U1)
    (Φ : Matrix (Fin M1.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M1.h))
    (h1 : ∀ r, ∃ v1 ∈ M1.up.V, X1.pr v1 = y.φ (X.pr (M.up.b r)) ∧ (fun i => Φ i r) = M1.D v1)
    (h2 : ∀ v ∈ M.up.V, ∀ v1 ∈ M1.up.V, X1.pr v1 = y.φ (X.pr v) →
      M1.D v1 - Φ *ᵥ (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) ∈ M1.C) {τ : padicInertiaSubgroup p} (hτ : τ ∈ H) :
    ∃ nn : Fin M1.FreeModuleRank → padicIntMvPowerSeries p M1.h, ∀ r, auxiliaryActionDatum p act1 U1 (inertiaConjEquiv y.σ τ) (fun i => Φ i r) -
      (th p (y.q (M.ab (y.u τ))) • Φ *ᵥ (fun j => psh p (latticeMapMatrix₂ p y.q) (U τ j r)) -
        psh p (latticeMapMatrix₂ p y.q) (dZ p M.δ fun j => U τ j r) • nn) ∈ M1.C := by
  obtain ⟨g0, g1, hu, t0, t1, e0, e1, h5⟩ := hH.2 τ hτ
  obtain ⟨u, hu', eu⟩ := tr_up_ex M hu
  refine ⟨Φ *ᵥ fun j => psh p (latticeMapMatrix₂ p y.q) (M.D u j), fun r => ?_⟩
  obtain ⟨v1, hv1, ev, ec⟩ := h1 r
  have hρ := (hD.1.2.1 ⟨τ, hD.1.1 g0⟩ g0 _).mpr (M.up.b r).2
  have hρ1 := (hD1.1.2.1 ⟨_, hD1.1.1 g1⟩ g1 _).mpr hv1
  have k := h2 _ (M.up.V.mul_mem (M.up.V.mul_mem hu' hρ) (M.up.V.inv_mem hu')) _ hρ1 (by
    rw [X1.pr_eq _ t1 e1.symm, ev, h5 _ ((M.hV _).1 (M.up.b r).2), map_mul, map_mul, map_inv, eu,
      X.pr_eq _ t0 e0.symm])
  rw [show M1.D _ = _ from hD1.2.1.2.2.2.2 ⟨_, hD1.1.1 g1⟩ g1 _ hv1,
    show M.D _ = _ from Up.TransportRankOne.Tra.foxDerivative_conj M.up act c up U hD hu' hρ,
    ← Up.TransportRankOne.Tra.actionMatrix_col_eq_foxDerivative M.up act c up U hD g0 r, M.hab u hu', eu] at k
  rw [ec, ← mulVec_smul, ← mulVec_smul, ← mulVec_sub]
  convert k using 3
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← psh_th, psh_eq, map_sub, map_mul]
  rfl
end

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
