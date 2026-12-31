import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.InversionEquivariant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.BoundaryMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.CuspConjugacy

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pres_of_markSys {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {g n : ℕ} (α β : Fin g → V)
    (y : Fin n → V) (hM : MarkSys p α β y) : ProPSurfaceGroupDuality.Pres p (Sum.elim α (Sum.elim β y) : ProPSurfaceGroupDuality.Gen g n → V) := by
  refine ⟨hM.2.2.1, fun P _ _ hPg σ hσ => ?_⟩
  obtain ⟨t, ht, hu⟩ := hM.2.2.2 P hPg (fun i => σ (ProPSurfaceGroupDuality.ga i)) (fun i => σ (ProPSurfaceGroupDuality.gb i))
    (fun c => σ (ProPSurfaceGroupDuality.gx c)) hσ
  refine ⟨t, ⟨ht.1, ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (ProPSurfaceGroupDuality.ga i),
    fun i => ht'.2 (ProPSurfaceGroupDuality.gb i), fun c => ht'.2 (ProPSurfaceGroupDuality.gx c)⟩⟩
  rintro (i | i | c)
  · exact ht.2.1 i
  · exact ht.2.2.1 i
  · exact ht.2.2.2 c

def generatorFoxMatrix₂ {X : Ctx p} (M : Mod X) {g n : ℕ} (s : ProPSurfaceGroupDuality.Gen g n → M.V) :
    Matrix (ProPSurfaceGroupDuality.Gen g n) (Fin M.R) (padicIntMvPowerSeries p M.h) := Matrix.of fun t r => M.D (s t : X.F) r

theorem bd_eq_generatorFoxMatrix_mulVec {X : Ctx p} (M : Mod X) {g n : ℕ} (s : ProPSurfaceGroupDuality.Gen g n → M.V) (ψ : M.V →* (padicIntMvPowerSeries p M.h)ˣ)
    (hψ : ∀ v : M.V, (ψ v : padicIntMvPowerSeries p M.h) = th p (M.ab (v : X.F))) :
    ProPSurfaceGroupDuality.bd (ψ ∘ s) = generatorFoxMatrix₂ M s *ᵥ basisBoundary M := by
  funext t
  show (ψ (s t) : padicIntMvPowerSeries p M.h) - 1 = _
  rw [hψ, ← fox_fundamental_formula₂]
  rfl

theorem integralInversionRingHom_unit_eq_inv {X : Ctx p} (M : Mod X) (ψ : M.V →* (padicIntMvPowerSeries p M.h)ˣ)
    (hψ : ∀ v : M.V, (ψ v : padicIntMvPowerSeries p M.h) = th p (M.ab (v : X.F))) (v : M.V) :
    integralInversionRingHom (ψ v : padicIntMvPowerSeries p M.h) = ((ψ v)⁻¹ : (padicIntMvPowerSeries p M.h)ˣ) := by
  refine Units.eq_inv_of_mul_eq_one_left ?_
  rw [hψ, integralInversion_th, ← (BinomialCharacter.binomialCharacterProperties_holds p M.h).1, add_neg_cancel, (BinomialCharacter.binomialCharacterProperties_holds p M.h).2.1]

set_option maxHeartbeats 800000 in
theorem bf_equivariant_on_cycles (hNat : ProPSurfaceGroupDuality.NaturalityStatement p) (hC : ProPSurfaceGroupDuality.CoefficientProperties p) {X : Ctx p} (M : Mod X) {act : OpenInertiaAction p M.h}
    {U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)} (hP : Pair p X.ρ M.V act M.ab)
    (hD : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U)
    {g n : ℕ} (α β : Fin g → M.V) (y : Fin n → M.V) (hM : MarkSys p α β y)
    (hCu : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y) (s : ProPSurfaceGroupDuality.Gen g n → M.V) (hs : s = Sum.elim α (Sum.elim β y))
    (ψ : M.V →* (padicIntMvPowerSeries p M.h)ˣ) (hψ : ∀ v : M.V, (ψ v : padicIntMvPowerSeries p M.h) = th p (M.ab (v : X.F)))
    (hco : ∀ φ' : M.V → padicIntMvPowerSeries p M.h, ProPSurfaceGroupDuality.IsCoc ψ φ' → ∀ v : M.V, φ' v = ∑ r, M.D (v : X.F) r * φ' (M.b r))
    (N : Matrix (Fin M.R) (ProPSurfaceGroupDuality.Gen g n) (padicIntMvPowerSeries p M.h)) (hN : N * generatorFoxMatrix₂ M s = 1) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧ ∀ σ ∈ H,
      ∀ x x' : Fin M.R → padicIntMvPowerSeries p M.h, basisBoundary M ⬝ᵥ x = 0 → basisBoundary M ⬝ᵥ x' = 0 →
        (integralInversionRingHom ∘ auxiliaryActionDatum p act U σ x') ⬝ᵥ (moduleFormMatrix integralInversionRingHom (ψ ∘ s) N *ᵥ auxiliaryActionDatum p act U σ x) =
          inertiaCyclotomicCharVal p σ • openActionSubst p act σ ((integralInversionRingHom ∘ x') ⬝ᵥ (moduleFormMatrix integralInversionRingHom (ψ ∘ s) N *ᵥ x)) := by
  have hVo := M.ex.1
  have hab : ∀ i, IsHom p M.V fun y => M.ab y i := hP.2.2.1
  have : CompactSpace M.V := isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hVo).isCompact
  have hPV : ProP p M.V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p X.hyp.1.2.2.1 hVo
  have hPolynomialPresentation : ProPSurfaceGroupDuality.Pres p s := hs ▸ pres_of_markSys α β y hM
  have hψc : Continuous fun v : M.V => (ψ v : padicIntMvPowerSeries p M.h) := by
    simp only [hψ]
    exact continuous_of_isLocallyConstant_mk_pow fun k => isLocallyConstant_mk_binomialMonomial hab k
  obtain ⟨ey, H, hey, hey1, hHo, hH⟩ := exists_open_cusp_eq_conj_chi_pow X M.V hVo y hCu
  refine ⟨H ⊓ act.G, by rw [Subgroup.coe_inf]; exact hHo.inter act.G_open, inf_le_right,
    fun σ hσ x x' hx hx' => ?_⟩
  let σ' : X.H0 := ⟨σ, hP.1 hσ.2⟩
  have hk := hP.2.1 σ' hσ.2
  let e : MulAut M.V :=
    { toFun := fun v => ⟨X.ρ σ' v, (hk v).2 v.2⟩
      invFun := fun v => ⟨(X.ρ σ').symm v, (hk _).1 (by simp)⟩
      left_inv := fun v => by ext; simp
      right_inv := fun v => by ext; simp
      map_mul' := fun v w => by ext; simp }
  have hec : Continuous e :=
    ((X.hyp.1.2.2.2.2.1.comp (Continuous.prodMk_right σ')).comp continuous_subtype_val).subtype_mk _
  choose t ht using hH σ' hσ.1
  have hO : ProPSurfaceGroupDuality.Over p s (e ∘ s) (inertiaCyclotomicCharVal p σ) (Equiv.refl (Fin n)) (fun _ => inertiaCyclotomicCharVal p σ) t := by
    refine ⟨?_, ⟨ey, hey, fun c => by rw [hey1, hs]; rfl, fun c => ?_⟩, fun c => ?_, fun hn => ?_⟩
    · have := map_relG e.toMonoidHom s
      rw [hPolynomialPresentation.1, map_one] at this
      exact this
    · subst hs
      exact Subtype.ext (ht c)
    · rw [Finset.sum_eq_single c]
      · intro b hb hb'
        exact absurd (Finset.mem_filter.1 hb).2 hb'
      · intro h
        exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ c, rfl⟩)).elim
    · have := hM.1
      omega
  let θ : padicIntMvPowerSeries p M.h →+* padicIntMvPowerSeries p M.h := galoisSubstRingHom (openActionMatrix act) σ
  have hθ : ∀ f, θ f = openActionSubst p act σ f := fun f => (congrFun (openActionSubst_eq_galoisSubstRingHom act σ) f).symm
  have homv : ∀ z, auxiliaryActionDatum p act U σ z = U σ *ᵥ (θ ∘ z) := fun z => by
    unfold auxiliaryActionDatum
    congr 1
    exact funext fun r => (hθ _).symm
  have hcyc : ∀ z, ProPSurfaceGroupDuality.bd (ψ ∘ s) ⬝ᵥ (z ᵥ* N) = basisBoundary M ⬝ᵥ z := fun z => by
    rw [bd_eq_generatorFoxMatrix_mulVec M s ψ hψ, dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, hN, vecMul_one, dotProduct_comm]
  have hpush : ∀ z, ProPSurfaceGroupDuality.Push ψ (e ∘ s) (θ ∘ (z ᵥ* N)) s (auxiliaryActionDatum p act U σ z ᵥ* N) := by
    intro z φ hφ
    have e1 : φ ∘ s = generatorFoxMatrix₂ M s *ᵥ fun r => φ (M.b r) := funext fun j => hco φ hφ (s j)
    have e2 : φ ∘ (e ∘ s) = ((generatorFoxMatrix₂ M s).map θ * (U σ)ᵀ) *ᵥ fun r => φ (M.b r) := by
      funext j
      show φ (e (s j)) = _
      rw [hco φ hφ]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have := congrFun ((hD.2.2.2.2 σ' hσ.2 (s j) (s j).2).trans (homv _)) r
      refine this.trans ?_
      simp only [mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply, transpose_apply, generatorFoxMatrix₂, of_apply,
        Function.comp_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [e1, e2, homv]
    exact push_alg θ _ N hN _ _ _
  have hιdot : ∀ a b : ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p M.h, a ⬝ᵥ (integralInversionRingHom ∘ b) = integralInversionRingHom ((integralInversionRingHom ∘ a) ⬝ᵥ b) := by
    intro a b
    simp [dotProduct, integralInversion_involutive]
  have hpush' : ProPSurfaceGroupDuality.Push ψ⁻¹ (e ∘ s) (θ ∘ (integralInversionRingHom ∘ (x' ᵥ* N))) s (integralInversionRingHom ∘ (auxiliaryActionDatum p act U σ x' ᵥ* N)) := by
    intro φ hφ
    have hφ' : ProPSurfaceGroupDuality.IsCoc ψ (integralInversionRingHom ∘ φ) := by
      refine ⟨continuous_integralInversion.comp hφ.1, fun v w => ?_⟩
      simp only [Function.comp_apply]
      rw [hφ.2, map_add, map_mul, MonoidHom.inv_apply, ← integralInversionRingHom_unit_eq_inv M ψ hψ, integralInversion_involutive]
    have e3 : θ ∘ (integralInversionRingHom ∘ (x' ᵥ* N)) = integralInversionRingHom ∘ (θ ∘ (x' ᵥ* N)) := by
      funext j
      simp only [Function.comp_apply, hθ, substAction_comm_integralInversion]
    rw [e3, hιdot (φ ∘ (e ∘ s)) (θ ∘ (x' ᵥ* N)), hιdot (φ ∘ s) (auxiliaryActionDatum p act U σ x' ᵥ* N)]
    exact congrArg integralInversionRingHom (hpush x' _ hφ')
  have hw : ProPSurfaceGroupDuality.bd (ψ ∘ s)⁻¹ ⬝ᵥ (integralInversionRingHom ∘ (x' ᵥ* N)) = 0 := by
    have : ProPSurfaceGroupDuality.bd (ψ ∘ s)⁻¹ = integralInversionRingHom ∘ ProPSurfaceGroupDuality.bd (ψ ∘ s) := by
      funext j
      simp only [ProPSurfaceGroupDuality.bd, Function.comp_apply, map_sub, map_one, integralInversionRingHom_unit_eq_inv M ψ hψ, Pi.inv_apply]
    rw [hιdot, this]
    have e4 : integralInversionRingHom ∘ (integralInversionRingHom ∘ ProPSurfaceGroupDuality.bd (ψ ∘ s)) = ProPSurfaceGroupDuality.bd (ψ ∘ s) := funext fun j => integralInversion_involutive _
    rw [e4, hcyc, hx', map_zero]
  have key := ((hNat M.V g n s e (inertiaCyclotomicCharVal p σ) (Equiv.refl _) t hPV hPolynomialPresentation hec (Units.isUnit _) hO
    (padicIntMvPowerSeries p M.h) (hC.2 M.h).1 ψ hψc (padicIntMvPowerSeries p M.h) θ (ψ ∘ s)
    (by rw [map_relG, hPolynomialPresentation.1, map_one])
    (fun j => by rw [Function.comp_apply, hψ, hψ, hθ]; exact (binomialMonomial_action_eq_openActionSubst hP σ' hσ.2 (s j).2).symm)
    (x ᵥ* N) (integralInversionRingHom ∘ (x' ᵥ* N)) (by rw [hcyc, hx]) hw).2 _ _ (hpush x) hpush').2
  rw [dotProduct_formMatrix_mulVec_eq_bf, dotProduct_formMatrix_mulVec_eq_bf, key, hθ]

end
end AbsoluteGrothendieck.W71.Du
