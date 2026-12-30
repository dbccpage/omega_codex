import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.JacobianMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Assembly.LocalData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Abelianisation.Forms

set_option autoImplicit false

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Comp
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.T0
  AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : SurfaceGroupLiftData p}

theorem exists_abelianisation_inclusion_coords (M M' : OpenSubgroupAugmentationModule X) (hV : M'.V ≤ M.V) :
    ∃ π : Fin M'.h → Fin M.h → ℤ_[p], ∀ z ∈ M'.V, M.ab z = ∑ i, M'.ab z i • π i := by
  have hab := M.pair.2.2.1
  have hl : ∀ j, IsHom p M'.V fun z => M.ab z j := fun j =>
    ⟨(hab j).1.mono hV, fun x hx y hy => (hab j).2 _ (hV hx) _ (hV hy)⟩
  choose π hπ using fun j => exists_padicHom_eq_sum_ab_mul M'.pair.2.2.1 M'.pair.2.2.2.1 M'.full (hl j)
  refine ⟨fun i j => π j i, fun z hz => funext fun j => ?_⟩
  rw [hπ j z hz, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]

def inclusionMatrix (M M' : OpenSubgroupAugmentationModule X) : Matrix (Fin M.R) (Fin M'.R) (padicIntMvPowerSeries p M.h) :=
  Matrix.of fun r l => M.D (M'.b l : X.Ph) r

theorem pushforward_single₂ {h h' R : ℕ} (π : Fin h → Fin h' → ℤ_[p]) (r : Fin R) :
    (fun r' : Fin R => binomialSubstRingHom π ((Pi.single (Fin.castAdd 0 r) (1 : padicIntMvPowerSeries p h) : Fin (R + 0) → _) r')) =
      Pi.single r 1 := by
  funext r'
  rcases eq_or_ne r' r with rfl | hr
  · simp [Fin.castAdd]
  · rw [Pi.single_eq_of_ne (show r' ≠ Fin.castAdd 0 r from hr), map_zero, Pi.single_eq_of_ne hr]

theorem derivation_eq_inclusionMatrix_mulVec (M M' : OpenSubgroupAugmentationModule X) (hV : M'.V ≤ M.V) (π : Fin M'.h → Fin M.h → ℤ_[p])
    (hπ : ∀ z ∈ M'.V, M.ab z = ∑ i, M'.ab z i • π i) :
    ∀ y ∈ M'.V.comap X.pr, M.D y = (inclusionMatrix M M').mulVec fun r => binomialSubstRingHom π (M'.D y r) := by
  intro y hy
  funext l
  have hF := M.foxDerivationMatrix
  have hF' := M'.foxDerivationMatrix
  have hm : ∀ v : M'.V.comap X.pr, (v : X.Ph) ∈ M.V.comap X.pr := fun v => hV v.2
  have hcont : Continuous fun v : M'.V.comap X.pr => (⟨v, hm v⟩ : M.V.comap X.pr) :=
    continuous_subtype_val.subtype_mk _
  refine crossedMap_ext_of_basis (p := p) (h := M.h) M'.free (a := fun v : M'.V.comap X.pr => M.ab (X.pr v))
    (fun v u => by
      show M.ab (X.pr ((v : X.Ph) * u)) = _
      rw [map_mul]; exact ab_map_mul_of_isHom M.pair.2.2.1 (hm v) (hm u))
    (fun k => (AbsoluteGrothendieck.TransportRankOne.Tra.isLocallyConstant_toZModPow_of_isHom₂ (isHom_module_ab_comp_pr M) k).comp_continuous hcont)
    (E1 := fun v : M'.V.comap X.pr => M.D v l)
    (E2 := fun v : M'.V.comap X.pr => (inclusionMatrix M M').mulVec (fun r => binomialSubstRingHom π (M'.D (v : X.Ph) r)) l)
    (fun v u => by
      show M.D ((v : X.Ph) * u) l = _
      rw [hF.1 _ (hm v) _ (hm u)]; rfl)
    (fun v u => by
      show (inclusionMatrix M M').mulVec (fun r => binomialSubstRingHom π (M'.D ((v : X.Ph) * u) r)) l = _
      rw [hF'.1 _ v.2 _ u.2]
      have e : (fun r => binomialSubstRingHom π ((M'.D (v : X.Ph) + th p (M'.ab (X.pr v)) • M'.D (u : X.Ph)) r)) =
          (fun r => binomialSubstRingHom π (M'.D (v : X.Ph) r)) +
            th p (M.ab (X.pr v)) • fun r => binomialSubstRingHom π (M'.D (u : X.Ph) r) := by
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, binomialSubstRingHom_binomialMonomial]
        rw [hπ _ v.2]
      rw [e, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl)
    (fun k => (hF.2.2.2.1 k l).comp_continuous hcont)
    (fun k => by
      have hsub : padicSeriesMaximalIdeal p M'.h ^ k ≤ (padicSeriesMaximalIdeal p M.h ^ k).comap (binomialSubstRingHom π) := fun f hf => binomialSubstRingHom_mem_pow _ k hf
      have e : (fun v : M'.V.comap X.pr => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k)
          ((inclusionMatrix M M').mulVec (fun r => binomialSubstRingHom π (M'.D (v : X.Ph) r)) l)) =
          (fun x : Fin M'.R → padicIntMvPowerSeries p M'.h ⧸ padicSeriesMaximalIdeal p M'.h ^ k =>
            ∑ r, Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (inclusionMatrix M M' l r) *
              Ideal.quotientMap (padicSeriesMaximalIdeal p M.h ^ k) (binomialSubstRingHom π) hsub (x r)) ∘
          fun v : M'.V.comap X.pr => fun r => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M'.h ^ k) (M'.D (v : X.Ph) r) := by
        funext v
        simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, Ideal.quotientMap_mk]
      rw [e]
      exact (isLocallyConstant_pi_fin fun r => hF'.2.2.2.1 k r).comp _)
    (fun r => by
      show M.D ((M'.b r : M'.V.comap X.pr) : X.Ph) l =
        (inclusionMatrix M M').mulVec (fun r' => binomialSubstRingHom π (M'.D ((M'.b r : M'.V.comap X.pr) : X.Ph) r')) l
      rw [hF'.2.1 r, pushforward_single₂, Matrix.mulVec_single_one]; rfl)
    ⟨y, hy⟩

theorem exists_abelianisation_eq_single (M M' : OpenSubgroupAugmentationModule X) (π : Fin M'.h → Fin M.h → ℤ_[p])
    (hπ : ∀ z ∈ M'.V, M.ab z = ∑ i, M'.ab z i • π i) (i : Fin M'.h) :
    ∃ v ∈ M'.V, M'.ab v = Pi.single i 1 ∧ M.ab v = π i := by
  obtain ⟨v, hv, e⟩ := M'.pair.2.2.2.1 (Pi.single i 1)
  refine ⟨v, hv, e, ?_⟩
  rw [hπ v hv, e, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp)]
  simp

theorem inclusion_coords_equivariant (M M' : OpenSubgroupAugmentationModule X) (hV : M'.V ≤ M.V) (π : Fin M'.h → Fin M.h → ℤ_[p])
    (hπ : ∀ z ∈ M'.V, M.ab z = ∑ i, M'.ab z i • π i) (τ : padicInertiaSubgroup p) (h1 : τ ∈ M.act.G) (h2 : τ ∈ M'.act.G)
    (i : Fin M'.h) : ∑ j, openActionMatrixEntry p M'.act τ i j • π j = acZ p M.act τ (π i) := by
  obtain ⟨v, hv, e, e'⟩ := exists_abelianisation_eq_single M M' π hπ i
  let s : X.H0 := ⟨τ, M.pair.1 h1⟩
  rw [← e', ← Abelianisation.abelianisation_action_equivariant M.pair s h1 (hV hv), hπ _ ((M'.pair.2.1 s h2 v).2 hv), Abelianisation.abelianisation_action_equivariant M'.pair s h2 hv, e]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp [acZ, Pi.single_apply, s]

theorem inclusionMatrix_mul_action (M M' : OpenSubgroupAugmentationModule X) (hV : M'.V ≤ M.V) (π : Fin M'.h → Fin M.h → ℤ_[p])
    (hπ : ∀ z ∈ M'.V, M.ab z = ∑ i, M'.ab z i • π i) (τ : padicInertiaSubgroup p) (h1 : τ ∈ M.act.G) (h2 : τ ∈ M'.act.G) :
    inclusionMatrix M M' * (M'.U τ).map (binomialSubstRingHom π) = M.U τ * (inclusionMatrix M M').map (openActionSubst p M.act τ) := by
  let s : X.H0 := ⟨τ, M.pair.1 h1⟩
  ext1 r l
  have hb : X.ρt s (M'.b l : X.Ph) ∈ M'.V.comap X.pr := by
    show X.pr _ ∈ M'.V
    rw [X.lift.2.2.2.2.2.2.2.1 s]
    exact (M'.pair.2.1 s h2 _).2 (M'.b l).2
  have e1 := congrFun (derivation_eq_inclusionMatrix_mulVec M M' hV π hπ _ hb) r
  have e2 : M'.D (X.ρt s (M'.b l : X.Ph)) = fun k => M'.U τ k l := by
    rw [M'.foxDerivationMatrix.2.2.2.2 s h2 _ (M'.b l).2, M'.foxDerivationMatrix.2.1 l]
    have e : (fun r' : Fin M'.R => openActionSubst p M'.act τ
        ((Pi.single (Fin.castAdd 0 l) (1 : padicIntMvPowerSeries p M'.h) : Fin (M'.R + 0) → _) r')) = Pi.single l 1 :=
      (funext fun r' => (binomialSubstRingHom_apply _ _).symm).trans (pushforward_single₂ (openActionMatrixEntry p M'.act τ) l)
    exact (congrArg (M'.U τ).mulVec e).trans (Matrix.mulVec_single_one _ _)
  rw [e2, M.foxDerivationMatrix.2.2.2.2 s h1 _ (hV (M'.b l).2)] at e1
  exact e1.symm

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Comp
