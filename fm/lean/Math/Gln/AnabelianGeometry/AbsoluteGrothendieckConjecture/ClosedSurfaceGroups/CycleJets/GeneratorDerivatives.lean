import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.CrossedMapAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.FormEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W71.Du
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}
  {b : Fin R → V} {D : F → Fin R → padicIntMvPowerSeries p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}

omit [IsTopologicalGroup F] in
theorem foxDerivationMatrix_cocycle (hP : Pair p ρ V act ab) (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U)
    (φ : Fin R → padicIntMvPowerSeries p h) : ProPSurfaceGroupDuality.IsCoc (groupLikeCharacter hP) fun v : V => ∑ r, D v r * φ r := by
  refine ⟨continuous_of_isLocallyConstant_mk_pow fun k => ?_, fun v w => ?_⟩
  · have hl : IsLocallyConstant fun v : V => fun r : Fin R =>
        Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (v : F) r) := isLocallyConstant_pi_fin fun r => hD.2.2.2.1 k r
    have := hl.comp (fun x => ∑ r, x r * Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (φ r))
    convert this using 1
    funext v
    simp only [Function.comp_apply, map_sum, map_mul]
  · have e : D ((v : F) * w) = D v + th p (ab v) • D w := hD.1 v v.2 w w.2
    show ∑ r, D ((v : F) * w) r * φ r = ∑ r, D (v : F) r * φ r + groupLikeCharacter hP v * ∑ r, D (w : F) r * φ r
    rw [e, groupLikeCharacter_val]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]

omit [IsTopologicalGroup F] in
theorem foxDerivationMatrix_cocycle_variant (hP : Pair p ρ V act ab) (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U)
    (r : Fin R) : ProPSurfaceGroupDuality.IsCoc (groupLikeCharacter hP) fun v : V => D v r := by
  have := foxDerivationMatrix_cocycle hP hD (Pi.single r 1)
  simpa [Pi.single_apply] using this

omit [IsTopologicalGroup F] in
theorem cycleJet_cb (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) (φ : Fin R → padicIntMvPowerSeries p h) (r : Fin R) :
    ∑ r', D (b r) r' * φ r' = φ r := by
  have e : D (b r) = Pi.single r 1 := hD.2.1 r
  rw [e]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem cycleJet_co (hb : IsFreeProPBasis p V R b) (hP : Pair p ρ V act ab)
    (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) (φ : V → padicIntMvPowerSeries p h)
    (hφ : ProPSurfaceGroupDuality.IsCoc (groupLikeCharacter hP) φ) (v : V) : φ v = ∑ r, D v r * φ (b r) :=
  (crossedMap_ext_of_basis hb (a := fun v : V => ab (v : F)) (fun v w => abelianCoords_mul hP.2.2.1 v.2 w.2)
    (fun k => isLocallyConstant_pi_fin fun j => (isLocallyConstant_toZModPow₃ k).comp_continuous (hP.2.2.1 j).1.domRestrict)
    (foxDerivationMatrix_cocycle hP hD _).2 hφ.2 (fun k => isLocallyConstant_mk_maximalIdeal_pow (foxDerivationMatrix_cocycle hP hD _).1 k) (fun k => isLocallyConstant_mk_maximalIdeal_pow hφ.1 k)
    (fun r => cycleJet_cb hD _ r) v).symm

theorem cycleJet_co' (hb : IsFreeProPBasis p V R b) (hP : Pair p ρ V act ab)
    (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) (φ : V → padicIntMvPowerSeries p h)
    (hφ : ProPSurfaceGroupDuality.IsCoc (groupLikeCharacter hP)⁻¹ φ) (v : V) : φ v = ∑ r, φ (b r) * integralInversionRingHom (D v r) := by
  have h1 : ProPSurfaceGroupDuality.IsCoc (groupLikeCharacter hP) (integralInversionRingHom ∘ φ) := by
    refine ⟨continuous_integralInversion.comp hφ.1, fun v w => ?_⟩
    simp only [Function.comp_apply]
    rw [hφ.2, map_add, map_mul, inv_character_val_eq_th_neg, integralInversion_th, neg_neg, groupLikeCharacter_val]
  have := congrArg integralInversionRingHom (cycleJet_co hb hP hD _ h1 v)
  simp only [Function.comp_apply, integralInversion_involutive, map_sum, map_mul] at this
  rw [this]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

theorem cycleJet_fund (hb : IsFreeProPBasis p V R b) (hP : Pair p ρ V act ab)
    (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) (v : V) :
    (groupLikeCharacter hP v : padicIntMvPowerSeries p h) - 1 = ∑ r, D v r * (th p (ab (b r)) - 1) :=
  cycleJet_co hb hP hD (fun v => (groupLikeCharacter hP v : padicIntMvPowerSeries p h) - 1)
    ⟨(continuous_groupLikeCharacter hP).sub continuous_const, fun v w => by simp only [map_mul, Units.val_mul]; ring⟩ v

theorem cycleJet_split [CompactSpace V] [T2Space F] [TotallyDisconnectedSpace F] (hPV : ProP p V)
    (hb : IsFreeProPBasis p V R b) (hP : Pair p ρ V act ab)
    (hD : IsFoxDerivationMatrix (R := R) (m := 0) p ρ V V act ab b Fin.elim0 D U) {g n : ℕ} (s : ProPSurfaceGroupDuality.Gen g n → V)
    (hs : ProPSurfaceGroupDuality.Pres p s) (hn : 1 ≤ n) :
    (∀ r, ∑ t, D (s t) r * ProPSurfaceGroupDuality.rho (groupLikeCharacter hP ∘ s) t = 0) ∧
      ∀ m : Fin R → padicIntMvPowerSeries p h, ∃ k : ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p h, ∀ r, m r = ∑ t, D (s t) r * k t := by
  obtain ⟨hL1, hL2⟩ := ProPSurfaceGroupDuality.cuspGroupConditionsImply_holds p V g n s hPV hs (padicIntMvPowerSeries p h) ((ProPSurfaceGroupDuality.coefficientProperties_holds p).2 h).1 (groupLikeCharacter hP)
    (continuous_groupLikeCharacter hP)
  have hrel : ProPSurfaceGroupDuality.surfaceRelator₄ (groupLikeCharacter hP ∘ s) = 1 := by rw [map_relG, hs.1, map_one]
  obtain ⟨hfox, -, hunit, -⟩ := ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ (padicIntMvPowerSeries p h) g n (groupLikeCharacter hP ∘ s) hrel
  have h1 : ∀ r, ∑ t, D (s t) r * ProPSurfaceGroupDuality.rho (groupLikeCharacter hP ∘ s) t = 0 := by
    intro r
    have := hL1 _ (foxDerivationMatrix_cocycle_variant hP hD r)
    rw [hfox] at this
    exact this
  have h2 : ∀ a : ProPSurfaceGroupDuality.Gen g n → padicIntMvPowerSeries p h, ∑ t, a t * ProPSurfaceGroupDuality.rho (groupLikeCharacter hP ∘ s) t = 0 →
      ∃ φ : Fin R → padicIntMvPowerSeries p h, ∀ t, a t = ∑ r, D (s t) r * φ r := by
    intro a ha
    obtain ⟨φ', ⟨hφ', hφs⟩, -⟩ := hL2 a (by rw [hfox]; exact ha)
    refine ⟨fun r => φ' (b r), fun t => ?_⟩
    rw [← congrFun hφs t]
    exact cycleJet_co hb hP hD φ' hφ' _
  have h3 : ∀ φ : Fin R → padicIntMvPowerSeries p h, (∀ t, ∑ r, D (s t) r * φ r = 0) → φ = 0 := by
    intro φ hφ
    have h0 : ProPSurfaceGroupDuality.IsCoc (groupLikeCharacter hP) (fun _ => (0 : padicIntMvPowerSeries p h)) := ⟨continuous_const, fun v w => by simp⟩
    obtain ⟨φ0, -, hu⟩ := hL2 0 (by rw [hfox]; simp)
    have e1 := hu _ ⟨foxDerivationMatrix_cocycle hP hD φ, funext fun t => hφ t⟩
    have e2 := hu (fun _ => 0) ⟨h0, rfl⟩
    funext r
    exact (cycleJet_cb hD φ r).symm.trans (congrFun (e1.trans e2.symm) (b r))
  obtain ⟨N, -, -, hN, -⟩ := split_exact_identities_of_unimodular_ker (fun t r => D (s t) r) (ProPSurfaceGroupDuality.rho (groupLikeCharacter hP ∘ s))
    (ProPSurfaceGroupDuality.gx ⟨0, hn⟩) (hunit _) h1 h2 h3
  refine ⟨h1, fun m => ⟨fun t => ∑ r', m r' * N r' t, fun r => ?_⟩⟩
  have : ∑ t, D (s t) r * ∑ r', m r' * N r' t = ∑ r', m r' * ∑ t, N r' t * D (s t) r := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  simp [hN]

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
