import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.SymmetryEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.SemilinearMatrices

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Matrix
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr GenusZeroDataExist ClassesOfPoint Lift ClassDuality DualityThetaCompatibility GenusZeroSectionGivesBlock KernelClassesInvariant
  StepsExist StepProperties Deep MultiplicityDrops FamilyContainsLevel TransportPreservesMultiplicity TransportsAndPairsExist NoUniversalUnramifiedNorm CofinalityStatement LevelEtaRankOne IsChow AbelRelationGenusZero ChowFormGenusZero OldEtaComponentsGrowthBound
open AbsoluteGrothendieck.TransportRankOne (latticeMapMatrix₂ iA)
open AbsoluteGrothendieck.TransportRankOne.Tra (inertiaConjEquiv κ_coe isCj_kappa isOpen_image_inertiaConjEquiv isOpen_preimage_inertiaConjEquiv isLocallyConstant_toZModPow_of_isHom₂ fin_castAdd_zero_eq₂ psh_eq psh_th continuous_padicInt_linearEquiv
  ab_conj_eq_of_isHom rowCombinationLinearMap vM_qM_padicInt_cast mapRescaleRingHom rescaleMap_es rescaleMap_C rescaleMap_X rescaleMap_injective rescaleMap_rescaleMap_symm hol_rescaleMap Th_map_rescaleMap coeff_rescaleMap
  onS_pshC onS_th_sub_one rankOneBaseCp_iota_eq₂ finrank_eq_of_semilinear_bijective hol_mulVec Th_mulVec_of_intertwines)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {A A1 B B1 α α1 : Type} [CommRing A] [CommRing A1] [CommRing B] [CommRing B1] {R R1 : ℕ}

structure tr_Inv (ψ : A →+* A1) (I : Set α) (D : α → Fin R → A) (I1 : Set α1) (D1 : α1 → Fin R1 → A1)
    (Φ : Matrix (Fin R1) (Fin R) A1) (Φ' : Matrix (Fin R) (Fin R1) A1) : Prop where
  m1 : ∀ y ∈ I, ∃ a ∈ I1, ∃ b ∈ I1, Φ *ᵥ (fun r => ψ (D y r)) = D1 a - D1 b
  m2 : ∀ y ∈ I1, ∃ a ∈ I, ∃ b ∈ I, Φ' *ᵥ D1 y = (fun r => ψ (D a r)) - fun r => ψ (D b r)
  m3 : ∀ r, ∃ a ∈ I1, Pi.single r 1 - Φ *ᵥ (fun i => Φ' i r) = D1 a
  m4 : ∀ r, ∃ a ∈ I, Pi.single r 1 - Φ' *ᵥ (fun i => Φ i r) = fun r => ψ (D a r)

theorem tr_span_map {P : A →+* A1} (F : (Fin R → A) →ₛₗ[P] (Fin R1 → A1)) {s : Set (Fin R → A)}
    {N : Submodule A1 (Fin R1 → A1)} (h : ∀ v ∈ s, F v ∈ N) {v : Fin R → A} (hv : v ∈ Submodule.span A s) :
    F v ∈ N := (Submodule.span_le (p := N.comap F)).2 h hv

theorem tr_one_mod (k : A →+* A1) {Φ : Matrix (Fin R1) (Fin R) A} {Φ' : Matrix (Fin R) (Fin R1) A}
    {N : Submodule A1 (Fin R1 → A1)}
    (h : ∀ r, (fun i => k ((Pi.single r 1 - Φ *ᵥ (fun i => Φ' i r) : Fin R1 → A) i)) ∈ N) (w : Fin R1 → A1) :
    Φ.map k *ᵥ (Φ'.map k *ᵥ w) - w ∈ N := by
  have := N.neg_mem (N.sum_mem (t := Finset.univ) fun r _ => N.smul_mem (w r) (h r))
  convert this using 1
  funext i
  simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, mul_sub,
    Finset.sum_sub_distrib, Pi.single_apply, apply_ite k, map_one, map_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
    Finset.mul_sum, neg_sub]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tr_base {ψ : A →+* A1} {I : Set α} {D : α → Fin R → A} {I1 : Set α1} {D1 : α1 → Fin R1 → A1}
    {Φ : Matrix (Fin R1) (Fin R) A1} {Φ' : Matrix (Fin R) (Fin R1) A1} (h : tr_Inv ψ I D I1 D1 Φ Φ')
    (k : A →+* B) (k1 : A1 →+* B1) (Γ : B →+* B1) (Γ' : B1 →+* B) (g1 : ∀ a, Γ (Γ' a) = a) (g2 : ∀ a, Γ' (Γ a) = a)
    (hk : ∀ f, k1 (ψ f) = Γ (k f)) (N : Submodule B (Fin R → B)) (N1 : Submodule B1 (Fin R1 → B1))
    (hN : N = Submodule.span B ((fun y r => k (D y r)) '' I))
    (hN1 : N1 = Submodule.span B1 ((fun y r => k1 (D1 y r)) '' I1)) :
    (∀ w, tr_G Γ (Φ.map k1) w ∈ N1 ↔ w ∈ N) ∧
      ∀ w1, tr_G Γ (Φ.map k1) (fun r => Γ' ((Φ'.map k1 *ᵥ w1) r)) - w1 ∈ N1 := by
  have mem : ∀ a ∈ I, (fun r => k (D a r)) ∈ N := fun a ha => hN ▸ Submodule.subset_span ⟨a, ha, rfl⟩
  have mem1 : ∀ a ∈ I1, (fun r => k1 (D1 a r)) ∈ N1 := fun a ha => hN1 ▸ Submodule.subset_span ⟨a, ha, rfl⟩
  refine ⟨fun w => ⟨fun hw => ?_, fun hw => ?_⟩, fun w1 => ?_⟩
  · have e : ∀ f, (Γ'.comp k1) (ψ f) = k f := fun f => by rw [RingHom.comp_apply, hk, g2]
    have a1 : tr_G Γ' (Φ'.map (Γ'.comp k1)) (tr_G Γ (Φ.map k1) w) ∈ N := by
      refine tr_span_map _ ?_ (hN1 ▸ hw)
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, ha, b, hb, e2⟩ := h.m2 y hy
      convert N.sub_mem (mem a ha) (mem b hb) using 1
      funext i
      have := congrArg (Γ'.comp k1) (congrFun e2 i)
      rw [RingHom.map_mulVec, Pi.sub_apply, map_sub, e, e] at this
      exact this
    have a2 := tr_one_mod (Γ'.comp k1) (Φ := Φ') (Φ' := Φ) (N := N) (fun r => by
      obtain ⟨a, ha, e2⟩ := h.m4 r
      simp only [e2, e]
      exact mem a ha) w
    have a3 : (fun r => Γ' (tr_G Γ (Φ.map k1) w r)) = Φ.map (Γ'.comp k1) *ᵥ w := funext fun r => by
      simp only [tr_G_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, g2, Matrix.map_apply, RingHom.comp_apply]
    rw [tr_G_apply, a3] at a1
    simpa using N.sub_mem a1 a2
  · refine tr_span_map _ ?_ (hN ▸ hw)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb, e2⟩ := h.m1 y hy
    convert N1.sub_mem (mem1 a ha) (mem1 b hb) using 1
    funext i
    have := congrArg k1 (congrFun e2 i)
    rw [RingHom.map_mulVec, Pi.sub_apply, map_sub] at this
    simp only [tr_G_apply, ← hk]
    exact this
  · simp only [tr_G_apply, g1]
    refine tr_one_mod k1 (fun r => ?_) w1
    obtain ⟨a, ha, e2⟩ := h.m3 r
    rw [e2]
    exact mem1 a ha
end

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
