import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.EtaTransport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.CuspSections

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology Matrix
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime GenusZeroDataExistAtEveryPrime ClassesOfPointAtEveryPrime LiftAtEveryPrime ClassDualityAtEveryPrime DualityThetaCompatibilityAtEveryPrime GenusZeroSectionGivesBlockAtEveryPrime KernelClassesInvariantAtEveryPrime
  StepsExistAtEveryPrime StepPropertiesAtEveryPrime DeepAtEveryPrime MultiplicityDropsAtEveryPrime FamilyContainsLevelAtEveryPrime TransportPreservesMultiplicityAtEveryPrime TransportsAndPairsExistAtEveryPrime NoUniversalUnramifiedNormAtEveryPrime CofinalityStatementAtEveryPrime LevelEtaRankOneAtEveryPrime IsChowAtEveryPrime AbelRelationGenusZeroAtEveryPrime ChowFormGenusZeroAtEveryPrime OldEtaComponentsGrowthBoundAtEveryPrime
open AbsoluteGrothendieck.TransportRankOne (latticeMapMatrix₂ iA)
open AbsoluteGrothendieck.TransportRankOne.Tra (inertiaConjEquiv κ_coe isCj_kappa isOpen_image_inertiaConjEquiv isOpen_preimage_inertiaConjEquiv isLocallyConstant_toZModPow_of_isHom₂ fin_castAdd_zero_eq₂ psh_eq psh_th continuous_padicInt_linearEquiv
  ab_conj_eq_of_isHom rowCombinationLinearMap vM_qM_padicInt_cast mapRescaleRingHom rescaleMap_es rescaleMap_C rescaleMap_X rescaleMap_injective rescaleMap_rescaleMap_symm hol_rescaleMap Th_map_rescaleMap coeff_rescaleMap
  onS_pshC onS_th_sub_one rankOneBaseCp_iota_eq₂ finrank_eq_of_semilinear_bijective hol_mulVec Th_mulVec_of_intertwines)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.TransportRankOne.S0 (gaussField_io_mem sz_theta_mem)
open AbsoluteGrothendieck.TransportRankOne.Te (fixes_subfield_of_fixes_generator)

theorem tr_gamma_cont_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1) :
    Continuous t.γ :=
  (AddMonoidHomClass.isometry_of_norm t.γ t.γ_norm).continuous

theorem closedTransport_gamma_mem_gaussField_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)
    {a : z.G.CC} (ha : a ∈ z.G.FF) : t.γ a ∈ z1.G.FF := by
  have hcl : IsClosed (z1.G.FF : Set z1.G.CC) := by
    rw [z1.G.FF_eq]; exact isClosed_closure
  have hS : IsClosed (t.γ ⁻¹' (z1.G.FF : Set z1.G.CC)) := hcl.preimage (tr_gamma_cont_atEveryPrime t)
  have hsub : (Subfield.closure ((z.G.C' : Set z.G.CC) ∪ Set.range z.G.θ) : Set z.G.CC) ⊆
      t.γ ⁻¹' (z1.G.FF : Set z1.G.CC) := by
    have : Subfield.closure ((z.G.C' : Set z.G.CC) ∪ Set.range z.G.θ) ≤
        z1.G.FF.comap t.γ.toRingHom := by
      rw [Subfield.closure_le]
      rintro c (hc | ⟨j, rfl⟩)
      · obtain ⟨b, rfl⟩ := (z.G.memIffMemRangeEmbedding c).1 hc
        show t.γ (z.G.io b) ∈ z1.G.FF
        rw [t.mapEmbeddingEqSmul]; exact gaussField_io_mem _ _
      · show t.γ (z.G.θ j) ∈ z1.G.FF
        rw [t.γ_θ]; exact sum_mem fun l _ => mul_mem (sz_theta_mem _ _) (gaussField_io_mem _ _)
    exact fun b hb => this hb
  have hFF : (z.G.FF : Set z.G.CC) ⊆ t.γ ⁻¹' (z1.G.FF : Set z1.G.CC) := by
    rw [z.G.FF_eq]; exact closure_minimal hsub hS
  exact hFF ha

theorem tr_P_spec_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (σ : z.G.De) (h : Eqv z.β x (σ.1 x)) :
    σ.1 x = x + z.β (z.P x σ) := by
  obtain ⟨a, ha⟩ := h
  have : z.β (z.P x σ) = σ.1 x - x :=
    Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩
  rw [this]; ring

theorem tr_beta_inj_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : Function.Injective z.β := fun a b h => by
  have hl := W71.Ch.pointMap_padicInt_linear (hC X M z).2.2.1
  refine sub_eq_zero.1 (tr_inj_atEveryPrime z hC ?_)
  rw [sub_eq_add_neg, hl.2.1, hl.2.2.1, h, add_neg_cancel]

theorem tr_eta_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) :
    ∀ (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (t : TrAtEveryPrime z z1) (x : z.G.CC),
      z.Cl x → ∀ i l, z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
        ∑ i0, ∑ k, z1.G.zp (t.y.q (Pi.single i0 1) i) * t.γ (z.eta x i0 k) * z1.G.io (t.N l k) := by
  intro X X1 M M1 z z1 t x hx i l
  have hH := W71.etaExistsUnique_holds₂ p
  have hN := W71.etaEmbeddingNaturality_holds p
  obtain ⟨hG, -, -, -, L, x0, F, hL, -, hiff, -⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  obtain ⟨⟨π, hπ⟩, hN2⟩ := hN (M.d + 1) (M1.d + 1) M.h z.G z1.G t.y.σ t.N t.γ.toRingHom t.γ_norm t.mapEmbeddingEqSmul t.γ_θ
  have hπ' : ∀ (τ : z1.G.De) (a : z.G.CC), t.γ ((π τ).1 a) = τ.1 (t.γ a) := hπ
  obtain ⟨hG0, hNeq⟩ := hN2 π hπ (z.P x) hG
  have hNeq' : ∀ (i : Fin M.h) (l : Fin (M1.d + 1)), z1.G.io (chi p t.y.σ) *
      z1.G.hy (fun τ => z.P x (π τ)) i l = ∑ k, t.γ (z.eta x i k) * z1.G.io (t.N l k) := hNeq
  obtain ⟨hG1, hlin⟩ := ((hH (M1.d + 1) M.h z1.G).2.1 (fun τ => z.P x (π τ)) hG0).2.2.2.1 M1.h
    t.y.q.toLinearMap
  have hlin' : ∀ (i : Fin M1.h) (k : Fin (M1.d + 1)), z1.G.hy (fun τ => t.y.q (z.P x (π τ))) i k =
      ∑ i', z1.G.zp (t.y.q (Pi.single i' 1) i) * z1.G.hy (fun τ => z.P x (π τ)) i' k := hlin
  have hcomp : ∀ τ : z1.G.De, (π τ).1 x0 = x0 →
      τ.1 (t.map x) - t.map x = z1.G.io (chi p t.y.σ) * t.γ (z.β (z.P x (π τ))) := by
    intro τ h1
    have hE : Eqv z.β x ((π τ).1 x) := (hiff (π τ)).1 (fixes_subfield_of_fixes_generator p z.G (π τ) hL h1)
    have hs := tr_P_spec_atEveryPrime z x (π τ) hE
    have hs0 : (π τ).1 (∑ j, z.G.θ j * z.G.io (t.a j)) = ∑ j, z.G.θ j * z.G.io (t.a j) :=
      (π τ).2.2 _ (sum_mem fun j _ => mul_mem (sz_theta_mem _ _) (gaussField_io_mem _ _))
    unfold ClosedSurfaceGroupGalois.L0.TrAtEveryPrime.map
    rw [map_mul, τ.2.2 _ (gaussField_io_mem _ _), ← hπ', map_add (π τ).1, hs, hs0]
    simp only [map_add]
    ring
  have hEv : z1.G.HoldsOnOpenGaussSubgroup fun τ => z1.P (t.map x) τ = t.y.q (z.P x (π τ)) := by
    refine ⟨{t.γ x0}, ?_, ?_⟩
    · intro s hs
      rw [Finset.mem_singleton] at hs
      subst hs
      refine ⟨F.map t.γ.toRingHom, (hL.1.map _).ne_zero, fun n => ?_, ?_⟩
      · rw [Polynomial.coeff_map]; exact closedTransport_gamma_mem_gaussField_atEveryPrime t (hL.2.1 n).1
      · show (F.map t.γ.toRingHom).eval (t.γ.toRingHom x0) = 0
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hL.2.2.1, map_zero]
    · intro τ hτ
      have h0 : t.γ ((π τ).1 x0) = t.γ x0 := by
        rw [hπ']; exact hτ _ (Finset.mem_singleton_self _)
      have h1 : (π τ).1 x0 = x0 := t.γ.injective h0
      have hc := hcomp τ h1
      have hspec : z1.β (z1.P (t.map x) τ) = τ.1 (t.map x) - t.map x :=
        Classical.epsilon_spec (p := fun a => z1.β a = τ.1 (t.map x) - t.map x)
          ⟨t.y.q (z.P x (π τ)), by rw [tr_beta_atEveryPrime t, hc]⟩
      apply tr_beta_inj_atEveryPrime hC z1
      rw [hspec, hc, tr_beta_atEveryPrime t]
  have hgerm := ((hH (M1.d + 1) M1.h z1.G).2.1 (fun τ => t.y.q (z.P x (π τ))) hG1).2.1
    (z1.P (t.map x)) hEv
  show z1.G.io (chi p t.y.σ) * z1.G.hy (z1.P (t.map x)) i l = _
  rw [hgerm.2, hlin', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  rw [mul_left_comm, hNeq', Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
