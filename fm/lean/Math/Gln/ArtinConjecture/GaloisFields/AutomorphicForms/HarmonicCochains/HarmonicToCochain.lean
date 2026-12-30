import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.TwistExponentChainMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.SatakeParametersUnitary
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.Injective
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem ArtinGalois.HarmonicFormComparison.cochainOfHarmonic_holds : ArtinGalois.HarmonicFormComparison.CochainOfHarmonic := by
  unfold ArtinGalois.HarmonicFormComparison.CochainOfHarmonic
  intro B D j wt V _ _ σ ρi U Uw S f A hn M ι ev Yf tw i hr hP ω y hy hT
  obtain ⟨hH, -, ha, hI, hEv, hY, hTw, hcm, hRep⟩ := hP
  obtain ⟨-, hwt, hE, hL, hS, hreg, hSat, -⟩ := hH
  refine ⟨fun X hX => ω.2.1 X hX, fun X ℓ => ?_, ω.2.2.2.1, ω.2.2.2.2⟩
  by_cases hV : ∃ v : V, v ≠ 0
  swap
  · have h0 : (fun x => ℓ ((ω : Alt D V i) X x)) = 0 := funext fun x => by
      rw [not_not.1 (not_exists.1 hV ((ω : Alt D V i) X x)), map_zero]; rfl
    rw [h0]
    exact Submodule.zero_mem _
  obtain ⟨v, hv⟩ := hV
  have htw := ArtinGaloisProofs.CochainRepresentationModel.pin hwt hE hL ha hI hEv hY hTw hcm v hv
  let W : Submodule ℂ (RamanujanSelberg.G D.K D.N → V) := ⨅ l : Module.Dual ℂ V, (SatakeSpan (hn ▸ f.φ)).comap (l.compLeft (RamanujanSelberg.G D.K D.N))
  suffices hW : ∀ X, (ω : Alt D V i) X ∈ W from Submodule.mem_iInf _ |>.1 (hW X) ℓ
  intro X
  have key : W.mkQ.compAlternatingMap (ω : Alt D V i) = 0 := by
    refine ArtinGaloisProofs.CartanDecompositionInjectivity.alt_zero _ Yf (fun Z => ∀ κ, Z (ArtinGalois.HarmonicFormComparison.cj D κ) = Z κ)
      (fun X hX => by rw [LinearMap.compAlternatingMap_apply, ω.2.1 X hX, map_zero])
      (fun Z => ArtinGaloisProofs.CartanDecompositionInjectivity.decomp hY hI Z) fun P hP => ?_
    rw [LinearMap.compAlternatingMap_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_iInf]
    intro l
    set F := (ω : Alt D V i) (fun m => Yf (P.orderEmbOfFin hP m)) with hF
    let E := LinearEquiv.ofBijective ev hEv.1
    have hb : ∀ b, (fun g => ev (F g) b) ∈ SatakeSpan (hn ▸ f.φ) := fun b => by
      have e : (fun g => ev (F g) b) =
          fun g => ArtinGaloisProofs.CochainRepresentationModel.entry M (hr y) (P, b) ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm (ι.symm g)) := by
        funext g
        obtain ⟨x, rfl⟩ := ι.surjective g
        have h1 := congrFun (congrFun hT x) (P, b)
        simp only [ArtinGalois.HarmonicFormComparison.TfQ, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hP] at h1
        unfold ArtinGaloisProofs.CochainRepresentationModel.entry
        rw [MulEquiv.symm_apply_apply, ContinuousMulEquiv.apply_symm_apply, ← h1, htw, ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃,
          Complex.cpow_neg, Complex.ofReal_cpow (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le, Complex.ofReal_div, Complex.ofReal_ofNat,
          inv_mul_cancel_left₀ (Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne')))]
      rw [e]
      exact ArtinGaloisProofs.CochainRepresentationModel.comp_eH_symm_mem_sp ι hI f hn hS hreg hSat _ (ArtinGaloisProofs.CochainRepresentationModel.entry_fin hRep hy (P, b))
    have e : l.compLeft (RamanujanSelberg.G D.K D.N) F =
        ∑ b, l (E.symm (Pi.single b 1)) • fun g => ev (F g) b := by
      funext g
      rw [Finset.sum_apply]
      show l (F g) = _
      conv_lhs => rw [← E.symm_apply_apply (F g), pi_eq_sum_univ' (E (F g))]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    rw [Submodule.mem_comap, e]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hb b)
  have := congrArg (fun η => η X) key
  simpa [Submodule.Quotient.mk_eq_zero] using this
