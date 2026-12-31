import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.UnfoldedIntegrand
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate Pointwise
noncomputable section
namespace ArtinGaloisProofs.PeriodUnfolding
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding Matrix

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem inner (g : GlobalChoices k) (d : UnfoldingMeasureData g N) (hd : d.IsAdmissibleMeasureData) (ψ : RamanujanSelberg.G k N → ℂ) (hψc : Continuous ψ)
    (hψi : ∀ γ ∈ RationalGeneralLinear k N, ∀ x, ψ (γ * x) = ψ x)
    (hper : ∀ y (a b : ℝ), 0 < a → ∫ h in d.DF ∩ {h | a ≤ ab h ∧ ab h ≤ b}, ψ (h * y) ∂d.μF = 0)
    (S₀ : Set (RamanujanSelberg.G k N)) (hS₀m : MeasurableSet S₀)
    (hS₀ : ∀ y, ∃! γ : ↥(RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N), γ.1 * y ∈ S₀) (x : RamanujanSelberg.G k N) :
    ∫ h, (S₀ ∩ determinantSlab₂).indicator ψ (h * x) ∂d.μF = 0 := by
  obtain ⟨-, -, -, hl, hfd, -⟩ := hd
  have := cnt (RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) inf_le_left
  have : SMulInvariantMeasure ↥(RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) (RamanujanSelberg.G k N) d.μF := ⟨fun γ s hs => by
    show d.μF ((fun y => γ.1 * y) ⁻¹' s) = d.μF s
    rw [← Measure.map_apply (measurable_const_mul γ.1) hs, (hl γ.1 γ.2.2).1]⟩
  have hsm : MeasurableSet (determinantSlab₂ : Set (RamanujanSelberg.G k N)) :=
    ((isClosed_Ici.preimage ab_cont).inter (isClosed_Iic.preimage ab_cont)).measurableSet
  have hA : MeasurableSet {h : RamanujanSelberg.G k N | h * x ∈ S₀} := measurable_mul_const x hS₀m
  have hB : MeasurableSet {h : RamanujanSelberg.G k N | h * x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N))} := measurable_mul_const x hsm
  have hEfd : IsFundamentalDomain ↥(RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) {h : RamanujanSelberg.G k N | h * x ∈ S₀} d.μF := by
    refine fd_sec _ _ hA (fun y => ?_) _
    simp only [Set.mem_ofPred_eq, mul_assoc]
    exact hS₀ (y * x)
  set u : RamanujanSelberg.G k N → ℂ := {h : RamanujanSelberg.G k N | h * x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N))}.indicator fun h => ψ (h * x) with hu
  have hinv : ∀ (γ : ↥(RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N)) h, u (γ • h) = u h := by
    intro γ h
    show u (γ.1 * h) = u h
    have hab : ab (γ.1 * h * x) = ab (h * x) := by
      rw [mul_assoc, ArtinGaloisProofs.MeanTestUnfolding.absDet_rational_mul k N γ.1 γ.2.1]
    simp only [hu, Set.indicator_apply, Set.mem_ofPred_eq, determinantSlab₂, hab]
    rw [mul_assoc, hψi γ.1 γ.2.1]
  have key : ∫ h in d.DF, u h ∂d.μF = 0 := by
    rw [hu, setIntegral_indicator hB]
    have hs : {h : RamanujanSelberg.G k N | h * x ∈ (determinantSlab₂ : Set (RamanujanSelberg.G k N))} = {h | 1 / ab x ≤ ab h ∧ ab h ≤ 2 / ab x} := by
      ext h
      simp only [determinantSlab₂, Set.mem_ofPred_eq, ab_mul, div_le_iff₀ (ab_pos x), le_div_iff₀ (ab_pos x)]
    rw [hs]
    exact hper x _ _ (one_div_pos.2 (ab_pos x))
  rw [← key, ← hEfd.setIntegral_eq hfd hinv, ← integral_indicator hA]
  congr 1
  funext h
  simp only [hu, Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
  split_ifs <;> tauto

end ArtinGaloisProofs.PeriodUnfolding

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding in
theorem ArtinGalois.AutomorphicHeckeAnalysis.PtR.unfoldedIntegralVanishing_holds : ArtinGalois.AutomorphicHeckeAnalysis.PtR.UnfoldedIntegralVanishing := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PtR.UnfoldedIntegralVanishing
  intro hW hCS hU k _ _ g N d Φ ψ hN hd hZ hcont habs hψc hψi hψb hper
  have hcc : ∀ a, g.c (g.c a) = a := (hCS k g.c g.hc).1
  obtain ⟨hf, E₀, hE₀, hint⟩ := ArtinGaloisProofs.PeriodUnfolding.integrableOn_unfolded_integrand g hcc Φ ψ hZ hcont habs hψc hψb
  have hμ : (g.Z N).μ.IsHaarMeasure := (g.Z N).h
  have := ArtinGaloisProofs.a12_unimod.lcG (k := k) (r := N)
  have := ArtinGaloisProofs.a12_unimod.scG (k := k) (r := N)
  have hd' := hd
  obtain ⟨h0, hfin, hc, hl, hfdF, hfdK⟩ := hd
  obtain ⟨ν, hν, hνr, hνmap⟩ := ArtinGaloisProofs.PeriodUnfolding.haar_sub (ConjugationFixedSubgroup g N) (ArtinGaloisProofs.PeriodUnfolding.isClosed_fixedSubgroup g) d.μF h0 hc hl
  have : LocallyCompactSpace (ConjugationFixedSubgroup g N) := (ArtinGaloisProofs.PeriodUnfolding.isClosed_fixedSubgroup (N := N) g).locallyCompactSpace
  have : SecondCountableTopology (ConjugationFixedSubgroup g N) := TopologicalSpace.Subtype.secondCountableTopology _
  have hνi : ν.IsInvInvariant := SymplecticTransfer.haar_inv_of_right ν
  obtain ⟨β, -, -, -, -, -, hweil⟩ := hW (RamanujanSelberg.G k N) (ConjugationFixedSubgroup g N) (g.Z N).μ ν (ArtinGaloisProofs.PeriodUnfolding.isClosed_fixedSubgroup g) hμ hν hνi
  obtain ⟨S₀, A, hS₀m, hAm, hS₀, hA, hE⟩ := ArtinGaloisProofs.PeriodUnfolding.sections g N
  have := ArtinGaloisProofs.PeriodUnfolding.cnt ((RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N) (sup_le inf_le_left ArtinGaloisProofs.MeanTestUnfolding.rationalCentre_le_rationalPoints)
  have hEfd := ArtinGaloisProofs.PeriodUnfolding.fd_sec _ _ (hS₀m.inter hAm) hE (g.Z N).μ
  have hsm : MeasurableSet (determinantSlab₂ : Set (RamanujanSelberg.G k N)) :=
    ((isClosed_Ici.preimage ArtinGaloisProofs.PeriodUnfolding.ab_cont).inter (isClosed_Iic.preimage ArtinGaloisProofs.PeriodUnfolding.ab_cont)).measurableSet
  set f : RamanujanSelberg.G k N → ℂ := determinantSlab₂.indicator fun x => Φ (g.act 1 x) * conj (ψ x) with hfdef
  have hinv : ∀ (γ : ↥((RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) ⊔ RationalScalarSubgroup N)) x, f (γ • x) = f x := by
    rintro ⟨γ, hγ⟩ x
    show f (γ * x) = f x
    have hq : γ ∈ RationalGeneralLinear k N := sup_le inf_le_left ArtinGaloisProofs.MeanTestUnfolding.rationalCentre_le_rationalPoints hγ
    have hact : Φ (g.act 1 (γ * x)) = Φ (g.act 1 x) := by
      have := ArtinGaloisProofs.PeriodUnfolding.normal_ZQ (N := N) g
      obtain ⟨a, ha, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hγ
      rw [mul_assoc, ArtinGaloisProofs.PeriodUnfolding.act_one_fixedSubgroup_mul g ha.2, ArtinGaloisProofs.PeriodUnfolding.act_one_of_mem_rationalCentre g hz]
      obtain ⟨u, rfl⟩ := ArtinGaloisProofs.PeriodUnfolding.dia_of_mem_ZQ hz
      obtain ⟨w, hw, hwn⟩ : ∃ w : kˣ, (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom u) : RamanujanSelberg.G k N)⁻¹ *
          g.bar (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom u)) =
            RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom w) ∧
          w.val * IsCMField.complexConj k w.val = 1 := by
        refine ⟨u⁻¹ * Units.map (IsCMField.complexConj k : k →* k) u, ?_, ?_⟩
        · rw [ArtinGaloisProofs.PeriodUnfolding.bar_scalarMatrix, inv_mul_eq_iff_eq_mul, ← ArtinGaloisProofs.PeriodUnfolding.scalarMatrix_mul₃, ← map_mul, mul_inv_cancel_left]
        · simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, map_mul, IsCMField.complexConj_apply_apply]
          rw [Units.val_inv_eq_inv_val, map_inv₀]
          have h1 : (IsCMField.complexConj k u.val) ≠ 0 := by simp
          field_simp
      rw [hw]
      exact hZ _ w hwn (ArtinGaloisProofs.MeanTestUnfolding.inS_act_one g hcc x)
    simp only [hfdef, Set.indicator_apply, determinantSlab₂, Set.mem_ofPred_eq, ArtinGaloisProofs.MeanTestUnfolding.absDet_rational_mul k N γ hq x,
      hψi γ hq, hact]
  have hintE : IntegrableOn f (S₀ ∩ A) (g.Z N).μ := (hE₀.integrableOn_iff hEfd hinv).1 hint
  have step : ∀ x, ∫ h : ConjugationFixedSubgroup g N, (S₀ ∩ A).indicator f (h.1 * x) ∂ν = 0 := by
    intro x
    have hptw : ∀ h : ConjugationFixedSubgroup g N, (S₀ ∩ A).indicator f (h.1 * x) =
        A.indicator (fun x => Φ (g.act 1 x)) x * conj ((S₀ ∩ determinantSlab₂).indicator ψ (h.1 * x)) := by
      intro h
      simp only [hfdef, Set.indicator_apply, Set.mem_inter_iff, hA h.1 h.2 x, ArtinGaloisProofs.PeriodUnfolding.act_one_fixedSubgroup_mul g h.2 x,
        apply_ite conj, map_zero, ite_mul, mul_ite, zero_mul, mul_zero]
      split_ifs <;> tauto
    simp only [hptw, integral_const_mul, integral_conj]
    have hm : MeasurableEmbedding (Subtype.val : ConjugationFixedSubgroup g N → RamanujanSelberg.G k N) :=
      MeasurableEmbedding.subtype_coe (ArtinGaloisProofs.PeriodUnfolding.isClosed_fixedSubgroup g).measurableSet
    have := ArtinGaloisProofs.PeriodUnfolding.inner g d hd' ψ hψc hψi hper S₀ hS₀m hS₀ x
    rw [← hνmap, hm.integral_map] at this
    rw [this, map_zero, mul_zero]
  calc unfoldedIntegral d Φ ψ = ∫ x in d.DK, f x ∂(g.Z N).μ := by
        rw [hfdef, setIntegral_indicator hsm]; rfl
    _ = ∫ x in S₀ ∩ A, f x ∂(g.Z N).μ := hfdK.setIntegral_eq hEfd hinv
    _ = ∫ x, (S₀ ∩ A).indicator f x ∂(g.Z N).μ := (integral_indicator (hS₀m.inter hAm)).symm
    _ = 0 := by
        rw [(hweil _ ((integrable_indicator_iff (hS₀m.inter hAm)).2 hintE)).2]
        simp [step]
