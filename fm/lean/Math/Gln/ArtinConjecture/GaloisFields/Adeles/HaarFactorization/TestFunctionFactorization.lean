import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalFactorization
import Gln.ArtinConjecture.GaloisFields.TraceFormula.HybridData.SobolevBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.ArchimedeanDecay
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestFunctionFactorization
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs

section loc
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem mem_integralGL_of_norm_le_one (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k))
    (h : ∀ i j, ‖x.val i j‖ ≤ 1) (h' : ∀ i j, ‖(x⁻¹).val i j‖ ≤ 1) : x ∈ RamanujanSelberg.KO w N := by
  have hm : ∀ a : w.adicCompletion k, ‖a‖ ≤ 1 → a ∈ w.adicCompletionIntegers k := fun a ha =>
    (HeightOneSpectrum.mem_adicCompletionIntegers _ k w).2 (Valued.toNormedField.norm_le_one_iff.1 ha)
  refine ⟨⟨Matrix.of fun i j => ⟨x.val i j, hm _ (h i j)⟩, Matrix.of fun i j => ⟨(x⁻¹).val i j, hm _ (h' i j)⟩, ?_, ?_⟩, ?_⟩
  · apply Matrix.map_injective Subtype.val_injective
    show ((_ * _ : Matrix _ _ (w.adicCompletionIntegers k)).map (w.adicCompletionIntegers k).subtype) = _
    rw [Matrix.map_mul]
    exact x.mul_inv.trans (Matrix.map_one (f := Subtype.val) rfl rfl).symm
  · apply Matrix.map_injective Subtype.val_injective
    show ((_ * _ : Matrix _ _ (w.adicCompletionIntegers k)).map (w.adicCompletionIntegers k).subtype) = _
    rw [Matrix.map_mul]
    exact x.inv_mul.trans (Matrix.map_one (f := Subtype.val) rfl rfl).symm
  · ext i j; rfl

theorem norm_le_one_of_mem_integralGL (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) (h : x ∈ RamanujanSelberg.KO w N) (i j : Fin N) :
    ‖x.val i j‖ ≤ 1 := by
  obtain ⟨y, rfl⟩ := h
  exact Valued.toNormedField.norm_le_one_iff.2 ((HeightOneSpectrum.mem_adicCompletionIntegers _ k w).1 (y.val i j).2)

theorem cpt_bar_norm (hC : ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (y : RamanujanSelberg.G k N) (i j : Fin N) :
    ‖(cpt w (g.bar y)).val i j‖ = ‖(cpt (conjOf w) y).val i j‖ :=
  (hC k g.c g.hc).2 (y.val i j) w

theorem component_conjugate_mem_integralGL (hC : ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (y : RamanujanSelberg.G k N)
    (h : cpt (conjOf w) y ∈ RamanujanSelberg.KO (conjOf w) N) : cpt w (g.bar y) ∈ RamanujanSelberg.KO w N := by
  refine mem_integralGL_of_norm_le_one w _ (fun i j => ?_) (fun i j => ?_)
  · rw [cpt_bar_norm hC]; exact norm_le_one_of_mem_integralGL _ _ h i j
  · have e : (cpt w (g.bar y))⁻¹ = cpt w (g.bar y⁻¹) := by
      simp only [GlobalChoices.bar, map_inv]
    rw [e, cpt_bar_norm hC, map_inv]; exact norm_le_one_of_mem_integralGL _ _ (inv_mem h) i j

theorem component_act_one_mem_integralGL (hC : ConjStd) (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (y : RamanujanSelberg.G k N) (h : cpt w y ∈ RamanujanSelberg.KO w N)
    (h' : cpt (conjOf w) y ∈ RamanujanSelberg.KO (conjOf w) N) : cpt w (g.act 1 y) ∈ RamanujanSelberg.KO w N := by
  rw [GlobalChoices.act, mul_one, map_mul, map_inv]
  exact mul_mem (inv_mem h) (component_conjugate_mem_integralGL hC g w y h')

theorem act_act (g : GlobalChoices k) (s x x' : RamanujanSelberg.G k N) : g.act (g.act s x) x' = g.act s (x * x') := by
  simp only [GlobalChoices.act, GlobalChoices.bar, map_mul, mul_inv_rev, mul_assoc]

theorem v_uniq {v v' : (places k).V} (h : v.1 = conjOf v'.1) : v = v' :=
  Subtype.ext (h.trans (ArtinGaloisProofs.g1true.conjOf_of_chosen v'.2 (h ▸ v.2)))

theorem off_E {E : Finset (places k).V} {y : RamanujanSelberg.G k N} (hy : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator E y = 1) (v : (places k).V) (hv : v ∉ E) :
    cpt v.1 y ∈ RamanujanSelberg.KO v.1 N ∧ cpt (conjOf v.1) y ∈ RamanujanSelberg.KO (conjOf v.1) N := by
  have H : ∀ w : RamanujanSelberg.Pl k, (∀ v ∈ E, w ≠ v.1 ∧ w ≠ conjOf v.1) → cpt w y ∈ RamanujanSelberg.KO w N := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator at hy
    split_ifs at hy with h
    · exact h
    · exact absurd hy zero_ne_one
  refine ⟨H _ fun u hu => ⟨fun e => hv (Subtype.ext e ▸ hu), fun e => hv (v_uniq e ▸ hu)⟩,
    H _ fun u hu => ⟨fun e => hv ((v_uniq e.symm) ▸ hu), fun e => hv ?_⟩⟩
  have e2 : v.1 = u.1 := by
    have := congrArg conjOf e
    rwa [ArtinGaloisProofs.g1true.conjOf_conjOf, ArtinGaloisProofs.g1true.conjOf_conjOf] at this
  exact Subtype.ext e2 ▸ hu
end loc

section sys
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}

theorem Φf_eq (hC : ConjStd) (S : Sys T Tw n gc g κ O) (hW : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (i : ArtinGalois.PW.Fam Tw)
    (y : RamanujanSelberg.G k (2 * n + 1)) (hy : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.IntegralOffPlacesIndicator (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) y = 1) :
    S.Φf i 0 (g.act 1 y) = ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.locΦ S i v (g.act 1 y) := by
  obtain ⟨-, x, hx⟩ := hW
  have hE : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S x := ⟨x, hx⟩
  have h1 : ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S = hE.choose.1 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.E0; rw [dif_pos hE]
  have h2 : ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S = hE.choose.2 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.T0; rw [dif_pos hE]
  have hsp := hE.choose_spec
  rw [ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk, ← h1, ← h2] at hsp
  obtain ⟨hSE, -, -, -, hT, -, hex⟩ := hsp
  have hoff : ArtinGalois.SliceCentralCharacter.IsSupportedOffS T Tw n gc 0 := by intro p hp; simp at hp
  have hD : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 D := by
    obtain ⟨D, hD, -⟩ := hex i 0 hoff
    exact ⟨D, hD⟩
  have hDs : ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0) := by
    unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW; rw [dif_pos hD]; exact hD.choose_spec
  obtain ⟨f, -, -, hP, -, hstd⟩ := hDs
  have one_InS : g.InAdelicSymmetricSpace (1 : RamanujanSelberg.G k (2 * n + 1)) := by simp [GlobalChoices.InAdelicSymmetricSpace, GlobalChoices.bar]
  rw [hP.1 _ (ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hC one_InS y)]
  refine (finprod_eq_prod_of_mulSupport_subset _ (s := ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) fun v hv => ?_).trans rfl
  by_contra hvE
  refine hv ?_
  have hvS : v ∉ (W0 T Tw n gc).S := fun h => hvE (hSE v h)
  obtain ⟨c, -, hc1, hs⟩ := hstd v hvS (by simp)
  obtain ⟨t1, t2⟩ := hT v (Or.inl hvE)
  obtain ⟨y1, y2⟩ := off_E hy v hvE
  have ha : g.act (g.act (g.act 1 y) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)⁻¹ = g.act 1 y := by
    rw [act_act, act_act, mul_inv_cancel, mul_one]
  have hk : cpt v.1 (g.act (g.act 1 y) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S)) ∈ RamanujanSelberg.KO v.1 _ := by
    rw [act_act]
    refine component_act_one_mem_integralGL hC g v.1 _ ?_ ?_
    · rw [map_mul, t1, mul_one]; exact y1
    · rw [map_mul, t2, mul_one]; exact y2
  have h3 := (hs (g.act (g.act 1 y) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S))
    (ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hC (ArtinGaloisProofs.a12_l7n_exp7.act_mem_symmetricSpace g hC one_InS y) _)).1 hk
  rw [ha] at h3
  exact h3.trans (hc1 hvE)
end sys
end ArtinGaloisProofs.TestFunctionFactorization

namespace ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation
open ArtinGalois.SliceCentralCharacter ArtinGaloisProofs.TestFunctionFactorization

theorem phiFac_holds : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.PhiFac := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.PhiFac
  intro hC
  unfold ArtinGalois.SliceCentralCharacter.ForallGlobalChoices ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intros
  intro g n O hn κ Tw hN S hW
  obtain ⟨x, Φ, v, hΦa, -⟩ := S.arch
  refine ⟨fun m => x * ∏ w, Φ w ((m w)⁻¹ * (m w).map star), fun i y hy => ?_⟩
  show S.Φa _ * S.Φf i 0 _ = _
  rw [Φf_eq hC S hW i y hy, hΦa]
  congr 2
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [GlobalChoices.act, mul_one, ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_mul, ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_map_inv,
    ArtinGaloisProofs.ArchimedeanLieRegularity.archComponent_bar_eq_map_star hC]

end ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation
