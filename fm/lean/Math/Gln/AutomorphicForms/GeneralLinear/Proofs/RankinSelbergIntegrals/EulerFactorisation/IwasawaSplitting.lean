import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.UnipotentInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem split (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hm : MatApi (Ad k) m) (S : Finset (Pl k)) (g : G k m) (hg : ∀ v ∉ S, NK v g) :
    ∃ Y gS x : G k m, Uni Y ∧ IsTrivialOff S gS ∧ glInfiniteComponent x = 1 ∧ (∀ v, gv v x ∈ KO v m) ∧ (∀ v ∈ S, gv v x = 1) ∧ g = Y * (gS * x) := by
  set f : ∀ v : Pl k, GL (Fin m) (v.adicCompletion k) := fun v =>
    if h : v ∈ S then 1 else if gv v g ∈ KO v m then 1 else (hg v h).choose with hf
  have f1 : ∀ v, Uni (f v) := fun v => by
    simp only [hf]
    split_ifs with h h'
    · exact uni_one
    · exact uni_one
    · exact (hg v h).choose_spec.1
  have f2 : ∀ v ∉ S, f v * gv v g ∈ KO v m := fun v h => by
    simp only [hf, dif_neg h]
    split_ifs with h'
    · rwa [one_mul]
    · exact (hg v h).choose_spec.2
  have f3 : ∀ᶠ v in cofinite, f v ∈ KO v m := (hc.ae g).mono fun v h' => by
    simp only [hf]
    split_ifs
    · exact one_mem _
    · exact one_mem _
  obtain ⟨Y, hY1, hY2⟩ := hc.ex 1 f f3
  obtain ⟨x, hx1, hx2⟩ := hc.ex 1 (fun v => if v ∈ S then 1 else f v * gv v g) (Eventually.of_forall fun v => by
    show (if v ∈ S then 1 else f v * gv v g) ∈ KO v m
    split_ifs with h
    · exact one_mem _
    · exact f2 v h)
  have uY : Uni Y := uni_of hb Y hY1 fun v => by rw [hY2]; exact f1 v
  refine ⟨Y⁻¹, Y * g * x⁻¹, x, ?_, fun v hv => ?_, hx1, fun v => ?_, fun v hv => ?_, by group⟩
  · exact (hm.z0 _).2.1.2 ((hm.zs 0).2.2 Y ((hm.z0 _).2.1.1 uY))
  · have hv : v ∉ S := hv
    rw [map_mul, map_mul, map_inv, hY2, hx2, if_neg hv, mul_inv_cancel]
  · rw [hx2]
    split_ifs with h
    · exact one_mem _
    · exact f2 v h
  · rw [hx2, if_pos hv]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → FirstFactorTorusTranslate := by
  intro hb hc hl hm ho k _ _ _ m S t ε₁ ε' M M' M₀ K W₀ a b fam hbx hP hN g hg
  have hb := hb k
  have hc := hc k m
  have hl := hl k
  have hm := hm (Ad k) m
  have ho := ho k m
  obtain ⟨Y, gS, x, uY, aS, x1, x2, x3, rfl⟩ := split hb hc hm S g hg
  have nx := near_K hb hc S x x1 x2 x3
  have eN : ‖a 0 (dg t * (Y * (gS * x)))‖ = ‖a 0 (dg t * gS)‖ := by
    rw [mv hm (fun g => ‖a 0 g‖) hN t Y _ uY, ← mul_assoc, fam.kin _ _ nx]
  have eP : a 0 (dg t * (Y * (gS * x))) * b (dg t * (Y * (gS * x))) = a 0 (dg t * gS) * b (dg t * gS) := by
    rw [mv hm (fun g => a 0 g * b g) hP t Y _ uY, ← mul_assoc, fam.kin _ _ nx, hbx _ _ nx]
  rcases fam.supp gS aS with h0 | ⟨u, σ, r, hu, hσ, rfl, hr, hW⟩
  · left
    rw [h0, norm_zero, norm_eq_zero] at eN
    exact eN
  · right
    refine ⟨σ, r, hσ, ?_, hr, hW, ?_, ?_⟩
    · rw [ho.lnd.2.1, ho.lnd.2.1, ho.lnd.2.1, GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.logNormDet_eq_zero_of_unipotent₂ hl hm Y uY, GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.logNormDet_eq_zero_of_unipotent₂ hl hm u hu,
        logNormDet_eq_zero_of_integral hb hl x x1 x2]
      ring
    · rw [eN, mv hm (fun g => ‖a 0 g‖) hN t u _ hu]
    · rw [eP, mv hm (fun g => a 0 g * b g) hP t u _ hu]

end GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting
