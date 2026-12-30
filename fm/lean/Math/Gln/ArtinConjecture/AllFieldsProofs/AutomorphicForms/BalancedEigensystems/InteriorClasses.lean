import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.InteriorClassesStatements
set_option autoImplicit false
open scoped Matrix Topology Classical ComplexConjugate Kronecker InnerProductSpace
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem ArtinAllFieldsProofs.P3_11.projBOf_holds : ArtinAllFieldsProofs.P3_11.ProjBOf := by
  unfold ArtinAllFieldsProofs.P3_11.ProjBOf
  intro hT hP
  intro hIn0 G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hl g M i hsm hH h hh L hL hLc X t θ k c ht hc hd hcl hcs hev
  obtain ⟨hEP, hFlatFrameAtMovingPoint, hCalc, hFlow, hSmoo, hCut, hDecC, hDual, hHR, hHodge⟩ := id hIn0
  obtain ⟨ψt, hf, hdg, hd1, hd2, hsq, hek, hΦ, hinn⟩ :=
    hT hIn0 G A ι κ Gf δ S w hl g hsm L hL hLc X t θ k c ht hc hd hcl hcs hev
  obtain ⟨h₀, hrep, -, -, ⟨V, hVo, hKV, hV⟩, -, hIso, hHk, -⟩ := hHR hEP hCalc hSmoo G A ι κ Gf δ S w hl g M i hsm hH
  have eh : h₀ = h := by
    ext y : 1
    funext x p
    exact congrFun (LocallySymmetricDeRham.ArchimedeanCentralAction.reprUniq (hrep.rep y p) (hh.rep y p)) x
  subst eh
  obtain ⟨Φ, hEPΦ, hΦV, hΦψ⟩ := hΦ V hVo hKV
  obtain ⟨y, hiso, hdy, hsqy, hperp, hey⟩ :=
    hP hIn0 G A ι κ Gf δ S w hl g M i hsm hH h₀ hrep L hL hLc X t θ k ψt ht hf hdg hd1 hd2 hsq hek ⟨Φ, hEPΦ, hΦψ⟩
  have hfy : AutomorphicCohomology.Form w (latticeImage g) L (h₀ y) := (hIso L y).1 hiso
  obtain ⟨hf', hdE, hdC⟩ := (hCalc G A ι κ Gf δ S w hl (latticeImage g) L).1 (h₀ y) ψt (-1) hfy hf
  have e1 : (-1 : ℂ) • h₀ y + ψt = ψt - h₀ y := by rw [neg_one_smul, neg_add_eq_sub]
  rw [e1] at hf' hdE hdC
  have form0 : ∀ c, AutomorphicCohomology.Form w (latticeImage g) L c → AutomorphicCohomology.IsContinuousEquivariantForm w (latticeImage g) L c := fun c hc => ⟨hc.1, fun y => (hc.2 y).cont⟩
  refine ⟨y, ψt - h₀ y, hiso, hdy, hf', ?_, ?_, ?_, ?_, hperp, fun x => ⟨?_, hey x⟩, ⟨Φ, hEPΦ, ?_⟩,
    fun c' hc' hcs' hcc' => ?_⟩
  · intro x p hp
    simp [hdg x p hp, hdy x p hp]
  · rw [hdE, hd1, (hrep.cl y).1, smul_zero, add_zero]
  · rw [hdC, hd2, (hrep.cl y).2, smul_zero, add_zero]
  · exact hsq.sub hsqy
  · have e2 : AutomorphicCohomology.heckeActionForm (t x) (h₀ y) = θ x • h₀ y := by rw [← hHk, hey x, map_smul]
    have lin : ∀ a b : AutomorphicCohomology.Frm G Gf ι δ, AutomorphicCohomology.heckeActionForm (t x) (a - b) = AutomorphicCohomology.heckeActionForm (t x) a - AutomorphicCohomology.heckeActionForm (t x) b := fun a b => by
      funext z
      exact congrFun (map_sub (ArithmeticGroupCohomology.transl _ (t x)) (fun y => a (z.1, y)) (fun y => b (z.1, y))) z.2
    rw [lin, hek x, e2, smul_sub]
  · have hs1 := ((@hSmoo G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hl g.μG g.hG).1 Φ hEPΦ (latticeImage g) L).1
    have e3 := (hs1 (h₀ y) (form0 _ hfy)).2.2.2.2 ψt (-1) (form0 _ hf)
    rw [e1] at e3
    rw [e3, hΦψ, hV Φ hEPΦ hΦV y, e1]
  · rw [show h₀ y + (ψt - h₀ y) = ψt by abel]
    exact hinn c' hc' hcs' hcc'
