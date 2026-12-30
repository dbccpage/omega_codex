import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.IntegralLevels
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem ArtinGalois.HarmonicFormComparison.harmInjKOf_holds : ArtinGalois.HarmonicFormComparison.HarmInjKOf := by
  unfold ArtinGalois.HarmonicFormComparison.HarmInjKOf ArtinGalois.HarmonicFormComparison.HarmInjK
  intro hq h2a hcl hinv hP B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hL hK hSp hR hA hne d hd i hi cl c1 c2 c3 c4
  intro ω hω ω' hω' he
  obtain ⟨M, Tf, hinj, -, hM⟩ := hq hP D j wt σ ρi hwt hext U Uw S f A hn hL hK hSp hR hA hne
  obtain ⟨clR, hr, hcm, hhr, -, hio, -, -⟩ := h2a hP D Uw S A M i
  obtain ⟨hco, hE⟩ := hM i clR hr hcm hhr
  obtain ⟨E', -, -, -, hcomp, -⟩ := hE d hd cl ⟨c1, c2, c3, c4⟩
  have key : ∀ v : Om D j ρi U i, (v : Alt D V i) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i →
      E' (cl v) = clR (Tf i v) ∧ ∃ y ∈ ArtinGalois.HarmonicCochainModel.X3 M i, Tf i v = hr y := fun v hv =>
    have hv0 : (v : Alt D V i) ∈ Coch D j ρi U (hn ▸ f.φ) i := hv.1
    ⟨hcomp v (hinv D j ρi U (hn ▸ f.φ) i v v.2 hv0)
      (hcl hP D j wt σ ρi hwt hext U Uw S f A hn hL hK hSp hR hA hne d hd i hi v v.2 hv0) hv, (hco v).1 hv0⟩
  obtain ⟨e1, y, hy, t1⟩ := key ω hω
  obtain ⟨e2, y', hy', t2⟩ := key ω' hω'
  have he' : cl ω = cl ω' := he
  have hcc : clR (hr y) = clR (hr y') := by rw [← t1, ← t2, ← e1, ← e2, he']
  have hyy : y = y' := hio hy hy' hcc
  have h0 : Tf i ((ω - ω' : Om D j ρi U i) : Alt D V i) = 0 := by
    rw [Submodule.coe_sub, map_sub, t1, t2, hyy, sub_self]
  exact sub_eq_zero.1 (hinj i _ h0)
