import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.TrivialCharacterLocal
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld)

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r)
include H

theorem p1 (hR1 : ArtinGalois.EL.R1) (hDeg : ArtinGalois.AbelianUnramifiedComparison.Deg) (k' : Fld) [NumberField k'] (α : RamanujanSelberg.Form ℚ) (c : Fam ℚ)
    (h1 : α.n = 1) (hres : EqAtAlmostAllPlaces (res k' (cuspFormDatum α)) 1) (hc : OfForm r α c) (l : RamanujanSelberg.Pl ℚ) (p : ℕ)
    (hpl : (p : 𝓞 ℚ) ∈ l.asIdeal) (hs : ArtinGalois.FieldTowers.SplitsCompletely p k') (w : (lf l).W) : (c.fin l).tr w = 1 := by
  obtain ⟨u, hu, hu1⟩ := (H.base.tw k').2.2
  obtain ⟨wk, hwk⟩ := exists_over (K := k') l
  subst hwk
  obtain ⟨e, he⟩ := (hDeg ℚ k' wk).1
  have hdeg := ((hDeg ℚ k' wk).2 e he).1
  have hmem : (p : 𝓞 k') ∈ wk.asIdeal := by
    have : algebraMap (𝓞 ℚ) (𝓞 k') (p : 𝓞 ℚ) ∈ wk.asIdeal := hpl
    simpa using this
  obtain ⟨hr, hf⟩ := hs wk hmem
  rw [← ArtinGaloisProofs.SplitPrimesGaloisFields.ram_z k' wk.asIdeal, ← ArtinGaloisProofs.SplitPrimesGaloisFields.inr_z k' wk.asIdeal wk.ne_bot, hr, hf] at hdeg
  have hAE : EqAtAlmostAllPlaces (cuspFormDatum u) (res k' (cuspFormDatum α)) := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_trans hu1 (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_symm hres)
  have hloc : ∀ z : (lf (wk.under (𝓞 ℚ))).Kˣ, ArtinGalois.EL.loc α (wk.under (𝓞 ℚ)) z = 1 := by
    intro z
    let y : (lf wk).Kˣ := Units.map e.f.toMonoidHom z
    have hn : (letI := e.f.toAlgebra; (z : (lf (wk.under (𝓞 ℚ))).K) = Algebra.norm (lf (wk.under (𝓞 ℚ))).K (y : (lf wk).K)) := by
      letI := e.f.toAlgebra
      show (z : (lf (wk.under (𝓞 ℚ))).K) = Algebra.norm _ (algebraMap (lf (wk.under (𝓞 ℚ))).K (lf wk).K (z : _))
      rw [Algebra.norm_algebraMap]
      have : Module.finrank (lf (wk.under (𝓞 ℚ))).K (lf wk).K = 1 := hdeg
      rw [this, pow_one]
    have := (hR1 ℚ k').2.2.1 α u h1 hu.1 hAE (wk.under (𝓞 ℚ)) wk e he y z hn
    rw [← this]
    exact loc_one_of_sq hR1 u hu.1 hu1 wk y
  have hco := (H.main.compOne a ε r H.isl ℚ α c h1 hc).1 (wk.under (𝓞 ℚ)) w 1
  have hl := hloc (a (lf (wk.under (𝓞 ℚ))) w)
  have hcn : c.n = 1 := (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.form_n H hc).trans h1
  obtain ⟨n, pos, φ, cusp⟩ := α
  dsimp only at h1 hco hl
  subst h1
  have hφ1 : φ 1 ≠ 0 := ArtinGaloisProofs.e_tw.chi_one cusp
  rw [one_mul] at hco
  have hdet : ((c.fin (wk.under (𝓞 ℚ))).ρ w).det = 1 := by
    unfold ArtinGalois.EL.loc at hl
    dsimp only at hl
    rw [hco, mul_div_assoc, div_self hφ1, mul_one] at hl
    exact hl
  obtain ⟨cn, fin, re, co, dR, dC, unr⟩ := c
  dsimp only at hcn hdet ⊢
  subst hcn
  rw [Matrix.det_unique] at hdet
  simp only [WD.tr, Matrix.trace, Fin.sum_univ_one, Matrix.diag]
  simpa using hdet

end ArtinGaloisProofs.WeakInductionTransitivity
