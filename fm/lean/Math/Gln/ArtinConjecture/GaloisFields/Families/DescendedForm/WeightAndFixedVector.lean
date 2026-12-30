import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.Unramified
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.BlockMatrices
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescendedForm
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescendedFormExistence ArtinGalois.Fam.DescendedForm
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine)
open LocalCorrespondence (lf)

theorem place_over_trans {A K1 K2 : Fld} [NumberField A] [NumberField K1] [NumberField K2] (hA : A ≤ K1)
    {w' : RamanujanSelberg.Pl K2} {w : RamanujanSelberg.Pl K1} {v : RamanujanSelberg.Pl A} (h1 : PlaceLiesAbove w' w) (h2 : PlaceLiesAbove w v) : PlaceLiesAbove w' v := by
  obtain ⟨Q, hQ, hQ2, hQ1⟩ := h1
  exact ⟨Q, hQ, hQ2, ArtinGaloisProofs.F13_zero.under_eq_of_over hA h2 Q hQ hQ1⟩

theorem eq_of_over_of_over {A K : Fld} [NumberField A] [NumberField K] (hA : A ≤ K) {w : RamanujanSelberg.Pl K} {v v' : RamanujanSelberg.Pl A}
    (h1 : PlaceLiesAbove w v) (h2 : PlaceLiesAbove w v') : v = v' := by
  obtain ⟨Q, hQ, hQw, hQv⟩ := h1
  exact HeightOneSpectrum.ext (hQv.symm.trans (ArtinGaloisProofs.F13_zero.under_eq_of_over hA h2 Q hQ hQw))

variable {B : Base}

theorem p_mem {D : Datum B} (A : F0 D) {K1 : Fld} [NumberField K1] (v : D.P) (w : RamanujanSelberg.Pl K1)
    (hov : PlaceLiesAbove w v.1) : (B.p : 𝓞 K1) ∈ w.asIdeal := by
  haveI : NumberField ↥(B.E ⊔ D.F) := {}
  haveI : NumberField D.kF := ‹NumberField ↥(B.E ⊔ D.F)›
  obtain ⟨v, hv⟩ := v
  have hv' := hv
  simp only [Datum.P, A.usesPlaceSet, if_true, Set.mem_ofPred_eq] at hv'
  obtain ⟨w0, h0v, -, h0vv⟩ := hv'
  obtain ⟨Q, hQ, hQ0, hQk⟩ := h0vv
  have hpQ : (B.p : Zb) ∈ Q := by
    have h := D.hvv
    rw [← hQk, Ideal.under_def, Ideal.mem_comap, map_natCast] at h
    exact h
  have hQF : Q.under (𝓞 D.F) = v.asIdeal := ArtinGaloisProofs.F13_zero.under_eq_of_over (le_sup_right : D.F ≤ B.E ⊔ D.F) h0v Q hQ hQ0
  have hpv : (B.p : 𝓞 D.F) ∈ v.asIdeal := (ArtinGaloisProofs.QuadraticDescentOffP.lies_p ⟨hQ, hQF⟩).2 hpQ
  obtain ⟨Q', hQ', hQ'w, hQ'v⟩ := hov
  exact (ArtinGaloisProofs.QuadraticDescentOffP.lies_p ⟨hQ', hQ'w⟩).2 ((ArtinGaloisProofs.QuadraticDescentOffP.lies_p ⟨hQ', hQ'v⟩).1 hpv)

theorem wt_down (hI : AutomorphicInputs) (D : Datum B) {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1)
    (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) {l : ℕ} (hc : ArtinGalois.Data.CycExt l K1 K2) (hl : l.Prime)
    (χ : Arith (D.sub K2 (h1.trans h12) h2)) {φ : RamanujanSelberg.G K1 D.N → ℂ} {Φ : RamanujanSelberg.G K2 D.N → ℂ} (hb : IsCuspidalBaseChange₃ φ Φ)
    (hw : HasWt (D := D.sub K2 (h1.trans h12) h2) (lamOf χ) Φ) :
    HasWt (D := D.sub K1 h1 (h12.trans h2)) (lamOf (arithCharTransfer D K1 K2 h1 h12 h2 χ)) φ := by
  haveI : IsTotallyComplex K1 := ArtinGaloisProofs.F13_zero.isTotallyComplex_of_le (le_sup_left.trans h1)
  obtain ⟨σ, η, hσ1, hσ2, hη⟩ := ArtinGaloisProofs.F8T_tower.step_data hl hc
  have hloc := ((hI.loc K1 K2 h12 l σ η hl hc hσ1 hσ2 hη D.N).1 φ Φ hb).2
  obtain ⟨fd, -, -⟩ := ArtinGaloisProofs.F8T_tower.step_gal hc
  have key : ∀ (e : K1 →+* ℂ) (τ : D.F →+* Ql B.p), (D.sub K1 h1 (h12.trans h2)).Above (pe e) τ →
      HasEmbeddingParameter e φ (parOf (lamOf χ) τ) := by
    intro e τ hA
    letI : Algebra K1 K2 := (IntermediateField.inclusion h12).toRingHom.toAlgebra
    letI : Algebra K1 ℂ := e.toAlgebra
    haveI : FiniteDimensional K1 K2 := fd
    haveI : Algebra.IsAlgebraic K1 K2 := Algebra.IsAlgebraic.of_finite K1 K2
    let e' : K2 →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := K1) (S := K2)).toRingHom
    have he' : rs h12 e' = e := RingHom.ext fun x =>
      (IsAlgClosed.lift (M := ℂ) (R := K1) (S := K2)).commutes x
    have hA' : (D.sub K2 (h1.trans h12) h2).Above (pe e') τ := by
      refine ⟨?_, ?_⟩
      · rw [← hA.1, ← he']; rfl
      · rw [← hA.2, ← he']; rfl
    have hE : HasEmbeddingParameter e' Φ (parOf (lamOf χ) τ) := by
      intro w2 hw2
      refine ⟨fun heq => (hw w2 hw2 τ).1 (heq ▸ hA'), fun heq => (hw w2 hw2 τ).2 (heq ▸ hA')⟩
    rw [← he']
    exact (hloc e' _).2 hE
  intro w hw τ
  exact ⟨fun hA => (key _ τ hA w hw).1 rfl, fun hA => (key _ τ hA w hw).2 rfl⟩

theorem exists_vector_fixed_at_unramified_places (hI : AutomorphicInputs) (D : Datum B) {K1 : Fld} [NumberField K1] (h1 : D.kF ≤ K1) (h' : K1 ≤ D.K)
    {φ : RamanujanSelberg.G K1 D.N → ℂ} (hcu : IsAlmostSphericalCuspForm φ)
    (hu : ∀ w, (D.sub K1 h1 h').LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → UnrAt w φ) :
    ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ ∀ w : RamanujanSelberg.Pl K1, (D.sub K1 h1 h').LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w →
      ∀ k ∈ Ucg (D := D.sub K1 h1 h') w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g := by
  obtain ⟨ψ, hψ, hψc, hs⟩ := (hI.smo K1 D.N φ (ArtinGaloisProofs.F13_zero.n_pos B D) hcu).2.2
  refine ⟨ψ, hψ, hψc.1.ne, fun w hw k hk g => ?_⟩
  obtain ⟨a, ha⟩ := hu w hw
  exact (hs w a ha).2.1 k ((ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries (x := lf w)).2 ⟨hk.1, hk.2.1⟩) g

end ArtinGaloisProofs.DescendedForm
