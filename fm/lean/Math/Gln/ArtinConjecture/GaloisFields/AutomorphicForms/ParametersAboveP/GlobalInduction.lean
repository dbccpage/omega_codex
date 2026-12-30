import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.RankOneSatake
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InductionAtP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

theorem glob [CanP] (hPFld : ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP) (hNotInvariantOfWeights : ArtinGalois.Fam.CuspidalInduction.NotInvariantOfWeights) (hPLoc : ArtinGalois.Fam.CuspidalInduction.InducedFormUnramifiedAwayFromP)
    (hIns : AutomorphicInputs) (hdesc : DescentsExistUnique) (hWt : ArtinGalois.Fam.DescentsExistUnique.WtPsi)
    {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (hη : A.Ari η) [NumberField ↥(D.kF ⊔ A.M)]
    (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ)
    (hBel : ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, hχ⟩ (A.psiEta η))
    (K : Fld) [NumberField K] [NumberField ↥(K ⊔ A.Mt)] (h : A.Mid K) (hω : ∀ g ∈ Gal K, A.ω g = 1)
    (φ : RamanujanSelberg.G K D.N → ℂ) (hφ : A.IsDescE η K φ) :
    ∃ (hML : D.kF ⊔ A.M ≤ K ⊔ A.Mt) (χ' : RamanujanSelberg.G ↥(K ⊔ A.Mt) 1 → ℂ) (hχ' : RamanujanSelberg.IsCuspForm χ'),
      (letI := (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ A.Mt)).toRingHom.toAlgebra
       FiniteDimensional K ↥(K ⊔ A.Mt) ∧
       ArtinGalois.Aut.WeakInd (mkF one_pos χ' hχ') ⟨1, fun _ => mkF B.fp.out.pos φ hφ.1, fun _ => 0⟩) ∧
      ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (y : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)) (z : RamanujanSelberg.Pl ↥(K ⊔ A.Mt)) (e : LocalCorrespondence.Ext (lf y) (lf z)) V V',
        EOv hML e → ArtinGalois.Aut.HasFiniteLocalParameter r y χ V → LocalCorrespondence.WD.IsRes e V V' → ArtinGalois.Aut.HasFiniteLocalParameter r z χ' V' := by
  obtain ⟨hTC, -, hTCL, hKL, hML, hCyc, ⟨σ, hσK, hσL, hσkF, hσω, hσcc⟩, η', hη'⟩ := hPFld B D A K h hω
  haveI : IsTotallyComplex ↥(K ⊔ A.Mt) := hTCL
  haveI : IsTotallyComplex K := hTC
  obtain ⟨k, hk1, hk2, hk3, -⟩ := hWt B D A η hη
  haveI : IsCMField ↥(D.kF ⊔ A.M : Fld) := ArtinGaloisProofs.RankOneHeckeRestriction.cm_G A
  haveI : IsTotallyComplex ↥(D.kF ⊔ A.M : Fld) := ArtinGaloisProofs.InertiaFiniteIndex.isTotallyComplex_sup A
  have hrep := ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A hη.1
  obtain ⟨χ0, hc0, hBel0, hPar0⟩ := hIns.hecke.1 B (D.kF ⊔ A.M) (A.psiEta η) k hrep hk1 hk2
  have hsp : ArtinGalois.Aut.SatakeSpan χ = ArtinGalois.Aut.SatakeSpan χ0 := sp_eq_of_belongs_rank_one B.iC hIns.llc hIns.smo _ χ χ0 hχ hc0 hBel hBel0
  have hCu : IsAlmostSphericalCuspForm χ := ⟨hχ, hBel.1⟩
  obtain ⟨χ', hBC, hParE, hloc⟩ := hIns.hecke.2.1 (D.kF ⊔ A.M) (K ⊔ A.Mt) hML χ hCu
  have hCu' : IsAlmostSphericalCuspForm χ' := ⟨hBC.2.1, hBC.2.2.2.1⟩
  have hE' : ∀ τ : Qb →+* Ql B.p, HasEmbeddingParameter ((B.iC.toRingHom.comp τ).comp (algebraMap ↥(K ⊔ A.Mt) Qb)) χ' {(2 * k τ, 0)} :=
    fun τ => hParE _ _ (archimedean_parameter_of_span_eq hsp (hPar0 τ))
  have hoff := ArtinGaloisProofs.RankOneHeckeRestriction.loc_tr B.iC hML (A.psiEta η) χ hχ χ' hIns.llc hIns.smo hBel hCu hCu' hloc
  have hnc : ¬ IsGaloisConjugateForm σ χ' χ' := hNotInvariantOfWeights hIns.tw hIns.smo B k (K ⊔ A.Mt) σ (fun x hx => hCyc.2.2.2.1 σ hσK x hx)
    (hk3 σ hσkF hσω hσcc) χ' hCu' hE'
  have hbc := hIns.bc K (K ⊔ A.Mt) hKL B.p σ η' B.fp.out hCyc hσK hσL hη'
  have hex := (hbc 1 one_pos).2.2.2 χ' hCu' hnc
  rw [Nat.mul_one] at hex
  obtain ⟨φi, hφi, hAI⟩ := hex
  have hG := hPLoc hIns B D A η hη K h hω (K ⊔ A.Mt) rfl χ' hCu' hoff φi hφi hAI
  have hDi : A.IsDescE η K φi := ArtinGaloisProofs.DescentsExistUnique.descE_of_good A hη h hG
  have hSp : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φi := (hdesc B D A η hη K h).2.1 φ φi hφ hDi
  have hsat := ArtinGaloisProofs.DescendedBaseChange.eventually_satake_of_span_eq B.fp.out.pos hIns.smo hφ.1 (ArtinGaloisProofs.DescendedBaseChange.sph_of A hφ) hDi.1
    (ArtinGaloisProofs.DescendedBaseChange.sph_of A hDi) hSp
  have hAI' : IsWeakAutomorphicInduction₃ χ' φ := by
    filter_upwards [hAI, hsat] with w h1 h2 b f a hb ha
    exact h1 b f a hb (h2 a ha)
  obtain ⟨hfd, hrk⟩ := ArtinGaloisProofs.InductionLocalCompatibility.finrank_sup_of_omega_trivial hPFld A K h hω (K ⊔ A.Mt) hKL rfl
  refine ⟨hML, χ', hBC.2.1, ⟨hfd, ?_⟩, hloc⟩
  exact ArtinGalois.Fam.InductionLocalCompatibility.wkInd_holds K (K ⊔ A.Mt) hKL B.p B.fp.out.pos χ' hBC.2.1 φ hφ.1 hfd hrk hCu'.2
    (ArtinGaloisProofs.DescendedBaseChange.sph_of A hφ) hAI'

end ArtinGaloisProofs.InductionAtP
