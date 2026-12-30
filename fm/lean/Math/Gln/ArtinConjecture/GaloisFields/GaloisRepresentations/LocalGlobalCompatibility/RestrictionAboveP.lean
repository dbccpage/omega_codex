import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.HeckeStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.CompatibilityTransfer
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.DualAndTensor
import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.NormOneUnits

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.HeckeWeakInduction
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open LocalCorrespondence (lf)
open ArtinGaloisProofs.RankOneHeckeRestriction

theorem weilDeligne_aboveP_restrict_rank_one {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K0 K : Fld} [NumberField K0] [NumberField K] (h : K0 ≤ K)
    (ρ : Rep p 1) (χ0 : RamanujanSelberg.G K0 1 → ℂ) (hχ : RamanujanSelberg.IsCuspForm χ0) (χ : RamanujanSelberg.G K 1 → ℂ)
    (hLLC : LocalCorrespondence.LLC) (hSMO : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hX : ArtinGalois.Fam.HeckeWeakInduction.SpectralNormLtOneExtension) (hB : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ0, hχ⟩ ρ)
    (hCu0 : ArtinGalois.Fam.IsAlmostSphericalCuspForm χ0) (hCu : ArtinGalois.Fam.IsAlmostSphericalCuspForm χ)
    (hres : ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl K0) (w' : RamanujanSelberg.Pl K) (e : LocalCorrespondence.Ext (lf w) (lf w')) V V',
      ArtinGalois.Fam.EOv h e → ArtinGalois.Aut.HasFiniteLocalParameter r w χ0 V → LocalCorrespondence.WD.IsRes e V V' → ArtinGalois.Aut.HasFiniteLocalParameter r w' χ V')
    (hloc : ∀ (j : Qb →+* Ql p) (P : Ideal Zb), DworkFamily.St.Ind j P → DworkFamily.St.localGaloisSubgroup j K P = DworkFamily.St.localGaloisSubgroup j K0 P) :
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl K) (σ : LocalCorrespondence.Irr (lf w) 1) (i : Qb →+* (lf w).Kb),
      ArtinGalois.Aut.Loc w χ σ → RegularReciprocity.St.Over w i → (p : 𝓞 K) ∈ w.asIdeal → RegularReciprocity.St.IsWeilDeligneAtP True ι ρ i (r _ _ σ) 0 := by
  intro ar ε r hL w σ i hσ hi hp
  letI : Algebra K0 K := (IntermediateField.inclusion h).toRingHom.toAlgebra
  obtain ⟨-, ⟨hCuspFormExistsEveryRank, hSatakeInfCharWellDefined, hRankOneCuspFormHeckeCharacter⟩, -⟩ := hLLC
  set v : RamanujanSelberg.Pl K0 := w.under (𝓞 K0) with hv
  obtain ⟨e, he⟩ : ∃ e : LocalCorrespondence.Ext (lf v) (lf w), e.Over := hRankOneCuspFormHeckeCharacter K0 K w
  have hEO : ArtinGalois.Fam.EOv h e := he
  have hpv : (p : 𝓞 K0) ∈ v.asIdeal := by
    show algebraMap (𝓞 K0) (𝓞 K) (p : 𝓞 K0) ∈ w.asIdeal
    rw [map_natCast]
    exact hp
  obtain ⟨V0, σ0, hσ0, -⟩ := ((hSMO K0 1 χ0 one_pos hCu0).1 ar ε r hL v).1
  let i0 : Qb →+* (lf v).Kb := e.b.symm.toRingHom.comp i
  have hi0 : RegularReciprocity.St.Over v i0 := by
    intro a
    have h1 := hi (IntermediateField.inclusion h a)
    have h2 := he a
    show e.b.symm (i (a : Qb)) = _
    have h3 : i (a : Qb) = e.b (algebraMap (lf v).K (lf v).Kb (algebraMap K0 (lf v).K a)) := by
      rw [e.comm, h2]
      exact h1
    rw [h3, RingEquiv.symm_apply_apply]
  have hW0 := (hB.2.2.2 ar ε r hL v σ0 i0 hσ0 hi0).2 hpv
  have hπ := hSatakeInfCharWellDefined _ _ e
  have hcop : ∀ n, Nat.Coprime (lf v).q n → Nat.Coprime (lf w).q n := by
    intro n hn
    have hpr : (v.asIdeal).IsPrime := v.isPrime
    haveI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    have := Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal hpr v.ne_bot
    show Nat.Coprime (Ideal.absNorm w.asIdeal) n
    rw [this]
    exact Nat.Coprime.pow_left _ hn
  let V' := restrictRankOneWD e hπ (q_two v) hcop (r _ _ σ0)
  have hV' : ArtinGalois.Aut.HasFiniteLocalParameter r w χ V' :=
    hres ar ε r hL v w e (r _ _ σ0) V' hEO ⟨σ0, hσ0, weilDeligne_iso_refl _⟩ (restrictRankOneWD_res e hπ (q_two v) hcop _)
  have hiso := ((hSMO K 1 χ one_pos hCu).1 ar ε r hL w).2.1 V' (r _ _ σ) hV' ⟨σ, hσ, weilDeligne_iso_refl _⟩
  have hval : ∀ w' : (lf w).W, (r _ _ σ).ρ w' 0 0 = (r _ _ σ0).ρ (pi e hπ w') 0 0 := fun w' => by
    rw [iso1 hiso w']
    rfl
  have himg : ∀ (w' : (lf w).W) (g : AbsGaloisRat), RegularReciprocity.St.IsWeilGroupImage i w' g → RegularReciprocity.St.IsWeilGroupImage i0 (pi e hπ w') g := by
    intro w' g hg z
    have hs := pi_spec e hπ w' (e.b.symm (i z))
    rw [RingEquiv.apply_symm_apply] at hs
    show e.b.symm (i (g z)) = (pi e hπ w').1.1 (e.b.symm (i z))
    rw [hg z, ← hs, RingEquiv.symm_apply_apply]
  intro j P hSP
  have hSP0 : RegularReciprocity.St.InduceSamePrime i0 j P := by
    refine ⟨hSP.1, fun z => ?_⟩
    rw [hSP.2 z]
    exact (hX _ _ e (i z)).symm
  obtain ⟨rr, N, hWD, htr, hfull⟩ := hW0 j P hSP0
  rw [hloc j P hSP.1]
  refine ⟨rr, N, hWD, ?_, ?_⟩
  · intro γ hγ w' hg
    rw [htr γ hγ (pi e hπ w') (himg w' _ hg), nrm_zero, nrm_zero]
    simp only [LocalCorrespondence.WD.tr, Matrix.trace_fin_one, hval]
  · intro _
    obtain ⟨u, X, hu, -, -, hN, hρ⟩ := hfull trivial
    have hu1 : u = 1 := gl_fin_one_eq_one_of_unipotent hu
    subst hu1
    refine ⟨1, X, by simp, fun _ => Commute.one_left _, Commute.one_left _, ?_, ?_⟩
    · rw [hN, N1, N1]
    · intro γ hγ w' hg
      rw [hρ γ hγ _ (himg w' _ hg)]
      congr 1
      apply matrix_fin_one_ext
      simp [nrm_zero, hval]

end ArtinGaloisProofs.HeckeWeakInduction
