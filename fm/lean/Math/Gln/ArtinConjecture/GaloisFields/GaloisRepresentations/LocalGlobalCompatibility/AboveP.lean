import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.Diagonalization
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.DualAndTensor
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedCharacter.DegreeOneExtensions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.HeckeCharacter

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Rep)
open LocalCorrespondence (lf)

theorem ArtinGalois.Fam.CompatibilityAboveP.n_join_holds : ArtinGalois.Fam.CompatibilityAboveP.N_join := by
  unfold ArtinGalois.Fam.CompatibilityAboveP.N_join ArtinGalois.Fam.DescentLocalParameters.InducedLocalGlobalCompatAboveP
  intro hCW hPE _ B D A η φ hLH ar ε r hr v σ i hσ hi hp
  obtain ⟨hIns, -, h0, -, -, -, -, hfo, -, -, hNF, χ, hχ, hφ, hBel, hWI⟩ := hLH
  letI : Algebra D.K ↥(D.K ⊔ A.M) := (IntermediateField.inclusion (le_sup_left : D.K ≤ D.K ⊔ A.M)).toRingHom.toAlgebra
  have hcont := (ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hfo).1
  have hrep := ArtinGaloisProofs.DescentLocalParameters.rho_isRep A η hcont
  have hfd : FiniteDimensional D.K ↥(D.K ⊔ A.M) := (ArtinGalois.Fam.HeckeWeakInduction.compositumDegreeEqP_holds B D A).1
  intro j P hSP
  have hOv : ArtinGalois.Data.Over B.p P := ArtinGaloisProofs.CharacterHodgeTateWeights.over_of_ind hSP.1
  obtain ⟨z, e, s, hz⟩ := hPE B D A v hp i hi j P hSP
  have exP : ∀ a, ∃ Pa : LocalCorrespondence.WD (lf (z a).1) 1, ArtinGalois.Aut.HasFiniteLocalParameter r (z a).1 χ Pa := fun a =>
    ((hIns.smo _ 1 χ one_pos ⟨hχ, hBel.1⟩).1 ar ε r hr (z a).1).1
  choose Pw hPw using exP
  obtain ⟨U, hsum, hU⟩ := ArtinGaloisProofs.CompatibilityAboveP.autSum hIns (le_sup_left : D.K ≤ D.K ⊔ A.M) (n := B.p) B.fp.out.pos χ hχ φ hφ
    hfd hWI v z e (fun a => (hz a).1) (fun a => (hz a).2.1) (fun a => (hz a).2.2.1) ar ε r hr Pw hPw σ hσ
  obtain ⟨hVN, X, hX⟩ := ArtinGaloisProofs.CompatibilityAboveP.character_sum_conj_diagonal U _ hsum
  have hO : IsOpen (DworkFamily.St.localGaloisSubgroup j D.K P : Set (DworkFamily.St.Γ B.p)) := ArtinGaloisProofs.CharacterHodgeTateWeights.open_loc D.K hSP.1 inferInstance
  have hpw : ∀ a, (B.p : 𝓞 ↥(D.K ⊔ A.M)) ∈ (z a).1.asIdeal := fun a => by
    have h2 := (z a).2
    rw [← h2] at hp
    have : algebraMap (𝓞 D.K) (𝓞 ↥(D.K ⊔ A.M)) (B.p : 𝓞 D.K) ∈ (z a).1.asIdeal := hp
    rwa [map_natCast] at this
  have hsub : ∀ a, ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j D.K P, (s a)⁻¹ * DworkFamily.St.res j γ * s a ∈ Gal (D.K ⊔ A.M) := fun a γ hγ =>
    ArtinGaloisProofs.CompatibilityAboveP.gal_sup_Mt_le_gal_sup_M A (ArtinGaloisProofs.CompatibilityAboveP.conj_mem A hOv hγ.1 hγ.2 (hz a).2.2.2.1)
  have hch := fun a => hCW B.p B.iC D.K (D.K ⊔ A.M) (A.psiEta η) χ hχ hIns.llc hIns.smo hBel ar ε r hr v (z a).1 (e a)
    (hz a).2.1 (hpw a) (Pw a) (hPw a) i (s a) (hz a).2.2.2.2.2 j P hSP.1 hSP.2 hO (hsub a)
  choose rr hrrWD hrrv using hch
  let ψs : Fin B.p → DworkFamily.St.Γ B.p → (PadicHodge.Qp B.p)ˣ := fun a =>
    ArtinGaloisProofs.b1_b11.uv (fun γ => A.psiEta η ((s a)⁻¹ * DworkFamily.St.res j γ * s a))
  have hWDa : ∀ a, PadicHodge.IsWeilDeligneRepOf (DworkFamily.St.localGaloisSubgroup j D.K P) (ArtinGaloisProofs.b1_b11.ch (ψs a)) (rr a) 0 := fun a => by
    simp only [ψs, ArtinGaloisProofs.b1_b11.ch_uv_eq_self]
    exact hrrWD a
  have hagree : ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j D.K P, PadicHodge.dgL ψs γ = DworkFamily.St.pullbackToLocalGalois j (ArtinGalois.Fam.DescentLocalParameters.inducedCharacterRep A η) γ := by
    intro γ hγ
    apply Units.ext
    rw [ArtinGaloisProofs.CompatibilityAboveP.diag A η hOv hγ]
    show Matrix.diagonal (fun l => ((ψs l γ : (PadicHodge.Qp B.p)ˣ) : PadicHodge.Qp B.p)) = _
    congr 1
    funext a
    rw [ArtinGaloisProofs.b1_b11.coe_uv_eq_entry]
    exact ArtinGaloisProofs.CompatibilityAboveP.char_eq A η hOv hγ.1 hγ.2 a (hz a).2.2.2.2.1
  have hrepL0 := ArtinGaloisProofs.F8k_wd.isLocalRep_pullback (K := D.K) hSP.1 hrep
  have hrepL : PadicHodge.IsRepL (DworkFamily.St.localGaloisSubgroup j D.K P) (PadicHodge.dgL ψs) := by
    refine ⟨hrepL0.1, fun a ha b hb => ?_, hrepL0.2.2.congr fun g hg => by rw [hagree g hg]⟩
    rw [hagree _ (Subgroup.mul_mem _ ha hb), hagree a ha, hagree b hb]
    exact hrepL0.2.1 a ha b hb
  have hWD := ArtinGaloisProofs.b1_b11.isWeilDeligne_congr₂ (ArtinGaloisProofs.b1_b11.wd_diag ψs rr hWDa hrepL) (fun g hg => (hagree g hg).symm)
  have hkey : ∀ γ ∈ DworkFamily.St.localGaloisSubgroup j D.K P, ∀ u : (lf v).W, RegularReciprocity.St.IsWeilGroupImage i u (DworkFamily.St.res j γ) →
      ∀ a, B.iC (rr a γ 0 0) = (U a).ρ u 0 0 := by
    intro γ hγ u hu a
    obtain ⟨w', hw'⟩ := ArtinGaloisProofs.InducedCharacterIsobaricSum.im_surj (e a) (hz a).2.1 (hz a).2.2.1 u
    have h1 := hrrv a γ hγ u w' hu hw'
    have h3 : LocalCorrespondence.Ext.Im (e a) w' u := hw'
    have h2 := hU a u w' h3
    exact h1.trans (congrFun (congrFun h2 0) 0).symm
  have hVρ : ∀ u, (r _ _ σ).ρ u = X.val * Matrix.diagonal (fun a => (U a).ρ u 0 0) * X⁻¹.val := by
    intro u
    rw [← hX u, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  refine ⟨fun g => Matrix.diagonal fun k => rr k g 0 0, 0, hWD, ?_, ?_⟩
  · intro γ hγ u hu
    rw [Matrix.trace_diagonal, map_sum, ArtinGaloisProofs.RankOneHeckeRestriction.nrm_zero, one_mul, LocalCorrespondence.WD.tr, hVρ u, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun a _ => hkey γ hγ u hu a
  · intro _
    refine ⟨1, X⁻¹, by simp, fun _ => Commute.one_left _, Commute.one_left _, ?_, fun γ hγ u hu => ?_⟩
    · rw [hVN]
      simp
    · simp only [one_zpow, Units.val_one, Matrix.mul_one, ArtinGaloisProofs.RankOneHeckeRestriction.nrm_zero, one_smul]
      rw [Matrix.diagonal_map (map_zero _)]
      have hd : (Matrix.diagonal fun k => B.iC (rr k γ 0 0)) = Matrix.diagonal fun a => (U a).ρ u 0 0 := by
        congr 1
        funext a
        exact hkey γ hγ u hu a
      rw [hd, hVρ u, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
