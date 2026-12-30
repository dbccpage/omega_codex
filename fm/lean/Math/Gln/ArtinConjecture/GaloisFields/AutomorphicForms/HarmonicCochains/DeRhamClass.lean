import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.OperatorTransfer
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Smoothing
set_option autoImplicit false
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open CategoryTheory MeasureTheory Filter Function
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (OpenLev IsStarShapedChart Disc)
open LocallySymmetricDeRham.BasicFormResolution (BasicForms dG)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.c2a
open AutomorphicCohomology AutomorphicCohomology.PointwiseExactness AutomorphicCohomology.CoefficientDeRhamExactness AutomorphicCohomology.CoefficientFormAcyclicity AutomorphicCohomology.DeRhamHeckeComparison
variable {G A ι κ δ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype δ] [DecidableEq δ] [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  (w : S.CoefficientSystem δ) {Γ : Subgroup (G × Gf)} {T : Type} [CommRing T] [Algebra ℂ T] {L : ArithmeticGroupCohomology.Level ℂ Gf} {k : ℕ}
theorem heck_eq_formOf_of_action_eq_transl (a : L.Act T) (hf : FlatFrameProperties Gf w) (c : Frm G Gf ι δ) (hc : Form w Γ L c ∧ HasFormDegree k c) (t : MonoidAlgebra ℂ Gf)
    (v : ArithmeticGroupCohomology.Fn a (δ → BasicForms S (z0 S) k)) (hv : v.val = ArithmeticGroupCohomology.transl _ t (mkF w a hf c hc).val) :
    heckeActionForm t c = formOf w a hf v :=
  flt_ext w fun b => by
    rw [flt_formOf]
    funext x
    show evF w x.1 b (ArithmeticGroupCohomology.transl _ t (fun y => c (x.1, y)) x.2) = evN x.1 b (v.val x.2)
    rw [hv, ← LocallySymmetricDeRham.BasicFormResolution.transl_lin, ← LocallySymmetricDeRham.BasicFormResolution.transl_lin]
    rfl
set_option maxHeartbeats 800000 in
theorem deRham_class_map_hecke_natural (hLG : HasCompactOpenSubgroupBasis Gf) (hStar : IsStarShapedChart S) (a : L.Act T) (hDisc : Disc Γ) (hO : OpenLev L)
    (hC : IsCompact (L.K : Set Gf)) (k : ℕ) : ∃ cl, ClMap w Γ a k cl ∧ ∀ (t : MonoidAlgebra ℂ Gf)
      (ψ : coefficientModule a (matRep (w.W.comp ((MonoidHom.fst G Gf).comp Γ.subtype))) ((MonoidHom.snd G Gf).comp Γ.subtype) ⟶
        coefficientModule a (matRep (w.W.comp ((MonoidHom.fst G Gf).comp Γ.subtype))) ((MonoidHom.snd G Gf).comp Γ.subtype)),
      (∀ f g, (show ArithmeticGroupCohomology.Fn a (δ → ℂ) from ψ.hom f).1 g = ArithmeticGroupCohomology.transl _ t (show ArithmeticGroupCohomology.Fn a (δ → ℂ) from f).1 g) →
      ∀ c, Form w Γ L c → HasFormDegree k c → dExt w c = 0 →
        cl (heckeActionForm t c) = ((groupCohomology.functor T Γ k).map ψ).hom (cl c) := by
  obtain ⟨hEP, hFlatFrameAtMovingPoint, hCalc, -⟩ := AutomorphicCohomology.deRhamInputs_holds
  have hf := fp (S := S) w hFlatFrameAtMovingPoint hLG
  have hDG := LocallySymmetricDeRham.BasicFormResolution.basicFormResolution_dG_holds LocallySymmetricDeRham.calc_holds G A ι κ Gf S hLG 0 (z0 S)
  have hD : ∀ k n, n ∈ BasicForms S (z0 S) k → dG S n ∈ BasicForms S (z0 S) (k + 1) := fun k n hn => (hDG k n hn).1
  have hDD : ∀ k n, n ∈ BasicForms S (z0 S) k → dG S (dG S n) = 0 := fun k n hn => (hDG k n hn).2
  obtain ⟨hE0, hE⟩ := LocallySymmetricDeRham.BasicFormResolution.exG_holds LocallySymmetricDeRham.calc_holds LocallySymmetricDeRham.poincareLemmaSymmetricSpace_holds G A ι κ Gf S hLG hStar 0 (z0 S)
  have hq := quot_id (Γ := Γ) S hDisc hO hC
  obtain ⟨f, -, hfS, hfK, hfZ, hfU, hLF, hsum⟩ := LocallySymmetricDeRham.BasicFormResolution.invariantPartitionOfUnity_holds G A ι κ Gf S hLG Γ 0 (z0 S) Γ Gf (ii Γ)
    (MonoidHom.id Gf) (MonoidHom.id Γ) L hq
  have hA := LocallySymmetricDeRham.BasicFormResolution.adC_holds G A ι κ Gf S hLG
  have hK := LocallySymmetricDeRham.BasicFormResolution.kernelActsTriviallyOnBasicForms_of_quot hq hA
  have hs := hq.πs
  have hps := hq.ps
  let R := TwistedDeRhamComplex (TwistedCoefficientAction w Γ) (hh Γ) hD a (ii Γ) hDD
  let Q : LocallySymmetricDeRham.KernelRepresentationShift.AcyclicResolution₂ T Γ := ⟨coefficientModule a (matRep (TwistedCoefficientAction w Γ)) (ii Γ), R.X, R.d, eR (TwistedCoefficientAction w Γ) (hh Γ) a (ii Γ),
    R.sq, eR_injective _ _ a _, d0_iff _ _ hD a _ hDD hE0, twistedDeRhamComplex_exact _ _ hD a _ hDD hE,
    fun k j x => acyclic_coefficientModule a hs hps hfS hfK hfZ hfU hLF (TwistedCoefficientAction w Γ) hq hK hsum k j x⟩
  have hcalc := hCalc G A ι κ Gf δ S w hLG Γ L
  have cl0 : ∀ k, LocallySymmetricDeRham.KernelRepresentationShift.AcyclicResolution₂.cl k Q 0 = 0 := fun k => by
    have := LocallySymmetricDeRham.KernelRepresentationShift.cl_lin k Q 0 0 1 ⟨fun γ => map_zero _, map_zero _⟩ ⟨fun γ => map_zero _, map_zero _⟩
    simpa using this
  let P : Frm G Gf ι δ → Prop := fun c => Form w Γ L c ∧ HasFormDegree k c
  have mkC : ∀ c (hc : P c), dExt w c = 0 → (R.d k).hom (mkF w a hf c hc) = 0 :=
    fun c hc h => ArithmeticGroupCohomology.Fn.ext (a := a) (N := δ → BasicForms S (z0 S) (k + 1)) fun g => funext fun b => Subtype.ext (funext fun x => by
      show LocallySymmetricDeRham.dExt S (flt w c b) (x, g) = 0
      rw [← hf.de c hc.1.2, h, flt_zero]; rfl)
  have minv : ∀ c (hc : P c) γ, rw' w a Γ k γ (mkF w a hf c hc) = mkF w a hf c hc := fun c hc γ => mk_inv w a hf c hc γ
  refine ⟨fun c => if h : P c then LocallySymmetricDeRham.KernelRepresentationShift.AcyclicResolution₂.cl k Q (mkF w a hf c h) else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c c' s hcF hcD hcc hc'F hc'D hc'c
    have h'' : P (s • c + c') := ⟨(hcalc.1 c c' s hcF hc'F).1, fun x p hp => by simp [hcD x p hp, hc'D x p hp]⟩
    simp only [dif_pos h'', dif_pos (show P c from ⟨hcF, hcD⟩), dif_pos (show P c' from ⟨hc'F, hc'D⟩)]
    rw [mk_lin w a hf c c' ⟨hcF, hcD⟩ ⟨hc'F, hc'D⟩ s h'', ← algebraMap_smul T s]
    exact LocallySymmetricDeRham.KernelRepresentationShift.cl_lin k Q _ _ _ ⟨minv c _, mkC c _ hcc⟩ ⟨minv c' _, mkC c' _ hc'c⟩
  · intro x
    obtain ⟨v, ⟨hv, hvc⟩, rfl⟩ := LocallySymmetricDeRham.KernelRepresentationShift.cl_surj k Q x
    have hP := formOf_form w a hf v hv
    refine ⟨formOf w a hf v, hP.1, hP.2, ?_, ?_⟩
    · rw [d_formOf w a hD hf v]
      exact (congrArg (formOf w a hf) hvc).trans (formOf_zero w a hf)
    · exact (dif_pos hP).trans (congrArg (LocallySymmetricDeRham.KernelRepresentationShift.AcyclicResolution₂.cl k Q) (mk_formOf w a hf v hP))
  · intro c hcF hcD hcc
    have hc : P c := ⟨hcF, hcD⟩
    have hzF : Form w Γ L (0 : Frm G Gf ι δ) := by
      have := (hcalc.1 c c (-1) hcF hcF).1
      rwa [show (-1 : ℂ) • c + c = 0 by funext x; simp] at this
    have hzd : dExt w (0 : Frm G Gf ι δ) = 0 := by
      have := (hcalc.1 c c (-1) hcF hcF).2.1
      rw [show (-1 : ℂ) • c + c = 0 by funext x; simp] at this
      rw [this]; funext x; simp
    simp only [dif_pos hc]
    rcases k with _ | k'
    · constructor
      · intro h0
        have hm := LocallySymmetricDeRham.KernelRepresentationShift.cl_zero Q _ ⟨minv c hc, mkC c hc hcc⟩ h0
        have c0 : c = 0 := by
          rw [← formOf_mk w a hf c hc]
          exact (congrArg (formOf w a hf) hm).trans (formOf_zero w a hf)
        exact ⟨0, hzF, by rw [hzd, c0]⟩
      · rintro ⟨β, hβF, hβ⟩
        have c0 : c = 0 := flt_ext w fun b => by
          rw [flt_zero]
          exact LocallySymmetricDeRham.BasicFormResolution.eq_zero_of_hasDegree_zero_of_exact (deg_flt w hcD b) (by rw [← hβ]; exact (hf.de β hβF.2 b).symm)
        have : mkF w a hf c hc = 0 := ArithmeticGroupCohomology.Fn.ext (a := a) (N := δ → BasicForms S (z0 S) 0) fun g => funext fun b => Subtype.ext (funext fun x => by
          show flt w c b (x, g) = 0
          rw [c0, flt_zero]; rfl)
        rw [this]; exact cl0 0
    · rw [LocallySymmetricDeRham.KernelRepresentationShift.cl_ker k' Q _ ⟨minv c hc, mkC c hc hcc⟩]
      constructor
      · rintro ⟨u, hu, hdu⟩
        have hP := formOf_form w a hf u hu
        refine ⟨formOf w a hf u, hP.1, ?_⟩
        rw [d_formOf w a hD hf u]
        exact (congrArg (formOf w a hf) hdu).trans (formOf_mk w a hf c hc)
      · rintro ⟨β, hβF, hβ⟩
        have hpd := (hcalc.2.1 β hβF).2.2.2.2.2.2.1 k'
        have hP : Form w Γ L (degreePart₂ k' β) ∧ HasFormDegree k' (degreePart₂ k' β) := ⟨hpd.1, fun x p h => if_neg h⟩
        have hdc : dExt w (degreePart₂ k' β) = c := by
          rw [hpd.2.1, hβ]; funext x p
          unfold degreePart₂; split_ifs with h
          · rfl
          · exact (hcD x p h).symm
        exact ⟨mkF w a hf _ hP, fun γ => mk_inv w a hf _ hP γ, mk_d w a hD hf _ c hP hc hdc⟩
  · intro c t hcF hcD hcc
    have hc : P c := ⟨hcF, hcD⟩
    have hv : ∀ γ, rw' w a Γ k γ (t • mkF w a hf c hc) = t • mkF w a hf c hc := fun γ => by
      rw [map_smul, minv c hc]
    have hP := formOf_form w a hf _ hv
    rw [heckeActionForm_eq_formOf_smul w a hf c hc t]
    show (if h : P (formOf w a hf (t • mkF w a hf c hc)) then LocallySymmetricDeRham.KernelRepresentationShift.AcyclicResolution₂.cl k Q (mkF w a hf _ h) else 0) =
      t • (if h : P c then LocallySymmetricDeRham.KernelRepresentationShift.AcyclicResolution₂.cl k Q (mkF w a hf c h) else 0)
    rw [dif_pos hP, dif_pos hc]
    have := LocallySymmetricDeRham.KernelRepresentationShift.cl_lin k Q _ 0 t ⟨minv c hc, mkC c hc hcc⟩ ⟨fun γ => map_zero _, map_zero _⟩
    simp only [add_zero, cl0] at this
    exact (congrArg (LocallySymmetricDeRham.KernelRepresentationShift.AcyclicResolution₂.cl k Q) (mk_formOf w a hf _ hP)).trans this
  · intro t ψ hψ c hcF hcD hcc
    have hc : P c := ⟨hcF, hcD⟩
    have hOK : HeckeActionCommutes a t (δ → ℂ) := ⟨fun F hF => by
        let Φ : ArithmeticGroupCohomology.Fn a (δ → ℂ) := ⟨F, hF⟩
        have e : ArithmeticGroupCohomology.transl (δ → ℂ) t F = (show ArithmeticGroupCohomology.Fn a (δ → ℂ) from ψ.hom Φ).1 := funext fun g => (hψ Φ g).symm
        rw [e]; exact (show ArithmeticGroupCohomology.Fn a (δ → ℂ) from ψ.hom Φ).2,
      fun s F hF => by
        let Φ : ArithmeticGroupCohomology.Fn a (δ → ℂ) := ⟨F, hF⟩
        have e : ArithmeticGroupCohomology.transl (δ → ℂ) t F = (show ArithmeticGroupCohomology.Fn a (δ → ℂ) from ψ.hom Φ).1 := funext fun g => (hψ Φ g).symm
        have e2 : ArithmeticGroupCohomology.transl (δ → ℂ) t (ArithmeticGroupCohomology.transl (δ → ℂ) (a.op s) F) = (show ArithmeticGroupCohomology.Fn a (δ → ℂ) from ψ.hom (s • Φ)).1 :=
          funext fun g => (hψ (s • Φ) g).symm
        rw [e2, e, map_smul]; rfl⟩
    have hOKN : ∀ j, HeckeActionCommutes a t (δ → BasicForms S (z0 S) j) := fun j => transfer a (BasicForms S (z0 S) j) t hOK
    let F : LocallySymmetricDeRham.KernelRepresentationShift.AcyclicResolution₂.Mor Q Q := ⟨ψ, fun j => hkM a (ii Γ) (TwistedTranslationRep (S := S) (TwistedCoefficientAction w Γ) (hh Γ) j) t (hOKN j),
      fun j v => ArithmeticGroupCohomology.Fn.ext (a := a) (N := δ → BasicForms S (z0 S) (j + 1)) fun g => LocallySymmetricDeRham.BasicFormResolution.transl_lin (dV (S := S) (δ := δ) hD j) t _ g,
      fun m => ArithmeticGroupCohomology.Fn.ext (a := a) (N := δ → BasicForms S (z0 S) 0) fun g => by
        show ArithmeticGroupCohomology.transl _ t (fun y => e₀ (S := S) (δ := δ) ((show ArithmeticGroupCohomology.Fn a (δ → ℂ) from m).1 y)) g =
          e₀ (S := S) (δ := δ) ((show ArithmeticGroupCohomology.Fn a (δ → ℂ) from ψ.hom m).1 g)
        rw [hψ m g]; exact LocallySymmetricDeRham.BasicFormResolution.transl_lin e₀ t _ g⟩
    let v := (F.f k).hom (mkF w a hf c hc)
    have hv : ∀ γ, rw' w a Γ k γ v = v := fun γ => by
      have h1 := Rep.hom_comm_apply (F.f k) γ (mkF w a hf c hc)
      have h2 := minv c hc γ
      exact h1.symm.trans (congrArg (F.f k).hom h2)
    have hP := formOf_form w a hf v hv
    rw [heck_eq_formOf_of_action_eq_transl w a hf c hc t v rfl]
    have hcl : ∀ x (hx : P x), (if h : P x then LocallySymmetricDeRham.KernelRepresentationShift.AcyclicResolution₂.cl k Q (mkF w a hf x h) else (0 : AutomorphicCohomology.latticeCoefficientCohomology w Γ a k)) =
        LocallySymmetricDeRham.KernelRepresentationShift.AcyclicResolution₂.cl k Q (mkF w a hf x hx) := fun x hx => dif_pos hx
    beta_reduce
    rw [hcl _ hP, hcl _ hc, mk_formOf w a hf v hP]
    exact LocallySymmetricDeRham.KernelRepresentationShift.cl_nat k Q Q F _ ⟨minv c hc, mkC c hc hcc⟩
end ArtinGaloisProofs.c2a
