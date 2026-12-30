import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicSpaces.DoubleCosetFixed
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.c3
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section selfDualEulerProduct_of_whittakerL1Bound
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cmp_loc (w : AdelicSymplecticBasics.Pl E) (x : GL ι (AdelicSymplecticBasics.Fv E w)) : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {w w' : AdelicSymplecticBasics.Pl E} (h : w' ≠ w) (x : GL ι (AdelicSymplecticBasics.Fv E w)) : ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem gl_ext {g g' : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (h : ∀ w, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL ι (AdelicSymplecticBasics.Fv E w) => x.val a b) (h w))

theorem loc_mem (J : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL ι (AdelicSymplecticBasics.Fv E w))) {w : AdelicSymplecticBasics.Pl E} {x : GL ι (AdelicSymplecticBasics.Fv E w)}
    (h : x ∈ J w) : ArithmeticGroupCohomology.localToAdelicGL w x ∈ ArithmeticGroupCohomology.prodGL J := by
  refine Subgroup.mem_iInf.2 fun w' => ?_
  rw [Subgroup.mem_comap]
  by_cases e : w' = w
  · subst e; rw [cmp_loc]; exact h
  · rw [cmp_loc_ne e]; exact (J w').one_mem

theorem split (J : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL ι (AdelicSymplecticBasics.Fv E w))) (w : AdelicSymplecticBasics.Pl E) {g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)}
    (hg : g ∈ ArithmeticGroupCohomology.prodGL J) : ArithmeticGroupCohomology.localComponentGL w g ∈ J w ∧ (ArithmeticGroupCohomology.localToAdelicGL w (ArithmeticGroupCohomology.localComponentGL w g))⁻¹ * g ∈ ArithmeticGroupCohomology.prodGL J ∧
      ∀ x, (ArithmeticGroupCohomology.localToAdelicGL w (ArithmeticGroupCohomology.localComponentGL w g))⁻¹ * g * ArithmeticGroupCohomology.localToAdelicGL w x = ArithmeticGroupCohomology.localToAdelicGL w x * ((ArithmeticGroupCohomology.localToAdelicGL w (ArithmeticGroupCohomology.localComponentGL w g))⁻¹ * g) := by
  have hw : ArithmeticGroupCohomology.localComponentGL w g ∈ J w := Subgroup.mem_iInf.1 hg w
  refine ⟨hw, (ArithmeticGroupCohomology.prodGL J).mul_mem ((ArithmeticGroupCohomology.prodGL J).inv_mem (loc_mem J hw)) hg, fun x => gl_ext fun w' => ?_⟩
  simp only [map_mul, map_inv]
  by_cases e : w' = w
  · subst e; simp [cmp_loc]
  · simp [cmp_loc_ne e]

theorem dbl_fix_loc {Gf Y : Type} [Group Gf] [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ Gf Y)
    (e : Gf ≃* GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (J : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL ι (AdelicSymplecticBasics.Fv E w))) (w : AdelicSymplecticBasics.Pl E)
    (δ : GL ι (AdelicSymplecticBasics.Fv E w)) {y : Y} (hy : ∀ k, e k ∈ ArithmeticGroupCohomology.prodGL J → π k y = y) :
    ∀ k, e k ∈ ArithmeticGroupCohomology.prodGL J → π k (π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (e.symm.toMonoidHom.comp (ArithmeticGroupCohomology.localToAdelicGL w)) (J w) δ) y) =
      π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (e.symm.toMonoidHom.comp (ArithmeticGroupCohomology.localToAdelicGL w)) (J w) δ) y := by
  intro k hk
  refine dbl_fix π _ (J w) δ ((ArithmeticGroupCohomology.prodGL J).comap e.toMonoidHom) (fun k hk => hy k hk) ?_ ?_ k hk
  · intro u hu
    show e (e.symm (ArithmeticGroupCohomology.localToAdelicGL w u)) ∈ ArithmeticGroupCohomology.prodGL J
    rw [MulEquiv.apply_symm_apply]
    exact loc_mem J hu
  · intro k hk
    have hk' : e k ∈ ArithmeticGroupCohomology.prodGL J := hk
    obtain ⟨h1, h2, h3⟩ := split J w hk'
    refine ⟨ArithmeticGroupCohomology.localComponentGL w (e k), h1, e.symm ((ArithmeticGroupCohomology.localToAdelicGL w (ArithmeticGroupCohomology.localComponentGL w (e k)))⁻¹ * e k), ?_, ?_, ?_⟩
    · show e (e.symm _) ∈ ArithmeticGroupCohomology.prodGL J
      rw [MulEquiv.apply_symm_apply]; exact h2
    · apply e.injective
      show e k = e (e.symm (ArithmeticGroupCohomology.localToAdelicGL w (ArithmeticGroupCohomology.localComponentGL w (e k))) * e.symm ((ArithmeticGroupCohomology.localToAdelicGL w (ArithmeticGroupCohomology.localComponentGL w (e k)))⁻¹ * e k))
      rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, mul_inv_cancel_left]
    · intro h
      apply e.injective
      show e (e.symm _ * e.symm (ArithmeticGroupCohomology.localToAdelicGL w h)) = e (e.symm (ArithmeticGroupCohomology.localToAdelicGL w h) * e.symm _)
      simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
      simpa [mul_assoc] using h3 h
end selfDualEulerProduct_of_whittakerL1Bound
end ArtinGaloisProofs.c3
