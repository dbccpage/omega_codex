import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.DepthZeroTypes
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.TwistsAndDuals
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.ConjugateUnramifiedTwist
open AutomorphicRepresentationsGL WeilDeligneTheory DefiniteUnitaryGroup
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm cl_eq cl_out)
variable {x y : Pt} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

def cjC (s : ℂ ≃+* ℂ) (χ : BaseChangeAndInduction.Chr x) : BaseChangeAndInduction.Chr x := (Units.map s.toRingHom.toMonoidHom).comp χ
theorem conjChar_apply_val (s : ℂ ≃+* ℂ) (χ : BaseChangeAndInduction.Chr x) (a) : ((cjC s χ a : ℂˣ) : ℂ) = s (χ a) := rfl

theorem conj_cl {ρ ρ₁ : Rp (GLv ι x.v)} {ρ' ρ₁' : Rp (GLv ι' x.v)} {s : ℂ ≃+* ℂ} (h : cl ρ = cl ρ')
    (a : IsConjugateRep s ρ ρ₁) (b : IsConjugateRep s ρ' ρ₁') : cl ρ₁ = cl ρ₁' := by
  obtain ⟨e, E, hE⟩ := cl_eq.1 h
  obtain ⟨f, f1, f2⟩ := a
  obtain ⟨f', f1', f2'⟩ := b
  have hs : ∀ (z : ℂ) u, f.symm (z • u) = s.symm z • f.symm u := fun z u => by
    apply f.injective
    rw [f1]; simp
  let E' : ρ₁.Y ≃ₗ[ℂ] ρ₁'.Y := AddEquiv.toLinearEquiv (f.symm.trans (E.toAddEquiv.trans f')) fun z u => by
    show f' (E (f.symm (z • u))) = z • f' (E (f.symm u))
    rw [hs, map_smul, f1']; simp
  refine cl_eq.2 ⟨e, E', fun g u => ?_⟩
  show f' (E (f.symm (ρ₁.π _ u))) = ρ₁'.π g (f' (E (f.symm u)))
  obtain ⟨u, rfl⟩ := f.surjective u
  rw [← f2, f.symm_apply_apply, f.symm_apply_apply, ← f2']
  congr 1
  exact hE g u

theorem conjClass_class {ρ ρ' : Rp (GLv ι x.v)} {s : ℂ ≃+* ℂ} (h : IsConjugateRep s ρ ρ') : BaseChangeAndInduction.cjA s (cl ρ) = cl ρ' :=
  conj_cl (cl_out (cl ρ)) (isConjugateRep_conjugate s _) h

theorem conjClass_twist (s : ℂ ≃+* ℂ) (χ : BaseChangeAndInduction.Chr x) (a : Cl x) : BaseChangeAndInduction.cjA s (BaseChangeAndInduction.tw χ a) = BaseChangeAndInduction.tw (cjC s χ) (BaseChangeAndInduction.cjA s a) := by
  have h : IsConjugateRep s (twC a.out.2 (χ.comp GeneralLinearGroup.det))
      (twC (cjR s a.out.2) ((cjC s χ).comp GeneralLinearGroup.det)) := by
    obtain ⟨e, e1, e2⟩ := isConjugateRep_conjugate s a.out.2
    refine ⟨e, fun z y => e1 z y, fun g y => ?_⟩
    show e (((χ (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • a.out.2.π g y) =
      ((cjC s χ (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • (cjR s a.out.2).π g (e y)
    rw [e1, e2, conjChar_apply_val]
  show BaseChangeAndInduction.cjA s (cl _) = BaseChangeAndInduction.tw _ (cl _)
  rw [BaseChangeAndInduction.tw_cl, conjClass_class h]

theorem conjClass_pull (f : y.K →+* x.K) (s : ℂ ≃+* ℂ) (a : Cl x) : BaseChangeAndInduction.cjA s (BaseChangeAndInduction.pull f a) = BaseChangeAndInduction.pull f (BaseChangeAndInduction.cjA s a) := by
  have h : IsConjugateRep s (BaseChangeAndInduction.pR f a.out.2) (BaseChangeAndInduction.pR f (cjR s a.out.2)) := by
    obtain ⟨e, e1, e2⟩ := isConjugateRep_conjugate s a.out.2
    exact ⟨e, e1, fun g y => e2 _ y⟩
  show BaseChangeAndInduction.cjA s (BaseChangeAndInduction.pull f a) = BaseChangeAndInduction.pull f (cl _)
  rw [BaseChangeAndInduction.pull_cl]
  have : BaseChangeAndInduction.pull f a = cl (BaseChangeAndInduction.pR f a.out.2) := by rw [← BaseChangeAndInduction.pull_cl, cl_out]
  rw [this, conjClass_class h]

theorem unramified_conjChar (s : ℂ ≃+* ℂ) (z : ℂ) : BaseChangeAndInduction.QuadraticCharacterInduction.Unr (cjC s (BaseChangeAndInduction.nu x z)) :=
  BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.2 fun u hu => by
    show Units.map _ (BaseChangeAndInduction.nu x z u) = 1
    rw [BaseChangeAndInduction.QuadraticCharacterInduction.nu_unit z hu, map_one]

theorem galoisConjUnramifiedTwist_tw_nu {a : Cl x} {m t : ℕ} (h : BaseChangeAndInduction.GaloisConjUnramifiedTwist a m t) (ha : 0 < dm a) (z : ℂ) :
    BaseChangeAndInduction.GaloisConjUnramifiedTwist (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu x z) a) m t := by
  refine ⟨fun s hs => ?_, fun u hu => ?_⟩
  · obtain ⟨z', e⟩ := h.1 s hs
    obtain ⟨z'', e'⟩ : BaseChangeAndInduction.QuadraticCharacterInduction.Unr (cjC s (BaseChangeAndInduction.nu x z) * BaseChangeAndInduction.nu x z' * (BaseChangeAndInduction.nu x z)⁻¹) :=
      BaseChangeAndInduction.QuadraticCharacterInduction.unr_mul (BaseChangeAndInduction.QuadraticCharacterInduction.unr_mul (unramified_conjChar s z) ⟨z', rfl⟩) (BaseChangeAndInduction.QuadraticCharacterInduction.unr_inv ⟨z, rfl⟩)
    refine ⟨z'', ?_⟩
    rw [conjClass_twist, e, BaseChangeAndInduction.tw_tw, BaseChangeAndInduction.tw_tw, ← e']
    congr 1
    exact MonoidHom.ext fun b => by
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, inv_mul_cancel_right]
  · have u1 : u ∈ F.CompletionUnits x.v := F.mem_completionUnits_iff_valued.2 hu
    rw [BaseChangeAndInduction.cc_tw (BaseChangeAndInduction.nu_cont z) ha]
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, BaseChangeAndInduction.QuadraticCharacterInduction.nu_unit z u1, one_pow, one_mul]
    exact h.2 u hu

theorem galoisConjUnramifiedTwist_pull {c : y.K ≃+* x.K} (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) {a : Cl x} {m t : ℕ} (h : BaseChangeAndInduction.GaloisConjUnramifiedTwist a m t) (ha : 0 < dm a) :
    BaseChangeAndInduction.GaloisConjUnramifiedTwist (BaseChangeAndInduction.pull c.toRingHom a) m t := by
  refine ⟨fun s hs => ?_, fun u hu => ?_⟩
  · obtain ⟨z, e⟩ := h.1 s hs
    refine ⟨z, ?_⟩
    rw [conjClass_pull, e, BaseChangeAndInduction.tw_pull, BaseChangeAndInduction.nu_pull tp]
  · rw [BaseChangeAndInduction.cc_pull tp ha]
    have : ‖((Units.map c.toRingHom.toMonoidHom u : x.Kˣ) : x.K)‖ = ‖(u : y.K)‖ := tp.nrm u
    exact h.2 _ (by
      have o := BaseChangeAndInduction.od_units_map_eq tp u
      have : u ∈ F.CompletionUnits y.v := F.mem_completionUnits_iff_valued.2 hu
      exact F.mem_completionUnits_iff_valued.1 (F.mem_completionUnits_iff_ord.2 (o.trans (F.mem_completionUnits_iff_ord.1 this))))
end BaseChangeAndInduction.ConjugateUnramifiedTwist
