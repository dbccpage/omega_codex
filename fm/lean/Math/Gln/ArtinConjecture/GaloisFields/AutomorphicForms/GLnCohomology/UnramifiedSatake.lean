import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.UnramifiedComponents
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.UnramifiedParameters
set_option autoImplicit false
open NumberField Filter Polynomial Matrix ArtinSoluble ArtinSoluble.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedSatakeFactor

theorem detOn_top {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : LocalCorrespondence.detOn A ⊤ = A.det := by
  have h : ∀ a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)), A.mulVecLin a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := fun _ _ => trivial
  unfold LocalCorrespondence.detOn
  rw [dif_pos h, ← LinearMap.det_conj _ (Submodule.topEquiv : (⊤ : Submodule ℂ (Fin n → ℂ)) ≃ₗ[ℂ] Fin n → ℂ)]
  exact (congrArg LinearMap.det (LinearMap.ext fun v => rfl)).trans (LinearMap.det_toLin' A)

theorem linv_eq_prod_charpoly_roots_of_unramified {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) (hV : V.Unr) (Φ : x.W) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = ((V.ρ Φ).charpoly.roots.map fun r => 1 - (x.q : ℂ) ^ (-s) * r).prod := by
  have e : V.inertiaInvariantsKerMonodromy = ⊤ := by simp [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, hV.1, hV.2]
  have h : (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).det = (V.ρ Φ).charpolyRev.eval ((x.q : ℂ) ^ (-s)) := by
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite (Polynomial.eval ((x.q : ℂ) ^ (-s)))]
    ring
  rw [LocalCorrespondence.WD.WeilDeligneLFactorInv, e, detOn_top, h, ArtinGaloisProofs.UnramifiedParameterAlgebra.charpolyRev_roots,
    Polynomial.eval_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun r _ => ?_)
  simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  ring

theorem par_of_sat (π : Form) (g : RamanujanSelberg.Form π.K) (w : RamanujanSelberg.Pl π.K) (a : Multiset ℂ) (hn : g.n = π.f.n)
    (hs : ArtinGalois.GLnCohomologyOccurrence.SameRep π g) (hw : RamanujanSelberg.Sat w g.φ a) :
    ∃ V, π.IsPar w V ∧ V.Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a := by
  obtain ⟨m, hm, φ, hc⟩ := g
  simp only [ArtinGalois.GLnCohomologyOccurrence.SameRep] at hn hs hw
  subst hn
  obtain ⟨P, hP⟩ := Form.exists_isCusp π
  have hl : RamanujanSelberg.Link φ P := Form.FC.link π.f.pos hc (by filter_upwards [hs, hP.sat] with v h1 h2 using h1 _ h2)
  obtain ⟨hsph, hsat⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ φ P w hl).1 a hw
  obtain ⟨ar, ε, r, L⟩ := Form.FC.llc.2.2.1
  obtain ⟨σ, hI, hV⟩ := hP.par L w
  obtain ⟨hu, hr⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.rec_unr L σ P hI
  exact ⟨r _ _ σ, (hV _).2 (Form.FC.iso_refl _), hu.2 hsph, fun Φ hΦ => (hr hsph Φ hΦ).trans hsat⟩

end ArtinGaloisProofs.UnramifiedSatakeFactor

theorem ArtinGalois.GLnCohomologyOccurrence.unrSat_holds : ArtinGalois.GLnCohomologyOccurrence.UnrSat := by
  unfold ArtinGalois.GLnCohomologyOccurrence.UnrSat
  intro π g v a _ hn hs hw
  obtain ⟨V, hV, hu, hr⟩ := ArtinGaloisProofs.UnramifiedSatakeFactor.par_of_sat π g (π.pl v) a hn hs hw
  refine ⟨⟨V, hV, hu⟩, ?_⟩
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf (π.pl v))
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (Nat.cast_injective.comp (Nat.pow_right_injective (Form.FC.one_lt_q (LocalCorrespondence.lf (π.pl v))))) fun m => ?_)
  have e := hV.euler_spec hΦ (-(m : ℂ))
  rw [ArtinGaloisProofs.UnramifiedSatakeFactor.linv_eq_prod_charpoly_roots_of_unramified V hu, hr Φ hΦ, neg_add, Complex.cpow_add _ _ (Form.FC.q_ne _), neg_neg,
    Complex.cpow_natCast] at e
  have hq : ((RamanujanSelberg.q (π.pl v) ^ (-π.x) : ℝ) : ℂ) = ((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-(π.x : ℂ)) := by
    rw [RamanujanSelberg.q, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg]
    rfl
  show Polynomial.eval _ (π.euler (π.pl v)) = _
  simp only [Function.comp_apply, Nat.cast_pow]
  rw [e, hq, ArtinSoluble.Z.ofRoots, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun r _ => ?_)
  simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  ring
