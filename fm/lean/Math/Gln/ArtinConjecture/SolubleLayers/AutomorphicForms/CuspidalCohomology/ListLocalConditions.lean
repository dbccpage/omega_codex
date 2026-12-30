import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AutomorphicDefs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.Isotypic
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter Matrix ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ finitePlaceInclusion₂ cpt)
open Z.K (cob)
variable {f : Z.Form} {P : AutomorphicRepresentationsGL.Cusp f.K (Fin f.f.n)} (hP : f.IsCusp P) {H : AutomorphicComparison.Rp (ArithmeticGroupCohomology.GLa f.K f.f.n)}
include hP

theorem eigen_eq_ev : ∀ᶠ w in cofinite, ∀ j ≤ f.f.n,
    eigen w (f.euler w) j = UnitaryTraceFormula.ev w f.f.n j (RamanujanSelberg.satR (P.twAbs (f.x + (f.f.n - 1) / 2 : ℝ)) w) :=
  (LocalHarmonicAnalysis.flathAll _ _ P).unr.mono fun w h _ => IsotypicFinitePart.eigen_eq hP (h _ (LocalCoefficients.locF_holds _ _ P w).1)

variable (h : IsFin (E := f.K) (P.twAbs (f.x + (f.f.n - 1) / 2 : ℝ)) H)
include h

theorem form_loc : ∀ w σ, RegularReciprocity.St.LocOf w f.f.φ σ → ∃ T : σ.V →ₗ[ℂ] H.Y, T ≠ 0 ∧ ∀ (g : GL (Fin f.f.n) (w.adicCompletion f.K)) y,
    H.π (finitePlaceInclusion₂ w g) (T y) = ((‖g.val.det‖ ^ (f.x + (f.f.n - 1) / 2 : ℝ) : ℝ) : ℂ) • T (σ.π g y) := by
  intro w σ l
  obtain ⟨i, hi⟩ : ∃ i : σ.V ≃ₗ[ℂ] (P.loc w).Y, ∀ g y, i (σ.π g y) = (P.loc w).π g (i y) :=
    RegularReciprocity.WeilDeligneComparison₂.loc_link RamanujanSelberg.down RamanujanSelberg.satakeLocalComponentProperties_holds RamanujanSelberg.hkL RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.strongMultiplicityOneSatake_holds f.f.pos f.sph l P (Z.Form.FC.link f.f.pos f.f.cusp hP.sat)
  generalize (f.x + (f.f.n - 1) / 2 : ℝ) = z at h ⊢
  obtain ⟨e, he⟩ := IsotypicFinitePart.tw_iso (E := f.K) w P z
  obtain ⟨j, j0, je⟩ := h.loc w
  refine ⟨j ∘ₗ (i ≪≫ₗ e).toLinearMap, fun z => j0 (LinearMap.ext ((i ≪≫ₗ e).surjective.forall.2 (LinearMap.congr_fun z))), fun g y => ?_⟩
  change H.π _ (j (e (i y))) = _ • j (e (i _))
  rw [IsotypicFinitePart.localEmbedding_eq_locGL, ← je, he, hi, map_smul, Complex.ofReal_cpow (norm_nonneg _)]

theorem form_unr : ∀ v, f.Unr v ↔ ∃ x ≠ 0, ∀ g ∈ RamanujanSelberg.KO (f.pl v) f.f.n, H.π (finitePlaceInclusion₂ (f.pl v) g) x = x := fun v =>
  (IsotypicFinitePart.unr_iff hP v).trans (IsotypicFinitePart.sph_tw.symm.trans ⟨IsotypicFinitePart.exists_fix h, fun ⟨_, a, b⟩ => IsotypicFinitePart.sph h a b⟩)

theorem form_sph : ∀ w x, x ≠ 0 → (∀ g ∈ RamanujanSelberg.KO w f.f.n, H.π (finitePlaceInclusion₂ w g) x = x) → (f.euler w).natDegree = f.f.n ∧ ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ j ≤ f.f.n,
    ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w f.f.n) ((RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin f.f.n) _) : _ ⧸ RamanujanSelberg.KO w f.f.n), H.π (finitePlaceInclusion₂ w h.out) x = eigen w (f.euler w) j • x := by
  intro w x a b
  have s := IsotypicFinitePart.sph_tw.1 (IsotypicFinitePart.sph h a b)
  exact ⟨IsotypicFinitePart.natDegree_euler hP s, fun ϖ u j hj => by rw [IsotypicFinitePart.eigen_eq hP s hj]; exact IsotypicFinitePart.hecke h a b u hj⟩

end ArtinSoluble.X.CuspidalCohomology
