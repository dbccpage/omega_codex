import Gln.GaussianModel.Cohomology.Rank.Comparability
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall

noncomputable section
namespace GaussianCohomology
open RamanujanBound CategoryTheory Limits
variable (R M : Type) [Ring R] [AddCommGroup M] [Module R M]

def isSpace : ObjectProperty (ModuleCat.{0} R) := fun M => Module.Finite R M ∧ Module.Projective R M

abbrev Spaces := (isSpace R).FullSubcategory

instance (V : Spaces R) : Module.Finite R V.obj := V.2.1
instance (V : Spaces R) : Module.Projective R V.obj := V.2.2

abbrev Spaces.of [Module.Finite R M] [Module.Projective R M] : Spaces R := ⟨.of R M, ‹_›, ‹_›⟩

variable {R}

instance : (isSpace R).IsClosedUnderIsomorphisms := ⟨fun e ⟨_, _⟩ => ⟨.equiv e.toLinearEquiv, .of_equiv e.toLinearEquiv⟩⟩
instance : (isSpace R).ContainsZero := ⟨_, ModuleCat.isZero_of_subsingleton (.of R PUnit), (Spaces.of R PUnit).2⟩

instance : (isSpace R).IsClosedUnderBinaryProducts := ⟨by
  rintro X ⟨p⟩
  obtain ⟨_, _⟩ := p.prop_diag_obj ⟨.left⟩; obtain ⟨_, _⟩ := p.prop_diag_obj ⟨.right⟩
  exact (isSpace R).prop_of_iso (p.isLimit.conePointsIsoOfNatIso (ModuleCat.binaryProductLimitCone _ _).isLimit (diagramIsoPair _)).symm
    (Spaces.of R (p.diag.obj ⟨.left⟩ × p.diag.obj ⟨.right⟩)).2⟩

instance : (isSpace R).IsClosedUnderFiniteProducts := .mk'

instance : EssentiallySmall.{0} (Spaces R) :=
  have l : isSpace R ≤ ModuleCat.isFG R := fun _ h => h.1
  essentiallySmall_of_fully_faithful (ObjectProperty.ιOfLE l)

variable [Norm R] [Neumann R]

instance : (isSpace R).IsClosedUnderKernels := ⟨fun _ ⟨f, _, h, ⟨_, _⟩, _, _⟩ =>
  (isSpace R).prop_of_iso ((ModuleCat.kernelIsLimit f).conePointUniqueUpToIso h) (Spaces.of R f.hom.ker).2⟩

instance : (isSpace R).IsClosedUnderCokernels := ⟨fun _ ⟨f, _, h, ⟨_, _⟩, _, _⟩ =>
  (isSpace R).prop_of_iso ((ModuleCat.cokernelIsColimit f).coconePointUniqueUpToIso h) (Spaces.of R (_ ⧸ f.hom.range)).2⟩

instance : Abelian (Spaces R) := inferInstance

instance : PreservesFiniteLimits (isSpace R).ι := have := (isSpace R).preservesKernels_ι; Functor.preservesFiniteLimits_of_preservesKernels _
instance : PreservesFiniteColimits (isSpace R).ι := have := (isSpace R).preservesCokernels_ι; Functor.preservesFiniteColimits_of_preservesCokernels _

instance : Length (Spaces R) where
  len V := rdim R V.obj
  len_nonneg _ := realModuleDim_nonneg
  len_add S h := (congrArg _ (elength_add _ (h.map_of_exact (isSpace R).ι))).trans
    (ENNReal.toReal_add (FinDim.ne_top (M := S.X₁.obj)) (FinDim.ne_top (M := S.X₃.obj)))
  isZero_of_len {V} h := have := realDim_eq_zero_iff.1 h; .of_full_of_faithful_of_isZero (isSpace R).ι V (ModuleCat.isZero_of_subsingleton V.obj)

theorem Spaces.len_eq (V : Spaces R) : len V = rdim R V.obj := rfl

theorem Spaces.rank_eq {V W : Spaces R} (f : V ⟶ W) : RamanujanBound.rank f = linearMapRealRank f.hom.hom :=
  congrArg ENNReal.toReal (erank_eq_objectLength (f := (isSpace R).ι.map f) ((isSpace R).ι.map (factorThruImage f)) ((isSpace R).ι.map (image.ι f))
    (by rw [← Functor.map_comp, image.fac])).symm

theorem Spaces.exists_quasi {V W : Spaces R} (f : V ⟶ W) : ∃ g, f ≫ g ≫ f = f :=
  let ⟨g, h⟩ := GaussianCohomology.exists_quasi f.hom.hom; ⟨ObjectProperty.homMk (ModuleCat.ofHom g), by ext x; exact h x⟩

variable (R) in
theorem exists_space [FinDim R M] : ∃ (V : Spaces R) (f : M →ₗ[R] V.obj), moduleLength R f.ker = 0 ∧ moduleLength R (V.obj ⧸ f.range) = 0 := by
  obtain ⟨n, f, h⟩ := exists_coordinates R M
  obtain ⟨B, l, _, e⟩ := exists_closure f.range
  obtain ⟨g, k⟩ : ∃ g : M →ₗ[R] B, moduleLength R g.ker = 0 := exists_null_ker (e.trans (linearMapRealRank_of_null_ker h)).ge
  exact ⟨.of R B, g, k, moduleDim_eq_zero_iff_realDim_nonpos.2 (by linarith [linearMapRealRank_add_coker g, linearMapRealRank_of_null_ker k, e.trans (linearMapRealRank_of_null_ker h)])⟩

end GaussianCohomology
