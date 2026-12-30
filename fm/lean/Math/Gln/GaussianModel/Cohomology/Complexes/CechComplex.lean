import Gln.GaussianModel.Cohomology.Complexes.Defs
import Gln.GaussianModel.Cohomology.Complexes.LargeModules
import Gln.GaussianModel.Ramanujan.Module.Large.OrdinaryCohomology

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits RamanujanBound RamanujanBound.Variety RamanujanBound.Axes

variable {k : Type} [Field k] {X : Variety k} {R : Type} [Ring R] [Algebra k R] {r : ℕ}

variable (X R) in
abbrev partsC := (parts X R).mapHomologicalComplex (.up ℤ)

section
variable {M N P : GrMod X.deg (ModuleCat.{0} R)} {K : GradedComplex X.deg R}

theorem IsLin.add {p : P ⟶ M} {s : M ⟶ P} {p' : P ⟶ N} {s' : N ⟶ P} (e : p ≫ s + p' ≫ s' = 𝟙 _) (h : IsLin M) (h' : IsLin N) : IsLin P := fun c => by
  rw [← Category.comp_id (defect P c), ← e, Preadditive.comp_add, reassoc_of% defect_comp, reassoc_of% defect_comp, h c, h' c]; simp

theorem IsLin.away (h : IsLin M) (y : Axes.Form X.deg) : IsLin ((y.away R).obj M) := fun c =>
  y.away_hom_ext (y.inverts_away _) (by rw [← defect_comp, h c]; simp)

theorem isLin_cech (h : ∀ n, IsLin (K.X n)) (l : List (Axes.Form X.deg)) (n : ℤ) : IsLin (((Axes.Cech.on R l).F.obj K).X n) := by
  induction l generalizing n with
  | nil => exact fun _ => ((HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)).eq_of_src ..
  | cons y l ih =>
    exact .add (CochainComplex.mappingCocone.id_X _ n _ rfl)
      (.add congr($(biprod.total (X := (Axes.Cech.on R l).F.obj K) (Y := (y.awayComplex R).F.obj K)).f n) (ih n) ((h n).away y)) ((ih _).away y)

theorem exists_partsC (h : ∀ n, IsLin (K.X n)) : ∃ L, Nonempty ((partsC X R).obj L ≅ K) := by
  choose M e using fun n => (h n).essImage
  replace e n := (e n).some
  obtain ⟨d, w⟩ : ∃ d : ∀ i j, M i ⟶ M j, ∀ i j, (parts X R).map (d i j) = (e i).hom ≫ K.d i j ≫ (e j).inv := ⟨_, fun _ _ => Functor.map_preimage ..⟩
  refine ⟨⟨M, d, fun i j n => (parts X R).map_injective ?_, fun i j l _ _ => (parts X R).map_injective ?_⟩, ⟨HomologicalComplex.Hom.isoOfComponents e fun i j _ => ?_⟩⟩
  · rw [w, K.shape i j n, Functor.map_zero, zero_comp, comp_zero]
  · rw [Functor.map_comp, w, w, Functor.map_zero]; simp
  · change _ = (parts X R).map (d i j) ≫ (e j).hom
    rw [w]; simp

end

abbrev Polar.Sat (S : Polar X r) (K : CochainComplex (X.Rep R) ℤ) (a : X.G) : Prop := S.axes.Saturated ((partsC X R).obj K) a

def Polar.elements (S : Polar X r) (M : X.Rep R) : (S.toSystem.fits S.polarises).affine.Elements (fun g => g) (toGr M) M.toMod where
  sub _ _ := rfl
  of g := .mk' (fun m : M.Part g => m.1) fun _ _ => rfl
  injective _ := Variety.Rep.Part.val_injective
  mem_deg := ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨n, e⟩ => e ▸ Variety.Rep.Part.mem n⟩
  of_act := toGr_act

theorem Polar.sat_of_good (S : Polar X r) {K : CochainComplex (X.Rep R) ℤ} {a : X.G} (h : ∀ n, (K.X n).Good a) : S.Sat K a :=
  saturated_of_terms fun n => ((S.elements (K.X n)).good_iff a).2 (h n)

theorem Polar.sat_single (S : Polar X r) {M : X.Rep R} {a : X.G} (h : M.Good a) : S.Sat ((HomologicalComplex.single _ _ 0).obj M) a :=
  Saturated.of_iso (((S.elements M).good_iff a).2 h) ((HomologicalComplex.singleMapHomologicalComplex (parts X R) _ 0).app M).symm

theorem Polar.Sat.shift {S : Polar X r} {K : CochainComplex (X.Rep R) ℤ} {a : X.G} (h : S.Sat K a) (n : ℤ) : S.Sat (K⟦n⟧) a :=
  (saturated_shift h n).of_iso (((partsC X R).commShiftIso n).app K).symm

variable [X.Projective] [Norm R] [Neumann R] (S : Polar X r)

theorem Polar.isIso_toLarge {E F : Cx X R} (f : E ⟶ F) : IsIso ((S.toLarge R).map f) ↔ IsIso f :=
  have ⟨_, _, t⟩ := IsTri.cone f
  (t.map _).isIso_left.trans (S.isZero_toLarge.trans t.isIso_left.symm)

theorem Polar.isIso_Q {K L} (f : K ⟶ L) : IsIso ((partsC X R ⋙ S.axes.Q R).map f) ↔ IsIso ((Cx.Q X R).map f) :=
  (NatIso.isIso_map_iff (S.toLargeQ R) f).symm.trans (S.isIso_toLarge ((Cx.Q X R).map f))

omit [X.Projective] [Norm R] [Neumann R] [Algebra k R] in
private theorem good_cech (K : GradedComplex X.deg R) (n a) : S.axes.Good (((S.axes.cech R).obj K).X n) a := fun j => by
  obtain ⟨ι, _, N, p, s, e, h⟩ := S.axes.exists_charts K n
  have key {F G : GrMod X.deg (ModuleCat.{0} R) ⥤ ModuleCat.{0} R} [F.Additive] [G.Additive] (τ : F ⟶ G) (_ : ∀ i, IsIso (τ.app (N i))) :
      IsIso (τ.app (((S.axes.cech R).obj K).X n)) := ⟨∑ i, G.map (p i) ≫ inv (τ.app _) ≫ F.map (s i),
    by simpa [Preadditive.comp_sum, ← τ.naturality_assoc] using F.congr_map e, by simpa [Preadditive.sum_comp] using G.congr_map e⟩
  exact key (Functor.whiskerLeft (HomologicalComplex.single _ _ 0) (S.axes.toH R a j)) fun i => have ⟨l, v⟩ := h i
    good_of_inverts (S.axes.form l) ⟨1, Ideal.subset_span ⟨l, (pow_one _).symm⟩⟩ v a j

theorem exists_good (K : CochainComplex (X.Rep R) ℤ) : ∃ (L : _) (s : K ⟶ L), IsIso ((Cx.Q X R).map s) ∧ ∀ a n, (L.X n).Good a := by
  obtain ⟨S⟩ : Nonempty (Polar X _) := ⟨polar X⟩
  obtain ⟨L, ⟨e⟩⟩ := exists_partsC (K := (S.axes.cech R).obj ((partsC X R).obj K))
    (by unfold Axes.cech; exact isLin_cech (K := (partsC X R).obj K) (fun n => isLin_toGr (K.X n)) _)
  obtain ⟨s, h⟩ := (partsC X R).map_surjective (X := K) ((S.axes.toCech R).app _ ≫ e.inv)
  refine ⟨L, s, (S.isIso_Q s).1 ?_, fun a n => ((S.elements (L.X n)).good_iff a).1
    (Saturated.of_iso (good_cech S _ n a) ((HomologicalComplex.eval _ _ n ⋙ HomologicalComplex.single _ _ 0).mapIso e.symm))⟩
  rw [Functor.comp_map, h, Functor.map_comp]; infer_instance

theorem Polar.exists_sat (K : CochainComplex (X.Rep R) ℤ) : ∃ (L : _) (s : K ⟶ L), IsIso ((Cx.Q X R).map s) ∧ ∀ a, S.Sat L a :=
  have ⟨L, s, i, h⟩ := exists_good K; ⟨L, s, i, fun a => S.sat_of_good (h a)⟩

theorem exists_model (E : Cx X R) : ∃ K : CochainComplex (X.Rep R) ℤ, (∀ a n, (K.X n).Good a) ∧ Nonempty (E ≅ (Cx.Q X R).obj K) := by
  obtain ⟨K, rfl⟩ := Derived.exists_Q E
  obtain ⟨L, s, _, h⟩ := exists_good K
  exact ⟨L, h, ⟨asIso ((Cx.Q X R).map s)⟩⟩

theorem exists_arrow {E F : Cx X R} (f : E ⟶ F) : ∃ (K L : CochainComplex (X.Rep R) ℤ) (u : K ⟶ L), (∀ a n, (K.X n).Good a) ∧ (∀ a n, (L.X n).Good a) ∧
    Nonempty (Arrow.mk f ≅ .mk ((Cx.Q X R).map u)) := by
  obtain ⟨K, h, ⟨e⟩⟩ := exists_model E
  obtain ⟨F, rfl⟩ := Derived.exists_Q F
  obtain ⟨Y, u, s, _, w⟩ := Derived.exists_left_fraction (e.inv ≫ f)
  obtain ⟨L, t, _, h'⟩ := exists_good Y
  exact ⟨K, L, u ≫ t, h, h', ⟨Arrow.isoMk' _ _ e (asIso ((Cx.Q X R).map s) ≪≫ asIso ((Cx.Q X R).map t)) (by simp [← w])⟩⟩

private theorem preserves_parts (K : ℕ → CochainComplex (X.Rep R) ℤ) (h : ∀ n a, S.Sat (K n) a) :
    PreservesLimit (Discrete.functor K) (partsC X R ⋙ S.axes.Q R) :=
  have := S.axes.preservesLimit_Q R (fun n => (partsC X R).obj (K n)) h
  have : PreservesLimit (Discrete.functor K ⋙ partsC X R) (S.axes.Q R) :=
    preservesLimit_of_iso_diagram (K₁ := Discrete.functor fun n => (partsC X R).obj (K n)) _ (Discrete.natIso fun _ => .refl _)
  inferInstance

private theorem preserves_Q (K : ℕ → CochainComplex (X.Rep R) ℤ) (h : ∀ n a, S.Sat (K n) a) : PreservesLimit (Discrete.functor K) (Cx.Q X R) :=
  Serre.preserves_pi (Derived.HomotopyToDerived _) (Derived.null (negligible X R)).trW K fun Y s i => by
    choose Z t i' h' using fun n => S.exists_sat (Y n)
    have := preserves_parts S K h
    have := preserves_parts S Z h'
    have _i n := (S.isIso_Q (s n ≫ t n)).2 (by rw [Functor.map_comp]; exact IsIso.comp_isIso' (i n) (i' n))
    refine ⟨Z, t, i', (S.isIso_Q _).1 ?_⟩
    generalize partsC X R ⋙ S.axes.Q R = Φ at *
    exact .of_isIso_fac_right (f := piComparison Φ Z) (h := piComparison Φ K ≫ Limits.Pi.map fun n => Φ.map (s n ≫ t n))
      (Pi.hom_ext _ _ fun n => by rw [Category.assoc, piComparison_comp_π, ← Φ.map_comp]; simp)

private theorem exists_family (F : Discrete ℕ ⥤ Cx X R) : ∃ K, (∀ n a, S.Sat (K n) a) ∧ Nonempty (Discrete.functor K ⋙ Cx.Q X R ≅ F) := by
  choose K h e using fun n => exists_model (F.obj ⟨n⟩)
  exact ⟨K, fun n a => S.sat_of_good (h n a), ⟨Discrete.natIso fun n => (e n.as).some.symm⟩⟩

instance : HasProductsOfShape ℕ (Cx X R) := ⟨fun F =>
  have ⟨K, h, ⟨e⟩⟩ := exists_family (polar X) F
  have := preserves_Q _ K h
  hasLimit_of_iso e⟩

instance : PreservesLimitsOfShape (Discrete ℕ) (S.toLarge R) := ⟨fun {F} =>
  have ⟨K, h, ⟨e⟩⟩ := exists_family S F
  have := preserves_Q S K h
  have := preserves_parts S K h
  have := preservesLimit_of_natIso (Discrete.functor K) (S.toLargeQ R).symm
  have := preservesLimit_of_preserves_limit_cone (F := S.toLarge R) (isLimitOfPreserves (Cx.Q X R) (productIsProduct K))
    (isLimitOfPreserves (Cx.Q X R ⋙ S.toLarge R) (productIsProduct K))
  preservesLimit_of_iso_diagram _ e⟩

end GaussianCohomology.Cut
