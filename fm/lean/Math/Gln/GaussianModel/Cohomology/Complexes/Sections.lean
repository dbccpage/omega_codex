import Gln.GaussianModel.Cohomology.Complexes.Generator

noncomputable section
namespace GaussianCohomology.Cx
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Variety Cut Cut.Gen HomologicalComplex
open scoped ENNReal

variable {k : Type} [Field k] (X : Variety k) [X.Projective] (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] {r : ℕ}

def Γ : Cx X R ⥤ X.Rep R := (sections X R).Γ

instance : (Γ X R).Additive := (sections X R).additive

def toΓ : 𝟭 _ ⟶ of X R ⋙ Γ X R := (sections X R).η

def H (j : ℤ) : Cx X R ⥤ X.Rep R := shiftFunctor _ j ⋙ Γ X R

instance (j : ℤ) : (H X R j).Additive := inferInstanceAs (_ ⋙ Γ X R).Additive

def CohomologyZeroIsoSections : H X R 0 ≅ Γ X R := Functor.isoWhiskerRight (shiftFunctorZero _ ℤ) _

def HShift (n j l : ℤ) (e : n + j = l) : shiftFunctor _ n ⋙ H X R j ≅ H X R l := Functor.isoWhiskerRight (shiftFunctorAdd' _ n j l e).symm (Γ X R)

def unit (j : ℤ) : 𝟭 _ ⟶ of X R ⋙ shiftFunctor _ (-j) ⋙ H X R j :=
  toΓ X R ≫ Functor.whiskerLeft (of X R) (Functor.whiskerRight (shiftFunctorCompIsoId (Cx X R) (-j) j (neg_add_cancel j)).inv (Γ X R))

variable {X R} {E F G : Cx X R} {f : E ⟶ F} {g : F ⟶ G} {M L : X.Rep R} {K K' : CochainComplex (X.Rep R) ℤ} {a : X.G} {i j : ℤ}

def onΓ (γ : (of X R).obj M ⟶ E) : M ⟶ (Γ X R).obj E := (toΓ X R).app M ≫ (Γ X R).map γ

theorem onΓ_comp (γ : (of X R).obj M ⟶ E) (f : E ⟶ F) : onΓ (γ ≫ f) = onΓ γ ≫ (Γ X R).map f :=
  (congrArg _ ((Γ X R).map_comp γ f)).trans (Category.assoc ..).symm

theorem onΓ_map (u : L ⟶ M) (γ : (of X R).obj M ⟶ E) : onΓ ((of X R).map u ≫ γ) = u ≫ onΓ γ :=
  (congrArg _ ((Γ X R).map_comp ..)).trans ((toΓ X R).naturality_assoc u _).symm

@[simp] theorem onΓ_zero : onΓ (0 : (of X R).obj M ⟶ E) = 0 := (congrArg _ ((Γ X R).map_zero ..)).trans comp_zero

def partEquiv (E : Cx X R) (a : X.G) : ((of X R).obj (X.freeOn R R (-a)) ⟶ E) ≃+ ((Γ X R).obj E).Part a :=
  ⟨.ofBijective (fun γ => (onΓ γ).part a (gen R R a 1)) ((sections X R).bij a E), fun γ δ => by simp only [Equiv.toFun_as_coe, Equiv.ofBijective_apply, onΓ, Functor.map_add]; rfl⟩

theorem partEquiv_ev (γ : (of X R).obj M ⟶ E) (x) : partEquiv E a (ev γ a x) = (onΓ γ).part a x := by
  change (onΓ _).part a _ = _
  rw [ev_apply, onΓ_map, part_comp, toHom_gen, one_smul]

theorem partEquiv_comp (γ) (f : E ⟶ F) : partEquiv F a (γ ≫ f) = ((Γ X R).map f).part a (partEquiv E a γ) := congr(($(onΓ_comp γ f)).part a (gen R R a 1))

theorem smul_partEquiv (c : R) (γ) : c • partEquiv E a γ = partEquiv E a (ev γ a (gen R R a c)) := by
  rw [partEquiv_ev]; exact (((onΓ γ).part a ∘ₗ gen R R a).map_smul c 1).symm.trans (by rw [smul_eq_mul, mul_one]; rfl)

theorem Γ_exact (t : IsTri f g) : Exact ((Γ X R).map f).hom ((Γ X R).map g).hom := by
  refine (Mod.exact_iff _ _).2 ⟨congr($(show (Γ X R).map f ≫ (Γ X R).map g = 0 by rw [← Functor.map_comp, t.zero, Functor.map_zero]).mod), fun a n h z => ?_⟩
  obtain ⟨γ, e⟩ := (partEquiv F a).surjective ⟨n, h⟩
  obtain ⟨δ, rfl⟩ := t.lift γ ((partEquiv G a).map_eq_zero_iff.1 (by rw [partEquiv_comp, e]; exact Variety.Rep.Part.ext z))
  exact ⟨_, congr($((partEquiv_comp δ f).symm.trans e).1)⟩

instance : (Γ X R).IsHomological := ⟨fun _ t => (exact_rep _).2 (Γ_exact (isTri_of_mem t))⟩

instance : (Γ X R).Linear k := ⟨fun {E F} f c => Variety.Rep.mod_injective <| Mod.hom_ext' fun a m h => by
  obtain ⟨γ, e⟩ := (partEquiv E a).surjective ⟨m, h⟩
  replace e : (partEquiv E a γ).1 = m := congr($e.1)
  subst e
  have : onΓ γ ≫ (Γ X R).map (c • f) = onΓ γ ≫ (c • (Γ X R).map f) := by
    rw [← onΓ_comp, show γ ≫ (c • f) = (of X R).map (c • 𝟙 _) ≫ γ ≫ f by simp, onΓ_map, onΓ_comp]; simp
  exact congr($this (gen R R a 1).1)⟩

theorem Γ_eq_zero {x : ((Γ X R).obj E).Part a} (h : IsNull R x) : x = 0 := by
  obtain ⟨γ, rfl⟩ := (partEquiv E a).surjective x
  rw [Gen.eq_zero (γ := γ) (h.mostly.mono fun c z => by simpa [smul_partEquiv] using z), map_zero]

theorem toΓ_bijective (L : X.Rep R) [CategoryTheory.Projective L] (E : Cx X R) :
    Bijective fun u : (of X R).obj L ⟶ E => (show L ⟶ _ from (toΓ X R).app L) ≫ (Γ X R).map u := by
  let P (p : Σ a, L.Part a) := X.freeOn R R (-p.1)
  let c : ∐ P ⟶ L := Sigma.desc fun p => toHom p.2
  have w p : Sigma.ι P p ≫ c = toHom p.2 := by simp [c]
  have : Epi c := (epi_rep c).2 <| (Mod.surjective_iff _).2 fun a m h => ⟨_, congr($(w ⟨a, m, h⟩) (gen R R a 1).1).trans
    congr($((toHom_gen (⟨m, h⟩ : L.Part a) 1).trans (one_smul ..)).1)⟩
  have : PreservesColimitsOfShape (Discrete (Σ a, L.Part a)) (of X R) := comp_preservesColimitsOfShape _ (Q X R)
  have col := isColimitOfHasCoproductOfPreservesColimit (of X R) P
  obtain ⟨t, e⟩ := CategoryTheory.Projective.factors (𝟙 L) c
  refine ⟨fun γ δ (h : onΓ γ = onΓ δ) => ?_, fun u => ?_⟩
  · have : (of X R).map c ≫ γ = (of X R).map c ≫ δ := Cofan.IsColimit.hom_ext col _ _ fun p => by
      change (of X R).map _ ≫ _ = (of X R).map _ ≫ _
      simp only [← Functor.map_comp_assoc, w, ← ev_apply]
      exact (partEquiv E _).injective (by simp only [partEquiv_ev, h])
    simpa [← Functor.map_comp_assoc, e] using (of X R).map t ≫= this
  · obtain ⟨δ, z⟩ : ∃ δ : (of X R).obj (∐ P) ⟶ E, ∀ p, (of X R).map (Sigma.ι P p) ≫ δ = (partEquiv E p.1).symm (u.part _ p.2) := ⟨_, Cofan.IsColimit.fac col _⟩
    have : onΓ δ = c ≫ u := Sigma.hom_ext _ _ fun p => free_ext fun x => by
      rw [← onΓ_map, z, reassoc_of% w, toHom_comp, toHom_gen, ← partEquiv_ev, ← smul_partEquiv, AddEquiv.apply_symm_apply]
    exact ⟨(of X R).map t ≫ δ, (onΓ_map t δ).trans (by rw [this, reassoc_of% e])⟩

theorem unit_bijective (L : X.Rep R) [CategoryTheory.Projective L] (E : Cx X R) (j : ℤ) :
    Bijective fun u : ((of X R).obj L)⟦-j⟧ ⟶ E => (show L ⟶ _ from (unit X R j).app L) ≫ (H X R j).map u := by
  have := (toΓ_bijective L (E⟦j⟧)).comp ((shiftNegShift ((of X R).obj L) j).homFromEquiv.bijective.comp
    ⟨(shiftFunctor (Cx X R) j).map_injective, (shiftFunctor (Cx X R) j).map_surjective⟩)
  exact (congrArg Bijective (funext fun u : _ ⟶ E => onΓ_comp (shiftNegShift ((of X R).obj L) j).inv (u⟦j⟧'))).mp this

theorem exists_toH₀ (K : CochainComplex (X.Rep R) ℤ) : ∃ u, K.homologyπ 0 ≫ u = onΓ (cyc K) :=
  ⟨_, (CokernelCofork.IsColimit.desc' (K.homologyIsCokernel (-1) 0 (by simp)) (onΓ (cyc K)) (by rw [← onΓ_map, toCycles_cyc, onΓ_zero])).2⟩

def toH₀ (K : CochainComplex (X.Rep R) ℤ) : K.homology 0 ⟶ (Γ X R).obj ((Q X R).obj K) := (exists_toH₀ K).choose

@[reassoc] theorem π_toH₀ (K : CochainComplex (X.Rep R) ℤ) : K.homologyπ 0 ≫ toH₀ K = onΓ (cyc K) := (exists_toH₀ K).choose_spec

theorem toH₀_natural (f : K ⟶ K') : homologyMap f 0 ≫ toH₀ K' = toH₀ K ≫ (Γ X R).map ((Q X R).map f) := by
  rw [← cancel_epi (K.homologyπ 0), homologyπ_naturality_assoc, π_toH₀, π_toH₀_assoc, ← onΓ_map, ← onΓ_comp, cyc_map]

theorem onΓ_Q (f : (single _ _ 0).obj M ⟶ K) : onΓ (M := M) ((Q X R).map f) = (singleObjHomologySelfIso _ 0 M).inv ≫ homologyMap f 0 ≫ toH₀ K :=
  (congrArg onΓ (eq_cyc f).symm).trans (by
    rw [onΓ_map, ← π_toH₀, Category.assoc, ← homologyπ_naturality_assoc, singleObjCyclesSelfIso_inv_homologyπ_assoc])

theorem nullIso_toH₀ {S : Polar X r} (h : S.Sat K a) : NullIso ((toH₀ K).part a) := by
  have e x : (toH₀ K).part a ((K.homologyπ 0).part a x) = partEquiv _ a (ev (cyc K) a x) := by rw [← part_comp, π_toH₀, partEquiv_ev]
  refine ⟨null_sub.2 <| (surjective_π K a).forall.2 fun x z => null_of_ev S h (by simpa [e] using z),
    null_iff.2 <| (Submodule.mkQ_surjective _).forall.2 <| (partEquiv _ a).surjective.forall.2 fun γ => Mostly.isNull ((Gen.dense S h γ).mono fun c ⟨x, z⟩ => ?_)⟩
  rw [← map_smul, smul_partEquiv, ← z, ← e, (LinearMap.exact_map_mkQ_range _).apply_apply_eq_zero]; exact isNull_zero

variable (X R) in
def toH (j : ℤ) : homologyFunctor _ _ j ⟶ Q X R ⋙ H X R j := ((homologyFunctor (X.Rep R) (.up ℤ) 0).shiftIso j 0 j (add_zero j)).inv ≫
  Functor.whiskerLeft (shiftFunctor _ j) (⟨toH₀, fun _ _ => toH₀_natural⟩ : homologyFunctor _ _ 0 ⟶ Q X R ⋙ Γ X R) ≫ Functor.whiskerRight ((Q X R).commShiftIso j).hom (Γ X R)

theorem toCohomology_app (K : CochainComplex (X.Rep R) ℤ) (j : ℤ) : ∃ (e : K.homology j ≅ (K⟦j⟧).homology 0) (e' : (Q X R).obj (K⟦j⟧) ≅ ((Q X R).obj K)⟦j⟧),
    (toH X R j).app K = e.hom ≫ toH₀ _ ≫ (Γ X R).map e'.hom :=
  ⟨(((homologyFunctor (X.Rep R) (.up ℤ) 0).shiftIso j 0 j (add_zero j)).app K).symm, ((Q X R).commShiftIso j).app K, rfl⟩

omit [X.Projective] [Norm R] [Neumann R] in
theorem bijective_part (e : L ≅ M) (a) : Bijective (e.hom.part a) := ((partF R a).mapIso e).toLinearEquiv.bijective

theorem nullIso_toCohomology {S : Polar X r} (h : S.Sat K a) (j) : NullIso (((toH X R j).app K).part a) := by
  obtain ⟨e, e', w⟩ := toCohomology_app K j
  rw [w]
  exact ((NullIso.of_bijective (bijective_part ((Γ X R).mapIso e') a)).comp (nullIso_toH₀ (h.shift j))).comp (.of_bijective (bijective_part e a))

theorem toCohomology_part_bijective (h : ∀ n, (K.X n).Good a) [Module.Finite R ((K.homology j).Part a)] [Module.Projective R ((K.homology j).Part a)] :
    Bijective (((toH X R j).app K).part a) :=
  have key (f : (K.homology j).Part a →ₗ[R] ((Γ X R).obj (((Q X R).obj K)⟦j⟧)).Part a) (n : NullIso f) := n.bijective fun _ => Γ_eq_zero
  key _ (nullIso_toCohomology ((polar X).sat_of_good h) j)

theorem toΓ_eq (M : X.Rep R) : (toΓ X R).app M = (singleObjHomologySelfIso _ 0 M).inv ≫ toH₀ _ := by
  have := onΓ_Q (𝟙 ((single _ _ 0).obj M))
  rw [homologyMap_id, Category.id_comp] at this
  exact (Category.comp_id _).symm.trans ((congrArg _ ((Q X R ⋙ Γ X R).map_id _).symm).trans this)

theorem toΓ_part (h : M.Good a) [Module.Finite R (M.Part a)] [Module.Projective R (M.Part a)] : Bijective (((toΓ X R).app M).part a) := by
  rw [toΓ_eq]
  exact ((nullIso_toH₀ ((polar X).sat_single h)).comp (.of_bijective (bijective_part (singleObjHomologySelfIso _ 0 M).symm a))).bijective fun _ => Γ_eq_zero

theorem unit_part (h : M.Good a) [Module.Finite R (M.Part a)] [Module.Projective R (M.Part a)] : Bijective (((unit X R j).app M).part a) :=
  (bijective_part ((Γ X R).mapIso (shiftNegShift ((of X R).obj M) j).symm) a).comp (toΓ_part h)

theorem toCohomology_comp_injective (L : X.Rep R) [CategoryTheory.Projective L] (n : ℤ) (E : Cx X R) :
    Function.Injective fun φ : (Q X R).obj ((single _ (.up ℤ) n).obj L) ⟶ E => (toH X R n).app _ ≫ (H X R n).map φ := fun φ ψ h => by
  obtain ⟨e, e', w⟩ := toCohomology_app ((single _ (.up ℤ) n).obj L) n
  obtain ⟨s⟩ : Nonempty ((single _ (.up ℤ) 0).obj L ≅ ((single _ (.up ℤ) n).obj L)⟦n⟧) := ⟨(((CochainComplex.singleFunctors _).shiftIso n 0 n (add_zero n)).app L).symm⟩
  replace h : toH₀ _ ≫ (Γ X R).map e'.hom ≫ (Γ X R).map (φ⟦n⟧') = toH₀ _ ≫ (Γ X R).map e'.hom ≫ (Γ X R).map (ψ⟦n⟧') := by
    rw [w] at h; exact (cancel_epi e.hom).1 h
  obtain ⟨t, z⟩ : ∃ t : (of X R).obj L ≅ _, onΓ t.hom = _ := ⟨(Q X R).mapIso s, onΓ_Q s.hom⟩
  refine (shiftFunctor _ n).map_injective ((cancel_epi e'.hom).1 ((cancel_epi t.hom).1 ((toΓ_bijective L _).1 (show onΓ _ = onΓ _ from ?_))))
  simp only [onΓ_comp, z, Functor.map_comp, Category.assoc, h]

theorem isoModSerre_toH₀ (K : CochainComplex (X.Rep R) ℤ) : (negligible X R).isoModSerre (toH₀ K) := by
  obtain ⟨L, s, i, h⟩ := (polar X).exists_sat K
  rw [← (negligible X R).isoModSerre.cancel_right_of_respectsIso _ ((Γ X R).map ((Q X R).map s)), ← toH₀_natural]
  exact MorphismProperty.comp_mem _ _ _ ((Derived.isIso_Q_iff s).1 i 0) (isoModSerre_of_parts fun a => nullIso_toH₀ (h a))

theorem isoModSerre_toCohomology (K : CochainComplex (X.Rep R) ℤ) (j : ℤ) : (negligible X R).isoModSerre ((toH X R j).app K) := by
  obtain ⟨e, e', w⟩ := toCohomology_app K j
  exact w ▸ MorphismProperty.RespectsIso.precomp _ e.hom _ (MorphismProperty.RespectsIso.postcomp _ ((Γ X R).map e'.hom) _ (isoModSerre_toH₀ _))

theorem isoModSerre_toΓ (M : X.Rep R) : (negligible X R).isoModSerre ((toΓ X R).app M) :=
  toΓ_eq M ▸ MorphismProperty.RespectsIso.precomp _ (singleObjHomologySelfIso (.up ℤ) 0 M).inv _ (isoModSerre_toH₀ _)

theorem exactAt_iff : E.ExactAt j ↔ negligible X R ((H X R j).obj E) := (Serre.isZero_q (negligible X R) (X := E.cx.homology j)).symm.trans <|
  (@asIso _ _ _ _ _ ((Serre.isIso_q (negligible X R) _).2 (isoModSerre_toCohomology E.cx j))).isZero_iff.trans (Serre.isZero_q _)

theorem nonempty_iso_H (h : ∀ j ≠ 0, E.ExactAt j) : Nonempty (E ≅ (of X R).obj ((H X R 0).obj E)) := by
  obtain ⟨K, rfl⟩ := Derived.exists_Q E
  have := Derived.isIso_truncLE (P := negligible X R) (K := K) (n := 0) fun j l => h j l.ne'
  have e := (asIso ((Q X R).map (K.ιTruncLE 0))).symm
  have := Derived.isIso_truncGE (P := negligible X R) (K := K.truncLE 0) (n := 0) fun j l => (h j l.ne).of_iso e
  obtain ⟨M, ⟨s⟩⟩ := ((K.truncLE 0).truncGE 0).exists_iso_single 0
  replace e : (Q X R).obj K ≅ (of X R).obj M := e ≪≫ asIso ((Q X R).map ((K.truncLE 0).πTruncGE 0)) ≪≫ (Q X R).mapIso s
  exact ⟨e ≪≫ @asIso _ _ _ _ _ ((Derived.isIso_of_iff _).2 (isoModSerre_toΓ M)) ≪≫ (of X R).mapIso ((CohomologyZeroIsoSections X R).app _ ≪≫ (Γ X R).mapIso e).symm⟩

theorem H_exact (t : IsTri f g) (j : ℤ) : Exact ((H X R j).map f).hom ((H X R j).map g).hom := Γ_exact (t.shift j)

theorem exists_δ (t : IsTri f g) (e : i + 1 = j) :
    ∃ δ : (H X R i).obj G ⟶ (H X R j).obj E, Exact ((H X R i).map g).hom δ.hom ∧ Exact δ.hom ((H X R j).map f).hom :=
  letI := Functor.ShiftSequence.tautological (Γ X R) ℤ
  have ⟨_, t⟩ := t
  ⟨_, (exact_rep _).1 ((Γ X R).homologySequence_exact₃ _ t i j e), (exact_rep _).1 ((Γ X R).homologySequence_exact₁ _ t i j e)⟩

theorem space_Γ (E : Cx X R) (a : X.G) [FinDim R (((Γ X R).obj E).Part a)] :
    Module.Finite R (((Γ X R).obj E).Part a) ∧ Module.Projective R (((Γ X R).obj E).Part a) := by
  obtain ⟨M, γ, d⟩ : ∃ (M : _) (γ : (of X R).obj M ⟶ E), ∀ y, IsNull R (((onΓ γ).part a).range.mkQ y) := by
    obtain ⟨K, h, ⟨e⟩⟩ := exists_model E
    refine ⟨_, cyc K ≫ e.inv, (partEquiv _ a).surjective.forall.2 fun γ =>
      Mostly.isNull ((Gen.dense _ ((polar X).sat_of_good (h a)) (γ ≫ e.hom)).mono fun c ⟨x, z⟩ => ?_)⟩
    rw [ev_comp, ← e.comp_inv_eq, ← ev_comp] at z
    rw [← map_smul, smul_partEquiv, ← z, partEquiv_ev, (LinearMap.exact_map_mkQ_range _).apply_apply_eq_zero]; exact isNull_zero
  obtain ⟨⟨W, _, _⟩, f : _ →ₗ[R] W, n, c⟩ := exists_space R (((Γ X R).obj E).Part a)
  let := Module.compHom W (algebraMap k R)
  have : IsScalarTower k R W := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨A, i⟩ := exists_nullIso (f ∘ₗ (onΓ γ).part a) <| null_iff.2 <| (Submodule.mkQ_surjective _).forall.2 fun w =>
    Mostly.isNull <| (null_iff.1 c (f.range.mkQ w)).mostly.mono fun s z => by
      obtain ⟨y, z : _ = s • w⟩ := (Submodule.Quotient.mk_eq_zero f.range).1 z
      rw [← map_smul, ← z]
      exact (d y).map (Submodule.mapQ _ (f ∘ₗ (onΓ γ).part a).range f (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩))
  have := i.isIso (k := k) a
  obtain ⟨δ, e⟩ : ∃ δ, (of X R).map (freeMap ((f ∘ₗ (onΓ γ).part a) ∘ₗ A.subtype) a) ≫ δ = (of X R).map (M.fromFree A.subtype) ≫ γ := ⟨_, IsIso.hom_inv_id_assoc ..⟩
  have z : (f ∘ₗ (onΓ δ).part a ∘ₗ gen R W a - .id).range = ⊥ := eq_bot_of_null <| by
    rw [← i.moduleLength_range_comp_of_nullIso, null_sub]
    rintro _ ⟨v, rfl⟩
    have := congr((onΓ $e).part a (gen R A a v))
    rw [onΓ_map, onΓ_map, part_comp, part_comp, freeMap_gen, fromFree_gen] at this
    exact (congrArg (IsNull R) (sub_eq_zero.2 (congrArg f this))).mpr isNull_zero
  have b : Bijective f := ⟨(injective_iff_map_eq_zero f).2 fun x z => Γ_eq_zero (null_sub.1 n x z), fun w => ⟨_, sub_eq_zero.1 (z.le ⟨w, rfl⟩)⟩⟩
  exact ⟨.equiv (LinearEquiv.ofBijective f b).symm, .of_equiv (LinearEquiv.ofBijective f b).symm⟩

end GaussianCohomology.Cx
