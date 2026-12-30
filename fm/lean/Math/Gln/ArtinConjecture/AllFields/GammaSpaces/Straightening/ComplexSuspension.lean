import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Criteria
import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Cones
import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.SphereStraightening

variable {𝒞 : Type*} [Category* 𝒞] {R J : Type} [CommRing R] [SmallCategory J] {A B C E : 𝒞 ⥤ ChainComplex (ModuleCat.{0} R) ℕ}

def IsAcyclicDiagram (A : 𝒞 ⥤ ChainComplex (ModuleCat.{0} R) ℕ) : Prop := ∀ c i, IsZero ((A.obj c).homology i)

def Up (A E : 𝒞 ⥤ ChainComplex (ModuleCat.{0} R) ℕ) : Prop :=
  ∃ (B : _) (a : A ⟶ B) (b : B ⟶ E) (w : _), (ShortComplex.mk a b w).ShortExact ∧ IsAcyclicDiagram B

lemma Up.shifted (h : Up A E) : Shifted 1 (fun i => A ⋙ homologyFunctor _ _ i) fun i => E ⋙ homologyFunctor _ _ i := by
  obtain ⟨B, a, b, w, h, z⟩ := h
  have s (c) := h.map_of_exact ((evaluation _ _).obj c)
  refine ⟨fun i hi => Functor.isZero _ fun c => ?_, fun i => ⟨NatIso.ofComponents (fun c => (s c).δIso (i + 1) i rfl (z c _) (z c _))
    fun {c c'} f => (HomologySequence.δ_naturality ((ShortComplex.mk a b w).mapNatTrans ((evaluation _ _).map f)) (s c) (s c') _ _ rfl).symm⟩⟩
  obtain rfl : i = 0 := by omega
  exact @IsZero.of_epi _ _ _ _ _ _ (epi_homologyMap_zero (s c)) (z c 0)

lemma IsAcyclicDiagram.finPd {A B : J ⥤ ChainComplex (ModuleCat.{0} R) ℕ} (a : IsAcyclicDiagram A) (b : IsAcyclicDiagram B) (f : A ⟶ B) : ConeFiniteProjDim f :=
  finPd_of_quasiIso fun c => ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ((a c i).isIso (b c i) _)⟩

lemma Up.finPd (h : Up A E) {X Y : J ⥤ 𝒞} (f : X ⟶ Y) : ConeFiniteProjDim (Functor.whiskerRight f E) ↔ ConeFiniteProjDim (Functor.whiskerRight f A) := by
  obtain ⟨B, a, b, w, h, z⟩ := h
  have s (c) := h.map_of_exact ((evaluation _ _).obj c)
  have k := finPd_shortExact (u := (ShortComplex.mk a b w).mapNatTrans ((Functor.whiskeringLeft _ _ _).map f))
    (fun j => s (X.obj j)) fun j => s (Y.obj j)
  have m : ConeFiniteProjDim (Functor.whiskerRight f B) := IsAcyclicDiagram.finPd (fun _ => z _) (fun _ => z _) _
  exact ⟨k.1 m, fun h => k.2.2 h m⟩

lemma hom_ext {f g : A ⟶ B} (h : ∀ c n x, (f.app c).f n x = (g.app c).f n x) : f = g := by
  ext c n x; exact h c n x

lemma exact_of (a : A ⟶ B) (b : B ⟶ C) (h : ∀ c n, Function.Exact ((a.app c).f n) ((b.app c).f n)) : ∃ w, (ShortComplex.mk a b w).Exact := by
  refine ⟨hom_ext fun c n => (h c n).apply_apply_eq_zero, ?_⟩
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun c => IsZero.of_iso ?_ (ShortComplex.mapHomologyIso _ ((evaluation _ _).obj c)).symm
  rw [← ShortComplex.exact_iff_isZero_homology]
  exact exact_of_degreewise_exact _ fun n => (ShortComplex.moduleCat_exact_iff _).2 fun x => (h c n x).1

lemma up_up (a : A ⟶ B) (b : B ⟶ C) (e : C ⟶ E) (hB : IsAcyclicDiagram B) (hC : IsAcyclicDiagram C)
    (h : ∀ c n, Function.Injective ((a.app c).f n) ∧ Function.Exact ((a.app c).f n) ((b.app c).f n) ∧
      Function.Exact ((b.app c).f n) ((e.app c).f n) ∧ Function.Surjective ((e.app c).f n)) : ∃ M, Up A M ∧ Up M E := by
  obtain ⟨w, x⟩ := exact_of a b fun c n => (h c n).2.1
  obtain ⟨w', x'⟩ := exact_of b e fun c n => (h c n).2.2.1
  have ha : Mono a := (NatTrans.mono_iff_mono_app _).2 fun c => mono_of_mono_f _ fun n => (ModuleCat.mono_iff_injective _).2 (h c n).1
  have he : Epi e := (NatTrans.epi_iff_epi_app _).2 fun c => epi_of_epi_f _ fun n => (ModuleCat.epi_iff_surjective _).2 (h c n).2.2.2
  have k : cokernel.desc a b w ≫ e = 0 := zero_of_epi_comp (cokernel.π a) (by simpa using w')
  refine ⟨cokernel a, ⟨B, a, cokernel.π a, cokernel.condition a, .mk' (ShortComplex.exact_cokernel a) ha coequalizer.π_epi, hB⟩,
    C, _, e, k, .mk' ?_ x.mono_cokernelDesc he, hC⟩
  rw [ShortComplex.exact_iff_exact_up_to_refinements] at x' ⊢
  intro T y hy
  obtain ⟨T', π, hπ, z, hz⟩ := x' y hy
  exact ⟨T', π, hπ, z ≫ cokernel.π a, by simpa using hz⟩

lemma up_of_pushout {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} (s : IsPushout f g u v) (_ : Mono f) (hB : IsAcyclicDiagram B) (hC : IsAcyclicDiagram C) :
    Up A E := by
  refine ⟨B ⊞ C, _, _, s.shortComplex.zero, .mk' s.exact_shortComplex (mono_of_mono_fac (biprod.lift_fst f (-g))) s.epi_shortComplex_g,
    fun c i => ?_⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts ((evaluation 𝒞 _).obj c ⋙ homologyFunctor (ModuleCat.{0} R) (.down ℕ) i)
  exact ((biprod_isZero_iff _ _).2 ⟨hB c i, hC c i⟩).of_iso (((evaluation _ _).obj c ⋙ homologyFunctor _ _ i).mapBiprod B C)

lemma exists_shortExact_of_pushout {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {A B C E : 𝒜} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E}
    (s : IsPushout f g u v) [hf : Mono f] :
    ∃ (Q : 𝒜) (a : B ⟶ Q) (b : E ⟶ Q) (w : _) (w' : _), (ShortComplex.mk f a w).ShortExact ∧ (ShortComplex.mk v b w').ShortExact := by
  have := isIso_cokernel_map_of_isPushout s
  refine ⟨_, u ≫ cokernel.π v, cokernel.π v, by simp [s.w_assoc], cokernel.condition v, ?_,
    .mk' (ShortComplex.exact_cokernel v) (Abelian.mono_inr_of_isColimit f g s.isColimit) coequalizer.π_epi⟩
  refine ShortComplex.shortExact_of_iso ?_ (.mk' (ShortComplex.exact_cokernel f) hf coequalizer.π_epi)
  exact ShortComplex.isoMk (.refl _) (.refl _) (asIso (cokernel.map _ _ _ _ s.w))

variable {A B C E : J ⥤ ChainComplex (ModuleCat.{0} R) ℕ}

lemma finPd_pushout {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ E} {v : C ⟶ E} (s : IsPushout f g u v) [Mono f] : ConeFiniteProjDim f ↔ ConeFiniteProjDim v := by
  obtain ⟨Q, a, b, w, w', h, h'⟩ := exists_shortExact_of_pushout s
  exact (finPd_iff_coker fun _ => h.map_of_exact _).trans (finPd_iff_coker fun _ => h'.map_of_exact _).symm

lemma IsAcyclicDiagram.coneFiniteProjDim_of_projDimLE (hB : IsAcyclicDiagram B) {d : ℕ} (h : FiniteProjectiveDimension₂.ProjectiveDimensionLE₂ ((pack R J _).obj A) d) (f : A ⟶ B) : ConeFiniteProjDim f := by
  have s := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (𝟙 A)) (inferInstanceAs (Mono (𝟙 A))) coequalizer.π_epi
  have z := isZero_cokernel_of_epi (𝟙 A)
  rw [← (hB.finPd (B := cokernel (𝟙 A)) (fun c i => (homologyFunctor _ _ i).map_isZero (z.obj c)) 0).comp_iff_left,
    z.eq_of_tgt (f ≫ 0) (cokernel.π _)]
  exact (finPd_iff_ker fun _ => s.map_of_exact _).2 ⟨d, h⟩

end ArtinAllFields.GammaSpaceModel.SphereStraightening
