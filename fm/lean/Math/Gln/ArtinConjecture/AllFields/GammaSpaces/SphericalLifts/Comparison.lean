import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.SuspensionRoofs
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
open SphericalLifts
variable {p : ℕ} [Fact p.Prime] {I J : Type} [SmallCategory I] [SmallCategory J] {X Y Z : Cx p I}

omit [Fact p.Prime] in
variable (p) in
theorem isDiagramQuasiIso_toLin {A : I ⥤ GSp} (h : ∀ i, GSp.Flat (A.obj i)) : IsDiagramQuasiIso (stableChainComplex p A) (underivedChainComplex p A) (toLinFn p A) :=
  ⟨isMap_toLinFn p A, fun i => (Tot.totMap_quasiIso_iff _).2 (quasiIso_resolvedToUnderivedChains _ (h i))⟩

variable (p) in
def GammaLift.ofFlat (A : I ⥤ GSp) (h : ∀ i, GSp.Flat (A.obj i)) : GammaLift (underivedChainComplex p A) := (self p A).push (isDiagramQuasiIso_toLin p h)

variable {a : GammaLift X} {b : GammaLift Y} {e : ℤ}

theorem gammaSpherical_iff_spherical (f : X ⟶ Y) : GSph a b 0 f.fn ↔ Spherical a.sp b.sp (a.iso.inv ≫ (cxD p I).map f ≫ b.iso.hom) :=
  spherical_iff_roof_iteratedShift f.2 0 0 rfl

theorem GammaLift.Induces.gSph_of_induces {φ} {f : X ⟶ Y} (h : a.Induces b φ f) : GSph a b 0 f.fn := (ComesFromRoof.of_induces h).gSph_of_roof

theorem GammaLift.Induces.comap {φ} {f : X ⟶ Y} (h : a.Induces b φ f) (u : J ⥤ I) :
    (a.comap u).Induces (b.comap u) (Functor.whiskerLeft u φ) ((comapF p u).map f) := by
  obtain ⟨F, α, β, -, k⟩ := exists_derivedRestriction p u
  have cube {x y s t x' y' s' t' : D (ZMod p) J} {f : x ⟶ y} {b : y ⟶ t} {a : x ⟶ s} {g : s ⟶ t} {f' : x' ⟶ y'} {b' : y' ⟶ t'} {a' : x' ⟶ s'} {g' : s' ⟶ t'}
      (e : x ≅ x') {m n o} (h : f ≫ b = a ≫ g) (h₁ : f ≫ m = e.hom ≫ f') (h₂ : g ≫ o = n ≫ g') (h₃ : a ≫ n = e.hom ≫ a') (h₄ : b ≫ o = m ≫ b') :
      f' ≫ b' = a' ≫ g' := by
    rw [← cancel_epi e.hom, ← reassoc_of% h₁, ← reassoc_of% h₃, ← h₂, ← h₄, reassoc_of% h]
  exact cube (α.app X) ((CommSq.mk h).map F).w (α.hom.naturality f) (β.hom.naturality φ) (k X a) (k Y b)

theorem GSph.exists_roof_of_gammaSpherical {f : X ⟶ Y} (h : GSph a b 0 f.fn) :
    ∃ (c : GammaLift Y) (φ : a.sp ⟶ c.sp) (s : b.sp ⟶ c.sp), stableHomologyEquivalences p I s ∧ a.Induces c φ f ∧ b.Induces c s (𝟙 Y) := by
  obtain ⟨C, φ, s, w, e⟩ := (gammaSpherical_iff_spherical f).1 h
  have := (stableHomologyEquivalences_iff_isIso_derivedChains s).1 w
  simp only [Category.assoc, Iso.inv_comp_eq] at e
  refine ⟨.ofIso C (b.iso ≪≫ asIso ((chD _ I).map s)), φ, s, w, ?_, ?_⟩ <;> unfold GammaLift.Induces <;> rw [GammaLift.ofIso_iso]
  · exact e
  · rw [(cxD p I).map_id]; exact Category.id_comp _

theorem GSph.exists_roof_null_of_free {A B : I ⥤ GSp} {q f} (free : X.Free) (hq : GSph a (.self p A) 0 q) (qis : ∀ i, IsQuasiIsomorphism (q i))
    (h : GSph a (.self p B) 0 f) : ∃ (C : I ⥤ GSp) (φ : A ⟶ C) (s : B ⟶ C), stableHomologyEquivalences p I s ∧
      Null (𝟭 I) X (stableChainComplex p C) 0 fun i x => chFn p s i (f i x) - chFn p φ i (q i x) := by
  have k {A : I ⥤ GSp} {q} (h : GSph a (.self p A) 0 q) : Spherical a.sp A (a.iso.inv ≫ (cxD p I).map (complexHomMk h.isMap) ≫ (chainComplexDerivedIso p A).hom) := by
    have := (gammaSpherical_iff_spherical (complexHomMk h.isMap)).1 h
    rwa [GammaLift.self_iso] at this
  have := (isIso_complexToDerived_map_iff (complexHomMk hq.isMap)).2 qis
  obtain ⟨C, φ, s, w, e⟩ := sp_comp (spherical_inv (k hq)) (k h)
  refine ⟨C, φ, s, w, null_of_complexToDerived_map_eq free (f := complexHomMk h.isMap ≫ stableChainHom p s) (g := complexHomMk hq.isMap ≫ stableChainHom p φ) ?_⟩
  rw [← cancel_mono (chainComplexDerivedIso p C).hom]
  simpa only [Functor.map_comp, Category.assoc, chainComplexDerivedIso_nat, IsIso.inv_comp_eq, cancel_epi] using e

theorem GSph.add {f g} (h : GSph a b e f) (k : GSph a b e g) : GSph a b e fun i x => f i x + g i x := by
  obtain ⟨m, n, s⟩ := exists_diff e
  have t : IsMap (𝟭 I) X Y e fun i x => f i x + g i x := h.isMap.plus k.isMap
  refine (spherical_iff_roof_iteratedShift t m n s).2 ?_
  rw [ComesFromRoof, complexToDerived_map_add (k := iteratedShiftMap t m n s) (f := iteratedShiftMap h.isMap m n s) (g := iteratedShiftMap k.isMap m n s) fun i _ => (up Y n i).map_add _ _,
    Preadditive.add_comp, Preadditive.comp_add]
  exact Spherical.add ((spherical_iff_roof_iteratedShift _ m n s).1 h) ((spherical_iff_roof_iteratedShift _ m n s).1 k)

theorem GSph.null (a : GammaLift X) (b : GammaLift Y) {f} (h : Null (𝟭 I) X Y e f) : GSph a b e f := by
  obtain ⟨m, n, s⟩ := exists_diff e
  have t : IsMap (𝟭 I) X Y e fun _ _ => 0 := .zero
  refine ((spherical_iff_roof_iteratedShift t m n s).2 ?_).htpy (h.congr fun _ _ => (sub_zero _).symm)
  rw [ComesFromRoof, show iteratedShiftMap t m n s = SphericalLifts.zero _ _ from complexHomMk_ext fun i _ => (up Y n i).map_zero, complexToDerived_map_zero, zero_comp, comp_zero]
  exact spherical_zero _ _

theorem GSph.exists_source (b : GammaLift Y) {f} (h : IsMap (𝟭 I) X Y e f) (q : ∀ i, IsQuasiIsomorphism (f i)) : ∃ a : GammaLift X, GSph a b e f := by
  obtain ⟨m, n, s⟩ := exists_diff e
  have := (isIso_complexToDerived_map_iff _).2 (quasiIso_iteratedShiftMap h m n s q)
  obtain ⟨a, k⟩ := exists_down m (.ofIso _ (asIso ((cxD p I).map (iteratedShiftMap h m n s)) ≪≫ (iteratedShiftLift b n).iso))
  exact ⟨a, spherical_of_iteratedShiftMap h s k (spherical_iteratedShiftLift b n) (ComesFromRoof.gSph_of_roof (by simpa [roof_ofIso_left_iff] using spherical_id _))⟩

theorem GSph.exists_target (a : GammaLift X) {f} (h : IsMap (𝟭 I) X Y e f) (q : ∀ i, IsQuasiIsomorphism (f i)) : ∃ b : GammaLift Y, GSph a b e f := by
  obtain ⟨m, n, s⟩ := exists_diff e
  obtain ⟨b, k⟩ := exists_down n ((iteratedShiftLift a m).push ⟨(iteratedShiftMap h m n s).2, quasiIso_iteratedShiftMap h m n s q⟩)
  exact ⟨b, spherical_of_iteratedShiftMap h s (spherical_iteratedShiftLift a m) k (.push _ _)⟩

omit [Fact p.Prime] in
theorem SphericalLifts.toLin_nat {A B : I ⥤ GSp} (φ : A ⟶ B) : stableChainHom p φ ≫ complexHomMk (isMap_toLinFn p B) = complexHomMk (isMap_toLinFn p A) ≫ complexHomMk (isMap_linFn p φ) :=
  (Functor.whiskerRight ((Functor.whiskeringRight I _ _).map (Functor.whiskerRight (resolvedToUnderivedChains (ZMod p)) (alternatingFaceMapComplex _)))
    (complexOfFunctor p I)).naturality φ

theorem GSph.flat {A B : I ⥤ GSp} (hA hB) (φ : A ⟶ B) : GSph (.ofFlat p A hA) (.ofFlat p B hB) 0 (linFn p φ) :=
  .cancel_source (.push _ (isDiagramQuasiIso_toLin p hA)) (isDiagramQuasiIso_toLin p hA).2 (isMap_linFn p φ) <|
    ((GSph.strict φ).comp (.push _ (isDiagramQuasiIso_toLin p hB))).congr fun i x => congrArg (ComplexHom.fn · i x) (toLin_nat (p := p) φ)

theorem GSph.flatResolution (A : I ⥤ GSp) : GSph (.ofFlat p (A ⋙ GammaSpaceModel.flatResolution) fun _ => flat_flatResolution _) (.self p A) 0 fun _ x => x := by
  have fl (A : I ⥤ GSp) (i) : GSp.Flat ((A ⋙ GammaSpaceModel.flatResolution).obj i) := flat_flatResolution _
  let ε (A : I ⥤ GSp) : A ⋙ GammaSpaceModel.flatResolution ⟶ A := A.whiskerLeft flatResolutionEval
  have q := (quasiIso_chFn_iff_weakEquiv (p := p) (ε A)).2 fun _ => isEqv_flatResolutionEval _ _
  have k (B : I ⥤ GSp) (h : ∀ i, GSp.Flat (B.obj i)) : GSph (.ofFlat p _ (fl B)) (.self p B) 0 fun _ x => x :=
    .cancel_target (.id (stableChainComplex p B)) (.push _ (isDiagramQuasiIso_toLin p h)) (isDiagramQuasiIso_toLin p h).2 (.flat (fl B) h (ε B))
  exact .cancel_source (.flat (fl _) (fl A) (Functor.whiskerRight (ε A) GammaSpaceModel.flatResolution)) q (.id (stableChainComplex p A)) ((k _ (fl A)).comp (.strict (ε A)) :)

theorem GSph.square_flat {A E : I ⥤ GSp} (s : SuspSq p A E) (hA hE) (hL : ∀ i, GSp.Flat (s.L.obj i)) (hR : ∀ i, GSp.Flat (s.R.obj i)) {f l r}
    (h : GSph a (.ofFlat p A hA) 0 f) (hl : Fills X (underivedChainComplex p s.L) (fun i x => linFn p s.toL i (f i x)) l)
    (hr : Fills X (underivedChainComplex p s.R) (fun i x => linFn p s.toR i (f i x)) r) :
    GSph a (.ofFlat p E hE) 1 fun i x => linFn p s.ofL i (l i x) - linFn p s.ofR i (r i x) := by
  have ex {B : I ⥤ GSp} (f : ∀ i, GSp.Flat (B.obj i)) (h : SphericalLifts.Exact (stableChainComplex p B)) : SphericalLifts.Exact (underivedChainComplex p B) := fun i y c => by
    obtain ⟨x, z, c, e⟩ := ((isDiagramQuasiIso_toLin p f).2 i).surj y c
    obtain ⟨x, rfl⟩ := h i x c
    exact ⟨toLinFn p B i x - z, by rw [map_sub, sub_eq_iff_eq_add]; exact ((isMap_toLinFn p B).comm i x).trans e⟩
  let t : ExactCornerSquare (underivedChainComplex p A) (underivedChainComplex p E) := ⟨_, _, complexHomMk (isMap_linFn p s.toL), complexHomMk (isMap_linFn p s.toR), complexHomMk (isMap_linFn p s.ofL),
    complexHomMk (isMap_linFn p s.ofR), ((CommSq.mk s.comm).map (each I (underivedChains (ZMod p) ⋙ alternatingFaceMapComplex _) ⋙ complexOfFunctor p I)).w,
    ex hL s.sq.exactL, ex hR s.sq.exactR⟩
  have n : s.sq.δ ≫ (isDiagramQuasiIso_toLin p hE).iso.hom = ((shiftFunctor _ (1 : ℤ)).mapIso (isDiagramQuasiIso_toLin p hA).iso).hom ≫ t.δ :=
    s.sq.δ_nat t _ _ _ _ (toLin_nat s.toL) (toLin_nat s.toR) (toLin_nat s.ofL) (toLin_nat s.ofR)
  have k : t.δ ≫ ((isDiagramQuasiIso_toLin p hE).iso.symm ≪≫ chainComplexDerivedIso p E).hom = ((isDiagramQuasiIso_toLin p hA).iso.symm ≪≫ chainComplexDerivedIso p A).hom⟦(1 : ℤ)⟧' ≫ SphericalLifts.conn s := by
    rw [← (Iso.inv_comp_eq _).2 n]
    simp [conn_spec]
  have := roof_shLift_of_br (a := a) (b := .ofFlat p A hA) (c := .ofFlat p E hE) s t
    (by unfold GammaLift.ofFlat; rw [GammaLift.push_iso, GammaLift.push_iso, GammaLift.self_iso, GammaLift.self_iso]; exact k)
    (g := ofSh (t.isMap hl hr)) ((gammaSpherical_iff_spherical (complexHomMk h.isMap)).1 h) ⟨l, r, hl, hr, fun _ _ => rfl⟩
  exact ((gammaSpherical_shiftLift a).comp this.gSph_of_roof :)

end ArtinAllFields.GammaSpaceModel
