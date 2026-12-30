import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.ExactSquares
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.EilenbergMacLane
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

variable {p : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J] {X Y Z : Cx p I} {a : GammaLift X} {b : GammaLift Y} {c : GammaLift Z} {e : ℤ}

theorem stableChainHom_comp {A B C : I ⥤ GSp} (f : A ⟶ B) (g : B ⟶ C) : stableChainHom p (f ≫ g) = stableChainHom p f ≫ stableChainHom p g :=
  (each I (ch (ZMod p)) ⋙ complexOfFunctor p I).map_comp f g

abbrev SuspSq.sq {A E : I ⥤ GSp} (s : SuspSq p A E) : SphericalLifts.ExactCornerSquare (stableChainComplex p A) (stableChainComplex p E) :=
  ⟨stableChainComplex p s.L, stableChainComplex p s.R, stableChainHom p s.toL, stableChainHom p s.toR, stableChainHom p s.ofL, stableChainHom p s.ofR, by rw [← stableChainHom_comp, s.comm, stableChainHom_comp],
    fun i => (acyclic_iff_tot _).1 (s.acyclicL i), fun i => (acyclic_iff_tot _).1 (s.acyclicR i)⟩

theorem SphericalLifts.isMap_null {u : J ⥤ I} {X : Cx p J} {f} (h : Null u X Y e f) : IsMap u X Y e f := by
  obtain ⟨h, k, e⟩ := h
  obtain rfl := funext₂ e
  refine ⟨⟨fun i x y => by simp only [k.add, map_add]; abel, fun i n x m => add_mem ?_ ?_, by simp [k.nat, Cx.d_map]⟩,
    fun i x => by simp [(X.isDG _).dd, (Y.isDG _).dd, k.map_zero]⟩
  · simpa [← add_assoc] using (Y.isDG _).d_mem (k.deg i m)
  · simpa using k.deg i ((X.isDG _).d_mem m)

theorem GSph.isMap {f} (h : GSph a b e f) : IsMap (𝟭 I) X Y e f := by
  induction h with
  | toCx a => exact a.quasiIso_toComplex.1
  | toSp a => exact a.quasiIso_toSpace.1
  | strict φ => exact isMap_chainsFn p φ
  | square s _ l r => exact s.sq.isMap l r
  | htpy _ n h => exact (h.plus (SphericalLifts.isMap_null n)).congr fun _ _ => add_sub_cancel _ _
  | comp _ _ h k => exact SphericalLifts.isMap_comp h k
  | cancel_target h => exact h
  | cancel_source _ _ h => exact h

protected theorem GSph.id (a : GammaLift X) : GSph a a 0 fun _ x => x := .cancel_source (.toCx a) a.quasiIso_toComplex.2 (IsDiagramQuasiIso.id X).1 (.toCx a)

def SuspSq.comap {A E : I ⥤ GSp} (s : SuspSq p A E) (u : J ⥤ I) : SuspSq p (u ⋙ A) (u ⋙ E) :=
  ⟨_, _, u.whiskerLeft s.toL, u.whiskerLeft s.toR, u.whiskerLeft s.ofL, u.whiskerLeft s.ofR, congrArg u.whiskerLeft s.comm,
    fun _ => s.acyclicL _, fun _ => s.acyclicR _⟩

theorem GSph.comap {f} (h : GSph a b e f) (u : J ⥤ I) : GSph (a.comap u) (b.comap u) e fun j => f (u.obj j) := by
  have N {X Y : Cx p I} {e f} (h : IsNat (𝟭 I) X Y e f) : IsNat (𝟭 J) (X.comap u) (Y.comap u) e fun j => f (u.obj j) :=
    ⟨fun _ => h.add _, fun _ => h.deg _, fun φ => h.nat (u.map φ)⟩
  induction h with
  | toCx a => exact .toCx (a.comap u)
  | toSp a => exact .toSp (a.comap u)
  | strict φ => exact .strict (u.whiskerLeft φ)
  | square s _ l r h => exact .square (s.comap u) h ⟨N l.1, fun _ => l.2 _⟩ ⟨N r.1, fun _ => r.2 _⟩
  | htpy _ n h => obtain ⟨H, k, e⟩ := n; exact h.htpy ⟨_, N k, fun _ => e _⟩
  | comp _ _ h k => exact h.comp k
  | cancel_target m _ q _ h k => exact .cancel_target ⟨N m.1, fun _ => m.2 _⟩ h (fun _ => q _) k
  | cancel_source _ q m _ h k => exact .cancel_source h (fun _ => q _) ⟨N m.1, fun _ => m.2 _⟩ k

theorem GSph.congr {f g : ∀ i, X.M i → Y.M i} (h : GSph a b e f) (k : ∀ i x, f i x = g i x) : GSph a b e g := funext₂ k ▸ h

theorem GSph.of_span (φ : a.sp ⟶ b.sp) {m : ∀ i, a.mid.M i → b.mid.M i} {f : ∀ i, X.M i → Y.M i} (hm : IsMap (𝟭 I) a.mid b.mid 0 m)
    (hf : IsMap (𝟭 I) X Y 0 f) (l : ∀ i x, chFn p φ i (a.toSp i x) = b.toSp i (m i x)) (r : ∀ i x, b.toCx i (m i x) = f i (a.toCx i x)) :
    GSph a b 0 f :=
  have k : GSph a.onMid b.onMid 0 m := .cancel_target hm (.toSp b) b.quasiIso_toSpace.2 (((GSph.toSp a).comp (.strict φ)).congr l)
  .cancel_source (.toCx a) a.quasiIso_toComplex.2 hf ((k.comp (.toCx b)).congr r)

theorem GSph.whisker (a : GammaLift X) {u v : J ⥤ I} (α : u ⟶ v) : GSph (a.comap u) (a.comap v) 0 fun j x => X.map (α.app j) x :=
  have k (X : Cx p I) : IsMap (𝟭 J) (X.comap u) (X.comap v) 0 fun j x => X.map (α.app j) x :=
    ⟨⟨fun j => (X.map (α.app j)).map_add, fun j => (X.isHom (α.app j)).deg, fun φ x => (X.map_comp _ _ x).symm.trans <|
      (congrArg (X.map · x) (α.naturality φ)).trans (X.map_comp _ _ x)⟩, fun j => (X.isHom (α.app j)).comm⟩
  .of_span (a := a.comap u) (b := a.comap v) (Functor.whiskerRight α a.sp) (k a.mid) (k X) (fun j x => (a.quasiIso_toSpace.1.nat (α.app j) x).symm) fun j => a.quasiIso_toComplex.1.nat (α.app j)

theorem SphericalLifts.chainsFn_id (A : I ⥤ GSp) (i x) : chFn p (𝟙 A) i x = x := congrArg (·.fn i x) ((each I (ch (ZMod p)) ⋙ complexOfFunctor p I).map_id A)

theorem GSph.push (a : GammaLift X) {f} (h : IsDiagramQuasiIso X Y f) : GSph a (a.push h) 0 f :=
  .of_span (a := a) (b := a.push h) (𝟙 a.sp) (IsDiagramQuasiIso.id a.mid).1 h.1 (fun i _ => SphericalLifts.chainsFn_id a.sp i _) fun _ _ => rfl

variable [Fact p.Prime]

theorem exists_span (ε : (cxD p I).obj X ≅ (cxD p I).obj Y) :
    Nonempty (Σ' (P : Cx p I) (f g : _) (h : IsDiagramQuasiIso P X f) (k : IsDiagramQuasiIso P Y g), h.iso ≪≫ ε = k.iso) := by
  obtain ⟨P, f, fr, h⟩ := exists_free X
  obtain ⟨g, e⟩ := complexToDerived_map_surjective fr (h.iso ≪≫ ε).hom
  exact ⟨P, f, g.fn, h, ⟨g.2, (isIso_complexToDerived_map_iff g).1 (e ▸ inferInstance)⟩, Iso.ext e.symm⟩

def GammaLift.ofIso (A : I ⥤ GSp) (ε : (cxD p I).obj X ≅ (chD (ZMod p) I).obj A) : GammaLift X :=
  let s := (exists_span (ε ≪≫ (chainComplexDerivedIso p A).symm)).some
  ⟨A, s.1, _, _, s.2.2.2.2.1, s.2.2.2.1⟩

theorem GammaLift.ofIso_iso (A : I ⥤ GSp) (ε : (cxD p I).obj X ≅ (chD (ZMod p) I).obj A) : (ofIso A ε).iso = ε := by
  have k {P} (u : P ≅ _) (v) (h : u ≪≫ ε ≪≫ (chainComplexDerivedIso p A).symm = v) : u.symm ≪≫ v ≪≫ chainComplexDerivedIso p A = ε := by simp [← h]
  exact k _ _ (exists_span (ε ≪≫ (chainComplexDerivedIso p A).symm)).some.2.2.2.2.2

namespace SphericalLifts
section
variable {A B C : I ⥤ GSp} {φ : (chD (ZMod p) I).obj A ⟶ (chD (ZMod p) I).obj B} {ψ : (chD (ZMod p) I).obj B ⟶ (chD (ZMod p) I).obj C}

omit [Fact p.Prime] in
theorem stableHomologyEquivalences_iff_isIso_derivedChains (f : A ⟶ B) : stableHomologyEquivalences p I f ↔ IsIso ((chD (ZMod p) I).map f) := (isIso_complexToDerived_iff _ _ (Functor.whiskerRight f (ch (ZMod p)))).symm

theorem conjMap_comp {A B C : Type*} [Category* A] [Category* B] [Category* C] {L : A ⥤ B} {F : B ⥤ C} {G : A ⥤ C} (e : L ⋙ F ≅ G)
    {X Y Z : A} (f : L.obj X ⟶ L.obj Y) (g : L.obj Y ⟶ L.obj Z) : conjMap e (f ≫ g) = conjMap e f ≫ conjMap e g := by simp [conjMap]

omit [Fact p.Prime] in
theorem chMap_comp (f : (toHo p I).obj A ⟶ (toHo p I).obj B) (g : (toHo p I).obj B ⟶ (toHo p I).obj C) : chMap (f ≫ g) = chMap f ≫ chMap g :=
  conjMap_comp _ f g

theorem spherical_derivedChains_map (f : A ⟶ B) : Spherical A B ((chD (ZMod p) I).map f) := (spherical_iff _).2 ⟨_, chMap_map f⟩

theorem spherical_id (A : I ⥤ GSp) : Spherical (p := p) A A (𝟙 _) := (chD (ZMod p) I).map_id A ▸ spherical_derivedChains_map (𝟙 A)

theorem sp_comp (h : Spherical A B φ) (k : Spherical B C ψ) : Spherical A C (φ ≫ ψ) := by
  obtain ⟨f, rfl⟩ := (spherical_iff _).1 h
  obtain ⟨g, rfl⟩ := (spherical_iff _).1 k
  exact (spherical_iff _).2 ⟨_, chMap_comp f g⟩

omit [Fact p.Prime] in
theorem spherical_inv [IsIso φ] (h : Spherical A B φ) : Spherical B A (inv φ) := by
  obtain ⟨Z, f, s, w, e⟩ := h
  rw [stableHomologyEquivalences_iff_isIso_derivedChains] at w
  exact ⟨Z, s, f, (stableHomologyEquivalences_iff_isIso_derivedChains f).2 (e ▸ inferInstance), by rw [← e, IsIso.inv_hom_id_assoc]⟩

theorem spherical_zero (A B : I ⥤ GSp) : Spherical (p := p) A B 0 := by
  obtain ⟨O, h⟩ : ∃ O : I ⥤ GSp, ∀ i, Acyclic (ZMod p) (O.obj i) := ⟨(Functor.const I).obj (cst.obj (⊤_ _)), fun _ => acyclic_cst _ _⟩
  have z := (isZero_toHo_iff O).2 h
  have z' := (Exact.isZero (X := stableChainComplex p O) fun i => (acyclic_iff_tot _).1 (h i)).of_iso (chainComplexDerivedIso p O).symm
  exact (spherical_iff _).2 ⟨z.from_ _ ≫ z.to_ _, by rw [chMap_comp, z'.eq_zero_of_src (chMap _), comp_zero]⟩
end

def ComesFromRoof (a : GammaLift X) (b : GammaLift Y) (f : X ⟶ Y) : Prop := Spherical a.sp b.sp (a.iso.inv ≫ (cxD p I).map f ≫ b.iso.hom)

theorem roof_ofIso_left_iff (A ε) (f : X ⟶ Y) : ComesFromRoof (.ofIso A ε) b f ↔ Spherical A b.sp (ε.inv ≫ (cxD p I).map f ≫ b.iso.hom) := by
  rw [ComesFromRoof, GammaLift.ofIso_iso]; rfl

theorem roof_ofIso_right_iff (B ε) (f : X ⟶ Y) : ComesFromRoof a (.ofIso B ε) f ↔ Spherical a.sp B (a.iso.inv ≫ (cxD p I).map f ≫ ε.hom) := by
  rw [ComesFromRoof, GammaLift.ofIso_iso]; rfl

theorem roof_ofIso_ofIso_iff (A B ε η) (f : X ⟶ Y) : ComesFromRoof (.ofIso A ε) (.ofIso B η) f ↔ Spherical A B (ε.inv ≫ (cxD p I).map f ≫ η.hom) := by
  rw [roof_ofIso_left_iff, GammaLift.ofIso_iso]; rfl

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem ComesFromRoof.comp (h : ComesFromRoof a b f) (k : ComesFromRoof b c g) : ComesFromRoof a c (f ≫ g) := by simpa [ComesFromRoof] using sp_comp h k

theorem ComesFromRoof.left (h : ComesFromRoof a c (f ≫ g)) (k : ComesFromRoof b c g) (q : ∀ i, IsQuasiIsomorphism (g.fn i)) : ComesFromRoof a b f := by
  have := (isIso_complexToDerived_map_iff g).2 q
  unfold ComesFromRoof at *
  simpa using sp_comp h (spherical_inv k)

theorem ComesFromRoof.right (h : ComesFromRoof a c (f ≫ g)) (k : ComesFromRoof a b f) (q : ∀ i, IsQuasiIsomorphism (f.fn i)) : ComesFromRoof b c g := by
  have := (isIso_complexToDerived_map_iff f).2 q
  unfold ComesFromRoof at *
  simpa using sp_comp (spherical_inv k) h

theorem ComesFromRoof.of_induces {φ} (h : a.Induces b φ f) : ComesFromRoof a b f := by
  rw [ComesFromRoof, h, Iso.inv_hom_id_assoc]; exact spherical_derivedChains_map φ

theorem ComesFromRoof.of_span (φ : a.sp ⟶ b.sp) (m : a.mid ⟶ b.mid) (l : ∀ i x, chFn p φ i (a.toSp i x) = b.toSp i (m.fn i x))
    (r : complexHomMk a.quasiIso_toComplex.1 ≫ f = m ≫ complexHomMk b.quasiIso_toComplex.1) : ComesFromRoof a b f := by
  have l : complexHomMk a.quasiIso_toSpace.1 ≫ stableChainHom p φ = m ≫ complexHomMk b.quasiIso_toSpace.1 := complexHomMk_ext l
  refine .of_induces (φ := φ) ((cancel_epi a.quasiIso_toComplex.iso.hom).1 ?_)
  rw [IsDiagramQuasiIso.iso_hom, a.iso_spec_assoc, ← chainComplexDerivedIso_nat, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, l, r, Functor.map_comp_assoc,
    Functor.map_comp_assoc, b.iso_spec]

theorem exists_freeLift (a : GammaLift X) : ∃ (P : Cx p I) (c : GammaLift P) (t : P ⟶ X) (q : P ⟶ stableChainComplex p a.sp), P.Free ∧ (∀ i, IsQuasiIsomorphism (t.fn i)) ∧
    (∀ i, IsQuasiIsomorphism (q.fn i)) ∧ GSph c a 0 t.fn ∧ GSph c (.self p a.sp) 0 q.fn ∧
    (cxD p I).map t ≫ a.iso.hom = (cxD p I).map q ≫ (chainComplexDerivedIso p a.sp).hom := by
  obtain ⟨P, f, fr, h⟩ := exists_free a.mid
  let c : GammaLift P := ⟨a.sp, P, _, _, h.comp a.quasiIso_toSpace, .id _⟩
  refine ⟨P, c, complexHomMk h.1 ≫ complexHomMk a.quasiIso_toComplex.1, complexHomMk h.1 ≫ complexHomMk a.quasiIso_toSpace.1, fr, (h.comp a.quasiIso_toComplex).2, c.quasiIso_toSpace.2,
    .of_span (a := c) (b := a) (𝟙 a.sp) h.1 (h.comp a.quasiIso_toComplex).1 (fun i _ => chainsFn_id a.sp i _) fun _ _ => rfl, .toSp c, ?_⟩
  rw [Functor.map_comp_assoc, Functor.map_comp_assoc, a.iso_spec]

theorem ComesFromRoof.gSph_of_roof (h : ComesFromRoof a b f) : GSph a b 0 f.fn := by
  obtain ⟨Z, φ, s, w, e⟩ := h
  obtain ⟨P, c, t, q, fr, qt, -, ht, hq, k⟩ := exists_freeLift a
  obtain ⟨g, eg⟩ := complexToDerived_map_surjective fr ((cxD p I).map (t ≫ f) ≫ b.quasiIso_toComplex.iso.inv)
  rw [Iso.eq_comp_inv, IsDiagramQuasiIso.iso_hom] at eg
  simp only [Category.assoc, Iso.inv_comp_eq] at e
  have e' : (cxD p I).map (g ≫ complexHomMk b.quasiIso_toSpace.1 ≫ stableChainHom p s) = (cxD p I).map (q ≫ stableChainHom p φ) := by
    rw [← cancel_mono (chainComplexDerivedIso p Z).hom]
    simp only [Functor.map_comp, Category.assoc, chainComplexDerivedIso_nat]
    rw [← b.iso_spec_assoc, reassoc_of% eg, Functor.map_comp_assoc, e, reassoc_of% k]
  have h₁ : GSph c (.self p Z) 0 (q ≫ stableChainHom p φ).fn := hq.comp (.strict φ)
  have h₂ := h₁.htpy (null_of_complexToDerived_map_eq fr e')
  have h₃ := GSph.cancel_target (g ≫ complexHomMk b.quasiIso_toSpace.1).2 (.strict s) ((quasiIso_chFn_iff_weakEquiv s).2 w) h₂
  have h₄ : GSph c b 0 (g ≫ complexHomMk b.quasiIso_toComplex.1).fn := (GSph.cancel_target g.2 (.toSp b) b.quasiIso_toSpace.2 h₃).comp (.toCx b)
  exact .cancel_source ht qt f.2 (h₄.htpy (null_of_complexToDerived_map_eq fr (f := t ≫ f) (by rw [← eg, Functor.map_comp])))

end SphericalLifts
end ArtinAllFields.GammaSpaceModel
