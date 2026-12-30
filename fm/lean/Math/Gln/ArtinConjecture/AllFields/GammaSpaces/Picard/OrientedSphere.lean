import Gln.ArtinConjecture.AllFields.GammaSpaces.Picard.EquivariantComplexes
import Gln.ArtinConjecture.AllFields.GammaSpaces.Picard.KunnethFormula
open CategoryTheory MonoidalCategory Simplicial
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Pic
open Ch ArtinAllFields.SphereSpectrum LiftTensorProduct

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X Y : Cx p (SingleObj G)} {A L : FlatGammaDiagram (SingleObj G)}

variable (X) in
structure Line where
  φ : X.M (.star G) →ₗ[ZMod p] ZMod p
  bd : ∀ x, φ (d x) = 0
  deg : ∀ n ≠ 0, ∀ x ∈ DifferentialGrading.X n, φ x = 0
  inv : ∀ g x, d x = 0 → φ (X.map g x) = φ x
  inj : ∀ x, d x = 0 → φ x = 0 → ∃ y, d y = x
  surj : ∀ r, ∃ x, d x = 0 ∧ φ x = r

namespace Line
def comap (l : Line Y) (k : X.M (.star G) →ₗ[ZMod p] Y.M (.star G)) (h : IsHom 0 k) (q : IsQuasiIsomorphism k) (inv : ∀ g x, d x = 0 → l.φ (k (X.map g x)) = l.φ (k x)) : Line X where
  φ := l.φ ∘ₗ k
  bd x := by simp [← h.comm, l.bd]
  deg n e x m := l.deg _ (by simpa) _ (h.deg m)
  inv := inv
  inj x c e := let ⟨y, e⟩ := l.inj (k x) (by simp [h.comm, c]) e; q.inj x y c e
  surj r := by
    obtain ⟨y, c, rfl⟩ := l.surj r
    obtain ⟨x, z, c, e⟩ := q.surj y c
    exact ⟨x, c, by simp [e, l.bd]⟩

def source (l : Line Y) {f} (q : IsDiagramQuasiIso X Y f) : Line X := l.comap _ (SphericalLifts.isHom q.1 _) (q.2 _) fun g x c =>
  (congrArg l.φ (q.1.nat g x)).trans (l.inv g (SphericalLifts.lm q.1.1 _ x) (by rw [(SphericalLifts.isHom q.1 _).comm, c, map_zero]))

theorem target (l : Line X) {f} (q : IsDiagramQuasiIso X Y f) : Nonempty (Line Y) := by
  obtain ⟨k, h, a, -⟩ := (IsQuasiIsomorphism.isEquiv (X.isDG _) (Y.isDG _) (SphericalLifts.isHom q.1 (.star G)) (q.2 _)).exists_inv
  refine ⟨l.comap k h.1 h.qis fun g y c => ?_⟩
  have (x y z) (c : d x = 0) (e : f _ x = y + d z) : l.φ (k y) = l.φ x := by
    obtain ⟨w, (r : k (f _ x) = x + d w)⟩ := a.cycle c
    simpa [e, ← h.comm, l.bd] using congrArg l.φ r
  obtain ⟨x, z, c, e⟩ := (q.2 _).surj y c
  rw [this x y z c e, ← l.inv g x c]
  exact this _ _ (Y.map g z) (by rw [(X.isHom g).comm, c, map_zero]) (by rw [(Y.isHom g).comm, ← map_add, ← e]; exact q.1.nat g x)

theorem equiv (l : Line X) {V : Type} [AddCommGroup V] [Module (ZMod p) V] (S : Split (ZMod p) (X.M (.star G)) V) :
    ∃ e : V ≃ₗ[ZMod p] ZMod p, ∀ x, d x = 0 → e (S.r x) = l.φ x := by
  have k (x) (c : d x = 0) : l.φ (S.i (S.r x)) = l.φ x := by simp [S.cycle c, l.bd]
  refine ⟨.ofBijective (l.φ ∘ₗ S.i) ⟨(injective_iff_map_eq_zero _).2 fun v e => ?_, fun r => ?_⟩, k⟩
  · obtain ⟨y, e⟩ := l.inj _ (S.d_i v) e
    rw [← S.r_i v, ← e, S.r_d]
  · obtain ⟨x, c, rfl⟩ := l.surj r
    exact ⟨_, k x c⟩
end Line

variable (p) in
def vertexChain (L : FlatGammaDiagram (SingleObj G)) (x : DegreeZeroPoint L) : (lc p L).M (.star G) := EilenbergZilber.sof ((sl (ZMod p)).obj (L.obj _)) 0 (linMk _ x)

theorem smap_vertex (f : A.obj (.star G) ⟶ L.obj (.star G)) (x) : EilenbergZilber.smap ((sl (ZMod p)).map f) (vertexChain p A x) = vertexChain p L ((f.app _).f.app _ x) :=
  (EilenbergZilber.smap_sof_eq_sof_app _ 0 _).trans (congrArg (EilenbergZilber.sof ((sl (ZMod p)).obj (L.obj _)) 0) (DayConvolution₂.lin_map_mk (ZMod p) (f.app _).f x))

theorem eq_zero_of_forall_vertex_eq_zero (φ : (lc p L).M (.star G) →ₗ[ZMod p] ZMod p) (deg : ∀ n ≠ 0, ∀ x ∈ DifferentialGrading.X n, φ x = 0) (h : ∀ x, φ (vertexChain p L x) = 0) (z) : φ z = 0 := by
  refine EilenbergZilber.simplicialTotal_induction (A := (sl (ZMod p)).obj (L.obj (.star G))) (P := fun z => φ z = 0) z ?_ fun x y a b => (φ.map_add x y).trans (by rw [a, b, add_zero])
  rintro (_ | n) x
  · exact LinearMap.congr_fun (DayConvolution₂.lin_ext (ZMod p) (X := ((L.obj (.star G)).obj (.op ⦋0⦌)).X) (f := φ ∘ₗ EilenbergZilber.sof ((sl (ZMod p)).obj (L.obj (.star G))) 0) (g := 0) h) x
  · exact deg _ (by omega) _ (EilenbergZilber.sof_mem (n + 1) x)

theorem lf_e_vertex_eq_fund (B : SingleObj G ⥤ SSet.{0}) (y) : lf p (co B).e _ (vertexChain p (co B).X (gen y)) = fund p _ := smap_vertex ((co B).e.app _) _

theorem Line.fund_ne (u : Line (lc p (𝟙_ (FlatGammaDiagram (SingleObj G))))) : u.φ (fund p _) ≠ 0 := fun e =>
  let ⟨y, e⟩ := u.inj _ (d_fund p _) e; one_ne_zero ((fund_spec p _).1 y 1 (by rw [e, one_smul]))

theorem exists_section (u : Line (lc p (𝟙_ (FlatGammaDiagram (SingleObj G))))) (l : Line (lc p L)) :
    ∃ s : (co (ss (orb G))).X ⟶ L, ∃ c ≠ 0, ∀ z, l.φ (lf p s _ z) = c * u.φ (lf p (co (ss (orb G))).e _ z) := by
  obtain ⟨x, n⟩ : ∃ x, l.φ (vertexChain p L x) ≠ 0 := by
    by_contra! h
    obtain ⟨z, -, e⟩ := l.surj 1
    exact zero_ne_one ((eq_zero_of_forall_vertex_eq_zero _ l.deg h z).symm.trans e)
  obtain ⟨s, hs⟩ := exists_orbit L x
  obtain ⟨c, n, hc⟩ : ∃ c ≠ 0, c * u.φ (fund p _) = l.φ (vertexChain p L x) := ⟨_, div_ne_zero n u.fund_ne, div_mul_cancel₀ _ u.fund_ne⟩
  obtain ⟨φ, e⟩ : ∃ φ : _ →ₗ[ZMod p] ZMod p, ∀ z, φ z = l.φ (lf p s _ z) - c * u.φ (lf p (co (ss (orb G))).e _ z) :=
    ⟨l.φ ∘ₗ SphericalLifts.lm (isChainMapOverId_flat_chain_map p s).1 _ - c • u.φ ∘ₗ SphericalLifts.lm (isChainMapOverId_flat_chain_map p (co (ss (orb G))).e).1 _, fun _ => rfl⟩
  refine ⟨s, c, n, fun z => sub_eq_zero.1 ((e z).symm.trans (eq_zero_of_forall_vertex_eq_zero φ (fun n k z m => ?_) ?_ z))⟩
  · rw [e, l.deg (n + 0) (by omega) (lf p s _ z) ((isChainMapOverId_flat_chain_map p s).deg _ m), u.deg (n + 0) (by omega) (lf p _ _ z) ((isChainMapOverId_flat_chain_map p _).deg _ m), mul_zero, sub_self]
  rintro ⟨y, _ | _⟩
  · have := left_eq_add.1 (DayConvolution₂.linMk_split (ZMod p) (f := 𝟙 _) (h := FinPt.null _ _) (fun _ => .inl ⟨rfl, rfl⟩) (gen y))
    have k (L : FlatGammaDiagram (SingleObj G)) (x : DegreeZeroPoint L) (h : linMk (ZMod p) x = 0) : vertexChain p L x = 0 := by rw [vertexChain, h]; exact map_zero (EilenbergZilber.sof _ 0)
    exact (congrArg φ (k _ _ this)).trans φ.map_zero
  · obtain ⟨g, k⟩ := hs y
    refine (e (vertexChain p (co (ss (orb G))).X (gen y))).trans (sub_eq_zero.2 ?_)
    rw [lf_e_vertex_eq_fund, hc, ← l.inv g (vertexChain p L x) (Tot.d_of_zero _)]
    exact congrArg l.φ ((smap_vertex (s.app _) _).trans ((congrArg (vertexChain p L) k).trans (smap_vertex (L.map g) x).symm))

theorem Total.exists_section [Preadditive (HomotopyCategoryOfSpectra p (SingleObj G))] (T : Total p G) (u : Line (lc p (𝟙_ (FlatGammaDiagram (SingleObj G))))) (l : Line (lc p L)) :
    Nontrivial (T.h.obj ((FlatGammaDiagram.ho p _).obj (co (ss (orb G))).X)) ∧
    ∃ (s : _ ⟶ (FlatGammaDiagram.ho p _).obj L) (i : _ ≅ _), T.h.map s = T.h.map ((FlatGammaDiagram.ho p _).map (co (ss (orb G))).e) ≫ i.hom := by
  obtain ⟨s, c, n, h⟩ := Pic.exists_section u l
  obtain ⟨a, ha⟩ := u.equiv (T.S _)
  obtain ⟨b, hb⟩ := l.equiv (T.S _)
  obtain ⟨x, dx, ex⟩ : ∃ x, d x = 0 ∧ lf p (co (ss (orb G))).e (.star G) x = fund p _ := ⟨_, by exact Tot.d_of_zero _, lf_e_vertex_eq_fund (ss (orb G)) ⟨_, 1, rfl⟩⟩
  generalize co (ss (orb G)) = K at *
  have z {L} (s : K.X ⟶ L) (v) : d (lf p s _ ((T.S _).i v)) = 0 := ((SphericalLifts.isHom (isChainMapOverId_flat_chain_map p s) _).comm _).trans (by rw [Split.d_i, map_zero])
  refine ⟨⟨(T.S _).r x, 0, fun e => u.fund_ne ?_⟩, (FlatGammaDiagram.ho p _).map s, (a ≪≫ₗ .smulOfNeZero _ _ c n ≪≫ₗ b.symm).toModuleIso,
    ConcreteCategory.hom_ext _ _ fun v => b.eq_symm_apply.2 ?_⟩
  · have := (T.S _).cycle dx
    rw [e, map_zero, eq_comm, sub_eq_zero] at this
    rw [← ex, this]
    exact (congrArg u.φ ((isChainMapOverId_flat_chain_map p K.e).comm _ _).symm).trans (u.bd _)
  · change b (T.h.map ((FlatGammaDiagram.ho p _).map s) v) = c * a (T.h.map ((FlatGammaDiagram.ho p _).map K.e) v)
    rw [T.map, T.map, ha _ (z ..), hb _ (z ..), h]

theorem Spaces.pic {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [Exact C] (F : Spaces G C)
    (h : C ⥤ ModuleCat.{0} (ZMod p)) [h.Additive] [h.ReflectsIsomorphisms] (kun : ∀ X, h ⋙ tensorRight (h.obj X) ≅ tensorRight X ⋙ h) (K : EquivariantSimplicialComplex G)
    (const : ∀ c : (F.obj K).X ⟶ 𝟙_ C, ∃ w, (F.obj K).e ≫ w = c)
    (_ : Nontrivial (h.obj (F.obj K).X)) {L} (s : _ ⟶ L) (i : _ ≅ _) (e : h.map s = h.map (F.obj K).e ≫ i.hom) :
    (∃ T, Nonempty (T ⊗ L ≅ 𝟙_ C)) ∧ (p ≠ 2 → (L ⊗ L ≅ 𝟙_ C) → Nonempty (𝟙_ C ≅ L)) := by
  have := reflects_of_homology (kun (F.obj K).X)
  refine ⟨exists_inverse _ (triv_of_homology (kun _) _ e), fun n => ?_⟩
  replace n : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have two {V W : ModuleCat.{0} (ZMod p)} (f : V ⟶ W) [IsIso f] : IsIso (f + f) := by
    rw [← two_smul (ZMod p)]; exact ⟨(2 : ZMod p)⁻¹ • inv f, by simp [n], by simp [n]⟩
  have : IsIso (𝟙 (𝟙_ C) + 𝟙 _) := by rw [← isIso_iff_of_reflects_iso _ h, h.map_add]; exact two _
  have k {W} (f : W ⟶ K) : h.map (F.map f ≫ s) = h.map (F.obj W).e ≫ i.hom := by rw [h.map_comp, e, ← h.map_comp_assoc, F.map_e]
  have half := IsIso.inv_hom_id (𝟙 (𝟙_ C) + 𝟙 (𝟙_ C))
  rw [Preadditive.comp_add, Category.comp_id] at half
  exact F.sqrt (t := s) half
    (fun _ f => triv_of_homology (kun _) _ (k f)) (fun _ f g => triv_of_homology (kun _) (i.hom + i.hom) (by rw [h.map_add, k, k, Preadditive.comp_add])) const

theorem pic (u : Line (lc p (𝟙_ (FlatGammaDiagram (SingleObj G))))) (l : Line (lc p L)) : (∃ B, Nonempty ((FlatGammaDiagram.ho p _).obj (L ⊗ B) ≅ (FlatGammaDiagram.ho p _).obj (𝟙_ _))) ∧
    (p ≠ 2 → ((FlatGammaDiagram.ho p _).obj (L ⊗ L) ≅ (FlatGammaDiagram.ho p _).obj (𝟙_ _)) → Nonempty ((FlatGammaDiagram.ho p _).obj L ≅ (FlatGammaDiagram.ho p _).obj (𝟙_ _))) := by
  obtain ⟨_⟩ := nonempty_preadditive (p := p) (I := SingleObj G)
  obtain ⟨_, _, ⟨_⟩⟩ := FlatGammaDiagram.exists_monoidal p (SingleObj G)
  have := monoidalPreadditive p (SingleObj G)
  have := exact_ho p (SingleObj G)
  obtain ⟨T⟩ := nonempty_total p G
  obtain ⟨n, s, i, e⟩ := T.exists_section u l
  let ε := Functor.Monoidal.εIso (FlatGammaDiagram.ho p (SingleObj G))
  have μ := Functor.Monoidal.μIso (FlatGammaDiagram.ho p (SingleObj G))
  have c (c : _ ⟶ 𝟙_ _) : ∃ w, ((FlatGammaDiagram.ho p _).map (co (ss (orb G))).e ≫ ε.inv) ≫ w = c :=
    let ⟨w, e⟩ := exists_const (c ≫ ε.hom); ⟨ε.hom ≫ w ≫ ε.inv, by simp [reassoc_of% e]⟩
  have e' : T.h.map s = T.h.map ((FlatGammaDiagram.ho p _).map (co (ss (orb G))).e ≫ ε.inv) ≫ (T.h.mapIso ε ≪≫ i).hom := by simp [e]
  obtain ⟨⟨X, ⟨j⟩⟩, r⟩ := (spaces p G).pic T.h (fun X => (T.kunneth X).some) (orb G) c n s _ e'
  obtain ⟨B, ⟨b⟩, -⟩ := FlatGammaDiagram.exists_right X
  exact ⟨⟨B, ⟨(μ _ _).symm ≪≫ whiskerLeftIso _ b ≪≫ β_ _ _ ≪≫ j ≪≫ ε⟩⟩, fun n v => (r n (μ _ _ ≪≫ v ≪≫ ε.symm)).map (·.symm ≪≫ ε)⟩

end ArtinAllFields.GammaSpaceModel.Pic
