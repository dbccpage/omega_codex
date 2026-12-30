import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.Reduction
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory CartesianMonoidalCategory Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual.DegreeExistence

theorem bockstein_sequence_of_homology_iso (p : ℕ) {K L : ChainComplex Ab.{0} ℕ} (g : K ⟶ L) (su : ∀ n, Surjective (g.f n))
    (ke : ∀ n x, g.f n x = 0 ↔ ∃ y, x = p • y) (tf : ∀ n, Injective fun x : K.X n => p • x)
    {A B : ℕ → Ab.{0}} (a : ∀ i, K.homology i ≅ A i) (b : ∀ i, L.homology i ≅ B i) :
    letI r := fun i => (b i).hom ∘ HomologicalComplex.homologyMap g i ∘ (a i).inv
    Surjective (r 0) ∧ ∀ i, (∀ x, r i x = 0 → ∃ y, p • y = x) ∧ (Surjective (r (i + 1)) ↔ ∀ x : A i, p • x = 0 → x = 0) := by
  have w : (p • 𝟙 K) ≫ g = 0 := HomologicalComplex.hom_ext _ _ fun n => AddCommGrpCat.ext fun x => (ke n _).2 ⟨x, rfl⟩
  have s : (ShortComplex.mk _ _ w).ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    .mk' ((ShortComplex.ab_exact_iff _).2 fun x hx => ((ke n x).1 hx).imp fun _ => Eq.symm)
      ((AddCommGrpCat.mono_iff_injective _).2 (tf n)) ((AddCommGrpCat.epi_iff_surjective _).2 (su n))
  have S : ∀ i, Surjective ((b i).hom ∘ HomologicalComplex.homologyMap g i ∘ (a i).inv) ↔ Epi (HomologicalComplex.homologyMap g i) := fun i => by
    rw [Surjective.of_comp_iff' (ConcreteCategory.bijective_of_isIso _), Surjective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso _).2,
      AddCommGrpCat.epi_iff_surjective]
  have P : ∀ i x, HomologicalComplex.homologyMap (p • 𝟙 K) i x = p • x := fun i x => by
    have := (HomologicalComplex.homologyFunctor Ab _ i).map_nsmul (f := 𝟙 K) (n := p)
    rw [CategoryTheory.Functor.map_id] at this
    exact ConcreteCategory.congr_hom this x
  have := (AddCommGrpCat.epi_iff_surjective _).2 (su 0)
  refine ⟨(S 0).2 (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel g 0 (by simp)), fun i => ⟨fun x hx => ?_, ?_⟩⟩
  · obtain ⟨y, hy⟩ : ∃ y, HomologicalComplex.homologyMap (p • 𝟙 K) i y = (a i).inv x :=
      (ShortComplex.ab_exact_iff _).1 (s.homology_exact₂ i) _ ((ConcreteCategory.bijective_of_isIso (b i).hom).1 (hx.trans (map_zero _).symm))
    exact ⟨(a i).hom y, by rw [← map_nsmul, ← P, hy]; simp⟩
  · have : Epi (HomologicalComplex.homologyMap g (i + 1)) ↔ Mono (HomologicalComplex.homologyMap (p • 𝟙 K) i) :=
      (s.homology_exact₃ (i + 1) i rfl).epi_f_iff.trans (s.homology_exact₁ (i + 1) i rfl).mono_g_iff.symm
    rw [S, this, AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero, (a i).addCommGroupIsoToAddEquiv.surjective.forall]
    simp only [P, ← map_nsmul, AddEquiv.map_eq_zero_iff]

def red (p i : ℕ) (X : GSp) : (H ℤ i).obj X →+ (H (ZMod p) i).obj X := HomologyCoefficientChange (Int.castRingHom (ZMod p)) i X
theorem red_map (p i : ℕ) {X Y : GSp} (f : X ⟶ Y) (x) : red p i Y ((H ℤ i).map f x) = (H (ZMod p) i).map f (red p i X x) := HomologyCoefficientChange_map ..

theorem bockstein_sequence (p : ℕ) [NeZero p] (X : GSp) : Surjective (red p 0 X) ∧ ∀ i, (∀ x, red p i X x = 0 → ∃ y, p • y = x) ∧
    (Surjective (red p (i + 1) X) ↔ ∀ x : (H ℤ i).obj X, p • x = 0 → x = 0) := by
  have tf (R : Type) [CommRing R] [IsAddTorsionFree R] (n) : Injective fun x : ((stableSimplicialChains R).obj X).obj n => p • x := fun x y e =>
    (stableChainBasis R X n).repr.injective (nsmul_right_injective (NeZero.ne p) (by simpa only [map_nsmul] using congrArg (stableChainBasis R X n).repr e))
  have := bockstein_sequence_of_homology_iso p ((chainCoefficientChange (Int.castRingHom (ZMod p))).app X) (fun _ => Witt.linCoef_surj (Int.castRingHom (ZMod p)) ZMod.intCast_surjective _)
    (fun _ => Witt.linCoef_ker (Int.castRingHom (ZMod p)) ZMod.intCast_surjective (fun x => ZMod.intCast_zmod_eq_zero_iff_dvd x p) _)
    (fun n => tf ℤ (op ⦋n⦌)) (fun i => (forgetH ℤ i).app X) fun i => (forgetH (ZMod p) i).app X
  exact this

variable {Z : GSp}
def cylinderEndInclusion (i : Fin 2) (X : GSp) : X ⟶ cst.obj Δ[1] ⊗ X where
  app n := { app _ := ↾fun x => (SSet.stdSimplex.const 1 i n, x), naturality _ _ _ := rfl }
  naturality _ _ _ := rfl
def base : 𝟙_ GSp ⟶ sphere where
  app n := { app _ := ↾fun _ => none, naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

def yo {X : GammaSet₂} (z : X.obj .one) : GammaSet₂.unit ⟶ X where
  app K := ↾fun o => X.map (FinPt.hom fun _ => o) z
  naturality K _ f := ConcreteCategory.hom_ext _ _ fun o => (GammaSet₂.map_map X (FinPt.hom (K := .one) (L := K) fun _ => o) f z).symm
def verts (Z : GSp) : disc.obj (Z _⦋0⦌) ⟶ Z where
  app n := Z.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
  naturality n _ θ := Z.map_comp (SimplexCategory.const n.unop ⦋0⦌ 0).op θ
theorem verts_zero (Z : GSp) : (verts Z).app (op ⦋0⦌) = 𝟙 (Z _⦋0⦌) :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => Z.map f.op) (Subsingleton.elim _ (𝟙 _))).trans (Z.map_id _)
def vert (z : (Z _⦋0⦌).obj .one) : sphere ⟶ Z := disc.map (yo z) ≫ verts Z
def pt (z : sphere ⟶ Z) : (Z _⦋0⦌).obj .one := (z.app _).app .one (some ())
theorem pt_vert (z) : pt (vert (Z := Z) z) = z :=
  (ConcreteCategory.congr_hom (congr_app (verts_zero Z) .one) _).trans (ConcreteCategory.congr_hom ((Z _⦋0⦌).map_id .one) z)
theorem vert_pt (z : sphere ⟶ Z) : vert (pt z) = z := by
  have : yo (pt z) = z.app _ := GammaSet₂.hom_ext fun K o =>
    (ConcreteCategory.congr_hom ((z.app (op ⦋0⦌)).naturality (FinPt.hom (K := .one) (L := K) fun _ => o)) (pt (𝟙 sphere))).symm
  rw [vert, this]
  exact NatTrans.ext (funext fun n => (z.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op).symm)

def edge {X : GammaSet₂} (u : X ⟶ Z _⦋1⦌) : cst.obj Δ[1] ⊗ disc.obj X ⟶ Z where
  app n :=
    { app K := ↾fun x => (u ≫ Z.map (Y := n) x.1.down.op).app K x.2
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom ((u ≫ Z.map (Y := n) x.1.down.op).naturality f) x.2 }
  naturality n _ θ := GammaSet₂.hom_ext fun K x => ConcreteCategory.congr_hom (congr_app (Z.map_comp (Y := n) x.1.down.op θ) K) (u.app K x.2)
def yo₂ {X : GammaSet₂} (z : X.obj (.of Bool)) : GammaSet₂.unit ⊗ GammaSet₂.unit ⟶ X where
  app K := ↾fun o => X.map (FinPt.hom (K := .of Bool) (L := K) fun b => bif b then o.1 else o.2) z
  naturality K _ f := ConcreteCategory.hom_ext _ _ fun o =>
    ((GammaSet₂.map_map X _ f z).trans (congrArg (X.map · z) (FinPt.hom_ext fun b => by cases b <;> rfl))).symm

variable (R : Type) [CommRing R] {V : Type} [AddCommGroup V] [Module R V]

structure IsDeg (g : (sphere ⟶ Z) → V) : Prop where
  htpy : ∀ h, g (cylinderEndInclusion 1 _ ≫ h) = g (cylinderEndInclusion 0 _ ≫ h)
  add : ∀ h : sphere ⊗ sphere ⟶ Z, g (lift (𝟙 _) (𝟙 _) ≫ h) = g (lift (𝟙 _) (toUnit _ ≫ base) ≫ h) + g (lift (toUnit _ ≫ base) (𝟙 _) ≫ h)

theorem IsDeg.exists_lin {g : (sphere ⟶ Z) → V} (hg : IsDeg g) : ∃ ψ : (lin R).obj (Z _⦋0⦌) ⟶ .of R V,
    (∀ z, ψ (linMk R (pt z)) = g z) ∧ (lin R).map (Z.δ 0) ≫ ψ = (lin R).map (Z.δ 1) ≫ ψ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (lin R).obj (Z _⦋0⦌) ⟶ .of R V, ∀ z, ψ (linMk R z) = g (vert z) := by
    refine (fun h => ⟨ModuleCat.ofHom (linDesc R (fun z => g (vert z)) h), linDesc_mk R _ h⟩) fun x => ?_
    let u : sphere ⊗ sphere ⟶ disc.obj (Z _⦋0⦌) := { app _ := yo₂ x, naturality _ _ _ := rfl }
    have e : ∀ (d : sphere ⟶ sphere ⊗ sphere) (s : Set (FinPt.of Bool)), (∀ b : Bool, (FinPt.ind s).fn b = bif b then (pt d).1 else (pt d).2) →
        vert ((Z _⦋0⦌).map (FinPt.ind s) x) = d ≫ u ≫ verts Z := fun d s h =>
      (congrArg vert ((congrArg ((Z _⦋0⦌).map · x) (FinPt.hom_ext (g := FinPt.hom _) h)).trans
        (ConcreteCategory.congr_hom (congr_app (verts_zero Z) .one) (pt (d ≫ u))).symm)).trans (vert_pt (d ≫ u ≫ verts Z))
    rw [e (lift (𝟙 _) (𝟙 _)) .univ, e (lift (𝟙 _) (toUnit _ ≫ base)) {true}, e (lift (toUnit _ ≫ base) (𝟙 _)) {false}]
    · exact hg.add _
    all_goals rintro (_ | _) <;> (rw [FinPt.ind_fn]; rfl)
  · refine ⟨ψ, fun z => by rw [hψ, vert_pt], lin_hom_ext fun x => ?_⟩
    have e : ∀ i, vert ((Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app _ x) = cylinderEndInclusion i _ ≫ edge (yo x) := fun i =>
      (congrArg (fun y => vert ((Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app _ y))
        (ConcreteCategory.congr_hom ((Z _⦋1⦌).map_id .one) x).symm).trans (vert_pt (cylinderEndInclusion i _ ≫ edge (yo x)))
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, lin_map_mk, lin_map_mk, hψ, hψ]
    rw [SimplicialObject.δ, SimplicialObject.δ, SimplexCategory.δ_one_eq_const, SimplexCategory.δ_zero_eq_const, e, e, hg.htpy]

theorem desc_zero {M N : SimplicialObject (ModuleCat.{0} R)} (f : M ⟶ N) {Q} (ψ : N _⦋0⦌ ⟶ Q) (w : N.δ 0 ≫ ψ = N.δ 1 ≫ ψ) :
    ∃ φ, zeroClass.app (AlternatingFaceMapComplex.obj M) ≫ φ = f.app _ ≫ ψ := by
  have key (K : ChainComplex (ModuleCat.{0} R) ℕ) (q : K.X 0 ⟶ Q) (w : K.d 1 0 ≫ q = 0) : ∃ φ, (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫ φ = q :=
    ⟨K.isoHomologyι₀.hom ≫ K.descOpcycles q 1 (by simp) w, by rw [Category.assoc, Iso.inv_hom_id_assoc]; simp⟩
  have : (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • M.δ (n := 0) i) ≫ f.app _ ≫ ψ = 0 := by simp [w]
  exact key (AlternatingFaceMapComplex.obj M) (f.app (op ⦋0⦌) ≫ ψ) ((congrArg (· ≫ f.app _ ≫ ψ) (AlternatingFaceMapComplex.obj_d_eq M 0)).trans this)

theorem one_abs {C L h : GSp ⥤ ModuleCat.{0} R} (π : C ⟶ h) (ev : C ⟶ L) (o : L.obj sphere) (eπ : ∀ Z, Epi (π.app Z))
    (eC : ∀ Z, IsIso (C.map (verts Z))) (e : ∀ X, ∃ e : h.obj (disc.obj X) ≅ L.obj _, π.app _ ≫ e.hom = ev.app _)
    (sp : ∀ Z (M : Submodule R (L.obj Z)), (∀ z, L.map z o ∈ M) → ∀ v, v ∈ M) :
    ∃ u : h.obj sphere, ∀ Z, (∀ M : Submodule R (h.obj Z), (∀ z, h.map z u ∈ M) → ∀ v, v ∈ M) ∧
      ∀ Q (φ : _ ⟶ Q) ψ, π.app Z ≫ φ = ev.app Z ≫ ψ → ∀ z, φ (h.map z u) = ψ (L.map z o) := by
  simp only [ModuleCat.epi_iff_surjective] at eπ
  choose e he using e
  obtain ⟨c, hc⟩ := eπ _ ((e _).inv o)
  obtain rfl : ev.app _ c = o := by rw [← he, ModuleCat.comp_apply, hc]; simp
  refine ⟨π.app _ c, fun Z => ⟨fun M hM v => ?_, fun Q φ ψ w z => ?_⟩⟩
  · obtain ⟨v, rfl⟩ := eπ _ v
    obtain ⟨v, rfl⟩ := (ConcreteCategory.bijective_of_isIso (C.map (verts Z))).2 v
    have k : ∀ v, ev.app _ v ∈ M.comap ((e _).inv ≫ h.map (verts Z)).hom ↔ π.app _ (C.map (verts Z) v) ∈ M := fun v => by simp [← he]
    refine (k v).1 (sp _ _ (fun z => ?_) _)
    rw [← NatTrans.naturality_apply, k]; simpa using hM (z ≫ verts Z)
  · simpa using ConcreteCategory.congr_hom w (C.map z c)

theorem exists_one : ∃ u : (H R 0).obj sphere, ∀ Z, (∀ M : Submodule R ((H R 0).obj Z), (∀ z, (H R 0).map z u ∈ M) → ∀ v, v ∈ M) ∧
    ∀ (V : Type) [AddCommGroup V] [Module R V] (g : (sphere ⟶ Z) → V), IsDeg g → ∃ φ : (H R 0).obj Z →+ V, ∀ z, φ ((H R 0).map z u) = g z := by
  have sp : ∀ (Z : GSp) (M : Submodule R ((lin R).obj (Z _⦋0⦌))),
      (∀ z : sphere ⟶ Z, (lin R).map (z.app _) (linMk R (pt (𝟙 sphere))) ∈ M) → ∀ v, v ∈ M := fun Z M h v =>
    Submodule.span_le.2 (Set.range_subset_iff.2 fun z => by
      have := h (vert z); rw [lin_map_mk] at this; rw [← pt_vert z]; exact this) ((span_linMk R _).ge (Submodule.mem_top (x := v)))
  obtain ⟨u, hu⟩ := one_abs R (C := stableSimplicialChains R ⋙ (evaluation _ _).obj (op ⦋0⦌)) (L := underivedChains R ⋙ (evaluation _ _).obj (op ⦋0⦌)) (h := H R 0)
    (Functor.whiskerLeft (ch R) zeroClass) (Functor.whiskerRight (resolvedToUnderivedChains R) _) (linMk R (pt (𝟙 sphere))) (fun Z => epi_zeroClass ((ch R).obj Z))
    (fun Z => by
      have : IsIso ((verts Z).app (op ⦋0⦌)) := by rw [verts_zero]; exact IsIso.id _
      exact (bar ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ lin R).map_isIso ((verts Z).app (op ⦋0⦌)))
    (fun X => ⟨(H0Iso R).app X, zeroClass_H0Iso R X⟩) sp
  refine ⟨u, fun Z => ⟨(hu Z).1, fun V _ _ g hg => ?_⟩⟩
  obtain ⟨ψ, h1, h2⟩ := hg.exists_lin R
  obtain ⟨φ, w⟩ := desc_zero R ((resolvedToUnderivedChains R).app Z) ψ h2
  exact ⟨φ.hom.toAddMonoidHom, fun z => ((hu Z).2 _ φ ψ w z).trans ((congrArg ψ (lin_map_mk R (z.app _) _)).trans (h1 z))⟩

theorem isZero_sphere (n : ℕ) : IsZero ((H R (n + 1)).obj sphere) := by
  have := quasiIso_resolvedToUnderivedChains R flat_sphere
  refine ((exactAt_iff_of_quasiIsoAt ((alternatingFaceMapComplex _).map ((resolvedToUnderivedChains R).app sphere)) (n + 1)).2 ?_).isZero_homology
  exact (ChainComplex.alternatingConst_exactAt ((lin R).obj GammaSet₂.unit) _ n.succ_ne_zero).of_iso
    ((alternatingFaceMapComplex _).mapIso (Functor.constComp _ GammaSet₂.unit (lin R)) ≪≫ alternatingFaceMapComplexConst.app _).symm

def ends (X : GSp) (i : Fin 2) : X ⟶ cst.obj ∂Δ[1] ⊗ X where
  app n := { app _ := ↾fun x => (⟨SSet.stdSimplex.const 1 i n, (Formal.mem_boundary _).2 ⟨i + 1, fun _ => show i ≠ i + 1 by omega⟩⟩, x)
             naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

def ends_colimit (X : GSp) : IsColimit (Cofan.mk _ (ends X)) := by
  have c : ∀ n (b : (∂Δ[1] : SSet.{0}).obj n) i, SSet.stdSimplex.asOrderHom b.1 i = SSet.stdSimplex.asOrderHom b.1 0 := fun n b i => by
    obtain ⟨j, hj⟩ := (Formal.mem_boundary _).1 b.2
    exact (by decide : ∀ a b j : Fin 2, a ≠ j → b ≠ j → a = b) _ _ j (hj i) (hj 0)
  refine Cofan.IsColimit.mk _ (fun s =>
    { app n :=
        { app K := ↾fun x => ((s.inj (SSet.stdSimplex.asOrderHom x.1.1 0)).app n).app K x.2
          naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom (((s.inj _).app n).naturality f) x.2 }
      naturality n m θ := GammaSet₂.hom_ext fun K x =>
        (congrArg (fun i => ((s.inj i).app m).app K ((X.map θ).app K x.2)) (c n x.1 (θ.unop.toOrderHom 0))).trans
          (ConcreteCategory.congr_hom (congr_app ((s.inj _).naturality θ) K) x.2) }) (fun _ _ => rfl) fun s m hm => GSp.hom_ext fun n K x => ?_
  refine .trans (congrArg ((m.app n).app K) ?_) (ConcreteCategory.congr_hom (congr_app (congr_app (hm (SSet.stdSimplex.asOrderHom x.1.1 0)) n) K) x.2)
  exact Prod.ext (Subtype.ext (ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (c n x.1)))))) rfl
end ArtinAllFields.GammaSpaceModel.Dual.DegreeExistence
