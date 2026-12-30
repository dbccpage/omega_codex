import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.FiniteLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.ExtSign
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
section
variable {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} Λ))
theorem exists_section_glue_of_disjoint_cover {I : Type} {S : Y.Etale} {V : I → Y.Etale} (g : ∀ i, V i ⟶ S)
    (hg : Sieve.ofArrows _ g ∈ Y.smallEtaleTopology S) (hm : ∀ i, Mono (g i))
    (hd : ∀ (Z : Y.Etale) i j (a : Z ⟶ V i) (b : Z ⟶ V j), a ≫ g i = b ≫ g j → i ≠ j → IsEmpty Z.left)
    (t : ∀ i, F.obj.obj (op (V i))) : ∃ x : F.obj.obj (op S), ∀ i, F.obj.map (g i).op x = t i := by
  refine sec_glue F g hg t (fun W i j a b w => ?_)
  by_cases h : i = j
  · subst h
    rw [(cancel_mono (g i)).1 w]
  · have := sec_empty F (hd W i j a b w h)
    exact Subsingleton.elim _ _
end

variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀) (Λ : Type) [CommRing Λ]

set_option backward.isDefEq.respectTransparency false in
theorem Phi_surj {F G : EtaleCohomologyTheory.Sh Λ (GeometricFibre₂ f φ₀)} (g : F ⟶ G) [Epi g] (c : TestObjectOverScheme ι f) :
    Function.Surjective (((Phi f J Λ).map g).app c) := by
  have hls : Sheaf.IsLocallySurjective g := (Sheaf.isLocallySurjective_iff_epi' (φ := g)).2 inferInstance
  intro q
  obtain ⟨U, s, z, rfl⟩ := (pnt J c).toPresheafFiber_jointly_surjective q
  obtain ⟨W, π, s', n, V, ιj, hs', hR, hcov, hm, hd⟩ :=
    exists_lift_disjoint_union_of_covering_sieve J c s (Presheaf.imageSieve_mem (GeometricFibre₂ f φ₀).smallEtaleTopology g.hom z.down)
  choose t ht using hR
  obtain ⟨x, hx⟩ := exists_section_glue_of_disjoint_cover F ιj hcov hm hd t
  have e : g.hom.app (op W) x = G.obj.map π.op z.down := by
    refine sec_ext G ιj hcov _ _ (fun j => ?_)
    rw [← ConcreteCategory.comp_apply, ← g.hom.naturality, ConcreteCategory.comp_apply, hx j, ht j,
      ← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← op_comp]
  refine ⟨(pnt J c).toPresheafFiber W s' (F.obj ⋙ toAb Λ) (ULift.up x), ?_⟩
  change (pnt J c).presheafFiber.map (Functor.whiskerRight g.hom (toAb Λ))
    ((pnt J c).toPresheafFiber W s' (F.obj ⋙ toAb Λ) (ULift.up x)) = _
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_apply]
  have hs'' : (pnt J c).fiber.map π s' = s := hs'
  have h1 := GrothendieckTopology.Point.toPresheafFiber_w_apply (pnt J c) π s' (G.obj ⋙ toAb Λ) z
  rw [hs''] at h1
  refine Eq.trans ?_ h1
  congr 1
  exact ULift.ext _ _ e

instance : (Phi f J Λ).PreservesEpimorphisms :=
  ⟨fun g _ => by
    have : ∀ c, Epi (((Phi f J Λ).map g).app c) := fun c =>
      (AddCommGrpCat.epi_iff_surjective _).2 (Phi_surj J Λ g c)
    exact NatTrans.epi_of_epi_app _⟩
instance : (Phi f J Λ).Additive := Functor.additive_of_preserves_binary_products _
instance : PreservesFiniteColimits (Phi f J Λ) := by
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (Phi f J Λ)
  exact Functor.preservesFiniteColimits_of_preservesHomology _
theorem exact : SheafFunctorStatements.Exact := fun _ _ _ => ⟨inferInstance, inferInstance⟩
end EtaleSheafToFunctor
end
end PerfectRingCohomology

end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
def cs {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} (M : ModuleCat.{0} Λ) (U : Y.Etale) (m : M) :
    ((EtaleCohomologyTheory.cst Λ Y).obj M).obj.obj (op U) :=
  (toSheafify Y.smallEtaleTopology ((Functor.const _).obj M)).app (op U) m
theorem cs_map {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} (M : ModuleCat.{0} Λ) {U V : Y.Etale} (h : V ⟶ U)
    (m : M) : ((EtaleCohomologyTheory.cst Λ Y).obj M).obj.map h.op (cs M U m) = cs M V m := by
  have := (toSheafify Y.smallEtaleTopology ((Functor.const _).obj M)).naturality h.op
  have e := congrArg (fun φ => φ m) (congrArg ConcreteCategory.hom this)
  exact e.symm

variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀) (Λ : Type) [CommRing Λ]

theorem pHom_app {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U) :
    (pHom J a).hom.app U s = ULift.up (yHom J a ≫ s.down) := rfl
set_option backward.isDefEq.respectTransparency false in
theorem cls_map (F : EtaleCohomologyTheory.Sh Λ (GeometricFibre₂ f φ₀)) {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') (U : (GeometricFibre₂ f φ₀).Etale)
    (s : (fb J c).obj U) (z : ToType ((toAb Λ).obj (F.obj.obj (op U)))) :
    ((Phi f J Λ).obj F).map a (cls J Λ F U s z) = cls J Λ F U ((pHom J a).hom.app U s) z := by
  change ((pnt J c).toPresheafFiber U s _ ≫ (pHom J a).presheafFiber.app (F.obj ⋙ toAb Λ)) z = _
  simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  rfl
theorem cls_res (F : EtaleCohomologyTheory.Sh Λ (GeometricFibre₂ f φ₀)) {c : TestObjectOverScheme ι f} {U V : (GeometricFibre₂ f φ₀).Etale} (h : V ⟶ U)
    (s : (fb J c).obj V) (z : F.obj.obj (op U)) :
    cls J Λ F V s (ULift.up (F.obj.map h.op z)) = cls J Λ F U ((fb J c).map h s) (ULift.up z) :=
  GrothendieckTopology.Point.toPresheafFiber_w_apply (pnt J c) h s (F.obj ⋙ toAb Λ) (ULift.up z)

def sTop (c : TestObjectOverScheme ι f) : (fb J c).obj (EtaleCohomologyTheory.top (GeometricFibre₂ f φ₀)) :=
  ULift.up (Over.homMk (y J c) (Category.comp_id _))
theorem sTop_uniq (c : TestObjectOverScheme ι f) (s : (fb J c).obj (EtaleCohomologyTheory.top (GeometricFibre₂ f φ₀))) : s = sTop J c := by
  apply ULift.ext
  apply Over.OverMorphism.ext
  change s.down.left = y J c
  exact (Category.comp_id _).symm.trans (Over.w s.down)
def uE (c : TestObjectOverScheme ι f) : ToType (((Phi f J Λ).obj (EtaleCohomologyTheory.one Λ (GeometricFibre₂ f φ₀))).obj c) :=
  cls J Λ (EtaleCohomologyTheory.one Λ _) (EtaleCohomologyTheory.top _) (sTop J c) (ULift.up (cs (ModuleCat.of Λ Λ) (EtaleCohomologyTheory.top _) 1))
set_option backward.isDefEq.respectTransparency false in
theorem uE_eq_cls (c : TestObjectOverScheme ι f) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U) :
    uE J Λ c = cls J Λ (EtaleCohomologyTheory.one Λ _) U s (ULift.up (cs (ModuleCat.of Λ Λ) U 1)) := by
  rw [← cs_map (ModuleCat.of Λ Λ) ((EtaleCohomologyTheory.topTerm _).from U), cls_res, sTop_uniq J c ((fb J c).map _ s)]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem phi_map_unitSection {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') : ((Phi f J Λ).obj (EtaleCohomologyTheory.one Λ _)).map a (uE J Λ c) = uE J Λ c' := by
  refine (cls_map J Λ (EtaleCohomologyTheory.one Λ _) a (EtaleCohomologyTheory.top _) (sTop J c) _).trans ?_
  rw [sTop_uniq J c' ((pHom J a).hom.app _ _)]; rfl
set_option backward.isDefEq.respectTransparency false in
def u : ZZ (TestObjectOverScheme ι f) ⟶ (Phi f J Λ).obj (EtaleCohomologyTheory.one Λ (GeometricFibre₂ f φ₀)) where
  app c := AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun _ => uE J Λ c))
  naturality c c' a := by
    ext x
    induction x using FreeAbelianGroup.induction_on with
    | zero => simp
    | of t =>
      change FreeAbelianGroup.lift _ (FreeAbelianGroup.map _ (FreeAbelianGroup.of t)) =
        ((Phi f J Λ).obj _).map a (FreeAbelianGroup.lift _ (FreeAbelianGroup.of t))
      rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        phi_map_unitSection]
    | neg t h => simp only [map_neg, h]
    | add s t hs ht => simp only [map_add, hs, ht]
set_option backward.isDefEq.respectTransparency false in
theorem u_of (c : TestObjectOverScheme ι f) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U) :
    (u J Λ).app c (FreeAbelianGroup.of (ULift.up PUnit.unit)) =
      cls J Λ (EtaleCohomologyTheory.one Λ _) U s (ULift.up (cs (ModuleCat.of Λ Λ) U 1)) := by
  exact (FreeAbelianGroup.lift_apply_of _ _).trans (uE_eq_cls J Λ c U s)
end EtaleSheafToFunctor
end
end PerfectRingCohomology

end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
section LC
variable {Y : Scheme.{0}}

def cm {V U : Y.Etale} (g : V ⟶ U) : C(V.left, U.left) := ⟨g.left, g.left.continuous⟩

theorem exists_etale_point_lift_of_eq {U V W : Y.Etale} (g : V ⟶ U) (h : W ⟶ U) (v : V.left) (w : W.left)
    (hvw : g.left v = h.left w) : ∃ (Z : Y.Etale) (a : Z ⟶ V) (b : Z ⟶ W) (z : Z.left),
      a ≫ g = b ≫ h ∧ a.left z = v ∧ b.left z = w := by
  have : Etale h.left := etL h
  have : Etale (pullback.fst g.left h.left ≫ EtaleCohomologyTheory.eh V) := inferInstance
  have e : pullback.snd g.left h.left ≫ EtaleCohomologyTheory.eh W = pullback.fst g.left h.left ≫ EtaleCohomologyTheory.eh V := by
    rw [← EtaleCohomologyTheory.e_w h, ← EtaleCohomologyTheory.e_w g, ← Category.assoc, ← Category.assoc, pullback.condition]
  obtain ⟨z, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback v w hvw
  refine ⟨Scheme.Etale.mk (pullback.fst g.left h.left ≫ EtaleCohomologyTheory.eh V), EtaleCohomologyTheory.etaleHomMk (pullback.fst _ _) rfl,
    EtaleCohomologyTheory.etaleHomMk (pullback.snd _ _) e, z, EtaleCohomologyTheory.e_ext pullback.condition, h1, h2⟩

variable {M : Type}
theorem lc_ext {U : Y.Etale} {S : Sieve U} (hS : S ∈ Y.smallEtaleTopology U) (ψ₁ ψ₂ : LocallyConstant U.left M)
    (h : ∀ ⦃V : Y.Etale⦄ (g : V ⟶ U), S g → ψ₁.comap (cm g) = ψ₂.comap (cm g)) : ψ₁ = ψ₂ := by
  ext u
  obtain ⟨V, g, hg, v, rfl⟩ := cov_pts hS u
  exact congrArg (fun ψ : LocallyConstant V.left M => ψ v) (h g hg)

theorem lc_glue {U : Y.Etale} {S : Sieve U} (hS : S ∈ Y.smallEtaleTopology U)
    (φ : ∀ ⦃V : Y.Etale⦄ (g : V ⟶ U), S g → LocallyConstant V.left M)
    (hφ : ∀ ⦃V W : Y.Etale⦄ (g : V ⟶ U) (h : W ⟶ U) (hg : S g) (hh : S h) (Z : Y.Etale) (a : Z ⟶ V)
      (b : Z ⟶ W), a ≫ g = b ≫ h → (φ g hg).comap (cm a) = (φ h hh).comap (cm b)) :
    ∃ ψ : LocallyConstant U.left M, ∀ ⦃V : Y.Etale⦄ (g : V ⟶ U) (hg : S g), ψ.comap (cm g) = φ g hg := by
  have key : ∀ ⦃V W : Y.Etale⦄ (g : V ⟶ U) (h : W ⟶ U) (hg : S g) (hh : S h) v w,
      g.left v = h.left w → φ g hg v = φ h hh w := by
    intro V W g h hg hh v w hvw
    obtain ⟨Z, a, b, z, hab, ha, hb⟩ := exists_etale_point_lift_of_eq g h v w hvw
    have := congrArg (fun ψ : LocallyConstant Z.left M => ψ z) (hφ g h hg hh Z a b hab)
    simp only [LocallyConstant.coe_comap, Function.comp_apply] at this
    rw [← ha, ← hb]; exact this
  choose V g hg hv using fun u => cov_pts hS u
  choose v hv' using hv
  let ψf : U.left → M := fun u => φ (g u) (hg u) (v u)
  have hψ : ∀ ⦃V' : Y.Etale⦄ (g' : V' ⟶ U) (hg' : S g') x, ψf (g'.left x) = φ g' hg' x :=
    fun V' g' hg' x => key _ _ _ _ _ _ (hv' _)
  have lc : IsLocallyConstant ψf := by
    rw [IsLocallyConstant.iff_exists_open]
    intro u
    have : Etale (g u).left := etL (g u)
    refine ⟨(g u).left '' ((φ (g u) (hg u)) ⁻¹' {ψf u}),
      (g u).left.isOpenMap _ ((φ (g u) (hg u)).isLocallyConstant.isOpen_fiber _),
      ⟨v u, rfl, hv' u⟩, ?_⟩
    rintro u' ⟨x, hx, rfl⟩
    rw [hψ]; exact hx
  exact ⟨⟨ψf, lc⟩, fun V' g' hg' => LocallyConstant.ext fun x => hψ g' hg' x⟩
end LC

section LCS
variable {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} (M : ModuleCat.{0} Λ)
def LocallyConstantFunctionPresheaf : Y.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ where
  obj U := ModuleCat.of Λ (LocallyConstant U.unop.left M)
  map h := ModuleCat.ofHom (LocallyConstant.comapₗ Λ (cm h.unop))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

theorem locallyConstantFunctionPresheaf_sheaf : Presheaf.IsSheaf Y.smallEtaleTopology (LocallyConstantFunctionPresheaf (Y := Y) M) := by
  intro E U S hS x hx
  have hc : ∀ e : E, ∀ ⦃V W : Y.Etale⦄ (g : V ⟶ U) (h : W ⟶ U) (hg : S g) (hh : S h)
      (Z : Y.Etale) (a : Z ⟶ V) (b : Z ⟶ W), a ≫ g = b ≫ h →
      ((x g hg : E ⟶ (LocallyConstantFunctionPresheaf M).obj (op V)).hom e : LocallyConstant V.left M).comap (cm a) =
        ((x h hh : E ⟶ (LocallyConstantFunctionPresheaf M).obj (op W)).hom e : LocallyConstant W.left M).comap (cm b) :=
    fun e V W g h hg hh Z a b w => congrArg (fun t : E ⟶ (LocallyConstantFunctionPresheaf M).obj (op Z) => t.hom e) (hx a b hg hh w)
  choose t ht using fun e => lc_glue hS (fun V g hg => ((x g hg : E ⟶ (LocallyConstantFunctionPresheaf M).obj (op V)).hom e : LocallyConstant V.left M)) (hc e)
  let T : E ⟶ (LocallyConstantFunctionPresheaf M).obj (op U) := ModuleCat.ofHom
    { toFun := t
      map_add' := fun e₁ e₂ => lc_ext hS _ _ fun V g hg => by
        change (t (e₁ + e₂)).comap (cm g) = (t e₁ + t e₂).comap (cm g)
        rw [show (t e₁ + t e₂).comap (cm g) = (t e₁).comap (cm g) + (t e₂).comap (cm g) from
          map_add (LocallyConstant.comapₗ Λ (cm g)) _ _, ht _ g hg, ht _ g hg, ht _ g hg, map_add]
        rfl
      map_smul' := fun r e => lc_ext hS _ _ fun V g hg => by
        change (t (r • e)).comap (cm g) = (r • t e).comap (cm g)
        rw [show (r • t e).comap (cm g) = r • (t e).comap (cm g) from
          map_smul (LocallyConstant.comapₗ Λ (cm g)) r _, ht _ g hg, ht _ g hg, map_smul]; rfl }
  refine ⟨T, fun V g hg => ?_, fun T' hT' => ?_⟩
  · change T ≫ (LocallyConstantFunctionPresheaf M).map g.op = x g hg
    exact ModuleCat.hom_ext (LinearMap.ext fun e => ht e g hg)
  · change (T' : E ⟶ (LocallyConstantFunctionPresheaf M).obj (op U)) = T
    refine ModuleCat.hom_ext (LinearMap.ext fun e => lc_ext hS _ _ fun V g hg => ?_)
    change ((T' ≫ (LocallyConstantFunctionPresheaf M).map g.op).hom e : LocallyConstant V.left M) = _
    exact (congrArg (fun t : E ⟶ (LocallyConstantFunctionPresheaf M).obj (op V) => t.hom e) (hT' g hg)).trans (ht e g hg).symm

def LocallyConstantFunctionSheaf : Sheaf Y.smallEtaleTopology (ModuleCat.{0} Λ) := ⟨LocallyConstantFunctionPresheaf M, locallyConstantFunctionPresheaf_sheaf M⟩
end LCS
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge EtaleCohomologyTheory

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
namespace EtalePullbackFunctoriality
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] {ι : R₀ →+* PadicComplexIntegers₃ p}
  {ι₁ : R₁ →+* PadicComplexIntegers₃ p} {X X₁ : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {f₁ : X₁ ⟶ UnitarySimilitudeShimura.Sp R₁} {Ω Ω₁ : Type}
  [CommRing Ω] [CommRing Ω₁] {φ₀ : R₀ →+* Ω} {φ₁ : R₁ →+* Ω₁}

section
variable (Λ : Type) [CommRing Λ] {Y Y₁ : Scheme.{0}} {a' : Y₁ ⟶ Y}
abbrev un (F : Sh Λ Y) (U : Y.Etale) :
    F.obj.obj (op U) ⟶ ((pb Λ a').obj F).obj.obj (op ((bcE a').obj U)) :=
  ((etalePullbackPushAdj Λ a').unit.app F).hom.app (op U)
theorem pullbackUnit_naturality (F : Sh Λ Y) {U V : Y.Etale} (h : U ⟶ V) :
    F.obj.map h.op ≫ un Λ F U = un Λ F V ≫ ((pb Λ a').obj F).obj.map ((bcE a').map h).op :=
  ((etalePullbackPushAdj Λ a').unit.app F).hom.naturality h.op
end
structure EtalePullbackDatum (J : Emb ι φ₀) (J₁ : Emb ι₁ φ₁) (G : TestObjectOverScheme ι₁ f₁ ⥤ TestObjectOverScheme ι f) (a' : GeometricFibre₂ f₁ φ₁ ⟶ GeometricFibre₂ f φ₀) where
  B : ∀ c, UnitarySimilitudeShimura.Sp (TestRingInvertP c.1) ⟶ UnitarySimilitudeShimura.Sp (TestRingInvertP (G.obj c).1)
  iso : ∀ c, IsIso (B c)
  y : ∀ c, B c ≫ EtaleSheafToFunctor.y J (G.obj c) = EtaleSheafToFunctor.y J₁ c ≫ a'
  nat : ∀ {c c'} (a : c ⟶ c'), B c' ≫ UnitarySimilitudeShimura.spectrumMap₂ (gP (G.map a).1) = UnitarySimilitudeShimura.spectrumMap₂ (gP a.1) ≫ B c

variable {J : Emb ι φ₀} {J₁ : Emb ι₁ φ₁} {G : TestObjectOverScheme ι₁ f₁ ⥤ TestObjectOverScheme ι f} {a' : GeometricFibre₂ f₁ φ₁ ⟶ GeometricFibre₂ f φ₀}
  (D : EtalePullbackDatum J J₁ G a') (Λ : Type) [CommRing Λ]

theorem s_w {c : TestObjectOverScheme ι f} {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J c).obj U) : s.down.left ≫ eh U = EtaleSheafToFunctor.y J c :=
  Over.w s.down
def lf (c : TestObjectOverScheme ι₁ f₁) {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J (G.obj c)).obj U) :
    (fb J₁ c).obj ((bcE a').obj U) :=
  ULift.up (Over.homMk (pullback.lift (D.B c ≫ s.down.left) (EtaleSheafToFunctor.y J₁ c)
    ((Category.assoc _ _ _).trans (by rw [s_w, D.y])))
    (pullback.lift_snd _ _ _))
theorem lf_left_comp_baseChangeFst (c : TestObjectOverScheme ι₁ f₁) {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J (G.obj c)).obj U) :
    (lf D c s).down.left ≫ etaleBaseChangeFst a' U = D.B c ≫ s.down.left := pullback.lift_fst _ _ _
theorem fibreFunctor_ext {c : TestObjectOverScheme ι f} {U : (GeometricFibre₂ f φ₀).Etale} {s t : (fb J c).obj U} (h : s.down.left = t.down.left) :
    s = t := ULift.ext _ _ (Over.OverMorphism.ext h)
theorem fb_baseChange_ext {c : TestObjectOverScheme ι₁ f₁} {U : (GeometricFibre₂ f φ₀).Etale} {s t : (fb J₁ c).obj ((bcE a').obj U)}
    (h : s.down.left ≫ etaleBaseChangeFst a' U = t.down.left ≫ etaleBaseChangeFst a' U) : s = t := by
  apply fibreFunctor_ext
  apply pullback.hom_ext h
  exact (s_w s).trans (s_w t).symm
theorem fb_map_down_left {c : TestObjectOverScheme ι f} {U V : (GeometricFibre₂ f φ₀).Etale} (h : U ⟶ V) (s : (fb J c).obj U) :
    ((fb J c).map h s).down.left = s.down.left ≫ h.left := rfl
theorem fibreFunctor_map_lift (c : TestObjectOverScheme ι₁ f₁) {U V : (GeometricFibre₂ f φ₀).Etale} (h : U ⟶ V) (s : (fb J (G.obj c)).obj U) :
    (fb J₁ c).map ((bcE a').map h) (lf D c s) = lf D c ((fb J (G.obj c)).map h s) := by
  apply fb_baseChange_ext
  rw [fb_map_down_left, Category.assoc, etaleBaseChange_map_fst, ← Category.assoc, lf_left_comp_baseChangeFst, lf_left_comp_baseChangeFst, fb_map_down_left, Category.assoc]
theorem pHom_app_lf {c c' : TestObjectOverScheme ι₁ f₁} (a : c ⟶ c') {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J (G.obj c)).obj U) :
    (pHom J₁ a).hom.app _ (lf D c s) = lf D c' ((pHom J (G.map a)).hom.app U s) := by
  apply fb_baseChange_ext
  rw [lf_left_comp_baseChangeFst, pHom_app, pHom_app]
  change (UnitarySimilitudeShimura.spectrumMap₂ (gP a.1) ≫ (lf D c s).down.left) ≫ _ = _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (gP (G.map a).1) ≫ s.down.left
  rw [Category.assoc, lf_left_comp_baseChangeFst, ← Category.assoc, ← Category.assoc, D.nat]
def phiPullbackComponent (F : Sh Λ (GeometricFibre₂ f φ₀)) (c : TestObjectOverScheme ι₁ f₁) :
    ((Phi f J Λ).obj F).obj (G.obj c) ⟶ ((Phi f₁ J₁ Λ).obj ((pb Λ a').obj F)).obj c :=
  (pnt J (G.obj c)).presheafFiberDesc (P := F.obj ⋙ toAb Λ)
    (fun U s => (toAb Λ).map (un Λ F U) ≫ cls J₁ Λ ((pb Λ a').obj F) ((bcE a').obj U) (lf D c s))
    (fun U V h s => by
      apply AddCommGrpCat.ext
      intro z
      have e := congrArg (fun t => t z.down) (congrArg ConcreteCategory.hom (pullbackUnit_naturality Λ (a' := a') F h))
      change cls J₁ Λ _ _ (lf D c s) (ULift.up (un Λ F U (F.obj.map h.op z.down))) =
        cls J₁ Λ _ _ (lf D c ((fb J _).map h s)) (ULift.up (un Λ F V z.down))
      rw [show un Λ F U (F.obj.map h.op z.down) = _ from e]
      refine (cls_res J₁ Λ ((pb Λ a').obj F) ((bcE a').map h) (lf D c s) (un Λ F V z.down)).trans ?_
      rw [fibreFunctor_map_lift])
theorem phiPullbackComponent_class (F : Sh Λ (GeometricFibre₂ f φ₀)) (c : TestObjectOverScheme ι₁ f₁) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J (G.obj c)).obj U)
    (z : ToType ((toAb Λ).obj (F.obj.obj (op U)))) :
    phiPullbackComponent D Λ F c (cls J Λ F U s z) =
      cls J₁ Λ ((pb Λ a').obj F) ((bcE a').obj U) (lf D c s) (ULift.up (un Λ F U z.down)) :=
  ConcreteCategory.congr_hom ((pnt J (G.obj c)).toPresheafFiber_presheafFiberDesc (P := F.obj ⋙ toAb Λ) _ _ U s) z
theorem cls_surj (F : Sh Λ (GeometricFibre₂ f φ₀)) {c : TestObjectOverScheme ι f} (q : ToType (((Phi f J Λ).obj F).obj c)) :
    ∃ (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U) (z : F.obj.obj (op U)), cls J Λ F U s (ULift.up z) = q := by
  obtain ⟨U, s, z, rfl⟩ := (pnt J c).toPresheafFiber_jointly_surjective q
  exact ⟨U, s, z.down, rfl⟩
theorem cls_nat {F F' : Sh Λ (GeometricFibre₂ f φ₀)} (g : F ⟶ F') {c : TestObjectOverScheme ι f} (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U)
    (z : F.obj.obj (op U)) : ((Phi f J Λ).map g).app c (cls J Λ F U s (ULift.up z)) =
      cls J Λ F' U s (ULift.up (g.hom.app (op U) z)) := by
  change (pnt J c).presheafFiber.map (Functor.whiskerRight g.hom (toAb Λ))
    ((pnt J c).toPresheafFiber U s (F.obj ⋙ toAb Λ) (ULift.up z)) = _
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_apply]
  rfl
def tau : Phi f J Λ ⋙ rs G ⟶ pb Λ a' ⋙ Phi f₁ J₁ Λ where
  app F :=
    { app := phiPullbackComponent D Λ F
      naturality := fun c c' a => by
        apply AddCommGrpCat.ext
        intro q
        obtain ⟨U, s, z, rfl⟩ := cls_surj Λ F q
        change phiPullbackComponent D Λ F c' (((Phi f J Λ).obj F).map (G.map a) (cls J Λ F U s (ULift.up z))) =
          ((Phi f₁ J₁ Λ).obj ((pb Λ a').obj F)).map a (phiPullbackComponent D Λ F c (cls J Λ F U s (ULift.up z)))
        rw [cls_map, phiPullbackComponent_class, phiPullbackComponent_class, cls_map, pHom_app_lf] }
  naturality F F' g := by
    ext c q
    obtain ⟨U, s, z, rfl⟩ := cls_surj Λ F q
    change phiPullbackComponent D Λ F' c (((Phi f J Λ).map g).app (G.obj c) (cls J Λ F U s (ULift.up z))) =
      ((Phi f₁ J₁ Λ).map ((pb Λ a').map g)).app c (phiPullbackComponent D Λ F c (cls J Λ F U s (ULift.up z)))
    rw [cls_nat, phiPullbackComponent_class, phiPullbackComponent_class, cls_nat]
    congr 2
    have e := congrArg (fun t => t.hom.app (op U)) ((etalePullbackPushAdj Λ a').unit.naturality g)
    exact congrArg (fun t => t z) (congrArg ConcreteCategory.hom e)
theorem tau_cls (F : Sh Λ (GeometricFibre₂ f φ₀)) (c : TestObjectOverScheme ι₁ f₁) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J (G.obj c)).obj U)
    (z : F.obj.obj (op U)) : ((tau D Λ).app F).app c (cls J Λ F U s (ULift.up z)) =
      cls J₁ Λ ((pb Λ a').obj F) ((bcE a').obj U) (lf D c s) (ULift.up (un Λ F U z)) :=
  phiPullbackComponent_class D Λ F c U s (ULift.up z)
end EtalePullbackFunctoriality
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge EtaleCohomologyTheory

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
namespace EtalePullbackFunctoriality
set_option backward.isDefEq.respectTransparency false
variable {Λ : Type} [CommRing Λ] {Y Y₁ : Scheme.{0}}

theorem cstAdj_unit (M : ModuleCat.{0} Λ) (m : M) : (cstAdj Λ Y).unit.app M m = cs M (top Y) m := rfl

theorem pullbackUnit_constSection_top (a' : Y₁ ⟶ Y) (M : ModuleCat.{0} Λ) (m : M) :
    ((constantSheafPullbackIso Λ a').hom.app M).hom.app (op ((bcE a').obj (top Y)))
      (((etalePullbackPushAdj Λ a').unit.app ((cst Λ Y).obj M)).hom.app (op (top Y)) (cs M (top Y) m)) =
      cs M ((bcE a').obj (top Y)) m := by
  have h := unit_conjugateEquiv (cstAdj Λ Y₁) ((cstAdj Λ Y).comp (etalePullbackPushAdj Λ a')) (constantSheafPullbackIso Λ a').hom M
  rw [show conjugateEquiv (cstAdj Λ Y₁) ((cstAdj Λ Y).comp (etalePullbackPushAdj Λ a')) (constantSheafPullbackIso Λ a').hom =
    (pushΓ Λ a').inv from congrArg Iso.hom ((conjugateIsoEquiv _ _).apply_symm_apply _),
    Adjunction.comp_unit_app] at h
  have e := congrArg (fun t => t m) (congrArg ConcreteCategory.hom h)
  change (pushΓ Λ a').inv.app _ ((cstAdj Λ Y₁).unit.app M m) =
    ((constantSheafPullbackIso Λ a').hom.app M).hom.app (op ((bcE a').obj (top Y)))
      (((etalePullbackPushAdj Λ a').unit.app ((cst Λ Y).obj M)).hom.app (op (top Y)) ((cstAdj Λ Y).unit.app M m)) at e
  rw [cstAdj_unit, cstAdj_unit] at e
  rw [← e]
  exact cs_map M (etaleBaseChangeTopIso a').hom m

theorem pullbackUnit_constSection (a' : Y₁ ⟶ Y) (M : ModuleCat.{0} Λ) (U : Y.Etale) (m : M) :
    ((constantSheafPullbackIso Λ a').hom.app M).hom.app (op ((bcE a').obj U)) (un Λ (a' := a') ((cst Λ Y).obj M) U (cs M U m)) =
      cs M ((bcE a').obj U) m := by
  have t := (topTerm Y).from U
  have h1 := congrArg (fun g => g (cs M (top Y) m)) (congrArg ConcreteCategory.hom
    (pullbackUnit_naturality Λ (a' := a') ((cst Λ Y).obj M) t))
  have h2 := congrArg (fun g => g (un Λ (a' := a') ((cst Λ Y).obj M) (top Y) (cs M (top Y) m)))
    (congrArg ConcreteCategory.hom (((constantSheafPullbackIso Λ a').hom.app M).hom.naturality ((bcE a').map t).op))
  change un Λ (a' := a') _ U (((cst Λ Y).obj M).obj.map t.op (cs M (top Y) m)) =
    ((pb Λ a').obj ((cst Λ Y).obj M)).obj.map ((bcE a').map t).op (un Λ _ (top Y) (cs M (top Y) m)) at h1
  change ((constantSheafPullbackIso Λ a').hom.app M).hom.app _ (((pb Λ a').obj ((cst Λ Y).obj M)).obj.map ((bcE a').map t).op
      (un Λ _ (top Y) (cs M (top Y) m))) = ((cst Λ Y₁).obj M).obj.map ((bcE a').map t).op
      (((constantSheafPullbackIso Λ a').hom.app M).hom.app _ (un Λ _ (top Y) (cs M (top Y) m))) at h2
  rw [cs_map, ] at h1
  rw [h1, h2]
  refine (congrArg _ (pullbackUnit_constSection_top a' M m)).trans (cs_map M _ m)
end EtalePullbackFunctoriality
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
