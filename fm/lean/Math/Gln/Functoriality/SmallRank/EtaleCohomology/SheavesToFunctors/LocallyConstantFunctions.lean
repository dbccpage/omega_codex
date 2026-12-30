import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.FiniteColimits
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.EtaleCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.Statement
section

open CategoryTheory AlgebraicGeometry PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
def SheafFunctorStatements.LCb : Prop := ∀ {p : ℕ} [Fact p.Prime] (c : PerfectTestObject p) (M : Type),
  Function.Bijective (LocallyConstant.comap
    (⟨PrimeSpectrum.comap (algebraMap c.A (TestRingInvertP c)), PrimeSpectrum.continuous_comap _⟩ :
      C(PrimeSpectrum (TestRingInvertP c), PrimeSpectrum c.A)) : LocallyConstant (PrimeSpectrum c.A) M →
        LocallyConstant (PrimeSpectrum (TestRingInvertP c)) M)
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
section

open PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace ClopenLifting
variable {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)

theorem clopen_lift (h : ∀ e : S, IsIdempotentElem e → ∃! ε, IsIdempotentElem ε ∧ g ε = e)
    (C : Set (PrimeSpectrum S)) (hC : IsClopen C) :
    ∃ D : Set (PrimeSpectrum R), IsClopen D ∧ PrimeSpectrum.comap g ⁻¹' D = C := by
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hC
  obtain ⟨ε, ⟨hε, rfl⟩, -⟩ := h e he
  exact ⟨_, PrimeSpectrum.isClopen_iff.2 ⟨ε, hε, rfl⟩, by
    rw [← PrimeSpectrum.comap_basicOpen]; rfl⟩

theorem clopen_empty (h : ∀ e : S, IsIdempotentElem e → ∃! ε, IsIdempotentElem ε ∧ g ε = e)
    (D : Set (PrimeSpectrum R)) (hD : IsClopen D) (h0 : PrimeSpectrum.comap g ⁻¹' D = ∅) : D = ∅ := by
  obtain ⟨ε, hε, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hD
  have h1 : PrimeSpectrum.basicOpen (g ε) = ⊥ := by
    ext1
    rw [← PrimeSpectrum.comap_basicOpen]
    exact h0
  have hn : IsNilpotent (g ε) := PrimeSpectrum.basicOpen_eq_bot_iff _ |>.1 h1
  have hi : IsIdempotentElem (g ε) := hε.map g
  obtain ⟨n, hn⟩ := hn
  have hz : g ε = 0 := by
    rcases n with _ | n
    · have : (1 : S) = 0 := by simpa using hn
      exact (mul_one (g ε)).symm.trans (by rw [this, mul_zero])
    · rwa [hi.pow_succ_eq] at hn
  have he : ε = 0 := (h 0 IsIdempotentElem.zero).unique ⟨hε, hz⟩ ⟨IsIdempotentElem.zero, map_zero g⟩
  subst he
  simp

theorem lc_bij (h : ∀ e : S, IsIdempotentElem e → ∃! ε, IsIdempotentElem ε ∧ g ε = e) (M : Type*) :
    Function.Bijective (LocallyConstant.comap
      (⟨PrimeSpectrum.comap g, PrimeSpectrum.continuous_comap _⟩ :
        C(PrimeSpectrum S, PrimeSpectrum R)) : LocallyConstant (PrimeSpectrum R) M →
          LocallyConstant (PrimeSpectrum S) M) := by
  constructor
  · intro f₁ f₂ e
    ext q
    by_contra hne
    have hcl : IsClopen ((f₁ ⁻¹' {f₁ q}) ∩ (f₂ ⁻¹' {f₁ q})ᶜ) :=
      (f₁.isLocallyConstant.isClopen_fiber _).inter (f₂.isLocallyConstant.isClopen_fiber _).compl
    have := clopen_empty g h _ hcl (by
      ext x
      have hx : f₁ (PrimeSpectrum.comap g x) = f₂ (PrimeSpectrum.comap g x) :=
        DFunLike.congr_fun e x
      simp [hx])
    have hq : q ∈ (f₁ ⁻¹' {f₁ q}) ∩ (f₂ ⁻¹' {f₁ q})ᶜ := ⟨rfl, fun h2 => hne h2.symm⟩
    rw [this] at hq
    exact hq
  · intro k
    choose D hD hk using fun m : M => clopen_lift g h (k ⁻¹' {m}) (k.isLocallyConstant.isClopen_fiber m)
    have hdis : ∀ m m', m ≠ m' → D m ∩ D m' = ∅ := fun m m' hm =>
      clopen_empty g h _ ((hD m).inter (hD m')) (by
        rw [Set.preimage_inter, hk, hk]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        exact fun h1 h2 => hm (h1.symm.trans h2))
    have hF : (Set.range k).Finite := k.range_finite
    have hcov : ∀ q, ∃ m, q ∈ D m := by
      have hU : IsClopen (⋃ m ∈ Set.range k, D m) := hF.isClopen_biUnion fun m _ => hD m
      have hE := clopen_empty g h _ hU.compl (by
        ext x
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
        refine Set.mem_biUnion (Set.mem_range_self x) ?_
        have : x ∈ PrimeSpectrum.comap g ⁻¹' D (k x) := by rw [hk]; rfl
        exact this)
      intro q
      have hq : q ∈ ⋃ m ∈ Set.range k, D m := by
        by_contra hq
        have : q ∈ (⋃ m ∈ Set.range k, D m)ᶜ := hq
        rw [hE] at this
        exact this
      obtain ⟨m, -, hm⟩ := Set.mem_iUnion₂.1 hq
      exact ⟨m, hm⟩
    choose f hf using hcov
    have huniq : ∀ q m, q ∈ D m → f q = m := fun q m hm => by
      by_contra hne
      have : q ∈ D (f q) ∩ D m := ⟨hf q, hm⟩
      rw [hdis _ _ hne] at this
      exact this
    refine ⟨⟨f, (IsLocallyConstant.iff_exists_open f).2 fun q =>
      ⟨D (f q), (hD _).isOpen, hf q, fun q' hq' => huniq q' _ hq'⟩⟩, ?_⟩
    ext x
    have : x ∈ PrimeSpectrum.comap g ⁻¹' D (f (PrimeSpectrum.comap g x)) := hf _
    rw [hk] at this
    exact this.symm

end ClopenLifting

theorem EtaleSheafToFunctor.LCb : EtaleSheafToFunctor.SheafFunctorStatements.LCb := fun {_} _ c M =>
  ClopenLifting.lc_bij (algebraMap c.A (EtaleSheafToFunctor.TestRingInvertP c)) (c.genA.loc (EtaleSheafToFunctor.TestRingInvertP c)).2.2.2 M

end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
section
variable {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} (M : ModuleCat.{0} Λ)
def ηc : (Functor.const Y.Etaleᵒᵖ).obj M ⟶ LocallyConstantFunctionPresheaf M where
  app U := ModuleCat.ofHom (LocallyConstant.constₗ Λ)
  naturality _ _ _ := by ext; rfl
def Ψ : (EtaleCohomologyTheory.cst Λ Y).obj M ⟶ LocallyConstantFunctionSheaf M :=
  (fullyFaithfulSheafToPresheaf _ _).preimage (sheafifyLift _ (ηc M) (locallyConstantFunctionPresheaf_sheaf M))
theorem Ψ_hom : (sheafToPresheaf _ _).map (Ψ (Y := Y) M) = sheafifyLift _ (ηc M) (locallyConstantFunctionPresheaf_sheaf M) :=
  (fullyFaithfulSheafToPresheaf _ _).map_preimage _
theorem Ψ_cs (U : Y.Etale) (m : M) :
    ((sheafToPresheaf _ _).map (Ψ M)).app (op U) (cs M U m) = LocallyConstant.const _ m := by
  rw [Ψ_hom]
  change (toSheafify _ _ ≫ sheafifyLift _ (ηc M) (locallyConstantFunctionPresheaf_sheaf M)).app (op U) m = _
  rw [toSheafify_sheafifyLift]; rfl
end

variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀) {Λ : Type} [CommRing Λ]
  (M : ModuleCat.{0} Λ)

set_option backward.isDefEq.respectTransparency false in
theorem cls_nat {F G : EtaleCohomologyTheory.Sh Λ (GeometricFibre₂ f φ₀)} (g : F ⟶ G) (c : TestObjectOverScheme ι f) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U)
    (z : ToType ((toAb Λ).obj (F.obj.obj (op U)))) :
    ((Phi f J Λ).map g).app c (cls J Λ F U s z) =
      cls J Λ G U s ((Functor.whiskerRight g.hom (toAb Λ)).app (op U) z) :=
  GrothendieckTopology.Point.toPresheafFiber_naturality_apply (pnt J c) (Functor.whiskerRight g.hom (toAb Λ)) U s z
def ev (c : TestObjectOverScheme ι f) : ((Phi f J Λ).obj (LocallyConstantFunctionSheaf M)).obj c ⟶
    AddCommGrpCat.of (ULift.{1} (LocallyConstant (UnitarySimilitudeShimura.Sp (TestRingInvertP c.1)) M)) :=
  (pnt J c).presheafFiberDesc (P := LocallyConstantFunctionPresheaf M ⋙ toAb Λ)
    (fun U s => AddCommGrpCat.ofHom
      { toFun := fun z => ULift.up ((z.down : LocallyConstant U.left M).comap ⟨s.down.left, s.down.left.continuous⟩)
        map_zero' := rfl
        map_add' := fun _ _ => rfl })
    (fun U V h s => by ext z; rfl)
set_option backward.isDefEq.respectTransparency false in
theorem ev_cls (c : TestObjectOverScheme ι f) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U) (ψ : LocallyConstant U.left M) :
    ev J M c (cls J Λ (LocallyConstantFunctionSheaf M) U s (ULift.up ψ)) = ULift.up (ψ.comap ⟨s.down.left, s.down.left.continuous⟩) := by
  change ((pnt J c).toPresheafFiber U s _ ≫ ev J M c) _ = _
  simp only [ev, GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  rfl
def wP (c : TestObjectOverScheme ι f) : ((Phi f J Λ).obj ((EtaleCohomologyTheory.cst Λ _).obj M)).obj c ⟶
    AddCommGrpCat.of (ULift.{1} (LocallyConstant (UnitarySimilitudeShimura.Sp (TestRingInvertP c.1)) M)) :=
  ((Phi f J Λ).map (Ψ M)).app c ≫ ev J M c
set_option backward.isDefEq.respectTransparency false in
theorem toLocallyConstant_class (c : TestObjectOverScheme ι f) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U) (t : ((EtaleCohomologyTheory.cst Λ _).obj M).obj.obj (op U)) :
    wP J M c (cls J Λ _ U s (ULift.up t)) =
      ULift.up ((((sheafToPresheaf _ _).map (Ψ M)).app (op U) t : LocallyConstant U.left M).comap
        ⟨s.down.left, s.down.left.continuous⟩) := by
  change ev J M c (((Phi f J Λ).map (Ψ M)).app c (cls J Λ _ U s (ULift.up t))) = _
  rw [cls_nat]
  exact ev_cls J M c U s _
theorem toLocallyConstant_constSection (c : TestObjectOverScheme ι f) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U) (m : M) :
    wP J M c (cls J Λ _ U s (ULift.up (cs M U m))) = ULift.up (LocallyConstant.const _ m) := by
  rw [toLocallyConstant_class, Ψ_cs]; rfl
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀) {Λ : Type} [CommRing Λ]
  (M : ModuleCat.{0} Λ)

def asLocallyConstant {Y : Scheme.{0}} {U : Y.Etale}
    (x : ((sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)).obj (LocallyConstantFunctionSheaf M)).obj (op U)) :
    LocallyConstant U.left M := x
theorem loc_zero {Y : Scheme.{0}} {U V : Y.Etale} (t : ((EtaleCohomologyTheory.cst Λ Y).obj M).obj.obj (op U)) (g : V ⟶ U)
    (hg : Presheaf.imageSieve (toSheafify Y.smallEtaleTopology ((Functor.const _).obj M)) t g)
    (v : V.left) (h0 : asLocallyConstant M (((sheafToPresheaf _ _).map (Ψ M)).app (op U) t) (g.left v) = 0) :
    ((EtaleCohomologyTheory.cst Λ Y).obj M).obj.map g.op t = 0 := by
  obtain ⟨m, hm⟩ := hg
  have e1 := congrArg (fun x => asLocallyConstant M (((sheafToPresheaf _ _).map (Ψ M)).app (op V) x) v) hm
  have e2 := congrArg (fun φ => asLocallyConstant M (φ t) v)
    (congrArg ConcreteCategory.hom (((sheafToPresheaf _ _).map (Ψ M)).naturality g.op))
  change asLocallyConstant M (((sheafToPresheaf _ _).map (Ψ M)).app (op V) (cs M V m)) v = _ at e1
  rw [Ψ_cs] at e1
  simp only [ConcreteCategory.comp_apply] at e2
  have hm0 : m = 0 := e1.trans (e2.trans h0)
  have h3 : ((EtaleCohomologyTheory.cst Λ Y).obj M).obj.map g.op t =
      (toSheafify Y.smallEtaleTopology ((Functor.const _).obj M)).app (op V) m := hm.symm
  rw [h3, hm0]
  exact map_zero _

set_option backward.isDefEq.respectTransparency false in
theorem toLocallyConstant_injective (c : TestObjectOverScheme ι f) : Function.Injective (wP J M c) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨U, s, z, rfl⟩ := (pnt J c).toPresheafFiber_jointly_surjective q
  let ψ : LocallyConstant U.left M := ((sheafToPresheaf _ _).map (Ψ M)).app (op U) z.down
  have hψ : ∀ q', ψ (s.down.left q') = 0 := fun q' => by
    have := toLocallyConstant_class J M c U s z.down
    have h2 : wP J M c (cls J Λ _ U s (ULift.up z.down)) = 0 := hq
    rw [this] at h2
    exact congrArg (fun φ : ULift (LocallyConstant (UnitarySimilitudeShimura.Sp (TestRingInvertP c.1)) M) => φ.down q') h2
  have him := Presheaf.imageSieve_mem (GeometricFibre₂ f φ₀).smallEtaleTopology
    (toSheafify (GeometricFibre₂ f φ₀).smallEtaleTopology ((Functor.const _).obj M)) z.down
  choose V g hg hv using cov_pts him
  obtain ⟨W, π, s', n, k, ιj, h1, h2, hcov, hm, hd⟩ := exists_lift_disjoint_union_of_family J c s (fun i : {u : U.left // ψ u = 0} => V i.1)
    (fun i => g i.1) (fun q' => by
      obtain ⟨v, hv'⟩ := hv (s.down.left q')
      exact ⟨⟨_, hψ q'⟩, v, hv'⟩)
  have e0 : ((EtaleCohomologyTheory.cst Λ _).obj M).obj.map π.op z.down = 0 := by
    refine sec_ext _ ιj hcov _ _ (fun j => ?_)
    rw [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, h2]
    obtain ⟨v, hv'⟩ := hv (k j).1
    refine loc_zero M z.down (g (k j).1) (hg _) v ?_
    rw [hv']; exact (k j).2
  have h3 := cls_res J Λ _ π s' z.down
  change cls J Λ _ U s (ULift.up z.down) = 0
  rw [← h1, ← h3, e0]
  exact map_zero _
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀) {Λ : Type} [CommRing Λ]
  (M : ModuleCat.{0} Λ)

def fibCover {S : Scheme.{0}} (φ : LocallyConstant S M) : S.OpenCover :=
  Scheme.Cover.mkOfCovers (Set.range φ) (fun i => (⟨φ ⁻¹' {i.1}, φ.isLocallyConstant.isOpen_fiber _⟩ : S.Opens))
    (fun i => Scheme.Opens.ι _) (fun q => by
      refine ⟨⟨φ q, q, rfl⟩, ?_⟩
      have : q ∈ Set.range (Scheme.Opens.ι (⟨φ ⁻¹' {φ q}, φ.isLocallyConstant.isOpen_fiber _⟩ : S.Opens)) := by
        rw [Scheme.Opens.range_ι]; exact rfl
      exact this)
theorem fibCover_val {S : Scheme.{0}} (φ : LocallyConstant S M) (i : Set.range φ) (y : (fibCover M φ).X i) :
    φ ((fibCover M φ).f i y) = i.1 := by
  have : (fibCover M φ).f i y ∈ Set.range ((fibCover M φ).f i) := ⟨y, rfl⟩
  change _ ∈ Set.range (Scheme.Opens.ι _) at this
  rw [Scheme.Opens.range_ι] at this
  exact this
theorem fibCover_pullback_compat {S T : Scheme.{0}} (φ : LocallyConstant S M) (x : S ⟶ T) (i j : Set.range φ) :
    pullback.fst ((fibCover M φ).f i) ((fibCover M φ).f j) ≫
      ((fibCover M φ).f i ≫ x ≫ Sigma.ι (fun _ : Set.range φ => T) i) =
    pullback.snd ((fibCover M φ).f i) ((fibCover M φ).f j) ≫
      ((fibCover M φ).f j ≫ x ≫ Sigma.ι (fun _ : Set.range φ => T) j) := by
  by_cases h : i = j
  · subst h
    have : Mono ((fibCover M φ).f i) := inferInstanceAs (Mono (Scheme.Opens.ι _))
    have : pullback.fst ((fibCover M φ).f i) ((fibCover M φ).f i) = pullback.snd _ _ :=
      (cancel_mono ((fibCover M φ).f i)).1 pullback.condition
    rw [this]
  · let P : Scheme.{0} := pullback ((fibCover M φ).f i) ((fibCover M φ).f j)
    have : IsEmpty P := ⟨fun z => h (by
      have e := congrArg (fun g : P ⟶ S => g z)
        (pullback.condition (f := (fibCover M φ).f i) (g := (fibCover M φ).f j))
      simp only [Scheme.Hom.comp_apply] at e
      apply Subtype.ext
      rw [← fibCover_val M φ i, ← fibCover_val M φ j]
      exact congrArg φ e)⟩
    exact isInitialOfIsEmpty.hom_ext _ _
def fibMap {S T : Scheme.{0}} (φ : LocallyConstant S M) (x : S ⟶ T) : S ⟶ ∐ fun _ : Set.range φ => T :=
  (fibCover M φ).glueMorphisms (fun i => (fibCover M φ).f i ≫ x ≫ Sigma.ι (fun _ : Set.range φ => T) i)
    (fibCover_pullback_compat M φ x)
set_option backward.isDefEq.respectTransparency false in
theorem fibMap_fac {S T : Scheme.{0}} (φ : LocallyConstant S M) (x : S ⟶ T) :
    fibMap M φ x ≫ Sigma.desc (fun _ => 𝟙 T) = x :=
  (fibCover M φ).hom_ext _ _ fun i => by
    have e := (fibCover M φ).ι_glueMorphisms (fun i => (fibCover M φ).f i ≫ x ≫ Sigma.ι (fun _ : Set.range φ => T) i)
      (fibCover_pullback_compat M φ x) i
    rw [fibMap, ← Category.assoc, e, Category.assoc, Category.assoc, Sigma.ι_desc, Category.comp_id]
set_option backward.isDefEq.respectTransparency false in
theorem fibMap_ι {S T : Scheme.{0}} (φ : LocallyConstant S M) (x : S ⟶ T) (q : S) :
    ∃ t, fibMap M φ x q = Sigma.ι (fun _ : Set.range φ => T) ⟨φ q, q, rfl⟩ t := by
  have hq : q ∈ Set.range ((fibCover M φ).f ⟨φ q, q, rfl⟩) := by
    change q ∈ Set.range (Scheme.Opens.ι _); rw [Scheme.Opens.range_ι]; exact rfl
  obtain ⟨y, hy⟩ := hq
  refine ⟨x q, ?_⟩
  have e := congrArg (fun g : (fibCover M φ).X ⟨φ q, q, rfl⟩ ⟶ _ => g y)
    ((fibCover M φ).ι_glueMorphisms (fun i => (fibCover M φ).f i ≫ x ≫ Sigma.ι (fun _ : Set.range φ => T) i)
      (fibCover_pullback_compat M φ x) ⟨φ q, q, rfl⟩)
  simp only [Scheme.Hom.comp_apply, hy] at e
  exact e

set_option backward.isDefEq.respectTransparency false in
theorem toLocallyConstant_surjective (c : TestObjectOverScheme ι f) : Function.Surjective (wP J M c) := by
  rintro ⟨φ⟩
  let T := GeometricFibre₂ f φ₀
  let d : (∐ fun _ : Set.range φ => T) ⟶ T := Sigma.desc fun _ => 𝟙 T
  have hd : Etale d := IsZariskiLocalAtSource.sigmaDesc (fun _ => inferInstance)
  let UE : (GeometricFibre₂ f φ₀).Etale := Scheme.Etale.mk d
  let s : (fb J c).obj UE := ULift.up (Over.homMk (fibMap M φ (y J c)) (fibMap_fac M φ (y J c)))
  let ιi : ∀ i : Set.range φ, EtaleCohomologyTheory.top T ⟶ UE := fun i =>
    EtaleCohomologyTheory.etaleHomMk (Sigma.ι (fun _ : Set.range φ => T) i) (Sigma.ι_desc _ _)
  have hcov : Sieve.ofArrows _ ιi ∈ (GeometricFibre₂ f φ₀).smallEtaleTopology UE := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext z
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨j, w, hw⟩ := (sigmaOpenCover (fun _ : Set.range φ => T)).exists_eq z
    exact ⟨j, w, hw⟩
  have hm : ∀ i, Mono (ιi i) := fun i => by
    constructor
    intro Z a b h
    apply EtaleCohomologyTheory.e_ext
    have h' := congrArg (fun t => t.left) h
    simp only [EtaleCohomologyTheory.e_comp_left] at h'
    exact (cancel_mono (Sigma.ι (fun _ : Set.range φ => T) i)).1 h'
  have hdis : ∀ (Z : (GeometricFibre₂ f φ₀).Etale) i j (a : Z ⟶ EtaleCohomologyTheory.top T) (b : Z ⟶ EtaleCohomologyTheory.top T), a ≫ ιi i = b ≫ ιi j →
      i ≠ j → IsEmpty Z.left := by
    intro Z i j a b w hij
    have w' := congrArg (fun t => t.left) w
    simp only [EtaleCohomologyTheory.e_comp_left] at w'
    exact isEmpty_of_commSq_sigmaι_of_ne ⟨w'⟩ hij
  obtain ⟨t, ht⟩ := exists_section_glue_of_disjoint_cover ((EtaleCohomologyTheory.cst Λ _).obj M) ιi hcov hm hdis (fun i => cs M (EtaleCohomologyTheory.top T) i.1)
  have key : ∀ (i : Set.range φ) (z : T),
      asLocallyConstant M (((sheafToPresheaf _ _).map (Ψ M)).app (op UE) t) (Sigma.ι (fun _ : Set.range φ => T) i z) = i.1 := by
    intro i z
    have e2 := congrArg (fun φ' => asLocallyConstant M (φ' t) z)
      (congrArg ConcreteCategory.hom (((sheafToPresheaf _ _).map (Ψ M)).naturality (ιi i).op))
    simp only [ConcreteCategory.comp_apply] at e2
    have h1 : asLocallyConstant M (((sheafToPresheaf _ _).map (Ψ M)).app (op (EtaleCohomologyTheory.top T))
        (((EtaleCohomologyTheory.cst Λ _).obj M).obj.map (ιi i).op t)) z = i.1 := by
      rw [ht i, Ψ_cs]; rfl
    exact e2.symm.trans h1
  refine ⟨cls J Λ _ UE s (ULift.up t), ?_⟩
  rw [toLocallyConstant_class]
  congr 1
  ext q
  obtain ⟨z, hz⟩ := fibMap_ι M φ (y J c) q
  change asLocallyConstant M (((sheafToPresheaf _ _).map (Ψ M)).app (op UE) t) (fibMap M φ (y J c) q) = φ q
  rw [hz, key]
end EtaleSheafToFunctor
end
end PerfectRingCohomology

end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime]
def κ (c : PerfectTestObject p) : C(PrimeSpectrum (TestRingInvertP c), PrimeSpectrum c.A) :=
  ⟨PrimeSpectrum.comap (algebraMap c.A (TestRingInvertP c)), PrimeSpectrum.continuous_comap _⟩
def cmH (c : PerfectTestObject p) (M : Type) [AddCommGroup M] :
    LocallyConstant (PrimeSpectrum c.A) M →+ LocallyConstant (PrimeSpectrum (TestRingInvertP c)) M where
  toFun := LocallyConstant.comap (κ c)
  map_zero' := rfl
  map_add' _ _ := rfl
def eqv (c : PerfectTestObject p) (M : Type) [AddCommGroup M] :
    LocallyConstant (PrimeSpectrum c.A) M ≃+ LocallyConstant (PrimeSpectrum (TestRingInvertP c)) M :=
  AddEquiv.ofBijective (cmH c M) (LCb c M)
theorem eqv_apply (c : PerfectTestObject p) (M : Type) [AddCommGroup M] (ψ : LocallyConstant (PrimeSpectrum c.A) M) :
    eqv c M ψ = ψ.comap (κ c) := rfl
theorem eqv_symm_const (c : PerfectTestObject p) (M : Type) [AddCommGroup M] (m : M) :
    (eqv c M).symm (LocallyConstant.const _ m) = LocallyConstant.const _ m :=
  (eqv c M).symm_apply_eq.2 rfl

variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀)

def wc (n : ℕ) (c : TestObjectOverScheme ι f) : ((Phi f J ℤ_[p]).obj ((EtaleCohomologyTheory.cst ℤ_[p] _).obj (ZModPowModule p n))).obj c ⟶
    ((ab ℤ_[p]).obj (CategoryOfElements.π _ ⋙ Lam p n)).obj c :=
  wP J (ZModPowModule p n) c ≫ AddCommGrpCat.ofHom
    { toFun := fun z => ULift.up ((eqv c.1 (ZMod (p ^ n))).symm z.down)
      map_zero' := ULift.ext _ _ (map_zero _)
      map_add' := fun a b => ULift.ext _ _ (map_add _ _ _) }
theorem wc_bijective (n : ℕ) (c : TestObjectOverScheme ι f) : Function.Bijective (wc J n c) := by
  have e : ⇑(ConcreteCategory.hom (wc J n c)) =
      (fun z : ULift.{1} (LocallyConstant (UnitarySimilitudeShimura.Sp (TestRingInvertP c.1)) (ZModPowModule p n)) =>
        (ULift.up ((eqv c.1 (ZMod (p ^ n))).symm z.down) :
          ULift.{1} (LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ n))))) ∘
        ⇑(ConcreteCategory.hom (wP J (ZModPowModule p n) c)) := rfl
  rw [e]
  refine Function.Bijective.comp ?_ ⟨toLocallyConstant_injective J (ZModPowModule p n) c, toLocallyConstant_surjective J (ZModPowModule p n) c⟩
  refine ⟨fun a b h => ?_, fun b => ⟨ULift.up (eqv c.1 (ZMod (p ^ n)) b.down),
    ULift.ext _ _ ((eqv c.1 (ZMod (p ^ n))).symm_apply_apply b.down)⟩⟩
  have := congrArg ULift.down h
  exact ULift.ext _ _ ((eqv c.1 (ZMod (p ^ n))).symm.injective this)

set_option backward.isDefEq.respectTransparency false in
theorem wc_cls_eq_comap (n : ℕ) (c : TestObjectOverScheme ι f) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U)
    (t : ((EtaleCohomologyTheory.cst ℤ_[p] _).obj (ZModPowModule p n)).obj.obj (op U)) :
    wc J n c (cls J ℤ_[p] _ U s (ULift.up t)) = ULift.up ((eqv c.1 (ZMod (p ^ n))).symm
      ((asLocallyConstant (ZModPowModule p n) (((sheafToPresheaf _ _).map (Ψ (ZModPowModule p n))).app (op U) t)).comap
        ⟨s.down.left, s.down.left.continuous⟩)) := by
  change ULift.up ((eqv c.1 (ZMod (p ^ n))).symm (wP J (ZModPowModule p n) c (cls J ℤ_[p] _ U s (ULift.up t))).down) = _
  rw [toLocallyConstant_class]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem wc_naturality (n : ℕ) {c c' : TestObjectOverScheme ι f} (a : c ⟶ c') :
    ((Phi f J ℤ_[p]).obj ((EtaleCohomologyTheory.cst ℤ_[p] _).obj (ZModPowModule p n))).map a ≫ wc J n c' =
      wc J n c ≫ ((ab ℤ_[p]).obj (CategoryOfElements.π _ ⋙ Lam p n)).map a := by
  ext q
  obtain ⟨U, s, z, rfl⟩ := (pnt J c).toPresheafFiber_jointly_surjective q
  change wc J n c' (((Phi f J ℤ_[p]).obj _).map a (cls J ℤ_[p] _ U s (ULift.up z.down))) =
    ((ab ℤ_[p]).obj (CategoryOfElements.π _ ⋙ Lam p n)).map a (wc J n c (cls J ℤ_[p] _ U s (ULift.up z.down)))
  rw [cls_map, wc_cls_eq_comap, wc_cls_eq_comap]
  apply ULift.ext
  apply (eqv c'.1 (ZMod (p ^ n))).injective
  rw [AddEquiv.apply_symm_apply]
  ext q'
  set χ := (asLocallyConstant (ZModPowModule p n) (((sheafToPresheaf _ _).map (Ψ (ZModPowModule p n))).app (op U) z.down)).comap
    ⟨s.down.left, s.down.left.continuous⟩ with hχ
  have hpt : PrimeSpectrum.comap a.1.g (PrimeSpectrum.comap (algebraMap c'.1.A (TestRingInvertP c'.1)) q') =
      PrimeSpectrum.comap (algebraMap c.1.A (TestRingInvertP c.1)) (PrimeSpectrum.comap (gP a.1) q') := by
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
    congr 1
    ext x; exact (awayTransitionMap_algebraMap a.1 x).symm
  have h2 := congrArg (fun φ : LocallyConstant (PrimeSpectrum (TestRingInvertP c.1)) (ZMod (p ^ n)) =>
    φ (PrimeSpectrum.comap (gP a.1) q')) ((eqv c.1 (ZMod (p ^ n))).apply_symm_apply χ)
  change _ = ((eqv c.1 (ZMod (p ^ n))).symm χ) (PrimeSpectrum.comap a.1.g
    (PrimeSpectrum.comap (algebraMap c'.1.A (TestRingInvertP c'.1)) q'))
  rw [hpt]
  exact h2.symm
end EtaleSheafToFunctor
end
end PerfectRingCohomology

end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
section
variable {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} {M M' : ModuleCat.{0} Λ}
def locallyConstantFunctionSheafMap (g : M ⟶ M') : LocallyConstantFunctionSheaf (Y := Y) M ⟶ LocallyConstantFunctionSheaf M' :=
  (fullyFaithfulSheafToPresheaf _ _).preimage
    { app U := ModuleCat.ofHom
        { toFun := fun ψ => (ψ : LocallyConstant U.unop.left M).map g
          map_add' := fun a b => LocallyConstant.ext fun x => map_add g.hom _ _
          map_smul' := fun r a => LocallyConstant.ext fun x => map_smul g.hom _ _ }
      naturality _ _ _ := rfl }
set_option backward.isDefEq.respectTransparency false in
theorem Ψ_nat (g : M ⟶ M') : (EtaleCohomologyTheory.cst Λ Y).map g ≫ Ψ M' = Ψ M ≫ locallyConstantFunctionSheafMap g := by
  apply (sheafToPresheaf _ _).map_injective
  rw [Functor.map_comp, Functor.map_comp, Ψ_hom, Ψ_hom]
  refine sheafify_hom_ext _ _ _ (locallyConstantFunctionPresheaf_sheaf M') ?_
  have e1 : toSheafify Y.smallEtaleTopology ((Functor.const _).obj M) ≫
      (sheafToPresheaf _ _).map ((EtaleCohomologyTheory.cst Λ Y).map g) =
      (Functor.const _).map g ≫ toSheafify Y.smallEtaleTopology ((Functor.const _).obj M') :=
    (toSheafify_naturality _ _).symm
  rw [reassoc_of% e1, toSheafify_sheafifyLift, reassoc_of% (toSheafify_sheafifyLift _ (ηc M) (locallyConstantFunctionPresheaf_sheaf M)), locallyConstantFunctionSheafMap,
    Functor.FullyFaithful.map_preimage]
  ext U m
  rfl
end

variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀)

def w (n : ℕ) : (Phi f J ℤ_[p]).obj ((EtaleCohomologyTheory.cst ℤ_[p] (GeometricFibre₂ f φ₀)).obj (ZModPowModule p n)) ⟶
    (ab ℤ_[p]).obj (CategoryOfElements.π (pt ι f) ⋙ Lam p n) where
  app := wc J n
  naturality _ _ a := wc_naturality J n a
instance (n : ℕ) : IsIso (w (f := f) J n) := by
  have : ∀ c, IsIso ((w (f := f) J n).app c) := fun c =>
    (ConcreteCategory.isIso_iff_bijective _).2 (wc_bijective J n c)
  exact NatIso.isIso_of_isIso_app _
set_option backward.isDefEq.respectTransparency false in
theorem w_cs (n : ℕ) (c : TestObjectOverScheme ι f) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J c).obj U) (m : ZMod (p ^ n)) :
    (w J n).app c (cls J ℤ_[p] ((EtaleCohomologyTheory.cst ℤ_[p] _).obj (ZModPowModule p n)) U s (ULift.up (cs (ZModPowModule p n) U m))) =
      ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) m) := by
  change wc J n c _ = _
  rw [wc_cls_eq_comap, Ψ_cs]
  exact congrArg ULift.up (eqv_symm_const c.1 (ZMod (p ^ n)) m)
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀)

local instance algebra_padicInt_zmod_pow (n : ℕ) : Algebra ℤ_[p] (ZMod (p ^ n)) := (PadicInt.toZModPow n).toAlgebra

theorem eqv_smul (c : PerfectTestObject p) (n : ℕ) (r : ℤ_[p]) (χ : LocallyConstant (PrimeSpectrum (TestRingInvertP c)) (ZMod (p ^ n))) :
    (eqv c (ZMod (p ^ n))).symm (r • χ) = r • (eqv c (ZMod (p ^ n))).symm χ := by
  apply (eqv c (ZMod (p ^ n))).injective
  rw [AddEquiv.apply_symm_apply]
  ext q
  change (r • χ) q = (r • (eqv c (ZMod (p ^ n))).symm χ) (κ c q)
  rw [LocallyConstant.coe_smul, LocallyConstant.coe_smul, Pi.smul_apply, Pi.smul_apply]
  congr 1
  exact (congrArg (fun φ : LocallyConstant (PrimeSpectrum (TestRingInvertP c)) (ZMod (p ^ n)) => φ q)
    ((eqv c (ZMod (p ^ n))).apply_symm_apply χ)).symm

set_option backward.isDefEq.respectTransparency false in
theorem constantSheafComparison_smul (n : ℕ) (r : ℤ_[p]) :
    (Phi f J ℤ_[p]).map (r • 𝟙 ((EtaleCohomologyTheory.cst ℤ_[p] (GeometricFibre₂ f φ₀)).obj (ZModPowModule p n))) ≫ w J n =
      w J n ≫ (ab ℤ_[p]).map (r • 𝟙 (CategoryOfElements.π (pt ι f) ⋙ Lam p n)) := by
  ext c q
  obtain ⟨U, s, z, rfl⟩ := (pnt J c).toPresheafFiber_jointly_surjective q
  change wc J n c (((Phi f J ℤ_[p]).map (r • 𝟙 _)).app c (cls J ℤ_[p] _ U s (ULift.up z.down))) =
    ((ab ℤ_[p]).map (r • 𝟙 (CategoryOfElements.π (pt ι f) ⋙ Lam p n))).app c
      (wc J n c (cls J ℤ_[p] _ U s (ULift.up z.down)))
  rw [cls_nat]
  change wc J n c (cls J ℤ_[p] _ U s (ULift.up (r • (show ((EtaleCohomologyTheory.cst ℤ_[p] (GeometricFibre₂ f φ₀)).obj (ZModPowModule p n)).obj.obj (op U)
    from z.down)))) = _
  rw [wc_cls_eq_comap, wc_cls_eq_comap]
  apply ULift.ext
  change _ = (r • (eqv c.1 (ZMod (p ^ n))).symm _ : LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ n)))
  rw [← eqv_smul, map_smul]
  rfl

theorem locallyConstantFunctionSheafMap_app {Λ : Type} [CommRing Λ] {Y : Scheme.{0}} {M M' : ModuleCat.{0} Λ} (g : M ⟶ M') (U : Y.Etale)
    (ψ : LocallyConstant U.left M) :
    asLocallyConstant M' (((sheafToPresheaf _ _).map (locallyConstantFunctionSheafMap (Y := Y) g)).app (op U) ψ) = ψ.map g := by
  rw [locallyConstantFunctionSheafMap, Functor.FullyFaithful.map_preimage]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem comparison_comm_reduction {n m : ℕ} (h : m ≤ n) :
    (Phi f J ℤ_[p]).map ((EtaleCohomologyTheory.cst ℤ_[p] (GeometricFibre₂ f φ₀)).map (ZModPowModule.r h)) ≫ w J m =
      w J n ≫ (ab ℤ_[p]).map (Functor.whiskerLeft (CategoryOfElements.π (pt ι f)) (Lam.r h)) := by
  ext c q
  obtain ⟨U, s, z, rfl⟩ := (pnt J c).toPresheafFiber_jointly_surjective q
  change wc J m c (((Phi f J ℤ_[p]).map _).app c (cls J ℤ_[p] _ U s (ULift.up z.down))) =
    ((ab ℤ_[p]).map (Functor.whiskerLeft (CategoryOfElements.π (pt ι f)) (Lam.r h))).app c
      (wc J n c (cls J ℤ_[p] _ U s (ULift.up z.down)))
  rw [cls_nat]
  set t : ((EtaleCohomologyTheory.cst ℤ_[p] (GeometricFibre₂ f φ₀)).obj (ZModPowModule p n)).obj.obj (op U) := z.down
  change wc J m c (cls J ℤ_[p] _ U s (ULift.up (((EtaleCohomologyTheory.cst ℤ_[p] _).map (ZModPowModule.r h)).hom.app (op U) t))) = _
  rw [wc_cls_eq_comap, wc_cls_eq_comap]
  apply ULift.ext
  have e := congrArg (fun g : (EtaleCohomologyTheory.cst ℤ_[p] (GeometricFibre₂ f φ₀)).obj (ZModPowModule p n) ⟶ LocallyConstantFunctionSheaf (ZModPowModule p m) =>
    ((sheafToPresheaf _ _).map g).app (op U) t) (Ψ_nat (Y := GeometricFibre₂ f φ₀) (ZModPowModule.r h))
  simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply] at e
  change (eqv c.1 (ZMod (p ^ m))).symm ((asLocallyConstant (ZModPowModule p m) (((sheafToPresheaf _ _).map (Ψ (ZModPowModule p m))).app (op U)
    (((sheafToPresheaf _ _).map ((EtaleCohomologyTheory.cst ℤ_[p] _).map (ZModPowModule.r h))).app (op U) t))).comap _) = _
  rw [e, locallyConstantFunctionSheafMap_app]
  apply (eqv c.1 (ZMod (p ^ m))).injective
  rw [AddEquiv.apply_symm_apply]
  ext q
  change (ZModPowModule.r h) (asLocallyConstant (ZModPowModule p n) (((sheafToPresheaf _ _).map (Ψ (ZModPowModule p n))).app (op U) t) (s.down.left q)) =
    ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (((eqv c.1 (ZMod (p ^ n))).symm _) (κ c.1 q))
  have e2 := congrArg (fun φ : LocallyConstant (PrimeSpectrum (TestRingInvertP c.1)) (ZMod (p ^ n)) => φ q)
    ((eqv c.1 (ZMod (p ^ n))).apply_symm_apply ((asLocallyConstant (ZModPowModule p n) (((sheafToPresheaf _ _).map (Ψ (ZModPowModule p n))).app
      (op U) t)).comap ⟨s.down.left, s.down.left.continuous⟩))
  rw [show ((eqv c.1 (ZMod (p ^ n))).symm ((asLocallyConstant (ZModPowModule p n) (((sheafToPresheaf _ _).map (Ψ (ZModPowModule p n))).app
      (op U) t)).comap ⟨s.down.left, s.down.left.continuous⟩)) (κ c.1 q) = _ from e2]
  rfl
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
variable {p : ℕ} [Fact p.Prime]

theorem pieces (c : PerfectTestObject p) {n : ℕ} (e : Fin n → TestRingInvertP c) (he : CompleteOrthogonalIdempotents e) :
    ∃ (d : Fin n → PerfectTestObject p) (a : ∀ j, c ⟶ d j), (∀ j, gP (a j) (e j) = 1) ∧
      ∀ q : PrimeSpectrum c.A, ∃ j, q ∈ Set.range (PrimeSpectrum.comap (a j).g) := by
  have hl := (c.genA.loc (TestRingInvertP c)).2.2.2
  choose ε hε hu using fun j => hl (e j) (he.idem j)
  have huniq : ∀ x y : c.A, IsIdempotentElem x → IsIdempotentElem y →
      algebraMap c.A (TestRingInvertP c) x = algebraMap c.A (TestRingInvertP c) y → x = y := fun x y hx hy h =>
    (hl _ (hx.map (algebraMap c.A (TestRingInvertP c)))).unique ⟨hx, rfl⟩ ⟨hy, h.symm⟩
  have horth : ∀ i j, i ≠ j → ε i * ε j = 0 := fun i j hij =>
    huniq _ _ ((hε i).1.mul (hε j).1) IsIdempotentElem.zero (by
      rw [map_mul, (hε i).2, (hε j).2, map_zero]; exact he.ortho hij)
  have hsum : ∑ j, ε j = 1 := by
    refine huniq _ _ ?_ IsIdempotentElem.one ?_
    · exact (OrthogonalIdempotents.mk (fun j => (hε j).1) (fun i j h => horth i j h)).isIdempotentElem_sum
    · rw [map_sum, map_one, ← he.complete]
      exact Finset.sum_congr rfl fun j _ => (hε j).2
  choose η hη using fun j => ((basic c).idem (ε j) (hε j).1).exists
  choose d a _ _ ha ha2 _ using fun j => (piece (p := p)).ob c (η j) (hη j).1
  have hone : ∀ j, (a j).g (ε j) = 1 := fun j => by
    have : (1 - c.sh (η j)) ∈ RingHom.ker (a j).g := by
      rw [ha2]; exact Ideal.mem_span_singleton_self _
    rw [RingHom.mem_ker, map_sub, map_one, (hη j).2, sub_eq_zero] at this
    exact this.symm
  refine ⟨d, a, fun j => ?_, fun q => ?_⟩
  · rw [← (hε j).2, awayTransitionMap_algebraMap, hone, map_one]
  · have : ∃ j, ε j ∉ q.asIdeal := by
      by_contra hc
      push Not at hc
      exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hsum ▸ Ideal.sum_mem _ fun j _ => hc j))
    obtain ⟨j, hj⟩ := this
    refine ⟨j, ?_⟩
    rw [range_comap_of_surjective _ _ (ha j)]
    change (RingHom.ker (a j).g : Set c.A) ⊆ q.asIdeal
    rw [ha2]
    rw [SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem, (hη j).2]
    have : ε j * (1 - ε j) ∈ q.asIdeal := by
      rw [mul_sub, mul_one, (hε j).1.eq, sub_self]; exact q.asIdeal.zero_mem
    exact (q.isPrime.mem_or_mem this).resolve_left hj

variable {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] {ι : R₀ →+* PadicComplexIntegers₃ p}
  {ι₁ : R₁ →+* PadicComplexIntegers₃ p} {X X₁ : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {f₁ : X₁ ⟶ UnitarySimilitudeShimura.Sp R₁} {Ω Ω₁ : Type}
  [CommRing Ω] [CommRing Ω₁] {φ₀ : R₀ →+* Ω} {φ₁ : R₁ →+* Ω₁}
  {J : Emb ι φ₀} {J₁ : Emb ι₁ φ₁} {G : TestObjectOverScheme ι₁ f₁ ⥤ TestObjectOverScheme ι f} {a' : GeometricFibre₂ f₁ φ₁ ⟶ GeometricFibre₂ f φ₀}
  (D : EtalePullbackDatum J J₁ G a')

include D in
theorem loc_split (c : TestObjectOverScheme ι₁ f₁) {U : (GeometricFibre₂ f φ₀).Etale} (s : (fb J (G.obj c)).obj U) {R : Sieve U}
    (hR : R ∈ (GeometricFibre₂ f φ₀).smallEtaleTopology U) :
    ∃ (n : ℕ) (d : Fin n → TestObjectOverScheme ι₁ f₁) (a : ∀ j, c ⟶ d j) (V : Fin n → (GeometricFibre₂ f φ₀).Etale) (g : ∀ j, V j ⟶ U)
      (t : ∀ j, (fb J (G.obj (d j))).obj (V j)), (∀ j, R (g j)) ∧
      (∀ j, (fb J _).map (g j) (t j) = (pHom J (G.map (a j))).hom.app U s) ∧
      ∀ q : PrimeSpectrum c.1.A, ∃ j, q ∈ Set.range (PrimeSpectrum.comap (a j).1.g) := by
  choose V g hRg hx using cov_pts hR
  let S : UnitarySimilitudeShimura.Sp (TestRingInvertP c.1) ⟶ U.left := D.B c ≫ s.down.left
  obtain ⟨n, e, k, he, hl⟩ := (PerfectTestObject.splitP c.1 (TestRingInvertP c.1)).fam U.left (fun i => pullback (g i).left S)
    (fun i => pullback.snd (g i).left S) (fun i => by have := etL (g i); infer_instance) (fun q => by
      obtain ⟨v, hv⟩ := hx (S q)
      obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback v q hv
      exact ⟨S q, z, hz2⟩)
  obtain ⟨dT, aT, h1, h2⟩ := pieces c.1 e he
  let d : Fin n → TestObjectOverScheme ι₁ f₁ := fun j =>
    Functor.Elements.mk (F := pt ι₁ f₁) (obj := dT j) ((pt ι₁ f₁).map (aT j) c.2)
  let a : ∀ j, c ⟶ d j := fun j => ⟨aT j, rfl⟩
  have hy : ∀ j, ∃ y : UnitarySimilitudeShimura.Sp (TestRingInvertP (d j).1) ⟶ pullback (g (k j)).left S,
      y ≫ pullback.snd (g (k j)).left S = UnitarySimilitudeShimura.spectrumMap₂ (gP (a j).1) := fun j =>
    hl j (.of (TestRingInvertP (dT j))) (CommRingCat.ofHom (gP (aT j)))
      (by change IsUnit (gP (aT j) (e j)); rw [h1]; exact isUnit_one)
  choose y hy using hy
  have := D.iso
  have hB : ∀ j, (inv (D.B (d j)) ≫ y j ≫ pullback.fst _ _) ≫ (g (k j)).left =
      UnitarySimilitudeShimura.spectrumMap₂ (gP (G.map (a j)).1) ≫ s.down.left := fun j => by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (y j), hy,
      IsIso.inv_comp_eq]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.down.left) (D.nat (a j)).symm).trans
      (Category.assoc _ _ _))
  refine ⟨n, d, a, fun j => V (k j), fun j => g (k j), fun j => ULift.up (Over.homMk
    (inv (D.B (d j)) ≫ y j ≫ pullback.fst _ _) ?_), fun j => hRg _, fun j => ?_, h2⟩
  · change _ ≫ eh (V (k j)) = EtaleSheafToFunctor.y J (G.obj (d j))
    rw [← e_w (g (k j)), ← Category.assoc, hB, Category.assoc, s_w]
    exact y_map J (G.map (a j))
  · exact fibreFunctor_ext (hB j)

variable {Λ : Type} [CommRing Λ]
theorem cst_loc {Y : Scheme.{0}} (M : ModuleCat.{0} Λ) {U : Y.Etale} (z : ((cst Λ Y).obj M).obj.obj (op U)) :
    ∃ R : Sieve U, R ∈ Y.smallEtaleTopology U ∧ ∀ (V : Y.Etale) (g : V ⟶ U), R g →
      ∃ m : M, ((cst Λ Y).obj M).obj.map g.op z = cs M V m := by
  have i2 := (Y.smallEtaleTopology.W_toSheafify ((Functor.const Y.Etaleᵒᵖ).obj M)).isLocallySurjective
  refine ⟨_, Presheaf.imageSieve_mem Y.smallEtaleTopology (toSheafify _ _) z, fun V g hg => ?_⟩
  obtain ⟨m, hm⟩ := hg
  exact ⟨m, hm.symm⟩

include D in
theorem hom_ext_of_constSection (M : ModuleCat.{0} Λ) {n : ℕ} (v v' : G ⋙ (Phi f J Λ).obj ((cst Λ _).obj M) ⟶
      (ab ℤ_[p]).obj (ZModPowOnTestObjects ι₁ f₁ n))
    (h : ∀ c U (s : (fb J (G.obj c)).obj U) (m : M),
      v.app c (cls J Λ _ U s (ULift.up (cs M U m))) = v'.app c (cls J Λ _ U s (ULift.up (cs M U m)))) :
    v = v' := by
  ext c q
  obtain ⟨U, s, z, rfl⟩ := cls_surj Λ _ q
  obtain ⟨R, hR, hz⟩ := cst_loc M z
  obtain ⟨k, d, a, V, g, t, hg, ht, hq⟩ := loc_split D c s hR
  have key : ∀ j, ((ab ℤ_[p]).obj (ZModPowOnTestObjects ι₁ f₁ n)).map (a j) (v.app c (cls J Λ _ U s (ULift.up z))) =
      ((ab ℤ_[p]).obj (ZModPowOnTestObjects ι₁ f₁ n)).map (a j) (v'.app c (cls J Λ _ U s (ULift.up z))) := fun j => by
    obtain ⟨m, hm⟩ := hz _ _ (hg j)
    have e : ((Phi f J Λ).obj ((cst Λ _).obj M)).map (G.map (a j)) (cls J Λ _ U s (ULift.up z)) =
        cls J Λ _ (V j) (t j) (ULift.up (cs M (V j) m)) := by
      rw [cls_map, ← ht, ← hm, cls_res]
    have n1 := congrArg (fun φ => φ (cls J Λ _ U s (ULift.up z))) (congrArg ConcreteCategory.hom (v.naturality (a j)))
    have n2 := congrArg (fun φ => φ (cls J Λ _ U s (ULift.up z))) (congrArg ConcreteCategory.hom (v'.naturality (a j)))
    refine n1.symm.trans (Eq.trans ?_ n2)
    change v.app (d j) (((Phi f J Λ).obj ((cst Λ _).obj M)).map (G.map (a j)) (cls J Λ _ U s (ULift.up z))) =
      v'.app (d j) (((Phi f J Λ).obj ((cst Λ _).obj M)).map (G.map (a j)) (cls J Λ _ U s (ULift.up z)))
    rw [e, h]
  apply ULift.ext
  apply LocallyConstant.ext
  intro x
  obtain ⟨j, y, rfl⟩ := hq x
  exact congrArg (fun t : ULift (LocallyConstant (PrimeSpectrum (d j).1.A) (ZMod (p ^ n))) => t.down y) (key j)
end EtalePullbackFunctoriality
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite PadicHodge EtaleCohomologyTheory

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
namespace EtalePullbackFunctoriality
set_option backward.isDefEq.respectTransparency false
section ext
universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w₁} C] [EnoughInjectives C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w₂} D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasExt.{w₃} E]
theorem map_map (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    ∀ (n : ℕ) {X Y : C} (x : Ext.{w₁} X Y n),
    (x.mapExactFunctor F).mapExactFunctor H = x.mapExactFunctor (F ⋙ H)
  | 0, X, Y, x => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    simp [Ext.mapExactFunctor_mk₀]
  | n + 1, X, Y, x => by
    obtain ⟨S, hS, rfl, x', rfl⟩ := EtaleCohomologyTheory.Cup.exists_inj_decomp x
    have h1 := map_map F H n x'
    simp only [eqToHom_refl, Ext.comp_mk₀_id, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass, h1]
theorem assemble {Z P Q P' Q' O N L L₁ : D} {i : ℕ} (x' : Ext.{w₂} P Q i) (x'' : Ext.{w₂} P' Q' i)
    (tP : P ⟶ P') (tQ : Q ⟶ Q') (u : Z ⟶ P) (w : Q ⟶ L) (u₁ : Z ⟶ O) (i₁ : O ⟶ P') (h₁ : Q' ⟶ N)
    (w₁ : N ⟶ L₁) (e : L ⟶ L₁)
    (nat : x'.comp (Ext.mk₀ tQ) (add_zero i) = (Ext.mk₀ tP).comp x'' (zero_add i))
    (hA : u ≫ tP = u₁ ≫ i₁) (hB : tQ ≫ h₁ ≫ w₁ = w ≫ e) :
    (Ext.mk₀ u₁).comp (((Ext.mk₀ i₁).comp (x''.comp (Ext.mk₀ h₁) (add_zero i)) (zero_add i)).comp
      (Ext.mk₀ w₁) (add_zero i)) (zero_add i) =
    ((Ext.mk₀ u).comp (x'.comp (Ext.mk₀ w) (add_zero i)) (zero_add i)).comp (Ext.mk₀ e) (add_zero i) := by
  have r : ((Ext.mk₀ u).comp (x'.comp (Ext.mk₀ w) (add_zero i)) (zero_add i)).comp (Ext.mk₀ e) (add_zero i) =
      (Ext.mk₀ u).comp ((x'.comp (Ext.mk₀ tQ) (add_zero i)).comp (Ext.mk₀ (h₁ ≫ w₁)) (add_zero i)) (zero_add i) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hB]
  rw [r, nat]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc, hA]
end ext

variable {p : ℕ} [Fact p.Prime] {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] {ι : R₀ →+* PadicComplexIntegers₃ p}
  {ι₁ : R₁ →+* PadicComplexIntegers₃ p} {X X₁ : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {f₁ : X₁ ⟶ UnitarySimilitudeShimura.Sp R₁} {Ω Ω₁ : Type}
  [CommRing Ω] [CommRing Ω₁] {φ₀ : R₀ →+* Ω} {φ₁ : R₁ →+* Ω₁}
  {J : Emb ι φ₀} {J₁ : Emb ι₁ φ₁} {G : TestObjectOverScheme ι₁ f₁ ⥤ TestObjectOverScheme ι f} {a' : GeometricFibre₂ f₁ φ₁ ⟶ GeometricFibre₂ f φ₀}
  (D : EtalePullbackDatum J J₁ G a')

theorem pull_apply {C C' : Type 1} [Category.{0} C] [Category.{0} C'] (G : C' ⥤ C) {E : Fab C} {E' : Fab C'}
    (e : G ⋙ E ⟶ E') (q : ℕ) (y : Ext.{2} (ZZ C) E q) :
    pull G e q y = Ext.comp (Y := G ⋙ E) (y.mapExactFunctor (rs G)) (Ext.mk₀ e) (add_zero q) := rfl
theorem constantIntFunctor_hom_ext {C : Type 1} [Category.{0} C] {E : Fab C} {a b : ZZ C ⟶ E}
    (h : ∀ c, a.app c (FreeAbelianGroup.of (ULift.up PUnit.unit)) = b.app c (FreeAbelianGroup.of (ULift.up PUnit.unit))) :
    a = b := by
  ext c x
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of t => exact h c
  | neg t h' => simp only [map_neg, h']
  | add s t hs ht => simp only [map_add, hs, ht]

variable (Λ : Type) [CommRing Λ]
theorem tau_cst (M : ModuleCat.{0} Λ) (c : TestObjectOverScheme ι₁ f₁) (U : (GeometricFibre₂ f φ₀).Etale) (s : (fb J (G.obj c)).obj U) (m : M) :
    ((Phi f₁ J₁ Λ).map ((constantSheafPullbackIso Λ a').hom.app M)).app c (((tau D Λ).app ((cst Λ _).obj M)).app c
      (cls J Λ _ U s (ULift.up (cs M U m)))) =
    cls J₁ Λ ((cst Λ _).obj M) ((bcE a').obj U) (lf D c s) (ULift.up (cs M ((bcE a').obj U) m)) := by
  rw [tau_cls]
  refine (cls_nat Λ (J := J₁) (F := (pb Λ a').obj ((cst Λ _).obj M)) (F' := (cst Λ _).obj M)
    ((constantSheafPullbackIso Λ a').hom.app M) ((bcE a').obj U) (lf D c s) (un Λ _ U (cs M U m))).trans ?_
  exact congrArg (fun t => cls J₁ Λ ((cst Λ _).obj M) ((bcE a').obj U) (lf D c s) (ULift.up t)) (pullbackUnit_constSection a' M U m)
include D in
theorem whiskerLeft_unit_comp_tau (u : ZZ (TestObjectOverScheme ι f) ⟶ (Phi f J Λ).obj (one Λ (GeometricFibre₂ f φ₀)))
    (u₁ : ZZ (TestObjectOverScheme ι₁ f₁) ⟶ (Phi f₁ J₁ Λ).obj (one Λ (GeometricFibre₂ f₁ φ₁)))
    (hu : ∀ c U s, u.app c (FreeAbelianGroup.of (ULift.up PUnit.unit)) =
      cls J Λ (one Λ _) U s (ULift.up (cs (ModuleCat.of Λ Λ) U (1 : Λ))))
    (hu₁ : ∀ c U s, u₁.app c (FreeAbelianGroup.of (ULift.up PUnit.unit)) =
      cls J₁ Λ (one Λ _) U s (ULift.up (cs (ModuleCat.of Λ Λ) U (1 : Λ)))) :
    Functor.whiskerLeft G u ≫ ((tau D Λ).app (one Λ _)) =
      u₁ ≫ (Phi f₁ J₁ Λ).map ((constantSheafPullbackIso Λ a').inv.app (ModuleCat.of Λ Λ)) := by
  have e : (Functor.whiskerLeft G u ≫ ((tau D Λ).app (one Λ _))) ≫
      (Phi f₁ J₁ Λ).map ((constantSheafPullbackIso Λ a').hom.app (ModuleCat.of Λ Λ)) = u₁ := by
    apply constantIntFunctor_hom_ext
    intro c
    change ((Phi f₁ J₁ Λ).map ((constantSheafPullbackIso Λ a').hom.app (ModuleCat.of Λ Λ))).app c
      (((tau D Λ).app (one Λ _)).app c (u.app (G.obj c) (FreeAbelianGroup.of (ULift.up PUnit.unit)))) = _
    rw [hu (G.obj c) (top _) (sTop J (G.obj c)), tau_cst, hu₁ c _ (lf D c (sTop J (G.obj c)))]
  rw [← e, Category.assoc, ← Functor.map_comp]
  simp

include D in
theorem tau_const_comp_toLocallyConstant {n : ℕ} (M : ModuleCat.{0} Λ) (w : (Phi f J Λ).obj ((cst Λ _).obj M) ⟶ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι f n))
    (w₁ : (Phi f₁ J₁ Λ).obj ((cst Λ _).obj M) ⟶ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι₁ f₁ n))
    (e : G ⋙ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι f n) ⟶ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι₁ f₁ n))
    (κ : M → ZMod (p ^ n))
    (he : ∀ c (m : ZMod (p ^ n)), e.app c (ULift.up (LocallyConstant.const _ m)) = ULift.up (LocallyConstant.const _ m))
    (hw : ∀ c U s (m : M), w.app c (cls J Λ _ U s (ULift.up (cs M U m))) =
      ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) (κ m)))
    (hw₁ : ∀ c U s (m : M), w₁.app c (cls J₁ Λ _ U s (ULift.up (cs M U m))) =
      ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) (κ m))) :
    ((tau D Λ).app ((cst Λ _).obj M)) ≫ (Phi f₁ J₁ Λ).map ((constantSheafPullbackIso Λ a').hom.app M) ≫ w₁ =
      Functor.whiskerLeft G w ≫ e := by
  refine hom_ext_of_constSection D M _ _ fun c U s m => ?_
  change w₁.app c (((Phi f₁ J₁ Λ).map ((constantSheafPullbackIso Λ a').hom.app M)).app c
    (((tau D Λ).app ((cst Λ _).obj M)).app c (cls J Λ _ U s (ULift.up (cs M U m))))) =
    e.app c (w.app (G.obj c) (cls J Λ _ U s (ULift.up (cs M U m))))
  rw [tau_cst, hw₁, hw]
  exact (he c (κ m)).symm

instance : (rs G).Additive := by dsimp only [rs]; infer_instance

include D in
theorem pull_eq {n i : ℕ} (u : ZZ (TestObjectOverScheme ι f) ⟶ (Phi f J ℤ_[p]).obj (one ℤ_[p] (GeometricFibre₂ f φ₀)))
    (u₁ : ZZ (TestObjectOverScheme ι₁ f₁) ⟶ (Phi f₁ J₁ ℤ_[p]).obj (one ℤ_[p] (GeometricFibre₂ f₁ φ₁)))
    (w : (Phi f J ℤ_[p]).obj (cZ p _ n) ⟶ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι f n))
    (w₁ : (Phi f₁ J₁ ℤ_[p]).obj (cZ p _ n) ⟶ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι₁ f₁ n))
    (e : G ⋙ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι f n) ⟶ (ab ℤ_[p]).obj (ZModPowOnTestObjects ι₁ f₁ n))
    (he : ∀ c (m : ZMod (p ^ n)), e.app c (ULift.up (LocallyConstant.const _ m)) = ULift.up (LocallyConstant.const _ m))
    (hu : ∀ c U s, u.app c (FreeAbelianGroup.of (ULift.up PUnit.unit)) =
      cls J ℤ_[p] (one ℤ_[p] _) U s (ULift.up (cs (ModuleCat.of ℤ_[p] ℤ_[p]) U (1 : ℤ_[p]))))
    (hu₁ : ∀ c U s, u₁.app c (FreeAbelianGroup.of (ULift.up PUnit.unit)) =
      cls J₁ ℤ_[p] (one ℤ_[p] _) U s (ULift.up (cs (ModuleCat.of ℤ_[p] ℤ_[p]) U (1 : ℤ_[p]))))
    (hw : ∀ c U s (m : ZMod (p ^ n)), w.app c (cls J ℤ_[p] (cZ p _ n) U s (ULift.up (cs (ZModPowModule p n) U m))) =
      ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) m))
    (hw₁ : ∀ c U s (m : ZMod (p ^ n)), w₁.app c (cls J₁ ℤ_[p] (cZ p _ n) U s (ULift.up (cs (ZModPowModule p n) U m))) =
      ULift.up (LocallyConstant.const (PrimeSpectrum c.1.A) m)) (x : EtaleCohomologyModPower p (GeometricFibre₂ f φ₀) i n) :
    (Ext.mk₀ u₁).comp (((EtaleCohomologyModPower.pb a' x).mapExactFunctor (Phi f₁ J₁ ℤ_[p])).comp (Ext.mk₀ w₁) (add_zero i)) (zero_add i) =
      pull G e i ((Ext.mk₀ u).comp ((x.mapExactFunctor (Phi f J ℤ_[p])).comp (Ext.mk₀ w) (add_zero i)) (zero_add i)) := by
  rw [pull_apply]
  simp only [EtaleCohomologyModPower.pb, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, map_map]
  exact assemble (Z := ZZ (TestObjectOverScheme ι₁ f₁)) _ _ ((tau D ℤ_[p]).app _) ((tau D ℤ_[p]).app _) _ _ _ _ _ _ _
    (EtaleCohomologyTheory.Cup.map_nat (tau D ℤ_[p]) i x) (whiskerLeft_unit_comp_tau D ℤ_[p] u u₁ hu hu₁)
    (tau_const_comp_toLocallyConstant D ℤ_[p] (ZModPowModule p n) w w₁ e (fun m => m) he hw hw₁)
end EtalePullbackFunctoriality
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite PadicHodge EtaleCohomologyTheory CharactersWithLocalConditions

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
namespace EtalePullbackFunctoriality
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem awayStructureMap_twist (c : PerfectTestObject p) (g : Γ p) : oP (c.tw g) = (oP c).comp (galoisActionAwayP g) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : PadicComplexIntegers₃ p))
  ext x
  have h : galoisActionAwayP g (algebraMap _ _ x) = algebraMap _ _ (σO g x) := IsLocalization.Away.lift_eq _ _ _
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, h, awayStructureMap_algebraMap, awayStructureMap_algebraMap]
  change algebraMap c.A (TestRingInvertP c) (c.o (opaqueCopy (σO g) x)) = _
  rw [opaqueCopy_eq]

variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀}
  {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω}

theorem gal_fst (σ : Ω →+* Ω) (hσ : σ.comp φ₀ = φ₀) :
    UnitarySimilitudeShimura.galMap f φ₀ σ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  unfold UnitarySimilitudeShimura.galMap; rw [dif_pos hσ]; unfold pullback.map; rw [pullback.lift_fst, Category.comp_id]
theorem gal_snd (σ : Ω →+* Ω) (hσ : σ.comp φ₀ = φ₀) :
    UnitarySimilitudeShimura.galMap f φ₀ σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ σ := by
  unfold UnitarySimilitudeShimura.galMap; rw [dif_pos hσ]; unfold pullback.map; rw [pullback.lift_snd]
def twD (J : Emb ι φ₀) (g : Fix ι) (σ : Ω →+* Ω) (hσ : σ.comp φ₀ = φ₀)
    (hj : J.j.comp σ = (galoisActionAwayP g.1).comp J.j) : EtalePullbackDatum J J (twE ι f g) (UnitarySimilitudeShimura.galMap f φ₀ σ) where
  B c := 𝟙 (UnitarySimilitudeShimura.Sp (TestRingInvertP c.1))
  iso c := IsIso.id _
  y c := by
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, gal_fst σ hσ]
      exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, gal_snd σ hσ, ← Category.assoc]
      refine (pullback.lift_snd _ _ _).trans ?_
      rw [show EtaleSheafToFunctor.y J c ≫ pullback.snd _ _ = UnitarySimilitudeShimura.spectrumMap₂ ((oP c.1).comp J.j) from pullback.lift_snd _ _ _]
      change _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc, hj, ← RingHom.comp_assoc, ← awayStructureMap_twist]
  nat a := by
    rw [Category.id_comp, Category.comp_id]
    rfl

section
variable {R₁ : Type} [CommRing R₁] {ι₁ : R₁ →+* PadicComplexIntegers₃ p} {X₁ : Scheme.{0}} {f₁ : X₁ ⟶ UnitarySimilitudeShimura.Sp R₁}
  {φ₁ : R₁ →+* Ω}
def ptG (ψ : R₀ →+* R₁) (a : X₁ ⟶ X) (h1 : ι₁.comp ψ = ι) (h2 : a ≫ f = f₁ ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ) :
    TestObjectOverScheme ι₁ f₁ ⥤ TestObjectOverScheme ι f where
  obj c := Functor.Elements.mk (F := pt ι f) (obj := c.1) ⟨c.2.1 ≫ a, by
    rw [Category.assoc, h2, ← Category.assoc, c.2.2]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc, h1]⟩
  map {c c'} m := ⟨m.1, Subtype.ext (by
    have h : c'.2.1 = Spec.map (CommRingCat.ofHom m.1.g) ≫ c.2.1 :=
      (congrArg Subtype.val m.2).symm.trans (pt_map ι₁ f₁ m.1 c.2)
    change Spec.map (CommRingCat.ofHom m.1.g) ≫ c.2.1 ≫ a = c'.2.1 ≫ a
    rw [h, Category.assoc])⟩
  map_id _ := Functor.Elements.Hom.ext rfl
  map_comp _ _ := Functor.Elements.Hom.ext rfl
def schemeMapPullbackDatum (J : Emb ι φ₀) (J₁ : Emb ι₁ φ₁) (ψ : R₀ →+* R₁) (a : X₁ ⟶ X) (a' : GeometricFibre₂ f₁ φ₁ ⟶ GeometricFibre₂ f φ₀)
    (h1 : ι₁.comp ψ = ι) (hj : J₁.j = J.j) (h2 : a ≫ f = f₁ ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ)
    (h3 : a' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a) (h4 : a' ≫ pullback.snd _ _ = pullback.snd _ _) :
    EtalePullbackDatum J J₁ (ptG ψ a h1 h2) a' where
  B c := 𝟙 (UnitarySimilitudeShimura.Sp (TestRingInvertP c.1))
  iso c := IsIso.id _
  y c := by
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, h3, ← Category.assoc]
      refine (pullback.lift_fst _ _ _).trans ?_
      rw [show EtaleSheafToFunctor.y J₁ c ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _, Category.assoc]
      rfl
    · rw [Category.assoc, h4]
      refine (pullback.lift_snd _ _ _).trans ?_
      rw [show EtaleSheafToFunctor.y J₁ c ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _, hj]
      rfl
  nat a := by
    rw [Category.id_comp, Category.comp_id]
    rfl
end

theorem eqv {α : AlT p} (h : CechResolutionComparison.Char α) {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
    (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) {φ₀ : R₀ →+* Qb} (J : EtaleSheafToFunctor.Emb ι φ₀) (g : Fix ι) (σ : Qb →+* Qb)
    (hσ : σ.comp φ₀ = φ₀) (hj : J.j.comp σ = (EtaleSheafToFunctor.galoisActionAwayP g.1).comp J.j) (i n : ℕ) (x) :
    α f J i n (EtaleCohomologyModPower.pb (UnitarySimilitudeShimura.galMap f φ₀ σ) x) = ZModPowCohomology.act ι f g i n (α f J i n x) := by
  obtain ⟨_, _, _, u, w, h1, h2, h3⟩ := h f J n
  rw [h1 i (EtaleCohomologyModPower.pb _ x), h1 i x]
  exact pull_eq (twD J g σ hσ hj) u u w w (𝟙 _) (fun _ _ => rfl) h2 h2 h3 h3 x

theorem fn {α : AlT p} (h : CechResolutionComparison.Char α) {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁] {ι : R₀ →+* PadicComplexIntegers₃ p}
    {ι₁ : R₁ →+* PadicComplexIntegers₃ p} {X X₁ : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (f₁ : X₁ ⟶ UnitarySimilitudeShimura.Sp R₁) {φ₀ : R₀ →+* Qb}
    {φ₁ : R₁ →+* Qb} (J : EtaleSheafToFunctor.Emb ι φ₀) (J₁ : EtaleSheafToFunctor.Emb ι₁ φ₁) (ψ : R₀ →+* R₁) (a : X₁ ⟶ X)
    (a' : EtaleSheafToFunctor.GeometricFibre₂ f₁ φ₁ ⟶ EtaleSheafToFunctor.GeometricFibre₂ f φ₀) (h1 : ι₁.comp ψ = ι) (hj : J₁.j = J.j) (h2 : a ≫ f = f₁ ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ)
    (h3 : a' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ a) (h4 : a' ≫ pullback.snd _ _ = pullback.snd _ _)
    (i n : ℕ) (x) (h0 : α f J i n x = 0) : α f₁ J₁ i n (EtaleCohomologyModPower.pb a' x) = 0 := by
  obtain ⟨_, _, _, u, w, e1, e2, e3⟩ := h f J n
  obtain ⟨_, _, _, u₁, w₁, e1', e2', e3'⟩ := h f₁ J₁ n
  rw [e1' i (EtaleCohomologyModPower.pb a' x), pull_eq (schemeMapPullbackDatum J J₁ ψ a a' h1 hj h2 h3 h4) u u₁ w w₁ (𝟙 _) (fun _ _ => rfl)
    e2 e2' e3 e3' x, ← e1 i x, h0, map_zero]
end EtalePullbackFunctoriality
end EtaleSheafToFunctor
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite PadicHodge CharactersWithLocalConditions

namespace PerfectRingCohomology
noncomputable section
namespace EtaleSheafToFunctor
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀} {Ω : Type} [CommRing Ω] {φ₀ : R₀ →+* Ω} (J : Emb ι φ₀)

theorem ext_mk₀₂ {C : Type*} [Category C] [Abelian C] [HasExt.{2} C] {A B D E : C} {i : ℕ}
    (y : Ext.{2} A B i) (g : B ⟶ D) (g' : D ⟶ E) :
    (y.comp (Ext.mk₀ g) (add_zero i)).comp (Ext.mk₀ g') (add_zero i) = y.comp (Ext.mk₀ (g ≫ g')) (add_zero i) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

def αf (i n : ℕ) (x : Ext (EtaleCohomologyTheory.one ℤ_[p] (GeometricFibre₂ f φ₀)) ((EtaleCohomologyTheory.cst ℤ_[p] _).obj (ZModPowModule p n)) i) : ZModPowCohomology ι f i n :=
  (Ext.mk₀ (u J ℤ_[p])).comp ((x.mapExactFunctor (Phi f J ℤ_[p])).comp (Ext.mk₀ (w J n)) (add_zero i)) (zero_add i)

theorem αf_post (i n : ℕ) (x : Ext (EtaleCohomologyTheory.one ℤ_[p] (GeometricFibre₂ f φ₀)) ((EtaleCohomologyTheory.cst ℤ_[p] _).obj (ZModPowModule p n)) i) {F' : Fab (TestObjectOverScheme ι f)}
    (g : (ab ℤ_[p]).obj (CategoryOfElements.π (pt ι f) ⋙ Lam p n) ⟶ F') :
    (αf J i n x).comp (Ext.mk₀ g) (add_zero i) = (Ext.mk₀ (u J ℤ_[p])).comp
      ((x.mapExactFunctor (Phi f J ℤ_[p])).comp (Ext.mk₀ (w J n ≫ g)) (add_zero i)) (zero_add i) := by
  rw [αf, Ext.comp_assoc_of_third_deg_zero, ext_mk₀₂]

theorem αf_add (i n : ℕ) (x y : Ext (EtaleCohomologyTheory.one ℤ_[p] (GeometricFibre₂ f φ₀)) ((EtaleCohomologyTheory.cst ℤ_[p] _).obj (ZModPowModule p n)) i) :
    αf J i n (x + y) = αf J i n x + αf J i n y := by
  rw [αf, αf, αf, Ext.mapExactFunctor_add, Ext.add_comp, Ext.comp_add]
  rfl

theorem αf_smul (i n : ℕ) (r : ℤ_[p]) (x : Ext (EtaleCohomologyTheory.one ℤ_[p] (GeometricFibre₂ f φ₀)) ((EtaleCohomologyTheory.cst ℤ_[p] _).obj (ZModPowModule p n)) i) :
    αf J i n (r • x) = r • αf J i n x := by
  change _ = (αf J i n x).comp (Ext.mk₀ ((ab ℤ_[p]).map (r • 𝟙 (CategoryOfElements.π (pt ι f) ⋙ Lam p n))))
    (add_zero i)
  rw [αf_post, ← constantSheafComparison_smul, αf, Ext.smul_eq_comp_mk₀, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ext_mk₀₂]

def alpha : AlT p := fun {_} _ {_} {_} f {_} J i n =>
  { toFun := αf J i n
    map_add' := αf_add J i n
    map_smul' := αf_smul J i n }

theorem alpha_char : CechResolutionComparison.Char (alpha (p := p)) := by
  intro R₀ _ ι X f φ₀ J n
  exact ⟨inferInstance, inferInstance, inferInstance, u J ℤ_[p], w J n, fun i x => rfl,
    fun c U s => u_of J ℤ_[p] c U s, fun c U s m => w_cs J n c U s m⟩

theorem alpha_red {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
    {φ₀ : R₀ →+* Qb} (J : Emb ι φ₀) (i n m : ℕ) (h : m ≤ n) (x : EtaleCohomologyModPower p (GeometricFibre₂ f φ₀) i n) :
    ZModPowCohomology.r ι f i h (alpha f J i n x) =
      alpha f J i m (x.comp (Ext.mk₀ ((EtaleCohomologyTheory.cst ℤ_[p] _).map (ZModPowModule.r h))) (add_zero i)) := by
  change (αf J i n x).comp (Ext.mk₀ ((ab ℤ_[p]).map (Functor.whiskerLeft _ (Lam.r h)))) (add_zero i) =
    αf J i m _
  rw [αf_post, ← comparison_comm_reduction, αf, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ext_mk₀₂]

theorem alpha_mul {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
    {φ₀ : R₀ →+* Qb} (J : Emb ι φ₀) (i n : ℕ) (x : EtaleCohomologyModPower p (GeometricFibre₂ f φ₀) i n) (k l : ℕ) (h : i + k = l)
    (z : Ext (cZ p _ n) (cZ p _ n) k) (hx : alpha f J i n x = 0) : alpha f J l n (x.comp z h) = 0 := by
  change αf J l n (x.comp z h) = 0
  change αf J i n x = 0 at hx
  rw [αf, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero,
    ← Ext.mk₀_id_comp ((z.mapExactFunctor (Phi f J ℤ_[p])).comp (Ext.mk₀ (w J n)) (add_zero k)),
    ← IsIso.hom_inv_id (w J n), ← Ext.mk₀_comp_mk₀_assoc, ← Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc (Ext.mk₀ (u J ℤ_[p])) _ _ (zero_add i) h (by omega)]
  rw [αf] at hx
  rw [hx]
  exact Ext.zero_comp (C := Fab (TestObjectOverScheme ι f)) (ZZ (TestObjectOverScheme ι f)) _ _ _ _

theorem alpha_isCompatibleComparison : IsCompatibleComparison (alpha (p := p)) where
  red := by
    intro R₀ _ ι X f φ₀ J i n m h x
    exact alpha_red f J i n m h x
  eqv := by
    intro R₀ _ ι X f φ₀ J g σ hσ hj i n x
    exact EtalePullbackFunctoriality.eqv alpha_char f J g σ hσ hj i n x
  mul := by
    intro R₀ _ ι X f φ₀ J i n x k l h z hx
    exact alpha_mul f J i n x k l h z hx
  fn := by
    intro R₀ R₁ _ _ ι ι₁ X X₁ f f₁ φ₀ φ₁ J J₁ ψ a a' h1 hj h2 h3 h4 i n x h0
    exact EtalePullbackFunctoriality.fn alpha_char f f₁ J J₁ ψ a a' h1 hj h2 h3 h4 i n x h0
end EtaleSheafToFunctor
end
end PerfectRingCohomology

end
