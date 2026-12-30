import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.SheafOfUnits
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y Z : SmallScheme₂}
lemma gm_epi {F G : Sh ℤ Y} (a : F ⟶ G) (H : ∀ (U : Y.Etale) (s : G.obj.obj (op U)) (y : U.left),
    ∃ (V : Y.Etale) (g : V ⟶ U) (r : F.obj.obj (op V)), y ∈ Set.range g.left ∧
      a.hom.app (op V) r = G.obj.map g.op s) : Epi a := by
  rw [← Sheaf.isLocallySurjective_iff_epi']
  refine ⟨fun {U} s => ?_⟩
  choose V g r hy hr using H U s
  refine Y.smallEtaleTopology.superset_covering ?_ ((Scheme.ofArrows_mem_smallEtaleTopology_iff g).2 ?_)
  · rintro W k ⟨_, k', _, ⟨y⟩, rfl⟩
    refine ⟨F.obj.map k'.op (r y), ?_⟩
    have n : a.hom.app (op W) (F.obj.map k'.op (r y)) = G.obj.map k'.op (a.hom.app (op (V y)) (r y)) :=
      congrArg (fun φ => φ.hom (r y)) (a.hom.naturality k'.op)
    rw [n, hr, op_comp, Functor.map_comp]; rfl
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨x, hy x⟩
lemma gm_inj {F G : Sh ℤ Y} (a : F ⟶ G) [Mono a] (V : Y.Etale) : Function.Injective (a.hom.app (op V)) := by
  have h1 : Mono ((sheafToPresheaf _ _).map a) := inferInstance
  have h2 : Mono a.hom := h1
  have h3 := (NatTrans.mono_iff_mono_app a.hom).1 h2 (op V)
  exact (ModuleCat.mono_iff_injective _).1 h3
lemma gm_exact (S : ShortComplex (Sh ℤ Y)) (H : ∀ (U : Y.Etale) (s : S.X₂.obj.obj (op U)),
    S.g.hom.app (op U) s = 0 → ∀ y : U.left, ∃ (V : Y.Etale) (g : V ⟶ U) (r : S.X₁.obj.obj (op V)),
      y ∈ Set.range g.left ∧ S.f.hom.app (op V) r = S.X₂.obj.map g.op s) : S.Exact := by
  rw [S.exact_iff_epi_kernel_lift]
  refine gm_epi _ fun U s y => ?_
  have hz : S.g.hom.app (op U) ((kernel.ι S.g).hom.app (op U) s) = 0 :=
    congrArg (fun φ : kernel S.g ⟶ S.X₃ => (φ.hom.app (op U)).hom s) (kernel.condition S.g)
  obtain ⟨V, g, r, hy, hr⟩ := H U _ hz y
  refine ⟨V, g, r, hy, gm_inj (kernel.ι S.g) V ?_⟩
  have h1 : (kernel.ι S.g).hom.app (op V) ((kernel.lift S.g S.f S.zero).hom.app (op V) r) = S.f.hom.app (op V) r :=
    congrArg (fun φ : S.X₁ ⟶ S.X₂ => (φ.hom.app (op V)).hom r) (kernel.lift_ι S.g S.f S.zero)
  have h2 := congrArg (fun φ => φ.hom s) ((kernel.ι S.g).hom.naturality g.op)
  exact h1.trans (hr.trans h2.symm)
theorem gm_root_local {V : SmallScheme₂} {m : ℕ} (hm : m ≠ 0) {ζ : Γ(V, ⊤)} (h : Prim m ζ) (s : Γ(V, ⊤)) (hs : s ^ m = 1)
    (v : V) : ∃ (W : V.Opens) (i : ℕ), v ∈ W ∧ fn W.ι s = fn W.ι (ζ ^ i) := by
  let φ := (V.presheaf.germ ⊤ v trivial).hom
  have hz : ∏ i ∈ Finset.range m, φ (s - ζ ^ i) = 0 := by rw [← map_prod, gm_prim_zero hm h hs, map_zero]
  have hex : ∃ i ∈ Finset.range m, ¬ IsUnit (φ (s - ζ ^ i)) := by
    by_contra! hc
    have := Finset.prod_induction _ IsUnit (fun a b => IsUnit.mul) isUnit_one hc
    rw [hz] at this
    exact not_isUnit_zero this
  obtain ⟨i, hi, hni⟩ := hex
  have hi' := Finset.mem_range.1 hi
  let t := ∏ j ∈ (Finset.range m).erase i, (s - ζ ^ j)
  have ht : IsUnit (φ t) := by
    rw [map_prod]
    refine Finset.prod_induction _ IsUnit (fun a b => IsUnit.mul) isUnit_one (fun j hj => ?_)
    obtain ⟨hji, hj'⟩ := Finset.mem_erase.1 hj
    by_contra hn
    have h1 := IsLocalRing.nonunits_add (a := φ (s - ζ ^ j)) (b := - φ (s - ζ ^ i)) hn
      (by rw [mem_nonunits_iff, IsUnit.neg_iff]; exact hni)
    apply h1
    have e : φ (s - ζ ^ j) + - φ (s - ζ ^ i) = φ (ζ ^ i - ζ ^ j) := by rw [← map_neg, ← map_add]; congr 1; ring
    rw [e]
    exact (gm_prim_sub hm h hi' (Finset.mem_range.1 hj') (Ne.symm hji)).map φ
  let W := V.basicOpen t
  have hv : v ∈ W := (Scheme.mem_basicOpen_top _ _ _).2 ht
  refine ⟨W, i, hv, ?_⟩
  have h1 : W.toScheme.basicOpen (fn W.ι t) = ⊤ := by
    rw [← Scheme.preimage_basicOpen_top, Scheme.Opens.ι_preimage_self]
  have hu : IsUnit (fn W.ι t) :=
    RingedSpace.isUnit_of_isUnit_germ W.toScheme.toLocallyRingedSpace.toRingedSpace ⊤ _
      (fun x _ => (Scheme.mem_basicOpen_top _ _ _).1 (by rw [h1]; trivial))
  have h2 : (s - ζ ^ i) * t = 0 := by
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => s - ζ ^ j) hi).trans (gm_prim_zero hm h hs)
  have h3 : fn W.ι (s - ζ ^ i) * fn W.ι t = 0 := by rw [← gm_fn_mul, h2]; exact map_zero _
  have h4 := hu.mul_left_eq_zero.1 h3
  rw [fn, map_sub, sub_eq_zero] at h4
  exact h4
lemma gm_zsmul {V : Y.Etale} (n : ℕ) (a : (GmPre Y).obj (op V)) : unitOfSection ((n : ℤ) • a) = unitOfSection a ^ n := by
  rw [natCast_zsmul]; rfl
theorem kummer_epi_smul_id_Gm {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) : Epi ((m : ℤ) • 𝟙 (Gm Y)) := by
  refine gm_epi _ fun U s y => ?_
  obtain ⟨Z, q, hq, z, hy, hz⟩ := kummer_exists_etale_pow_eq_gmMap (unitOfSection s) hm (gm_prim_m hm (h.fn (eh U))) y
  refine ⟨Scheme.Etale.mk (q ≫ eh U), etaleHomMk q rfl, unitsPresheafMk z, hy, ?_⟩
  refine (gm_smul_app _ _ _).trans (congrArg unitsPresheafMk ?_)
  have e := gm_zsmul (V := Scheme.Etale.mk (q ≫ eh U)) m (unitsPresheafMk z)
  exact e.trans hz
set_option backward.isDefEq.respectTransparency false in
theorem kummerSequence_exact {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) : (kummerSequence hm h).Exact := by
  refine gm_exact _ fun U s hs y => ?_
  have h0 : unitOfSection s ^ m = 1 := (gm_zsmul m s).symm.trans (congrArg unitOfSection ((gm_smul_app _ _ _).symm.trans hs))
  have h1 : (unitOfSection s : Γ(U.left, ⊤)) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, h0]; rfl
  obtain ⟨W, i, hv, he⟩ := gm_root_local hm (h.fn (eh U)) _ h1 y
  let V : Y.Etale := Scheme.Etale.mk (W.ι ≫ eh U)
  let g : V ⟶ U := etaleHomMk W.ι rfl
  let e₀ : V ⟶ top Y := (topTerm Y).from V
  have he₀ : e₀.left = W.ι ≫ eh U := (Category.comp_id _).symm.trans (e_w e₀)
  let M := ModuleCat.of ℤ (ZMod m)
  let x := ((cstAdj ℤ Y).unit.app M).hom (((i : ℤ)) : ZMod m)
  refine ⟨V, g, ((cst ℤ Y).obj M).obj.map e₀.op x, ?_, ?_⟩
  · obtain ⟨w, rfl⟩ : ∃ w : W, W.ι w = y := ⟨⟨y, hv⟩, rfl⟩
    exact ⟨w, rfl⟩
  · have n : (gmRoot hm h).hom.app (op V) (((cst ℤ Y).obj M).obj.map e₀.op x) =
        (Gm Y).obj.map e₀.op ((gmRoot hm h).hom.app (op (top Y)) x) :=
      congrArg (fun φ => φ.hom x) ((gmRoot hm h).hom.naturality e₀.op)
    have a : (gmRoot hm h).hom.app (op (top Y)) x = (gmRootΓ hm h).hom (((i : ℤ)) : ZMod m) := by
      have := gmRoot_adj hm h
      rw [Adjunction.homEquiv_unit] at this
      exact congrArg (fun φ => φ.hom (((i : ℤ)) : ZMod m)) this
    refine n.trans ?_
    rw [a]
    refine congrArg unitsPresheafMk (?_ : gmMap e₀.left (unitOfSection (V := top Y) ((gmRootΓ hm h).hom (((i : ℤ)) : ZMod m))) = gmMap W.ι (unitOfSection s))
    rw [gmRootΓ_apply, he₀]
    apply Units.ext
    show fn (W.ι ≫ eh U) ((gmU hm h ^ (i : ℤ) : (Γ(Y, ⊤))ˣ) : Γ(Y, ⊤)) = fn W.ι (unitOfSection s : Γ(U.left, ⊤))
    rw [zpow_natCast, Units.val_pow_eq_pow_val, gmU_val, gm_fn_comp, gm_fn_pow, he, gm_fn_pow]
theorem gmRoot_mono_field {Ω : Type} [Field Ω] [IsSepClosed Ω] {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Sp Ω, ⊤)} (h : Prim m ζ) :
    Mono (gmRoot hm h) := by
  have : (cst ℤ (Sp Ω)).IsEquivalence := cst_isEquivalence
  have hr : Mono (gmRootΓ hm h) := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro i hi
    have : NeZero m := ⟨hm⟩
    have h1 := gmRootΓ_apply hm h (i.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hi] at h1
    have h2 : ζ ^ i.val = 1 := by
      have := congrArg Units.val h1
      rw [zpow_natCast, Units.val_pow_eq_pow_val] at this
      exact this.symm
    by_contra hne
    have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun e => hne ((ZMod.val_eq_zero i).1 e))
    have h3 := h.2 _ hpos (ZMod.val_lt i)
    rw [h2, sub_self] at h3
    have h4 : IsUnit (0 : Ω) := by simpa using h3.map (Scheme.ΓSpecIso (.of Ω)).hom.hom
    exact not_isUnit_zero h4
  constructor
  intro T b c e
  let F := cst ℤ (Sp Ω)
  let e₀ := F.objObjPreimageIso T
  suffices hs : e₀.hom ≫ b = e₀.hom ≫ c from (cancel_epi _).1 hs
  obtain ⟨b', hb⟩ := F.map_surjective (e₀.hom ≫ b)
  obtain ⟨c', hc⟩ := F.map_surjective (e₀.hom ≫ c)
  have hbc : b' ≫ gmRootΓ hm h = c' ≫ gmRootΓ hm h := by
    rw [← gmRoot_adj hm h, ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
    congr 1
    show F.map b' ≫ _ = F.map c' ≫ _
    rw [hb, hc, Category.assoc, Category.assoc, e]
  rw [← hb, ← hc, (cancel_mono _).1 hbc]
theorem kummer_mono_gmRoot {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) : Mono (gmRoot hm h) := by
  refine mono_of_small _ fun x _ => ?_
  have := gmRoot_mono_field hm (h.fn x.x)
  have h2 : Mono ((pb ℤ x.x).map (gmRoot hm h) ≫ unitsSheafPullbackMap x.x) := by
    rw [← gmRoot_nat hm h x.x]
    have i1 : Mono ((constantSheafPullbackIso ℤ x.x).hom.app (ModuleCat.of ℤ (ZMod m))) :=
      (inferInstance : IsIso ((constantSheafPullbackIso ℤ x.x).hom.app (ModuleCat.of ℤ (ZMod m)))).mono_of_iso
    exact mono_comp _ _
  exact mono_of_mono _ (unitsSheafPullbackMap x.x)
theorem kummerSequence_shortExact {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) : (kummerSequence hm h).ShortExact :=
  { exact := kummerSequence_exact hm h, mono_f := kummer_mono_gmRoot hm h, epi_g := kummer_epi_smul_id_Gm hm h }
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y Z : SmallScheme₂}
theorem connecting_comp_comm_of_comp {Λ : Type} [CommRing Λ] {A₁ A₃ B₁ B₃ : D Λ X} {L₁ L₃ : D Λ Y} (f : X ⟶ Y)
    (C₁ : DerivedArrowOver (𝟙 X) 1 A₁ A₃) (C' : DerivedArrowOver (𝟙 X) 1 B₁ B₃) (C₂ : DerivedArrowOver (𝟙 Y) 1 L₁ L₃) (t₁ : DerivedArrowOver (𝟙 X) 0 A₁ B₁)
    (t₃ : DerivedArrowOver (𝟙 X) 0 A₃ B₃) (u₁ : DerivedArrowOver f 0 B₁ L₁) (u₃ : DerivedArrowOver f 0 B₃ L₃) (hE : C'.comp u₃ f 1 = u₁.comp C₂ f 1)
    (hN : t₁.comp C' (𝟙 X) 1 = C₁.comp t₃ (𝟙 X) 1) :
    C₁.comp (t₃.comp u₃ f 0) f 1 = (t₁.comp u₁ f 0).comp C₂ f 1 :=
  calc _ = (C₁.comp t₃ (𝟙 X) 1).comp u₃ f 1 :=
          (DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega)).symm
      _ = (t₁.comp C' (𝟙 X) 1).comp u₃ f 1 := by rw [hN]
      _ = t₁.comp (C'.comp u₃ f 1) f 1 :=
          DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (by omega) (by omega) (by omega)
      _ = t₁.comp (u₁.comp C₂ f 1) f 1 := by rw [hE]
      _ = _ := (DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega)).symm
theorem triangle_arrow_ofSES_of_map {Λ : Type} [CommRing Λ] {S₁ : ShortComplex (Sh Λ X)} {S₂ : ShortComplex (Sh Λ Y)}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : X ⟶ Y) (τ₁ : (pb Λ f).obj S₂.X₁ ⟶ S₁.X₁)
    (τ₂ : (pb Λ f).obj S₂.X₂ ⟶ S₁.X₂) (τ₃ : (pb Λ f).obj S₂.X₃ ⟶ S₁.X₃)
    (c₁ : (pb Λ f).map S₂.f ≫ τ₂ = τ₁ ≫ S₁.f) (c₂ : (pb Λ f).map S₂.g ≫ τ₃ = τ₂ ≫ S₁.g) :
    Tri.Arr (Tri.ofSES h₁) (Tri.ofSES h₂) f (DerivedArrowOver.ofSh τ₁) (DerivedArrowOver.ofSh τ₂) (DerivedArrowOver.ofSh τ₃) := by
  refine ⟨?_, ?_, ?_⟩
  · show (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map S₁.f)).comp _ f 0 = _
    show _ = (DerivedArrowOver.ofSh τ₂).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map S₂.f)) f 0
    rw [ofD_map_comp_ofSh, ofSh_comp_ofD_map, c₁]
  · show (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map S₁.g)).comp _ f 0 = _
    show _ = (DerivedArrowOver.ofSh τ₃).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map S₂.g)) f 0
    rw [ofD_map_comp_ofSh, ofSh_comp_ofD_map, c₂]
  · have h' := h₂.map_of_exact (pb Λ f)
    let ψ : S₂.map (pb Λ f) ⟶ S₁ := { τ₁ := τ₁, τ₂ := τ₂, τ₃ := τ₃, comm₁₂ := c₁.symm, comm₂₃ := c₂.symm }
    have N := ShortComplex.ShortExact.extClass_naturality h' h₁ ψ
    have E := extEquiv_map f h₂.extClass
    have M : h₂.extClass.mapExactFunctor (pb Λ f) = h'.extClass := by rw [Ext.mapExactFunctor_extClass]
    have E1 : extEquiv ((pb Λ f).obj S₂.X₃) ((pb Λ f).obj S₂.X₁) 1 (h₂.extClass.mapExactFunctor (pb Λ f)) =
        (Tri.ofSES h').c := by rw [M]; exact extEquiv_extClass h'
    rw [E1, extEquiv_extClass h₂] at E
    have N' := congrArg (extEquiv _ _ 1) N
    rw [extEquiv_comp, extEquiv_comp, extEquiv_extClass h', extEquiv_extClass h₁, extEquiv_mk₀, extEquiv_mk₀] at N'
    have e₁ : DerivedArrowOver.ofSh τ₁ = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map τ₁)).comp (DerivedArrowOver.ofSh (𝟙 _)) f 0 := by
      rw [ofD_map_comp_ofSh, Category.id_comp]
    have e₃ : DerivedArrowOver.ofSh τ₃ = (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map τ₃)).comp (DerivedArrowOver.ofSh (𝟙 _)) f 0 := by
      rw [ofD_map_comp_ofSh, Category.id_comp]
    rw [e₁, e₃]
    exact connecting_comp_comm_of_comp _ _ _ _ _ _ _ _ E N'
def kummerTriangle {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) :
    Tri ((singleTerm₂ ℤ Y).obj ((cst ℤ Y).obj (ModuleCat.of ℤ (ZMod m)))) ((singleTerm₂ ℤ Y).obj (Gm Y)) ((singleTerm₂ ℤ Y).obj (Gm Y)) :=
  Tri.ofSES (kummerSequence_shortExact hm h)
theorem kummerTriangle_arrow_pullback {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) (f : X ⟶ Y) :
    Tri.Arr (kummerTriangle hm (h.fn f)) (kummerTriangle hm h) f (DerivedArrowOver.cst f (ModuleCat.of ℤ (ZMod m))) (DerivedArrowOver.ofSh (unitsSheafPullbackMap f))
      (DerivedArrowOver.ofSh (unitsSheafPullbackMap f)) :=
  triangle_arrow_ofSES_of_map (kummerSequence_shortExact hm (h.fn f)) (kummerSequence_shortExact hm h) f ((constantSheafPullbackIso ℤ f).hom.app (ModuleCat.of ℤ (ZMod m))) (unitsSheafPullbackMap f) (unitsSheafPullbackMap f)
    (gmRoot_nat hm h f).symm (by
      show (pb ℤ f).map ((m : ℤ) • 𝟙 (Gm Y)) ≫ unitsSheafPullbackMap f = unitsSheafPullbackMap f ≫ ((m : ℤ) • 𝟙 (Gm X))
      rw [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id])
end EtaleCohomologyTheory
end
end
