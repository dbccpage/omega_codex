import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.DeckTransformations
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.GlobalSections
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y Z : SmallScheme₂}
@[simp] lemma gm_fn_comp (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  rw [fn, Scheme.Hom.comp_appTop]; rfl
@[simp] lemma gm_fn_id (t : Γ(X, ⊤)) : fn (𝟙 X) t = t := by simp [fn]
lemma gm_fn_mul (a : X ⟶ Y) (s t : Γ(Y, ⊤)) : fn a (s * t) = fn a s * fn a t := map_mul a.appTop.hom s t
lemma gm_fn_one (a : X ⟶ Y) : fn a (1 : Γ(Y, ⊤)) = 1 := map_one a.appTop.hom
lemma gm_fn_pow (a : X ⟶ Y) (s : Γ(Y, ⊤)) (n : ℕ) : fn a (s ^ n) = fn a s ^ n := map_pow a.appTop.hom s n
theorem gm_rep (T : SmallScheme₂) (s : Γ(T, ⊤)) : ∃! a : T ⟶ Sp (Polynomial ℤ),
    fn a ((Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv Polynomial.X) = s := by
  obtain ⟨a, ⟨-, h⟩, u⟩ := isA1_spec ℤ T (specZIsTerminal.from T) (fun _ => s)
  refine ⟨a, h (), fun b hb => u b ⟨specZIsTerminal.hom_ext _ _, fun _ => hb⟩⟩
instance gm_sub : Scheme.etaleTopology.{0}.Subcanonical :=
  .of_le (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
theorem gm_arrows₀ {U : SmallScheme₂} {I : Type} {Z : I → SmallScheme₂} (f : ∀ i, Z i ⟶ U) [∀ i, Etale (f i)]
    (hc : ∀ u : U, ∃ i, u ∈ Set.range (f i)) (x : ∀ i, Γ(Z i, ⊤))
    (hx : ∀ i j (T : SmallScheme₂) (a : T ⟶ Z i) (b : T ⟶ Z j), a ≫ f i = b ≫ f j → fn a (x i) = fn b (x j)) :
    ∃! t : Γ(U, ⊤), ∀ i, fn (f i) t = x i := by
  let 𝒰 : Scheme.Cover (Scheme.precoverage @Etale) U := Scheme.Cover.mkOfCovers I Z f
    (fun u => by obtain ⟨i, y, hy⟩ := hc u; exact ⟨i, y, hy⟩) inferInstance
  have hS : Sieve.ofArrows Z f ∈ Scheme.etaleTopology U := 𝒰.mem_grothendieckTopology
  have sh : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj (Sp (Polynomial ℤ))) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have H : (Presieve.ofArrows Z f).IsSheafFor (yoneda.obj (Sp (Polynomial ℤ))) :=
    sh.isSheafFor _ hS
  rw [Presieve.isSheafFor_arrows_iff] at H
  set τ := (Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv Polynomial.X with hτ
  choose r hr ru using fun (T : SmallScheme₂) (s : Γ(T, ⊤)) => gm_rep T s
  obtain ⟨t, ht, u⟩ := H (fun i => r _ (x i)) (by
    intro i j T a b e
    show a ≫ r _ (x i) = b ≫ r _ (x j)
    have h1 : fn (a ≫ r _ (x i)) τ = fn a (x i) := by rw [gm_fn_comp, hr]
    have h2 : fn (b ≫ r _ (x j)) τ = fn b (x j) := by rw [gm_fn_comp, hr]
    rw [ru _ _ _ h1, ru _ _ _ h2, hx i j T a b e])
  have ht' : ∀ i, f i ≫ t = r _ (x i) := ht
  refine ⟨fn t τ, fun i => ?_, fun t' ht'' => ?_⟩
  · show fn (f i) (fn t τ) = x i
    rw [← gm_fn_comp, ht', hr]
  · have : r _ t' = t := u _ (fun i => by
      show f i ≫ r _ t' = r _ (x i)
      have h1 : fn (f i ≫ r _ t') τ = x i := by rw [gm_fn_comp, hr, ht'']
      rw [ru _ _ _ h1])
    rw [← this, hr]
lemma gm_etale {U V : Y.Etale} (a : U ⟶ V) : Etale a.left :=
  MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) (f := a.left) (g := eh V) V.prop (by rw [e_w]; exact U.prop)
theorem gm_arrows {U : Y.Etale} {I : Type} {Z : I → Y.Etale} (f : ∀ i, Z i ⟶ U)
    (hc : ∀ u : U.left, ∃ i, u ∈ Set.range (f i).left) (x : ∀ i, Γ((Z i).left, ⊤))
    (hx : ∀ i j (T : Y.Etale) (a : T ⟶ Z i) (b : T ⟶ Z j), a ≫ f i = b ≫ f j →
      fn a.left (x i) = fn b.left (x j)) :
    ∃! t : Γ(U.left, ⊤), ∀ i, fn (f i).left t = x i := by
  have := fun i => gm_etale (f i)
  refine gm_arrows₀ (fun i => (f i).left) hc x (fun i j T a b e => ?_)
  let Wp : Y.Etale := Scheme.Etale.mk (pullback.fst (f i).left (f j).left ≫ eh (Z i))
  let f₁ : Wp ⟶ Z i := etaleHomMk (pullback.fst (f i).left (f j).left) rfl
  let f₂ : Wp ⟶ Z j := etaleHomMk (pullback.snd (f i).left (f j).left) (by
    show _ = pullback.fst (f i).left (f j).left ≫ eh (Z i)
    rw [← e_w (f j), ← e_w (f i)]; exact (pullback.condition_assoc _).symm)
  have h := hx i j Wp f₁ f₂ (e_ext pullback.condition)
  have h' : fn (pullback.lift a b e) (fn (pullback.fst (f i).left (f j).left) (x i)) =
      fn (pullback.lift a b e) (fn (pullback.snd (f i).left (f j).left) (x j)) := congrArg _ h
  rw [← gm_fn_comp, ← gm_fn_comp, pullback.lift_fst, pullback.lift_snd] at h'
  exact h'
theorem gm_sep {U : Y.Etale} {I : Type} {Z : I → Y.Etale} (f : ∀ i, Z i ⟶ U)
    (hc : ∀ u : U.left, ∃ i, u ∈ Set.range (f i).left) (t t' : Γ(U.left, ⊤))
    (h : ∀ i, fn (f i).left t = fn (f i).left t') : t = t' :=
  (gm_arrows f hc (fun i => fn (f i).left t) (fun i j T a b e => by
    rw [← gm_fn_comp, ← gm_fn_comp, ← e_comp_left, ← e_comp_left, e])).unique (fun _ => rfl)
    (fun i => (h i).symm)
lemma gm_cov_pt {U : Y.Etale} {S : Sieve U} (hS : S ∈ Y.smallEtaleTopology U) (y : U.left) :
    ∃ (V : Y.Etale) (g : V ⟶ U), S g ∧ ∃ v, g.left v = y := by
  obtain ⟨ι, T, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
  have : y ∈ ⋃ i, Set.range (g i).left := by rw [hS]; trivial
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this
  exact ⟨_, g i, Sieve.ofArrows_mk _ _ i, hi⟩
theorem gm_sep_sieve {U : Y.Etale} {S : Sieve U} (hS : S ∈ Y.smallEtaleTopology U) (t t' : Γ(U.left, ⊤))
    (h : ∀ (V : Y.Etale) (g : V ⟶ U), S g → fn g.left t = fn g.left t') : t = t' := by
  choose V g hg v hv using fun y => gm_cov_pt hS y
  exact gm_sep g (fun u => ⟨u, v u, hv u⟩) t t' (fun i => h _ _ (hg i))
theorem gm_glue {U : Y.Etale} {S : Sieve U} (hS : S ∈ Y.smallEtaleTopology U)
    (y : ∀ {V : Y.Etale} (g : V ⟶ U), S g → Γ(V.left, ⊤))
    (hy : ∀ {V V' W : Y.Etale} (g : V ⟶ U) (g' : V' ⟶ U) (hg : S g) (hg' : S g') (f₁ : W ⟶ V) (f₂ : W ⟶ V'),
      f₁ ≫ g = f₂ ≫ g' → fn f₁.left (y g hg) = fn f₂.left (y g' hg')) :
    ∃ t : Γ(U.left, ⊤), ∀ (V : Y.Etale) (g : V ⟶ U) (hg : S g), fn g.left t = y g hg := by
  choose V g hg v hv using fun y => gm_cov_pt hS y
  obtain ⟨t, ht, -⟩ := gm_arrows g (fun u => ⟨u, v u, hv u⟩) (fun i => y (g i) (hg i))
    (fun i j T a b e => hy _ _ _ _ _ _ e)
  refine ⟨t, fun V' g' hg' => ?_⟩
  have := fun u => gm_etale (g u)
  have := gm_etale g'
  let W : ∀ u, Y.Etale := fun u => Scheme.Etale.mk (pullback.fst g'.left (g u).left ≫ eh V')
  let p : ∀ u, W u ⟶ V' := fun u => etaleHomMk (pullback.fst g'.left (g u).left) rfl
  let q : ∀ u, W u ⟶ V u := fun u => etaleHomMk (pullback.snd g'.left (g u).left) (by
    show _ = pullback.fst g'.left (g u).left ≫ eh V'
    rw [← e_w (g u), ← e_w g']; exact (pullback.condition_assoc _).symm)
  have e : ∀ u, p u ≫ g' = q u ≫ g u := fun u => e_ext pullback.condition
  refine gm_sep p (fun x => ?_) _ _ (fun u => ?_)
  · obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x (v (g'.left x)) (hv _).symm
    exact ⟨g'.left x, z, hz⟩
  · rw [← gm_fn_comp, ← e_comp_left, e, e_comp_left, gm_fn_comp, ht, ← hy _ _ _ _ _ _ (e u)]
def gmMap (a : X ⟶ Y) : (Γ(Y, ⊤))ˣ →* (Γ(X, ⊤))ˣ := Units.map a.appTop.hom.toMonoidHom
@[simp] lemma gmMap_val (a : X ⟶ Y) (u : (Γ(Y, ⊤))ˣ) : (gmMap a u : Γ(X, ⊤)) = fn a u := rfl
@[simp] lemma gmMap_comp (a : X ⟶ Y) (b : Y ⟶ Z) (u : (Γ(Z, ⊤))ˣ) : gmMap (a ≫ b) u = gmMap a (gmMap b u) :=
  Units.ext (by simp)
@[simp] lemma gmMap_id (u : (Γ(X, ⊤))ˣ) : gmMap (𝟙 X) u = u := Units.ext (by simp)
variable (Y) in
def GmPre : Y.Etaleᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj U := ModuleCat.of ℤ (Additive (Γ(U.unop.left, ⊤))ˣ)
  map f := ModuleCat.ofHom (MonoidHom.toAdditive (gmMap f.unop.left)).toIntLinearMap
  map_id U := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
    exact gmMap_id (Additive.toMul u)
  map_comp f g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
    exact gmMap_comp g.unop.left f.unop.left (Additive.toMul u)
def unitOfSection {V : Y.Etale} (s : (GmPre Y).obj (op V)) : (Γ(V.left, ⊤))ˣ := Additive.toMul s
def unitsPresheafMk {V : Y.Etale} (u : (Γ(V.left, ⊤))ˣ) : (GmPre Y).obj (op V) := Additive.ofMul u
@[simp] lemma unitsVal_unitsMk {V : Y.Etale} (u : (Γ(V.left, ⊤))ˣ) : unitOfSection (unitsPresheafMk u) = u := rfl
@[simp] lemma unitsMk_unitsVal {V : Y.Etale} (s : (GmPre Y).obj (op V)) : unitsPresheafMk (unitOfSection s) = s := rfl
lemma unitsVal_add {V : Y.Etale} (s t : (GmPre Y).obj (op V)) : unitOfSection (s + t) = unitOfSection s * unitOfSection t := rfl
lemma unitsVal_zero {V : Y.Etale} : unitOfSection (0 : (GmPre Y).obj (op V)) = 1 := rfl
lemma gmPre_map {V W : Y.Etale} (f : W ⟶ V) (s : (GmPre Y).obj (op V)) :
    unitOfSection (((GmPre Y).map f.op).hom s) = gmMap f.left (unitOfSection s) := rfl
theorem unit_eq_of_etale_cover {U : Y.Etale} {S : Sieve U} (hS : S ∈ Y.smallEtaleTopology U) (t t' : (Γ(U.left, ⊤))ˣ)
    (h : ∀ (V : Y.Etale) (g : V ⟶ U), S g → gmMap g.left t = gmMap g.left t') : t = t' :=
  Units.ext (gm_sep_sieve hS _ _ (fun V g hg => congrArg Units.val (h V g hg)))
theorem exists_unit_glue_of_etale_cover {U : Y.Etale} {S : Sieve U} (hS : S ∈ Y.smallEtaleTopology U)
    (y : ∀ {V : Y.Etale} (g : V ⟶ U), S g → (Γ(V.left, ⊤))ˣ)
    (hy : ∀ {V V' W : Y.Etale} (g : V ⟶ U) (g' : V' ⟶ U) (hg : S g) (hg' : S g') (f₁ : W ⟶ V) (f₂ : W ⟶ V'),
      f₁ ≫ g = f₂ ≫ g' → gmMap f₁.left (y g hg) = gmMap f₂.left (y g' hg')) :
    ∃ t : (Γ(U.left, ⊤))ˣ, ∀ (V : Y.Etale) (g : V ⟶ U) (hg : S g), gmMap g.left t = y g hg := by
  obtain ⟨a, ha⟩ := gm_glue hS (fun g hg => (y g hg).val) (fun g g' hg hg' f₁ f₂ e =>
    congrArg Units.val (hy g g' hg hg' f₁ f₂ e))
  obtain ⟨b, hb⟩ := gm_glue hS (fun g hg => ((y g hg)⁻¹).val) (fun g g' hg hg' f₁ f₂ e => by
    have := congrArg (fun u => (u⁻¹).val) (hy g g' hg hg' f₁ f₂ e)
    simp only [← map_inv] at this
    exact this)
  have hab : a * b = 1 := gm_sep_sieve hS _ _ (fun V g hg => by
    show fn g.left (a * b) = fn g.left 1
    rw [gm_fn_mul, gm_fn_one, ha V g hg, hb V g hg]; exact Units.mul_inv _)
  refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, fun V g hg => Units.ext (ha V g hg)⟩
set_option backward.isDefEq.respectTransparency false in
theorem gmPre_isSheaf : Presheaf.IsSheaf Y.smallEtaleTopology (GmPre Y) := by
  intro E U S hS x hx
  have key : ∀ e : E, ∃ t : (Γ(U.left, ⊤))ˣ, ∀ (V : Y.Etale) (g : V ⟶ U) (hg : S g),
      gmMap g.left t = unitOfSection ((x g hg).hom e) := fun e =>
    exists_unit_glue_of_etale_cover hS (fun g hg => unitOfSection ((x g hg).hom e)) (fun g g' hg hg' f₁ f₂ h => by
      have := congrArg (fun φ : E ⟶ (GmPre Y).obj _ => unitOfSection (φ.hom e)) (hx f₁ f₂ hg hg' h)
      exact this)
  choose t ht using key
  let A : E →+ (GmPre Y).obj (op U) := AddMonoidHom.mk' (fun e => unitsPresheafMk (t e)) (fun a b =>
    congrArg unitsPresheafMk (unit_eq_of_etale_cover hS (t (a + b)) (t a * t b) (fun V g hg => by
      rw [map_mul, ht _ _ _ hg, ht _ _ _ hg, ht _ _ _ hg, map_add]; rfl)))
  let T : E ⟶ (GmPre Y).obj (op U) := ModuleCat.ofHom
    { toFun := A, map_add' := A.map_add
      map_smul' := fun r a => (congrArg A (int_smul_eq_zsmul E.isModule r a)).trans (map_zsmul A r a) }
  refine ⟨T, fun V g hg => ?_, fun T' hT' => ?_⟩
  · show T ≫ (GmPre Y).map g.op = x g hg
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro e
    exact congrArg unitsPresheafMk (ht e V g hg)
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro e
    refine congrArg unitsPresheafMk (unit_eq_of_etale_cover hS (unitOfSection (T'.hom e)) (t e) (fun V g hg => ?_))
    rw [ht]
    exact congrArg (fun φ : E ⟶ (GmPre Y).obj _ => unitOfSection (φ.hom e)) (hT' g hg)
variable (Y) in
def Gm : Sh ℤ Y := ⟨GmPre Y, gmPre_isSheaf⟩
def gmSec : (Γ' ℤ Y).obj (Gm Y) ≃+ Additive (Γ(Y, ⊤))ˣ := AddEquiv.refl _
def unitsH0Equiv : EtaleHypercohomology ((singleTerm₂ ℤ Y).obj (Gm Y)) 0 ≃+ Additive (Γ(Y, ⊤))ˣ where
  toFun c := gmSec (h0Equiv (Gm Y) c)
  invFun a := (h0Equiv (Gm Y)).symm (gmSec.symm a)
  left_inv c := by simp
  right_inv a := by simp
  map_add' a b := by rw [map_add, map_add]
set_option backward.isDefEq.respectTransparency false in
def gmPush (f : X ⟶ Y) : Gm Y ⟶ (push ℤ f).obj (Gm X) :=
  ⟨{ app := fun V => ModuleCat.ofHom (MonoidHom.toAdditive (gmMap (etaleBaseChangeFst f V.unop))).toIntLinearMap
     naturality := fun V W a => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
      refine congrArg unitsPresheafMk (?_ : gmMap (etaleBaseChangeFst f W.unop) (gmMap a.unop.left (unitOfSection u)) =
        gmMap ((bcE f).map a.unop).left (gmMap (etaleBaseChangeFst f V.unop) (unitOfSection u)))
      rw [← gmMap_comp, ← gmMap_comp, etaleBaseChange_map_fst] }⟩
def unitsSheafPullbackMap (f : X ⟶ Y) : (pb ℤ f).obj (Gm Y) ⟶ Gm X := ((etalePullbackPushAdj ℤ f).homEquiv _ _).symm (gmPush f)
def gmU {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) : (Γ(Y, ⊤))ˣ := Units.ofPowEqOne ζ m h.1 hm
@[simp] lemma gmU_val {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) : (gmU hm h : Γ(Y, ⊤)) = ζ := rfl
lemma gmU_pow_eq_one {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) : gmU hm h ^ m = 1 :=
  Units.ext (by simpa using h.1)
def gmRootAdd {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) : ZMod m →+ Additive (Γ(Y, ⊤))ˣ :=
  ZMod.lift m ⟨zmultiplesHom _ (Additive.ofMul (gmU hm h)), by
    show ((m : ℤ)) • Additive.ofMul (gmU hm h) = 0
    rw [natCast_zsmul, ← ofMul_pow, gmU_pow_eq_one]; rfl⟩
def gmRootΓ {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) :
    ModuleCat.of ℤ (ZMod m) ⟶ (Γ' ℤ Y).obj (Gm Y) :=
  ModuleCat.ofHom (gmSec.symm.toAddMonoidHom.comp (gmRootAdd hm h)).toIntLinearMap
def gmRoot {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) : (cst ℤ Y).obj (ModuleCat.of ℤ (ZMod m)) ⟶ Gm Y :=
  ((cstAdj ℤ Y).homEquiv _ _).symm (gmRootΓ hm h)
lemma gm_smul_app (n : ℤ) (V : Y.Etale) (s : (GmPre Y).obj (op V)) :
    ((n • 𝟙 (Gm Y) : Gm Y ⟶ Gm Y).hom.app (op V)).hom s = n • s := rfl
lemma gmRoot_adj {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) :
    (cstAdj ℤ Y).homEquiv _ _ (gmRoot hm h) = gmRootΓ hm h := Equiv.apply_symm_apply _ _
theorem gmRoot_mul {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) :
    gmRoot hm h ≫ ((m : ℤ) • 𝟙 (Gm Y)) = 0 := by
  apply ((cstAdj ℤ Y).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, gmRoot_adj, Adjunction.homEquiv_unit]
  have z : (Γ' ℤ Y).map (0 : (cst ℤ Y).obj (ModuleCat.of ℤ (ZMod m)) ⟶ Gm Y) = 0 := rfl
  rw [z, Limits.comp_zero]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro i
  have : (m : ℤ) • gmRootAdd hm h i = 0 := by
    rw [← map_zsmul]; simp
  exact this
def kummerSequence {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) : ShortComplex (Sh ℤ Y) :=
  ShortComplex.mk (gmRoot hm h) ((m : ℤ) • 𝟙 (Gm Y)) (gmRoot_mul hm h)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace EtaleCohomologyTheory
section alg
variable {R : Type} [CommRing R] {m : ℕ} {ζ : R}
lemma gm_prim_unit (hm : m ≠ 0) (h : Prim m ζ) : IsUnit ζ :=
  IsUnit.of_pow_eq_one h.1 hm
lemma gm_prim_sub₀ (hm : m ≠ 0) (h : Prim m ζ) {i j : ℕ} (hi : i < m) (hj : j < i) : IsUnit (ζ ^ i - ζ ^ j) := by
  have e : ζ ^ i - ζ ^ j = ζ ^ j * (ζ ^ (i - j) - 1) := by
    rw [mul_sub, ← pow_add, mul_one, Nat.add_sub_cancel' hj.le]
  rw [e]
  exact ((gm_prim_unit hm h).pow j).mul (h.2 _ (by omega) (by omega))
lemma gm_prim_sub (hm : m ≠ 0) (h : Prim m ζ) {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) :
    IsUnit (ζ ^ i - ζ ^ j) := by
  rcases lt_or_gt_of_ne hij with c | c
  · have := (gm_prim_sub₀ hm h hj c).neg
    rwa [neg_sub] at this
  · exact gm_prim_sub₀ hm h hi c
theorem gm_prim_prod (hm : m ≠ 0) (h : Prim m ζ) :
    ∏ i ∈ Finset.range m, (X - C (ζ ^ i)) = (X ^ m - 1 : R[X]) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have hq : (X ^ m - 1 : R[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : R) hm
  have hp : (∏ i ∈ Finset.range m, (X - C (ζ ^ i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hd : (∏ i ∈ Finset.range m, (X - C (ζ ^ i))) ∣ (X ^ m - 1 : R[X]) := by
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => ?_) (fun i hi => ?_)
    · exact isCoprime_X_sub_C_of_isUnit_sub (gm_prim_sub hm h (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij)
    · rw [dvd_iff_isRoot]
      simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one]
      rw [← pow_mul, mul_comm, pow_mul, h.1, one_pow, sub_self]
  have hdeg : (X ^ m - 1 : R[X]).natDegree ≤ (∏ i ∈ Finset.range m, (X - C (ζ ^ i))).natDegree := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    have : (X ^ m - 1 : R[X]).natDegree ≤ m := by
      have := natDegree_X_pow_sub_C (n := m) (r := (1 : R))
      rw [map_one] at this
      exact this.le
    rw [Finset.sum_congr rfl (fun i _ => natDegree_X_sub_C _)]
    simpa using this
  exact (eq_of_monic_of_dvd_of_natDegree_le hp hq hd hdeg).symm
theorem gm_prim_zero (hm : m ≠ 0) (h : Prim m ζ) {s : R} (hs : s ^ m = 1) :
    ∏ i ∈ Finset.range m, (s - ζ ^ i) = 0 := by
  have := congrArg (eval s) (gm_prim_prod hm h)
  simpa [eval_prod, hs] using this
theorem gm_prim_m (hm : m ≠ 0) (h : Prim m ζ) : IsUnit (m : R) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have e := gm_prim_prod hm h
  rw [Finset.prod_range_succ'] at e
  have g : (∑ i ∈ Finset.range (n + 1), (X : R[X]) ^ i) * (X - 1) = X ^ (n + 1) - 1 := geom_sum_mul _ _
  have e2 : (∏ i ∈ Finset.range n, (X - C (ζ ^ (i + 1)))) * (X - 1) = ∑ i ∈ Finset.range (n + 1), (X : R[X]) ^ i * (X - 1) := by
    rw [← Finset.sum_mul, g, ← e]; simp
  have e3 : (∏ i ∈ Finset.range n, (X - C (ζ ^ (i + 1)))) = ∑ i ∈ Finset.range (n + 1), (X : R[X]) ^ i := by
    rw [← Finset.sum_mul] at e2
    have : (X - 1 : R[X]).Monic := by simpa using monic_X_sub_C (1 : R)
    exact this.isRegular.right e2
  have e4 := congrArg (eval 1) e3
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_finsetSum, eval_pow, one_pow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at e4
  rw [← e4]
  refine Finset.prod_induction _ IsUnit (fun a b => IsUnit.mul) isUnit_one (fun i hi => ?_)
  have := (h.2 (i + 1) (by omega) (by have := Finset.mem_range.1 hi; omega)).neg
  rwa [neg_sub] at this
def gm_pair (w : Rˣ) (hm : m ≠ 0) (hu : IsUnit (m : R)) : StandardEtalePair R where
  f := X ^ m - C (w : R)
  monic_f := monic_X_pow_sub_C _ hm
  g := X
  cond := by
    obtain ⟨c, hc⟩ := hu
    refine ⟨C ((c⁻¹ * w⁻¹ : Rˣ) : R) * X, - C ((w⁻¹ : Rˣ) : R), 0, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h1 : ((n + 1 : ℕ) : R) * ((c⁻¹ * w⁻¹ : Rˣ) : R) = ((w⁻¹ : Rˣ) : R) := by
      rw [← hc, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
    have h2 : C ((n + 1 : ℕ) : R) * C ((c⁻¹ * w⁻¹ : Rˣ) : R) = C ((w⁻¹ : Rˣ) : R) := by
      rw [← C_mul, h1]
    have h3 : C ((w⁻¹ : Rˣ) : R) * C (w : R) = 1 := by rw [← C_mul, Units.inv_mul, C_1]
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, pow_zero, Nat.add_sub_cancel]
    linear_combination (X ^ (n + 1)) * h2 + h3
theorem gm_pair_surj (w : Rˣ) (hm : m ≠ 0) (hu : IsUnit (m : R)) (p : PrimeSpectrum R) :
    ∃ q : PrimeSpectrum (gm_pair w hm hu).Ring,
      PrimeSpectrum.comap (algebraMap R (gm_pair w hm hu).Ring) q = p := by
  let k := p.asIdeal.ResidueField
  let K := AlgebraicClosure k
  have hK : ∀ r : R, algebraMap R K r = 0 ↔ r ∈ p.asIdeal := fun r => by
    rw [IsScalarTower.algebraMap_apply R k K, map_eq_zero_iff _ (algebraMap k K).injective]
    exact Ideal.algebraMap_residueField_eq_zero
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R K w) (Nat.pos_of_ne_zero hm)
  have hw : IsUnit (algebraMap R K w) := w.isUnit.map _
  have hxu : IsUnit x := (isUnit_pow_iff hm).1 (hx ▸ hw)
  have H : (gm_pair w hm hu).HasMap x := ⟨by simp [gm_pair, hx], by simpa [gm_pair] using hxu⟩
  let ψ := (gm_pair w hm hu).lift x H
  refine ⟨PrimeSpectrum.comap ψ.toRingHom ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  ext r
  show ψ (algebraMap R _ r) ∈ (⊥ : Ideal K) ↔ _
  rw [AlgHom.commutes, Ideal.mem_bot, hK]
theorem gm_pair_root (w : Rˣ) (hm : m ≠ 0) (hu : IsUnit (m : R)) :
    ∃ z : ((gm_pair w hm hu).Ring)ˣ, (z : (gm_pair w hm hu).Ring) ^ m = algebraMap R _ w := by
  have H := (StandardEtalePair.hasMap_X (P := gm_pair w hm hu))
  have h2 : IsUnit (aeval (gm_pair w hm hu).X (X : R[X])) := H.2
  have h1 : aeval (gm_pair w hm hu).X (X ^ m - C (w : R)) = 0 := H.1
  simp only [aeval_X, map_sub, map_pow, aeval_C, sub_eq_zero] at h1 h2
  exact ⟨h2.unit, h1⟩
end alg
variable {V : SmallScheme₂}
theorem kummer_exists_etale_pow_eq_gmMap (u : (Γ(V, ⊤))ˣ) {m : ℕ} (hm : m ≠ 0) (hu : IsUnit (m : Γ(V, ⊤))) (v : V) :
    ∃ (Z : SmallScheme₂) (q : Z ⟶ V) (_ : Etale q) (z : (Γ(Z, ⊤))ˣ), v ∈ Set.range q ∧ z ^ m = gmMap q u := by
  obtain ⟨W, hW, hv, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
  let R : Type := Γ(V, W)
  let a : Sp R ⟶ V := hW.fromSpec
  let ρ : Γ(V, ⊤) →+* R := (Scheme.ΓSpecIso (.of R)).hom.hom.comp a.appTop.hom
  let w : Rˣ := Units.map ρ.toMonoidHom u
  have hmR : IsUnit (m : R) := by simpa using hu.map ρ
  let P := gm_pair w hm hmR
  obtain ⟨z, hz⟩ := gm_pair_root w hm hmR
  let b : Sp P.Ring ⟶ Sp R := specMapOfRingHom₂ (algebraMap R P.Ring)
  have hb : Etale b := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 inferInstance
  have hρ : ∀ t : Γ(V, ⊤), (Scheme.ΓSpecIso (.of R)).inv (ρ t) = fn a t := fun t => by
    show (Scheme.ΓSpecIso (.of R)).inv ((Scheme.ΓSpecIso (.of R)).hom _) = _
    simp
  have hnat : ∀ r : R, fn b ((Scheme.ΓSpecIso (.of R)).inv r) =
      (Scheme.ΓSpecIso (.of P.Ring)).inv (algebraMap R P.Ring r) := fun r =>
    congrArg (fun f => f.hom r) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R P.Ring))).symm
  refine ⟨Sp P.Ring, b ≫ a, inferInstance, Units.map (Scheme.ΓSpecIso (.of P.Ring)).inv.hom.toMonoidHom z, ?_, ?_⟩
  · have : v ∈ Set.range a := by rw [hW.range_fromSpec]; exact hv
    obtain ⟨x, rfl⟩ := this
    obtain ⟨y, hy⟩ := gm_pair_surj w hm hmR x
    let y' : Sp P.Ring := y
    have e : b y' = x := hy
    exact ⟨y', by show a (b y') = a x; rw [e]⟩
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    show ((Scheme.ΓSpecIso (.of P.Ring)).inv (z : P.Ring)) ^ m = fn (b ≫ a) u
    rw [gm_fn_comp, ← hρ, hnat, ← map_pow]
    exact congrArg _ hz
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X Y Z : SmallScheme₂}
lemma gm_conj {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁)
    (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁) {c : C} {d : D} (b : L₁.obj c ⟶ d) :
    adj₂.homEquiv c d (α.app c ≫ b) = adj₁.homEquiv c d b ≫ (conjugateEquiv adj₁ adj₂ α).app d := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    (conjugateEquiv adj₁ adj₂ α).naturality b, ← Category.assoc, unit_conjugateEquiv]
  simp
section
variable {Λ : Type} [CommRing Λ] {f : X ⟶ Y} {F F' : Sh Λ X} {G G' : Sh Λ Y}
theorem ofD_map_comp_ofSh (a : F ⟶ F') (b : (pb Λ f).obj G ⟶ F) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)).comp (DerivedArrowOver.ofSh b) f 0 = DerivedArrowOver.ofSh (b ≫ a) := by
  have e := congr_app (pbComp_id_left Λ f (Category.id_comp f)) G
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at e
  have e' : (pbComp Λ (𝟙 X) f f (Category.id_comp f)).inv.app G ≫ (etalePullbackIdIso Λ X).hom.app ((pb Λ f).obj G) = 𝟙 _ := by
    have e2 := e.trans (Category.comp_id _)
    rw [← e2]; exact Iso.inv_hom_id_app _ _
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp _ _ (Category.id_comp f)]
  congr 1
  rw [(etalePullbackIdIso Λ X).hom.naturality_assoc b a, ← Category.assoc, e', Category.id_comp]; rfl
theorem ofSh_comp_ofD_map (a : G ⟶ G') (b : (pb Λ f).obj G' ⟶ F) :
    (DerivedArrowOver.ofSh b).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map a)) f 0 = DerivedArrowOver.ofSh ((pb Λ f).map a ≫ b) := by
  have e := congr_app (pbComp_id_right Λ f (Category.comp_id f)) G
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at e
  have e' : (pbComp Λ f (𝟙 Y) f (Category.comp_id f)).inv.app G ≫ (pb Λ f).map ((etalePullbackIdIso Λ Y).hom.app G) = 𝟙 _ := by
    have e2 := e.trans (Category.comp_id _)
    rw [← e2]; exact Iso.inv_hom_id_app _ _
  rw [DerivedArrowOver.ofD_degreeZero_single_map, DerivedArrowOver.ofSh_comp _ _ (Category.comp_id f)]
  congr 1
  rw [Functor.map_comp, Category.assoc, reassoc_of% e']
end
lemma unitsSheafPullbackMap_adj (f : X ⟶ Y) : (etalePullbackPushAdj ℤ f).homEquiv _ _ (unitsSheafPullbackMap f) = gmPush f := Equiv.apply_symm_apply _ _
lemma gmPush_app (f : X ⟶ Y) (V : Y.Etale) (s : (GmPre Y).obj (op V)) :
    unitOfSection (((gmPush f).hom.app (op V)).hom s) = gmMap (etaleBaseChangeFst f V) (unitOfSection s) := rfl
set_option backward.isDefEq.respectTransparency false in
theorem unitsSheafPullbackMap_comp' (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    (pbComp ℤ f g fg h).hom.app (Gm Z) ≫ unitsSheafPullbackMap fg = (pb ℤ f).map (unitsSheafPullbackMap g) ≫ unitsSheafPullbackMap f := by
  apply (((etalePullbackPushAdj ℤ g).comp (etalePullbackPushAdj ℤ f)).homEquiv _ _).injective
  have L : ((etalePullbackPushAdj ℤ g).comp (etalePullbackPushAdj ℤ f)).homEquiv _ _ ((pb ℤ f).map (unitsSheafPullbackMap g) ≫ unitsSheafPullbackMap f) =
      gmPush g ≫ (push ℤ g).map (gmPush f) := by
    rw [Adjunction.comp_homEquiv]
    show (etalePullbackPushAdj ℤ g).homEquiv _ _ ((etalePullbackPushAdj ℤ f).homEquiv _ _ (_ ≫ _)) = _
    rw [Adjunction.homEquiv_naturality_left, unitsSheafPullbackMap_adj, Adjunction.homEquiv_naturality_right, unitsSheafPullbackMap_adj]
  rw [L, gm_conj (etalePullbackPushAdj ℤ fg), conj_pbComp, unitsSheafPullbackMap_adj]
  refine Sheaf.hom_ext (NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun s => ?_)))
  refine congrArg unitsPresheafMk (?_ : gmMap ((etaleBaseChangeCompIso f g fg h).hom.app V.unop).left (gmMap (etaleBaseChangeFst fg V.unop) (unitOfSection s)) =
    gmMap (etaleBaseChangeFst f ((bcE g).obj V.unop)) (gmMap (etaleBaseChangeFst g V.unop) (unitOfSection s)))
  rw [← gmMap_comp, etaleBaseChangeCompIso_hom_fst, gmMap_comp]; rfl
theorem unitsSheafPullbackMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    (DerivedArrowOver.ofSh (unitsSheafPullbackMap f)).comp (DerivedArrowOver.ofSh (unitsSheafPullbackMap g)) fg 0 h = DerivedArrowOver.ofSh (unitsSheafPullbackMap fg) := by
  rw [DerivedArrowOver.ofSh_comp _ _ h, ← unitsSheafPullbackMap_comp' f g fg h]; simp
lemma gm_top_fst (f : X ⟶ Y) : (etaleBaseChangeTopIso f).inv.left ≫ etaleBaseChangeFst f (top Y) = f := by
  have h1 : (etaleBaseChangeTopIso f).inv.left ≫ eh ((bcE f).obj (top Y)) = 𝟙 X := e_w (etaleBaseChangeTopIso f).inv
  have h2 := (etaleBaseChange_isPullback f (top Y)).w
  have h3 : etaleBaseChangeFst f (top Y) = eh ((bcE f).obj (top Y)) ≫ f := by
    rw [← h2]; exact (Category.comp_id _).symm
  rw [h3]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h1).trans (Category.id_comp f))
set_option backward.isDefEq.respectTransparency false in
theorem unitsSheafPullbackMap_act (f : X ⟶ Y) (c : EtaleHypercohomology ((singleTerm₂ ℤ Y).obj (Gm Y)) 0) :
    unitsH0Equiv ((DerivedArrowOver.ofSh (unitsSheafPullbackMap f)).act c 0) = Additive.ofMul (gmMap f (Additive.toMul (unitsH0Equiv c))) := by
  show gmSec (h0Equiv (Gm X) ((DerivedArrowOver.ofSh (unitsSheafPullbackMap f)).act c 0)) = _
  rw [h0Equiv_act, unitsSheafPullbackMap_adj]
  refine congrArg Additive.ofMul (?_ : gmMap (etaleBaseChangeTopIso f).inv.left (gmMap (etaleBaseChangeFst f (top Y)) _) = _)
  rw [← gmMap_comp, gm_top_fst]; rfl
lemma gmRootΓ_apply {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) (i : ℤ) :
    unitOfSection (V := top Y) ((gmRootΓ hm h).hom (i : ZMod m)) = gmU hm h ^ i := by
  show Additive.toMul (gmRootAdd hm h (i : ZMod m)) = _
  rw [gmRootAdd, ZMod.lift_coe]
  simp
lemma gmU_fn {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) (f : X ⟶ Y) :
    gmU hm (h.fn f) = gmMap f (gmU hm h) := Units.ext rfl
set_option backward.isDefEq.respectTransparency false in
theorem gmRoot_nat {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) (f : X ⟶ Y) :
    (constantSheafPullbackIso ℤ f).hom.app (ModuleCat.of ℤ (ZMod m)) ≫ gmRoot hm (h.fn f) = (pb ℤ f).map (gmRoot hm h) ≫ unitsSheafPullbackMap f := by
  apply (((cstAdj ℤ Y).comp (etalePullbackPushAdj ℤ f)).homEquiv _ _).injective
  have L : ((cstAdj ℤ Y).comp (etalePullbackPushAdj ℤ f)).homEquiv _ _ ((pb ℤ f).map (gmRoot hm h) ≫ unitsSheafPullbackMap f) =
      gmRootΓ hm h ≫ (Γ' ℤ Y).map (gmPush f) := by
    rw [Adjunction.comp_homEquiv]
    show (cstAdj ℤ Y).homEquiv _ _ ((etalePullbackPushAdj ℤ f).homEquiv _ _ (_ ≫ _)) = _
    rw [Adjunction.homEquiv_naturality_left, unitsSheafPullbackMap_adj, Adjunction.homEquiv_naturality_right, gmRoot_adj]
  rw [L, gm_conj (cstAdj ℤ X), conj_constantSheafPullbackIso, gmRoot_adj]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro i
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  refine congrArg unitsPresheafMk (?_ : gmMap (etaleBaseChangeTopIso f).hom.left (unitOfSection (V := top X) ((gmRootΓ hm (h.fn f)).hom (k : ZMod m))) =
    gmMap (etaleBaseChangeFst f (top Y)) (unitOfSection (V := top Y) ((gmRootΓ hm h).hom (k : ZMod m))))
  rw [gmRootΓ_apply, gmRootΓ_apply, gmU_fn hm h f, ← map_zpow]
  have hh : (etaleBaseChangeTopIso f).hom.left ≫ (etaleBaseChangeTopIso f).inv.left = 𝟙 _ := by
    rw [← e_comp_left, Iso.hom_inv_id]; rfl
  have key : (etaleBaseChangeTopIso f).hom.left ≫ f = etaleBaseChangeFst f (top Y) := by
    have := gm_top_fst f
    calc (etaleBaseChangeTopIso f).hom.left ≫ f = (etaleBaseChangeTopIso f).hom.left ≫ (etaleBaseChangeTopIso f).inv.left ≫ etaleBaseChangeFst f (top Y) := by rw [this]
      _ = etaleBaseChangeFst f (top Y) := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ etaleBaseChangeFst f (top Y)) hh).trans (Category.id_comp _))
  exact (gmMap_comp (etaleBaseChangeTopIso f).hom.left f _).symm.trans (congrArg (fun a => gmMap a (gmU hm h ^ k)) key)
theorem gmRoot_pullback_comm {m : ℕ} (hm : m ≠ 0) {ζ : Γ(Y, ⊤)} (h : Prim m ζ) (f : X ⟶ Y) :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ ℤ X).map (gmRoot hm (h.fn f)))).comp (DerivedArrowOver.cst f (ModuleCat.of ℤ (ZMod m))) f 0 =
      (DerivedArrowOver.ofSh (unitsSheafPullbackMap f)).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ ℤ Y).map (gmRoot hm h))) f 0 := by
  rw [DerivedArrowOver.cst, ofD_map_comp_ofSh, ofSh_comp_ofD_map, gmRoot_nat]
end EtaleCohomologyTheory
end
end
