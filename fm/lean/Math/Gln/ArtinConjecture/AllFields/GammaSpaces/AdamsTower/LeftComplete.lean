import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
open CategoryTheory Limits Pretriangulated
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.AdamsTower
set_option backward.isDefEq.respectTransparency false

lemma exists_seq {S : ℕ → Sort*} (R : ∀ k, S k → S (k + 1) → Prop) (h : ∀ k x, ∃ y, R k x y) (x : S 0) :
    ∃ f : ∀ k, S k, f 0 = x ∧ ∀ k, R k (f k) (f (k + 1)) := by
  choose g hg using h
  exact ⟨fun k => Nat.rec x g k, rfl, fun k => hg _ _⟩

section van
variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]

def Van (Z M : C) (a : ℤ) : Prop := ∀ n, a ≤ n → ∀ φ : Z ⟶ M⟦n⟧, φ = 0

lemma Van.iso {Z M N : C} {a : ℤ} (h : Van Z M a) (e : M ≅ N) : Van Z N a := fun n hn φ =>
  zero_of_comp_mono ((shiftFunctor C n).mapIso e).inv (h n hn _)

lemma Van.iso_left {Z Z' M : C} {a : ℤ} (h : Van Z M a) (e : Z ≅ Z') : Van Z' M a := fun n hn φ =>
  zero_of_epi_comp e.hom (h n hn _)

lemma Van.shift {Z M : C} {a : ℤ} (h : Van Z M a) (k b : ℤ) (hb : a ≤ k + b) : Van Z (M⟦k⟧) b := fun n hn φ =>
  zero_of_comp_mono ((shiftFunctorAdd C k n).app M).inv (h (k + n) (by omega) _)

lemma Van.eq_zero {Z M : C} (h : Van Z M 0) (φ : Z ⟶ M) : φ = 0 :=
  zero_of_comp_mono ((shiftFunctorZero C ℤ).app M).inv (h 0 le_rfl _)
end van

variable {A : Type*} [Category* A] [Abelian A] [HasLimitsOfShape (Discrete ℕ) A] [HasExactLimitsOfShape (Discrete ℕ) A]

def familyCochainComplex (L : ℕ → CochainComplex A ℤ) : CochainComplex (Discrete ℕ ⥤ A) ℤ where
  X a := Discrete.functor fun k => (L k).X a
  d a b := Discrete.natTrans fun k => (L k.as).d a b
  shape a b h := NatTrans.ext (funext fun k => (L k.as).shape a b h)
  d_comp_d' a b c _ _ := NatTrans.ext (funext fun k => (L k.as).d_comp_d a b c)

def productCochainComplex (L : ℕ → CochainComplex A ℤ) : CochainComplex A ℤ := (Limits.lim.mapHomologicalComplex _).obj (familyCochainComplex L)

def limProj (k : ℕ) : (Limits.lim : (Discrete ℕ ⥤ A) ⥤ A) ⟶ (evaluation _ _).obj ⟨k⟩ where
  app F := limit.π F _
  naturality _ _ f := limMap_π f _

def prodProj (L : ℕ → CochainComplex A ℤ) (k : ℕ) : productCochainComplex L ⟶ L k := ((limProj k).mapHomologicalComplex _).app (familyCochainComplex L)

lemma productCochainComplex_lift {L : ℕ → CochainComplex A ℤ} {Z : CochainComplex A ℤ} (f : ∀ k, Z ⟶ L k) :
    ∃ g : Z ⟶ productCochainComplex L, ∀ k, g ≫ prodProj L k = f k := by
  refine ⟨⟨fun a => Pi.lift fun k => (f k).f a, fun a b _ => ?_⟩, fun k => ?_⟩
  · refine limit.hom_ext fun k => ?_
    simp [productCochainComplex, familyCochainComplex]
  · ext a
    exact CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π (fun k => (f k).f a) k

lemma productCochainComplex_map {L L' : ℕ → CochainComplex A ℤ} (s : ∀ k, L k ⟶ L' k) (hs : ∀ k, QuasiIso (s k)) :
    ∃ g : productCochainComplex L ⟶ productCochainComplex L', QuasiIso g ∧ ∀ k, g ≫ prodProj L' k = prodProj L k ≫ s k := by
  let u : familyCochainComplex L ⟶ familyCochainComplex L' :=
    ⟨fun a => Discrete.natTrans fun k => (s k.as).f a, fun a b _ => NatTrans.ext (funext fun k => (s k.as).comm a b)⟩
  have : QuasiIso u := (HomologicalComplex.quasiIso_iff_evaluation u).2 fun k => hs k.as
  have : (Limits.lim : (Discrete ℕ ⥤ A) ⥤ A).Additive := Functor.additive_of_preserves_binary_products _
  have h : QuasiIso ((Limits.lim.mapHomologicalComplex _).map u) := inferInstance
  exact ⟨_, h, fun k => ((limProj k).mapHomologicalComplex _).naturality u⟩

lemma productCochainComplex_ext (L : ℕ → CochainComplex A ℤ) (n : ℤ) {W : A} (x : W ⟶ (productCochainComplex L).homology n)
    (h : ∀ k, x ≫ HomologicalComplex.homologyMap (prodProj L k) n = 0) : x = 0 := by
  refine zero_of_comp_mono (((familyCochainComplex L).sc n).mapHomologyIso Limits.lim).hom (limit.hom_ext fun ⟨k⟩ => ?_)
  have e : limit.π _ _ = _ := NatTrans.app_homology (limProj (A := A) k) ((familyCochainComplex L).sc n)
  have h' : x ≫ ShortComplex.homologyMap (((familyCochainComplex L).sc n).mapNatTrans (limProj k)) = 0 := h k
  rw [e, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h', zero_comp, zero_comp]

variable [HasDerivedCategory A]
open DerivedCategory

lemma exists_weakProd (M : ℕ → DerivedCategory A) : ∃ (P : DerivedCategory A) (π : ∀ k, P ⟶ M k),
    (∀ Z (f : ∀ k, Z ⟶ M k), ∃ g, ∀ k, g ≫ π k = f k) ∧
      ∀ n W (x : W ⟶ (homologyFunctor A n).obj P), (∀ k, x ≫ (homologyFunctor A n).map (π k) = 0) → x = 0 := by
  obtain ⟨L, ⟨e⟩⟩ : ∃ L : ℕ → CochainComplex A ℤ, Nonempty (∀ k, Q.obj (L k) ≅ M k) := ⟨_, ⟨fun k => Q.objObjPreimageIso _⟩⟩
  refine ⟨Q.obj (productCochainComplex L), fun k => Q.map (prodProj L k) ≫ (e k).hom, fun Z f => ?_, fun n W x h => ?_⟩
  · obtain ⟨Z', ⟨z⟩⟩ := Functor.EssSurj.mem_essImage Q Z
    choose L' g s hs hg using fun k => left_fac (z.hom ≫ f k ≫ (e k).inv)
    obtain ⟨u, hu, hu'⟩ := productCochainComplex_map s fun k => (isIso_Q_map_iff_quasiIso _ _).1 (hs k)
    obtain ⟨v, hv⟩ := productCochainComplex_lift g
    refine ⟨z.inv ≫ Q.map v ≫ inv (Q.map u), fun k => ?_⟩
    have : Q.map v ≫ inv (Q.map u) ≫ Q.map (prodProj L k) = z.hom ≫ f k ≫ (e k).inv := by
      rw [hg, IsIso.eq_comp_inv, Category.assoc, Category.assoc, ← Q.map_comp, ← hu', ← hv]
      simp
    simp [reassoc_of% this]
  · refine zero_of_comp_mono ((homologyFunctorFactors A n).app (productCochainComplex L)).hom (productCochainComplex_ext L n _ fun k => ?_)
    have h' : x ≫ (homologyFunctor A n).map (Q.map (prodProj L k)) = 0 :=
      zero_of_comp_mono ((homologyFunctor A n).map (e k).hom) (by simpa using h k)
    rw [Category.assoc, Iso.app_hom, ← homologyFunctorFactors_hom_naturality, reassoc_of% h', zero_comp]

lemma tower_eq_zero (M : ℕ → DerivedCategory A) (c : ℤ) (hM : ∀ k, (M k).IsLE (c - k)) (t : ∀ k, M (k + 1) ⟶ M k)
    {Z : DerivedCategory A} (f : ∀ k, Z ⟶ M k) (hf : ∀ k, f (k + 1) ≫ t k = f k) : f 0 = 0 := by
  obtain ⟨P, π, hl, hm⟩ := exists_weakProd M
  obtain ⟨g, hg⟩ := hl Z f
  obtain ⟨P', q, δ, hT⟩ := distinguished_cocone_triangle g
  have (k : ℕ) : ∃ r : P' ⟶ M k, π k - π (k + 1) ≫ t k = q ≫ r :=
    Triangle.yoneda_exact₂ _ hT (π k - π (k + 1) ≫ t k) (show g ≫ _ = 0 by
      rw [Preadditive.comp_sub, hg, reassoc_of% hg, hf, sub_self])
  choose r hr using this
  obtain ⟨u, hu⟩ := hl P' r
  obtain ⟨s, hs, hs'⟩ : ∃ s : P ⟶ P, q ≫ u = 𝟙 P - s ∧ ∀ k, s ≫ π k = π (k + 1) ≫ t k :=
    ⟨𝟙 P - q ≫ u, by simp, fun k => by simp [hu, ← hr]⟩
  have : IsIso (q ≫ u) := (DerivedCategory.isIso_iff _ _).2 fun n => by
    let x : End ((homologyFunctor A n).obj P) := (homologyFunctor A n).map s
    have key (j k : ℕ) (h : c - n < j + k) : (x ^ j) ≫ (homologyFunctor A n).map (π k) = 0 := by
      induction j generalizing k with
      | zero => exact (isZero_of_isLE (M k) (c - k) n (by omega)).eq_of_tgt _ _
      | succ j ih =>
        rw [pow_succ', End.mul_def, Category.assoc]
        change _ ≫ (homologyFunctor A n).map s ≫ _ = _
        rw [← Functor.map_comp, hs', Functor.map_comp, ← Category.assoc, ih _ (by omega), CompatibilityTheory.CategoryTheory.Limits.zero_comp]
    have hx : IsNilpotent x := ⟨(c - n).toNat + 1, hm _ _ _ fun k => key _ _ (by omega)⟩
    rw [hs, Functor.map_sub, CategoryTheory.Functor.map_id]
    exact (isUnit_iff_isIso _).1 hx.isUnit_one_sub
  have h0 : g ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  rw [← hg, zero_of_comp_mono (g := g) (q ≫ u) (by rw [reassoc_of% h0, CompatibilityTheory.CategoryTheory.Limits.zero_comp]), CompatibilityTheory.CategoryTheory.Limits.zero_comp]

theorem van_of_devissage (P : DerivedCategory A → Prop) (Z : DerivedCategory A) (a : ℤ) (hle : ∀ M, P M → M.IsLE 0)
    (step : ∀ M, P M → ∃ T ∈ distTriang (DerivedCategory A), T.obj₂ = M ∧ Van Z T.obj₃ a ∧
      ∃ M', P M' ∧ Nonempty (T.obj₁ ≅ M'⟦(1 : ℤ)⟧)) (M : DerivedCategory A) (hM : P M) : Van Z M a := by
  intro n hn φ
  obtain ⟨x, h0, hx⟩ := exists_seq (S := fun k => Σ M : Subtype P, Z ⟶ M.1⟦n + k⟧) (fun k x y => ∃ t, y.2 ≫ t = x.2) (by
    rintro k ⟨⟨M, hM⟩, g⟩
    obtain ⟨T, hT, rfl, hv, M', hM', ⟨e⟩⟩ := step M hM
    obtain ⟨g', hg'⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT (n + k)) g (hv (n + k) (by omega) _)
    let e' : T.obj₁⟦n + k⟧ ≅ M'⟦n + (k + 1 : ℕ)⟧ :=
      (shiftFunctor _ _).mapIso e ≪≫ ((shiftFunctorAdd' _ 1 (n + k) _ (by omega)).app M').symm
    exact ⟨⟨⟨M', hM'⟩, g' ≫ e'.hom⟩, e'.inv ≫ (T⟦n + k⟧).mor₁, by
      dsimp only; rw [Category.assoc, e'.hom_inv_id_assoc]; exact hg'.symm⟩)
    ⟨⟨M, hM⟩, φ ≫ eqToHom (by simp)⟩
  choose t ht using hx
  have := tower_eq_zero (fun k => (x k).1.1⟦n + k⟧) (-n) (fun k =>
    have := hle _ (x k).1.2
    TStructure.t.isLE_shift _ 0 _ _) t (fun k => (x k).2) ht
  beta_reduce at this
  rw [h0] at this
  exact zero_of_comp_mono _ this

end ArtinAllFields.GammaSpaceModel.AdamsTower
