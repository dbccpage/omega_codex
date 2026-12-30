import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ExtensionByZeroMaps
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.WeightBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.FiniteSchemes
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.EtaleTransfer
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SectionsWithSupports
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.Frobenius
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y C : SmallScheme₂}
def trL {c : C ⟶ X} {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (n : ℤ) :
    EtaleHypercohomology (done Λ C) n →ₗ[Λ] EtaleHypercohomology (done Λ X) n :=
  τ.actLinearMap n n ∘ₗ (LinearEquiv.ofBijective (φ.actLinearMap n n) (hφ.acyc n n (zero_add n))).symm.toLinearMap
def puL (Λ : Type) [CommRing Λ] (f : X ⟶ Y) (n : ℤ) : EtaleHypercohomology (done Λ Y) n →ₗ[Λ] EtaleHypercohomology (done Λ X) n := (DerivedArrowOver.u f).actLinearMap n n
def IsWt {c : C ⟶ X} {P : D Λ X} (φ : DerivedArrowOver c 0 (done Λ C) P) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) {Ω : Type} [Field Ω]
    (x : Sp Ω ⟶ X) (m : (Sp Ω ⟶ C) → Λ) : Prop :=
  ∀ ⦃X' : SmallScheme₂⦄ ⦃g' : X' ⟶ C⦄ ⦃c' : X' ⟶ Sp Ω⦄ ⦃P' : D Λ (Sp Ω)⦄ (φ' : DerivedArrowOver c' 0 (done Λ X') P') (χ : DerivedArrowOver x 0 P' P),
    IsBC φ' φ (DerivedArrowOver.u g') χ → ∀ τ' : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp Ω)) P', τ'.comp χ x 0 = (DerivedArrowOver.u x).comp τ x 0 →
    ∀ (n : ℤ) (w : EtaleHypercohomology P' n), τ'.act w n =
      ∑ᶠ a : {a : Sp Ω ⟶ X' // a ≫ c' = 𝟙 _}, m (a.1 ≫ g') • (DerivedArrowOver.u a.1).act (φ'.act w n) n
def box (p₁ : W ⟶ X) (p₂ : W ⟶ Y) {i j : ℤ} (x : EtaleHypercohomology (done Λ X) i) (y : EtaleHypercohomology (done Λ Y) j) (m : ℤ)
    (h : i + j = m := by omega) : EtaleHypercohomology (done Λ W) m := (puL Λ p₁ i x).comp (puL Λ p₂ j y) (𝟙 W) m
def Contr (γ c : C ⟶ X) (z : C) : Prop :=
  (IsLocalRing.maximalIdeal _).map (γ.stalkMap z).hom ≤
    IsLocalRing.maximalIdeal (C.presheaf.stalk z) * (IsLocalRing.maximalIdeal _).map (c.stalkMap z).hom
def IsDiag {e e' : ℤ} (he : e + e = e') (t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ) (t' : EtaleHypercohomology (done Λ W) e' →ₗ[Λ] Λ) (Δ : X ⟶ W)
    (δ : EtaleHypercohomology (done Λ W) e) : Prop := ∀ z : EtaleHypercohomology (done Λ W) e, t' (δ.comp z (𝟙 W) e') = t (puL Λ Δ e z)
class Trait (O K : Type) [CommRing O] [Field K] [Algebra O K] : Prop extends SH O where
  dom : IsDomain O
  fr : IsFractionRing O K
  icl : IsIntegrallyClosed O
  cl : IsAlgClosed K
  cl' : IsAlgClosed (IsLocalRing.ResidueField O)
  two : ∀ 𝔭 : Ideal O, 𝔭.IsPrime → 𝔭 = ⊥ ∨ 𝔭 = IsLocalRing.maximalIdeal O
  op : IsOpenImmersion (specMapOfRingHom₂ (algebraMap O K))
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z C : SmallScheme₂}

theorem DerivedArrowOver.wt_comp_u_inj (f : X ⟶ Y) {n : ℤ} {K : D Λ X} {a b : DerivedArrowOver (𝟙 X) n K (done Λ X)}
    (h : a.comp (DerivedArrowOver.u f) f n = b.comp (DerivedArrowOver.u f) f n) : a = b :=
  ((DerivedArrowOver.cst_isCartesianOfDegree (f := f) _).bij (𝟙 X) f (Category.id_comp f) n n (add_zero n) K).1 h

theorem DerivedArrowOver.wt_act_eq_of {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (c : EtaleHypercohomology L n)
    (h : m + n = k) (y : EtaleHypercohomology K k) (hy : y.comp (DerivedArrowOver.u f) f k = φ.comp c f k) : φ.act c k = y :=
  DerivedArrowOver.wt_comp_u_inj f ((DerivedArrowOver.act_comp_u φ c h).trans hy.symm)

theorem puL_comp' (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) (x : EtaleHypercohomology (done Λ Z) n) :
    puL Λ (f ≫ g) n x = puL Λ f n (puL Λ g n x) := by
  show (DerivedArrowOver.u (f ≫ g)).act x n = (DerivedArrowOver.u f).act ((DerivedArrowOver.u g).act x n) n
  rw [DerivedArrowOver.act_act (ef := f ≫ g) (a := n) (b := n) (d := 0) (DerivedArrowOver.u f) (DerivedArrowOver.u g) x rfl (by omega) (by omega)
    (by omega), DerivedArrowOver.cst_comp]

theorem puL_id' (n : ℤ) (x : EtaleHypercohomology (done Λ X) n) : puL Λ (𝟙 X) n x = x := by
  show (DerivedArrowOver.u (𝟙 X)).act x n = x
  rw [DerivedArrowOver.act_id_map _ _ (by omega), show (DerivedArrowOver.u (𝟙 X) : DerivedArrowOver (𝟙 X) 0 (done Λ X) (done Λ X)) = DerivedArrowOver.id _ from DerivedArrowOver.cst_id _,
    DerivedArrowOver.id_comp]

theorem DerivedArrowOver.wt_act_mul {f : X ⟶ Y} {a i j m : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f a K L) (w : EtaleHypercohomology L i)
    (x : EtaleHypercohomology (done Λ Y) j) (h : i + j = m) {k k' : ℤ} (hk : a + m = k) (hk' : a + i = k') :
    φ.act (w.comp x (𝟙 Y) m) k = (φ.act w k').comp (puL Λ f j x) (𝟙 X) k := by
  subst hk hk'
  refine DerivedArrowOver.wt_act_eq_of _ _ (by omega) _ ?_
  have e1 : (puL Λ f j x).comp (DerivedArrowOver.u f) f j = (DerivedArrowOver.u f).comp x f j := DerivedArrowOver.act_comp_u _ _ _
  rw [DerivedArrowOver.comp_assoc (fg := f) (b := j) _ _ _ (Category.id_comp (𝟙 X)) (Category.id_comp f) (Category.id_comp f)
    (by omega) (by omega) (by omega), e1,
    ← DerivedArrowOver.comp_assoc (ef := f) (a := a + i) _ _ _ (Category.id_comp f) (Category.comp_id f) (Category.comp_id f)
    (by omega) (by omega) (by omega), DerivedArrowOver.act_comp_u φ w (by omega),
    DerivedArrowOver.comp_assoc (fg := 𝟙 Y) (b := m) _ _ _ (Category.comp_id f) (Category.id_comp (𝟙 Y)) (Category.comp_id f)
    (by omega) (by omega) (by omega)]

theorem puL_mul' (f : X ⟶ Y) {i j m : ℤ} (h : i + j = m) (x : EtaleHypercohomology (done Λ Y) i) (y : EtaleHypercohomology (done Λ Y) j) :
    puL Λ f m (x.comp y (𝟙 Y) m) = (puL Λ f i x).comp (puL Λ f j y) (𝟙 X) m :=
  DerivedArrowOver.wt_act_mul (DerivedArrowOver.u f) x y h (by omega) (by omega)

section trl
variable {c : C ⟶ X} {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P}

theorem trL_act_of_isPush (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (n : ℤ) (w : EtaleHypercohomology P n) :
    trL hφ τ n (φ.act w n) = τ.act w n := by
  unfold trL
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [LinearEquiv.ofBijective_symm_apply_apply]
  rfl

theorem DerivedArrowOver.IsPush.wtSurj (hφ : φ.IsPush) (n : ℤ) (y : EtaleHypercohomology (done Λ C) n) : ∃ w : EtaleHypercohomology P n, φ.act w n = y :=
  (hφ.acyc n n (zero_add n)).2 y

theorem trL_comp_puL_projection (hφ : φ.IsPush) {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} {i j m : ℤ} (h : i + j = m)
    (y : EtaleHypercohomology (done Λ C) i) (x : EtaleHypercohomology (done Λ X) j) :
    trL hφ τ m (y.comp (puL Λ c j x) (𝟙 C) m) = (trL hφ τ i y).comp x (𝟙 X) m := by
  obtain ⟨w, rfl⟩ := hφ.wtSurj i y
  rw [← DerivedArrowOver.wt_act_mul (k := m) (k' := i) φ w x h (by omega) (by omega), trL_act_of_isPush, trL_act_of_isPush,
    DerivedArrowOver.wt_act_mul (k := m) (k' := i) τ w x h (by omega) (by omega),
    puL_id']

theorem puL_trL_eq_trL_puL [IsFinite c] {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} (hφ : φ.IsPush) {X' C' : SmallScheme₂} {g : X' ⟶ X}
    {g' : C' ⟶ C} {c' : C' ⟶ X'} {P' : D Λ X'}
    {φ' : DerivedArrowOver c' 0 (done Λ C') P'} (hφ' : φ'.IsPush) {χ : DerivedArrowOver g 0 P' P} (hb : IsBC φ' φ (DerivedArrowOver.u g') χ)
    {τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P'} (hτ : τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0) (n : ℤ) (y : EtaleHypercohomology (done Λ C) n) :
    puL Λ g n (trL hφ τ n y) = trL hφ' τ' n (puL Λ g' n y) := by
  obtain ⟨w, rfl⟩ := hφ.wtSurj n y
  have e1 : φ'.act (χ.act w n) n = puL Λ g' n (φ.act w n) := by
    rw [DerivedArrowOver.act_act (ef := g' ≫ c) (a := n) (b := n) (d := 0) φ' χ w hb.sq.w.symm (by omega) (by omega)
      (by omega), hb.w]
    exact (DerivedArrowOver.act_act (ef := g' ≫ c) (a := n) (b := n) (d := 0) (DerivedArrowOver.u g') φ w rfl (by omega) (by omega)
      (by omega)).symm
  rw [← e1, trL_act_of_isPush, trL_act_of_isPush, DerivedArrowOver.act_act (ef := g) (a := n) (b := n) (d := 0) τ' χ w (Category.id_comp g)
    (by omega) (by omega) (by omega), hτ]
  exact (DerivedArrowOver.act_act (ef := g) (a := n) (b := n) (d := 0) (DerivedArrowOver.u g) τ w (Category.comp_id g) (by omega) (by omega)
      (by omega))
end trl
theorem DerivedArrowOver.IsPush.surj : type_of% @DerivedArrowOver.IsPush.wtSurj := @DerivedArrowOver.IsPush.wtSurj
theorem DerivedArrowOver.act_mul : type_of% @DerivedArrowOver.wt_act_mul := @DerivedArrowOver.wt_act_mul
theorem DerivedArrowOver.act_eq_of : type_of% @DerivedArrowOver.wt_act_eq_of := @DerivedArrowOver.wt_act_eq_of

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z C : SmallScheme₂}

theorem exists_section_ringHom_of_isIntegral {O K B : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] [CommRing B] (ψ : O →+* B)
    (hψ : ψ.IsIntegral) (β : B →+* K) (h : β.comp ψ = algebraMap O K) :
    ∃ y : B →+* O, y.comp ψ = RingHom.id O ∧ (algebraMap O K).comp y = β := by
  have := hO.fr
  have := hO.dom
  have := hO.icl
  have hi : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hr : ∀ t : B, ∃ a : O, algebraMap O K a = β t := fun t => by
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    obtain ⟨p, hp, hp'⟩ := hψ t
    refine ⟨p, hp, ?_⟩
    rw [← h, ← Polynomial.hom_eval₂, hp', map_zero]
  choose y hy using hr
  refine ⟨⟨⟨⟨y, hi (by simp [hy])⟩, fun a b => hi (by simp [hy])⟩, hi (by simp [hy]), fun a b => hi (by simp [hy])⟩,
    ?_, ?_⟩
  · ext t
    exact hi ((hy _).trans (DFunLike.congr_fun h t))
  · ext t
    exact hy t

theorem bijective_section_to_generic_point {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] (c : C ⟶ Sp O) [IsFinite c] :
    Function.Bijective fun y : {y : Sp O ⟶ C // y ≫ c = 𝟙 _} =>
      (⟨specMapOfRingHom₂ (algebraMap O K) ≫ y.1, by rw [Category.assoc, y.2, Category.comp_id]⟩ :
        {b : Sp K ⟶ C // b ≫ c = specMapOfRingHom₂ (algebraMap O K)}) := by
  have := hO.fr
  have := hO.dom
  have hi : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have : IsAffine C := isAffine_of_isAffineHom c
  constructor
  · rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
    have h : specMapOfRingHom₂ (algebraMap O K) ≫ y = specMapOfRingHom₂ (algebraMap O K) ≫ y' := congrArg Subtype.val h
    apply Subtype.ext
    show y = y'
    rw [← cancel_mono C.isoSpec.hom]
    obtain ⟨a, ha⟩ := Spec.map_surjective (y ≫ C.isoSpec.hom)
    obtain ⟨a', ha'⟩ := Spec.map_surjective (y' ≫ C.isoSpec.hom)
    have h2 : Spec.map (a ≫ CommRingCat.ofHom (algebraMap O K)) = Spec.map (a' ≫ CommRingCat.ofHom (algebraMap O K)) := by
      rw [Spec.map_comp, Spec.map_comp, ha, ha', ← Category.assoc, ← Category.assoc, h]
    rw [← ha, ← ha']
    congr 1
    ext t
    exact hi (congrArg (fun q => q.hom t) (Spec.map_injective h2))
  · rintro ⟨b, hb⟩
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (C.isoSpec.inv ≫ c)
    obtain ⟨β, hβ⟩ := Spec.map_surjective (b ≫ C.isoSpec.hom)
    have hf : IsIntegralHom (Spec.map ψ) := by rw [hψ]; infer_instance
    have hint : ψ.hom.IsIntegral := IsIntegralHom.SpecMap_iff.1 hf
    have h2 : Spec.map (ψ ≫ β) = Spec.map (CommRingCat.ofHom (algebraMap O K)) := by
      rw [Spec.map_comp, hψ, hβ, Category.assoc, Iso.hom_inv_id_assoc, hb]
    obtain ⟨y, hy1, hy2⟩ := exists_section_ringHom_of_isIntegral (K := K) ψ.hom hint β.hom (congrArg CommRingCat.Hom.hom (Spec.map_injective h2))
    refine ⟨⟨Spec.map (CommRingCat.ofHom y) ≫ C.isoSpec.inv, ?_⟩, Subtype.ext ?_⟩
    · rw [Category.assoc, ← hψ, ← Spec.map_comp, ← Spec.map_id]
      congr 1
      exact CommRingCat.hom_ext hy1
    · show specMapOfRingHom₂ (algebraMap O K) ≫ Spec.map (CommRingCat.ofHom y) ≫ C.isoSpec.inv = b
      rw [← Category.assoc, Iso.comp_inv_eq, ← hβ, ← Spec.map_comp]
      congr 1
      exact CommRingCat.hom_ext hy2

def baseChangeSectionEquiv {T X1 : SmallScheme₂} {c : C ⟶ X} {x : T ⟶ X} {g1 : X1 ⟶ C} {c1 : X1 ⟶ T} (sq : IsPullback g1 c1 c x) :
    {a : T ⟶ X1 // a ≫ c1 = 𝟙 _} ≃ {b : T ⟶ C // b ≫ c = x} where
  toFun a := ⟨a.1 ≫ g1, by rw [Category.assoc, sq.w, ← Category.assoc, a.2, Category.id_comp]⟩
  invFun b := ⟨sq.lift b.1 (𝟙 _) (by rw [b.2, Category.id_comp]), sq.lift_snd _ _ _⟩
  left_inv a := Subtype.ext (sq.hom_ext (sq.lift_fst _ _ _) ((sq.lift_snd _ _ _).trans a.2.symm))
  right_inv b := Subtype.ext (sq.lift_fst _ _ _)

theorem IsBC.baseChange_act_comm {c : C ⟶ X} {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {T X1 : SmallScheme₂} {x : T ⟶ X}
    {g1 : X1 ⟶ C} {c1 : X1 ⟶ T} {P1 : D Λ T} {φ1 : DerivedArrowOver c1 0 (done Λ X1) P1} {χ1 : DerivedArrowOver x 0 P1 P}
    (hb : IsBC φ1 φ (DerivedArrowOver.u g1) χ1) (w : EtaleHypercohomology P 0) : φ1.act (χ1.act w 0) 0 = (DerivedArrowOver.u g1).act (φ.act w 0) 0 := by
  rw [DerivedArrowOver.act_act (d := 0) φ1 χ1 w hb.sq.w.symm (by omega) (by omega) (by omega),
    DerivedArrowOver.act_act (d := 0) (DerivedArrowOver.u g1) φ w rfl (by omega) (by omega) (by omega), hb.w]

theorem act_act_eq_u_act_of_comp_eq {T : SmallScheme₂} {x : T ⟶ X} {P : D Λ X} {P1 : D Λ T} {χ1 : DerivedArrowOver x 0 P1 P} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
    {τ1 : DerivedArrowOver (𝟙 T) 0 (done Λ T) P1} (h : τ1.comp χ1 x 0 = (DerivedArrowOver.u x).comp τ x 0) (w : EtaleHypercohomology P 0) :
    τ1.act (χ1.act w 0) 0 = (DerivedArrowOver.u x).act (τ.act w 0) 0 := by
  rw [DerivedArrowOver.act_act (d := 0) τ1 χ1 w (Category.id_comp x) (by omega) (by omega) (by omega),
    DerivedArrowOver.act_act (d := 0) (DerivedArrowOver.u x) τ w (Category.comp_id x) (by omega) (by omega) (by omega), h]

theorem stalk_eval_eq_sum_mul_lcEquiv {c : C ⟶ X} {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {Ω : Type} [Field Ω] {X1 : SmallScheme₂} {x : Sp Ω ⟶ X}
    {g1 : X1 ⟶ C} {c1 : X1 ⟶ Sp Ω} {P1 : D Λ (Sp Ω)} {φ1 : DerivedArrowOver c1 0 (done Λ X1) P1} {χ1 : DerivedArrowOver x 0 P1 P}
    (hb : IsBC φ1 φ (DerivedArrowOver.u g1) χ1) [Fintype {b : Sp Ω ⟶ C // b ≫ c = x}] (m : (Sp Ω ⟶ C) → Λ) (w : EtaleHypercohomology P 0) (p : Sp Ω) :
    lcEquiv _ (ModuleCat.of Λ Λ)
      (∑ᶠ a : {a : Sp Ω ⟶ X1 // a ≫ c1 = 𝟙 _}, m (a.1 ≫ g1) • (DerivedArrowOver.u a.1).act (φ1.act (χ1.act w 0) 0) 0) p =
      ∑ b : {b : Sp Ω ⟶ C // b ≫ c = x}, m b.1 * lcEquiv _ (ModuleCat.of Λ Λ) (φ.act w 0) (b.1 p) := by
  have := Fintype.ofEquiv _ (baseChangeSectionEquiv hb.sq).symm
  rw [finsum_eq_sum_of_fintype, map_sum, ← (baseChangeSectionEquiv hb.sq).sum_comp, hb.baseChange_act_comm]
  refine (map_sum (LocallyConstant.evalₗ Λ p) _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  show lcEquiv _ (ModuleCat.of Λ Λ) _ p = _
  rw [map_smul, LocallyConstant.smul_apply, lcEquiv_act, lcEquiv_act, smul_eq_mul, ← Scheme.Hom.comp_apply]
  rfl

theorem card_lifts_eq_card_sections {T T0 X1 : SmallScheme₂} {c : C ⟶ X} {x : T ⟶ X} {g1 : X1 ⟶ C} {c1 : X1 ⟶ T} (sq : IsPullback g1 c1 c x)
    (s : T0 ⟶ T) (z : T0 ⟶ X1) (hz : z ≫ c1 = s) : Nat.card {y : T ⟶ C // y ≫ c = x ∧ s ≫ y = z ≫ g1} =
      Nat.card {y : {y : T ⟶ X1 // y ≫ c1 = 𝟙 _} // s ≫ y.1 = z} := by
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun y : T ⟶ C => y ≫ c = x)
    fun y => s ≫ y = z ≫ g1).symm.trans (Equiv.subtypeEquiv (baseChangeSectionEquiv sq) fun y => ?_).symm)
  show _ ↔ s ≫ y.1 ≫ g1 = z ≫ g1
  refine ⟨fun h => by rw [← h, Category.assoc], fun h => sq.hom_ext (by rw [Category.assoc, h]) ?_⟩
  rw [Category.assoc, y.2, hz, Category.comp_id]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z C : SmallScheme₂}

theorem wt_isWt_of_one {c : C ⟶ X} {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
    {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) (m : (Sp Ω ⟶ C) → Λ) {X1 : SmallScheme₂} {g1 : X1 ⟶ C} {c1 : X1 ⟶ Sp Ω}
    {P1 : D Λ (Sp Ω)} {φ1 : DerivedArrowOver c1 0 (done Λ X1) P1} {χ1 : DerivedArrowOver x 0 P1 P} (hb1 : IsBC φ1 φ (DerivedArrowOver.u g1) χ1)
    {τ1 : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp Ω)) P1} (hτ1 : τ1.comp χ1 x 0 = (DerivedArrowOver.u x).comp τ x 0)
    (H1 : ∀ (n : ℤ) (w : EtaleHypercohomology P1 n), τ1.act w n =
      ∑ᶠ a : {a : Sp Ω ⟶ X1 // a ≫ c1 = 𝟙 _}, m (a.1 ≫ g1) • (DerivedArrowOver.u a.1).act (φ1.act w n) n) :
    IsWt φ τ x m := by
  intro X2 g2 c2 P2 φ2 χ2 hb2 τ2 hτ2 n w2
  let e := hb2.sq.isoIsPullback _ _ hb1.sq
  have he1 : e.hom ≫ g1 = g2 := IsPullback.isoIsPullback_hom_fst _ _ _ _
  have he2 : e.hom ≫ c1 = c2 := IsPullback.isoIsPullback_hom_snd _ _ _ _
  obtain ⟨θ, hθ⟩ := (hb1.c₂.bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) P2).2 χ2
  have θcart : θ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by simp only at hθ; rw [hθ]; exact hb2.c₂) hb1.c₂
  have θacyc : θ.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree θ).2 θcart).acyc
  have hB : τ2.comp θ (𝟙 _) 0 = τ1 := by
    apply (hb1.c₂.bij (𝟙 _) x (Category.id_comp x) 0 0 (add_zero 0) _).1
    dsimp only at hθ ⊢
    rw [DerivedArrowOver.comp_assoc (fg := x) (b := 0) τ2 θ χ1 (Category.id_comp _) (Category.id_comp x) (Category.id_comp x)
      (by omega) (by omega) (by omega), hθ, hτ2, hτ1]
  have hA : φ2.comp θ c2 0 = (DerivedArrowOver.u e.hom).comp φ1 c2 0 := by
    apply (hb1.c₂.bij c2 (g2 ≫ c) hb2.sq.w.symm 0 0 (add_zero 0) _).1
    dsimp only at hθ ⊢
    rw [DerivedArrowOver.comp_assoc (fg := x) (b := 0) φ2 θ χ1 (Category.comp_id c2) (Category.id_comp x) hb2.sq.w.symm
      (by omega) (by omega) (by omega), hθ, hb2.w,
      DerivedArrowOver.comp_assoc (fg := g1 ≫ c) (b := 0) _ φ1 χ1 he2 hb1.sq.w.symm hb2.sq.w.symm (by omega) (by omega)
        (by omega), hb1.w,
      ← DerivedArrowOver.comp_assoc (ef := g2) (a := 0) _ _ φ he1 rfl rfl (by omega) (by omega) (by omega), DerivedArrowOver.cst_comp]
  obtain ⟨w1, rfl⟩ := (θacyc n n (zero_add n)).2 w2
  rw [DerivedArrowOver.act_act (ef := 𝟙 _) (a := n) (b := n) (d := 0) τ2 θ w1 (Category.id_comp _) (by omega) (by omega)
    (by omega), hB, H1]
  have hu : ∀ a : Sp Ω ⟶ X2, (DerivedArrowOver.u a).act (φ2.act (θ.act w1 n) n) n = (DerivedArrowOver.u (a ≫ e.hom)).act (φ1.act w1 n) n := by
    intro a
    rw [DerivedArrowOver.act_act (ef := c2) (a := n) (b := n) (d := 0) φ2 θ w1 (Category.comp_id c2) (by omega) (by omega)
      (by omega), hA,
      ← DerivedArrowOver.act_act (ef := c2) (a := n) (b := n) (d := 0) _ φ1 w1 he2 (by omega) (by omega) (by omega),
      DerivedArrowOver.act_act (ef := a ≫ e.hom) (a := n) (b := n) (d := 0) _ _ _ rfl (by omega) (by omega) (by omega),
      DerivedArrowOver.cst_comp]
  simp_rw [hu]
  have hinv : e.inv ≫ c2 = c1 := by rw [← he2, Iso.inv_hom_id_assoc]
  let E : {a : Sp Ω ⟶ X2 // a ≫ c2 = 𝟙 _} ≃ {a : Sp Ω ⟶ X1 // a ≫ c1 = 𝟙 _} :=
    { toFun := fun a => ⟨a.1 ≫ e.hom, by rw [Category.assoc, he2, a.2]⟩
      invFun := fun a => ⟨a.1 ≫ e.inv, by rw [Category.assoc, hinv, a.2]⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp) }
  rw [← finsum_comp_equiv E]
  congr 1; funext a
  simp only [E, Equiv.coe_fn_mk, Category.assoc, he1]

theorem IsWt.bc' {c : C ⟶ X} {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
    {Ω : Type} [Field Ω] {X' C' : SmallScheme₂} {g : X' ⟶ X} {g' : C' ⟶ C} {c' : C' ⟶ X'} {P' : D Λ X'}
    {φ' : DerivedArrowOver c' 0 (done Λ C') P'}
    {χ : DerivedArrowOver g 0 P' P} (hb : IsBC φ' φ (DerivedArrowOver.u g') χ) {τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P'}
    (hτ : τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0) (x : Sp Ω ⟶ X') (m : (Sp Ω ⟶ C) → Λ) :
    IsWt φ τ (x ≫ g) m ↔ IsWt φ' τ' x fun z => m (z ≫ g') := by
  obtain ⟨φ1, hb1⟩ := exists_isBC_pullback_cart φ' x
  obtain ⟨τ1, hτ1⟩ := hb1.wtTau τ'
  have hbc := hb.wtTrans hb1
  have hτc := IsBC.wtTransTau hτ hτ1
  constructor
  · intro H
    refine wt_isWt_of_one x _ hb1 hτ1 (fun n w => ?_)
    rw [H φ1 _ hbc τ1 hτc n w]
    simp only [Category.assoc]
  · intro H
    refine wt_isWt_of_one (x ≫ g) m hbc hτc (fun n w => ?_)
    rw [H φ1 _ hb1 τ1 hτ1 n w]
    simp only [Category.assoc]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X C : SmallScheme₂} {Ω : Type} [Field Ω] [IsAlgClosed Ω]

open Scheme in
theorem wt_sec_unique {X1 : SmallScheme₂} (c1 : X1 ⟶ Sp Ω) (l l' : Sp Ω ⟶ X1) (hl : l ≫ c1 = 𝟙 _)
    (hl' : l' ≫ c1 = 𝟙 _) (hp : l (IsLocalRing.closedPoint Ω) = l' (IsLocalRing.closedPoint Ω)) : l = l' := by
  let G := SpecToEquivOfField Ω (Sp Ω)
  let σ := SpecToEquivOfField Ω X1
  let Φ : (Σ x : X1, X1.residueField x ⟶ .of Ω) → (Σ y : Sp Ω, (Sp Ω).residueField y ⟶ .of Ω) :=
    fun s => ⟨c1 s.1, c1.residueFieldMap s.1 ≫ s.2⟩
  have hΦ : ∀ g : Sp Ω ⟶ X1, G (g ≫ c1) = Φ (σ g) := by
    intro g
    rw [SpecToEquivOfField_eq_iff]
    refine ⟨rfl, ?_⟩
    simp [G, σ, Φ]
    erw [Scheme.residueFieldCongr_refl]
    exact (Category.id_comp _).symm
  have hE : Function.Surjective (G (𝟙 _)).2.hom := by
    have h1 : Spec.map (G (𝟙 _)).2 ≫ (Sp Ω).fromSpecResidueField (G (𝟙 _)).1 = 𝟙 _ := G.left_inv (𝟙 _)
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp, ← Spec.map_comp] at h1
    have h2 := Spec.map_injective (h1.trans (Spec.map_id _).symm)
    intro y
    refine ⟨(CommRingCat.ofHom (algebraMap Ω _) ≫ (Scheme.Spec.residueFieldIso _ _).inv).hom y, ?_⟩
    have := congrArg (fun f => f.hom y) h2
    simpa using this
  have hsurj : ∀ g : Sp Ω ⟶ X1, g ≫ c1 = 𝟙 _ → Function.Surjective (c1.residueFieldMap (σ g).1).hom := by
    intro g hg z
    have h3 : Function.Surjective (Φ (σ g)).2.hom := by rw [← hΦ, hg]; exact hE
    obtain ⟨y, hy⟩ := h3 ((σ g).2.hom z)
    refine ⟨y, (σ g).2.hom.injective ?_⟩
    simpa [Φ] using hy
  have key : ∀ s s' : Σ x : X1, X1.residueField x ⟶ .of Ω, s.1 = s'.1 → Φ s = Φ s' →
      Function.Surjective (c1.residueFieldMap s.1).hom → s = s' := by
    rintro ⟨x, D⟩ ⟨x', D'⟩ (rfl : x = x') h hs
    simp only [Φ, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext z
    obtain ⟨y, rfl⟩ := hs z
    exact congrArg (fun f => f.hom y) h
  apply σ.injective
  exact key _ _ hp (by rw [← hΦ, ← hΦ, hl, hl']) (hsurj l hl)

theorem IsTr.isWt' {c : C ⟶ X} [IsFinite c] [Etale c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P}
    {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} (h : IsTr φ τ) (x : Sp Ω ⟶ X) : IsWt φ τ x fun _ => 1 := by
  obtain ⟨φ1, hb1⟩ := exists_isBC_pullback_cart φ x
  obtain ⟨τ1, hτ1⟩ := hb1.wtTau τ
  have : Finite {a : Sp Ω ⟶ pullback c x // a ≫ pullback.snd c x = 𝟙 _} :=
    (HH_finite_scheme_bijective_points (pullback.snd c x) (done Λ _) 0).1
  have : Fintype {a : Sp Ω ⟶ pullback c x // a ≫ pullback.snd c x = 𝟙 _} := Fintype.ofFinite _
  refine wt_isWt_of_one x _ hb1 hτ1 fun n w => ?_
  rw [h φ1 _ hb1 {a : Sp Ω ⟶ pullback c x // a ≫ pullback.snd c x = 𝟙 _} (fun a => a.1) (fun a => a.2) ?_
    τ1 hτ1 n w, finsum_eq_sum_of_fintype]
  · simp only [one_smul]
  · intro p
    obtain ⟨l, hl1, hl2⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (pullback.snd c x) (𝟙 _) p
      (Subsingleton.elim _ _)
    refine ⟨⟨l, hl1⟩, ⟨default, hl2⟩, ?_⟩
    rintro ⟨l', hl'⟩ ⟨q, hq⟩
    refine Subtype.ext (wt_sec_unique _ l' l hl' hl1 ?_)
    have e1 : ∀ a : Sp Ω, a = q := fun a => Subsingleton.elim a q
    rw [e1 (IsLocalRing.closedPoint Ω), hq, ← hl2, e1 default]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z C : SmallScheme₂} {Ω : Type} [Field Ω] [IsAlgClosed Ω]

theorem wt_lin_pi {S : Type} [Fintype S] [DecidableEq S]
    (F : (S → EtaleHypercohomology (done Λ (Sp Ω)) 0) →ₗ[Λ] EtaleHypercohomology (done Λ (Sp Ω)) 0) :
    ∃ mm : S → Λ, ∀ v, F v = ∑ a, mm a • v a := by
  have hz := (wt_hhΩ_zero (Λ := Λ) (Ω := Ω))
  choose mm hmm using fun a : S => hz.2 (F (Pi.single a (DerivedArrowOver.id _)))
  refine ⟨mm, fun v => ?_⟩
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨s, hs⟩ := hz.2 (v a)
  rw [← hs]
  have : (Pi.single a (s • DerivedArrowOver.id (done Λ (Sp Ω))) : S → EtaleHypercohomology (done Λ (Sp Ω)) 0) =
      s • Pi.single a (DerivedArrowOver.id (done Λ (Sp Ω))) := by
    funext b; by_cases h : b = a
    · subst h; simp
    · simp [h]
  dsimp only at hs hmm ⊢
  rw [this, map_smul, ← hmm, smul_smul, smul_smul, mul_comm]

theorem exists_wt' {c : C ⟶ X} [IsFinite c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush)
    (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (x : Sp Ω ⟶ X) : ∃ m, IsWt φ τ x m := by
  classical
  obtain ⟨X1, g1, c1, _, P1, φ1, χ1, hb1, hp1⟩ := exists_finite_isBC_isPush hφ x
  obtain ⟨τ1, hτ1⟩ := hb1.wtTau τ
  let S := {a : Sp Ω ⟶ X1 // a ≫ c1 = 𝟙 _}
  have : Finite S := (HH_finite_scheme_bijective_points c1 (done Λ X1) 0).1
  have : Fintype S := Fintype.ofFinite S
  let Ψ : EtaleHypercohomology (done Λ X1) 0 →ₗ[Λ] (S → EtaleHypercohomology (done Λ (Sp Ω)) 0) :=
    LinearMap.pi fun a : S => (DerivedArrowOver.u a.1).actLinearMap 0 0
  let M := Ψ ∘ₗ φ1.actLinearMap 0 0
  have hM : Function.Bijective M := (bijective_cohomology_finite_to_points (Λ := Λ) c1 0).comp (hp1.acyc 0 0 (add_zero 0))
  let Me := LinearEquiv.ofBijective M hM
  obtain ⟨mm, hmm⟩ := wt_lin_pi (τ1.actLinearMap 0 0 ∘ₗ Me.symm.toLinearMap)
  let m : (Sp Ω ⟶ C) → Λ := fun z => if h : ∃ a : S, a.1 ≫ g1 = z then mm h.choose else 0
  have hm : ∀ a : S, m (a.1 ≫ g1) = mm a := by
    intro a
    have h : ∃ a' : S, a'.1 ≫ g1 = a.1 ≫ g1 := ⟨a, rfl⟩
    simp only [m, dif_pos h]
    congr 1
    exact Subtype.ext (hb1.sq.hom_ext h.choose_spec (by rw [h.choose.2, a.2]))
  refine ⟨m, wt_isWt_of_one x m hb1 hτ1 fun n w => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [finsum_eq_sum_of_fintype]
    have e1 := hmm (M w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Me, LinearEquiv.ofBijective_symm_apply_apply] at e1
    refine e1.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [hm a]
    rfl
  · exact (wt_hhΩ_sub n hn).elim _ _

theorem IsWt.unique' {c : C ⟶ X} [IsFinite c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P}
    {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P} (hφ : φ.IsPush) {x : Sp Ω ⟶ X} {m m' : (Sp Ω ⟶ C) → Λ} (h : IsWt φ τ x m)
    (h' : IsWt φ τ x m') (z : Sp Ω ⟶ C) (hz : z ≫ c = x) : m z = m' z := by
  classical
  obtain ⟨X1, g1, c1, _, P1, φ1, χ1, hb1, hp1⟩ := exists_finite_isBC_isPush hφ x
  obtain ⟨τ1, hτ1⟩ := hb1.wtTau τ
  let S := {a : Sp Ω ⟶ X1 // a ≫ c1 = 𝟙 _}
  have : Finite S := (HH_finite_scheme_bijective_points c1 (done Λ X1) 0).1
  have : Fintype S := Fintype.ofFinite S
  let a0 : S := ⟨hb1.sq.lift z (𝟙 _) (by rw [hz, Category.id_comp]), hb1.sq.lift_snd _ _ _⟩
  have ha0 : a0.1 ≫ g1 = z := hb1.sq.lift_fst _ _ _
  obtain ⟨y, hy⟩ := (bijective_cohomology_finite_to_points (Λ := Λ) c1 0).2 (Pi.single a0 (DerivedArrowOver.id _))
  obtain ⟨w, rfl⟩ := hp1.wtSurj 0 y
  have e := (h φ1 χ1 hb1 τ1 hτ1 0 w).symm.trans (h' φ1 χ1 hb1 τ1 hτ1 0 w)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at e
  have hy' : ∀ a : S, (DerivedArrowOver.u a.1).act (φ1.act w 0) 0 =
      (Pi.single a0 (DerivedArrowOver.id (done Λ (Sp Ω))) : S → EtaleHypercohomology (done Λ (Sp Ω)) 0) a := fun a => congrFun hy a
  simp only [hy'] at e
  rw [Finset.sum_eq_single a0 (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single a0 (fun b _ hb => by simp [hb]) (by simp)] at e
  simp only [Pi.single_eq_same, ha0] at e
  exact (wt_hhΩ_zero (Λ := Λ) (Ω := Ω)).1 e

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y T C : SmallScheme₂}
namespace Loc
theorem tr_eq {e : W ⟶ X} {f : X ⟶ T} {e' : W ⟶ Y} {f' : Y ⟶ T} {n : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y} {M : D Λ T}
    {α : DerivedArrowOver e n J K} {φ : DerivedArrowOver f 0 K M} {α' : DerivedArrowOver e' 0 J L} {φ' : DerivedArrowOver f' n L M} {q q' : W ⟶ T} {h h'}
    (H : α.comp φ q n h = α'.comp φ' q n h') (E : q = q') :
    α.comp φ q' n (h.trans E) = α'.comp φ' q' n (h'.trans E) := by subst E; exact H
namespace RS
variable {Z : Set X} {K : D Λ X} {Z' : Set Y} {K' : D Λ Y} {Z'' : Set W} {K'' : D Λ W} {a : Y ⟶ X}
def map (S' : RS Z' K') (S : RS Z K) (φ : DerivedArrowOver a 0 K' K) (h : a ⁻¹' Z ⊆ Z') : DerivedArrowOver a 0 S'.R S.R :=
  ((S'.up a S.van h 0).2 (φ.comp S.T.a a 0)).choose
variable (S'' : RS Z'' K'') (S' : RS Z' K') (S : RS Z K)
theorem a_map (φ : DerivedArrowOver a 0 K' K) (h : a ⁻¹' Z ⊆ Z') : S'.T.a.comp (S'.map S φ h) a 0 = φ.comp S.T.a a 0 :=
  ((S'.up a S.van h 0).2 (φ.comp S.T.a a 0)).choose_spec
theorem map_eq (φ : DerivedArrowOver a 0 K' K) (h : a ⁻¹' Z ⊆ Z') (χ : DerivedArrowOver a 0 S'.R S.R)
    (e : S'.T.a.comp χ a 0 = φ.comp S.T.a a 0) : S'.map S φ h = χ :=
  (S'.up a S.van h 0).1 ((a_map S' S φ h).trans e.symm)
theorem map_comp {b : W ⟶ Y} {ba : W ⟶ X} (e : b ≫ a = ba) (φ' : DerivedArrowOver b 0 K'' K') (φ : DerivedArrowOver a 0 K' K) (h' h h'') :
    (S''.map S' φ' h').comp (S'.map S φ h) ba 0 = S''.map S (φ'.comp φ ba 0) h'' := by
  refine (map_eq _ _ _ _ _ ?_).symm
  rw [← asc _ _ _ (ef := b) (by simp) e e (by simp), a_map, asc _ _ _ (fg := a) (by simp) (by simp) e e, a_map,
    asc _ _ _ (fg := a) e (by simp) (by simp) e]
theorem map_act {b : W ⟶ Y} {ba : W ⟶ X} (e : b ≫ a = ba) (φ' : DerivedArrowOver b 0 K'' K') (φ : DerivedArrowOver a 0 K' K) (h' h h'')
    {n : ℤ} (θ : EtaleHypercohomology S.R n) :
    (S''.map S' φ' h').act ((S'.map S φ h).act θ n) n = (S''.map S (φ'.comp φ ba 0) h'').act θ n := by
  rw [DerivedArrowOver.act_act _ _ _ e (zero_add n) (zero_add n) (zero_add 0), map_comp S'' S' S e φ' φ h' h h'']
theorem map_add (φ φ' : DerivedArrowOver a 0 K' K) (h) : S'.map S (φ + φ') h = S'.map S φ h + S'.map S φ' h :=
  map_eq _ _ _ _ _ (by rw [DerivedArrowOver.comp_add, DerivedArrowOver.add_comp, a_map, a_map])
theorem map_smul (r : Λ) (φ : DerivedArrowOver a 0 K' K) (h) : S'.map S (r • φ) h = r • S'.map S φ h :=
  map_eq _ _ _ _ _ (by rw [DerivedArrowOver.comp_smul, DerivedArrowOver.smul_comp, a_map])
theorem map_zero (h) : S'.map S (0 : DerivedArrowOver a 0 K' K) h = 0 := map_eq _ _ _ _ _ (by simp)
theorem map_id (h) : S.map S (DerivedArrowOver.id K) h = DerivedArrowOver.id _ := map_eq _ _ _ _ _ (by simp)
theorem a_act (φ : DerivedArrowOver a 0 K' K) (h) {n : ℤ} (θ : EtaleHypercohomology S.R n) :
    S'.T.a.act ((S'.map S φ h).act θ n) n = φ.act (S.T.a.act θ n) n := by
  rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp a) (zero_add n) (zero_add n) (zero_add 0), a_map,
    DerivedArrowOver.act_act _ _ _ (Category.comp_id a) (zero_add n) (zero_add n) (zero_add 0)]
theorem arr (φ : DerivedArrowOver a 0 K' K) (h : a ⁻¹' Z = Z') : ∃ (u : S'.U ⟶ S.U) (sq : IsPullback S'.j u a S.j)
    (χ : DerivedArrowOver u 0 S'.KU S.KU) (φ₃ : DerivedArrowOver a 0 S'.L S.L), Tri.Arr S'.T S.T a (S'.map S φ h.le) φ φ₃ ∧
    χ.comp (S.ψ.comp S.T.b S.j 0) (S'.j ≫ a) 0 sq.w.symm =
      (S'.ψ.comp S'.T.b S'.j 0).comp φ (S'.j ≫ a) 0 ∧
    S'.ψ.comp φ₃ (S'.j ≫ a) 0 = χ.comp S.ψ (S'.j ≫ a) 0 sq.w.symm := by
  have hr : Set.range (S'.j ≫ a) ⊆ Set.range S.j := by
    rintro _ ⟨p, rfl⟩
    have : S'.j p ∈ Z'ᶜ := S'.rj ▸ ⟨p, rfl⟩
    rw [S.rj]; exact fun hh => this (h.le (by simpa using hh))
  have w := IsOpenImmersion.lift_fac S.j _ hr
  set u := IsOpenImmersion.lift S.j _ hr
  have sq : IsPullback S'.j u a S.j := (IsOpenImmersion.isPullback u S'.j S.j a w.symm (by
    apply TopologicalSpace.Opens.ext
    simp [S.rj, S'.rj, h])).flip
  obtain ⟨χ, hχ⟩ := (S.cart.bij u (S'.j ≫ a) w 0 0 rfl S'.KU).2 ((S'.ψ.comp S'.T.b S'.j 0).comp φ (S'.j ≫ a) 0)
  obtain ⟨φ₃, h₃⟩ := (S'.push.bij a (S'.j ≫ a) rfl 0 0 rfl S.L).2 (χ.comp S.ψ (S'.j ≫ a) 0)
  dsimp only at hχ h₃
  obtain ⟨φ₁, A⟩ := Tri.complete₁ S'.T S.T φ φ₃ ((S'.push.bij a (S'.j ≫ a) rfl 0 0 rfl K).1 (by
    dsimp only
    rw [← asc _ _ _ (ef := S'.j) (by simp) (by simp) rfl rfl, ← hχ,
      ← asc _ φ₃ _ (ef := S'.j ≫ a) rfl (by simp) (by simp) rfl, h₃,
      asc _ _ _ (fg := S.j) w (by simp) (by simp) w]))
  exact ⟨u, sq, χ, φ₃, (map_eq S' S φ h.le φ₁ A.a).symm ▸ A, hχ, h₃⟩
theorem map_push {φ : DerivedArrowOver a 0 K' K} (hφ : φ.IsPush) (h : a ⁻¹' Z = Z') : (S'.map S φ h.le).IsPush := by
  obtain ⟨u, sq, χ, φ₃, A, h1, h2⟩ := arr S' S φ h
  have : χ.IsPush := baseChangeAlong_etale a S.j χ φ _ _ ⟨sq, S'.cart, S.cart, h1⟩ S'.bK hφ
  exact A.push₁ hφ (DerivedArrowOver.IsPush.of_comp (fg := S'.j ≫ a) (k := 0) rfl rfl (by rw [h2]; exact this.comp S.push _ _) S'.push)
theorem map_isCartesianOfDegree_of_bcAlong {φ : DerivedArrowOver a 0 K' K} (hφ : φ.IsCartesianOfDegree) (h : a ⁻¹' Z = Z') (hb : BCAlong Λ S.j a) :
    (S'.map S φ h.le).IsCartesianOfDegree := by
  obtain ⟨u, sq, χ, φ₃, A, h1, h2⟩ := arr S' S φ h
  have hχ : χ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := S'.j ≫ a) (k := 0) sq.w.symm rfl
    (by rw [h1]; exact S'.cart.comp hφ _ _) S.cart
  obtain ⟨φ'', hb'⟩ := exists_isBC sq.flip S.ψ χ (DerivedArrowOver.cartesianArrow a S.L) hχ (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have p := hb _ _ _ _ hb' S.bKU S.push
  obtain ⟨α, hα⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree a S.L).bij (𝟙 _) a (by simp) 0 0 rfl S'.L).2 φ₃
  dsimp only at hα
  have e : S'.ψ.comp α S'.j 0 = φ'' := ((DerivedArrowOver.cart_isCartesianOfDegree a S.L).bij S'.j (S'.j ≫ a) rfl 0 0 rfl _).1 (by
    dsimp only
    rw [asc _ _ _ (fg := a) (by simp) (by simp) rfl rfl, hα, h2]
    exact (tr_eq hb'.w sq.w.symm).symm)
  have : α.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree α).1
    (DerivedArrowOver.IsPush.of_comp (fg := S'.j) (k := 0) (by simp) rfl (e ▸ p) S'.push)
  exact A.isCartesian_one_of_two_three hφ (hα ▸ this.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _)
end RS
theorem act_zero {a : Y ⟶ X} {K : D Λ X} {K' : D Λ Y} (φ : DerivedArrowOver a 0 K' K) (n : ℤ) : φ.act (0 : EtaleHypercohomology K n) n = 0 :=
  (φ.actLinearMap n n).map_zero
theorem zero_act {a : Y ⟶ X} {K : D Λ X} {K' : D Λ Y} {n : ℤ} (η : EtaleHypercohomology K n) : (0 : DerivedArrowOver a 0 K' K).act η n = 0 := by
  have := DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver a 0 K' K) η (zero_add n)
  simpa using this
theorem id_act {K : D Λ X} {n : ℤ} (η : EtaleHypercohomology K n) : (DerivedArrowOver.id K).act η n = η := by
  rw [DerivedArrowOver.act_id_map _ _ (zero_add n), DerivedArrowOver.id_comp]
def G0 (z : T ⟶ X) (K : D Λ X) (n : ℤ) : Submodule Λ (EtaleHypercohomology K n) := LinearMap.ker ((DerivedArrowOver.cartesianArrow z K).actLinearMap n n)
section
variable {z : T ⟶ X} {K : D Λ X} {n : ℤ} {η : EtaleHypercohomology K n} {J : D Λ T}
theorem G0.act (h : η ∈ G0 z K n) (ρ : DerivedArrowOver z 0 J K) : ρ.act η n = 0 := by
  obtain ⟨α, rfl⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree z K).bij (𝟙 _) z (by simp) 0 0 rfl J).2 ρ
  dsimp only
  rw [← DerivedArrowOver.act_act _ _ _ (Category.id_comp z) (zero_add n) (zero_add n) (zero_add 0),
    show (DerivedArrowOver.cartesianArrow z K).act η n = 0 from h, act_zero]
theorem G0.mem_G0_of_cartesian_act_eq_zero {ρ : DerivedArrowOver z 0 J K} (hρ : ρ.IsCartesianOfDegree) (h : ρ.act η n = 0) : η ∈ G0 z K n := by
  obtain ⟨α, hα⟩ := (hρ.bij (𝟙 _) z (by simp) 0 0 rfl _).2 (DerivedArrowOver.cartesianArrow z K)
  show (DerivedArrowOver.cartesianArrow z K).act η n = 0
  rw [← hα, ← DerivedArrowOver.act_act _ _ _ (Category.id_comp z) (zero_add n) (zero_add n) (zero_add 0), h, act_zero]
theorem G0.of_zero (h : IsZero ((derivedEtalePullback Λ z).obj K)) (η : EtaleHypercohomology K n) : η ∈ G0 z K n := by
  show (DerivedArrowOver.cartesianArrow z K).act η n = 0
  rw [sub_zero_src h (DerivedArrowOver.cartesianArrow z K), zero_act]
variable {a : Y ⟶ X} {K' : D Λ Y} {y : T ⟶ Y}
theorem G0.pull (e : y ≫ a = z) (h : η ∈ G0 z K n) (χ : DerivedArrowOver a 0 K' K) : χ.act η n ∈ G0 y K' n := by
  show (DerivedArrowOver.cartesianArrow y K').act _ n = 0
  rw [DerivedArrowOver.act_act _ _ _ e (zero_add n) (zero_add n) (zero_add 0)]; exact G0.act h _
theorem G0.of_pull (e : y ≫ a = z) {χ : DerivedArrowOver a 0 K' K} (hχ : χ.IsCartesianOfDegree) (h : χ.act η n ∈ G0 y K' n) : η ∈ G0 z K n :=
  G0.mem_G0_of_cartesian_act_eq_zero ((DerivedArrowOver.cart_isCartesianOfDegree y K').comp hχ (fg := z) (k := 0) e rfl) (by
    rw [← DerivedArrowOver.act_act _ _ _ e (zero_add n) (zero_add n) (zero_add 0)]; exact h)
end
end Loc
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]
section
variable {X Y : SmallScheme₂} (p : ℕ) [hp : Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (r : ℕ)
abbrev absoluteFrobenius : X ⟶ X := X.frobenius p r hp.out hX
theorem aFr_apply (x : X) : absoluteFrobenius p hX r x = x := rfl
theorem aFr_appLE (U : X.Opens) (e : U ≤ absoluteFrobenius p hX r ⁻¹ᵁ U) (a : Γ(X, U)) :
    (absoluteFrobenius p hX r).appLE U U e a = a ^ p ^ r := by
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
  erw [show (homOfLE e).op = 𝟙 (Opposite.op U) from rfl, X.presheaf.map_id]
  rfl
theorem aFr_nat (f : X ⟶ Y) (hY : (p : Γ(Y, ⊤)) = 0) : absoluteFrobenius p hX r ≫ f = f ≫ absoluteFrobenius p hY r :=
  Scheme.frobenius_comp f p r hp.out hX hY
theorem aFr_stalk (x : X) : (IsLocalRing.maximalIdeal _).map ((absoluteFrobenius p hX r).stalkMap x).hom ≤
    IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ (p ^ r) := by
  rw [Ideal.map_le_iff_le_comap]
  intro g hg
  rw [Ideal.mem_comap]
  erw [Scheme.frobenius_stalkMap_apply]
  exact Ideal.pow_mem_pow hg _
theorem puL_absoluteFrobenius (n : ℤ) (c : EtaleHypercohomology (done Λ X) n) : puL Λ (absoluteFrobenius p hX r) n c = c :=
  frob_act p (absoluteFrobenius p hX r) (fun _ => rfl) hX r (aFr_appLE p hX r) _ n c
end
theorem aFr_spec {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (hR : (p : R) = 0) (r : ℕ) :
    absoluteFrobenius (X := Sp R) p (Scheme.natCast_eq_zero_ΓSpec hR) r = specMapOfRingHom₂ (powCharRingHom R p r hp.out hR) :=
  Scheme.frobenius_Spec p r hp.out hR
end EtaleCohomologyTheory
end
end
