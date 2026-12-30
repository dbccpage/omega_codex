import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.FiniteSubSums
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedTensorProduct.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.EtaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.Existence
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.InhomogeneousCochains
import Gln.Functoriality.SmallRank.EtaleCohomology.BettiComparison.ContinuousSections
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace ClosedPointValue
open BasicOpenRestriction
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T] [CHaus T]

theorem ex_kap {X : SmallScheme₂} (x : Sp ℂ ⟶ X) (F : Sh Λ X) (U : (Sp ℂ).Etale) :
    ∃ κ : DerivedArrowOver (eh U) 0 ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ _).obj ((pb Λ x).obj F))) ((derivedEtalePullback Λ x).obj ((singleTerm₂ Λ _).obj F)),
      κ.IsCartesianOfDegree ∧ κ.comp (DerivedArrowOver.cartesianArrow x _) (eh U ≫ x) 0 rfl =
        (DerivedArrowOver.cartesianArrow (eh U) _).comp (DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj F))) (eh U ≫ x) 0 rfl := by
  obtain ⟨κ, hκ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x ((singleTerm₂ Λ _).obj F)).bij (eh U) (eh U ≫ x) rfl 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow (eh U) _).comp (DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj F))) (eh U ≫ x) 0 rfl)
  refine ⟨κ, ?_, hκ⟩
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hκ ▸ ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance) _ _)) (DerivedArrowOver.cart_isCartesianOfDegree _ _)

theorem kap_cl {X : SmallScheme₂} (x : Sp ℂ ⟶ X) (F : Sh Λ X) (U : (Sp ℂ).Etale)
    (κ : DerivedArrowOver (eh U) 0 ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ _).obj ((pb Λ x).obj F))) ((derivedEtalePullback Λ x).obj ((singleTerm₂ Λ _).obj F)))
    (hκ : κ.comp (DerivedArrowOver.cartesianArrow x _) (eh U ≫ x) 0 rfl =
        (DerivedArrowOver.cartesianArrow (eh U) _).comp (DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj F))) (eh U ≫ x) 0 rfl)
    (V : X.Etale) (e : Sp ℂ ⟶ V.left) (he : e ≫ eh V = x) (b : U.left ⟶ V.left) (hb : eh U ≫ e = b)
    (h : b ≫ eh V = eh U ≫ x) (s : F.obj.obj (op V)) :
    etSec ((pb Λ x).obj F) U (κ.act (cl F x V e he s) 0) = sec (𝟙 ((pb Λ x).obj F)) (W := U) b h s := by
  subst hb
  have hφ : (κ.comp (DerivedArrowOver.tr ((singleTerm₂ Λ _).obj F) e (eh V) x he) (eh U ≫ e) 0 rfl).comp (DerivedArrowOver.cartesianArrow (eh V) _)
      (eh U ≫ x) 0 h = (DerivedArrowOver.cartesianArrow (eh U) _).comp (DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj F))) (eh U ≫ x) 0 rfl := by
    rw [DerivedArrowOver.comp_assoc κ (DerivedArrowOver.tr ((singleTerm₂ Λ _).obj F) e (eh V) x he) (DerivedArrowOver.cartesianArrow (eh V) _) rfl he h
      (add_zero 0) (add_zero 0) (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart, hκ]
  have key := etSec_arrow (𝟙 ((pb Λ x).obj F)) U V (eh U ≫ e) h _ hφ ((etSec F V).symm s)
  rw [LinearEquiv.apply_symm_apply] at key
  have e1 : κ.act (cl F x V e he s) 0 = (κ.comp (DerivedArrowOver.tr ((singleTerm₂ Λ _).obj F) e (eh V) x he) (eh U ≫ e) 0 rfl).act
      ((etSec F V).symm s) 0 :=
    DerivedArrowOver.act_act κ _ _ rfl (add_zero 0) (add_zero 0) (add_zero 0)
  rw [e1, key]
  rfl

theorem ex_val (q : LocalHomeoOver T) (t : T) : ∃ ν : PullbackHypercohomologyAlong (LocalHomeoSheafComplex Λ q) (evalPoint t) 0 ≃ₗ[Λ] Fib (Λ := Λ) q t,
    ∀ (V : (SpecContinuousFunctions T).Etale) (e : Sp ℂ ⟶ V.left) (he : e ≫ eh V = evalPoint t) (s : (P Λ q).obj.obj (op V)),
      (ν (cl (P Λ q) (evalPoint t) V e he s) : q.E →₀ Λ) = s.1 ⟨e, t, he⟩ := by
  obtain ⟨κ, hc, hκ⟩ := ex_kap (Λ := Λ) (evalPoint t) (P Λ q) (top (Sp ℂ))
  obtain ⟨Tr, hT⟩ := EtaleDuality.B.SkyscraperRestriction.exists_T (Ω := ℂ) (evalPoint t) (evalPoint t) (Category.id_comp _) (P Λ q)
  have : IsIso (eh (top (Sp ℂ))) := inferInstanceAs (IsIso (𝟙 _))
  have hp : κ.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree κ).2 hc
  let e1 : PullbackHypercohomologyAlong (LocalHomeoSheafComplex Λ q) (evalPoint t) 0 ≃ₗ[Λ] ((pb Λ (evalPoint t)).obj (P Λ q)).obj.obj (op (top (Sp ℂ))) :=
    (LinearEquiv.ofBijective (κ.actLinearMap 0 0 (add_zero 0)) (hp.acyc 0 0 (add_zero 0))) ≪≫ₗ
      etSec ((pb Λ (evalPoint t)).obj (P Λ q)) (top (Sp ℂ))
  refine ⟨e1 ≪≫ₗ Tr.symm.toLinearEquiv ≪≫ₗ FreeSheafStalks.stalkEquiv Λ q t, fun V e he s => ?_⟩
  let v : (BasicOpenRestriction.smallEtaleEvalPoint t).fiber.obj V := Over.homMk e he
  have h : v.left ≫ eh V = eh (top (Sp ℂ)) ≫ evalPoint t := he.trans (Category.id_comp _).symm
  have h1 : e1 (cl (P Λ q) (evalPoint t) V e he s) = sec (𝟙 ((pb Λ (evalPoint t)).obj (P Λ q))) (W := top (Sp ℂ)) v.left h s :=
    kap_cl (evalPoint t) (P Λ q) (top (Sp ℂ)) κ hκ V e he v.left (Category.id_comp e) h s
  have h2 := ConcreteCategory.congr_hom (hT V v h) s
  have h3 : Tr.symm.toLinearEquiv (e1 (cl (P Λ q) (evalPoint t) V e he s)) =
      (BasicOpenRestriction.smallEtaleEvalPoint t).toPresheafFiber V v (P Λ q).obj s := by
    rw [h1]
    exact (congrArg Tr.inv h2.symm).trans (ConcreteCategory.congr_hom Tr.hom_inv_id _)
  refine (congrArg (fun z => (FreeSheafStalks.stalkEquiv Λ q t z : q.E →₀ Λ)) h3).trans ?_
  exact FreeSheafStalks.stalkEquiv_germ q v s
end ClosedPointValue
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace TraceTestObjects
variable {Λ : Type} [CommRing Λ] {X Y Y' Wh : SmallScheme₂} {c : X ⟶ Y} {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P}
  {η : done Λ X ⟶ (derivedEtalePullback Λ c).obj P}

theorem ex_b (hη : IsEtaleShriek η) {N : D Λ Y} {K : D Λ X} {χ : DerivedArrowOver c 0 K N} (hχ : χ.IsCartesianOfDegree) (s : EtaleHypercohomology K 0) :
    ∃ b : DerivedArrowOver (𝟙 Y) 0 N P, DerivedArrowOver.viaEta η (χ.comp b c 0) = s :=
  (bijective_viaEta_comp hη hχ 0).2 s

theorem two (hη : IsEtaleShriek η) (τ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P) (hτ : DerivedArrowOver.viaEta η ((DerivedArrowOver.u c).comp τ c 0) = DerivedArrowOver.id _)
    {N N₂ : D Λ Y} {K K₂ : D Λ X} (χ : DerivedArrowOver c 0 K N) (χ₂ : DerivedArrowOver c 0 K₂ N₂) (hχ₂ : χ₂.IsCartesianOfDegree)
    (pu : DerivedArrowOver (𝟙 Y) 0 N₂ N) (pu₁ : DerivedArrowOver (𝟙 X) 0 K₂ K) (hpu : χ₂.comp pu c 0 = pu₁.comp χ c 0)
    (b : DerivedArrowOver (𝟙 Y) 0 N P) (s : EtaleHypercohomology K 0) (hb : DerivedArrowOver.viaEta η (χ.comp b c 0) = s)
    (cl : EtaleHypercohomology N₂ 0) (cl₁ : EtaleHypercohomology K₂ 0) (hcl : χ₂.comp cl c 0 = cl₁.comp (DerivedArrowOver.u c) c 0)
    (h : pu₁.comp s (𝟙 X) 0 = cl₁) : pu.comp b (𝟙 Y) 0 = cl.comp τ (𝟙 Y) 0 := by
  apply (bijective_viaEta_comp hη hχ₂ 0).1
  simp only
  have e1 : χ₂.comp (pu.comp b (𝟙 Y) 0) c 0 = pu₁.comp (χ.comp b c 0) c 0 := by
    rw [← DerivedArrowOver.comp_assoc χ₂ pu b (Category.comp_id c) (Category.id_comp _) (Category.comp_id c) (add_zero 0)
      (add_zero 0) (add_zero 0), hpu, DerivedArrowOver.comp_assoc pu₁ χ b (Category.id_comp c) (Category.comp_id c)
      (Category.comp_id c) (add_zero 0) (add_zero 0) (add_zero 0)]
  have e2 : χ₂.comp (cl.comp τ (𝟙 Y) 0) c 0 = cl₁.comp ((DerivedArrowOver.u c).comp τ c 0) c 0 := by
    rw [← DerivedArrowOver.comp_assoc χ₂ cl τ (Category.comp_id c) (Category.id_comp _) (Category.comp_id c) (add_zero 0)
      (add_zero 0) (add_zero 0), hcl, DerivedArrowOver.comp_assoc cl₁ (DerivedArrowOver.u c) τ (Category.id_comp c) (Category.comp_id c)
      (Category.comp_id c) (add_zero 0) (add_zero 0) (add_zero 0)]
  rw [e1, e2, tr_viaEta_comp η pu₁ _ (zero_add 0), tr_viaEta_comp η cl₁ _ (zero_add 0), hb, hτ, DerivedArrowOver.comp_id, h]

theorem ex_E {T : SmallScheme₂} (η : done Λ X ⟶ (derivedEtalePullback Λ c).obj P) {b : T ⟶ X} {g : T ⟶ Y} (hb : b ≫ c = g) :
    ∃ ι : DerivedArrowOver (𝟙 T) 0 ((derivedEtalePullback Λ g).obj P) (done Λ T), ι.comp (DerivedArrowOver.u b) b 0 =
      (DerivedArrowOver.tr P b c g hb).comp (DerivedArrowOver.ofD₀ η) b 0 (Category.comp_id b) :=
  ((DerivedArrowOver.cst_isCartesianOfDegree (f := b) (ModuleCat.of Λ Λ)).bij (𝟙 T) b (Category.id_comp b) 0 0 (add_zero 0) _).2 _

theorem L1 {T : SmallScheme₂} (η : done Λ X ⟶ (derivedEtalePullback Λ c).obj P) {b : T ⟶ X} {g : T ⟶ Y} (hb : b ≫ c = g)
    {L₀ : D Λ T} {K₀ : D Λ X} (ψ' : DerivedArrowOver (𝟙 T) 0 L₀ ((derivedEtalePullback Λ g).obj P)) (ψ : DerivedArrowOver c 0 K₀ P) (s : DerivedArrowOver b 0 L₀ K₀)
    (H : s.comp ψ g 0 hb = ψ'.comp (DerivedArrowOver.cartesianArrow g P) g 0) :
    (ψ'.comp (DerivedArrowOver.tr P b c g hb) b 0).comp (DerivedArrowOver.ofD₀ η) b 0 (Category.comp_id b) =
      s.comp (DerivedArrowOver.viaEta η ψ) b 0 (Category.comp_id b) := by
  have e1 : ψ'.comp (DerivedArrowOver.tr P b c g hb) b 0 = s.comp (DerivedArrowOver.ofD ψ.hom) b 0 := by
    apply tr_cancel hb (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree c P)
    rw [DerivedArrowOver.comp_assoc ψ' (DerivedArrowOver.tr P b c g hb) (DerivedArrowOver.cartesianArrow c P) (Category.id_comp b) hb (Category.id_comp g |>.symm ▸ hb) (add_zero 0) (add_zero 0)
        (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart, ← H,
      DerivedArrowOver.comp_assoc s (DerivedArrowOver.ofD ψ.hom) (DerivedArrowOver.cartesianArrow c P) (Category.comp_id b) (Category.id_comp c) hb (add_zero 0)
        (add_zero 0) (add_zero 0), ofD_hom_comp_cart]
  rw [e1, DerivedArrowOver.comp_assoc s (DerivedArrowOver.ofD ψ.hom) (DerivedArrowOver.ofD₀ η) (Category.comp_id b) (Category.comp_id _)
    (Category.comp_id b) (add_zero 0) (add_zero 0) (add_zero 0), ← tr_viaEta_eq]

theorem test [Etale c] (hη : IsEtaleShriek η) {c₂ : Wh ⟶ Y'} {r₂ : Wh ⟶ X} {r : Y' ⟶ Y} (sq : IsPullback c₂ r₂ r c)
    {L : D Λ Y'} (hL : Bdd L) {KW : D Λ Wh} {χW : DerivedArrowOver c₂ 0 KW L} (hχW : χW.IsCartesianOfDegree)
    (ι : DerivedArrowOver (𝟙 Wh) 0 ((derivedEtalePullback Λ (r₂ ≫ c)).obj P) (done Λ Wh))
    (hι : ι.comp (DerivedArrowOver.u r₂) r₂ 0 = (DerivedArrowOver.tr P r₂ c (r₂ ≫ c) rfl).comp (DerivedArrowOver.ofD₀ η) r₂ 0 (Category.comp_id r₂))
    {A B : DerivedArrowOver r 0 L P} (ψA ψB : DerivedArrowOver (𝟙 Wh) 0 KW ((derivedEtalePullback Λ (r₂ ≫ c)).obj P))
    (hA : ψA.comp (DerivedArrowOver.cartesianArrow (r₂ ≫ c) P) (r₂ ≫ c) 0 = χW.comp A (r₂ ≫ c) 0 sq.w)
    (hB : ψB.comp (DerivedArrowOver.cartesianArrow (r₂ ≫ c) P) (r₂ ≫ c) 0 = χW.comp B (r₂ ≫ c) 0 sq.w)
    (h : ψA.comp ι (𝟙 Wh) 0 = ψB.comp ι (𝟙 Wh) 0) : A = B := by
  obtain ⟨R, πR, hπ, -⟩ := exists_push_n r L hL 0
  obtain ⟨Ah, rfl⟩ := (hπ.bij (𝟙 Y) r (Category.comp_id r) 0 0 (add_zero 0) P).2 A
  obtain ⟨Bh, rfl⟩ := (hπ.bij (𝟙 Y) r (Category.comp_id r) 0 0 (add_zero 0) P).2 B
  obtain ⟨π', hBC⟩ := exists_isBC sq πR χW (DerivedArrowOver.cartesianArrow c R) hχW (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : π'.IsPush := baseChangeAlong_etale r c π' πR χW _ hBC hL hπ
  have key : ∀ (E : DerivedArrowOver (𝟙 Y) 0 R P) (ψ' : DerivedArrowOver (𝟙 Wh) 0 KW ((derivedEtalePullback Λ (r₂ ≫ c)).obj P)),
      ψ'.comp (DerivedArrowOver.cartesianArrow (r₂ ≫ c) P) (r₂ ≫ c) 0 = χW.comp (πR.comp E r 0) (r₂ ≫ c) 0 sq.w →
      π'.act (DerivedArrowOver.viaEta η ((DerivedArrowOver.cartesianArrow c R).comp E c 0)) 0 = ψ'.comp ι (𝟙 Wh) 0 := by
    intro E ψ' hE
    apply tr_cancel (Category.id_comp r₂) (add_zero 0) (DerivedArrowOver.cst_isCartesianOfDegree (f := r₂) (ModuleCat.of Λ Λ))
    have H : π'.comp ((DerivedArrowOver.cartesianArrow c R).comp E c 0) (r₂ ≫ c) 0 rfl = ψ'.comp (DerivedArrowOver.cartesianArrow (r₂ ≫ c) P) (r₂ ≫ c) 0 := by
      rw [hE, ← DerivedArrowOver.comp_assoc π' (DerivedArrowOver.cartesianArrow c R) E rfl (Category.comp_id c) (Category.comp_id _) (add_zero 0)
        (add_zero 0) (add_zero 0)]
      have gen : ∀ (g₀ : Wh ⟶ Y) (e₀ : c₂ ≫ r = g₀) (e₁ : r₂ ≫ c = g₀),
          π'.comp (DerivedArrowOver.cartesianArrow c R) g₀ 0 e₁ = χW.comp πR g₀ 0 e₀ := by
        intro g₀ e₀ e₁; subst e₀; exact hBC.w
      rw [gen _ sq.w rfl, DerivedArrowOver.comp_assoc χW πR E sq.w (Category.comp_id r) (Category.comp_id _) (add_zero 0)
        (add_zero 0) (add_zero 0)]
    rw [DerivedArrowOver.act_comp_u π' _ (add_zero 0), ← L1 η rfl ψ' _ π' H,
      DerivedArrowOver.comp_assoc ψ' ι (DerivedArrowOver.u r₂) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0)
        (add_zero 0) (add_zero 0), hι,
      ← DerivedArrowOver.comp_assoc ψ' (DerivedArrowOver.tr P r₂ c (r₂ ≫ c) rfl) (DerivedArrowOver.ofD₀ η) (Category.id_comp _) (Category.comp_id _)
        (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)]
  have e : Ah = Bh := by
    apply (bijective_viaEta_comp hη (DerivedArrowOver.cart_isCartesianOfDegree c R) 0).1
    apply (hp.acyc 0 0 (zero_add 0)).1
    exact (key Ah ψA hA).trans (h.trans (key Bh ψB hB).symm)
  rw [e]
end TraceTestObjects
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace TraceIdempotentAction
variable {Λ : Type} [CommRing Λ] {X Y Wh Z : SmallScheme₂} {c : X ⟶ Y} {P : D Λ Y} {φ : DerivedArrowOver c 0 (done Λ X) P}
  {η : done Λ X ⟶ (derivedEtalePullback Λ c).obj P} {r₂ b₂ : Wh ⟶ X} (h₂ : b₂ ≫ c = r₂ ≫ c)
  (ι : DerivedArrowOver (𝟙 Wh) 0 ((derivedEtalePullback Λ (r₂ ≫ c)).obj P) (done Λ Wh))
  (hι : ι.comp (DerivedArrowOver.u r₂) r₂ 0 = (DerivedArrowOver.tr P r₂ c (r₂ ≫ c) rfl).comp (DerivedArrowOver.ofD₀ η) r₂ 0 (Category.comp_id r₂))
  (ψ₂ : DerivedArrowOver (𝟙 Wh) 0 (done Λ Wh) ((derivedEtalePullback Λ (r₂ ≫ c)).obj P))
  (hψ : ψ₂.comp (DerivedArrowOver.cartesianArrow (r₂ ≫ c) P) (r₂ ≫ c) 0 = (DerivedArrowOver.u b₂).comp φ (r₂ ≫ c) 0 h₂)
  (a : Z ⟶ Wh)
include hι in
theorem I_u : ((DerivedArrowOver.u a).comp (ψ₂.comp ι (𝟙 Wh) 0) a 0).comp (DerivedArrowOver.u r₂) (a ≫ r₂) 0 =
    ((DerivedArrowOver.u a).comp (ψ₂.comp (DerivedArrowOver.tr P r₂ c (r₂ ≫ c) rfl) r₂ 0) (a ≫ r₂) 0).comp (DerivedArrowOver.ofD₀ η) (a ≫ r₂) 0
      (Category.comp_id _) := by
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u a) (ψ₂.comp ι (𝟙 Wh) 0) (DerivedArrowOver.u r₂) (Category.comp_id a) (Category.id_comp r₂) rfl (add_zero 0)
    (add_zero 0) (add_zero 0), DerivedArrowOver.comp_assoc ψ₂ ι (DerivedArrowOver.u r₂) (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0), hι,
    ← DerivedArrowOver.comp_assoc ψ₂ (DerivedArrowOver.tr P r₂ c (r₂ ≫ c) rfl) (DerivedArrowOver.ofD₀ η) (Category.id_comp _) (Category.comp_id _)
    (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
    DerivedArrowOver.comp_assoc (DerivedArrowOver.u a) (ψ₂.comp (DerivedArrowOver.tr P r₂ c (r₂ ≫ c) rfl) r₂ 0) (DerivedArrowOver.ofD₀ η) rfl (Category.comp_id _)
    (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)]
include hψ in
theorem comp_cart_eq_unit_comp : ((DerivedArrowOver.u a).comp (ψ₂.comp (DerivedArrowOver.tr P r₂ c (r₂ ≫ c) rfl) r₂ 0) (a ≫ r₂) 0).comp (DerivedArrowOver.cartesianArrow c P)
    (a ≫ r₂ ≫ c) 0 (Category.assoc _ _ _) = (DerivedArrowOver.u (a ≫ b₂)).comp φ (a ≫ r₂ ≫ c) 0
      (by rw [Category.assoc, h₂]) := by
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u a) (ψ₂.comp (DerivedArrowOver.tr P r₂ c (r₂ ≫ c) rfl) r₂ 0) (DerivedArrowOver.cartesianArrow c P) rfl rfl (Category.assoc _ _ _) (add_zero 0)
    (add_zero 0) (add_zero 0), DerivedArrowOver.comp_assoc ψ₂ (DerivedArrowOver.tr P r₂ c (r₂ ≫ c) rfl) (DerivedArrowOver.cartesianArrow c P) (Category.id_comp _) rfl
    rfl (add_zero 0) (add_zero 0) (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart, hψ,
    ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u a) (DerivedArrowOver.u b₂) φ rfl h₂ (by rw [Category.assoc, h₂]) (add_zero 0) (add_zero 0) (add_zero 0),
    DerivedArrowOver.cst_comp]
include hι hψ in
theorem I_off (o : OffDiag (𝟙 X) η φ) (hx : ∀ t : GPt Z, t.x ≫ a ≫ r₂ ≠ t.x ≫ a ≫ b₂) :
    (DerivedArrowOver.u a).comp (ψ₂.comp ι (𝟙 Wh) 0) a 0 = 0 := by
  apply tr_cancel (rfl : a ≫ r₂ = a ≫ r₂) (add_zero 0) (DerivedArrowOver.cst_isCartesianOfDegree (f := r₂) (ModuleCat.of Λ Λ))
  rw [I_u ι hι ψ₂ a, DerivedArrowOver.zero_comp]
  exact comp_unit_eq_zero_of_offDiagonal o (x₁ := a ≫ r₂) (x₂ := a ≫ b₂) (y := a ≫ r₂ ≫ c) (Category.assoc _ _ _)
    (by rw [Category.assoc, h₂]) (fun t => by simpa [Category.assoc] using hx t) (DerivedArrowOver.u (a ≫ b₂)) _
    (comp_cart_eq_unit_comp h₂ ψ₂ hψ a)
include hι hψ in
theorem I_on (w : DerivedArrowOver.viaEta η φ = DerivedArrowOver.id _) (he : a ≫ r₂ = a ≫ b₂) :
    (DerivedArrowOver.u a).comp (ψ₂.comp ι (𝟙 Wh) 0) a 0 = DerivedArrowOver.u a := by
  apply tr_cancel (rfl : a ≫ r₂ = a ≫ r₂) (add_zero 0) (DerivedArrowOver.cst_isCartesianOfDegree (f := r₂) (ModuleCat.of Λ Λ))
  rw [I_u ι hι ψ₂ a, DerivedArrowOver.cst_comp]
  refine comp_unit_eq_of_diagonal w (e := a ≫ r₂) (eh := a ≫ r₂ ≫ c) (Category.assoc _ _ _) (DerivedArrowOver.u (a ≫ r₂)) _ ?_
  refine (comp_cart_eq_unit_comp h₂ ψ₂ hψ a).trans ?_
  have gen : ∀ (b : Z ⟶ X) (_ : a ≫ b₂ = b) (h₁ : (a ≫ b₂) ≫ c = a ≫ r₂ ≫ c) (h₃ : b ≫ c = a ≫ r₂ ≫ c),
      (DerivedArrowOver.u (a ≫ b₂)).comp φ (a ≫ r₂ ≫ c) 0 h₁ = (DerivedArrowOver.u b).comp φ (a ≫ r₂ ≫ c) 0 h₃ := by
    intro b e; subst e; intros; rfl
  exact gen _ he.symm _ _
theorem act_mul {K : D Λ Wh} {KZ : D Λ Z} (tr : DerivedArrowOver a 0 KZ K) (x : EtaleHypercohomology K 0) (I : EtaleHypercohomology (done Λ Wh) 0) :
    ((tr.act (x.comp I (𝟙 Wh) 0) 0).comp (DerivedArrowOver.u a) a 0) = (tr.act x 0).comp ((DerivedArrowOver.u a).comp I a 0) a 0 := by
  rw [DerivedArrowOver.act_comp_u tr _ (add_zero 0), ← DerivedArrowOver.comp_assoc tr x I (Category.comp_id a) (Category.comp_id _)
    (Category.comp_id a) (add_zero 0) (add_zero 0) (add_zero 0), ← DerivedArrowOver.act_comp_u tr x (add_zero 0),
    DerivedArrowOver.comp_assoc _ (DerivedArrowOver.u a) I (Category.id_comp a) (Category.comp_id a) (Category.id_comp a) (add_zero 0) (add_zero 0) (add_zero 0)]
end TraceIdempotentAction
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace CoverTraceBaseChange
variable {Λ : Type} [CommRing Λ] {X' X Y V : SmallScheme₂}

theorem isTrace_of_isBaseChange {c : X' ⟶ X} {cV : V ⟶ Y} {gV : V ⟶ X'} {e : Y ⟶ X} {P₀ : D Λ X}
    {φ₀ : DerivedArrowOver c 0 (done Λ X') P₀} {τ₀ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P₀} (h : IsTr φ₀ τ₀)
    {P₁ : D Λ Y} {φ₁ : DerivedArrowOver cV 0 (done Λ V) P₁} {χ : DerivedArrowOver e 0 P₁ P₀} (hBC : IsBC φ₁ φ₀ (DerivedArrowOver.u gV) χ)
    {τ₁ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) P₁} (hτ : τ₁.comp χ e 0 = (DerivedArrowOver.u e).comp τ₀ e 0) : IsTr φ₁ τ₁ := by
  intro T X₂ g g' c' P' φ' χ' hB ι _ a ha cov τ' hτ' n w
  have hB2 := IsBC.trans4i hB hBC
  rw [DerivedArrowOver.cst_comp] at hB2
  refine h φ' (χ'.comp χ (g ≫ e) 0) hB2 ι a ha cov τ' ?_ n w
  rw [← DerivedArrowOver.comp_assoc τ' χ' χ (Category.id_comp g) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0),
    hτ', DerivedArrowOver.comp_assoc (DerivedArrowOver.u g) τ₁ χ (Category.comp_id g) (Category.id_comp e) rfl (add_zero 0) (add_zero 0) (add_zero 0),
    hτ, ← DerivedArrowOver.comp_assoc (DerivedArrowOver.u g) (DerivedArrowOver.u e) τ₀ rfl (Category.comp_id e) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
    DerivedArrowOver.cst_comp]

theorem cov {c : X' ⟶ X} [IsFinite c] [Etale c] {cV : V ⟶ Y} [IsFinite cV] [Etale cV] {gV : V ⟶ X'} {e : Y ⟶ X}
    (sq : IsPullback gV cV c e) {P₀ : D Λ X} {φ₀ : DerivedArrowOver c 0 (done Λ X') P₀} (hφ : φ₀.IsPush)
    {τ₀ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P₀} (htr : IsTr φ₀ τ₀) :
    ∃ (φ₁ : DerivedArrowOver cV 0 (done Λ V) ((derivedEtalePullback Λ e).obj P₀)) (τ₁ : DerivedArrowOver (𝟙 Y) 0 (done Λ Y) ((derivedEtalePullback Λ e).obj P₀))
      (η : done Λ V ⟶ (derivedEtalePullback Λ cV).obj ((derivedEtalePullback Λ e).obj P₀)), IsBC φ₁ φ₀ (DerivedArrowOver.u gV) (DerivedArrowOver.cartesianArrow e P₀) ∧ φ₁.IsPush ∧
      IsEtaleShriek η ∧ DerivedArrowOver.viaEta η φ₁ = DerivedArrowOver.id _ ∧ OffDiag (𝟙 V) η φ₁ ∧
      τ₁.comp (DerivedArrowOver.cartesianArrow e P₀) e 0 = (DerivedArrowOver.u e).comp τ₀ e 0 ∧ DerivedArrowOver.viaEta η ((DerivedArrowOver.u cV).comp τ₁ cV 0) = DerivedArrowOver.id _ := by
  obtain ⟨φ₁, hBC⟩ := exists_isBC sq φ₀ (DerivedArrowOver.u gV) (DerivedArrowOver.cartesianArrow e P₀) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hp : φ₁.IsPush := baseChangeAlong_integral c e φ₁ φ₀ _ _ hBC (bounded_single₂ _) hφ
  obtain ⟨η, hη, w, o⟩ := isEtaleShriek_finite_etale0 hp (bounded_single₂ _)
  obtain ⟨τ₁, hτ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree e P₀).bij (𝟙 Y) e (Category.id_comp e) 0 0 (add_zero 0) _).2 ((DerivedArrowOver.u e).comp τ₀ e 0)
  exact ⟨φ₁, τ₁, η, hBC, hp, hη, w, o, hτ, viaEta_eq_id_of_isTr w o τ₁ (isTrace_of_isBaseChange htr hBC hτ)⟩
end CoverTraceBaseChange
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace TraceSingleSection
variable {Λ : Type} [CommRing Λ] {X Y Y' Wh : SmallScheme₂} {c : X ⟶ Y} {P : D Λ Y} {φ₁ : DerivedArrowOver c 0 (done Λ X) P}
  {η : done Λ X ⟶ (derivedEtalePullback Λ c).obj P}

theorem one_f [Etale c] (hη : IsEtaleShriek η) (w : DerivedArrowOver.viaEta η φ₁ = DerivedArrowOver.id _) (o : OffDiag (𝟙 X) η φ₁)
    {c₂ : Wh ⟶ Y'} {r₂ : Wh ⟶ X} {r' : Y' ⟶ Y} (sq : IsPullback c₂ r₂ r' c) {r : Y' ⟶ X} (hr : r ≫ c = r')
    {L : D Λ Y'} (hL : Bdd L) {KW : D Λ Wh} {χW : DerivedArrowOver c₂ 0 KW L} (hχW : χW.IsCartesianOfDegree)
    {N : D Λ Y} {K₁ : D Λ X} (χ : DerivedArrowOver c 0 K₁ N) (b : DerivedArrowOver (𝟙 Y) 0 N P) (s : EtaleHypercohomology K₁ 0)
    (hb : DerivedArrowOver.viaEta η (χ.comp b c 0) = s) (iV : DerivedArrowOver r' 0 L N) (iW : DerivedArrowOver r₂ 0 KW K₁)
    (hW : iW.comp χ (r₂ ≫ c) 0 = χW.comp iV (r₂ ≫ c) 0 sq.w) (cl : EtaleHypercohomology L 0)
    (hEq : ∀ I : EtaleHypercohomology (done Λ Wh) 0,
      (∀ {Z : SmallScheme₂} (a : Z ⟶ Wh), (∀ t : GPt Z, t.x ≫ a ≫ r₂ ≠ t.x ≫ a ≫ c₂ ≫ r) → (DerivedArrowOver.u a).comp I a 0 = 0) →
      (∀ {Z : SmallScheme₂} (a : Z ⟶ Wh), a ≫ r₂ = a ≫ c₂ ≫ r → (DerivedArrowOver.u a).comp I a 0 = DerivedArrowOver.u a) →
      iW.act s 0 = (χW.act cl 0).comp I (𝟙 Wh) 0) :
    iV.comp b r' 0 = (cl.comp (DerivedArrowOver.u r) r 0).comp φ₁ r' 0 hr := by
  obtain ⟨ι, hι⟩ := TraceTestObjects.ex_E (b := r₂) η rfl
  have h₂ : (c₂ ≫ r) ≫ c = r₂ ≫ c := by rw [Category.assoc, hr, sq.w]
  obtain ⟨ψ₂, hψ₂⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (r₂ ≫ c) P).bij (𝟙 Wh) (r₂ ≫ c) (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.u (c₂ ≫ r)).comp φ₁ (r₂ ≫ c) 0 h₂)
  simp only at hψ₂
  obtain ⟨ψA, hψA⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (r₂ ≫ c) P).bij (𝟙 Wh) (r₂ ≫ c) (Category.id_comp _) 0 0 (add_zero 0) _).2
    (χW.comp (iV.comp b r' 0) (r₂ ≫ c) 0 sq.w)
  simp only at hψA
  have hB : ((χW.act cl 0).comp ψ₂ (𝟙 Wh) 0).comp (DerivedArrowOver.cartesianArrow (r₂ ≫ c) P) (r₂ ≫ c) 0 =
      χW.comp ((cl.comp (DerivedArrowOver.u r) r 0).comp φ₁ r' 0 hr) (r₂ ≫ c) 0 sq.w := by
    rw [DerivedArrowOver.comp_assoc (χW.act cl 0) ψ₂ (DerivedArrowOver.cartesianArrow (r₂ ≫ c) P) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
        (add_zero 0) (add_zero 0) (add_zero 0), hψ₂,
      ← DerivedArrowOver.comp_assoc χW (cl.comp (DerivedArrowOver.u r) r 0) φ₁ (rfl : c₂ ≫ r = c₂ ≫ r) hr h₂ (add_zero 0) (add_zero 0) (add_zero 0),
      ← DerivedArrowOver.comp_assoc χW cl (DerivedArrowOver.u r) (Category.comp_id c₂) (Category.id_comp r) rfl (add_zero 0) (add_zero 0) (add_zero 0),
      ← DerivedArrowOver.act_comp_u χW cl (add_zero 0),
      DerivedArrowOver.comp_assoc (χW.act cl 0) (DerivedArrowOver.u c₂) (DerivedArrowOver.u r) (Category.id_comp c₂) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.cst_comp,
      DerivedArrowOver.comp_assoc (χW.act cl 0) (DerivedArrowOver.u (c₂ ≫ r)) φ₁ (Category.id_comp _) h₂ h₂ (add_zero 0) (add_zero 0) (add_zero 0)]
  refine TraceTestObjects.test hη sq hL hχW ι hι ψA ((χW.act cl 0).comp ψ₂ (𝟙 Wh) 0) hψA hB ?_
  have eA : ψA.comp ι (𝟙 Wh) 0 = iW.act s 0 := by
    apply tr_cancel (Category.id_comp r₂) (add_zero 0) (DerivedArrowOver.cst_isCartesianOfDegree (f := r₂) (ModuleCat.of Λ Λ))
    have H : iW.comp (χ.comp b c 0) (r₂ ≫ c) 0 rfl = ψA.comp (DerivedArrowOver.cartesianArrow (r₂ ≫ c) P) (r₂ ≫ c) 0 := by
      rw [← DerivedArrowOver.comp_assoc iW χ b rfl (Category.comp_id c) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hW,
        DerivedArrowOver.comp_assoc χW iV b sq.w (Category.comp_id r') (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), hψA]
    rw [DerivedArrowOver.act_comp_u iW s (add_zero 0), DerivedArrowOver.comp_assoc ψA ι (DerivedArrowOver.u r₂) (Category.id_comp _) (Category.id_comp _)
        (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0), hι,
      ← DerivedArrowOver.comp_assoc ψA (DerivedArrowOver.tr P r₂ c (r₂ ≫ c) rfl) (DerivedArrowOver.ofD₀ η) (Category.id_comp _) (Category.comp_id _)
        (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), TraceTestObjects.L1 η rfl ψA _ iW H, hb]
  have eB : ((χW.act cl 0).comp ψ₂ (𝟙 Wh) 0).comp ι (𝟙 Wh) 0 = (χW.act cl 0).comp (ψ₂.comp ι (𝟙 Wh) 0) (𝟙 Wh) 0 :=
    DerivedArrowOver.comp_assoc _ ψ₂ ι (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (add_zero 0) (add_zero 0) (add_zero 0)
  rw [eA, eB]
  exact hEq _ (fun a hx => TraceIdempotentAction.I_off h₂ ι hι ψ₂ hψ₂ a o hx) (fun a he => TraceIdempotentAction.I_on h₂ ι hι ψ₂ hψ₂ a w he)
end TraceSingleSection
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace FibreMapContinuity
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) (A' : CompactAnalyticModel U') (A : CompactAnalyticModel U)

theorem ex_phi (hFun : StFun) : ∃ φ : C(A'.T, A.T), spc φ ≫ A.ε = A'.ε ≫ m.cb :=
  hFun A.T A'.T U.Xb U.f A.ε (A'.ε ≫ m.cb) A.an (by rw [Category.assoc, m.ov, A'.an.ovr])

variable {m A' A} {φ : C(A'.T, A.T)} (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)
include hφ

theorem phi_pt (t : A'.T) : evalPoint (φ t) ≫ A.ε = evalPoint t ≫ A'.ε ≫ m.cb := by
  rw [← evc_comp_spc, Category.assoc, hφ]

theorem phi_u (x : D) (s : U'.S) : φ (uT hH A' x s) = uT hH A x (m.π s) := by
  apply A.an.inj
  rw [phi_pt hφ, ← Category.assoc, evalPoint_uniformisation_comp, evalPoint_uniformisation_comp, ← m.hu]
  show ((U'.u x s).1 ≫ U'.j) ≫ m.cb = ((U'.u x s).1 ≫ m.c) ≫ U.j
  rw [Category.assoc, Category.assoc, m.sq.w]

theorem mem_img {t : A'.T} (h : ∃ x s, (bar hH hP hO A').u x s = t) : ∃ x s, (bar hH hP hO A).u x s = φ t := by
  obtain ⟨x, s, rfl⟩ := h
  exact ⟨x, m.π s, (phi_u hH hφ x s).symm⟩

theorem mem_pre {t : A'.T} (h : ∃ x s, (bar hH hP hO A).u x s = φ t) : ∃ x s, (bar hH hP hO A').u x s = t := by
  obtain ⟨y, hy⟩ := (mem_im hH hP hO A _).1 h
  have e : (evalPoint t ≫ A'.ε) ≫ m.cb = y ≫ U.j := by rw [Category.assoc, ← phi_pt hφ, hy]
  exact (mem_im hH hP hO A' t).2 ⟨m.sq.lift (evalPoint t ≫ A'.ε) y e, (m.sq.lift_fst _ _ _).symm⟩

theorem loc : IsLocalHomeomorph (φ ∘ (M hH hP hO A').q) := by
  have hv : IsLocalHomeomorph (M hH hP hO A').q := (M hH hP hO A').loc
  intro e
  obtain ⟨x, s, hx⟩ := e.2
  let g : D → (M hH hP hO A').E := fun x => ⟨(bar hH hP hO A').u x s, x, s, rfl⟩
  have hg0 : Continuous g := (((bar hH hP hO A').loc s).continuous).subtype_mk _
  have hg : IsLocalHomeomorph g := IsLocalHomeomorph.of_comp (show IsLocalHomeomorph ((M hH hP hO A').q ∘ g) from (bar hH hP hO A').loc s) hv hg0
  have hc : IsLocalHomeomorph ((φ ∘ (M hH hP hO A').q) ∘ g) := by
    have : ((φ ∘ (M hH hP hO A').q) ∘ g) = fun x => (bar hH hP hO A).u x (m.π s) :=
      funext fun x => phi_u hH hφ x s
    rw [this]
    exact (bar hH hP hO A).loc _
  have h1 := IsLocalHomeomorphOn.of_comp_right (s := Set.univ) hc.isLocalHomeomorphOn hg.isLocalHomeomorphOn
  exact h1 e ⟨x, trivial, Subtype.ext hx⟩

abbrev PushedLocalHomeomorph : LocalHomeoOver A.T := (M hH hP hO A').push φ (loc hH hP hO hφ)

def pm (e : (M hH hP hO A').E) : (M hH hP hO A).E := ⟨φ e.1, mem_img hH hP hO hφ e.2⟩

theorem continuous_auxFibreMap : Continuous (pm hH hP hO hφ) :=
  (φ.continuous.comp continuous_subtype_val).subtype_mk _

def pu : P Λ (PushedLocalHomeomorph hH hP hO hφ) ⟶ P Λ (M hH hP hO A) := freeSheafPushforward (pm hH hP hO hφ) (continuous_auxFibreMap hH hP hO hφ) fun _ => rfl
end FibreMapContinuity
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace FibreSectionCover
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension FibreMapContinuity
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U' U : UniformisationData₃ Λ G D} (m : U'.Mor U) (A' : CompactAnalyticModel U') (A : CompactAnalyticModel U)

instance : IsFinite m.c := m.fin
instance : Etale m.c := m.et

abbrev PulledBackCover : SmallScheme₂ := pullback (eV A) m.c
abbrev cV : PulledBackCover m A ⟶ pullback A.ε U.j := pullback.fst (eV A) m.c
abbrev gV : PulledBackCover m A ⟶ U'.X := pullback.snd (eV A) m.c
theorem sqV : IsPullback (cV m A) (gV m A) (eV A) m.c := IsPullback.of_hasPullback _ _
instance : IsFinite (cV m A) := MorphismProperty.of_isPullback (P := @IsFinite) (sqV m A).flip inferInstance
instance : Etale (cV m A) := MorphismProperty.of_isPullback (P := @Etale) (sqV m A).flip inferInstance
abbrev VpE : (SpecContinuousFunctions A.T).Etale := Scheme.Etale.mk (cV m A ≫ preimageOpenImmersion A)

theorem hom_ext {Z : SmallScheme₂} {a b : Z ⟶ PulledBackCover m A} (h₁ : a ≫ cV m A ≫ preimageOpenImmersion A = b ≫ cV m A ≫ preimageOpenImmersion A) (h₂ : a ≫ gV m A = b ≫ gV m A) :
    a = b := by
  refine (sqV m A).hom_ext ((sq A).hom_ext ?_ ?_) h₂
  · simpa [Category.assoc] using h₁
  · have w := (sqV m A).w
    rw [Category.assoc, Category.assoc, w, ← Category.assoc, ← Category.assoc, h₂]

variable {m A' A} {φ : C(A'.T, A.T)} (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)
include hφ

theorem fibre_square_comm : (preimageOpenImmersion A' ≫ spc φ) ≫ A.ε = (eV A' ≫ m.c) ≫ U.j := by
  rw [Category.assoc, hφ, ← Category.assoc, (sq A').w, Category.assoc, m.sq.w, Category.assoc]

def rp : pullback A'.ε U'.j ⟶ pullback A.ε U.j := (sq A).lift (preimageOpenImmersion A' ≫ spc φ) (eV A' ≫ m.c) (fibre_square_comm hφ)
theorem rp_comp_jV : rp hφ ≫ preimageOpenImmersion A = preimageOpenImmersion A' ≫ spc φ := (sq A).lift_fst _ _ _
theorem rp_comp_eV : rp hφ ≫ eV A = eV A' ≫ m.c := (sq A).lift_snd _ _ _

def rr : pullback A'.ε U'.j ⟶ PulledBackCover m A := (sqV m A).lift (rp hφ) (eV A') (rp_comp_eV hφ)
theorem auxMap_comp_coverMap : rr hφ ≫ cV m A = rp hφ := (sqV m A).lift_fst _ _ _
theorem rr_comp_gV : rr hφ ≫ gV m A = eV A' := (sqV m A).lift_snd _ _ _

omit hφ in
theorem key_eq0 {Z : SmallScheme₂} (p : Z ⟶ PulledBackCover m A) : ((p ≫ gV m A) ≫ U'.j) ≫ m.cb = (p ≫ cV m A ≫ preimageOpenImmersion A) ≫ A.ε := by
  have h1 : gV m A ≫ U'.j ≫ m.cb = cV m A ≫ preimageOpenImmersion A ≫ A.ε := by
    rw [m.sq.w, ← Category.assoc, ← (sqV m A).w, Category.assoc, (sq A).w]
  simp only [Category.assoc]
  rw [h1]

omit hφ in
theorem key_eq (v : CPt (VpE m A)) : ((v.1 ≫ gV m A) ≫ U'.j) ≫ m.cb = evalPoint v.tp ≫ A.ε :=
  (key_eq0 v.1).trans (congrArg (· ≫ A.ε) v.complexPoint_comp_eq_evalPoint)

omit hφ in
theorem ex_sig (v : CPt (VpE m A)) : ∃ t : A'.T, evalPoint t ≫ A'.ε = (v.1 ≫ gV m A) ≫ U'.j := by
  refine A'.an.surj ⟨(v.1 ≫ gV m A) ≫ U'.j, ?_⟩
  rw [← m.ov, ← Category.assoc, key_eq, Category.assoc, A.an.ovr, evalPoint_comp_structMap]

omit hφ in
def sig (v : CPt (VpE m A)) : (M hH hP hO A').E :=
  ⟨(ex_sig (A' := A') v).choose, (mem_im hH hP hO A' _).2 ⟨_, (ex_sig (A' := A') v).choose_spec⟩⟩

omit hφ in
theorem sig_spec (v : CPt (VpE m A)) : evalPoint (sig hH hP hO (A' := A') v).1 ≫ A'.ε = (v.1 ≫ gV m A) ≫ U'.j :=
  (ex_sig (A' := A') v).choose_spec

omit hφ in
theorem sig_eq (v : CPt (VpE m A)) (t : A'.T) (h : evalPoint t ≫ A'.ε = (v.1 ≫ gV m A) ≫ U'.j) :
    (sig hH hP hO (A' := A') v).1 = t :=
  A'.an.inj _ _ ((sig_spec hH hP hO v).trans h.symm)

theorem sig_phi (v : CPt (VpE m A)) : φ (sig hH hP hO (A' := A') v).1 = v.tp := by
  apply A.an.inj
  rw [phi_pt hφ, ← Category.assoc, sig_spec, key_eq]
end FibreSectionCover
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace FibrePointLifting
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension FibreMapContinuity FibreSectionCover
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U}
  {φ : C(A'.T, A.T)} (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)

def fV (v : CPt (VpE m A)) : (PushedLocalHomeomorph hH hP hO hφ).E →₀ Λ := Finsupp.single (sig hH hP hO v) 1

theorem lift_pt {X Y : SmallScheme₂} (a : X ⟶ Y) [IsOpenImmersion a] (v : Sp ℂ ⟶ Y)
    (h : v (IsLocalRing.closedPoint ℂ) ∈ Set.range a) : ∃ u : Sp ℂ ⟶ X, u ≫ a = v := by
  refine ⟨IsOpenImmersion.lift a v ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨p, rfl⟩
  have : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  rw [this]; exact h

theorem good_f : Good Λ (PushedLocalHomeomorph hH hP hO hφ) (fV hH hP hO hφ) := by
  intro v₀
  obtain ⟨ℓ, h0, hℓ⟩ := loc hH hP hO hφ (sig hH hP hO v₀)
  have hq : ∀ x : (M hH hP hO A').E, φ x.1 = ℓ x := fun x => congrFun hℓ x
  have ht₀ : v₀.tp ∈ ℓ.target := by
    have := ℓ.map_source h0
    rwa [← hq, sig_phi hH hP hO hφ] at this
  have hτ : ContinuousOn (fun t => (ℓ.symm t).1) ℓ.target := continuous_subtype_val.comp_continuousOn ℓ.continuousOn_symm
  have hφτ : ∀ t ∈ ℓ.target, φ ((ℓ.symm t).1) = t := fun t ht => (hq _).trans (ℓ.right_inv ht)
  obtain ⟨S, i, hi, s, hs, ⟨u₀, hu₀⟩, hu⟩ := ContinuousSectionScheme.exists_local_section_spec_continuousMap φ ℓ.open_target hτ hφτ ht₀
  have sqS : IsPullback (pullback.fst s (preimageOpenImmersion A')) (pullback.snd s (preimageOpenImmersion A')) s (preimageOpenImmersion A') := .of_hasPullback _ _
  let a₀ : pullback s (preimageOpenImmersion A') ⟶ PulledBackCover m A := pullback.snd s (preimageOpenImmersion A') ≫ rr hφ
  have ha : a₀ ≫ (cV m A ≫ preimageOpenImmersion A) = pullback.fst s (preimageOpenImmersion A') ≫ i := by
    have e1 : rr hφ ≫ cV m A ≫ preimageOpenImmersion A = preimageOpenImmersion A' ≫ spc φ := by
      rw [← Category.assoc, auxMap_comp_coverMap, rp_comp_jV]
    simp only [a₀, Category.assoc]
    rw [e1, ← Category.assoc, ← sqS.w, Category.assoc, hs]
  have ho : IsOpenImmersion a₀ := MorphismProperty.of_postcomp (W' := @Etale) @IsOpenImmersion a₀ (cV m A ≫ preimageOpenImmersion A)
    inferInstance (by rw [ha]; infer_instance)
  have hOo : IsOpen {v : CPt (VpE m A) | v.1 (IsLocalRing.closedPoint ℂ) ∈ Set.range a₀} :=
    a₀.isOpenEmbedding.isOpen_range.preimage continuous_induced_dom
  have key : ∀ v : CPt (VpE m A), v.1 (IsLocalRing.closedPoint ℂ) ∈ Set.range a₀ →
      v.tp ∈ ℓ.target ∧ sig hH hP hO (A' := A') v = ℓ.symm v.tp := by
    intro v hv
    obtain ⟨u, hu₁⟩ := lift_pt a₀ v.1 hv
    have e1 : (u ≫ pullback.fst s (preimageOpenImmersion A')) ≫ i = evalPoint v.tp := by
      rw [Category.assoc, ← ha, ← Category.assoc, hu₁]; exact v.complexPoint_comp_eq_evalPoint
    obtain ⟨h1, h2⟩ := hu _ _ e1
    refine ⟨h1, Subtype.ext (sig_eq hH hP hO v _ ?_)⟩
    have e3 : pullback.fst s (preimageOpenImmersion A') ≫ s ≫ A'.ε = pullback.snd s (preimageOpenImmersion A') ≫ eV A' ≫ U'.j := by
      rw [← Category.assoc, sqS.w, Category.assoc, (sq A').w]
    have e4 : a₀ ≫ gV m A = pullback.snd s (preimageOpenImmersion A') ≫ eV A' := by
      simp only [a₀, Category.assoc]; rw [rr_comp_gV]
    rw [← h2]
    calc ((u ≫ pullback.fst s (preimageOpenImmersion A')) ≫ s) ≫ A'.ε = u ≫ pullback.fst s (preimageOpenImmersion A') ≫ s ≫ A'.ε := by
          simp only [Category.assoc]
      _ = u ≫ pullback.snd s (preimageOpenImmersion A') ≫ eV A' ≫ U'.j := by rw [e3]
      _ = ((u ≫ a₀) ≫ gV m A) ≫ U'.j := by rw [Category.assoc u, e4]; simp only [Category.assoc]
      _ = _ := by rw [hu₁]; rfl
  have hmem : v₀.1 (IsLocalRing.closedPoint ℂ) ∈ Set.range a₀ := by
    obtain ⟨-, h2⟩ := hu u₀ _ hu₀
    have hsym : ℓ.symm v₀.tp = sig hH hP hO (A' := A') v₀ := by
      rw [← sig_phi hH hP hO hφ v₀, hq]; exact ℓ.left_inv h0
    rw [hsym] at h2
    have w1 := sig_spec hH hP hO (A' := A') v₀
    have l1 := (sq A').lift_fst _ _ w1
    have l2 := (sq A').lift_snd _ _ w1
    have w2 : u₀ ≫ s = (sq A').lift _ _ w1 ≫ preimageOpenImmersion A' := h2.trans l1.symm
    have l3 := sqS.lift_fst _ _ w2
    have l4 := sqS.lift_snd _ _ w2
    have e5 : sqS.lift _ _ w2 ≫ a₀ = v₀.1 := by
      apply hom_ext
      · have : (sqS.lift _ _ w2 ≫ a₀) ≫ cV m A ≫ preimageOpenImmersion A = u₀ ≫ i := by
          rw [Category.assoc, ha, ← Category.assoc, l3]
        exact this.trans (hu₀.trans v₀.complexPoint_comp_eq_evalPoint.symm)
      · have e4 : a₀ ≫ gV m A = pullback.snd s (preimageOpenImmersion A') ≫ eV A' := by
          simp only [a₀, Category.assoc]; rw [rr_comp_gV]
        rw [Category.assoc, e4, ← Category.assoc, l4, l2]; rfl
    rw [← e5]
    exact ⟨_, rfl⟩
  refine ⟨_, ℓ.target, 1, fun _ => ℓ.symm, fun _ => 1, hOo, hmem, ℓ.open_target, fun v hv => (key v hv).1,
    fun _ => ⟨ℓ.continuousOn_symm, fun t ht => hφτ t ht⟩, fun v hv => ?_⟩
  rw [Fin.sum_univ_one]
  exact congrArg (fun e => Finsupp.single e (1 : Λ)) (key v hv).2
end FibrePointLifting
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace TautologicalSectionClass
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension FibreMapContinuity FibreSectionCover FibrePointLifting

section gen
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {F G : Sh Λ X} (pu : F ⟶ G) {V U : X.Etale} (a : V ⟶ U)
  {P₁ : EtaleCohomologyTheory.D Λ U.left} {η : done Λ V.left ⟶ (derivedEtalePullback Λ a.left).obj P₁}

theorem two_gen (hη : IsEtaleShriek η) (τ₁ : DerivedArrowOver (𝟙 _) 0 (done Λ _) P₁)
    (hτ : DerivedArrowOver.viaEta η ((DerivedArrowOver.u a.left).comp τ₁ a.left 0) = DerivedArrowOver.id _)
    (b : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj F)) P₁) (s : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) (eh V) 0)
    (hb : DerivedArrowOver.viaEta η ((DerivedArrowOver.tr ((singleTerm₂ Λ X).obj F) a.left (eh U) (eh V) (e_w a)).comp b a.left 0) = s)
    (cl : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj G) (eh U) 0)
    (H : pu.hom.app (op V) (etSec F V s) = G.obj.map a.op (etSec G U cl))
    (pl : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj G)) ((derivedEtalePullback Λ (eh U)).obj ((singleTerm₂ Λ X).obj F)))
    (hpl : (DerivedArrowOver.cartesianArrow (eh U) _).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map pu)) (eh U) 0 = pl.comp (DerivedArrowOver.cartesianArrow (eh U) _) (eh U) 0) :
    pl.comp b (𝟙 _) 0 = cl.comp τ₁ (𝟙 _) 0 := by
  obtain ⟨pl₁, hpl₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh V) ((singleTerm₂ Λ X).obj F)).bij (𝟙 _) (eh V) (Category.id_comp _) 0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow (eh V) ((singleTerm₂ Λ X).obj G)).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map pu)) (eh V) 0)
  simp only at hpl₁
  refine TraceTestObjects.two hη τ₁ hτ _ (DerivedArrowOver.tr ((singleTerm₂ Λ X).obj G) a.left (eh U) (eh V) (e_w a)) (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _)
    pl pl₁ ?_ b _ hb _ _ (DerivedArrowOver.act_comp_u _ _ (add_zero 0)).symm ?_
  · apply tr_cancel (e_w a) (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree (eh U) ((singleTerm₂ Λ X).obj F))
    rw [DerivedArrowOver.comp_assoc _ pl (DerivedArrowOver.cartesianArrow (eh U) _) (Category.comp_id _) (Category.id_comp _) (e_w a) (add_zero 0) (add_zero 0) (add_zero 0),
      ← hpl, ← DerivedArrowOver.comp_assoc _ (DerivedArrowOver.cartesianArrow (eh U) _) _ (e_w a) (Category.comp_id _) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.tr_comp_cart_eq_cart, DerivedArrowOver.comp_assoc pl₁ _ (DerivedArrowOver.cartesianArrow (eh U) _) (Category.id_comp _) (e_w a) (e_w a) (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.tr_comp_cart_eq_cart, hpl₁]
  · have a1 : pl₁.comp s (𝟙 _) 0 = pl₁.act s 0 := (DerivedArrowOver.act_id_map pl₁ _ (add_zero 0)).symm
    rw [a1]
    apply (etSec G V).injective
    have hq : pl₁.comp (DerivedArrowOver.cartesianArrow (eh V) _) (eh V) 0 = (DerivedArrowOver.cartesianArrow (eh V) _).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map pu)) (eh V) 0 := hpl₁
    have n1 : etSec G V (pl₁.act s 0) = pu.hom.app (op V) (etSec F V s) := EtaleSectionMultiplication.etSec_nat pu V pl₁ hq s
    have n2 := etSec_res G a cl
    exact n1.trans (H.trans n2.symm)
end gen

variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U}
  {φ : C(A'.T, A.T)} (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)

def sV : PullbackHypercohomologyAlong (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) (eh (VpE m A)) 0 :=
  (etSec (P Λ (PushedLocalHomeomorph hH hP hO hφ)) (VpE m A)).symm ⟨fV hH hP hO hφ, good_f hH hP hO hφ⟩

theorem etaleSection_auxSection_eq : (etSec (P Λ (PushedLocalHomeomorph hH hP hO hφ)) (VpE m A) (sV hH hP hO hφ)) = ⟨fV hH hP hO hφ, good_f hH hP hO hφ⟩ :=
  LinearEquiv.apply_symm_apply _ _

def cE : VpE m A ⟶ PreimageEtaleScheme A := etaleHomMk (cV m A) rfl

theorem H_M : (pu hH hP hO hφ).hom.app (op (VpE m A)) (etSec (P Λ (PushedLocalHomeomorph hH hP hO hφ)) (VpE m A) (sV hH hP hO hφ)) =
    (P Λ (M hH hP hO A)).obj.map (cE (m := m) (A := A)).op (etSec (P Λ (M hH hP hO A)) (PreimageEtaleScheme A) (cls hH hP hO A)) := by
  have e2 : etSec (P Λ (M hH hP hO A)) (PreimageEtaleScheme A) (cls hH hP hO A) = ⟨one hH hP hO A, good_one hH hP hO A⟩ :=
    LinearEquiv.apply_symm_apply _ _
  rw [etaleSection_auxSection_eq, e2]
  apply Subtype.ext
  funext v
  show Finsupp.lmapDomain Λ Λ (pm hH hP hO hφ) (fV hH hP hO hφ v) = one hH hP hO A (CPt.map cE v)
  have e3 : pm hH hP hO hφ (sig hH hP hO (A' := A') v) = ⟨(CPt.map cE v).tp, mem_of_cpt hH hP hO A (CPt.map cE v)⟩ := by
    apply Subtype.ext
    show φ (sig hH hP hO (A' := A') v).1 = (CPt.map cE v).tp
    rw [sig_phi hH hP hO hφ, CPt.basePoint_map]
  refine (Finsupp.mapDomain_single (f := pm hH hP hO hφ)).trans ?_
  rw [e3]
  rfl
end TautologicalSectionClass
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace OffGraphOpen
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension FibreMapContinuity FibreSectionCover FibrePointLifting TautologicalSectionClass

theorem ex_off {W X₁ Y : SmallScheme₂} {c : X₁ ⟶ Y} [Etale c] [IsSeparated c] (b₁ b₂ : W ⟶ X₁) (hb : b₁ ≫ c = b₂ ≫ c) :
    ∃ O : W.Opens, (∀ x : Sp ℂ ⟶ W, x (IsLocalRing.closedPoint ℂ) ∉ O → x ≫ b₁ = x ≫ b₂) ∧
      ∀ t : GPt (O : SmallScheme₂), t.x ≫ O.ι ≫ b₁ ≠ t.x ≫ O.ι ≫ b₂ := by
  have hh : 𝟙 X₁ ≫ c = c := Category.id_comp c
  have := trδ_open (𝟙 X₁) c c hh
  have hc := trδ_closed (𝟙 X₁) c c hh
  let β : W ⟶ pullback c c := pullback.lift b₁ b₂ hb
  have h1 : β ≫ pullback.fst c c = b₁ := pullback.lift_fst _ _ _
  have h2 : β ≫ pullback.snd c c = b₂ := pullback.lift_snd _ _ _
  have hcl : IsClosed (Set.range (trδ (𝟙 X₁) c c hh)) := (trδ (𝟙 X₁) c c hh).isClosedEmbedding.isClosed_range
  let O : W.Opens := ⟨β ⁻¹' (Set.range (trδ (𝟙 X₁) c c hh))ᶜ, hcl.isOpen_compl.preimage β.continuous⟩
  refine ⟨O, fun x hx => ?_, fun t e => ?_⟩
  · have hx' : β (IsLocalRing.closedPoint ℂ |> x) ∈ Set.range (trδ (𝟙 X₁) c c hh) := by
      by_contra h
      exact hx h
    have := tr_off_pt (𝟙 X₁) c c hh β ⟨ℂ, x⟩ hx'
    simpa [h1, h2] using this
  · have := tr_on_graph (𝟙 X₁) c c hh (O.ι ≫ β) t (by simpa [h1, h2] using e)
    exact t.pt.2 this

variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U}
  {φ : C(A'.T, A.T)} (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)
abbrev BaseChangedEtaleCover (φ : C(A'.T, A.T)) (m : U'.Mor U) : (SpecContinuousFunctions A'.T).Etale := (bcE (spc φ)).obj (VpE m A)
abbrev r2 (φ : C(A'.T, A.T)) (m : U'.Mor U) : (BaseChangedEtaleCover φ m).left ⟶ (VpE m A).left := etaleBaseChangeFst (spc φ) (VpE m A)
theorem baseChangedEtaleCover_comm : r2 φ m ≫ eh (VpE m A) = eh (BaseChangedEtaleCover φ m) ≫ spc φ := (etaleBaseChange_isPullback (spc φ) (VpE m A)).w
include hφ

theorem sq2 : IsPullback (preimageOpenImmersion A') (rp hφ) (spc φ) (preimageOpenImmersion A) := by
  have s1 : IsPullback (eV A' ≫ m.c) (preimageOpenImmersion A') U.j (A'.ε ≫ m.cb) :=
    (IsPullback.paste_horiz (sq A').flip m.sq.flip)
  have s2 : IsPullback (rp hφ ≫ eV A) (preimageOpenImmersion A') U.j (spc φ ≫ A.ε) := by
    rw [rp_comp_eV hφ, hφ]; exact s1
  exact (IsPullback.of_right s2 (rp_comp_jV hφ) (sq A).flip).flip

def cW : BaseChangedEtaleCover φ m ⟶ PreimageEtaleScheme A' := etaleHomMk ((sq2 hφ).lift (eh (BaseChangedEtaleCover φ m)) (r2 φ m ≫ cV m A) (baseChangedEtaleCover_comm (m := m)).symm) ((sq2 hφ).lift_fst _ _ _)
theorem cW_left_comp_rp : (cW hφ).left ≫ rp hφ = r2 φ m ≫ cV m A := (sq2 hφ).lift_snd _ _ _

def rE : (PreimageEtaleScheme A').left ⟶ (PreimageEtaleScheme A).left := rp hφ
def fibreRestrictionEtale : (PreimageEtaleScheme A').left ⟶ (VpE m A).left := rr hφ
theorem fibreRestrictionEtale_comp_cE : fibreRestrictionEtale hφ ≫ (cE (m := m) (A := A)).left = rE hφ := auxMap_comp_coverMap hφ

theorem sqW : IsPullback (cW hφ).left (r2 φ m) (rE hφ) (cE (m := m) (A := A)).left := by
  have s : IsPullback (r2 φ m) ((cW hφ).left ≫ preimageOpenImmersion A') (cV m A ≫ preimageOpenImmersion A) (spc φ) := by
    have e : (cW hφ).left ≫ preimageOpenImmersion A' = eh (BaseChangedEtaleCover φ m) := e_w (cW hφ)
    rw [e]
    exact etaleBaseChange_isPullback (spc φ) (VpE m A)
  exact (IsPullback.of_bot s (cW_left_comp_rp hφ).symm (sq2 hφ).flip).flip

def dl : PreimageEtaleScheme A' ⟶ BaseChangedEtaleCover φ m :=
  etaleHomMk ((etaleBaseChange_isPullback (spc φ) (VpE m A)).lift (fibreRestrictionEtale hφ) (eh (PreimageEtaleScheme A')) (by
    have : rr hφ ≫ cV m A ≫ preimageOpenImmersion A = preimageOpenImmersion A' ≫ spc φ := by rw [← Category.assoc, auxMap_comp_coverMap, rp_comp_jV]
    exact this)) ((etaleBaseChange_isPullback (spc φ) (VpE m A)).lift_snd _ _ _)
theorem dl_left_comp_r2 : (dl hφ).left ≫ r2 φ m = fibreRestrictionEtale hφ := (etaleBaseChange_isPullback (spc φ) (VpE m A)).lift_fst _ _ _
theorem dl_comp_cW_eq_id : dl hφ ≫ cW hφ = 𝟙 _ := by
  apply e_ext
  apply (sq2 hφ).hom_ext
  · exact (e_w (dl hφ ≫ cW hφ)).trans (Category.id_comp _).symm
  · have h1 : (dl hφ).left ≫ (cW hφ).left ≫ rp hφ = rp hφ := by
      rw [cW_left_comp_rp]; exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cV m A) (dl_left_comp_r2 hφ)).trans (auxMap_comp_coverMap hφ))
    exact h1.trans (Category.id_comp _).symm
end OffGraphOpen
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace GraphRestriction
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension FibreMapContinuity FibreSectionCover FibrePointLifting TautologicalSectionClass OffGraphOpen

section gen
variable {Λ : Type} [CommRing Λ] {B : SmallScheme₂} {F : Sh Λ B} {W Z : B.Etale} (a : Z ⟶ W)
  (x : PullbackHypercohomologyAlong ((singleTerm₂ Λ B).obj F) (eh W) 0) (I : EtaleHypercohomology (done Λ W.left) 0)

theorem res_off (h : (DerivedArrowOver.u a.left).comp I a.left 0 = 0) : F.obj.map a.op (etSec F W (x.comp I (𝟙 _) 0)) = 0 := by
  have e := etSec_res F a (x.comp I (𝟙 _) 0)
  rw [← e]
  have e2 : PullbackHypercohomologyAlong.res (x.comp I (𝟙 _) 0) a.left (eh Z) (e_w a) = 0 := by
    apply tr_cancel (Category.id_comp a.left) (add_zero 0) (DerivedArrowOver.cst_isCartesianOfDegree (f := a.left) (ModuleCat.of Λ Λ))
    refine (TraceIdempotentAction.act_mul a.left _ x I).trans ?_
    rw [h, DerivedArrowOver.comp_zero, DerivedArrowOver.zero_comp]
  rw [e2, map_zero]

theorem res_on (h : (DerivedArrowOver.u a.left).comp I a.left 0 = DerivedArrowOver.u a.left) :
    F.obj.map a.op (etSec F W (x.comp I (𝟙 _) 0)) = F.obj.map a.op (etSec F W x) := by
  rw [← etSec_res F a (x.comp I (𝟙 _) 0), ← etSec_res F a x]
  congr 1
  apply tr_cancel (Category.id_comp a.left) (add_zero 0) (DerivedArrowOver.cst_isCartesianOfDegree (f := a.left) (ModuleCat.of Λ Λ))
  refine (TraceIdempotentAction.act_mul a.left _ x I).trans ?_
  rw [h]
  rfl
end gen

variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U}
  {φ : C(A'.T, A.T)} (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)

def cWp : (BaseChangedEtaleCover φ m).left ⟶ pullback A'.ε U'.j := (cW hφ).left
def fibreSecondProjection (φ : C(A'.T, A.T)) (m : U'.Mor U) : (BaseChangedEtaleCover φ m).left ⟶ PulledBackCover m A := r2 φ m
theorem cWp_j : cWp hφ ≫ preimageOpenImmersion A' = eh (BaseChangedEtaleCover φ m) := e_w (cW hφ)
theorem cWp_r : cWp hφ ≫ rp hφ = fibreSecondProjection φ m ≫ cV m A := cW_left_comp_rp hφ
omit hφ in
theorem fibreSecondProjection_comp : fibreSecondProjection φ m ≫ cV m A ≫ preimageOpenImmersion A = eh (BaseChangedEtaleCover φ m) ≫ spc φ := baseChangedEtaleCover_comm

theorem chain (p : Sp ℂ ⟶ (BaseChangedEtaleCover φ m).left) :
    ((p ≫ cWp hφ ≫ rr hφ) ≫ gV m A) ≫ U'.j = (p ≫ eh (BaseChangedEtaleCover φ m)) ≫ A'.ε := by
  simp only [Category.assoc]
  rw [← Category.assoc (rr hφ), rr_comp_gV, ← (sq A').w, ← Category.assoc (cWp hφ), cWp_j]

abbrev ov (w : CPt (BaseChangedEtaleCover φ m)) : CPt (VpE m A) := CPt.over φ (r2 φ m) baseChangedEtaleCover_comm w

theorem sig_graph (w : CPt (BaseChangedEtaleCover φ m)) (h : w.1 ≫ fibreSecondProjection φ m = w.1 ≫ cWp hφ ≫ rr hφ) :
    (sig hH hP hO (A' := A') (ov w)).1 = w.tp := by
  refine sig_eq hH hP hO _ _ ?_
  have e1 : ((w.1 ≫ fibreSecondProjection φ m) ≫ gV m A) ≫ U'.j = evalPoint w.tp ≫ A'.ε := by
    rw [h, chain hφ, w.complexPoint_comp_eq_evalPoint]
  exact e1.symm

theorem graph_sig (w : CPt (BaseChangedEtaleCover φ m)) (h : (sig hH hP hO (A' := A') (ov w)).1 = w.tp) :
    w.1 ≫ fibreSecondProjection φ m = w.1 ≫ cWp hφ ≫ rr hφ := by
  refine hom_ext m A ?_ ?_
  · have e1 : rr hφ ≫ cV m A ≫ preimageOpenImmersion A = preimageOpenImmersion A' ≫ spc φ := by rw [← Category.assoc, auxMap_comp_coverMap, rp_comp_jV]
    simp only [Category.assoc]
    rw [e1, fibreSecondProjection_comp, ← Category.assoc (cWp hφ), cWp_j]
  · apply (cancel_mono U'.j).1
    have e1 : evalPoint (sig hH hP hO (A' := A') (ov w)).1 ≫ A'.ε = ((w.1 ≫ fibreSecondProjection φ m) ≫ gV m A) ≫ U'.j :=
      sig_spec hH hP hO (A' := A') (ov w)
    rw [chain hφ, w.complexPoint_comp_eq_evalPoint, ← e1, h]
end GraphRestriction
end UniformisedCohomology
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace TraceValueComparison
set_option linter.unusedSectionVars false
open BarComplexFibres OpenPartExtension FibreMapContinuity FibreSectionCover FibrePointLifting TautologicalSectionClass OffGraphOpen GraphRestriction
variable {Λ : Type} [CommRing Λ] {G D : Type} [Group G] [TopologicalSpace D] [MulAction G D]
  (hH : StHomeo) (hP : StPtsMap) (hO : Orient G D) {U' U : UniformisationData₃ Λ G D} {m : U'.Mor U} {A' : CompactAnalyticModel U'} {A : CompactAnalyticModel U}
  {φ : C(A'.T, A.T)} (hφ : spc φ ≫ A.ε = A'.ε ≫ m.cb)

instance : Etale (cE (m := m) (A := A)).left := inferInstanceAs (Etale (cV m A))
instance : IsFinite (cE (m := m) (A := A)).left := inferInstanceAs (IsFinite (cV m A))

open scoped Classical in
theorem val_restricted_section_eq_filter (iW : DerivedArrowOver (r2 φ m) 0 ((derivedEtalePullback Λ (eh (BaseChangedEtaleCover φ m))).obj (LocalHomeoSheafComplex Λ (M hH hP hO A')))
      ((derivedEtalePullback Λ (eh (VpE m A))).obj (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))))
    (hiW : iW.comp (DerivedArrowOver.cartesianArrow (eh (VpE m A)) _) (eh (BaseChangedEtaleCover φ m) ≫ spc φ) 0 baseChangedEtaleCover_comm =
      (DerivedArrowOver.cartesianArrow (eh (BaseChangedEtaleCover φ m)) _).comp (iotaArrow φ (M hH hP hO A') (loc hH hP hO hφ)) (eh (BaseChangedEtaleCover φ m) ≫ spc φ) 0)
    (w : CPt (BaseChangedEtaleCover φ m)) :
    (show goodSub Λ (M hH hP hO A') (BaseChangedEtaleCover φ m) from
      etSec (P Λ (M hH hP hO A')) (BaseChangedEtaleCover φ m) (iW.act (sV hH hP hO hφ) 0)).1 w =
      (fV hH hP hO hφ (ov w)).filter fun e => (M hH hP hO A').q e = w.tp := by
  have key := etSec_arrow (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (iota φ (M hH hP hO A') (loc hH hP hO hφ)))
    (BaseChangedEtaleCover φ m) (VpE m A) (r2 φ m) baseChangedEtaleCover_comm iW hiW (sV hH hP hO hφ)
  have h2 : sec (((etalePullbackPushAdj Λ (spc φ)).homEquiv _ _).symm (iota (Λ := Λ) φ (M hH hP hO A') (loc hH hP hO hφ)))
      (etaleBaseChangeFst (spc φ) (VpE m A)) (etaleBaseChange_isPullback (spc φ) (VpE m A)).w =
      (iota φ (M hH hP hO A') (loc hH hP hO hφ)).hom.app (op (VpE m A)) := (sec_fst _ _).trans (adjointOnSections_homEquiv_symm _ _)
  have h3 : etSec (P Λ (M hH hP hO A')) (BaseChangedEtaleCover φ m) (iW.act (sV hH hP hO hφ) 0) =
      (iota φ (M hH hP hO A') (loc hH hP hO hφ)).hom.app (op (VpE m A))
        (etSec (P Λ (PushedLocalHomeomorph hH hP hO hφ)) (VpE m A) (sV hH hP hO hφ)) :=
    key.trans (ConcreteCategory.congr_hom h2 _)
  rw [etaleSection_auxSection_eq] at h3
  dsimp only
  rw [h3]
  rfl

theorem hEq (iW : DerivedArrowOver (r2 φ m) 0 ((derivedEtalePullback Λ (eh (BaseChangedEtaleCover φ m))).obj (LocalHomeoSheafComplex Λ (M hH hP hO A')))
      ((derivedEtalePullback Λ (eh (VpE m A))).obj (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))))
    (hiW : iW.comp (DerivedArrowOver.cartesianArrow (eh (VpE m A)) _) (eh (BaseChangedEtaleCover φ m) ≫ spc φ) 0 baseChangedEtaleCover_comm =
      (DerivedArrowOver.cartesianArrow (eh (BaseChangedEtaleCover φ m)) _).comp (iotaArrow φ (M hH hP hO A') (loc hH hP hO hφ)) (eh (BaseChangedEtaleCover φ m) ≫ spc φ) 0)
    (I : EtaleHypercohomology (done Λ (BaseChangedEtaleCover φ m).left) 0)
    (hoff : ∀ {Z : SmallScheme₂} (a : Z ⟶ (BaseChangedEtaleCover φ m).left),
      (∀ t : GPt Z, t.x ≫ a ≫ r2 φ m ≠ t.x ≫ a ≫ (cW hφ).left ≫ fibreRestrictionEtale hφ) → (DerivedArrowOver.u a).comp I a 0 = 0)
    (hon : ∀ {Z : SmallScheme₂} (a : Z ⟶ (BaseChangedEtaleCover φ m).left), a ≫ r2 φ m = a ≫ (cW hφ).left ≫ fibreRestrictionEtale hφ → (DerivedArrowOver.u a).comp I a 0 = DerivedArrowOver.u a) :
    iW.act (sV hH hP hO hφ) 0 = ((DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (M hH hP hO A')) (cW hφ).left (eh (PreimageEtaleScheme A')) (eh (BaseChangedEtaleCover φ m)) (e_w (cW hφ))).act
      (cls hH hP hO A') 0).comp I (𝟙 _) 0 := by
  classical
  apply (etSec (P Λ (M hH hP hO A')) (BaseChangedEtaleCover φ m)).injective
  apply Subtype.ext
  funext w
  refine (val_restricted_section_eq_filter hH hP hO hφ iW hiW w).trans ?_
  have ex := etSec_res (P Λ (M hH hP hO A')) (cW hφ) (cls hH hP hO A')
  have e2 : etSec (P Λ (M hH hP hO A')) (PreimageEtaleScheme A') (cls hH hP hO A') = ⟨one hH hP hO A', good_one hH hP hO A'⟩ :=
    LinearEquiv.apply_symm_apply _ _
  by_cases hg : w.1 ≫ fibreSecondProjection φ m = w.1 ≫ cWp hφ ≫ rr hφ
  · have hs := sig_graph hH hP hO hφ w hg
    have hd : (dl hφ).left ≫ r2 φ m = (dl hφ).left ≫ (cW hφ).left ≫ fibreRestrictionEtale hφ := by
      have e3 : (dl hφ).left ≫ (cW hφ).left = 𝟙 _ := congrArg (fun z => z.left) (dl_comp_cW_eq_id hφ)
      rw [dl_left_comp_r2, ← Category.assoc, e3, Category.id_comp]
    have r1 := res_on (dl hφ) (PullbackHypercohomologyAlong.res (cls hH hP hO A') (cW hφ).left (eh (BaseChangedEtaleCover φ m)) (e_w (cW hφ))) I (hon _ hd)
    have ew : CPt.map (dl hφ) (CPt.map (cW hφ) w) = w := by
      apply Subtype.ext
      apply etaleBaseChange_hom_ext
      · have e4 : (dl hφ).left ≫ etaleBaseChangeFst (spc φ) (VpE m A) = fibreRestrictionEtale hφ := dl_left_comp_r2 hφ
        show ((w.1 ≫ (cW hφ).left) ≫ (dl hφ).left) ≫ etaleBaseChangeFst (spc φ) (VpE m A) = _
        rw [Category.assoc, e4, Category.assoc]
        exact hg.symm
      · show ((w.1 ≫ (cW hφ).left) ≫ (dl hφ).left) ≫ eh (BaseChangedEtaleCover φ m) = _
        rw [Category.assoc, e_w, Category.assoc, e_w]
    have r2' := congrArg (fun z : goodSub Λ (M hH hP hO A') (PreimageEtaleScheme A') => z.1 (CPt.map (cW hφ) w)) r1
    have r4 := congrArg (fun z : goodSub Λ (M hH hP hO A') (BaseChangedEtaleCover φ m) => z.1 w)
      (ex.trans (congrArg ((P Λ (M hH hP hO A')).obj.map (cW hφ).op) e2))
    have k : ∀ z : goodSub Λ (M hH hP hO A') (BaseChangedEtaleCover φ m), z.1 (CPt.map (dl hφ) (CPt.map (cW hφ) w)) = z.1 w :=
      fun z => congrArg z.1 ew
    refine Eq.trans ?_ (((k _).symm.trans (r2'.trans (k _))).trans r4).symm
    refine (Finsupp.filter_single_of_pos (a := sig hH hP hO (A' := A') (ov w)) (b := (1 : Λ))
      (fun e => (M hH hP hO A').q e = w.tp) hs).trans ?_
    exact congrArg (fun e => Finsupp.single e (1 : Λ)) (Subtype.ext (hs.trans (CPt.basePoint_map (cW hφ) w).symm))
  · obtain ⟨O, h1, h2⟩ := ex_off (c := cV m A) (fibreSecondProjection φ m) (cWp hφ ≫ rr hφ) (by rw [Category.assoc, auxMap_comp_coverMap, cWp_r])
    have hm : w.1 (IsLocalRing.closedPoint ℂ) ∈ O := by
      by_contra hn
      exact hg (h1 w.1 hn)
    obtain ⟨u, hu⟩ := lift_pt O.ι w.1 (by rw [Scheme.Opens.range_ι]; exact hm)
    have hz : u ≫ O.ι ≫ eh (BaseChangedEtaleCover φ m) = evalPoint w.tp := by rw [← Category.assoc, hu, w.complexPoint_comp_eq_evalPoint]
    let z : CPt (BasicOpenRestriction.resE (BaseChangedEtaleCover φ m) O) := ⟨u, w.tp, hz⟩
    have ez : CPt.map (BasicOpenRestriction.resι (BaseChangedEtaleCover φ m) O) z = w := Subtype.ext hu
    have r1 := res_off (BasicOpenRestriction.resι (BaseChangedEtaleCover φ m) O) (PullbackHypercohomologyAlong.res (cls hH hP hO A') (cW hφ).left (eh (BaseChangedEtaleCover φ m)) (e_w (cW hφ))) I
      (hoff _ h2)
    have r2' := congrArg (fun y : goodSub Λ (M hH hP hO A') (BasicOpenRestriction.resE (BaseChangedEtaleCover φ m) O) => y.1 z) r1
    have k : ∀ y : goodSub Λ (M hH hP hO A') (BaseChangedEtaleCover φ m), y.1 (CPt.map (BasicOpenRestriction.resι (BaseChangedEtaleCover φ m) O) z) = y.1 w :=
      fun y => congrArg y.1 ez
    refine Eq.trans ?_ ((k _).symm.trans r2').symm
    exact Finsupp.filter_single_of_neg _ fun h => hg (graph_sig hH hP hO hφ w h)

include hφ in
theorem rE_w : rE hφ ≫ eh (PreimageEtaleScheme A) = eh (PreimageEtaleScheme A') ≫ spc φ := rp_comp_jV hφ

theorem one_M {P₁ : EtaleCohomologyTheory.D Λ (PreimageEtaleScheme A).left} {φ₁ : DerivedArrowOver (cE (m := m) (A := A)).left 0 (done Λ (VpE m A).left) P₁}
    {η : done Λ (VpE m A).left ⟶ (derivedEtalePullback Λ (cE (m := m) (A := A)).left).obj P₁} (hη : IsEtaleShriek η)
    (w : DerivedArrowOver.viaEta η φ₁ = DerivedArrowOver.id _) (o : OffDiag (𝟙 _) η φ₁)
    (b : DerivedArrowOver (𝟙 _) 0 ((derivedEtalePullback Λ (eh (PreimageEtaleScheme A))).obj (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))) P₁)
    (hb : DerivedArrowOver.viaEta η ((DerivedArrowOver.tr (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)) (cE (m := m) (A := A)).left (eh (PreimageEtaleScheme A)) (eh (VpE m A))
      (e_w cE)).comp b (cE (m := m) (A := A)).left 0) = sV hH hP hO hφ)
    (iV : DerivedArrowOver (rE hφ) 0 ((derivedEtalePullback Λ (eh (PreimageEtaleScheme A'))).obj (LocalHomeoSheafComplex Λ (M hH hP hO A'))) ((derivedEtalePullback Λ (eh (PreimageEtaleScheme A))).obj (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))))
    (hiV : iV.comp (DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A)) _) (eh (PreimageEtaleScheme A') ≫ spc φ) 0 (rE_w hφ) =
      (DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A')) _).comp (iotaArrow φ (M hH hP hO A') (loc hH hP hO hφ)) (eh (PreimageEtaleScheme A') ≫ spc φ) 0) :
    iV.comp b (rE hφ) 0 = ((cls hH hP hO A').comp (DerivedArrowOver.u (fibreRestrictionEtale hφ)) (fibreRestrictionEtale hφ) 0).comp φ₁ (rE hφ) 0 (fibreRestrictionEtale_comp_cE hφ) := by
  obtain ⟨iW, hiW⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (eh (VpE m A)) (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ))).bij (r2 φ m) (eh (BaseChangedEtaleCover φ m) ≫ spc φ) baseChangedEtaleCover_comm
    0 0 (add_zero 0) _).2
    ((DerivedArrowOver.cartesianArrow (eh (BaseChangedEtaleCover φ m)) _).comp (iotaArrow φ (M hH hP hO A') (loc hH hP hO hφ)) (eh (BaseChangedEtaleCover φ m) ≫ spc φ) 0)
  simp only at hiW
  refine TraceSingleSection.one_f hη w o (sqW hφ) (fibreRestrictionEtale_comp_cE hφ) ((DerivedArrowOver.cart_isCartesianOfDegree (eh (PreimageEtaleScheme A')) _).bdd (bounded_single₂ _))
    (DerivedArrowOver.tr_isCartesianOfDegree (LocalHomeoSheafComplex Λ (M hH hP hO A')) (cW hφ).left (eh (PreimageEtaleScheme A')) (eh (BaseChangedEtaleCover φ m)) (e_w (cW hφ))) _ b _ hb iV iW ?_ _
    (hEq hH hP hO hφ iW hiW)
  have g1 : (r2 φ m ≫ (cE (m := m) (A := A)).left) ≫ eh (PreimageEtaleScheme A) = eh (BaseChangedEtaleCover φ m) ≫ spc φ := by
    rw [Category.assoc, e_w, baseChangedEtaleCover_comm]
  have g2 : (cW hφ).left ≫ eh (PreimageEtaleScheme A') ≫ spc φ = eh (BaseChangedEtaleCover φ m) ≫ spc φ := by rw [← Category.assoc, e_w]
  apply tr_cancel g1 (add_zero 0) (DerivedArrowOver.cart_isCartesianOfDegree (eh (PreimageEtaleScheme A)) (LocalHomeoSheafComplex Λ (PushedLocalHomeomorph hH hP hO hφ)))
  rw [DerivedArrowOver.comp_assoc iW _ (DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A)) _) rfl (e_w cE) g1 (add_zero 0) (add_zero 0) (add_zero 0),
    DerivedArrowOver.tr_comp_cart_eq_cart, hiW,
    DerivedArrowOver.comp_assoc _ iV (DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A)) _) (sqW hφ).w (rE_w hφ) g1 (add_zero 0) (add_zero 0) (add_zero 0), hiV,
    ← DerivedArrowOver.comp_assoc _ (DerivedArrowOver.cartesianArrow (eh (PreimageEtaleScheme A')) _) _ (e_w (cW hφ)) rfl rfl (add_zero 0) (add_zero 0) (add_zero 0),
    DerivedArrowOver.tr_comp_cart_eq_cart]
end TraceValueComparison
end UniformisedCohomology
end
end
