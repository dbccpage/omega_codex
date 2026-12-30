import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Defs

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative Finsupp
open MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians (mapPoint)

namespace Rational

section group
variable {I G : Type} [CommGroup G] (s s' : Multiplicative (I →₀ ℤ) →* G)

theorem map_single (a : I) (n : ℤ) : s (ofAdd (single a n)) = s (ofAdd (single a 1)) ^ n := by
  rw [← map_zpow, ← ofAdd_zsmul, smul_single, smul_eq_mul, _root_.mul_one]

theorem map_eq_prod (D : I →₀ ℤ) : s (ofAdd D) = D.prod fun V n => s (ofAdd (single V 1)) ^ n := by
  induction D using Finsupp.induction_linear with
  | zero => rw [ofAdd_zero, map_one, prod_zero_index]
  | add f g hf hg => rw [ofAdd_add, map_mul, hf, hg, prod_add_index' (fun _ => zpow_zero _) fun _ _ _ => zpow_add _ _ _]
  | single a b => rw [prod_single_index (zpow_zero _), map_single]

theorem map_shift (c : G) (h : ∀ V, s' (ofAdd (single V 1)) = s (ofAdd (single V 1)) * c) (D : I →₀ ℤ) :
    s' (ofAdd D) = s (ofAdd D) * c ^ (D.sum fun _ n => n) := by
  induction D using Finsupp.induction_linear with
  | zero => rw [ofAdd_zero, map_one, map_one, sum_zero_index, zpow_zero, _root_.mul_one]
  | add f g hf hg =>
    rw [ofAdd_add, map_mul, map_mul, hf, hg, sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, zpow_add, _root_.mul_mul_mul_comm]
  | single a b => rw [sum_single_index rfl, map_single s', map_single s, h, mul_zpow]

theorem map_mapDomain (u : G →* G) (r : I → I) (h : ∀ V, s (ofAdd (single (r V) 1)) = u (s (ofAdd (single V 1)))) (D : I →₀ ℤ) :
    s (ofAdd (D.mapDomain r)) = u (s (ofAdd D)) := by
  induction D using Finsupp.induction_linear with
  | zero => rw [mapDomain_zero, ofAdd_zero, map_one, map_one]
  | add f g hf hg => rw [mapDomain_add, ofAdd_add, ofAdd_add, map_mul, map_mul, map_mul, hf, hg]
  | single a b => rw [mapDomain_single, map_single, h, map_single s a b, map_zpow]

theorem map_diff (a b : I) : s (ofAdd (single a 1 + single b (-1))) = s (ofAdd (single a 1)) * (s (ofAdd (single b 1)))⁻¹ := by
  rw [ofAdd_add, map_mul, map_single s b, zpow_neg_one]
end group

section curve
variable {K κ F : Type} [Field K] [Field κ] [Field F] [Algebra K κ] [Algebra κ F] [Algebra K F]

theorem deg_diff (a b : Pl κ F) : deg (single a 1 + single b (-1)) = 0 := by
  rw [deg, sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, sum_single_index rfl, sum_single_index rfl, add_neg_cancel]

theorem value_comp {X Y : Scheme.{0}} {x : Spec (.of F) ⟶ X} {V : Pl κ F} {y : Spec (.of κ) ⟶ X} (f : X ⟶ Y) (h : Value x V y) :
    Value (x ≫ f) V (y ≫ f) := by
  obtain ⟨z, ev, h₁, rfl, rfl⟩ := h
  exact ⟨z ≫ f, ev, h₁, (Category.assoc ..).symm, (Category.assoc ..).symm⟩

theorem exists_place (t : RingAut F) (g : κ → κ) (h : ∀ c, t (algebraMap κ F c) = algebraMap κ F (g c)) (V : Pl κ F) :
    ∃ W : Pl κ F, W.1 = V.1.comap t.toRingHom := by
  refine ⟨⟨V.1.comap t.toRingHom, fun c => ?_, fun e => V.2.2 (eq_top_iff.2 fun a _ => ?_)⟩, rfl⟩
  · change t _ ∈ V.1
    rw [h]
    exact V.2.1 _
  · have : t.symm a ∈ V.1.comap t.toRingHom := by rw [e]; trivial
    have : t (t.symm a) ∈ V.1 := this
    rwa [t.apply_symm_apply] at this

omit [Algebra K F] in
theorem exists_perm {J : Finset F} {σ : Gal(κ/K)} {t : RingAut F} (h : Lifts J σ t) :
    ∃ r : Pl κ F → Pl κ F, (∀ W, (r W).1 = W.1.comap t.symm.toRingHom) ∧ Function.Surjective r := by
  choose r hr using exists_place (κ := κ) t.symm σ.symm fun c => by
    rw [RingEquiv.symm_apply_eq, h.1, σ.apply_symm_apply]
  refine ⟨r, hr, fun V => ?_⟩
  obtain ⟨W, hW⟩ := exists_place t σ h.1 V
  refine ⟨W, Subtype.ext ?_⟩
  rw [hr, hW]
  ext a
  change t (t.symm a) ∈ V.1 ↔ _
  rw [t.apply_symm_apply]

variable [IsScalarTower K κ F] [CharZero κ] [IsAlgClosed κ] {A : AbelianVariety K}

theorem value_unique (hv : StValue) (hF : Fn κ F) {x : specOver K F ⟶ A.X} {V : Pl κ F} {y y' : specOver K κ ⟶ A.X}
    (h : Value x.left V y.left) (h' : Value x.left V y'.left) : y = y' := by
  obtain ⟨y₀, h₀⟩ := hv.unique κ F hF K A.X x V
  exact Over.OverMorphism.ext (((h₀ _).1 h).trans ((h₀ _).1 h').symm)

theorem value_const (hv : StValue) (hF : Fn κ F) (c : specOver K κ ⟶ A.X) (V : Pl κ F) : Value (const F c).left V c.left :=
  hv.const κ F hF _ c.left V

omit [Algebra K F] [IsScalarTower K κ F] in
theorem value_lift (hv : StValue) (hF : Fn κ F) {J : Finset F} {σ : Gal(κ/K)} {t : RingAut F} (h : Lifts J σ t) {V W : Pl κ F}
    (hW : W.1 = V.1.comap t.symm.toRingHom) {x : Spec (.of F) ⟶ A.X.left} {y : specOver K κ ⟶ A.X} (hx : Value x V y.left) :
    Value (spec t.toRingHom ≫ x) W (specAut σ ≫ y).left := by
  refine hv.comap κ F hF κ F hF (σ : κ →+* κ) t.toRingHom _ x y.left V W h.1 ?_ hx
  rw [hW]
  ext a
  change _ ↔ t.symm (t a) ∈ V.1
  rw [t.symm_apply_apply]

theorem normalise (hv : StValue) (hF : Fn κ F) {x : specOver K F ⟶ A.X} {s : DivHom κ F A} (h : IsJacobian x s) (W : Pl κ F) :
    ∃ (x' : specOver K F ⟶ A.X) (s' : DivHom κ F A), IsJacobian x' s' ∧ s' (ofAdd (single W 1)) = 1 ∧
      ∀ D, deg D = 0 → s' (ofAdd D) = s (ofAdd D) := by
  obtain ⟨s', hs', -⟩ := hv.sum κ F hF K A (x * const F (s (ofAdd (single W 1)))⁻¹)
  have h₁ (V) : s' (ofAdd (single V 1)) = s (ofAdd (single V 1)) * (s (ofAdd (single W 1)))⁻¹ :=
    value_unique hv hF (hs' V) (hv.mul κ F hF K A _ _ V _ _ (h.sum V) (value_const hv hF _ V)).1
  have h₂ (D) (hD : deg D = 0) : s' (ofAdd D) = s (ofAdd D) := by
    have := map_shift s s' _ h₁ D
    rwa [show (D.sum fun _ n => n) = 0 from hD, zpow_zero, _root_.mul_one] at this
  refine ⟨_, s', ⟨hs', fun y => ?_, fun D hD => ?_⟩, (h₁ W).trans (mul_inv_cancel _), h₂⟩
  · obtain ⟨D, hD, e⟩ := h.onto y
    exact ⟨D, hD, (h₂ D hD).trans e⟩
  · rw [h₂ D hD]
    exact h.ker D hD

theorem isJacobian (hd : StDivisor) (hg : StGenerates) (hF : Fn κ F) {x : specOver K F ⟶ A.X} {s : DivHom κ F A} (h : IsJacobian x s) :
    MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians.IsJacobian A x fun V => s (ofAdd (single V 1)) where
  value := h.sum
  abel D := ⟨fun e => by
    have hD := (hd.principal κ F hF D).2 (e ▸ IsOfFinAddOrder.zero)
    exact ⟨hD, (map_eq_prod s D).symm.trans ((h.ker D hD).2 e)⟩, fun e => (h.ker D e.1).1 ((map_eq_prod s D).trans e.2)⟩
  jacobi y := by
    obtain ⟨D, hD, e⟩ := h.onto y
    exact ⟨D, hD, (map_eq_prod s D).symm.trans e⟩
  generates Ω _ _ _ _ _ := by
    refine eq_top_iff.2 ((hg κ F hF K A x s h.sum h.onto Ω).ge.trans (Subgroup.closure_mono ?_))
    rintro y (⟨c, rfl⟩ | ⟨e, he⟩)
    · exact .inl ⟨c, rfl⟩
    · exact .inr ⟨e, Over.OverMorphism.ext he.symm⟩
end curve

end Rational
open Rational

theorem jacobianExists (hv : StValue) (hm : StModel) (hd : StDivisor) (hc : StConstants) (hg : StGenerates) (hj : Jacobian) (ha : Albanese) :
    MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians.JacobianExists := by
  intro K κ F₀ F _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₀ ⟨V₀, hV₀⟩
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  have alg : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  obtain ⟨hF, gal, ⟨J, gen, lift, fix⟩, hW⟩ := hc.pushout K κ F₀ F h₀
  obtain ⟨W, hW, uniq⟩ := hW V₀ hV₀
  have fixW (σ : Gal(κ/K)) (t) (h : Lifts J σ t) (W' : Pl κ F) (e : W'.1 = W.1.comap t.symm.toRingHom) : W' = W := by
    refine uniq W' (Eq.trans ?_ hW)
    rw [e]
    ext a
    change t.symm (algebraMap F₀ F a) ∈ W.1 ↔ algebraMap F₀ F a ∈ W.1
    rw [(t.symm_apply_eq).2 ((fix t).1 ⟨σ, h⟩ a).symm]
  obtain ⟨A, x₁, s₁, h₁, c₁⟩ := hj κ F hF K alg J gen lift
  obtain ⟨x, s, h, sW, hs⟩ := normalise hv hF h₁ W
  have diff (V) : s (ofAdd (single V 1 + single W (-1))) = s (ofAdd (single V 1)) :=
    (map_diff s V W).trans (by rw [sW, inv_one, _root_.mul_one])
  have comm (σ) : Commutes J s σ := fun t r ht hr D hD => by
    rw [hs D hD, hs _ ((sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl).trans hD)]
    exact c₁ σ t r ht hr D hD
  obtain ⟨α, rfl⟩ := (hc.point K F₀ F A.X).2 x gal fun t => by
    obtain ⟨σ, ht⟩ := (fix t.toRingEquiv).2 t.commutes
    obtain ⟨r, hr, onto⟩ := exists_perm ht
    refine congrArg (·.left) (hm.ext κ F hF K A.X (specAut (t.restrictScalars K) ≫ x) x fun V => ?_)
    obtain ⟨V, rfl⟩ := onto V
    refine ⟨_, value_lift hv hF ht (hr V) (h.sum V), ?_⟩
    have := comm σ _ r ht hr _ (deg_diff V W)
    rw [mapDomain_add, mapDomain_single, mapDomain_single, fixW σ _ ht _ (hr W), diff, diff] at this
    exact this ▸ h.sum (r V)
  refine ⟨A, α, _, isJacobian hd hg hF h, fun B β => ?_⟩
  obtain ⟨s', hs', -⟩ := hv.sum κ F hF K B (const F β)
  have one (σ : Gal(κ/K)) (t) (ht : Lifts J σ t) (V V' : Pl κ F) (e : V'.1 = V.1.comap t.symm.toRingHom) :
      s' (ofAdd (single V' 1)) = specAut σ ≫ s' (ofAdd (single V 1)) := by
    refine value_unique hv hF (hs' V') ?_
    have e' : spec t.toRingHom ≫ (const F β).left = (const F β).left := by
      change Spec.map _ ≫ Spec.map _ ≫ β.left = Spec.map _ ≫ β.left
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show t.toRingHom.comp (algebraMap F₀ F) = algebraMap F₀ F from RingHom.ext ((fix t).1 ⟨σ, ht⟩)]
    exact e' ▸ value_lift hv hF ht e (hs' V)
  obtain ⟨f, hf, sf⟩ := ha κ F hF K alg J A B _ s _ s' lift h hs' comm fun σ t r ht hr D _ =>
    map_mapDomain s' (MonoidHom.mk' (specAut σ ≫ ·) (MonObj.comp_mul _)) r (fun V => one σ t ht V _ (hr V)) D
  obtain ⟨c, ec⟩ := (hc.point K K κ B.X).2 (s' (ofAdd (single W 1))) inferInstance fun σ => by
    obtain ⟨t, ht⟩ := lift σ
    obtain ⟨r, hr, -⟩ := exists_perm ht
    have := one σ t ht W _ (hr W)
    rw [fixW σ t ht _ (hr W)] at this
    exact congrArg (·.left) this.symm
  refine ⟨f, c, hf, (hc.point K F₀ F B.X).1 ?_⟩
  have e : const F ((α ≫ f) * mapPoint B (Algebra.ofId K F₀) c) = (const F α ≫ f) * const F (const κ c) := by
    refine (MonObj.comp_mul _ _ _).trans (congrArg₂ _ (Category.assoc ..).symm (Over.OverMorphism.ext ?_))
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K F₀)) ≫ c.left = Spec.map _ ≫ Spec.map _ ≫ c.left
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  refine Eq.trans (hm.ext κ F hF K B.X _ _ fun V => ⟨_, hs' V, ?_⟩) e.symm
  have e₁ : s' (ofAdd (single V 1)) = (s (ofAdd (single V 1)) ≫ f) * const κ c := by
    rw [ec, ← diff, sf _ (deg_diff V W)]
    exact (inv_mul_cancel_right _ _).symm.trans (congrArg (· * _) (map_diff s' V W).symm)
  rw [e₁]
  exact (hv.mul κ F hF K B (const F α ≫ f) _ V (_ ≫ f) _ (value_comp f.left (h.sum V)) (value_const hv hF _ V)).1

end SectionsAndComplements.Jac
