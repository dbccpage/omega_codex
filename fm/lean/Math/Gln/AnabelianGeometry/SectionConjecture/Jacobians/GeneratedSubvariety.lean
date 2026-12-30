import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.KernelAndImage
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianReducedClosedSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IrreducibleOverAlgClosed

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative GoodReductionJacobian

namespace Generate

section
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem deg_add (D E : Div κ F) : deg (D + E) = deg D + deg E := Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem deg_single (V : Pl κ F) (n : ℤ) : deg (Finsupp.single V n) = n := Finsupp.sum_single_index rfl

theorem map_single {G : Type} [Group G] (s : Multiplicative (Div κ F) →* G) (V : Pl κ F) (n : ℤ) :
    s (ofAdd (Finsupp.single V n)) = s (ofAdd (Finsupp.single V 1)) ^ n := by
  rw [← map_zpow, ← ofAdd_zsmul, Finsupp.smul_single, smul_eq_mul, _root_.mul_one]

theorem shift {G : Type} [CommGroup G] (s t : Multiplicative (Div κ F) →* G) (c : G)
    (h : ∀ V, t (ofAdd (Finsupp.single V 1)) = s (ofAdd (Finsupp.single V 1)) * c) (D : Div κ F) : t (ofAdd D) = s (ofAdd D) * c ^ deg D := by
  induction D using Finsupp.induction_linear with
  | zero => simp [deg]
  | add D E hD hE => rw [ofAdd_add, map_mul, map_mul, hD, hE, deg_add, zpow_add, _root_.mul_mul_mul_comm]
  | single V n => rw [map_single t, map_single s, h, deg_single, mul_zpow]

theorem value_comp {X Y : Scheme.{0}} {x : Spec (.of F) ⟶ X} {V : Pl κ F} {y : Spec (.of κ) ⟶ X} (h : Value x V y) (f : X ⟶ Y) : Value (x ≫ f) V (y ≫ f) := by
  obtain ⟨z, ev, h₁, h₂, h₃⟩ := h
  exact ⟨z ≫ f, ev, h₁, by rw [← Category.assoc, h₂], by rw [← Category.assoc, h₃]⟩

theorem spec_self : (specOver κ κ).hom = 𝟙 (Spec (.of κ)) := Spec.map_id _

def str (T : Over (Spec (.of κ))) : T ⟶ specOver κ κ := Over.homMk T.hom ((congrArg (T.hom ≫ ·) spec_self).trans (Category.comp_id _))

theorem str_ext {T : Over (Spec (.of κ))} (a b : T ⟶ specOver κ κ) : a = b := by
  have h : ∀ c : T ⟶ specOver κ κ, c.left = T.hom := fun c =>
    ((Category.comp_id _).symm.trans (congrArg (c.left ≫ ·) spec_self.symm)).trans (Over.w c)
  exact Over.OverMorphism.ext ((h a).trans (h b).symm)

theorem lift_of_mem {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω] {X Y : Over (Spec (.of κ))} (q : X ⟶ Y) [LocallyOfFiniteType q.left] (y : specOver κ Ω ⟶ Y)
    (hy : y.left (IsLocalRing.closedPoint Ω) ∈ Set.range q.left) : ∃ x : specOver κ Ω ⟶ X, x ≫ q = y := by
  let p : pullback q.left y.left ⟶ Spec (.of Ω) := pullback.snd q.left y.left
  have : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType (pullback.snd q.left y.left))
  have : JacobsonSpace ↥(pullback q.left y.left) := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨a, ha⟩ := hy
  obtain ⟨z₀, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q.left) (g := y.left) a _ ha
  obtain ⟨z, -, hz⟩ := nonempty_inter_closedPoints (X := ↥(pullback q.left y.left)) ⟨z₀, Set.mem_univ _⟩ isClosed_univ.isLocallyClosed
  have h : (pointOfClosedPoint p z hz ≫ pullback.fst q.left y.left) ≫ q.left = y.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ y.left) (pointOfClosedPoint_comp p z hz)).trans (Category.id_comp _)
  refine ⟨Over.homMk (pointOfClosedPoint p z hz ≫ pullback.fst q.left y.left) ?_, Over.OverMorphism.ext h⟩
  rw [← Over.w q, ← Category.assoc, h, Over.w]

theorem mem_range {T X Y : Over (Spec (.of κ))} (q : X ⟶ Y) (x : T ⟶ X) (a : T.left) : (x ≫ q).left a ∈ Set.range q.left :=
  ⟨x.left a, (Scheme.Hom.comp_apply _ _ _).symm⟩

theorem mem_of_points [IsAlgClosed κ] (X : Over (Spec (.of κ))) [LocallyOfFiniteType X.hom] (S : Set X.left) (hS : IsClosed S)
    (h : ∀ y : specOver κ κ ⟶ X, y.left (IsLocalRing.closedPoint κ) ∈ S) (a : X.left) : a ∈ S := by
  by_contra ha
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z, hz, hc⟩ := nonempty_inter_closedPoints (X := X.left) (Z := Sᶜ) ⟨a, ha⟩ hS.isOpen_compl.isLocallyClosed
  have h1 := h (Over.homMk (pointOfClosedPoint X.hom z hc) ((pointOfClosedPoint_comp X.hom z hc).trans spec_self.symm))
  exact hz (pointOfClosedPoint_apply X.hom z hc (IsLocalRing.closedPoint κ) ▸ h1)

theorem factor {C B X : Over (Spec (.of κ))} [IsReduced C.left] (f : C ⟶ X) (i : B ⟶ X) [IsClosedImmersion i.left] (h : ∀ a, f.left a ∈ Set.range i.left) :
    ∃ f' : C ⟶ B, f' ≫ i = f := by
  have : Surjective (pullback.fst f.left i.left) := ⟨fun a => by
    have h1 : a ∈ Set.range (pullback.fst f.left i.left) := by
      rw [Scheme.Pullback.range_fst]
      exact h a
    exact h1⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst f.left i.left)
  have e : (inv (pullback.fst f.left i.left) ≫ pullback.snd f.left i.left) ≫ i.left = f.left := by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨Over.homMk (inv (pullback.fst f.left i.left) ≫ pullback.snd f.left i.left) (by rw [← Over.w i, ← Category.assoc, e, Over.w]), Over.OverMorphism.ext e⟩

theorem exists_sum_map [IsAlgClosed κ] {C G : Over (Spec (.of κ))} [GrpObj G] [IsCommMonObj G] [IsProper C.hom] [IrreducibleSpace C.left] (f : C ⟶ G) (n : ℕ) :
    ∃ (P : Over (Spec (.of κ))) (m : P ⟶ G), IsProper P.hom ∧ IrreducibleSpace P.left ∧
      ∀ (T : Over (Spec (.of κ))) (y : T ⟶ G), (∃ p, p ≫ m = y) ↔ ∃ c : Fin n → (T ⟶ C), ∏ i, c i ≫ f = y := by
  induction n with
  | zero =>
    refine ⟨𝟙_ _, 1, inferInstanceAs (IsProper (𝟙 (Spec (.of κ)))), inferInstanceAs (IrreducibleSpace (Spec (.of κ))), fun T y => ⟨?_, ?_⟩⟩
    · rintro ⟨p, rfl⟩
      exact ⟨Fin.elim0, by rw [Fin.prod_univ_zero, MonObj.comp_one]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨toUnit T, by rw [Fin.prod_univ_zero, MonObj.comp_one]⟩
  | succ n ih =>
    obtain ⟨P, m, h₁, h₂, h₃⟩ := ih
    have := GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed C.hom
    refine ⟨C ⊗ P, (fst C P ≫ f) * (snd C P ≫ m), inferInstanceAs (IsProper (pullback.fst C.hom P.hom ≫ C.hom)),
      inferInstanceAs (IrreducibleSpace ↥(pullback C.hom P.hom)), fun T y => ⟨?_, ?_⟩⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨c, hc⟩ := (h₃ T _).1 ⟨p ≫ snd C P, rfl⟩
      refine ⟨Fin.cons (p ≫ fst C P) c, ?_⟩
      rw [Fin.prod_univ_succ, MonObj.comp_mul]
      simp only [Fin.cons_zero, Fin.cons_succ, hc, Category.assoc]
    · rintro ⟨c, rfl⟩
      obtain ⟨p, hp⟩ := (h₃ T _).2 ⟨fun i => c i.succ, rfl⟩
      refine ⟨lift (c 0) p, ?_⟩
      rw [Fin.prod_univ_succ, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, hp]

theorem exists_subvariety [CharZero κ] [IsAlgClosed κ] (A : AbelianVariety κ) (Z : Set A.X.left) (hZ : IsClosed Z) (hc : _root_.IsConnected Z)
    (t : Spec (.of κ) ⟶ Spec (.of κ)) (ht : t = 𝟙 _) (h₁ : (1 : Over.mk t ⟶ A.X).left (IsLocalRing.closedPoint κ) ∈ Z)
    (h₂ : ∀ x y : Over.mk t ⟶ A.X, x.left (IsLocalRing.closedPoint κ) ∈ Z → y.left (IsLocalRing.closedPoint κ) ∈ Z → (x * y).left (IsLocalRing.closedPoint κ) ∈ Z) :
    ∃ (B : AbelianVariety κ) (i : B.X ⟶ A.X), IsMonHom i ∧ IsClosedImmersion i.left ∧ Set.range i.left = Z := by
  subst ht
  obtain ⟨H, c, L, hi, -, hr, hL⟩ := RelativeGroupLaw.exists_isClosedImmersion_isReduced_range_eq_of_isClosed_of_mul_mem κ A.X.hom (law A.X) Z hZ h₁
    fun x y hx hy => h₂ (Over.homMk x.1 x.2) (Over.homMk y.1 y.2) hx hy
  have : ConnectedSpace H := by
    rw [← hr, ← Set.image_univ] at hc
    exact connectedSpace_iff_univ.2 ⟨hc.1.of_image, c.isClosedEmbedding.isInducing.isPreconnected_image.1 hc.2⟩
  obtain ⟨B, j, u, hj, hu, hw⟩ := KernelAndImage.exists_subvariety A c _ rfl L hL
  refine ⟨B, j, hj, hw ▸ inferInstance, ?_⟩
  rw [← hw, ← hr, Scheme.Hom.comp_base, TopCat.coe_comp, u.surjective.range_comp]
end

local instance isComm {K : Type} [Field K] (A : AbelianVariety K) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

section
variable {κ F : Type} [Field κ] [CharZero κ] [IsAlgClosed κ] [Field F] [Algebra κ F]

theorem sum_single (hv : StValue) (hF : Fn κ F) {A : AbelianVariety κ} {C : Over (Spec (.of κ))} {ξ : specOver κ F ⟶ C} (f : C ⟶ A.X) {s : DivHom κ F A}
    (hs : IsSum (ξ ≫ f) s) {V : Pl κ F} {p : specOver κ κ ⟶ C} (hp : Value ξ.left V p.left) : s (ofAdd (Finsupp.single V 1)) = p ≫ f := by
  obtain ⟨y, hy⟩ := hv.unique κ F hF κ A.X (ξ ≫ f) V
  exact Over.OverMorphism.ext (((hy _).1 (hs V)).trans ((hy _).1 (value_comp hp f.left)).symm)

theorem inversion (hv : StValue) (hm : StModel) (hd : StDivisor) (ha : StAbel) (hF : Fn κ F) (A : AbelianVariety κ) (x : specOver κ F ⟶ A.X) (s : DivHom κ F A)
    (hs : IsSum x s) : ∃ (C : Over (Spec (.of κ))) (ξ : specOver κ F ⟶ C) (f₀ f : C ⟶ A.X) (c : specOver κ κ ⟶ A.X) (pt : Pl κ F ≃ (specOver κ κ ⟶ C)) (n : ℕ),
      IsModel C ξ ∧ ξ ≫ f₀ = x ∧ f = f₀ * (str C ≫ c) ∧ (∀ V, Value ξ.left V (pt V).left) ∧ (∀ V, pt V ≫ f = s (ofAdd (Finsupp.single V 1)) * c) ∧
      (∀ V, ∃ D, deg D = 0 ∧ s (ofAdd D) = pt V ≫ f) ∧ ∀ y, (∃ a : Fin n → (specOver κ κ ⟶ C), ∏ i, a i ≫ f = y) ↔ ∃ D, deg D = 0 ∧ s (ofAdd D) = y := by
  obtain ⟨C, ξ, hC⟩ := hm.model κ F hF
  obtain ⟨pt, hpt⟩ := hm.points κ F hF C ξ hC
  obtain ⟨f₀, rfl⟩ := (hm.extend κ F hF C A.X ξ hC).2 x
  obtain ⟨n, hn⟩ := hd.riemann κ F hF
  have := (hd.discrete κ F hF).1
  obtain ⟨O⟩ : Nonempty (Pl κ F) := inferInstance
  obtain ⟨c, hc⟩ : ∃ c, c = (s (ofAdd (Finsupp.single O 1)))⁻¹ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = f₀ * (str C ≫ c) := ⟨_, rfl⟩
  have h1 : ∀ V, pt V ≫ f = s (ofAdd (Finsupp.single V 1)) * c := fun V => by
    rw [hf, MonObj.comp_mul, ← Category.assoc, str_ext (pt V ≫ str C) (𝟙 _), Category.id_comp, sum_single hv hF f₀ hs (hpt V)]
  obtain ⟨t, ht, -⟩ := hv.sum κ F hF κ A (ξ ≫ f)
  have h2 : ∀ V, t (ofAdd (Finsupp.single V 1)) = pt V ≫ f := fun V => sum_single hv hF f ht (hpt V)
  have h3 : ∀ D, deg D = 0 → t (ofAdd D) = s (ofAdd D) := fun D hD => by
    have e := shift s t c (fun V => (h2 V).trans (h1 V)) D
    rw [hD, zpow_zero, _root_.mul_one] at e
    exact e
  have h4 : ∀ (D : Div κ F) (k : ℤ), t (ofAdd (D + Finsupp.single O k)) = t (ofAdd D) := fun D k => by
    have e := map_single t O k
    rw [h2, h1, hc, mul_inv_cancel, one_zpow] at e
    rw [ofAdd_add, map_mul, e, _root_.mul_one]
  have h5 : ∀ E : Div κ F, ∃ D, deg D = 0 ∧ s (ofAdd D) = t (ofAdd E) := fun E => by
    have e : deg (E + Finsupp.single O (-deg E)) = 0 := by rw [deg_add, deg_single, add_neg_cancel]
    exact ⟨_, e, (h3 _ e).symm.trans (h4 _ _)⟩
  have h6 : ∀ Q : Fin n → Pl κ F, t (ofAdd (∑ i, Finsupp.single (Q i) 1)) = ∏ i, pt (Q i) ≫ f := fun Q => by
    rw [ofAdd_sum]
    exact (map_prod t _ _).trans (Finset.prod_congr rfl fun i _ => h2 _)
  refine ⟨C, ξ, f₀, f, c, pt, n, hC, rfl, hf, hpt, h1, fun V => h2 V ▸ h5 _, fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨a, rfl⟩
    have e := h6 fun i => pt.symm (a i)
    simp only [Equiv.apply_symm_apply] at e
    exact e ▸ h5 _
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨Q, hQ⟩ := hn (D + Finsupp.single O (n : ℤ)) (by rw [deg_add, deg_single, hD, zero_add])
    have e := ha κ F hF κ A _ t ht (D + Finsupp.single O (n : ℤ) - ∑ i, Finsupp.single (Q i) 1) (by rw [QuotientAddGroup.mk_sub, hQ, sub_self])
    rw [ofAdd_sub, map_div, div_eq_one, h4, h6, h3 D hD] at e
    exact ⟨fun i => pt (Q i), e.symm⟩

theorem mem_subgroup (hv : StValue) (hm : StModel) (hd : StDivisor) (ha : StAbel) (hF : Fn κ F) (A : AbelianVariety κ) (x : specOver κ F ⟶ A.X) (s : DivHom κ F A)
    (hs : IsSum x s) (ho : ∀ y, ∃ D, deg D = 0 ∧ s (ofAdd D) = y) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω] (H : Subgroup (specOver κ Ω ⟶ A.X))
    (h₁ : ∀ c : specOver κ κ ⟶ A.X, const Ω c ∈ H) (h₂ : ∀ (y : specOver κ Ω ⟶ A.X) (e : F →ₐ[κ] Ω), y.left = spec (e : F →+* Ω) ≫ x.left → y ∈ H)
    (y : specOver κ Ω ⟶ A.X) : y ∈ H := by
  obtain ⟨C, ξ, f₀, f, c, pt, n, hC, rfl, hf, -, -, -, hy⟩ := inversion hv hm hd ha hF A x s hs
  have := hC.proper
  have := hC.integral
  obtain ⟨P, m, hP, -, hm'⟩ := exists_sum_map f n
  have : IsProper (m.left ≫ A.X.hom) := by rw [Over.w m]; exact hP
  have : IsProper m.left := IsProper.of_comp _ A.X.hom
  have h3 := mem_of_points A.X (Set.range m.left) m.left.isClosedMap.isClosed_range fun z => by
    obtain ⟨p, rfl⟩ := (hm' _ z).2 ((hy z).2 (ho z))
    exact mem_range m p _
  obtain ⟨a, rfl⟩ := (hm' _ y).1 (lift_of_mem m y (h3 _))
  refine Subgroup.prod_mem H fun i _ => ?_
  rw [hf, MonObj.comp_mul]
  refine H.mul_mem ?_ ?_
  · rcases hm.cases κ F hF C ξ Ω (a i) hC with ⟨b, hb⟩ | ⟨e, he⟩
    · have e : a i ≫ f₀ = const Ω (b ≫ f₀) := (congrArg (· ≫ f₀) hb).trans (Category.assoc _ _ _)
      exact e ▸ h₁ _
    · exact h₂ _ e ((congrArg (· ≫ f₀.left) he).trans (Category.assoc _ _ _))
  · have e : a i ≫ str C ≫ c = const Ω c := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (str_ext _ _))
    exact e ▸ h₁ _
end

theorem points {K κ : Type} (U : Type) [Field K] [Field κ] [Field U] [Algebra K κ] [Algebra κ U] [Algebra K U] [IsScalarTower K κ U] {A : AbelianVariety K}
    {B : AbelianVariety κ} {pr : B.X.left ⟶ A.X.left} (h : IsBaseChange (algebraMap K κ) A.X B.X pr) :
    ∃ e : (specOver κ U ⟶ B.X) ≃* (specOver K U ⟶ A.X), ∀ y, (e y).left = y.left ≫ pr :=
  h.points (specOver κ U) (spec (algebraMap K U)) (by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])

end Generate
open Generate
attribute [local instance] Generate.isComm

theorem generate (hv : StValue) (hm : StModel) (hd : StDivisor) (ha : StAbel) : StGenerate := by
  intro κ F _ _ _ _ _ hF A x s hs
  obtain ⟨C, ξ, -, f, c, pt, n, hC, -, -, hpt, hc, hV, hy⟩ := inversion hv hm hd ha hF A x s hs
  have := hC.proper
  have := hC.integral
  obtain ⟨P, m, hP, hI, hm'⟩ := exists_sum_map f n
  have : IsProper (m.left ≫ A.X.hom) := by rw [Over.w m]; exact hP
  have : IsProper m.left := IsProper.of_comp _ A.X.hom
  have hZ : IsClosed (Set.range m.left) := m.left.isClosedMap.isClosed_range
  have key : ∀ y : specOver κ κ ⟶ A.X, y.left (IsLocalRing.closedPoint κ) ∈ Set.range m.left ↔ ∃ D, deg D = 0 ∧ s (ofAdd D) = y := fun y => by
    rw [← hy, ← hm']
    exact ⟨lift_of_mem m y, fun ⟨p, hp⟩ => hp ▸ mem_range m p _⟩
  obtain ⟨B, i, hi, hi', hr⟩ := exists_subvariety A _ hZ (isConnected_range m.left.continuous) _ spec_self ((key 1).2 ⟨0, rfl, map_one s⟩) fun a b h₁ h₂ => by
    obtain ⟨D, hD, e₁⟩ := (key a).1 h₁
    obtain ⟨E, hE, e₂⟩ := (key b).1 h₂
    exact (key (a * b)).2 ⟨D + E, by rw [deg_add, hD, hE, add_zero], by rw [ofAdd_add, map_mul, e₁, e₂]⟩
  obtain ⟨f', hf'⟩ := factor f i (hr ▸ mem_of_points C (f.left ⁻¹' Set.range m.left) (hZ.preimage f.left.continuous) fun p => by
    obtain ⟨V, rfl⟩ := pt.surjective p
    exact (key _).2 (hV V))
  obtain ⟨s', hs', -⟩ := hv.sum κ F hF κ B (ξ ≫ f')
  have h1 : ∀ D, deg D = 0 → s' (ofAdd D) ≫ i = s (ofAdd D) := fun D hD => by
    have e := shift s ((IsMonHom.monoidHom i _).comp s') c (fun V => by
      change s' _ ≫ i = _
      rw [sum_single hv hF f' hs' (hpt V), Category.assoc, hf', hc]) D
    rw [hD, zpow_zero, _root_.mul_one] at e
    exact e
  refine ⟨B, i, ξ ≫ f', s', hi, hi', hs', h1, fun y => ?_⟩
  obtain ⟨D, hD, e⟩ := (key (y ≫ i)).1 (hr ▸ mem_range i y _)
  have : Mono i := Over.mono_of_mono_left i
  exact ⟨D, hD, (cancel_mono i).1 ((h1 D hD).trans e)⟩

theorem closed (hp : StPicard) (hg : StGenerate) (ha : StAbel) : StClosed := by
  intro κ F _ _ _ _ _ hF
  obtain ⟨A, x, s, hs, hk⟩ := hp κ F hF
  obtain ⟨B, i, x', s', hi, -, hs', h₁, h₂⟩ := hg κ F hF A x s hs
  refine ⟨B, x', s', hs', h₂, fun D hD => ⟨fun h => hk D hD ?_, ha κ F hF κ B x' s' hs' D⟩⟩
  rw [← h₁ D hD, h, MonObj.one_comp]

theorem generates (hv : StValue) (hm : StModel) (hd : StDivisor) (ha : StAbel) : StGenerates := by
  intro κ F _ _ _ _ _ hF K _ _ _ _ A x s hs ho Ω _ _ _ _ _
  obtain ⟨B, pr, h, -⟩ := base_change.1 K κ (algebraMap K κ) A.X
  obtain ⟨u, hu⟩ := points κ h
  obtain ⟨v, hv'⟩ := points F h
  obtain ⟨w, hw⟩ := points Ω h
  obtain ⟨x', rfl⟩ := v.surjective x
  obtain ⟨s', hs', -⟩ := hv.sum κ F hF κ B x'
  have h1 : u.toMonoidHom.comp s' = s := (hv.sum κ F hF K A (v x')).unique (fun V => by
    have e := value_comp (hs' V) pr
    rw [← hv', ← hu] at e
    exact e) hs
  subst h1
  refine top_unique fun y _ => ?_
  obtain ⟨y, rfl⟩ := w.surjective y
  refine (Subgroup.mem_comap (f := w.toMonoidHom)).1 (mem_subgroup hv hm hd ha hF B x' s' hs' (fun z => ?_) Ω _ (fun c => ?_) (fun z e he => ?_) y)
  · obtain ⟨D, hD, e⟩ := ho (u z)
    exact ⟨D, hD, u.injective e⟩
  · refine Subgroup.subset_closure (Or.inl ⟨u c, Over.OverMorphism.ext ?_⟩)
    exact ((congrArg (spec (algebraMap κ Ω) ≫ ·) (hu c)).trans (Category.assoc _ _ _).symm).trans (hw (const Ω c)).symm
  · refine Subgroup.subset_closure (Or.inr ⟨e, ?_⟩)
    exact ((hw z).trans (congrArg (· ≫ pr) he)).trans ((Category.assoc _ _ _).trans (congrArg (spec (e : F →+* Ω) ≫ ·) (hv' x').symm))

end SectionsAndComplements.Jac
