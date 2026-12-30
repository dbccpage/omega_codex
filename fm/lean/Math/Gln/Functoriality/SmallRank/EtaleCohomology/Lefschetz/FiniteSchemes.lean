import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.WeightBaseChange
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z C : SmallScheme₂} {Ω : Type} [Field Ω] [IsAlgClosed Ω]

theorem wt_hhΩ_sub (n : ℤ) (hn : n ≠ 0) : Subsingleton (EtaleHypercohomology (done Λ (Sp Ω)) n) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨fun a b => (DerivedArrowOver.eq_zero_of_le a 0 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le b 0 0 (by omega)).symm⟩
  · exact (isLE_iff_hypercohomology (done Λ (Sp Ω)) 0).1 inferInstance n h

theorem wt_hhΩ_zero : Function.Bijective fun r : Λ => r • (DerivedArrowOver.id (done Λ (Sp Ω)) : EtaleHypercohomology (done Λ (Sp Ω)) 0) := by
  let pt : Sp Ω := IsLocalRing.closedPoint Ω
  have hpt : ∀ p : Sp Ω, p = pt := fun p => Subsingleton.elim _ _
  have hv : ∀ r : Λ, lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) (r • DerivedArrowOver.id (done Λ (Sp Ω))) pt = r := by
    intro r
    rw [map_smul, LocallyConstant.smul_apply, lcEquiv_id, smul_eq_mul, mul_one]
  refine ⟨fun r r' h => ?_, fun y => ⟨lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) y pt, ?_⟩⟩
  · have := congrArg (fun y => lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) y pt) h
    simp only [hv] at this
    exact this
  · apply (lcEquiv (Sp Ω) (ModuleCat.of Λ Λ)).injective
    ext p
    rw [hpt p, hv]

theorem bijective_cohomology_finite_to_points {X1 : SmallScheme₂} (c1 : X1 ⟶ Sp Ω) [IsFinite c1] (n : ℤ) :
    Function.Bijective fun (y : EtaleHypercohomology (done Λ X1) n) (a : {a : Sp Ω ⟶ X1 // a ≫ c1 = 𝟙 _}) => (DerivedArrowOver.u a.1).act y n := by
  have hF := (HH_finite_scheme_bijective_points c1 (done Λ X1) n).2
  have hβ : ∀ a : Sp Ω ⟶ X1, ∃ β : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ a).obj (done Λ X1)),
      β.comp (DerivedArrowOver.cartesianArrow a _) a 0 = DerivedArrowOver.u a ∧ β.Acyc := by
    intro a
    obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree a (done Λ X1)).bij (𝟙 _) a (Category.id_comp a) 0 0 (add_zero 0) _).2
      (DerivedArrowOver.u a)
    dsimp only at hβ
    refine ⟨β, hβ, ((DerivedArrowOver.isPush_iff_isCartesianOfDegree β).2 (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hβ]; exact DerivedArrowOver.cst_isCartesianOfDegree _)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _))).acyc⟩
  choose β hβ1 hβ2 using hβ
  have key : ∀ (y : EtaleHypercohomology (done Λ X1) n) (a : Sp Ω ⟶ X1),
      (DerivedArrowOver.u a).act y n = (β a).act ((DerivedArrowOver.cartesianArrow a _).act y n) n := by
    intro y a
    rw [DerivedArrowOver.act_act (ef := a) (a := n) (b := n) (d := 0) (β a) _ y (Category.id_comp a) (by omega) (by omega)
      (by omega), hβ1]
  have : (fun (y : EtaleHypercohomology (done Λ X1) n) (a : {a : Sp Ω ⟶ X1 // a ≫ c1 = 𝟙 _}) => (DerivedArrowOver.u a.1).act y n) =
      (fun v (a : {a : Sp Ω ⟶ X1 // a ≫ c1 = 𝟙 _}) => (β a.1).act (v a) n) ∘
        (fun y (a : {a : Sp Ω ⟶ X1 // a ≫ c1 = 𝟙 _}) => (DerivedArrowOver.cartesianArrow a.1 _).act y n) := by
    funext y a; exact key y a.1
  rw [this]
  refine Function.Bijective.comp ⟨fun v v' h => funext fun a => ((hβ2 a.1) n n (zero_add n)).1 (congrFun h a),
    fun v => ⟨fun a => ((hβ2 a.1 n n (zero_add n)).2 (v a)).choose,
      funext fun a => ((hβ2 a.1 n n (zero_add n)).2 (v a)).choose_spec⟩⟩ hF

theorem exists_finite_isBC_isPush {c : C ⟶ X} [IsFinite c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush)
    {T : SmallScheme₂} (x : T ⟶ X) :
    ∃ (X1 : SmallScheme₂) (g1 : X1 ⟶ C) (c1 : X1 ⟶ T) (_ : IsFinite c1) (P1 : D Λ T) (φ1 : DerivedArrowOver c1 0 (done Λ X1) P1)
      (χ1 : DerivedArrowOver x 0 P1 P), IsBC φ1 φ (DerivedArrowOver.u g1) χ1 ∧ φ1.IsPush := by
  obtain ⟨φ1, hb1⟩ := exists_isBC_pullback_cart φ x
  exact ⟨_, _, _, inferInstance, _, φ1, _, hb1, baseChangeAlong_integral c x φ1 φ _ _ hb1 (bounded_single₂ _) hφ⟩

end EtaleCohomologyTheory
