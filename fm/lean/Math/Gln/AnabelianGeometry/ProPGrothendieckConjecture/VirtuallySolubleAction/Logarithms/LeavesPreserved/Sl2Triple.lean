import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeavesPreserved.SolubleLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FreeActionCyclic

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology Module
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
attribute [local instance 100] LieRing.ofAssociativeRing
theorem m2_sl (sl : SL) {C V : Type} [Field C] [CharZero C] [IsAlgClosed C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] (𝔤 : LieSubalgebra C (End C V)) (n : ¬ LieAlgebra.IsSolvable 𝔤) :
    ∃ e ∈ 𝔤, ∃ f ∈ 𝔤, IsSl2Triple ⁅e, f⁆ e f := by
  obtain ⟨e, -, f, -, -, t⟩ := (sl C 𝔤 ⊤ ⊥).1 fun o => n (Function.Injective.lieAlgebra_isSolvable (L := LieAlgebra.radical C (𝔤 ⧸ (⊥ : LieIdeal C 𝔤))) (R := C)
    (f := ⟨(⊥ : LieIdeal C 𝔤).toSubmodule.mkQ.codRestrict (LieAlgebra.radical C _).toSubmodule fun x => o trivial, rfl⟩) fun x y q => by
      simpa [sub_eq_zero] using (Submodule.Quotient.eq _).1 (congrArg Subtype.val q))
  exact ⟨e, e.2, f, f.2, fun o => t.1 (Subtype.ext o), rfl, congrArg Subtype.val t.3, congrArg Subtype.val t.4⟩
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G : Subgroup (MulAut Q)} {U : Subgroup Q} {k : MulAut Q}
theorem exists_of_holdsOffFinitelyManyWalls {B : Set Q} {R} (s : IsCutOutByPadicHoms p B) (h : HoldsOffFinitelyManyWalls B 1 R) : ∃ t ∈ FiniteOrderCharacters₂ p Q, R t := by
  obtain ⟨S, s1, s2⟩ := h
  obtain ⟨l, c, l1, l2⟩ : ∃ l : Q →* Multiplicative ℤ_[p], Continuous l ∧ (∀ b ∈ B, l b = 1) ∧ ∀ y ∈ S, (l y).toAdd ≠ 0 := by
    clear s2
    induction S using Finset.induction with
    | empty => exact ⟨1, continuous_const, by simp⟩
    | insert y S _ ih =>
      obtain ⟨l, c, l1, l2⟩ := ih fun z m => s1 z (by simp [m])
      obtain ⟨m, d, m1, m2⟩ := s y (s1 y (by simp))
      by_cases o : (l y).toAdd = 0
      · obtain ⟨n, e⟩ := ((eventually_all_finset S).2 fun z u => (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt))).mul_const
          (m z).toAdd).const_add (l z).toAdd).eventually_ne (show _ ≠ (0 : ℤ_[p]) by simpa using l2 z u)).exists
        exact ⟨l * m ^ p ^ n, c.mul (d.pow _), fun b u => by simp [l1 b u, m2 b u], Finset.forall_mem_insert .. |>.2 ⟨by simpa [o, hp.1.ne_zero] using m1, by simpa using e⟩⟩
      · exact ⟨l, c, l1, Finset.forall_mem_insert .. |>.2 ⟨o, l2⟩⟩
  obtain ⟨n, e⟩ := not_forall.1 (mt PadicInt.ext_of_toZModPow.1 (Finset.prod_ne_zero_iff.2 l2))
  obtain ⟨χ, x1, -, x2⟩ := CurveFamilyReduction.exists_locallyConstant_character_pow_eq_one (k := ℂ_[p]) (MonoidHom.id (Multiplicative ℤ_[p])) continuous_id n
  have m : ((Units.coeHom _).comp χ).comp l ∈ FiniteOrderCharacters₂ p Q := (x1.comp Units.val).comp_continuous c
  refine ⟨_, m, s2 _ m (fun b u => by simp [l1 b u]) fun y u o => e ?_⟩
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero u (by simpa using x2 (l y) 1 (by simpa using o))
variable (p U) in
def additiveMapsVanishingOn (B : Set U) : Submodule ℂ_[p] (Q → ℂ_[p]) where
  carrier := {l | IsZeroExtendedHom U l ∧ ∀ b ∈ B, l b = 0}
  add_mem' u v := ⟨⟨u.1.1.add v.1.1, fun y o => by simp [u.1.2.1 y o, v.1.2.1 y o], fun y o z r => by simp only [Pi.add_apply, u.1.2.2 y o z r, v.1.2.2 y o z r]; ring⟩, fun b o => by simp [u.2 b o, v.2 b o]⟩
  zero_mem' := ⟨⟨continuous_const, by simp⟩, by simp⟩
  smul_mem' c _ u := ⟨⟨u.1.1.const_smul c, fun y o => by simp [u.1.2.1 y o], fun y o z r => by simp [u.1.2.2 y o z r, mul_add]⟩, fun b o => by simp [u.2 b o]⟩
variable (U) in
def cosetPreservingAutomorphisms : Subgroup (MulAut Q) where
  carrier := {k | ∀ y, y⁻¹ * k y ∈ U}
  mul_mem' {a b} u v y := by simpa [mul_assoc] using mul_mem (v y) (u (b y))
  one_mem' y := by simp
  inv_mem' {a} u y := by simpa using inv_mem (u (a⁻¹ y))
omit [TopologicalSpace Q] in
theorem m2_U (h : k ∈ cosetPreservingAutomorphisms U) (y) : k y ∈ U ↔ y ∈ U := by rw [← mul_inv_cancel_left y (k y), mul_mem_cancel_right (h y)]
theorem m2_ho {l : Q → ℂ_[p]} (h : IsZeroExtendedHom U l) (c : Continuous k) (u : ∀ y, k y ∈ U ↔ y ∈ U) : IsZeroExtendedHom U (l ∘ k) :=
  ⟨h.1.comp c, fun y o => h.2.1 _ (mt (u y).1 o), fun y o z r => (congrArg l (map_mul k y z)).trans (h.2.2 _ ((u y).2 o) _ ((u z).2 r))⟩
theorem m2_N : k ∈ HomologyTrivialStabilizer p G U ↔ k ∈ G ∧ (∀ y, k y ∈ U ↔ y ∈ U) ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom U l → l ∘ k = l := by
  refine and_congr_right' ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨fun _ => Iff.rfl, fun _ _ => rfl⟩
  | mul a b _ _ u v => exact ⟨fun y => (u.1 _).trans (v.1 y), fun l o => (congrArg (· ∘ b) (u.2 l o)).trans (v.2 l o)⟩
  | inv a _ u => exact ⟨fun y => by simpa using (u.1 (a⁻¹ y)).symm, fun l o => (comp_inv_eq_and_log_eq_zero_of_comp_eq (u.2 l o)).1⟩
theorem m2_nz {θ : MulAut Q →₀ ℂ_[p]} (h : ∀ k ∈ θ.support, k ∈ HomologyTrivialStabilizer p G U) {l} (o : IsZeroExtendedHom U l) : lw θ l = 0 :=
  Finset.sum_eq_zero fun k m => by simp only [(comp_inv_eq_and_log_eq_zero_of_comp_eq ((m2_N.1 (h k m)).2.2 l o)).2, smul_zero]
theorem m2_no (c : ∀ k ∈ G, Continuous k) : G ⊓ cosetPreservingAutomorphisms U ≤ Subgroup.normalizer (HomologyTrivialStabilizer p G U : Set _) := by
  have : ∀ g ∈ G ⊓ cosetPreservingAutomorphisms U, ∀ k ∈ HomologyTrivialStabilizer p G U, g * k * g⁻¹ ∈ HomologyTrivialStabilizer p G U := fun g o k m => by
    rw [m2_N] at m ⊢
    exact ⟨mul_mem (mul_mem o.1 m.1) (inv_mem o.1), fun y => (m2_U o.2 _).trans ((m.2.1 _).trans (m2_U (inv_mem o.2) y)), fun l r => funext fun y => by
      simpa using congrFun (m.2.2 _ (m2_ho r (c g o.1) (m2_U o.2))) (g⁻¹ y)⟩
  exact fun g o k => ⟨this g o k, fun m => by simpa [mul_assoc] using this _ (inv_mem o) _ m⟩
variable [IsTopologicalGroup Q] [CompactSpace Q]
theorem m2_G {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {κ : E →* MulAut Q} (c : Continuous fun z : E × Q => κ z.1 z.2) (o : IsOpen (U : Set Q)) : (cosetPreservingAutomorphisms U).relIndex κ.range ≠ 0 :=
  relIndex_range_ne_zero_of_eventually_mem ((isCompact_univ.eventually_forall_of_forall_eventually (P := fun g y => y⁻¹ * κ g y ∈ U) fun y _ => (o.preimage (continuous_snd.inv.mul c)).mem_nhds (by simp)).mono fun g h y => h y trivial)
variable {h : ℕ} {z : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter z χ)
include u
theorem m2_fd (B : Set U) : FiniteDimensional ℂ_[p] (additiveMapsVanishingOn p U B) := by
  obtain ⟨π, -, -, d⟩ := exists_dual_basis_continuousAdditiveOn u.1 u.2.1
  refine .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] (fun i => (z i).1) ∘ₗ (additiveMapsVanishingOn p U B).subtype) (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun l o => Subtype.ext (funext fun y => ?_)))
  by_cases m : y ∈ U
  · exact (d _ ⟨l.2.1.1.continuousOn, l.2.1.2.2⟩ y m).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun o i))
  · exact l.2.1.2.1 y m
theorem m2_sa {x : Q → ℂ_[p]} (o : IsZeroExtendedHom U x) : IsCutOutByPadicHoms p {y : U | x y = 0} := fun y n => by
  obtain ⟨π, c, -, d⟩ := exists_dual_basis_continuousAdditiveOn u.1 u.2.1
  obtain ⟨μ, m⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] n
  obtain ⟨s, r⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun i => μ (x (z i))
  choose r r1 using r
  have e : ∀ v : U, algebraMap ℤ_[p] ℚ_[p] (∑ i, π i v * r i) = s.1 • μ (x v) := fun v => by
    rw [d _ ⟨o.1.continuousOn, o.2.2⟩ v v.2, map_sum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, r1, show zC p (π i v) = algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] (π i v)) from rfl, ← Algebra.smul_def (A := ℂ_[p]), map_smul, smul_eq_mul, mul_smul_comm]
  refine ⟨.mk' (fun v => .ofAdd (∑ i, π i v * r i)) fun v w => by simp only [Subgroup.coe_mul, (c _).2 _ v.2 _ w.2, add_mul, Finset.sum_add_distrib, ofAdd_add],
    continuous_ofAdd.comp (continuous_finsetSum _ fun i _ => (c i).1.domRestrict.mul continuous_const), fun q => ?_, fun b q => IsFractionRing.injective ℤ_[p] ℚ_[p] ((e b).trans ?_)⟩
  · have := e y
    rw [show ∑ i, π i y * r i = 0 from q, m, map_zero, eq_comm, smul_eq_zero_iff_left one_ne_zero] at this
    exact nonZeroDivisors.coe_ne_zero s this
  · rw [show x b = 0 from q, map_zero, smul_zero]; exact (map_zero _).symm
omit [CompactSpace Q] in
theorem m2_ex {l : U →* Multiplicative ℤ_[p]} (c : Continuous l) : ∃ x : Q → ℂ_[p], IsZeroExtendedHom U x ∧ ∀ y : U, x y = zC p (l y).toAdd :=
  IR.exists_extension_of_continuous_additive₂ u.1 (SurfaceActionWeightCriterion.isometry_zC.continuous.comp (continuous_toAdd.comp c)) fun a b => by simp
variable [T2Space Q] [TotallyDisconnectedSpace Q]
theorem homologyTrivialStabilizer_condition_of_finiteOrder (hQ : ProP p Q) {ψ} (m : ψ ∈ FiniteOrderCharacters₂ p U) : PreservesCharacter (HomologyTrivialStabilizer p G U) ψ := fun k o y => by
  obtain ⟨-, a, b⟩ := m2_N.1 o
  obtain ⟨E, e⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u)
  refine ⟨⟨_, (a y).2 y.2⟩, rfl, ?_⟩
  rw [← (e ψ m.continuous).2, ← (e ψ m.continuous).2, universal_character_eq_of_padicInt_homs_eq u (fun ψ c o => (exists_continuous_eval_mvPowerSeries (fun i => ψ (z i) - 1) fun i => by simp [o]).imp fun ev r => ⟨r.1, MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ u)
    ((ev.toMonoidHom.comp χ).eqLocus ψ) (isClosed_eq (r.1.comp u.2.2.1) c) fun i => show ev (χ _) = _ by simp [u.2.2.2, r.2])⟩) fun l c => ?_]
  obtain ⟨x, x1, x2⟩ := m2_ex u c
  exact SurfaceActionWeightCriterion.isometry_zC.injective ((x2 _).symm.trans ((congrFun (b x x1) y).trans (x2 y)))
omit u [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem condition_of_mem_additiveMapsVanishingOn {O} (le : O ≤ U) (c : IsOpenCharacteristicSubgroup O) (B : Set U) : ∀ l ∈ additiveMapsVanishingOn p U B, IsPolynomialAlongLayer l := fun l m => ⟨m.1.1, O, 2, c, fun L n o => by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 n
  have a1 := le (o a (by simp))
  have b1 := le (o b (by simp))
  funext y
  by_cases r : y ∈ U
  · simp [SurfaceGroupOuterActions.IteratedDifference₂, m.1.2.2 _ b1 _ r, m.1.2.2 _ b1 _ (mul_mem a1 r)]
  · simp [SurfaceGroupOuterActions.IteratedDifference₂, m.1.2.1, mul_mem_cancel_left, a1, b1, r]⟩
theorem m2_tri (s2 : S2) (sl : SL) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {κ : E →* MulAut Q} (cκ : Continuous fun z : E × Q => κ z.1 z.2) (H : hasLogarithmsOnFiniteSets p κ.range) (c : IsOpenCharacteristicSubgroup U)
    [FiniteDimensional ℂ_[p] (additiveMapsVanishingOn p U ∅)] (n : ¬ IsVirtuallySolubleOn κ.range {l : Q → ℂ_[p] | IsZeroExtendedHom U l}) : ∃ e f : MulAut Q →₀ ℂ_[p], (∀ k ∈ e.support ∪ f.support, k ∈ κ.range) ∧ S3 (HomologyTrivialStabilizer p κ.range U) e f ∧
      ∃ (x : Q → ℂ_[p]) (j : ℕ), IsZeroExtendedHom U x ∧ x ≠ 0 ∧ j ≠ 0 ∧ lw e x = 0 ∧ br (lw e) (lw f) x = j • x := by
  have hX := condition_of_mem_additiveMapsVanishingOn (p := p) le_rfl c ∅
  have cg g : Continuous (κ g) := cκ.comp (.prodMk_right g)
  have s : ∀ g, ∀ φ ∈ additiveMapsVanishingOn p U ∅, φ ∘ κ g ∈ additiveMapsVanishingOn p U ∅ := fun g φ m => ⟨m2_ho m.1 (cg g) fun y => ⟨fun o => by simpa using c.2 _ (cg g⁻¹) _ o, c.2 _ (cg g) y⟩, by simp⟩
  obtain ⟨Λ, h1, h2⟩ := exists_log_operators_commutator_mem_span hX H (m2_st hX cκ H (K := κ.range) (by simp) (by rintro _ ⟨g, rfl⟩; exact s g))
  obtain ⟨A, a, B, b, t⟩ := m2_sl sl (m2g Λ h2) fun o => n (by simpa [additiveMapsVanishingOn] using isVirtuallySolubleOn_of_isSolvable_log hX cκ H s (m2g Λ h2) (fun k => ⟨Λ k, Submodule.subset_span ⟨k, rfl⟩⟩) h1)
  obtain ⟨e, e1, e2⟩ := m2_r0 h1 a
  obtain ⟨f, f1, f2⟩ := m2_r0 h1 b
  obtain ⟨v, j, v0, j0, v1, v2⟩ := exists_highest_weight_vector_of_isSl2Triple s2 t
  refine ⟨e, f, fun k o => (Finset.mem_union.1 o).elim (e1 k) (f1 k), fun S o => ?_, v, j, v.2.1, fun o => v0 (Subtype.ext o), j0, by rw [← e2, v1]; rfl, by rw [← lie_apply_val_eq_bracket e2 f2, v2]; rfl⟩
  obtain ⟨W, L, -, w1, w2, w3, w4⟩ := m2_w hX H S o
  obtain ⟨A', a', e3⟩ := m2_r2 w2 e1
  obtain ⟨B', b', f3⟩ := m2_r2 w2 f1
  have m := (m2g L w3).lie_mem a' b'
  obtain ⟨α, α1, α2⟩ := w4 U c.1 (fun l o => ⟨o, by simp⟩) _ (sub_mem ((m2g L w3).lie_mem m a') (nsmul_mem a' 2)) fun l o => Subtype.ext (sub_eq_zero.2
    ((lie_apply_val_eq_bracket (lie_apply_val_eq_bracket e3 f3) e3 l).trans ((lie_apply_val_eq_bracket (lie_apply_val_eq_bracket e2 f2) e2 ⟨l, o⟩).symm.trans (by rw [t.3]; exact congrArg (2 • ·) ((e2 _).trans (e3 l).symm)))))
  obtain ⟨β, β1, β2⟩ := w4 U c.1 (fun l o => ⟨o, by simp⟩) _ (sub_mem ((m2g L w3).lie_mem m b') (neg_mem (nsmul_mem b' 2))) fun l o => Subtype.ext (sub_eq_zero.2
    ((lie_apply_val_eq_bracket (lie_apply_val_eq_bracket e3 f3) f3 l).trans ((lie_apply_val_eq_bracket (lie_apply_val_eq_bracket e2 f2) f2 ⟨l, o⟩).symm.trans (by rw [t.4]; exact congrArg (fun w => -(2 • w)) ((f2 _).trans (f3 l).symm)))))
  refine ⟨α, β, fun k o => (Finset.mem_union.1 o).elim (α1 k) (β1 k), fun φ o => ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ ψ : W, ψ.1 = φ := ⟨⟨φ, w1 φ o⟩, rfl⟩
  rw [← lie_apply_val_eq_bracket (lie_apply_val_eq_bracket e3 f3) e3, ← lie_apply_val_eq_bracket (lie_apply_val_eq_bracket e3 f3) f3, ← e3, ← f3, ← α2, ← β2]
  exact ⟨(add_sub_cancel _ _).symm, (add_sub_cancel _ _).symm⟩
end ProPGrothendieck.VirtuallySolubleAction
