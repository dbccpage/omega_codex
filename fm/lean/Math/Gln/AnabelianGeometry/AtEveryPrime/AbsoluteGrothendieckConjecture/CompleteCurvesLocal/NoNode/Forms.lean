import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.Forms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.PlaceStabilizers

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def IsDualCoordinatesAtEveryPrime {X : BaseAtEveryPrime p} (V : Subgroup X.F) {R : ℕ} (b : Fin R → X.F) (P0 : X.F → Fin R → ℤ_[p]) : Prop :=
  (∀ j, b j ∈ V) ∧ (∀ i, IsHom p V fun v => P0 v i) ∧ ∀ w : X.F → ℂ_[p], ContinuousOn w V →
    (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') → ∀ v ∈ V, w v = form (fun j => w (b j)) (P0 v)

theorem exists_isDualCoordinates_atEveryPrime (X : BaseAtEveryPrime p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ (R : ℕ) (b : Fin R → X.F) (P0 : X.F → Fin R → ℤ_[p]), IsDualCoordinatesAtEveryPrime V b P0 := by
  classical
  obtain ⟨h, a, b, hS, -⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p X.hyp.1.2.2.1 X.α X.β X.hyp.2.1 V hV
  choose l hl hlv using AbsoluteGrothendieck.SecondMomentModules.Mod.exists_hom_dual_surfaceGenerators p hS
  have ha : ∀ i, AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b (Fin.castAdd h i) = a i := fun i => Fin.append_left _ _ i
  have hb : ∀ i, AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b (Fin.natAdd h i) = b i := fun i => Fin.append_right _ _ i
  refine ⟨h + h, AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b, fun v i => l i v, fun j => ?_, hl, fun w hc hw v hv => ?_⟩
  · induction j using Fin.addCases with
    | left i => rw [ha]; exact (a i).2
    | right i => rw [hb]; exact (b i).2
  · have key : ∀ j, w (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b j) -
        ∑ i, GaussFieldAbelConverse.zc p (l i (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b j)) * w (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b i) = 0 := fun j => by
      simp [hlv, apply_ite (GaussFieldAbelConverse.zc p)]
    have h1 := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_zero_of_surf (p := p) V hV a b hS
      (fun y : V => w y - ∑ i, GaussFieldAbelConverse.zc p (l i y) * w (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b i))
      ⟨(continuousOn_iff_continuous_restrict.1 hc).sub (continuous_finset_sum _ fun i _ =>
        (continuous_zc_weightOneForms.comp (continuousOn_iff_continuous_restrict.1 (hl i).1)).mul continuous_const), fun x y => by
        simp only [Subgroup.coe_mul, hw _ x.2 _ y.2, (hl _).2 _ x.2 _ y.2, map_add, add_mul, Finset.sum_add_distrib]
        ring⟩ (fun i => by rw [← ha]; exact key _) (fun i => by rw [← hb]; exact key _)
    have h2 : w v - ∑ i, GaussFieldAbelConverse.zc p (l i v) * w (AbsoluteGrothendieck.SecondMomentModules.Mod.surfaceGenerators a b i) = 0 := congrFun h1 ⟨v, hv⟩
    rw [sub_eq_zero] at h2
    rw [h2, form]

theorem padicHom_eq_sum_of_isDualCoordinates_atEveryPrime {X : BaseAtEveryPrime p} {V : Subgroup X.F} {R : ℕ} {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]}
    (h : IsDualCoordinatesAtEveryPrime V b P0) (l : X.F → ℤ_[p]) (hl : IsHom p V l) (v : X.F) (hv : v ∈ V) :
    l v = ∑ j, P0 v j * l (b j) := by
  apply zc_injective_weightOneForms
  rw [h.2.2 (fun v => GaussFieldAbelConverse.zc p (l v)) (continuous_zc_weightOneForms.comp_continuousOn hl.1)
    (fun x hx y hy => by rw [hl.2 x hx y hy, map_add]) v hv]
  simp [form]

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem om_logFormPullbackAt_cxT_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (x' : T.KK)
    (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) (hx' : Dx x' ≠ 0) (Q : Set X.F) {h m : ℕ}
    (c : Fin h → ℂ_[p]) (P : X.F → Fin h → ℤ_[p]) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK)
    (hD : LogFormPullbackAt p x' T.a Q c P a g) : LogFormPullbackAt p T.x T.a Q c P a (fun i => g i * Dx x') := by
  refine logFormPullbackAt_coordinate_change T.x x' (Dx x') T.a Q c P a g ?_ hD
  intro n G io hs hx L x0 F hL D hxL hD1
  obtain ⟨-, hP2⟩ := hP X A T
  obtain ⟨-, hP3⟩ := hP2 n G io hs hx
  obtain ⟨-, hB, -, -⟩ := hP3 L x0 F hL D hxL hD1
  obtain ⟨L', x1, F', hL', D', hLL, hB', hD', hag⟩ := hB {x'}
  have hxL' : io T.x ∈ L' := hLL hxL
  obtain ⟨⟨k0, hk0⟩, -, -, hch⟩ := hP3 L' x1 F' hL' D' hxL' hD'
  have hx'L : io x' ∈ L' := hB' x' (Finset.mem_singleton_self _)
  refine ⟨L', x1, F', hL', D', hx'L, fun hC => ?_, hD', fun k => ?_⟩
  · have e := hch Dx hDx x' hx'L k0
    have h0 : D' k0 (io x') = 0 := (hD' k0).2.2.2.1 _ hC
    rw [h0] at e
    have : io (Dx x') = 0 := by
      rcases mul_eq_zero.1 e.symm with h | h
      · exact h
      · exact absurd h hk0
    exact hx' ((map_eq_zero io).1 this)
  · rw [hch Dx hDx x' hx'L k, hag k _ hxL]

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

def TwistedConstantsFieldAtEveryPrime (T : Pre0AtEveryPrime A) (_τ : padicAbsGaloisGroup p) : Type := T.KK
variable (T : Pre0AtEveryPrime A) (τ : padicAbsGaloisGroup p)

instance instFieldTwistedConstantsFieldAtEveryPrime : Field (TwistedConstantsFieldAtEveryPrime T τ) := T.iF

instance twistedField_algebra_ratFunc_atEveryPrime : Algebra (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T τ) :=
  ((algebraMap (RatFunc (Qb p)) T.KK).comp (ratFuncCoeffAutomorphism τ).toRingHom).toAlgebra

instance omAlgQAtEveryPrime : Algebra (Qb p) (TwistedConstantsFieldAtEveryPrime T τ) :=
  ((algebraMap (Qb p) T.KK).comp (τ : Qb p →+* Qb p)).toAlgebra

theorem algebraMap_twistedConstantsField_const_atEveryPrime (s : Qb p) : algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T τ) s = (algebraMap (Qb p) T.KK (τ s) : T.KK) := rfl

theorem algebraMap_twistedConstantsField_ratFunc_atEveryPrime (r : RatFunc (Qb p)) :
    algebraMap (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T τ) r = (algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism τ r) : T.KK) := rfl

instance twistedField_isScalarTower_atEveryPrime : IsScalarTower (Qb p) (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T τ) :=
  IsScalarTower.of_algebraMap_eq fun s => by
    rw [algebraMap_twistedConstantsField_const_atEveryPrime, algebraMap_twistedConstantsField_ratFunc_atEveryPrime, ratFuncCoeffAutomorphism_C, ← IsScalarTower.algebraMap_apply]

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X)

theorem continuous_galoisAction_on_kernel_atEveryPrime (u : A.G1) : Continuous fun y : X.F => A.ρ1 u y :=
  A.cont.comp (continuous_const.prodMk continuous_id)

def omKAtEveryPrime (f : ArithSemidirectProductAtEveryPrime A) : X.F ≃* X.F := (A.ρ1 f.right).trans (MulAut.conj f.left)

theorem kernelConjEquiv_apply_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (v : X.F) : omKAtEveryPrime A f v = f.left * A.ρ1 f.right v * f.left⁻¹ := rfl

theorem galoisAction_apply_inv_self_atEveryPrime (u : A.G1) (y : X.F) : A.ρ1 u (A.ρ1 u⁻¹ y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem galoisAction_inv_apply_self_atEveryPrime (u : A.G1) (y : X.F) : A.ρ1 u⁻¹ (A.ρ1 u y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

theorem conj_inl_eq_inl_kernelConjEquiv_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (v : X.F) :
    f * SemidirectProduct.inl v * f⁻¹ = SemidirectProduct.inl (omKAtEveryPrime A f v) := by
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.left_inl,
      SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, galoisAction_apply_inv_self_atEveryPrime, kernelConjEquiv_apply_atEveryPrime]
  · simp

theorem kernelConjEquiv_symm_apply_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (v : X.F) :
    (omKAtEveryPrime A f).symm v = A.ρ1 f.right⁻¹ (f.left⁻¹ * v * f.left) := by
  apply (omKAtEveryPrime A f).injective
  rw [MulEquiv.apply_symm_apply, kernelConjEquiv_apply_atEveryPrime, galoisAction_apply_inv_self_atEveryPrime]
  group

theorem inv_conj_inl_eq_inl_kernelConjEquiv_symm_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (v : X.F) :
    f⁻¹ * SemidirectProduct.inl v * f = SemidirectProduct.inl ((omKAtEveryPrime A f).symm v) := by
  have h := conj_inl_eq_inl_kernelConjEquiv_atEveryPrime A f ((omKAtEveryPrime A f).symm v)
  rw [MulEquiv.apply_symm_apply] at h
  rw [← h]
  group

theorem continuous_kernelConjEquiv_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) : Continuous (omKAtEveryPrime A f) :=
  (continuous_const.mul (continuous_galoisAction_on_kernel_atEveryPrime A f.right)).mul continuous_const

theorem continuous_kernelConjEquiv_symm_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) : Continuous (omKAtEveryPrime A f).symm := by
  have : ((omKAtEveryPrime A f).symm : X.F → X.F) = fun v => A.ρ1 f.right⁻¹ (f.left⁻¹ * v * f.left) :=
    funext (kernelConjEquiv_symm_apply_atEveryPrime A f)
  rw [this]
  exact (continuous_galoisAction_on_kernel_atEveryPrime A _).comp ((continuous_const.mul continuous_id).mul continuous_const)

theorem semidirect_conj_right_atEveryPrime (f e : ArithSemidirectProductAtEveryPrime A) : (f * e * f⁻¹).right = f.right * e.right * f.right⁻¹ := by simp

theorem semidirect_conj_left_atEveryPrime (f e : ArithSemidirectProductAtEveryPrime A) :
    (f * e * f⁻¹).left = omKAtEveryPrime A f e.left * (f.left * A.ρ1 (f * e * f⁻¹).right f.left⁻¹) := by
  rw [semidirect_conj_right_atEveryPrime]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.mul_right,
    kernelConjEquiv_apply_atEveryPrime, map_mul, MulAut.mul_apply, galoisAction_apply_inv_self_atEveryPrime]
  group

theorem om_openSubgroupNhds_atEveryPrime (S : Set A.G1) (hS : IsOpen S) (h1 : (1 : A.G1) ∈ S) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ W → u ∈ S := by
  have ho : IsOpen (Subtype.val '' S : Set (padicAbsGaloisGroup p)) := A.G1_open.isOpenMap_subtype_val S hS
  have hm : (Subtype.val '' S : Set (padicAbsGaloisGroup p)) ∈ 𝓝 (1 : padicAbsGaloisGroup p) := ho.mem_nhds ⟨1, h1, rfl⟩
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).1 hm
  have := hE
  refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun u hu => ?_⟩
  obtain ⟨u0, hu0, he⟩ := hsub hu
  rwa [Subtype.ext he] at hu0

theorem exists_open_subgroup_mul_galoisAction_inv_mem_atEveryPrime (y : X.F) (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ W → y * A.ρ1 u y⁻¹ ∈ N := by
  refine om_openSubgroupNhds_atEveryPrime A {u | y * A.ρ1 u y⁻¹ ∈ N} ?_ ?_
  · exact hN.preimage (continuous_const.mul (A.cont.comp (continuous_id.prodMk continuous_const)))
  · show y * A.ρ1 1 y⁻¹ ∈ N
    rw [map_one, MulAut.one_apply, mul_inv_cancel]
    exact N.one_mem

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (f : ArithSemidirectProductAtEveryPrime A)

abbrev omSAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

theorem galoisProjection_conj_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) : omSAtEveryPrime (f * e * f⁻¹) = omSAtEveryPrime f * omSAtEveryPrime e * (omSAtEveryPrime f)⁻¹ := by
  simp [omSAtEveryPrime]

theorem galoisProjection_inv_conj_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) : omSAtEveryPrime (f⁻¹ * e * f) = (omSAtEveryPrime f)⁻¹ * omSAtEveryPrime e * omSAtEveryPrime f := by
  simp [omSAtEveryPrime]

def omEAtEveryPrime : Subgroup (ArithSemidirectProductAtEveryPrime A) := T.E.map ((MulAut.conj f : ArithSemidirectProductAtEveryPrime A ≃* ArithSemidirectProductAtEveryPrime A) : ArithSemidirectProductAtEveryPrime A →* ArithSemidirectProductAtEveryPrime A)

theorem mem_conjActingSubgroup_iff_atEveryPrime (x : ArithSemidirectProductAtEveryPrime A) : x ∈ omEAtEveryPrime T f ↔ f⁻¹ * x * f ∈ T.E := by
  rw [omEAtEveryPrime, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

def conjSubgroupEquivAtEveryPrime : T.E ≃* omEAtEveryPrime T f := MulEquiv.subgroupMap (MulAut.conj f) T.E

theorem conjSubgroupEquiv_apply_atEveryPrime (e : T.E) : ((conjSubgroupEquivAtEveryPrime T f e : omEAtEveryPrime T f) : ArithSemidirectProductAtEveryPrime A) = f * e * f⁻¹ := by
  rfl

theorem conjSubgroupEquiv_symm_atEveryPrime (e' : omEAtEveryPrime T f) : (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProductAtEveryPrime A) = f⁻¹ * e' * f := by
  have h := conjSubgroupEquiv_apply_atEveryPrime T f ((conjSubgroupEquivAtEveryPrime T f).symm e')
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]; group

def conjSubgroupActionAtEveryPrime : omEAtEveryPrime T f →* RingAut (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹) := T.act.comp (conjSubgroupEquivAtEveryPrime T f).symm.toMonoidHom

theorem conjSubgroupAction_apply_atEveryPrime (e' : omEAtEveryPrime T f) (z : T.KK) : conjSubgroupActionAtEveryPrime T f e' z = T.act ((conjSubgroupEquivAtEveryPrime T f).symm e') z := rfl

theorem conjSubgroupAction_iso_atEveryPrime (e : T.E) (z : T.KK) : conjSubgroupActionAtEveryPrime T f (conjSubgroupEquivAtEveryPrime T f e) z = T.act e z := by
  rw [conjSubgroupAction_apply_atEveryPrime, MulEquiv.symm_apply_apply]

theorem conjSubgroupAction_algebraMap_const_atEveryPrime (e' : omEAtEveryPrime T f) (s : Qb p) :
    conjSubgroupActionAtEveryPrime T f e' (algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹) s) =
      algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹) ((((e' : ArithSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) s) := by
  rw [algebraMap_twistedConstantsField_const_atEveryPrime, algebraMap_twistedConstantsField_const_atEveryPrime, conjSubgroupAction_apply_atEveryPrime, T.semi]
  congr 1
  have h := galoisProjection_inv_conj_atEveryPrime f (e' : ArithSemidirectProductAtEveryPrime A)
  simp only [omSAtEveryPrime] at h
  rw [← conjSubgroupEquiv_symm_atEveryPrime T f e'] at h
  rw [h, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  congr 2
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem conjSubgroupAction_algebraMap_ratFunc_atEveryPrime (e' : omEAtEveryPrime T f) (he : (e' : ArithSemidirectProductAtEveryPrime A).right = 1) (r : RatFunc (Qb p)) :
    conjSubgroupActionAtEveryPrime T f e' (algebraMap (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹) r) =
      algebraMap (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹) r := by
  rw [algebraMap_twistedConstantsField_ratFunc_atEveryPrime, conjSubgroupAction_apply_atEveryPrime]
  refine T.fixX _ ?_ _
  rw [conjSubgroupEquiv_symm_atEveryPrime]
  simp [he]

theorem conjSubgroupAction_injective_atEveryPrime : Function.Injective (conjSubgroupActionAtEveryPrime T f) :=
  T.faith.comp (conjSubgroupEquivAtEveryPrime T f).symm.injective

theorem isClosed_inl_mem_conjActingSubgroup_atEveryPrime : IsClosed {d : X.F | SemidirectProduct.inl d ∈ omEAtEveryPrime T f} := by
  have h : {d : X.F | SemidirectProduct.inl d ∈ omEAtEveryPrime T f} =
      (omKAtEveryPrime A f).symm ⁻¹' {d : X.F | SemidirectProduct.inl d ∈ T.E} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_conjActingSubgroup_iff_atEveryPrime, inv_conj_inl_eq_inl_kernelConjEquiv_symm_atEveryPrime]
  rw [h]
  exact T.D_closed.preimage (continuous_kernelConjEquiv_symm_atEveryPrime A f)

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (f : ArithSemidirectProductAtEveryPrime A)

theorem galoisAction_left_eq_conj_left_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) :
    A.ρ1 f.right e.left = f.left⁻¹ * (f * e * f⁻¹).left * A.ρ1 (f * e * f⁻¹).right f.left := by
  rw [semidirect_conj_left_atEveryPrime, kernelConjEquiv_apply_atEveryPrime, map_inv]
  group

theorem exists_open_conjSubgroupAction_eq_self_atEveryPrime (z : T.KK) : ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : omEAtEveryPrime T f, (e : ArithSemidirectProductAtEveryPrime A).left ∈ N →
      (((e : ArithSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → conjSubgroupActionAtEveryPrime T f e z = z := by
  obtain ⟨N, U, hN, hU, hz⟩ := T.cont z
  let N1 : Subgroup X.F := N.comap (A.ρ1 f.right⁻¹).toMonoidHom
  have hN1 : IsOpen (N1 : Set X.F) := hN.preimage (continuous_galoisAction_on_kernel_atEveryPrime A _)
  let N' : Subgroup X.F := N1.comap (MulAut.conj f.left⁻¹).toMonoidHom
  have hN' : IsOpen (N' : Set X.F) :=
    hN1.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨W, hW, hW1⟩ := exists_open_subgroup_mul_galoisAction_inv_mem_atEveryPrime A f.left⁻¹ N1 hN1
  let U' : Subgroup (padicAbsGaloisGroup p) := U.comap (MulAut.conj (omSAtEveryPrime f)⁻¹).toMonoidHom ⊓ W
  have hU' : IsOpen (U' : Set (padicAbsGaloisGroup p)) :=
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW
  refine ⟨N', U', hN', hU', fun e' h1 h2 => ?_⟩
  rw [conjSubgroupAction_apply_atEveryPrime]
  have he : (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProductAtEveryPrime A) = f⁻¹ * e' * f := conjSubgroupEquiv_symm_atEveryPrime T f e'
  have he' : (e' : ArithSemidirectProductAtEveryPrime A) = f * ((conjSubgroupEquivAtEveryPrime T f).symm e' : ArithSemidirectProductAtEveryPrime A) * f⁻¹ := by rw [he]; group
  refine hz _ ?_ ?_
  · have h3 := galoisAction_left_eq_conj_left_atEveryPrime f (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProductAtEveryPrime A)
    rw [← he'] at h3
    have h4 : A.ρ1 f.right (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProductAtEveryPrime A).left ∈ N1 := by
      rw [h3]
      have h5 : f.left⁻¹ * (e' : ArithSemidirectProductAtEveryPrime A).left * f.left⁻¹⁻¹ ∈ N1 := h1
      have h6 := hW1 (e' : ArithSemidirectProductAtEveryPrime A).right h2.2
      rw [inv_inv] at h5 h6
      have h7 := N1.mul_mem h5 h6
      convert h7 using 1
      group
    have h8 : A.ρ1 f.right⁻¹ (A.ρ1 f.right (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProductAtEveryPrime A).left) ∈ N := h4
    rwa [galoisAction_inv_apply_self_atEveryPrime] at h8
  · have h9 := galoisProjection_inv_conj_atEveryPrime f (e' : ArithSemidirectProductAtEveryPrime A)
    rw [← he] at h9
    show omSAtEveryPrime (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProductAtEveryPrime A) ∈ U
    rw [h9]
    have h10 : (omSAtEveryPrime f)⁻¹ * omSAtEveryPrime (e' : ArithSemidirectProductAtEveryPrime A) * (omSAtEveryPrime f)⁻¹⁻¹ ∈ U := h2.1
    rwa [inv_inv] at h10

theorem exists_open_subset_image_conjActingSubgroup_atEveryPrime (N' : Subgroup X.F) (hN' : IsOpen (N' : Set X.F)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ τ ∈ U, ∃ e : omEAtEveryPrime T f, (e : ArithSemidirectProductAtEveryPrime A).left ∈ N' ∧ (((e : ArithSemidirectProductAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = τ := by
  let N : Subgroup X.F := N'.comap (omKAtEveryPrime A f).toMonoidHom
  have hN : IsOpen (N : Set X.F) := hN'.preimage (continuous_kernelConjEquiv_atEveryPrime A f)
  obtain ⟨U, hU, hU1⟩ := T.img N hN
  obtain ⟨W, hW, hW1⟩ := exists_open_subgroup_mul_galoisAction_inv_mem_atEveryPrime A f.left N' hN'
  refine ⟨U.comap (MulAut.conj (omSAtEveryPrime f)⁻¹).toMonoidHom ⊓ W,
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW, fun τ hτ => ?_⟩
  obtain ⟨e, he1, he2⟩ := hU1 _ hτ.1
  have he3 : omSAtEveryPrime (f * (e : ArithSemidirectProductAtEveryPrime A) * f⁻¹) = τ := by
    rw [galoisProjection_conj_atEveryPrime]
    have : omSAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) = (omSAtEveryPrime f)⁻¹ * τ * (omSAtEveryPrime f)⁻¹⁻¹ := he2
    rw [this]; group
  refine ⟨conjSubgroupEquivAtEveryPrime T f e, ?_, ?_⟩
  · rw [conjSubgroupEquiv_apply_atEveryPrime, semidirect_conj_left_atEveryPrime]
    refine N'.mul_mem he1 (hW1 _ ?_)
    have : omSAtEveryPrime (f * (e : ArithSemidirectProductAtEveryPrime A) * f⁻¹) ∈ W := he3 ▸ hτ.2
    exact this
  · rw [conjSubgroupEquiv_apply_atEveryPrime]; exact he3

theorem mem_span_twistedConstantsField_atEveryPrime (τ : padicAbsGaloisGroup p) (B : Finset T.KK) (z : T.KK)
    (h : z ∈ Submodule.span (RatFunc (Qb p)) (B : Set T.KK)) :
    (@id (TwistedConstantsFieldAtEveryPrime T τ) z) ∈ Submodule.span (RatFunc (Qb p)) (@id (Set (TwistedConstantsFieldAtEveryPrime T τ)) (B : Set T.KK)) := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have h2 := Submodule.smul_mem (Submodule.span (RatFunc (Qb p)) (@id (Set (TwistedConstantsFieldAtEveryPrime T τ)) (B : Set T.KK)))
      ((ratFuncCoeffAutomorphism τ).symm r) hx
    convert h2 using 1
    simp only [id]
    rw [Algebra.smul_def]
    show _ = algebraMap _ T.KK (ratFuncCoeffAutomorphism τ ((ratFuncCoeffAutomorphism τ).symm r)) * x
    rw [RingEquiv.apply_symm_apply]

theorem exists_finset_span_fixed_conjSubgroupAction_atEveryPrime : ∃ B : Finset (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹), ∀ z : TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹,
    (∀ e : omEAtEveryPrime T f, (e : ArithSemidirectProductAtEveryPrime A).right = 1 → conjSubgroupActionAtEveryPrime T f e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹)) := by
  obtain ⟨B, hB⟩ := T.fin
  refine ⟨B, fun z hz => ?_⟩
  have h1 := hB z fun e he => by
    have h := hz (conjSubgroupEquivAtEveryPrime T f e) (by rw [conjSubgroupEquiv_apply_atEveryPrime]; simp [he])
    exact (conjSubgroupAction_iso_atEveryPrime T f e z).symm.trans h
  exact mem_span_twistedConstantsField_atEveryPrime T _ B z h1

def conjBarePretowerAtEveryPrime : Pre0AtEveryPrime A where
  KK := TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹
  iF := inferInstance
  iR := twistedField_algebra_ratFunc_atEveryPrime T _
  iK := omAlgQAtEveryPrime T _
  iT := twistedField_isScalarTower_atEveryPrime T _
  E := omEAtEveryPrime T f
  act := conjSubgroupActionAtEveryPrime T f
  faith := conjSubgroupAction_injective_atEveryPrime T f
  semi := conjSubgroupAction_algebraMap_const_atEveryPrime T f
  cont := exists_open_conjSubgroupAction_eq_self_atEveryPrime T f
  img := exists_open_subset_image_conjActingSubgroup_atEveryPrime T f
  D_closed := isClosed_inl_mem_conjActingSubgroup_atEveryPrime T f
  fixX := conjSubgroupAction_algebraMap_ratFunc_atEveryPrime T f
  fin := exists_finset_span_fixed_conjSubgroupAction_atEveryPrime T f

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p}
variable {A : ArithAtEveryPrime X} (T : FinitelyRamifiedPretowerAtEveryPrime A) (f : ArithSemidirectProductAtEveryPrime A)

def placeToConjugateAtEveryPrime (O : Place (Qb p) T.KK) : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹) :=
  ⟨O.1, fun _ => O.2.1 _, O.2.2⟩

def placeOfConjugateAtEveryPrime (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹)) : Place (Qb p) T.KK :=
  ⟨O.1, fun c => by
    have h := O.2.1 (omSAtEveryPrime f c)
    rw [show algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹) (omSAtEveryPrime f c) =
      (algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f c)) : T.KK) from rfl, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at h
    exact h, O.2.2⟩

theorem mem_deck_conjBarePretower_iff_atEveryPrime (d : X.F) : d ∈ (conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f).D ↔ (omKAtEveryPrime A f).symm d ∈ T.D := by
  show SemidirectProduct.inl d ∈ omEAtEveryPrime T.toPre0AtEveryPrime f ↔ SemidirectProduct.inl _ ∈ T.E
  rw [mem_conjActingSubgroup_iff_atEveryPrime, inv_conj_inl_eq_inl_kernelConjEquiv_symm_atEveryPrime]

theorem deckAction_of_inl_mem_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (h : SemidirectProduct.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := dif_pos h

theorem deckAction_of_inl_notMem_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (h : SemidirectProduct.inl d ∉ T.E) (z : T.KK) :
    T.a d z = z := dif_neg h

theorem conjBarePretower_deckAction_atEveryPrime (d : X.F) (z : T.KK) : (conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f).a d z = T.a ((omKAtEveryPrime A f).symm d) z := by
  by_cases h : SemidirectProduct.inl d ∈ omEAtEveryPrime T.toPre0AtEveryPrime f
  · have h' : SemidirectProduct.inl ((omKAtEveryPrime A f).symm d) ∈ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConjEquiv_symm_atEveryPrime, ← mem_conjActingSubgroup_iff_atEveryPrime]; exact h
    have e1 : ((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm ⟨_, h⟩ : T.E) = ⟨_, h'⟩ := by
      apply Subtype.ext
      rw [conjSubgroupEquiv_symm_atEveryPrime]
      exact inv_conj_inl_eq_inl_kernelConjEquiv_symm_atEveryPrime A f d
    exact (deckAction_of_inl_mem_atEveryPrime (T := conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f) h z).trans
      ((congrArg (fun e : T.E => T.act e z) e1).trans (deckAction_of_inl_mem_atEveryPrime h' z).symm)
  · have h' : SemidirectProduct.inl ((omKAtEveryPrime A f).symm d) ∉ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConjEquiv_symm_atEveryPrime, ← mem_conjActingSubgroup_iff_atEveryPrime]; exact h
    exact (deckAction_of_inl_notMem_atEveryPrime (T := conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f) h z).trans (deckAction_of_inl_notMem_atEveryPrime h' z).symm

theorem conjSubgroupAction_finitely_ramified_atEveryPrime : ∃ S : Finset (Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹)),
    ∀ (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime (omSAtEveryPrime f)⁻¹)) (e : omEAtEveryPrime T.toPre0AtEveryPrime f), (e : ArithSemidirectProductAtEveryPrime A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ conjSubgroupActionAtEveryPrime T.toPre0AtEveryPrime f e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : omEAtEveryPrime T.toPre0AtEveryPrime f,
      (d : ArithSemidirectProductAtEveryPrime A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ conjSubgroupActionAtEveryPrime T.toPre0AtEveryPrime f d z ∈ O.1 := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S.image (placeToConjugateAtEveryPrime T f), fun O e he1 he2 he3 => ?_⟩
  have k1 : (((conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e : T.E) : ArithSemidirectProductAtEveryPrime A).right = 1 := by rw [conjSubgroupEquiv_symm_atEveryPrime]; simp [he1]
  have k2 : (conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e ≠ 1 := fun h => he2 (by
    have := congrArg (conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f) h
    rwa [MulEquiv.apply_symm_apply, map_one] at this)
  obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS (placeOfConjugateAtEveryPrime T f O) _ k1 k2 he3
  refine ⟨placeToConjugateAtEveryPrime T f O0, Finset.mem_image_of_mem _ hO0, conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f d, ?_, fun z => ?_⟩
  · rw [conjSubgroupEquiv_apply_atEveryPrime]; simp [hd1]
  · have e2 := conjSubgroupAction_iso_atEveryPrime T.toPre0AtEveryPrime f d z
    refine (hd2 z).trans ?_
    exact iff_of_eq (congrArg (fun y => y ∈ O.1) e2.symm)

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} (T : FinitelyRamifiedPretowerAtEveryPrime A) (f : ArithSemidirectProductAtEveryPrime A)

def conjugatePretowerAtEveryPrime : FinitelyRamifiedPretowerAtEveryPrime A where
  toPre0AtEveryPrime := conjBarePretowerAtEveryPrime T.toPre0AtEveryPrime f
  ram := conjSubgroupAction_finitely_ramified_atEveryPrime T f

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X)

def ConjugateCharacterRelAtEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v, (omKAtEveryPrime A f v ∈ V' ↔ v ∈ V) ∧ w' (omKAtEveryPrime A f v) = chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w v

theorem additive_hom_conj_eq_atEveryPrime (V : Subgroup X.F) (w : X.F → ℂ_[p]) (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v')
    (j a : X.F) (hj : j ∈ V) (ha : a ∈ V) : w (j * a * j⁻¹) = w a := by
  have h1 : w 1 = 0 := by
    have := hw 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    linear_combination -this
  have h2 := hw j hj j⁻¹ (V.inv_mem hj)
  rw [mul_inv_cancel, h1] at h2
  rw [hw _ (V.mul_mem hj ha) _ (V.inv_mem hj), hw _ hj _ ha]
  linear_combination -h2

theorem mem_weightOneHoms_of_conjugateCharacterRel_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w')
    (hVo : IsOpen (V : Set X.F)) (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) : w' ∈ SurfaceWeightOneHomsAtEveryPrime A V' := by
  have hV' : ∀ v', v' ∈ V' ↔ (omKAtEveryPrime A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  have hw' : ∀ v', w' v' = chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm v') := fun v' => by
    rw [← (hr _).2, MulEquiv.apply_symm_apply]
  obtain ⟨hc, ha, U, hU, hU1⟩ := hw
  refine ⟨?_, fun v1 h1 v2 h2 => ?_, ?_⟩
  · have hg : Continuous fun y : ℂ_[p] => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • y :=
      continuous_const.mul (galoisExtendCompletion_continuous (omSAtEveryPrime f))
    refine ContinuousOn.congr (f := fun v' => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm v')) ?_
      fun v' _ => hw' v'
    exact hg.comp_continuousOn (hc.comp (continuous_kernelConjEquiv_symm_atEveryPrime A f).continuousOn fun v' hv' => (hV' v').1 hv')
  · rw [hw', hw', hw', map_mul, ha _ ((hV' _).1 h1) _ ((hV' _).1 h2), absGalois_smul_add, mul_add]
  · let N : Subgroup X.F := V.comap (A.ρ1 f.right⁻¹).toMonoidHom
    have hN : IsOpen (N : Set X.F) := hVo.preimage (continuous_galoisAction_on_kernel_atEveryPrime A _)
    obtain ⟨W, hW, hW1⟩ := exists_open_subgroup_mul_galoisAction_inv_mem_atEveryPrime A f.left⁻¹ N hN
    refine ⟨U.comap (MulAut.conj (omSAtEveryPrime f)⁻¹).toMonoidHom ⊓ W,
      (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW, fun u hu v' hv' => ?_⟩
    have hv : (omKAtEveryPrime A f).symm v' ∈ V := (hV' v').1 hv'
    have hu0 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) ∈ U := by
      have h := hu.1
      have h' : (omSAtEveryPrime f)⁻¹ * (u : padicAbsGaloisGroup p) * (omSAtEveryPrime f)⁻¹⁻¹ ∈ U := h
      rw [inv_inv] at h'
      simpa [omSAtEveryPrime] using h'
    obtain ⟨k1, k2⟩ := hU1 _ hu0 _ hv
    have hj : A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left) ∈ V := by
      have h := hW1 u hu.2
      rw [inv_inv] at h
      exact h
    have key : (omKAtEveryPrime A f).symm (A.ρ1 u v') = A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left) *
        A.ρ1 (f.right⁻¹ * u * f.right) ((omKAtEveryPrime A f).symm v') * (A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left))⁻¹ := by
      have e1 : v' = omKAtEveryPrime A f ((omKAtEveryPrime A f).symm v') := (MulEquiv.apply_symm_apply _ _).symm
      conv_lhs => rw [e1]
      simp only [kernelConjEquiv_symm_apply_atEveryPrime, kernelConjEquiv_apply_atEveryPrime, map_mul, map_inv, MulAut.mul_apply]
      group
    refine ⟨?_, ?_⟩
    · rw [hV', key]; exact V.mul_mem (V.mul_mem hj k1) (V.inv_mem hj)
    · rw [hw', key, additive_hom_conj_eq_atEveryPrime V w ha _ _ hj k1, k2, hw', absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul,
        absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul]
      have e2 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) = (omSAtEveryPrime f)⁻¹ * u * omSAtEveryPrime f := by simp [omSAtEveryPrime]
      rw [e2, chi_inv_mul_mul_conj, show omSAtEveryPrime f * ((omSAtEveryPrime f)⁻¹ * (u : padicAbsGaloisGroup p) * omSAtEveryPrime f) = u * omSAtEveryPrime f by group]
      ring

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} (A : ArithAtEveryPrime X)

theorem galoisProjection_inv_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) : omSAtEveryPrime f⁻¹ = (omSAtEveryPrime f)⁻¹ := by simp [omSAtEveryPrime]

theorem kernelConjEquiv_inv_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (x : X.F) : omKAtEveryPrime A f⁻¹ x = (omKAtEveryPrime A f).symm x := by
  apply SemidirectProduct.inl_injective (φ := A.ρ1)
  rw [← conj_inl_eq_inl_kernelConjEquiv_atEveryPrime, inv_inv, inv_conj_inl_eq_inl_kernelConjEquiv_symm_atEveryPrime]

theorem conjugateCharacterRel_inv_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w') :
    ConjugateCharacterRelAtEveryPrime A f⁻¹ V' V w' w := by
  intro v'
  have h := hr ((omKAtEveryPrime A f).symm v')
  rw [MulEquiv.apply_symm_apply] at h
  rw [kernelConjEquiv_inv_atEveryPrime, galoisProjection_inv_atEveryPrime, h.2, chi_inv_mul_inv_smul_chi_mul_smul]
  exact ⟨h.1.symm, rfl⟩

theorem isOpen_of_conjugateCharacterRel_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : IsOpen (V' : Set X.F) := by
  have e : (V' : Set X.F) = (omKAtEveryPrime A f).symm ⁻¹' (V : Set X.F) := by
    ext v'
    have h := (hr ((omKAtEveryPrime A f).symm v')).1
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  rw [e]
  exact hV.preimage (continuous_kernelConjEquiv_symm_atEveryPrime A f)

theorem mem_weightOneHoms_iff_of_conjugateCharacterRel_atEveryPrime (f : ArithSemidirectProductAtEveryPrime A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : w' ∈ SurfaceWeightOneHomsAtEveryPrime A V' ↔ w ∈ SurfaceWeightOneHomsAtEveryPrime A V :=
  ⟨mem_weightOneHoms_of_conjugateCharacterRel_atEveryPrime A f⁻¹ V' V w' w (conjugateCharacterRel_inv_atEveryPrime A f V V' w w' hr) (isOpen_of_conjugateCharacterRel_atEveryPrime A f V V' w w' hr hV),
    mem_weightOneHoms_of_conjugateCharacterRel_atEveryPrime A f V V' w w' hr hV⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} (T : FinitelyRamifiedPretowerAtEveryPrime A) (f : ArithSemidirectProductAtEveryPrime A)

theorem conjugatePretower_coordinate_atEveryPrime : ((conjugatePretowerAtEveryPrime T f).x : T.KK) = T.x := by
  show algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism _ RatFunc.X) = _
  rw [ratFuncCoeffAutomorphism_X]
  rfl

theorem isHom_comp_kernelConjEquiv_symm_atEveryPrime (V V' : Subgroup X.F) (hV : ∀ v', v' ∈ V' → (omKAtEveryPrime A f).symm v' ∈ V) (l : X.F → ℤ_[p])
    (hl : IsHom p V l) : IsHom p V' fun v' => l ((omKAtEveryPrime A f).symm v') :=
  ⟨hl.1.comp (continuous_kernelConjEquiv_symm_atEveryPrime A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem om_isHomComp_atEveryPrime (V V' : Subgroup X.F) (hV : ∀ v, v ∈ V → omKAtEveryPrime A f v ∈ V') (l : X.F → ℤ_[p])
    (hl : IsHom p V' l) : IsHom p V fun v => l (omKAtEveryPrime A f v) :=
  ⟨hl.1.comp (continuous_kernelConjEquiv_atEveryPrime A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem conjugatePretower_deckAction_atEveryPrime (d : X.F) (z : T.KK) : (conjugatePretowerAtEveryPrime T f).a d z = T.a ((omKAtEveryPrime A f).symm d) z := conjBarePretower_deckAction_atEveryPrime T f d z

theorem conjugatePretower_isForm_of_isForm_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w') (g : T.KK) (hg : T.IsDifferentialFormOf V w g) : (conjugatePretowerAtEveryPrime T f).IsDifferentialFormOf V' w' g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  have hV' : ∀ v', v' ∈ V' ↔ (omKAtEveryPrime A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  refine ⟨h, fun i => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • c i, fun v' => P ((omKAtEveryPrime A f).symm v'),
    fun i => isHom_comp_kernelConjEquiv_symm_atEveryPrime f V V' (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hV' v').1 hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · exact logFormPullbackAt_single_transport (KK' := (conjugatePretowerAtEveryPrime T f).KK) (iF' := (conjugatePretowerAtEveryPrime T f).iF) (iK' := (conjugatePretowerAtEveryPrime T f).iK) hE hN (omSAtEveryPrime f) (RingEquiv.refl T.KK)
      (fun s => by
        show _ = algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s))
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl)
      T.x (conjugatePretowerAtEveryPrime T f).x (conjugatePretower_coordinate_atEveryPrime T f).symm T.a (conjugatePretowerAtEveryPrime T f).a (T.D ⊓ V) ((conjugatePretowerAtEveryPrime T f).D ⊓ V') (omKAtEveryPrime A f).symm
      (fun d hd => ⟨(mem_deck_conjBarePretower_iff_atEveryPrime T f d).1 hd.1, (hV' d).1 hd.2⟩) (fun d z => conjBarePretower_deckAction_atEveryPrime T f d z) c _ (fun i => rfl) P _
      (fun d => rfl) g g rfl hD

theorem isForm_of_conjugatePretower_isForm_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRelAtEveryPrime A f V V' w w') (g : T.KK) (hg : (conjugatePretowerAtEveryPrime T f).IsDifferentialFormOf V' w' g) : T.IsDifferentialFormOf V w g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  refine ⟨h, fun i => chi p (omSAtEveryPrime f)⁻¹ * (omSAtEveryPrime f)⁻¹ • c i, fun v => P (omKAtEveryPrime A f v),
    fun i => om_isHomComp_atEveryPrime f V V' (fun v hv => (hr v).1.2 hv) _ (hP i), fun v hv => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hr v).1.2 hv), (hr v).2, chi_inv_mul_inv_smul_chi_mul_smul]
  · exact logFormPullbackAt_single_transport (KK := (conjugatePretowerAtEveryPrime T f).KK) (KK' := T.KK) (iF := (conjugatePretowerAtEveryPrime T f).iF) (iK := (conjugatePretowerAtEveryPrime T f).iK) hE hN (omSAtEveryPrime f)⁻¹ (RingEquiv.refl T.KK)
      (fun s => rfl) (conjugatePretowerAtEveryPrime T f).x T.x (conjugatePretower_coordinate_atEveryPrime T f) (conjugatePretowerAtEveryPrime T f).a T.a ((conjugatePretowerAtEveryPrime T f).D ⊓ V') (T.D ⊓ V) (omKAtEveryPrime A f)
      (fun d hd => ⟨(mem_deck_conjBarePretower_iff_atEveryPrime T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact hd.1), (hr d).1.2 hd.2⟩)
      (fun d z => ((conjugatePretower_deckAction_atEveryPrime T f (omKAtEveryPrime A f d) z).trans
        (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omKAtEveryPrime A f) d))).symm)
      c _ (fun i => rfl) P _ (fun d => rfl) g g rfl hD

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_point_sum_eq_of_logFormPullbackAt_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {a a' : Fin m → ℂ_[p]} {g g' : Fin m → T.KK}
    (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g) (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a' g') :
    ∃ (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC), (∀ (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK),
      LinearIndependent (Qb p) g → ∑ i, G.io (a i) * io (g i) = 0 → a = 0) ∧
      ∑ i, G.io (a i) * io (g i) = ∑ i, G.io (a' i) * io (g' i) := by
  obtain ⟨n, G, io, q, L, x0, F, hL, D, hs, hx, hxL, hD, hEv⟩ := (hP X A T).1 V hV
  obtain ⟨h1, h2⟩ := (hP X A T).2 n G io hs hx
  obtain ⟨k, hk⟩ := (h2 L x0 F hL D hxL hD).1
  refine ⟨n, G, io, h1, mul_right_cancel₀ hk ?_⟩
  rw [← (H n G io q L x0 F hL D hs hx hxL hD hEv).2 k, ← (H' n G io q L x0 F hL D hs hx hxL hD hEv).2 k]

theorem logFormPullbackAt_form_unique_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {g g' : T.KK}
    (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g])
    (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g']) : g = g' := by
  obtain ⟨n, G, io, -, h⟩ := exists_point_sum_eq_of_logFormPullbackAt_atEveryPrime hP T hV H H'
  exact io.injective (by simpa using h)

theorem logFormPullbackAt_coeff_unique_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {a a' : Fin m → ℂ_[p]} {g : Fin m → T.KK}
    (hg : LinearIndependent (Qb p) g) (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g)
    (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a' g) : a = a' := by
  obtain ⟨n, G, io, h1, h⟩ := exists_point_sum_eq_of_logFormPullbackAt_atEveryPrime hP T hV H H'
  exact sub_eq_zero.1 (h1 m (a - a') g hg (by simp [sub_mul, Finset.sum_sub_distrib, h]))

theorem derivation_eq_zero_of_coordinate_eq_zero_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A) (Dx δ : Derivation (Qb p) T.KK T.KK) (h1 : Dx T.x = 1)
    (h0 : δ T.x = 0) (z : T.KK) : δ z = 0 := by
  obtain ⟨n, G, io, q, L, x0, F, hL, D, hs, hx, hxL, hD, -⟩ := (hP X A T).1 ⊤ isOpen_univ
  have h2 := ((hP X A T).2 n G io hs hx).2
  obtain ⟨L', x1, F', hL', D', hLL, hB, hD', -⟩ := (h2 L x0 F hL D hxL hD).2.1 {z}
  obtain ⟨⟨k, hk⟩, -, -, hch⟩ := h2 L' x1 F' hL' D' (hLL hxL) hD'
  have hz := hB z (Finset.mem_singleton_self z)
  have e := (hch Dx h1 z hz k).symm.trans (hch (Dx + δ) (by simp [h1, h0]) z hz k)
  simpa using io.injective (mul_right_cancel₀ hk e)

theorem derivation_act_coordinate_ne_zero_atEveryPrime (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A) (Dx : Derivation (Qb p) T.KK T.KK) (h1 : Dx T.x = 1) (e : T.E) :
    Dx (T.act e T.x) ≠ 0 := by
  let φ : T.KK ≃+* T.KK := T.act e
  have hφ : ∀ s : Qb p, φ (algebraMap (Qb p) T.KK ((omSAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A)).symm s)) = algebraMap (Qb p) T.KK s :=
    fun s => (T.semi e _).trans (congrArg _ ((omSAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A)).apply_symm_apply s))
  let l : T.KK →ₗ[Qb p] T.KK :=
    { toFun := fun z => φ (Dx (φ.symm z))
      map_add' := fun a b => by simp
      map_smul' := fun s z => by
        rw [Algebra.smul_def, map_mul, ← hφ s, φ.symm_apply_apply, ← Algebra.smul_def, Derivation.map_smul,
          Algebra.smul_def, map_mul, hφ, RingHom.id_apply, Algebra.smul_def] }
  let D' : Derivation (Qb p) T.KK T.KK := Derivation.mk' l fun a b => by simp [l]
  have h2 : D' (φ T.x) = 1 := by simp [D', l, h1]
  have h3 := derivation_eq_zero_of_coordinate_eq_zero_atEveryPrime hP T Dx (D' - D' T.x • Dx) h1 (by simp [h1]) (φ T.x)
  intro h
  have h4 : Dx (φ T.x) = 0 := h
  simp [h2, h4] at h3

theorem kernelConjEquiv_symm_mem_deck_iff_atEveryPrime (T : Pre0AtEveryPrime A) (e : T.E) (d : X.F) : (omKAtEveryPrime A e).symm d ∈ T.D ↔ d ∈ T.D := by
  show SemidirectProduct.inl _ ∈ T.E ↔ SemidirectProduct.inl d ∈ T.E
  rw [← inv_conj_inl_eq_inl_kernelConjEquiv_symm_atEveryPrime, T.E.mul_mem_cancel_right e.2, T.E.mul_mem_cancel_left (T.E.inv_mem e.2)]

theorem deckAction_act_eq_act_deckAction_atEveryPrime (T : Pre0AtEveryPrime A) (e : T.E) (d : X.F) (z : T.KK) :
    T.a d (T.act e z) = T.act e (T.a ((omKAtEveryPrime A e).symm d) z) := by
  by_cases h : SemidirectProduct.inl d ∈ T.E
  · have h' : SemidirectProduct.inl ((omKAtEveryPrime A e).symm d) ∈ T.E := (kernelConjEquiv_symm_mem_deck_iff_atEveryPrime T e d).2 h
    rw [deckAction_of_inl_mem_atEveryPrime h, deckAction_of_inl_mem_atEveryPrime h', ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← inv_conj_inl_eq_inl_kernelConjEquiv_symm_atEveryPrime]; group
  · rw [deckAction_of_inl_notMem_atEveryPrime h, deckAction_of_inl_notMem_atEveryPrime fun h' => h ((kernelConjEquiv_symm_mem_deck_iff_atEveryPrime T e d).1 h')]

theorem om_logFormPullbackAt_E_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (T : Pre0AtEveryPrime A) (e : T.E) {V V' : Subgroup X.F}
    (hV : ∀ v ∈ V', (omKAtEveryPrime A e).symm v ∈ V) {h m : ℕ} {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]}
    {a : Fin m → ℂ_[p]} {g : Fin m → T.KK} (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g) :
    LogFormPullbackAt p (T.act e T.x) T.a (T.D ⊓ V' : Subgroup X.F) (fun i => chi p (omSAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A)) * omSAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) • c i)
      (fun d => P ((omKAtEveryPrime A e).symm d)) (fun i => omSAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) • a i) fun i => T.act e (g i) :=
  logFormPullbackAt_semilinear_transport hE hN (omSAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A)) (T.act e) (T.semi e) T.x T.a T.a (T.D ⊓ V : Subgroup X.F)
    (T.D ⊓ V' : Subgroup X.F) (omKAtEveryPrime A e).symm
    (fun d hd => ⟨(kernelConjEquiv_symm_mem_deck_iff_atEveryPrime T e d).2 hd.1, hV d hd.2⟩) (deckAction_act_eq_act_deckAction_atEveryPrime T e) c P a g H

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem logFormPullbackAt_iff_dualCoordinates_atEveryPrime (hH : EtaExistsUnique p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {R : ℕ} {b : Fin R → X.F}
    {P0 : X.F → Fin R → ℤ_[p]} (hb : IsDualCoordinatesAtEveryPrime V b P0) {m0 : ℕ} {c0 : Fin R → ℂ_[p]} {a0 : Fin m0 → ℂ_[p]}
    {g0 : Fin m0 → T.KK} (h0 : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c0 P0 a0 g0) {w : X.F → ℂ_[p]} {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} (hP : ∀ i, IsHom p V fun v => P v i)
    (hw : ∀ v ∈ V, w v = form c (P v)) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK) :
    LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g ↔
      LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 a g := by
  rw [show (fun j => w (b j)) = fun j => form c (P (b j)) from funext fun j => hw _ (hb.1 j)]
  exact logFormPullbackAt_matrix_iff hH (fun j => P (b j)) (fun v hv i => padicHom_eq_sum_of_isDualCoordinates_atEveryPrime hb _ (hP i) v hv.2) h0 c a g

theorem exists_open_lift_fixing_coordinate_and_forms_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {m : ℕ} (g : Fin m → T.KK)
    (U0 : Subgroup (padicAbsGaloisGroup p)) (hU0 : IsOpen (U0 : Set (padicAbsGaloisGroup p))) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∃ e : T.E, omSAtEveryPrime (e : ArithSemidirectProductAtEveryPrime A) = σ ∧ σ ∈ U0 ∧
      (e : ArithSemidirectProductAtEveryPrime A).left ∈ V ∧ T.act e T.x = T.x ∧ ∀ i, T.act e (g i) = g i := by
  choose N U hN hU hz using T.cont
  obtain ⟨U1, hU1, h1⟩ := T.img (V ⊓ N T.x ⊓ ⨅ i, N (g i)) (by
    simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (hV.inter (hN _)).inter (isOpen_iInter_of_finite fun i => hN _))
  refine ⟨U1 ⊓ U0 ⊓ U T.x ⊓ ⨅ i, U (g i), ?_, fun σ hσ => ?_⟩
  · simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact ((hU1.inter hU0).inter (hU _)).inter (isOpen_iInter_of_finite fun i => hU _)
  · obtain ⟨e, he1, rfl⟩ := h1 σ hσ.1.1.1
    exact ⟨e, rfl, hσ.1.1.2, he1.1.1, hz _ e he1.1.2 hσ.1.2, fun i =>
      hz _ e (Subgroup.mem_iInf.1 he1.2 i) (Subgroup.mem_iInf.1 hσ.2 i)⟩

theorem logFormPullbackAt_coeff_mem_range_algebraMap_atEveryPrime (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hP : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {R : ℕ} {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]}
    (hb : IsDualCoordinatesAtEveryPrime V b P0) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) {m : ℕ} {a : Fin m → ℂ_[p]} {g : Fin m → T.KK}
    (hg : LinearIndependent (Qb p) g) (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 a g)
    (i : Fin m) : ∃ s : Qb p, algebraMap (Qb p) ℂ_[p] s = a i := by
  obtain ⟨hc, ha, U0, hU0, h0⟩ := hw
  obtain ⟨U, hU, h1⟩ := exists_open_lift_fixing_coordinate_and_forms_atEveryPrime T hV g U0 hU0
  refine exists_algebraMap_eq_of_fixed_by_open U hU _ fun σ hσ => ?_
  obtain ⟨e, rfl, h2, h3, h4, h5⟩ := h1 σ hσ
  have hκ : ∀ v ∈ V, (omKAtEveryPrime A e).symm v ∈ V := fun v hv => by
    rw [kernelConjEquiv_symm_apply_atEveryPrime]
    exact (h0 (e : ArithSemidirectProductAtEveryPrime A).right⁻¹ (U0.inv_mem h2) _ (V.mul_mem (V.mul_mem (V.inv_mem h3) hv) h3)).1
  have H1 := om_logFormPullbackAt_E_atEveryPrime hE hN T e hκ H
  simp only [h4, h5] at H1
  have H2 := (logFormPullbackAt_iff_dualCoordinates_atEveryPrime hH T hb H (w := w) (fun j => isHom_comp_kernelConjEquiv_symm_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V V hκ _ (hb.2.1 j)) (fun v hv => by
    obtain ⟨k1, k2⟩ := h0 (e : ArithSemidirectProductAtEveryPrime A).right h2 _ (hκ v hv)
    rw [form_chi_mul_smul, ← hb.2.2 w hc ha _ (hκ v hv), ← k2, ← additive_hom_conj_eq_atEveryPrime V w ha _ _ h3 k1, ← kernelConjEquiv_apply_atEveryPrime,
      MulEquiv.apply_symm_apply]) _ _).1 H1
  exact congrFun (logFormPullbackAt_coeff_unique_atEveryPrime hP T hV hg H2 H) i

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_form_residue_eq_character_atEveryPrime (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hP : Pnt_Cut_atEveryPrime p) (hDe : DifferentialOfPadicHomAtEveryPrime p) (T : FinitelyRamifiedPretowerAtEveryPrime A)
    {V : Subgroup X.F} [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hV : IsOpen (V : Set X.F)) {R : ℕ}
    {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]} (hb : IsDualCoordinatesAtEveryPrime V b P0) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) :
    ∃ g0 : T.M V, LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![(g0 : T.KK)] ∧
      ∀ (y : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = y.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ y g0 ∧ algebraMap (Qb p) ℂ_[p] (placeResidue y g0) = w ν := by
  obtain ⟨m, g, hg, ho, -, -, hl⟩ := hDe X A T V hV
  choose a ha hr using fun j => hl _ (hb.2.1 j)
  have H := logFormPullbackAt_sum hH ha fun j => w (b j)
  have hg' : LinearIndependent (Qb p) fun i => (g i : T.KK) := linearIndependent_coe_intermediate (T.M V) g hg
  choose β hβ using logFormPullbackAt_coeff_mem_range_algebraMap_atEveryPrime hH hE hN hP T.toPre0AtEveryPrime hV hb hw hg' H
  rw [← funext hβ] at H
  refine ⟨∑ i, β i • g i, ?_, fun y O ν h1 h2 => ⟨neg_one_le_ordw_sum_smul y β g fun i => ho i y, ?_⟩⟩
  · have e : ((∑ i, β i • g i : T.M V) : T.KK) = ∑ i, β i • (g i : T.KK) := coe_sum_smul_intermediate (T.M V) β g
    rw [e]
    exact logFormPullbackAt_single_sum_smul H
  · have hν : ν ∈ V := ((h2.1 ν).1 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν))).1
    have h3 : ∀ j, GaussFieldAbelConverse.zc p (P0 ν j) = ∑ i, a j i * algebraMap (Qb p) ℂ_[p] (placeResidue y (g i)) :=
      fun j => (hr j y O ν h1 h2).symm
    rw [resF_sum_smul, hb.2.2 w hw.1 hw.2.1 ν hν, form]
    simp only [map_sum, map_mul, hβ, h3, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem mem_weightOneHoms_of_le_atEveryPrime {V V' : Subgroup X.F} (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) : w ∈ SurfaceWeightOneHomsAtEveryPrime A V' := by
  obtain ⟨hc, ha, U, hU, h⟩ := hw
  obtain ⟨S, S', hS, -, h1, h2, h3⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : A.G1)))
    (V'.isClosed_of_isOpen hV').isCompact (hV'.preimage A.cont) (by
      rintro ⟨u, v⟩ ⟨rfl, hv⟩
      simpa using hv)
  obtain ⟨W, hW, hW1⟩ := om_openSubgroupNhds_atEveryPrime A S hS (h1 rfl)
  exact ⟨hc.mono hle, fun v hv v' hv' => ha v (hle hv) v' (hle hv'), U ⊓ W, hU.inter hW, fun u hu v hv =>
    ⟨h3 (Set.mk_mem_prod (hW1 u hu.2) (h2 hv)), (h u hu.1 v (hle hv)).2⟩⟩

theorem add_mul_mem_weightOneHoms_atEveryPrime {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHomsAtEveryPrime A V) (hw' : w' ∈ SurfaceWeightOneHomsAtEveryPrime A V) (s : Qb p) :
    (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SurfaceWeightOneHomsAtEveryPrime A V := by
  obtain ⟨hc, ha, U, hU, h⟩ := hw
  obtain ⟨hc', ha', U', hU', h'⟩ := hw'
  refine ⟨hc.add (continuousOn_const.mul hc'), fun v hv v' hv' => by
      beta_reduce; rw [ha v hv v' hv', ha' v hv v' hv']; ring,
    U ⊓ U' ⊓ MulAction.stabilizer (padicAbsGaloisGroup p) s, (hU.inter hU').inter (stabilizer_isOpen_of_isIntegral s),
    fun u hu v hv => ⟨(h u hu.1.1 v hv).1, ?_⟩⟩
  have hs : (u : padicAbsGaloisGroup p) s = s := hu.2
  beta_reduce
  rw [(h u hu.1.1 v hv).2, (h' u hu.1.2 v hv).2, absGalois_smul_add, absGalois_smul_mul, ← algebraMap_galois_apply_eq_smul, hs]
  ring

theorem differentialOfCharacter_of_differentialOfPadicHom_atEveryPrime (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hG : GaloisTheoryStatementAtEveryPrime p)
    (hP : Pnt_Cut_atEveryPrime p) (hDe : DifferentialOfPadicHomAtEveryPrime p) : DifferentialOfCharacterAtEveryPrime p := by
  intro X A T V _ hV
  obtain ⟨R, b, P0, hb⟩ := exists_isDualCoordinates_atEveryPrime X V hV
  have key : ∀ w ∈ SurfaceWeightOneHomsAtEveryPrime A V, ∀ g, T.IsDifferentialFormOf V w g ↔
      LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![g] := fun w hw g => by
    obtain ⟨g0, h0, -⟩ := exists_form_residue_eq_character_atEveryPrime hH hE hN hP hDe T hV hb hw
    exact ⟨fun ⟨h, c, P, h1, h2, h3⟩ => (logFormPullbackAt_iff_dualCoordinates_atEveryPrime hH T.toPre0AtEveryPrime hb h0 h1 h2 _ _).1 h3,
      fun H => ⟨R, _, P0, hb.2.1, hb.2.2 w hw.1 hw.2.1, H⟩⟩
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨g0, h0, hr⟩ := exists_form_residue_eq_character_atEveryPrime hH hE hN hP hDe T hV hb hw
    have huni : ∀ g, T.IsDifferentialFormOf V w g → g = g0 := fun g hg => logFormPullbackAt_form_unique_atEveryPrime hP T.toPre0AtEveryPrime hV ((key w hw g).1 hg) h0
    refine ⟨⟨g0, (key w hw _).2 h0, huni⟩, fun g hg => ⟨fun h c P h1 h2 => ?_, ⟨g0, (huni g hg).symm,
      fun y O ν h1 h2 => ?_⟩, fun V' hV' hle => ⟨mem_weightOneHoms_of_le_atEveryPrime hV' hle hw, ?_⟩,
      fun w' hw' g' hg' s => ⟨add_mul_mem_weightOneHoms_atEveryPrime hw hw' s, ?_⟩, fun e V' w' Dx hDx hrel => ?_⟩⟩
    · exact (logFormPullbackAt_iff_dualCoordinates_atEveryPrime hH T.toPre0AtEveryPrime hb h0 h1 h2 _ _).2 ((key w hw g).1 hg)
    · obtain ⟨k1, k2⟩ := hr y O ν h1 h2
      exact ⟨Or.inr ⟨k1, fun h => ordw_nonneg_of_resF_eq_zero y g0 k1
        ((algebraMap (Qb p) ℂ_[p]).injective (by rw [k2, h, map_zero]))⟩, k2⟩
    · obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      exact ⟨h, c, P, fun i => ⟨(h1 i).1.mono hle, fun x hx y hy => (h1 i).2 x (hle hx) y (hle hy)⟩,
        fun v hv => h2 v (hle hv), logFormPullbackAt_mono (SetLike.coe_subset_coe.2 (inf_le_inf_left _ hle)) h3⟩
    · exact (key _ (add_mul_mem_weightOneHoms_atEveryPrime hw hw' s) _).2 (logFormPullbackAt_add_mul s ((key w hw g).1 hg) ((key w' hw' g').1 hg'))
    · have hr : ConjugateCharacterRelAtEveryPrime A e V V' w w' := fun v => hrel v (omKAtEveryPrime A e v) (conj_inl_eq_inl_kernelConjEquiv_atEveryPrime A e v).symm
      have hV' : ∀ v' ∈ V', (omKAtEveryPrime A e).symm v' ∈ V := fun v' hv' =>
        (hr _).1.1 (by rwa [MulEquiv.apply_symm_apply])
      obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      have H := om_logFormPullbackAt_cxT_atEveryPrime hP T.toPre0AtEveryPrime _ Dx hDx (derivation_act_coordinate_ne_zero_atEveryPrime hP T.toPre0AtEveryPrime Dx hDx e) _ _ _ _ _
        (om_logFormPullbackAt_E_atEveryPrime hE hN T.toPre0AtEveryPrime e hV' h3)
      rw [absGalois_smul_vec_one, show (fun i => T.act e ((![g] : Fin 1 → T.KK) i) * Dx (T.act e T.x)) =
        ![T.act e g * Dx (T.act e T.x)] from funext fun i => by fin_cases i; rfl] at H
      refine ⟨mem_weightOneHoms_of_conjugateCharacterRel_atEveryPrime A e V V' w w' hr hV hw, h, _, _, fun i => isHom_comp_kernelConjEquiv_symm_atEveryPrime (e : ArithSemidirectProductAtEveryPrime A) V V' hV' _ (h1 i),
        fun v' hv' => ?_, H⟩
      rw [form_chi_mul_smul, ← h2 _ (hV' v' hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · have := (hG X A T.toPre0AtEveryPrime V hV).2.1
    have := isScalarTower_intermediate (k := Qb p) (T.M V)
    obtain ⟨D, hD⟩ := exists_derivation_extension_of_isSeparable (K := T.KK) (dx (Qb p) (T.M V))
    refine ⟨D, ?_, hD⟩
    have h1 := hD (algebraMap (RatFunc (Qb p)) (T.M V) RatFunc.X)
    rw [extendsRatFuncDeriv_dx, ← RatFunc.algebraMap_X, ratDeriv_algebraMap_thm, Polynomial.derivative_X, map_one, map_one,
      map_one, RatFunc.algebraMap_X] at h1
    exact h1

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

section

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conjugatePretower_tower_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} (T : FinitelyRamifiedPretowerAtEveryPrime A) (f : ArithSemidirectProductAtEveryPrime A)
    (hT : T.Tower) : (conjugatePretowerAtEveryPrime T f).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  let V' : Subgroup X.F := V.comap (omKAtEveryPrime A f).symm.toMonoidHom
  have hr : ∀ w : X.F → ℂ_[p], ConjugateCharacterRelAtEveryPrime A f V V' w fun v' => chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm v') :=
    fun w v => ⟨by
      show (omKAtEveryPrime A f).symm (omKAtEveryPrime A f v) ∈ V ↔ v ∈ V
      rw [MulEquiv.symm_apply_apply], by
      show chi p (omSAtEveryPrime f) * omSAtEveryPrime f • w ((omKAtEveryPrime A f).symm (omKAtEveryPrime A f v)) = _
      rw [MulEquiv.symm_apply_apply]⟩
  refine ⟨V', isOpen_of_conjugateCharacterRel_atEveryPrime A f V V' 0 _ (hr 0) hV, ?_⟩
  have hsub : ∀ g, g ∈ T.Frm V → g ∈ (conjugatePretowerAtEveryPrime T f).Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨_, (mem_weightOneHoms_iff_of_conjugateCharacterRel_atEveryPrime A f V V' w _ (hr w) hV).2 hw, conjugatePretower_isForm_of_isForm_atEveryPrime T f hE hN V V' w _ (hr w) g hg⟩
  have h1 : z ∈ Subfield.closure (Set.range (algebraMap (Qb p) T.KK) ∪
      {y | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, y = g / g'}) := by
    rw [← IntermediateField.adjoin_toSubfield]; exact hz
  show z ∈ (IntermediateField.adjoin (Qb p) _).toSubfield
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_mono (K := T.KK) ?_ h1
  rintro y (⟨s, rfl⟩ | ⟨g, hg, g', hg', rfl⟩)
  · left
    refine ⟨omSAtEveryPrime f s, ?_⟩
    show algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s)) = _
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · right
    exact ⟨g, hsub g hg, g', hsub g' hg', rfl⟩

theorem conjugatePretower_op_atEveryPrime {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} (T : FinitelyRamifiedPretowerAtEveryPrime A) (f : ArithSemidirectProductAtEveryPrime A) (hT : T.HasOpenGroup) : (conjugatePretowerAtEveryPrime T f).HasOpenGroup := by
  have e : ((conjugatePretowerAtEveryPrime T f).D : Set X.F) = (omKAtEveryPrime A f).symm ⁻¹' (T.D : Set X.F) := Set.ext fun d => mem_deck_conjBarePretower_iff_atEveryPrime T f d
  show IsOpen ((conjugatePretowerAtEveryPrime T f).D : Set X.F)
  rw [e]
  exact IsOpen.preimage (continuous_kernelConjEquiv_symm_atEveryPrime A f) hT

theorem conj_main_atEveryPrime (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) : ConjugationStatementAtEveryPrime p := by
  intro X A T f
  refine ⟨conjugatePretowerAtEveryPrime T f, (RingEquiv.refl T.KK : T.KK ≃+* (conjugatePretowerAtEveryPrime T f).KK), fun s => ?_, (conjugatePretower_coordinate_atEveryPrime T f).symm,
    fun e => ?_, fun e e' he z => ?_, fun V V' w w' hV hrel => ?_, conjugatePretower_tower_atEveryPrime hE hN T f, conjugatePretower_op_atEveryPrime T f⟩
  · show _ = algebraMap (Qb p) T.KK ((omSAtEveryPrime f)⁻¹ (omSAtEveryPrime f s))
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl
  · show f * e * f⁻¹ ∈ omEAtEveryPrime T.toPre0AtEveryPrime f ↔ _
    rw [mem_conjActingSubgroup_iff_atEveryPrime, show f⁻¹ * (f * e * f⁻¹) * f = e by group]
  · have h1 := conjSubgroupEquiv_symm_atEveryPrime T.toPre0AtEveryPrime f e'
    have h2 : f⁻¹ * (e' : ArithSemidirectProductAtEveryPrime A) * f = e := by rw [he]; group
    have k : (conjSubgroupEquivAtEveryPrime T.toPre0AtEveryPrime f).symm e' = e := Subtype.ext (h1.trans h2)
    exact congrArg (fun x => T.act x z) k
  · have hr : ConjugateCharacterRelAtEveryPrime A f V V' w w' := fun v => hrel v (omKAtEveryPrime A f v) (conj_inl_eq_inl_kernelConjEquiv_atEveryPrime A f v).symm
    exact ⟨isOpen_of_conjugateCharacterRel_atEveryPrime A f V V' w w' hr hV, mem_weightOneHoms_iff_of_conjugateCharacterRel_atEveryPrime A f V V' w w' hr hV,
      fun g => ⟨isForm_of_conjugatePretower_isForm_atEveryPrime T f hE hN V V' w w' hr g, conjugatePretower_isForm_of_isForm_atEveryPrime T f hE hN V V' w w' hr g⟩⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM

end

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂AtEveryPrime DifferentialOfCharacterAtEveryPrime ConjugationStatementAtEveryPrime closedSurfaceTowers_De_atEveryPrime closedSurfaceTowers_Om_atEveryPrime closedSurfaceTowers_Conj_atEveryPrime
open AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem closedSurfaceTowers_De1_atEveryPrime : DifferentialOfPadicHomAtEveryPrime p := NoNodePlaceStabilizers.differentialOfPadicHom_of_galoisTheory_atEveryPrime (p := p) (etaExistsUnique_holds₂ p) (etaBoundByIndex_holds p) (closedSurfaceTowers_Gal_atEveryPrime p) (closedSurfaceTowers_Pnt_atEveryPrime p)

theorem closedSurfaceTowers_Om1_atEveryPrime : DifferentialOfCharacterAtEveryPrime p :=
  OM.differentialOfCharacter_of_differentialOfPadicHom_atEveryPrime (p := p) (etaExistsUnique_holds₂ p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p) (closedSurfaceTowers_Gal_atEveryPrime p) (closedSurfaceTowers_Pnt_atEveryPrime p) (closedSurfaceTowers_De1_atEveryPrime p)

theorem closedSurfaceTowers_Conj1_atEveryPrime : ConjugationStatementAtEveryPrime p := OM.conj_main_atEveryPrime (p := p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p)

end AbsoluteGrothendieck.ClosedSurfaceTowers.N
