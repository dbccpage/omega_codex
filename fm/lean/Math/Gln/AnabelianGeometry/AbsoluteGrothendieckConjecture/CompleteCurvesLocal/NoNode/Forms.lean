import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.PlaceStabilizers

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} (G : GaussField₂ p g)
variable {G}
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def IsDualCoordinates {X : Base p} (V : Subgroup X.F) {R : ℕ} (b : Fin R → X.F) (P0 : X.F → Fin R → ℤ_[p]) : Prop :=
  (∀ j, b j ∈ V) ∧ (∀ i, IsHom p V fun v => P0 v i) ∧ ∀ w : X.F → ℂ_[p], ContinuousOn w V →
    (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') → ∀ v ∈ V, w v = form (fun j => w (b j)) (P0 v)

theorem exists_isDualCoordinates (X : Base p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ (R : ℕ) (b : Fin R → X.F) (P0 : X.F → Fin R → ℤ_[p]), IsDualCoordinates V b P0 := by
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

theorem padicHom_eq_sum_of_isDualCoordinates {X : Base p} {V : Subgroup X.F} {R : ℕ} {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]}
    (h : IsDualCoordinates V b P0) (l : X.F → ℤ_[p]) (hl : IsHom p V l) (v : X.F) (hv : v ∈ V) :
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
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {KK Γ : Type} [Field KK] [Algebra (Qb p) KK] {x : KK} {act : Γ → KK → KK} {Q : Set Γ}
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem om_logFormPullbackAt_cxT (hP : Pnt_Cut p) {X : Base p} {A : Arith X} (T : Pre0 A) (x' : T.KK)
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
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
def TwistedConstantsField (T : Pre0 A) (_τ : padicAbsGaloisGroup p) : Type := T.KK

variable (T : Pre0 A) (τ : padicAbsGaloisGroup p)
instance : Field (TwistedConstantsField T τ) := T.iF

instance twistedField_algebra_ratFunc : Algebra (RatFunc (Qb p)) (TwistedConstantsField T τ) :=
  ((algebraMap (RatFunc (Qb p)) T.KK).comp (ratFuncCoeffAutomorphism τ).toRingHom).toAlgebra

instance omAlgQ : Algebra (Qb p) (TwistedConstantsField T τ) :=
  ((algebraMap (Qb p) T.KK).comp (τ : Qb p →+* Qb p)).toAlgebra

theorem algebraMap_twistedConstantsField_const (s : Qb p) : algebraMap (Qb p) (TwistedConstantsField T τ) s = (algebraMap (Qb p) T.KK (τ s) : T.KK) := rfl

theorem algebraMap_twistedConstantsField_ratFunc (r : RatFunc (Qb p)) :
    algebraMap (RatFunc (Qb p)) (TwistedConstantsField T τ) r = (algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism τ r) : T.KK) := rfl

instance twistedField_isScalarTower : IsScalarTower (Qb p) (RatFunc (Qb p)) (TwistedConstantsField T τ) :=
  IsScalarTower.of_algebraMap_eq fun s => by
    rw [algebraMap_twistedConstantsField_const, algebraMap_twistedConstantsField_ratFunc, ratFuncCoeffAutomorphism_C, ← IsScalarTower.algebraMap_apply]

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} (A : Arith X)
theorem continuous_galoisAction_on_kernel (u : A.G1) : Continuous fun y : X.F => A.ρ1 u y :=
  A.cont.comp (continuous_const.prodMk continuous_id)

def omK (f : ArithSemidirectProduct A) : X.F ≃* X.F := (A.ρ1 f.right).trans (MulAut.conj f.left)

theorem kernelConjEquiv_apply (f : ArithSemidirectProduct A) (v : X.F) : omK A f v = f.left * A.ρ1 f.right v * f.left⁻¹ := rfl

theorem galoisAction_apply_inv_self (u : A.G1) (y : X.F) : A.ρ1 u (A.ρ1 u⁻¹ y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem galoisAction_inv_apply_self (u : A.G1) (y : X.F) : A.ρ1 u⁻¹ (A.ρ1 u y) = y := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

theorem conj_inl_eq_inl_kernelConjEquiv (f : ArithSemidirectProduct A) (v : X.F) :
    f * SemidirectProduct.inl v * f⁻¹ = SemidirectProduct.inl (omK A f v) := by
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.left_inl,
      SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, galoisAction_apply_inv_self, kernelConjEquiv_apply]
  · simp

theorem kernelConjEquiv_symm_apply (f : ArithSemidirectProduct A) (v : X.F) :
    (omK A f).symm v = A.ρ1 f.right⁻¹ (f.left⁻¹ * v * f.left) := by
  apply (omK A f).injective
  rw [MulEquiv.apply_symm_apply, kernelConjEquiv_apply, galoisAction_apply_inv_self]
  group

theorem inv_conj_inl_eq_inl_kernelConjEquiv_symm (f : ArithSemidirectProduct A) (v : X.F) :
    f⁻¹ * SemidirectProduct.inl v * f = SemidirectProduct.inl ((omK A f).symm v) := by
  have h := conj_inl_eq_inl_kernelConjEquiv A f ((omK A f).symm v)
  rw [MulEquiv.apply_symm_apply] at h
  rw [← h]
  group

theorem continuous_kernelConjEquiv (f : ArithSemidirectProduct A) : Continuous (omK A f) :=
  (continuous_const.mul (continuous_galoisAction_on_kernel A f.right)).mul continuous_const

theorem continuous_kernelConjEquiv_symm (f : ArithSemidirectProduct A) : Continuous (omK A f).symm := by
  have : ((omK A f).symm : X.F → X.F) = fun v => A.ρ1 f.right⁻¹ (f.left⁻¹ * v * f.left) :=
    funext (kernelConjEquiv_symm_apply A f)
  rw [this]
  exact (continuous_galoisAction_on_kernel A _).comp ((continuous_const.mul continuous_id).mul continuous_const)

theorem semidirect_conj_right (f e : ArithSemidirectProduct A) : (f * e * f⁻¹).right = f.right * e.right * f.right⁻¹ := by simp

theorem semidirect_conj_left (f e : ArithSemidirectProduct A) :
    (f * e * f⁻¹).left = omK A f e.left * (f.left * A.ρ1 (f * e * f⁻¹).right f.left⁻¹) := by
  rw [semidirect_conj_right]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.mul_right,
    kernelConjEquiv_apply, map_mul, MulAut.mul_apply, galoisAction_apply_inv_self]
  group

theorem semidirect_inl_injective : Function.Injective (SemidirectProduct.inl : X.F → ArithSemidirectProduct A) :=
  SemidirectProduct.inl_injective

theorem om_openSubgroupNhds (S : Set A.G1) (hS : IsOpen S) (h1 : (1 : A.G1) ∈ S) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ W → u ∈ S := by
  have ho : IsOpen (Subtype.val '' S : Set (padicAbsGaloisGroup p)) := A.G1_open.isOpenMap_subtype_val S hS
  have hm : (Subtype.val '' S : Set (padicAbsGaloisGroup p)) ∈ 𝓝 (1 : padicAbsGaloisGroup p) := ho.mem_nhds ⟨1, h1, rfl⟩
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).1 hm
  have := hE
  refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun u hu => ?_⟩
  obtain ⟨u0, hu0, he⟩ := hsub hu
  rwa [Subtype.ext he] at hu0

theorem exists_open_subgroup_mul_galoisAction_inv_mem (y : X.F) (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ W → y * A.ρ1 u y⁻¹ ∈ N := by
  refine om_openSubgroupNhds A {u | y * A.ρ1 u y⁻¹ ∈ N} ?_ ?_
  · exact hN.preimage (continuous_const.mul (A.cont.comp (continuous_id.prodMk continuous_const)))
  · show y * A.ρ1 1 y⁻¹ ∈ N
    rw [map_one, MulAut.one_apply, mul_inv_cancel]
    exact N.one_mem

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (f : ArithSemidirectProduct A)
abbrev omS (e : ArithSemidirectProduct A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

theorem galoisProjection_conj (e : ArithSemidirectProduct A) : omS (f * e * f⁻¹) = omS f * omS e * (omS f)⁻¹ := by
  simp [omS]

theorem galoisProjection_inv_conj (e : ArithSemidirectProduct A) : omS (f⁻¹ * e * f) = (omS f)⁻¹ * omS e * omS f := by
  simp [omS]

def omE : Subgroup (ArithSemidirectProduct A) := T.E.map ((MulAut.conj f : ArithSemidirectProduct A ≃* ArithSemidirectProduct A) : ArithSemidirectProduct A →* ArithSemidirectProduct A)

theorem mem_conjActingSubgroup_iff (x : ArithSemidirectProduct A) : x ∈ omE T f ↔ f⁻¹ * x * f ∈ T.E := by
  rw [omE, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

def conjSubgroupEquiv : T.E ≃* omE T f := MulEquiv.subgroupMap (MulAut.conj f) T.E

theorem conjSubgroupEquiv_apply (e : T.E) : ((conjSubgroupEquiv T f e : omE T f) : ArithSemidirectProduct A) = f * e * f⁻¹ := by
  rfl

theorem conjSubgroupEquiv_symm (e' : omE T f) : (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct A) = f⁻¹ * e' * f := by
  have h := conjSubgroupEquiv_apply T f ((conjSubgroupEquiv T f).symm e')
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]; group

def conjSubgroupAction : omE T f →* RingAut (TwistedConstantsField T (omS f)⁻¹) := T.act.comp (conjSubgroupEquiv T f).symm.toMonoidHom

theorem conjSubgroupAction_apply (e' : omE T f) (z : T.KK) : conjSubgroupAction T f e' z = T.act ((conjSubgroupEquiv T f).symm e') z := rfl

theorem conjSubgroupAction_iso (e : T.E) (z : T.KK) : conjSubgroupAction T f (conjSubgroupEquiv T f e) z = T.act e z := by
  rw [conjSubgroupAction_apply, MulEquiv.symm_apply_apply]

theorem conjSubgroupAction_algebraMap_const (e' : omE T f) (s : Qb p) :
    conjSubgroupAction T f e' (algebraMap (Qb p) (TwistedConstantsField T (omS f)⁻¹) s) =
      algebraMap (Qb p) (TwistedConstantsField T (omS f)⁻¹) ((((e' : ArithSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) s) := by
  rw [algebraMap_twistedConstantsField_const, algebraMap_twistedConstantsField_const, conjSubgroupAction_apply, T.semi]
  congr 1
  have h := galoisProjection_inv_conj f (e' : ArithSemidirectProduct A)
  simp only [omS] at h
  rw [← conjSubgroupEquiv_symm T f e'] at h
  rw [h, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  congr 2
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem conjSubgroupAction_algebraMap_ratFunc (e' : omE T f) (he : (e' : ArithSemidirectProduct A).right = 1) (r : RatFunc (Qb p)) :
    conjSubgroupAction T f e' (algebraMap (RatFunc (Qb p)) (TwistedConstantsField T (omS f)⁻¹) r) =
      algebraMap (RatFunc (Qb p)) (TwistedConstantsField T (omS f)⁻¹) r := by
  rw [algebraMap_twistedConstantsField_ratFunc, conjSubgroupAction_apply]
  refine T.fixX _ ?_ _
  rw [conjSubgroupEquiv_symm]
  simp [he]

theorem conjSubgroupAction_injective : Function.Injective (conjSubgroupAction T f) :=
  T.faith.comp (conjSubgroupEquiv T f).symm.injective

theorem isClosed_inl_mem_conjActingSubgroup : IsClosed {d : X.F | SemidirectProduct.inl d ∈ omE T f} := by
  have h : {d : X.F | SemidirectProduct.inl d ∈ omE T f} =
      (omK A f).symm ⁻¹' {d : X.F | SemidirectProduct.inl d ∈ T.E} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_conjActingSubgroup_iff, inv_conj_inl_eq_inl_kernelConjEquiv_symm]
  rw [h]
  exact T.D_closed.preimage (continuous_kernelConjEquiv_symm A f)

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : Pre0 A) (f : ArithSemidirectProduct A)
theorem galoisAction_left_eq_conj_left (e : ArithSemidirectProduct A) :
    A.ρ1 f.right e.left = f.left⁻¹ * (f * e * f⁻¹).left * A.ρ1 (f * e * f⁻¹).right f.left := by
  rw [semidirect_conj_left, kernelConjEquiv_apply, map_inv]
  group

theorem exists_open_conjSubgroupAction_eq_self (z : T.KK) : ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : omE T f, (e : ArithSemidirectProduct A).left ∈ N →
      (((e : ArithSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → conjSubgroupAction T f e z = z := by
  obtain ⟨N, U, hN, hU, hz⟩ := T.cont z
  let N1 : Subgroup X.F := N.comap (A.ρ1 f.right⁻¹).toMonoidHom
  have hN1 : IsOpen (N1 : Set X.F) := hN.preimage (continuous_galoisAction_on_kernel A _)
  let N' : Subgroup X.F := N1.comap (MulAut.conj f.left⁻¹).toMonoidHom
  have hN' : IsOpen (N' : Set X.F) :=
    hN1.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨W, hW, hW1⟩ := exists_open_subgroup_mul_galoisAction_inv_mem A f.left⁻¹ N1 hN1
  let U' : Subgroup (padicAbsGaloisGroup p) := U.comap (MulAut.conj (omS f)⁻¹).toMonoidHom ⊓ W
  have hU' : IsOpen (U' : Set (padicAbsGaloisGroup p)) :=
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW
  refine ⟨N', U', hN', hU', fun e' h1 h2 => ?_⟩
  rw [conjSubgroupAction_apply]
  have he : (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct A) = f⁻¹ * e' * f := conjSubgroupEquiv_symm T f e'
  have he' : (e' : ArithSemidirectProduct A) = f * ((conjSubgroupEquiv T f).symm e' : ArithSemidirectProduct A) * f⁻¹ := by rw [he]; group
  refine hz _ ?_ ?_
  · have h3 := galoisAction_left_eq_conj_left f (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct A)
    rw [← he'] at h3
    have h4 : A.ρ1 f.right (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct A).left ∈ N1 := by
      rw [h3]
      have h5 : f.left⁻¹ * (e' : ArithSemidirectProduct A).left * f.left⁻¹⁻¹ ∈ N1 := h1
      have h6 := hW1 (e' : ArithSemidirectProduct A).right h2.2
      rw [inv_inv] at h5 h6
      have h7 := N1.mul_mem h5 h6
      convert h7 using 1
      group
    have h8 : A.ρ1 f.right⁻¹ (A.ρ1 f.right (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct A).left) ∈ N := h4
    rwa [galoisAction_inv_apply_self] at h8
  · have h9 := galoisProjection_inv_conj f (e' : ArithSemidirectProduct A)
    rw [← he] at h9
    show omS (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct A) ∈ U
    rw [h9]
    have h10 : (omS f)⁻¹ * omS (e' : ArithSemidirectProduct A) * (omS f)⁻¹⁻¹ ∈ U := h2.1
    rwa [inv_inv] at h10

theorem exists_open_subset_image_conjActingSubgroup (N' : Subgroup X.F) (hN' : IsOpen (N' : Set X.F)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ τ ∈ U, ∃ e : omE T f, (e : ArithSemidirectProduct A).left ∈ N' ∧ (((e : ArithSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) = τ := by
  let N : Subgroup X.F := N'.comap (omK A f).toMonoidHom
  have hN : IsOpen (N : Set X.F) := hN'.preimage (continuous_kernelConjEquiv A f)
  obtain ⟨U, hU, hU1⟩ := T.img N hN
  obtain ⟨W, hW, hW1⟩ := exists_open_subgroup_mul_galoisAction_inv_mem A f.left N' hN'
  refine ⟨U.comap (MulAut.conj (omS f)⁻¹).toMonoidHom ⊓ W,
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW, fun τ hτ => ?_⟩
  obtain ⟨e, he1, he2⟩ := hU1 _ hτ.1
  have he3 : omS (f * (e : ArithSemidirectProduct A) * f⁻¹) = τ := by
    rw [galoisProjection_conj]
    have : omS (e : ArithSemidirectProduct A) = (omS f)⁻¹ * τ * (omS f)⁻¹⁻¹ := he2
    rw [this]; group
  refine ⟨conjSubgroupEquiv T f e, ?_, ?_⟩
  · rw [conjSubgroupEquiv_apply, semidirect_conj_left]
    refine N'.mul_mem he1 (hW1 _ ?_)
    have : omS (f * (e : ArithSemidirectProduct A) * f⁻¹) ∈ W := he3 ▸ hτ.2
    exact this
  · rw [conjSubgroupEquiv_apply]; exact he3

theorem mem_span_twistedConstantsField (τ : padicAbsGaloisGroup p) (B : Finset T.KK) (z : T.KK)
    (h : z ∈ Submodule.span (RatFunc (Qb p)) (B : Set T.KK)) :
    (@id (TwistedConstantsField T τ) z) ∈ Submodule.span (RatFunc (Qb p)) (@id (Set (TwistedConstantsField T τ)) (B : Set T.KK)) := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have h2 := Submodule.smul_mem (Submodule.span (RatFunc (Qb p)) (@id (Set (TwistedConstantsField T τ)) (B : Set T.KK)))
      ((ratFuncCoeffAutomorphism τ).symm r) hx
    convert h2 using 1
    simp only [id]
    rw [Algebra.smul_def]
    show _ = algebraMap _ T.KK (ratFuncCoeffAutomorphism τ ((ratFuncCoeffAutomorphism τ).symm r)) * x
    rw [RingEquiv.apply_symm_apply]

theorem exists_finset_span_fixed_conjSubgroupAction : ∃ B : Finset (TwistedConstantsField T (omS f)⁻¹), ∀ z : TwistedConstantsField T (omS f)⁻¹,
    (∀ e : omE T f, (e : ArithSemidirectProduct A).right = 1 → conjSubgroupAction T f e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (TwistedConstantsField T (omS f)⁻¹)) := by
  obtain ⟨B, hB⟩ := T.fin
  refine ⟨B, fun z hz => ?_⟩
  have h1 := hB z fun e he => by
    have h := hz (conjSubgroupEquiv T f e) (by rw [conjSubgroupEquiv_apply]; simp [he])
    exact (conjSubgroupAction_iso T f e z).symm.trans h
  exact mem_span_twistedConstantsField T _ B z h1

def conjBarePretower : Pre0 A where
  KK := TwistedConstantsField T (omS f)⁻¹
  iF := inferInstance
  iR := twistedField_algebra_ratFunc T _
  iK := omAlgQ T _
  iT := twistedField_isScalarTower T _
  E := omE T f
  act := conjSubgroupAction T f
  faith := conjSubgroupAction_injective T f
  semi := conjSubgroupAction_algebraMap_const T f
  cont := exists_open_conjSubgroupAction_eq_self T f
  img := exists_open_subset_image_conjActingSubgroup T f
  D_closed := isClosed_inl_mem_conjActingSubgroup T f
  fixX := conjSubgroupAction_algebraMap_ratFunc T f
  fin := exists_finset_span_fixed_conjSubgroupAction T f

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p}
theorem map_mem_procyclic₂ (φ : X.F →* X.F) (hφ : Continuous φ) (y d : X.F) (hd : d ∈ Cyc y) : φ d ∈ Cyc (φ y) := by
  have hd' : d ∈ closure ((Subgroup.zpowers y : Subgroup X.F) : Set X.F) := hd
  show φ d ∈ closure ((Subgroup.zpowers (φ y) : Subgroup X.F) : Set X.F)
  refine closure_mono ?_ (image_closure_subset_closure_image hφ ⟨d, hd', rfl⟩)
  rintro _ ⟨b, ⟨n, rfl⟩, rfl⟩
  exact ⟨n, by simp⟩

theorem mem_procyclic_trans (y z d : X.F) (hz : z ∈ Cyc y) (hd : d ∈ Cyc z) : d ∈ Cyc y :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hz)
    (Subgroup.isClosed_topologicalClosure _) hd

theorem padic_pow_mem_procyclic (e : Multiplicative ℤ_[p] →* X.F) (he : Continuous e) (a : ℤ_[p]) :
    e (Multiplicative.ofAdd a) ∈ Cyc (e (Multiplicative.ofAdd 1)) := by
  let g : ℤ_[p] → X.F := fun b => e (Multiplicative.ofAdd b)
  have hg : Continuous g := he.comp continuous_ofAdd
  have ha : a ∈ closure (Set.range (Nat.cast : ℕ → ℤ_[p])) := (PadicInt.denseRange_natCast (p := p)).closure_eq ▸ trivial
  show g a ∈ closure ((Subgroup.zpowers (e (Multiplicative.ofAdd 1)) : Subgroup X.F) : Set X.F)
  refine closure_mono ?_ (image_closure_subset_closure_image hg ⟨a, ha, rfl⟩)
  rintro _ ⟨b, ⟨n, rfl⟩, rfl⟩
  refine ⟨n, ?_⟩
  show e (Multiplicative.ofAdd 1) ^ (n : ℤ) = e (Multiplicative.ofAdd (n : ℤ_[p]))
  rw [zpow_natCast, ← map_pow, ← ofAdd_nsmul, nsmul_one]

variable {A : Arith X} (T : FinitelyRamifiedPretower A) (f : ArithSemidirectProduct A)
def placeToConjugate (O : Place (Qb p) T.KK) : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹) :=
  ⟨O.1, fun _ => O.2.1 _, O.2.2⟩

def placeOfConjugate (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) : Place (Qb p) T.KK :=
  ⟨O.1, fun c => by
    have h := O.2.1 (omS f c)
    rw [show algebraMap (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹) (omS f c) =
      (algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f c)) : T.KK) from rfl, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at h
    exact h, O.2.2⟩

theorem placeToConjugate_placeOfConjugate (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) : placeToConjugate T f (placeOfConjugate T f O) = O := rfl

theorem placeOfConjugate_placeToConjugate (O : Place (Qb p) T.KK) : placeOfConjugate T f (placeToConjugate T f O) = O := rfl

theorem mem_deck_conjBarePretower_iff (d : X.F) : d ∈ (conjBarePretower T.toPre0 f).D ↔ (omK A f).symm d ∈ T.D := by
  show SemidirectProduct.inl d ∈ omE T.toPre0 f ↔ SemidirectProduct.inl _ ∈ T.E
  rw [mem_conjActingSubgroup_iff, inv_conj_inl_eq_inl_kernelConjEquiv_symm]

theorem deckAction_of_inl_mem {T : Pre0 A} {d : X.F} (h : SemidirectProduct.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := dif_pos h

theorem deckAction_of_inl_notMem {T : Pre0 A} {d : X.F} (h : SemidirectProduct.inl d ∉ T.E) (z : T.KK) :
    T.a d z = z := dif_neg h

theorem conjBarePretower_deckAction (d : X.F) (z : T.KK) : (conjBarePretower T.toPre0 f).a d z = T.a ((omK A f).symm d) z := by
  by_cases h : SemidirectProduct.inl d ∈ omE T.toPre0 f
  · have h' : SemidirectProduct.inl ((omK A f).symm d) ∈ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConjEquiv_symm, ← mem_conjActingSubgroup_iff]; exact h
    have e1 : ((conjSubgroupEquiv T.toPre0 f).symm ⟨_, h⟩ : T.E) = ⟨_, h'⟩ := by
      apply Subtype.ext
      rw [conjSubgroupEquiv_symm]
      exact inv_conj_inl_eq_inl_kernelConjEquiv_symm A f d
    exact (deckAction_of_inl_mem (T := conjBarePretower T.toPre0 f) h z).trans
      ((congrArg (fun e : T.E => T.act e z) e1).trans (deckAction_of_inl_mem h' z).symm)
  · have h' : SemidirectProduct.inl ((omK A f).symm d) ∉ T.E := by
      rw [← inv_conj_inl_eq_inl_kernelConjEquiv_symm, ← mem_conjActingSubgroup_iff]; exact h
    exact (deckAction_of_inl_notMem (T := conjBarePretower T.toPre0 f) h z).trans (deckAction_of_inl_notMem h' z).symm

theorem conjSubgroupAction_finitely_ramified : ∃ S : Finset (Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)),
    ∀ (O : Place (Qb p) (TwistedConstantsField T.toPre0 (omS f)⁻¹)) (e : omE T.toPre0 f), (e : ArithSemidirectProduct A).right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ conjSubgroupAction T.toPre0 f e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : omE T.toPre0 f,
      (d : ArithSemidirectProduct A).right = 1 ∧ ∀ z, z ∈ O0.1 ↔ conjSubgroupAction T.toPre0 f d z ∈ O.1 := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S.image (placeToConjugate T f), fun O e he1 he2 he3 => ?_⟩
  have k1 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : ArithSemidirectProduct A).right = 1 := by rw [conjSubgroupEquiv_symm]; simp [he1]
  have k2 : (conjSubgroupEquiv T.toPre0 f).symm e ≠ 1 := fun h => he2 (by
    have := congrArg (conjSubgroupEquiv T.toPre0 f) h
    rwa [MulEquiv.apply_symm_apply, map_one] at this)
  obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS (placeOfConjugate T f O) _ k1 k2 he3
  refine ⟨placeToConjugate T f O0, Finset.mem_image_of_mem _ hO0, conjSubgroupEquiv T.toPre0 f d, ?_, fun z => ?_⟩
  · rw [conjSubgroupEquiv_apply]; simp [hd1]
  · have e2 := conjSubgroupAction_iso T.toPre0 f d z
    refine (hd2 z).trans ?_
    exact iff_of_eq (congrArg (fun y => y ∈ O.1) e2.symm)

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : FinitelyRamifiedPretower A) (f : ArithSemidirectProduct A)
theorem eq_inl_kernelConjEquiv_of_right_eq_one (e : omE T.toPre0 f) (he : (e : ArithSemidirectProduct A).right = 1) :
    (e : ArithSemidirectProduct A) = SemidirectProduct.inl (omK A f (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : ArithSemidirectProduct A).left) := by
  have k1 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : ArithSemidirectProduct A).right = 1 := by rw [conjSubgroupEquiv_symm]; simp [he]
  have k2 : (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : ArithSemidirectProduct A) =
      SemidirectProduct.inl (((conjSubgroupEquiv T.toPre0 f).symm e : T.E) : ArithSemidirectProduct A).left :=
    SemidirectProduct.ext rfl (by rw [k1]; rfl)
  rw [← conj_inl_eq_inl_kernelConjEquiv, ← k2, conjSubgroupEquiv_symm]
  group

def conjugatePretower : FinitelyRamifiedPretower A where
  toPre0 := conjBarePretower T.toPre0 f
  ram := conjSubgroupAction_finitely_ramified T f

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} (A : Arith X)
def ConjugateCharacterRel (f : ArithSemidirectProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) : Prop :=
  ∀ v, (omK A f v ∈ V' ↔ v ∈ V) ∧ w' (omK A f v) = chi p (omS f) * omS f • w v

theorem additive_hom_conj_eq (V : Subgroup X.F) (w : X.F → ℂ_[p]) (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v')
    (j a : X.F) (hj : j ∈ V) (ha : a ∈ V) : w (j * a * j⁻¹) = w a := by
  have h1 : w 1 = 0 := by
    have := hw 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    linear_combination -this
  have h2 := hw j hj j⁻¹ (V.inv_mem hj)
  rw [mul_inv_cancel, h1] at h2
  rw [hw _ (V.mul_mem hj ha) _ (V.inv_mem hj), hw _ hj _ ha]
  linear_combination -h2

theorem mem_weightOneHoms_of_conjugateCharacterRel (f : ArithSemidirectProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w')
    (hVo : IsOpen (V : Set X.F)) (hw : w ∈ SurfaceWeightOneHoms A V) : w' ∈ SurfaceWeightOneHoms A V' := by
  have hV' : ∀ v', v' ∈ V' ↔ (omK A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  have hw' : ∀ v', w' v' = chi p (omS f) * omS f • w ((omK A f).symm v') := fun v' => by
    rw [← (hr _).2, MulEquiv.apply_symm_apply]
  obtain ⟨hc, ha, U, hU, hU1⟩ := hw
  refine ⟨?_, fun v1 h1 v2 h2 => ?_, ?_⟩
  · have hg : Continuous fun y : ℂ_[p] => chi p (omS f) * omS f • y :=
      continuous_const.mul (galoisExtendCompletion_continuous (omS f))
    refine ContinuousOn.congr (f := fun v' => chi p (omS f) * omS f • w ((omK A f).symm v')) ?_
      fun v' _ => hw' v'
    exact hg.comp_continuousOn (hc.comp (continuous_kernelConjEquiv_symm A f).continuousOn fun v' hv' => (hV' v').1 hv')
  · rw [hw', hw', hw', map_mul, ha _ ((hV' _).1 h1) _ ((hV' _).1 h2), absGalois_smul_add, mul_add]
  · let N : Subgroup X.F := V.comap (A.ρ1 f.right⁻¹).toMonoidHom
    have hN : IsOpen (N : Set X.F) := hVo.preimage (continuous_galoisAction_on_kernel A _)
    obtain ⟨W, hW, hW1⟩ := exists_open_subgroup_mul_galoisAction_inv_mem A f.left⁻¹ N hN
    refine ⟨U.comap (MulAut.conj (omS f)⁻¹).toMonoidHom ⊓ W,
      (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW, fun u hu v' hv' => ?_⟩
    have hv : (omK A f).symm v' ∈ V := (hV' v').1 hv'
    have hu0 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) ∈ U := by
      have h := hu.1
      have h' : (omS f)⁻¹ * (u : padicAbsGaloisGroup p) * (omS f)⁻¹⁻¹ ∈ U := h
      rw [inv_inv] at h'
      simpa [omS] using h'
    obtain ⟨k1, k2⟩ := hU1 _ hu0 _ hv
    have hj : A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left) ∈ V := by
      have h := hW1 u hu.2
      rw [inv_inv] at h
      exact h
    have key : (omK A f).symm (A.ρ1 u v') = A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left) *
        A.ρ1 (f.right⁻¹ * u * f.right) ((omK A f).symm v') * (A.ρ1 f.right⁻¹ (f.left⁻¹ * A.ρ1 u f.left))⁻¹ := by
      have e1 : v' = omK A f ((omK A f).symm v') := (MulEquiv.apply_symm_apply _ _).symm
      conv_lhs => rw [e1]
      simp only [kernelConjEquiv_symm_apply, kernelConjEquiv_apply, map_mul, map_inv, MulAut.mul_apply]
      group
    refine ⟨?_, ?_⟩
    · rw [hV', key]; exact V.mul_mem (V.mul_mem hj k1) (V.inv_mem hj)
    · rw [hw', key, additive_hom_conj_eq V w ha _ _ hj k1, k2, hw', absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul,
        absGalois_smul_mul, absGalois_smul_chi, absGalois_smul_smul]
      have e2 : ((f.right⁻¹ * u * f.right : A.G1) : padicAbsGaloisGroup p) = (omS f)⁻¹ * u * omS f := by simp [omS]
      rw [e2, chi_inv_mul_mul_conj, show omS f * ((omS f)⁻¹ * (u : padicAbsGaloisGroup p) * omS f) = u * omS f by group]
      ring

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} (A : Arith X)
theorem galoisProjection_inv (f : ArithSemidirectProduct A) : omS f⁻¹ = (omS f)⁻¹ := by simp [omS]

theorem kernelConjEquiv_inv (f : ArithSemidirectProduct A) (x : X.F) : omK A f⁻¹ x = (omK A f).symm x := by
  apply SemidirectProduct.inl_injective (φ := A.ρ1)
  rw [← conj_inl_eq_inl_kernelConjEquiv, inv_inv, inv_conj_inl_eq_inl_kernelConjEquiv_symm]

theorem conjugateCharacterRel_inv (f : ArithSemidirectProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w') :
    ConjugateCharacterRel A f⁻¹ V' V w' w := by
  intro v'
  have h := hr ((omK A f).symm v')
  rw [MulEquiv.apply_symm_apply] at h
  rw [kernelConjEquiv_inv, galoisProjection_inv, h.2, chi_inv_mul_inv_smul_chi_mul_smul]
  exact ⟨h.1.symm, rfl⟩

theorem isOpen_of_conjugateCharacterRel (f : ArithSemidirectProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : IsOpen (V' : Set X.F) := by
  have e : (V' : Set X.F) = (omK A f).symm ⁻¹' (V : Set X.F) := by
    ext v'
    have h := (hr ((omK A f).symm v')).1
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  rw [e]
  exact hV.preimage (continuous_kernelConjEquiv_symm A f)

theorem mem_weightOneHoms_iff_of_conjugateCharacterRel (f : ArithSemidirectProduct A) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p]) (hr : ConjugateCharacterRel A f V V' w w')
    (hV : IsOpen (V : Set X.F)) : w' ∈ SurfaceWeightOneHoms A V' ↔ w ∈ SurfaceWeightOneHoms A V :=
  ⟨mem_weightOneHoms_of_conjugateCharacterRel A f⁻¹ V' V w' w (conjugateCharacterRel_inv A f V V' w w' hr) (isOpen_of_conjugateCharacterRel A f V V' w w' hr hV),
    mem_weightOneHoms_of_conjugateCharacterRel A f V V' w w' hr hV⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X} (T : FinitelyRamifiedPretower A) (f : ArithSemidirectProduct A)
theorem conjugatePretower_coordinate : ((conjugatePretower T f).x : T.KK) = T.x := by
  show algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism _ RatFunc.X) = _
  rw [ratFuncCoeffAutomorphism_X]
  rfl

theorem isHom_comp_kernelConjEquiv_symm (V V' : Subgroup X.F) (hV : ∀ v', v' ∈ V' → (omK A f).symm v' ∈ V) (l : X.F → ℤ_[p])
    (hl : IsHom p V l) : IsHom p V' fun v' => l ((omK A f).symm v') :=
  ⟨hl.1.comp (continuous_kernelConjEquiv_symm A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem om_isHomComp (V V' : Subgroup X.F) (hV : ∀ v, v ∈ V → omK A f v ∈ V') (l : X.F → ℤ_[p])
    (hl : IsHom p V' l) : IsHom p V fun v => l (omK A f v) :=
  ⟨hl.1.comp (continuous_kernelConjEquiv A f).continuousOn hV, fun x hx y hy => by
    simp only [map_mul]; exact hl.2 _ (hV x hx) _ (hV y hy)⟩

theorem conjugatePretower_deckAction (d : X.F) (z : T.KK) : (conjugatePretower T f).a d z = T.a ((omK A f).symm d) z := conjBarePretower_deckAction T f d z

theorem conjugatePretower_isForm_of_isForm (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRel A f V V' w w') (g : T.KK) (hg : T.IsDifferentialFormOf V w g) : (conjugatePretower T f).IsDifferentialFormOf V' w' g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  have hV' : ∀ v', v' ∈ V' ↔ (omK A f).symm v' ∈ V := fun v' => by
    rw [← (hr _).1, MulEquiv.apply_symm_apply]
  refine ⟨h, fun i => chi p (omS f) * omS f • c i, fun v' => P ((omK A f).symm v'),
    fun i => isHom_comp_kernelConjEquiv_symm f V V' (fun v' hv' => (hV' v').1 hv') _ (hP i), fun v' hv' => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hV' v').1 hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · exact logFormPullbackAt_single_transport (KK' := (conjugatePretower T f).KK) (iF' := (conjugatePretower T f).iF) (iK' := (conjugatePretower T f).iK) hE hN (omS f) (RingEquiv.refl T.KK)
      (fun s => by
        show _ = algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f s))
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl)
      T.x (conjugatePretower T f).x (conjugatePretower_coordinate T f).symm T.a (conjugatePretower T f).a (T.D ⊓ V) ((conjugatePretower T f).D ⊓ V') (omK A f).symm
      (fun d hd => ⟨(mem_deck_conjBarePretower_iff T f d).1 hd.1, (hV' d).1 hd.2⟩) (fun d z => conjBarePretower_deckAction T f d z) c _ (fun i => rfl) P _
      (fun d => rfl) g g rfl hD

theorem isForm_of_conjugatePretower_isForm (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (V V' : Subgroup X.F) (w w' : X.F → ℂ_[p])
    (hr : ConjugateCharacterRel A f V V' w w') (g : T.KK) (hg : (conjugatePretower T f).IsDifferentialFormOf V' w' g) : T.IsDifferentialFormOf V w g := by
  obtain ⟨h, c, P, hP, hw, hD⟩ := hg
  refine ⟨h, fun i => chi p (omS f)⁻¹ * (omS f)⁻¹ • c i, fun v => P (omK A f v),
    fun i => om_isHomComp f V V' (fun v hv => (hr v).1.2 hv) _ (hP i), fun v hv => ?_, ?_⟩
  · rw [form_chi_mul_smul, ← hw _ ((hr v).1.2 hv), (hr v).2, chi_inv_mul_inv_smul_chi_mul_smul]
  · exact logFormPullbackAt_single_transport (KK := (conjugatePretower T f).KK) (KK' := T.KK) (iF := (conjugatePretower T f).iF) (iK := (conjugatePretower T f).iK) hE hN (omS f)⁻¹ (RingEquiv.refl T.KK)
      (fun s => rfl) (conjugatePretower T f).x T.x (conjugatePretower_coordinate T f) (conjugatePretower T f).a T.a ((conjugatePretower T f).D ⊓ V') (T.D ⊓ V) (omK A f)
      (fun d hd => ⟨(mem_deck_conjBarePretower_iff T f _).2 (by rw [MulEquiv.symm_apply_apply]; exact hd.1), (hr d).1.2 hd.2⟩)
      (fun d z => ((conjugatePretower_deckAction T f (omK A f d) z).trans
        (congrArg (fun y => T.a y z) (MulEquiv.symm_apply_apply (omK A f) d))).symm)
      c _ (fun i => rfl) P _ (fun d => rfl) g g rfl hD

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem exists_point_sum_eq_of_logFormPullbackAt (hP : Pnt_Cut p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h m : ℕ}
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

theorem logFormPullbackAt_form_unique (hP : Pnt_Cut p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {g g' : T.KK}
    (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g])
    (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P ![1] ![g']) : g = g' := by
  obtain ⟨n, G, io, -, h⟩ := exists_point_sum_eq_of_logFormPullbackAt hP T hV H H'
  exact io.injective (by simpa using h)

theorem logFormPullbackAt_coeff_unique (hP : Pnt_Cut p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} {a a' : Fin m → ℂ_[p]} {g : Fin m → T.KK}
    (hg : LinearIndependent (Qb p) g) (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g)
    (H' : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a' g) : a = a' := by
  obtain ⟨n, G, io, h1, h⟩ := exists_point_sum_eq_of_logFormPullbackAt hP T hV H H'
  exact sub_eq_zero.1 (h1 m (a - a') g hg (by simp [sub_mul, Finset.sum_sub_distrib, h]))

theorem derivation_eq_zero_of_coordinate_eq_zero (hP : Pnt_Cut p) (T : Pre0 A) (Dx δ : Derivation (Qb p) T.KK T.KK) (h1 : Dx T.x = 1)
    (h0 : δ T.x = 0) (z : T.KK) : δ z = 0 := by
  obtain ⟨n, G, io, q, L, x0, F, hL, D, hs, hx, hxL, hD, -⟩ := (hP X A T).1 ⊤ isOpen_univ
  have h2 := ((hP X A T).2 n G io hs hx).2
  obtain ⟨L', x1, F', hL', D', hLL, hB, hD', -⟩ := (h2 L x0 F hL D hxL hD).2.1 {z}
  obtain ⟨⟨k, hk⟩, -, -, hch⟩ := h2 L' x1 F' hL' D' (hLL hxL) hD'
  have hz := hB z (Finset.mem_singleton_self z)
  have e := (hch Dx h1 z hz k).symm.trans (hch (Dx + δ) (by simp [h1, h0]) z hz k)
  simpa using io.injective (mul_right_cancel₀ hk e)

theorem derivation_act_coordinate_ne_zero (hP : Pnt_Cut p) (T : Pre0 A) (Dx : Derivation (Qb p) T.KK T.KK) (h1 : Dx T.x = 1) (e : T.E) :
    Dx (T.act e T.x) ≠ 0 := by
  let φ : T.KK ≃+* T.KK := T.act e
  have hφ : ∀ s : Qb p, φ (algebraMap (Qb p) T.KK ((omS (e : ArithSemidirectProduct A)).symm s)) = algebraMap (Qb p) T.KK s :=
    fun s => (T.semi e _).trans (congrArg _ ((omS (e : ArithSemidirectProduct A)).apply_symm_apply s))
  let l : T.KK →ₗ[Qb p] T.KK :=
    { toFun := fun z => φ (Dx (φ.symm z))
      map_add' := fun a b => by simp
      map_smul' := fun s z => by
        rw [Algebra.smul_def, map_mul, ← hφ s, φ.symm_apply_apply, ← Algebra.smul_def, Derivation.map_smul,
          Algebra.smul_def, map_mul, hφ, RingHom.id_apply, Algebra.smul_def] }
  let D' : Derivation (Qb p) T.KK T.KK := Derivation.mk' l fun a b => by simp [l]
  have h2 : D' (φ T.x) = 1 := by simp [D', l, h1]
  have h3 := derivation_eq_zero_of_coordinate_eq_zero hP T Dx (D' - D' T.x • Dx) h1 (by simp [h1]) (φ T.x)
  intro h
  have h4 : Dx (φ T.x) = 0 := h
  simp [h2, h4] at h3

theorem kernelConjEquiv_symm_mem_deck_iff (T : Pre0 A) (e : T.E) (d : X.F) : (omK A e).symm d ∈ T.D ↔ d ∈ T.D := by
  show SemidirectProduct.inl _ ∈ T.E ↔ SemidirectProduct.inl d ∈ T.E
  rw [← inv_conj_inl_eq_inl_kernelConjEquiv_symm, T.E.mul_mem_cancel_right e.2, T.E.mul_mem_cancel_left (T.E.inv_mem e.2)]

theorem deckAction_act_eq_act_deckAction (T : Pre0 A) (e : T.E) (d : X.F) (z : T.KK) :
    T.a d (T.act e z) = T.act e (T.a ((omK A e).symm d) z) := by
  by_cases h : SemidirectProduct.inl d ∈ T.E
  · have h' : SemidirectProduct.inl ((omK A e).symm d) ∈ T.E := (kernelConjEquiv_symm_mem_deck_iff T e d).2 h
    rw [deckAction_of_inl_mem h, deckAction_of_inl_mem h', ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [← inv_conj_inl_eq_inl_kernelConjEquiv_symm]; group
  · rw [deckAction_of_inl_notMem h, deckAction_of_inl_notMem fun h' => h ((kernelConjEquiv_symm_mem_deck_iff T e d).1 h')]

theorem om_logFormPullbackAt_E (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (T : Pre0 A) (e : T.E) {V V' : Subgroup X.F}
    (hV : ∀ v ∈ V', (omK A e).symm v ∈ V) {h m : ℕ} {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]}
    {a : Fin m → ℂ_[p]} {g : Fin m → T.KK} (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g) :
    LogFormPullbackAt p (T.act e T.x) T.a (T.D ⊓ V' : Subgroup X.F) (fun i => chi p (omS (e : ArithSemidirectProduct A)) * omS (e : ArithSemidirectProduct A) • c i)
      (fun d => P ((omK A e).symm d)) (fun i => omS (e : ArithSemidirectProduct A) • a i) fun i => T.act e (g i) :=
  logFormPullbackAt_semilinear_transport hE hN (omS (e : ArithSemidirectProduct A)) (T.act e) (T.semi e) T.x T.a T.a (T.D ⊓ V : Subgroup X.F)
    (T.D ⊓ V' : Subgroup X.F) (omK A e).symm
    (fun d hd => ⟨(kernelConjEquiv_symm_mem_deck_iff T e d).2 hd.1, hV d hd.2⟩) (deckAction_act_eq_act_deckAction T e) c P a g H

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem logFormPullbackAt_iff_dualCoordinates (hH : EtaExistsUnique p) (T : Pre0 A) {V : Subgroup X.F} {R : ℕ} {b : Fin R → X.F}
    {P0 : X.F → Fin R → ℤ_[p]} (hb : IsDualCoordinates V b P0) {m0 : ℕ} {c0 : Fin R → ℂ_[p]} {a0 : Fin m0 → ℂ_[p]}
    {g0 : Fin m0 → T.KK} (h0 : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c0 P0 a0 g0) {w : X.F → ℂ_[p]} {h m : ℕ}
    {c : Fin h → ℂ_[p]} {P : X.F → Fin h → ℤ_[p]} (hP : ∀ i, IsHom p V fun v => P v i)
    (hw : ∀ v ∈ V, w v = form c (P v)) (a : Fin m → ℂ_[p]) (g : Fin m → T.KK) :
    LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) c P a g ↔
      LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 a g := by
  rw [show (fun j => w (b j)) = fun j => form c (P (b j)) from funext fun j => hw _ (hb.1 j)]
  exact logFormPullbackAt_matrix_iff hH (fun j => P (b j)) (fun v hv i => padicHom_eq_sum_of_isDualCoordinates hb _ (hP i) v hv.2) h0 c a g

theorem exists_open_lift_fixing_coordinate_and_forms (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {m : ℕ} (g : Fin m → T.KK)
    (U0 : Subgroup (padicAbsGaloisGroup p)) (hU0 : IsOpen (U0 : Set (padicAbsGaloisGroup p))) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∃ e : T.E, omS (e : ArithSemidirectProduct A) = σ ∧ σ ∈ U0 ∧
      (e : ArithSemidirectProduct A).left ∈ V ∧ T.act e T.x = T.x ∧ ∀ i, T.act e (g i) = g i := by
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

theorem logFormPullbackAt_coeff_mem_range_algebraMap (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hP : Pnt_Cut p) (T : Pre0 A)
    {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {R : ℕ} {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]}
    (hb : IsDualCoordinates V b P0) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) {m : ℕ} {a : Fin m → ℂ_[p]} {g : Fin m → T.KK}
    (hg : LinearIndependent (Qb p) g) (H : LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 a g)
    (i : Fin m) : ∃ s : Qb p, algebraMap (Qb p) ℂ_[p] s = a i := by
  obtain ⟨hc, ha, U0, hU0, h0⟩ := hw
  obtain ⟨U, hU, h1⟩ := exists_open_lift_fixing_coordinate_and_forms T hV g U0 hU0
  refine exists_algebraMap_eq_of_fixed_by_open U hU _ fun σ hσ => ?_
  obtain ⟨e, rfl, h2, h3, h4, h5⟩ := h1 σ hσ
  have hκ : ∀ v ∈ V, (omK A e).symm v ∈ V := fun v hv => by
    rw [kernelConjEquiv_symm_apply]
    exact (h0 (e : ArithSemidirectProduct A).right⁻¹ (U0.inv_mem h2) _ (V.mul_mem (V.mul_mem (V.inv_mem h3) hv) h3)).1
  have H1 := om_logFormPullbackAt_E hE hN T e hκ H
  simp only [h4, h5] at H1
  have H2 := (logFormPullbackAt_iff_dualCoordinates hH T hb H (w := w) (fun j => isHom_comp_kernelConjEquiv_symm (e : ArithSemidirectProduct A) V V hκ _ (hb.2.1 j)) (fun v hv => by
    obtain ⟨k1, k2⟩ := h0 (e : ArithSemidirectProduct A).right h2 _ (hκ v hv)
    rw [form_chi_mul_smul, ← hb.2.2 w hc ha _ (hκ v hv), ← k2, ← additive_hom_conj_eq V w ha _ _ h3 k1, ← kernelConjEquiv_apply,
      MulEquiv.apply_symm_apply]) _ _).1 H1
  exact congrFun (logFormPullbackAt_coeff_unique hP T hV hg H2 H) i

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {k R K : Type} [Field k] [Field R] [Field K] [Algebra k R] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
  (M : IntermediateField R K) {m : ℕ}
end
variable {X : Base p} {A : Arith X}
theorem exists_form_residue_eq_character (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hP : Pnt_Cut p) (hDe : DifferentialOfPadicHom p) (T : FinitelyRamifiedPretower A)
    {V : Subgroup X.F} [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (hV : IsOpen (V : Set X.F)) {R : ℕ}
    {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]} (hb : IsDualCoordinates V b P0) {w : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) :
    ∃ g0 : T.M V, LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![(g0 : T.KK)] ∧
      ∀ (y : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = y.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ y g0 ∧ algebraMap (Qb p) ℂ_[p] (placeResidue y g0) = w ν := by
  obtain ⟨m, g, hg, ho, -, -, hl⟩ := hDe X A T V hV
  choose a ha hr using fun j => hl _ (hb.2.1 j)
  have H := logFormPullbackAt_sum hH ha fun j => w (b j)
  have hg' : LinearIndependent (Qb p) fun i => (g i : T.KK) := linearIndependent_coe_intermediate (T.M V) g hg
  choose β hβ using logFormPullbackAt_coeff_mem_range_algebraMap hH hE hN hP T.toPre0 hV hb hw hg' H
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
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

section
namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Base p} {A : Arith X}
theorem mem_weightOneHoms_of_le {V V' : Subgroup X.F} (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ SurfaceWeightOneHoms A V) : w ∈ SurfaceWeightOneHoms A V' := by
  obtain ⟨hc, ha, U, hU, h⟩ := hw
  obtain ⟨S, S', hS, -, h1, h2, h3⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : A.G1)))
    (V'.isClosed_of_isOpen hV').isCompact (hV'.preimage A.cont) (by
      rintro ⟨u, v⟩ ⟨rfl, hv⟩
      simpa using hv)
  obtain ⟨W, hW, hW1⟩ := om_openSubgroupNhds A S hS (h1 rfl)
  exact ⟨hc.mono hle, fun v hv v' hv' => ha v (hle hv) v' (hle hv'), U ⊓ W, hU.inter hW, fun u hu v hv =>
    ⟨h3 (Set.mk_mem_prod (hW1 u hu.2) (h2 hv)), (h u hu.1 v (hle hv)).2⟩⟩

theorem add_mul_mem_weightOneHoms {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (hw : w ∈ SurfaceWeightOneHoms A V) (hw' : w' ∈ SurfaceWeightOneHoms A V) (s : Qb p) :
    (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ SurfaceWeightOneHoms A V := by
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

theorem differentialOfCharacter_of_differentialOfPadicHom (hH : EtaExistsUnique p) (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) (hG : GaloisTheoryStatement p)
    (hP : Pnt_Cut p) (hDe : DifferentialOfPadicHom p) : DifferentialOfCharacter p := by
  intro X A T V _ hV
  obtain ⟨R, b, P0, hb⟩ := exists_isDualCoordinates X V hV
  have key : ∀ w ∈ SurfaceWeightOneHoms A V, ∀ g, T.IsDifferentialFormOf V w g ↔
      LogFormPullbackAt p T.x T.a (T.D ⊓ V : Subgroup X.F) (fun j => w (b j)) P0 ![1] ![g] := fun w hw g => by
    obtain ⟨g0, h0, -⟩ := exists_form_residue_eq_character hH hE hN hP hDe T hV hb hw
    exact ⟨fun ⟨h, c, P, h1, h2, h3⟩ => (logFormPullbackAt_iff_dualCoordinates hH T.toPre0 hb h0 h1 h2 _ _).1 h3,
      fun H => ⟨R, _, P0, hb.2.1, hb.2.2 w hw.1 hw.2.1, H⟩⟩
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨g0, h0, hr⟩ := exists_form_residue_eq_character hH hE hN hP hDe T hV hb hw
    have huni : ∀ g, T.IsDifferentialFormOf V w g → g = g0 := fun g hg => logFormPullbackAt_form_unique hP T.toPre0 hV ((key w hw g).1 hg) h0
    refine ⟨⟨g0, (key w hw _).2 h0, huni⟩, fun g hg => ⟨fun h c P h1 h2 => ?_, ⟨g0, (huni g hg).symm,
      fun y O ν h1 h2 => ?_⟩, fun V' hV' hle => ⟨mem_weightOneHoms_of_le hV' hle hw, ?_⟩,
      fun w' hw' g' hg' s => ⟨add_mul_mem_weightOneHoms hw hw' s, ?_⟩, fun e V' w' Dx hDx hrel => ?_⟩⟩
    · exact (logFormPullbackAt_iff_dualCoordinates hH T.toPre0 hb h0 h1 h2 _ _).2 ((key w hw g).1 hg)
    · obtain ⟨k1, k2⟩ := hr y O ν h1 h2
      exact ⟨Or.inr ⟨k1, fun h => ordw_nonneg_of_resF_eq_zero y g0 k1
        ((algebraMap (Qb p) ℂ_[p]).injective (by rw [k2, h, map_zero]))⟩, k2⟩
    · obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      exact ⟨h, c, P, fun i => ⟨(h1 i).1.mono hle, fun x hx y hy => (h1 i).2 x (hle hx) y (hle hy)⟩,
        fun v hv => h2 v (hle hv), logFormPullbackAt_mono (SetLike.coe_subset_coe.2 (inf_le_inf_left _ hle)) h3⟩
    · exact (key _ (add_mul_mem_weightOneHoms hw hw' s) _).2 (logFormPullbackAt_add_mul s ((key w hw g).1 hg) ((key w' hw' g').1 hg'))
    · have hr : ConjugateCharacterRel A e V V' w w' := fun v => hrel v (omK A e v) (conj_inl_eq_inl_kernelConjEquiv A e v).symm
      have hV' : ∀ v' ∈ V', (omK A e).symm v' ∈ V := fun v' hv' =>
        (hr _).1.1 (by rwa [MulEquiv.apply_symm_apply])
      obtain ⟨h, c, P, h1, h2, h3⟩ := hg
      have H := om_logFormPullbackAt_cxT hP T.toPre0 _ Dx hDx (derivation_act_coordinate_ne_zero hP T.toPre0 Dx hDx e) _ _ _ _ _
        (om_logFormPullbackAt_E hE hN T.toPre0 e hV' h3)
      rw [absGalois_smul_vec_one, show (fun i => T.act e ((![g] : Fin 1 → T.KK) i) * Dx (T.act e T.x)) =
        ![T.act e g * Dx (T.act e T.x)] from funext fun i => by fin_cases i; rfl] at H
      refine ⟨mem_weightOneHoms_of_conjugateCharacterRel A e V V' w w' hr hV hw, h, _, _, fun i => isHom_comp_kernelConjEquiv_symm (e : ArithSemidirectProduct A) V V' hV' _ (h1 i),
        fun v' hv' => ?_, H⟩
      rw [form_chi_mul_smul, ← h2 _ (hV' v' hv'), ← (hr _).2, MulEquiv.apply_symm_apply]
  · have := (hG X A T.toPre0 V hV).2.1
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
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem conjugatePretower_tower (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) {X : Base p} {A : Arith X} (T : FinitelyRamifiedPretower A) (f : ArithSemidirectProduct A)
    (hT : T.Tower) : (conjugatePretower T f).Tower := by
  intro z
  obtain ⟨V, hV, hz⟩ := hT z
  let V' : Subgroup X.F := V.comap (omK A f).symm.toMonoidHom
  have hr : ∀ w : X.F → ℂ_[p], ConjugateCharacterRel A f V V' w fun v' => chi p (omS f) * omS f • w ((omK A f).symm v') :=
    fun w v => ⟨by
      show (omK A f).symm (omK A f v) ∈ V ↔ v ∈ V
      rw [MulEquiv.symm_apply_apply], by
      show chi p (omS f) * omS f • w ((omK A f).symm (omK A f v)) = _
      rw [MulEquiv.symm_apply_apply]⟩
  refine ⟨V', isOpen_of_conjugateCharacterRel A f V V' 0 _ (hr 0) hV, ?_⟩
  have hsub : ∀ g, g ∈ T.Frm V → g ∈ (conjugatePretower T f).Frm V' := fun g ⟨w, hw, hg⟩ =>
    ⟨_, (mem_weightOneHoms_iff_of_conjugateCharacterRel A f V V' w _ (hr w) hV).2 hw, conjugatePretower_isForm_of_isForm T f hE hN V V' w _ (hr w) g hg⟩
  have h1 : z ∈ Subfield.closure (Set.range (algebraMap (Qb p) T.KK) ∪
      {y | ∃ g ∈ T.Frm V, ∃ g' ∈ T.Frm V, y = g / g'}) := by
    rw [← IntermediateField.adjoin_toSubfield]; exact hz
  show z ∈ (IntermediateField.adjoin (Qb p) _).toSubfield
  rw [IntermediateField.adjoin_toSubfield]
  refine Subfield.closure_mono (K := T.KK) ?_ h1
  rintro y (⟨s, rfl⟩ | ⟨g, hg, g', hg', rfl⟩)
  · left
    refine ⟨omS f s, ?_⟩
    show algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f s)) = _
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · right
    exact ⟨g, hsub g hg, g', hsub g' hg', rfl⟩

theorem conjugatePretower_op {X : Base p} {A : Arith X} (T : FinitelyRamifiedPretower A) (f : ArithSemidirectProduct A) (hT : T.HasOpenGroup) : (conjugatePretower T f).HasOpenGroup := by
  have e : ((conjugatePretower T f).D : Set X.F) = (omK A f).symm ⁻¹' (T.D : Set X.F) := Set.ext fun d => mem_deck_conjBarePretower_iff T f d
  show IsOpen ((conjugatePretower T f).D : Set X.F)
  rw [e]
  exact IsOpen.preimage (continuous_kernelConjEquiv_symm A f) hT

theorem conj_main (hE : EmbeddingStatement p) (hN : EtaEmbeddingNaturality p) : ConjugationStatement p := by
  intro X A T f
  refine ⟨conjugatePretower T f, (RingEquiv.refl T.KK : T.KK ≃+* (conjugatePretower T f).KK), fun s => ?_, (conjugatePretower_coordinate T f).symm,
    fun e => ?_, fun e e' he z => ?_, fun V V' w w' hV hrel => ?_, conjugatePretower_tower hE hN T f, conjugatePretower_op T f⟩
  · show _ = algebraMap (Qb p) T.KK ((omS f)⁻¹ (omS f s))
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; rfl
  · show f * e * f⁻¹ ∈ omE T.toPre0 f ↔ _
    rw [mem_conjActingSubgroup_iff, show f⁻¹ * (f * e * f⁻¹) * f = e by group]
  · have h1 := conjSubgroupEquiv_symm T.toPre0 f e'
    have h2 : f⁻¹ * (e' : ArithSemidirectProduct A) * f = e := by rw [he]; group
    have k : (conjSubgroupEquiv T.toPre0 f).symm e' = e := Subtype.ext (h1.trans h2)
    exact congrArg (fun x => T.act x z) k
  · have hr : ConjugateCharacterRel A f V V' w w' := fun v => hrel v (omK A f v) (conj_inl_eq_inl_kernelConjEquiv A f v).symm
    exact ⟨isOpen_of_conjugateCharacterRel A f V V' w w' hr hV, mem_weightOneHoms_iff_of_conjugateCharacterRel A f V V' w w' hr hV,
      fun g => ⟨isForm_of_conjugatePretower_isForm T f hE hN V V' w w' hr g, conjugatePretower_isForm_of_isForm T f hE hN V V' w w' hr g⟩⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.N.OM
end

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.N
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers hiding DifferentialOfPadicHom₂ DifferentialOfCharacter ConjugationStatement closedSurfaceTowers_De closedSurfaceTowers_Om closedSurfaceTowers_Conj
open AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem closedSurfaceTowers_De1 : DifferentialOfPadicHom p := NoNodePlaceStabilizers.differentialOfPadicHom_of_galoisTheory (p := p) (etaExistsUnique_holds₂ p) (etaBoundByIndex_holds p) (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Pnt p)
theorem closedSurfaceTowers_Om1 : DifferentialOfCharacter p :=
  OM.differentialOfCharacter_of_differentialOfPadicHom (p := p) (etaExistsUnique_holds₂ p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p) (closedSurfaceTowers_Gal p) (closedSurfaceTowers_Pnt p) (closedSurfaceTowers_De1 p)
theorem closedSurfaceTowers_Conj1 : ConjugationStatement p := OM.conj_main (p := p) (gaussFieldIsometricEmbeddings_holds₂ p) (etaEmbeddingNaturality_holds p)

end AbsoluteGrothendieck.ClosedSurfaceTowers.N
