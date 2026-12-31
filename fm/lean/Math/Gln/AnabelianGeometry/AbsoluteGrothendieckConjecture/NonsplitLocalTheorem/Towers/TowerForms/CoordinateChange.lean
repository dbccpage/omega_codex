import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem om_logFormPullbackAt_cxT (hP : Pnt_Cut p) {X : Ctx p} {A : Arith X} (T : Pre0 A) (x' : T.KK)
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
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_isDualCoordinates₅ (hX : GaussPointExistence₃ p) (X : Ctx p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ (R : ℕ) (b : Fin R → X.F) (P0 : X.F → Fin R → ℤ_[p]), IsDualCoordinates V b P0 := by
  classical
  obtain ⟨M, rfl, -⟩ := (hX.2.2.2 X).1 V hV
  have hF := M.ex.2.1
  obtain ⟨f, hf, hfg⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.BB.exists_dual_coordinates_of_isFreeProPBasis p hV hF
  let P0 : X.F → Fin M.R → ℤ_[p] := fun v i => if h : v ∈ M.V then f i ⟨v, h⟩ else 0
  have hP : ∀ (v : M.V) i, P0 v i = f i v := fun v i => dif_pos v.2
  refine ⟨M.R, fun j => M.b j, P0, fun j => (M.b j).2, fun i => ⟨?_, fun x hx y hy => ?_⟩, fun w hc ha v hv => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact (hf i).1.congr fun v => (hP v i).symm
  · exact (hP (⟨x, hx⟩ * ⟨y, hy⟩) i).trans (((hf i).2 _ _).trans
      (congrArg₂ (· + ·) (hP ⟨x, hx⟩ i).symm (hP ⟨y, hy⟩ i).symm))
  · let φ : M.V →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun v => Multiplicative.ofAdd
      (w v - ∑ i, GaussFieldAbelConverse.zc p (f i v) * w (M.b i))) fun x y => by
        rw [← ofAdd_add, Subgroup.coe_mul, ha _ x.2 _ y.2]
        simp only [(hf _).2, map_add, add_mul, Finset.sum_add_distrib]
        congr 1; ring
    have hcl : IsClosed (φ.ker : Set M.V) := by
      have e : (φ.ker : Set M.V) = {v : M.V | w v - ∑ i, GaussFieldAbelConverse.zc p (f i v) * w (M.b i) = 0} := rfl
      rw [e]
      refine isClosed_eq (Continuous.sub (continuousOn_iff_continuous_restrict.1 hc) ?_) continuous_const
      exact continuous_finset_sum _ fun i _ => (continuous_zc_weightOneForms.comp (hf i).1).mul continuous_const
    have h1 := AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix.mem_of_isClosed_of_isFreeProPBasis p X.hyp.1.2.2.1 hV hF φ.ker hcl (fun j => by
      show w (M.b j) - ∑ i, GaussFieldAbelConverse.zc p (f i (M.b j)) * w (M.b i) = 0
      simp [hfg, apply_ite (GaussFieldAbelConverse.zc p)]) ⟨v, hv⟩
    have h2 : w v - ∑ i, GaussFieldAbelConverse.zc p (f i ⟨v, hv⟩) * w (M.b i) = 0 := h1
    rw [sub_eq_zero] at h2
    rw [h2, form]
    exact Finset.sum_congr rfl fun i _ => by rw [← hP ⟨v, hv⟩ i]

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

def TwistedConstantsField (T : Pre0 A) (_τ : padicAbsGaloisGroup p) : Type := T.KK

variable (T : Pre0 A) (τ : padicAbsGaloisGroup p)

instance : Field (TwistedConstantsField T τ) := T.iF
instance twistedField_algebra_ratFunc : Algebra (RatFunc (Qb p)) (TwistedConstantsField T τ) :=
  ((algebraMap (RatFunc (Qb p)) T.KK).comp (ratFuncCoeffAutomorphism τ).toRingHom).toAlgebra
instance omAlgQ : Algebra (Qb p) (TwistedConstantsField T τ) :=
  ((algebraMap (Qb p) T.KK).comp (τ : Qb p →+* Qb p)).toAlgebra

theorem algebraMap_twistedConstantsField (s : Qb p) : algebraMap (Qb p) (TwistedConstantsField T τ) s = (algebraMap (Qb p) T.KK (τ s) : T.KK) := rfl
theorem algebraMap_ratFunc_twistedConstantsField₂ (r : RatFunc (Qb p)) :
    algebraMap (RatFunc (Qb p)) (TwistedConstantsField T τ) r = (algebraMap (RatFunc (Qb p)) T.KK (ratFuncCoeffAutomorphism τ r) : T.KK) := rfl

instance twistedField_isScalarTower : IsScalarTower (Qb p) (RatFunc (Qb p)) (TwistedConstantsField T τ) :=
  IsScalarTower.of_algebraMap_eq fun s => by
    rw [algebraMap_twistedConstantsField, algebraMap_ratFunc_twistedConstantsField₂, ratFuncCoeffAutomorphism_C, ← IsScalarTower.algebraMap_apply]

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} (A : Arith X)

theorem continuous_arith_action_apply (u : A.G1) : Continuous fun y : X.F => A.ρ1 u y :=
  A.cont.comp (continuous_const.prodMk continuous_id)

def omK (f : GroupCrossedProduct A) : X.F ≃* X.F := (A.ρ1 f.right).trans (MulAut.conj f.left)

theorem kernelConjEquiv_apply₃ (f : GroupCrossedProduct A) (v : X.F) : omK A f v = f.left * A.ρ1 f.right v * f.left⁻¹ := rfl

theorem conj_inl_eq_inl_kernelConjEquiv₃ (f : GroupCrossedProduct A) (v : X.F) :
    f * CrossedProductTowers.GroupCrossedProduct.inl v * f⁻¹ = CrossedProductTowers.GroupCrossedProduct.inl (omK A f v) := by
  rw [CrossedProductTowers.GroupCrossedProduct.conj_inl]
  rfl

theorem kernelConjEquiv_symm_apply₃ (f : GroupCrossedProduct A) (v : X.F) :
    (omK A f).symm v = A.ρ1 f.right⁻¹ ((A.co f.right f.right⁻¹)⁻¹ * (f.left⁻¹ * v * f.left) *
      A.co f.right f.right⁻¹) := by
  apply (omK A f).injective
  rw [MulEquiv.apply_symm_apply, kernelConjEquiv_apply₃, A.ρ_ρ_inv]
  group

theorem inv_conj_inl_eq_inl_kernelConjEquiv_symm₃ (f : GroupCrossedProduct A) (v : X.F) :
    f⁻¹ * CrossedProductTowers.GroupCrossedProduct.inl v * f = CrossedProductTowers.GroupCrossedProduct.inl ((omK A f).symm v) := by
  have h := conj_inl_eq_inl_kernelConjEquiv₃ A f ((omK A f).symm v)
  rw [MulEquiv.apply_symm_apply] at h
  rw [← h]
  group

theorem continuous_kernelConjEquiv₃ (f : GroupCrossedProduct A) : Continuous (omK A f) :=
  (continuous_const.mul (continuous_arith_action_apply A f.right)).mul continuous_const

theorem continuous_kernelConjEquiv_symm₃ (f : GroupCrossedProduct A) : Continuous (omK A f).symm := by
  have : ((omK A f).symm : X.F → X.F) = fun v => A.ρ1 f.right⁻¹ ((A.co f.right f.right⁻¹)⁻¹ *
      (f.left⁻¹ * v * f.left) * A.co f.right f.right⁻¹) :=
    funext (kernelConjEquiv_symm_apply₃ A f)
  rw [this]
  exact (continuous_arith_action_apply A _).comp
    ((continuous_const.mul ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)

theorem crossedProduct_conj_right₃ (f e : GroupCrossedProduct A) : (f * e * f⁻¹).right = f.right * e.right * f.right⁻¹ := by simp

theorem crossedProduct_conj_left₃ (f e : GroupCrossedProduct A) :
    (f * e * f⁻¹).left = omK A f e.left * (f * CrossedProductTowers.GroupCrossedProduct.inr e.right * f⁻¹).left := by
  have h : f * e * f⁻¹ = (f * CrossedProductTowers.GroupCrossedProduct.inl e.left * f⁻¹) * (f * CrossedProductTowers.GroupCrossedProduct.inr e.right * f⁻¹) := by
    conv_lhs => rw [← CrossedProductTowers.GroupCrossedProduct.inl_left_mul_inr_right e]
    group
  rw [h, conj_inl_eq_inl_kernelConjEquiv₃]
  simp

theorem om_openSubgroupNhds (S : Set A.G1) (hS : IsOpen S) (h1 : (1 : A.G1) ∈ S) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ W → u ∈ S := by
  have ho : IsOpen (Subtype.val '' S : Set (padicAbsGaloisGroup p)) := A.G1_open.isOpenMap_subtype_val S hS
  have hm : (Subtype.val '' S : Set (padicAbsGaloisGroup p)) ∈ 𝓝 (1 : padicAbsGaloisGroup p) := ho.mem_nhds ⟨1, h1, rfl⟩
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) _).1 hm
  have := hE
  refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun u hu => ?_⟩
  obtain ⟨u0, hu0, he⟩ := hsub hu
  rwa [Subtype.ext he] at hu0

theorem exists_open_subgroup_mul_action_inv_mem₂ (y : X.F) (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ W → y * A.ρ1 u y⁻¹ ∈ N := by
  refine om_openSubgroupNhds A {u | y * A.ρ1 u y⁻¹ ∈ N} ?_ ?_
  · exact hN.preimage (continuous_const.mul (A.cont.comp (continuous_id.prodMk continuous_const)))
  · show y * A.ρ1 1 y⁻¹ ∈ N
    rw [A.ρ_one, MulAut.one_apply, mul_inv_cancel]
    exact N.one_mem

theorem om_openSubgroupConj (f : GroupCrossedProduct A) (N : Subgroup X.F) (hN : IsOpen (N : Set X.F)) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ W → (f * CrossedProductTowers.GroupCrossedProduct.inr u * f⁻¹).left ∈ N := by
  refine om_openSubgroupNhds A {u | (f * CrossedProductTowers.GroupCrossedProduct.inr u * f⁻¹).left ∈ N} ?_ ?_
  · have hc : Continuous fun u : A.G1 => (f * CrossedProductTowers.GroupCrossedProduct.inr u * f⁻¹).left := by
      show Continuous fun u : A.G1 => f.left * A.ρ1 f.right 1 * A.co f.right u *
        A.ρ1 (f.right * u) (f⁻¹).left * A.co (f.right * u) (f⁻¹).right
      exact ((continuous_const.mul (A.co_cont.comp (continuous_const.prodMk continuous_id))).mul
        (A.cont.comp ((continuous_const.mul continuous_id).prodMk continuous_const))).mul
          (A.co_cont.comp ((continuous_const.mul continuous_id).prodMk continuous_const))
    exact hN.preimage hc
  · show (f * CrossedProductTowers.GroupCrossedProduct.inr 1 * f⁻¹).left ∈ N
    rw [CrossedProductTowers.GroupCrossedProduct.inr_one, mul_one, mul_inv_cancel]
    exact N.one_mem

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (f : GroupCrossedProduct A)

abbrev omS (e : GroupCrossedProduct A) : padicAbsGaloisGroup p := ((e.right : A.G1) : padicAbsGaloisGroup p)

theorem galoisPart_conj₃ (e : GroupCrossedProduct A) : omS (f * e * f⁻¹) = omS f * omS e * (omS f)⁻¹ := by
  simp [omS]

theorem galoisPart_inv_conj₃ (e : GroupCrossedProduct A) : omS (f⁻¹ * e * f) = (omS f)⁻¹ * omS e * omS f := by
  simp [omS]

def omE : Subgroup (GroupCrossedProduct A) := T.E.map ((MulAut.conj f : GroupCrossedProduct A ≃* GroupCrossedProduct A) : GroupCrossedProduct A →* GroupCrossedProduct A)

theorem mem_conjSubgroup_iff₄ (x : GroupCrossedProduct A) : x ∈ omE T f ↔ f⁻¹ * x * f ∈ T.E := by
  rw [omE, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩

def conjSubgroupEquiv : T.E ≃* omE T f := MulEquiv.subgroupMap (MulAut.conj f) T.E

theorem conjSubgroupEquiv_apply (e : T.E) : ((conjSubgroupEquiv T f e : omE T f) : GroupCrossedProduct A) = f * e * f⁻¹ := by
  rfl

theorem conjSubgroupEquiv_symm (e' : omE T f) : (((conjSubgroupEquiv T f).symm e' : T.E) : GroupCrossedProduct A) = f⁻¹ * e' * f := by
  have h := conjSubgroupEquiv_apply T f ((conjSubgroupEquiv T f).symm e')
  rw [MulEquiv.apply_symm_apply] at h
  rw [h]; group

def conjSubgroupAction : omE T f →* RingAut (TwistedConstantsField T (omS f)⁻¹) := T.act.comp (conjSubgroupEquiv T f).symm.toMonoidHom

theorem conjSubgroupAction_apply (e' : omE T f) (z : T.KK) : conjSubgroupAction T f e' z = T.act ((conjSubgroupEquiv T f).symm e') z := rfl

theorem conjSubgroupAction_iso (e : T.E) (z : T.KK) : conjSubgroupAction T f (conjSubgroupEquiv T f e) z = T.act e z := by
  rw [conjSubgroupAction_apply, MulEquiv.symm_apply_apply]

theorem conjSubgroupAction_algebraMap_constant (e' : omE T f) (s : Qb p) :
    conjSubgroupAction T f e' (algebraMap (Qb p) (TwistedConstantsField T (omS f)⁻¹) s) =
      algebraMap (Qb p) (TwistedConstantsField T (omS f)⁻¹) ((((e' : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) s) := by
  rw [algebraMap_twistedConstantsField, algebraMap_twistedConstantsField, conjSubgroupAction_apply, T.semi]
  congr 1
  have h := galoisPart_inv_conj₃ f (e' : GroupCrossedProduct A)
  simp only [omS] at h
  rw [← conjSubgroupEquiv_symm T f e'] at h
  rw [h, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  congr 2
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem conjSubgroupAction_algebraMap_ratFunc₆ (e' : omE T f) (he : (e' : GroupCrossedProduct A).right = 1) (r : RatFunc (Qb p)) :
    conjSubgroupAction T f e' (algebraMap (RatFunc (Qb p)) (TwistedConstantsField T (omS f)⁻¹) r) =
      algebraMap (RatFunc (Qb p)) (TwistedConstantsField T (omS f)⁻¹) r := by
  rw [algebraMap_ratFunc_twistedConstantsField₂, conjSubgroupAction_apply]
  refine T.fixX _ ?_ _
  rw [conjSubgroupEquiv_symm]
  simp [he]

theorem conjSubgroupAction_injective₇ : Function.Injective (conjSubgroupAction T f) :=
  T.faith.comp (conjSubgroupEquiv T f).symm.injective

theorem isClosed_inl_mem_conjSubgroup₄ : IsClosed {d : X.F | CrossedProductTowers.GroupCrossedProduct.inl d ∈ omE T f} := by
  have h : {d : X.F | CrossedProductTowers.GroupCrossedProduct.inl d ∈ omE T f} =
      (omK A f).symm ⁻¹' {d : X.F | CrossedProductTowers.GroupCrossedProduct.inl d ∈ T.E} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_conjSubgroup_iff₄, inv_conj_inl_eq_inl_kernelConjEquiv_symm₃]
  rw [h]
  exact T.D_closed.preimage (continuous_kernelConjEquiv_symm₃ A f)

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (f : GroupCrossedProduct A)

theorem exists_open_conjSubgroupAction_fixes (z : T.KK) : ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : omE T f, (e : GroupCrossedProduct A).left ∈ N →
      (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → conjSubgroupAction T f e z = z := by
  obtain ⟨N, U, hN, hU, hz⟩ := T.cont z
  let N' : Subgroup X.F := N.comap (omK A f⁻¹).toMonoidHom
  have hN' : IsOpen (N' : Set X.F) := hN.preimage (continuous_kernelConjEquiv₃ A f⁻¹)
  obtain ⟨W, hW, hW1⟩ := om_openSubgroupConj A f⁻¹ N hN
  let U' : Subgroup (padicAbsGaloisGroup p) := U.comap (MulAut.conj (omS f)⁻¹).toMonoidHom ⊓ W
  have hU' : IsOpen (U' : Set (padicAbsGaloisGroup p)) :=
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW
  refine ⟨N', U', hN', hU', fun e' h1 h2 => ?_⟩
  rw [conjSubgroupAction_apply]
  have he : (((conjSubgroupEquiv T f).symm e' : T.E) : GroupCrossedProduct A) = f⁻¹ * e' * f := conjSubgroupEquiv_symm T f e'
  have he' : (e' : GroupCrossedProduct A) = f * ((conjSubgroupEquiv T f).symm e' : GroupCrossedProduct A) * f⁻¹ := by rw [he]; group
  refine hz _ ?_ ?_
  · have h3 := crossedProduct_conj_left₃ A f⁻¹ (e' : GroupCrossedProduct A)
    have h4 := hW1 (e' : GroupCrossedProduct A).right h2.2
    rw [inv_inv] at h3 h4
    rw [he, h3]
    exact N.mul_mem h1 h4
  · have h9 := galoisPart_inv_conj₃ f (e' : GroupCrossedProduct A)
    rw [← he] at h9
    show omS (((conjSubgroupEquiv T f).symm e' : T.E) : GroupCrossedProduct A) ∈ U
    rw [h9]
    have h10 : (omS f)⁻¹ * omS (e' : GroupCrossedProduct A) * (omS f)⁻¹⁻¹ ∈ U := h2.1
    rwa [inv_inv] at h10

theorem exists_open_subset_image_conjSubgroup₃ (N' : Subgroup X.F) (hN' : IsOpen (N' : Set X.F)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ τ ∈ U, ∃ e : omE T f, (e : GroupCrossedProduct A).left ∈ N' ∧ (((e : GroupCrossedProduct A).right : A.G1) : padicAbsGaloisGroup p) = τ := by
  let N : Subgroup X.F := N'.comap (omK A f).toMonoidHom
  have hN : IsOpen (N : Set X.F) := hN'.preimage (continuous_kernelConjEquiv₃ A f)
  obtain ⟨U, hU, hU1⟩ := T.img N hN
  obtain ⟨W, hW, hW1⟩ := om_openSubgroupConj A f N' hN'
  refine ⟨U.comap (MulAut.conj (omS f)⁻¹).toMonoidHom ⊓ W.comap (MulAut.conj (omS f)⁻¹).toMonoidHom,
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter
      (hW.preimage ((continuous_const.mul continuous_id).mul continuous_const)), fun τ hτ => ?_⟩
  obtain ⟨e, he1, he2⟩ := hU1 _ hτ.1
  have he3 : omS (f * (e : GroupCrossedProduct A) * f⁻¹) = τ := by
    rw [galoisPart_conj₃]
    have : omS (e : GroupCrossedProduct A) = (omS f)⁻¹ * τ * (omS f)⁻¹⁻¹ := he2
    rw [this]; group
  refine ⟨conjSubgroupEquiv T f e, ?_, ?_⟩
  · rw [conjSubgroupEquiv_apply, crossedProduct_conj_left₃]
    refine N'.mul_mem he1 (hW1 _ ?_)
    have h : omS (e : GroupCrossedProduct A) = (omS f)⁻¹ * τ * (omS f)⁻¹⁻¹ := he2
    show omS (e : GroupCrossedProduct A) ∈ W
    rw [h]
    exact hτ.2
  · rw [conjSubgroupEquiv_apply]; exact he3

theorem mem_span_twistedConstantsField₇ (τ : padicAbsGaloisGroup p) (B : Finset T.KK) (z : T.KK)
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

theorem exists_finset_span_fixed_conjSubgroupAction₃ : ∃ B : Finset (TwistedConstantsField T (omS f)⁻¹), ∀ z : TwistedConstantsField T (omS f)⁻¹,
    (∀ e : omE T f, (e : GroupCrossedProduct A).right = 1 → conjSubgroupAction T f e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (TwistedConstantsField T (omS f)⁻¹)) := by
  obtain ⟨B, hB⟩ := T.fin
  refine ⟨B, fun z hz => ?_⟩
  have h1 := hB z fun e he => by
    have h := hz (conjSubgroupEquiv T f e) (by rw [conjSubgroupEquiv_apply]; simp [he])
    exact (conjSubgroupAction_iso T f e z).symm.trans h
  exact mem_span_twistedConstantsField₇ T _ B z h1

def conjBarePretower : Pre0 A where
  KK := TwistedConstantsField T (omS f)⁻¹
  iF := inferInstance
  iR := twistedField_algebra_ratFunc T _
  iK := omAlgQ T _
  iT := twistedField_isScalarTower T _
  E := omE T f
  act := conjSubgroupAction T f
  faith := conjSubgroupAction_injective₇ T f
  semi := conjSubgroupAction_algebraMap_constant T f
  cont := exists_open_conjSubgroupAction_fixes T f
  img := exists_open_subset_image_conjSubgroup₃ T f
  D_closed := isClosed_inl_mem_conjSubgroup₄ T f
  fixX := conjSubgroupAction_algebraMap_ratFunc₆ T f
  fin := exists_finset_span_fixed_conjSubgroupAction₃ T f

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.OM
end
