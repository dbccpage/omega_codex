import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Finiteness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Action

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (f : ArithSemidirectProduct₂AtEveryPrime A)

theorem action_left_eq_conj_left_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) :
    A.ρ1 f.right e.left = f.left⁻¹ * (f * e * f⁻¹).left * A.ρ1 (f * e * f⁻¹).right f.left := by
  rw [semidirect_conj_left₃_atEveryPrime, kernelConj_apply_atEveryPrime, map_inv]
  group

theorem conjSubgroupAction_locally_fixed_atEveryPrime (z : T.KK) : ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : omEAtEveryPrime T f, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ N →
      (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → conjSubgroupActionAtEveryPrime T f e z = z := by
  obtain ⟨N, U, hN, hU, hz⟩ := T.cont z
  let N1 : Subgroup X.F := N.comap (A.ρ1 f.right⁻¹).toMonoidHom
  have hN1 : IsOpen (N1 : Set X.F) := hN.preimage (continuous_arithAction_apply_atEveryPrime A _)
  let N' : Subgroup X.F := N1.comap (MulAut.conj f.left⁻¹).toMonoidHom
  have hN' : IsOpen (N' : Set X.F) :=
    hN1.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨W, hW, hW1⟩ := exists_open_subgroup_mul_action_inv_mem_atEveryPrime A f.left⁻¹ N1 hN1
  let U' : Subgroup (padicAbsGaloisGroup p) := U.comap (MulAut.conj (omSAtEveryPrime f)⁻¹).toMonoidHom ⊓ W
  have hU' : IsOpen (U' : Set (padicAbsGaloisGroup p)) :=
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW
  refine ⟨N', U', hN', hU', fun e' h1 h2 => ?_⟩
  rw [conjSubgroupAction_apply_atEveryPrime]
  have he : (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProduct₂AtEveryPrime A) = f⁻¹ * e' * f := conjSubgroupEquiv_symm_atEveryPrime T f e'
  have he' : (e' : ArithSemidirectProduct₂AtEveryPrime A) = f * ((conjSubgroupEquivAtEveryPrime T f).symm e' : ArithSemidirectProduct₂AtEveryPrime A) * f⁻¹ := by rw [he]; group
  refine hz _ ?_ ?_
  · have h3 := action_left_eq_conj_left_atEveryPrime f (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProduct₂AtEveryPrime A)
    rw [← he'] at h3
    have h4 : A.ρ1 f.right (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProduct₂AtEveryPrime A).left ∈ N1 := by
      rw [h3]
      have h5 : f.left⁻¹ * (e' : ArithSemidirectProduct₂AtEveryPrime A).left * f.left⁻¹⁻¹ ∈ N1 := h1
      have h6 := hW1 (e' : ArithSemidirectProduct₂AtEveryPrime A).right h2.2
      rw [inv_inv] at h5 h6
      have h7 := N1.mul_mem h5 h6
      convert h7 using 1
      group
    have h8 : A.ρ1 f.right⁻¹ (A.ρ1 f.right (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProduct₂AtEveryPrime A).left) ∈ N := h4
    rwa [arithAction_inv_apply_atEveryPrime] at h8
  · have h9 := galoisPart_inv_conj₂_atEveryPrime f (e' : ArithSemidirectProduct₂AtEveryPrime A)
    rw [← he] at h9
    show omSAtEveryPrime (((conjSubgroupEquivAtEveryPrime T f).symm e' : T.E) : ArithSemidirectProduct₂AtEveryPrime A) ∈ U
    rw [h9]
    have h10 : (omSAtEveryPrime f)⁻¹ * omSAtEveryPrime (e' : ArithSemidirectProduct₂AtEveryPrime A) * (omSAtEveryPrime f)⁻¹⁻¹ ∈ U := h2.1
    rwa [inv_inv] at h10

theorem conjSubgroup_open_image_atEveryPrime (N' : Subgroup X.F) (hN' : IsOpen (N' : Set X.F)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ τ ∈ U, ∃ e : omEAtEveryPrime T f, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ N' ∧ (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = τ := by
  let N : Subgroup X.F := N'.comap (omKAtEveryPrime A f).toMonoidHom
  have hN : IsOpen (N : Set X.F) := hN'.preimage (continuous_kernelConj₂_atEveryPrime A f)
  obtain ⟨U, hU, hU1⟩ := T.img N hN
  obtain ⟨W, hW, hW1⟩ := exists_open_subgroup_mul_action_inv_mem_atEveryPrime A f.left N' hN'
  refine ⟨U.comap (MulAut.conj (omSAtEveryPrime f)⁻¹).toMonoidHom ⊓ W,
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW, fun τ hτ => ?_⟩
  obtain ⟨e, he1, he2⟩ := hU1 _ hτ.1
  have he3 : omSAtEveryPrime (f * (e : ArithSemidirectProduct₂AtEveryPrime A) * f⁻¹) = τ := by
    rw [galoisPart_conj₂_atEveryPrime]
    have : omSAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) = (omSAtEveryPrime f)⁻¹ * τ * (omSAtEveryPrime f)⁻¹⁻¹ := he2
    rw [this]; group
  refine ⟨conjSubgroupEquivAtEveryPrime T f e, ?_, ?_⟩
  · rw [conjSubgroupEquiv_apply_atEveryPrime, semidirect_conj_left₃_atEveryPrime]
    refine N'.mul_mem he1 (hW1 _ ?_)
    have : omSAtEveryPrime (f * (e : ArithSemidirectProduct₂AtEveryPrime A) * f⁻¹) ∈ W := he3 ▸ hτ.2
    exact this
  · rw [conjSubgroupEquiv_apply_atEveryPrime]; exact he3

theorem mem_span_twistedConstantsField₆_atEveryPrime (τ : padicAbsGaloisGroup p) (B : Finset T.KK) (z : T.KK)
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

theorem conjSubgroupAction_fixed_mem_span_atEveryPrime : ∃ B : Finset (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹), ∀ z : TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹,
    (∀ e : omEAtEveryPrime T f, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → conjSubgroupActionAtEveryPrime T f e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹)) := by
  obtain ⟨B, hB⟩ := T.fin
  refine ⟨B, fun z hz => ?_⟩
  have h1 := hB z fun e he => by
    have h := hz (conjSubgroupEquivAtEveryPrime T f e) (by rw [conjSubgroupEquiv_apply_atEveryPrime]; simp [he])
    exact (conjSubgroupAction_iso_atEveryPrime T f e z).symm.trans h
  exact mem_span_twistedConstantsField₆_atEveryPrime T _ B z h1

def conjBarePretowerAtEveryPrime : Pre0AtEveryPrime A where
  KK := TwistedConstantsFieldAtEveryPrime T (omSAtEveryPrime f)⁻¹
  iF := inferInstance
  iR := twistedField_algebra_ratFunc_atEveryPrime T _
  iK := omAlgQAtEveryPrime T _
  iT := twistedField_isScalarTower_atEveryPrime T _
  E := omEAtEveryPrime T f
  act := conjSubgroupActionAtEveryPrime T f
  faith := conjSubgroupAction_injective₆_atEveryPrime T f
  semi := conjSubgroupAction_algebraMap_atEveryPrime T f
  cont := conjSubgroupAction_locally_fixed_atEveryPrime T f
  img := conjSubgroup_open_image_atEveryPrime T f
  D_closed := isClosed_inl_mem_conjSubgroup₃_atEveryPrime T f
  fixX := conjSubgroupAction_fixes_ratFunc_atEveryPrime T f
  fin := conjSubgroupAction_fixed_mem_span_atEveryPrime T f

end

end AbsoluteGrothendieck.CrossedProductTowers.OM
