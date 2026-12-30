import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Action

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} (T : Pre0 A) (f : ArithSemidirectProduct₂ A)

theorem action_left_eq_conj_left (e : ArithSemidirectProduct₂ A) :
    A.ρ1 f.right e.left = f.left⁻¹ * (f * e * f⁻¹).left * A.ρ1 (f * e * f⁻¹).right f.left := by
  rw [semidirect_conj_left₃, kernelConj_apply, map_inv]
  group

theorem conjSubgroupAction_locally_fixed (z : T.KK) : ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
    IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : omE T f, (e : ArithSemidirectProduct₂ A).left ∈ N →
      (((e : ArithSemidirectProduct₂ A).right : A.G1) : padicAbsGaloisGroup p) ∈ U → conjSubgroupAction T f e z = z := by
  obtain ⟨N, U, hN, hU, hz⟩ := T.cont z
  let N1 : Subgroup X.F := N.comap (A.ρ1 f.right⁻¹).toMonoidHom
  have hN1 : IsOpen (N1 : Set X.F) := hN.preimage (continuous_arithAction_apply A _)
  let N' : Subgroup X.F := N1.comap (MulAut.conj f.left⁻¹).toMonoidHom
  have hN' : IsOpen (N' : Set X.F) :=
    hN1.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨W, hW, hW1⟩ := exists_open_subgroup_mul_action_inv_mem A f.left⁻¹ N1 hN1
  let U' : Subgroup (padicAbsGaloisGroup p) := U.comap (MulAut.conj (omS f)⁻¹).toMonoidHom ⊓ W
  have hU' : IsOpen (U' : Set (padicAbsGaloisGroup p)) :=
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW
  refine ⟨N', U', hN', hU', fun e' h1 h2 => ?_⟩
  rw [conjSubgroupAction_apply]
  have he : (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct₂ A) = f⁻¹ * e' * f := conjSubgroupEquiv_symm T f e'
  have he' : (e' : ArithSemidirectProduct₂ A) = f * ((conjSubgroupEquiv T f).symm e' : ArithSemidirectProduct₂ A) * f⁻¹ := by rw [he]; group
  refine hz _ ?_ ?_
  · have h3 := action_left_eq_conj_left f (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct₂ A)
    rw [← he'] at h3
    have h4 : A.ρ1 f.right (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct₂ A).left ∈ N1 := by
      rw [h3]
      have h5 : f.left⁻¹ * (e' : ArithSemidirectProduct₂ A).left * f.left⁻¹⁻¹ ∈ N1 := h1
      have h6 := hW1 (e' : ArithSemidirectProduct₂ A).right h2.2
      rw [inv_inv] at h5 h6
      have h7 := N1.mul_mem h5 h6
      convert h7 using 1
      group
    have h8 : A.ρ1 f.right⁻¹ (A.ρ1 f.right (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct₂ A).left) ∈ N := h4
    rwa [arithAction_inv_apply] at h8
  · have h9 := galoisPart_inv_conj₂ f (e' : ArithSemidirectProduct₂ A)
    rw [← he] at h9
    show omS (((conjSubgroupEquiv T f).symm e' : T.E) : ArithSemidirectProduct₂ A) ∈ U
    rw [h9]
    have h10 : (omS f)⁻¹ * omS (e' : ArithSemidirectProduct₂ A) * (omS f)⁻¹⁻¹ ∈ U := h2.1
    rwa [inv_inv] at h10

theorem conjSubgroup_open_image (N' : Subgroup X.F) (hN' : IsOpen (N' : Set X.F)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ τ ∈ U, ∃ e : omE T f, (e : ArithSemidirectProduct₂ A).left ∈ N' ∧ (((e : ArithSemidirectProduct₂ A).right : A.G1) : padicAbsGaloisGroup p) = τ := by
  let N : Subgroup X.F := N'.comap (omK A f).toMonoidHom
  have hN : IsOpen (N : Set X.F) := hN'.preimage (continuous_kernelConj₂ A f)
  obtain ⟨U, hU, hU1⟩ := T.img N hN
  obtain ⟨W, hW, hW1⟩ := exists_open_subgroup_mul_action_inv_mem A f.left N' hN'
  refine ⟨U.comap (MulAut.conj (omS f)⁻¹).toMonoidHom ⊓ W,
    (hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW, fun τ hτ => ?_⟩
  obtain ⟨e, he1, he2⟩ := hU1 _ hτ.1
  have he3 : omS (f * (e : ArithSemidirectProduct₂ A) * f⁻¹) = τ := by
    rw [galoisPart_conj₂]
    have : omS (e : ArithSemidirectProduct₂ A) = (omS f)⁻¹ * τ * (omS f)⁻¹⁻¹ := he2
    rw [this]; group
  refine ⟨conjSubgroupEquiv T f e, ?_, ?_⟩
  · rw [conjSubgroupEquiv_apply, semidirect_conj_left₃]
    refine N'.mul_mem he1 (hW1 _ ?_)
    have : omS (f * (e : ArithSemidirectProduct₂ A) * f⁻¹) ∈ W := he3 ▸ hτ.2
    exact this
  · rw [conjSubgroupEquiv_apply]; exact he3

theorem mem_span_twistedConstantsField₆ (τ : padicAbsGaloisGroup p) (B : Finset T.KK) (z : T.KK)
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

theorem conjSubgroupAction_fixed_mem_span : ∃ B : Finset (TwistedConstantsField T (omS f)⁻¹), ∀ z : TwistedConstantsField T (omS f)⁻¹,
    (∀ e : omE T f, (e : ArithSemidirectProduct₂ A).right = 1 → conjSubgroupAction T f e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (TwistedConstantsField T (omS f)⁻¹)) := by
  obtain ⟨B, hB⟩ := T.fin
  refine ⟨B, fun z hz => ?_⟩
  have h1 := hB z fun e he => by
    have h := hz (conjSubgroupEquiv T f e) (by rw [conjSubgroupEquiv_apply]; simp [he])
    exact (conjSubgroupAction_iso T f e z).symm.trans h
  exact mem_span_twistedConstantsField₆ T _ B z h1

def conjBarePretower : Pre0 A where
  KK := TwistedConstantsField T (omS f)⁻¹
  iF := inferInstance
  iR := twistedField_algebra_ratFunc T _
  iK := omAlgQ T _
  iT := twistedField_isScalarTower T _
  E := omE T f
  act := conjSubgroupAction T f
  faith := conjSubgroupAction_injective₆ T f
  semi := conjSubgroupAction_algebraMap T f
  cont := conjSubgroupAction_locally_fixed T f
  img := conjSubgroup_open_image T f
  D_closed := isClosed_inl_mem_conjSubgroup₃ T f
  fixX := conjSubgroupAction_fixes_ratFunc T f
  fin := conjSubgroupAction_fixed_mem_span T f

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
