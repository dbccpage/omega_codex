import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.InertiaLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.ArithmeticFormsBasic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.FaithfulAction

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussFieldAbelConverse AbsoluteGrothendieck.GaussFieldAbelConverse.Ch AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

def inertSubgroup (K : Subfield CC) : Subgroup (isometricAutFixing K) where
  carrier := {σ | Inert σ.1}
  one_mem' := by
    intro w _
    show ‖w - w‖ < 1
    simp
  mul_mem' := by
    intro σ τ hσ hτ w hw
    have h1 := hσ (τ.1 w) (by rw [isometricAutFixing_norm]; exact hw)
    have h2 := hτ w hw
    have e : (σ * τ).1 w - w = (σ.1 (τ.1 w) - τ.1 w) + (τ.1 w - w) := by
      rw [isometricAutFixing_mul_apply]; ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)
  inv_mem' := by
    intro σ hσ w hw
    have h1 := hσ w hw
    have e : σ.1 (σ⁻¹.1 w - w) = w - σ.1 w := by
      rw [map_sub, ← isometricAutFixing_mul_apply, mul_inv_cancel]; rfl
    rw [← isometricAutFixing_norm σ, e, norm_sub_rev]
    exact h1

theorem fixes_H0_of_isometric_lift {S : gaussFieldSetting p CC} (A : GaussFieldArithmeticForm S) (u : A.U) (σ : CC ≃+* CC)
    (hn : ∀ c, ‖σ c‖ = ‖c‖) (hio : ∀ z, σ (A.io z) = A.io ((u : padicInertiaSubgroup p) • z))
    (hy : ∀ j, σ (S.y j) = S.y j) : ∀ a ∈ A.H0, σ a = a := by
  intro a ha
  have hcl : IsClosed {b : CC | σ b = b} :=
    isClosed_eq (AddMonoidHomClass.isometry_of_norm σ hn).continuous continuous_id
  have hle : Subfield.closure (A.io '' fixSet A.U ∪ Set.range S.y) ≤
      (σ.toRingHom).eqLocusField (RingHom.id CC) := by
    rw [Subfield.closure_le]
    rintro c (⟨z, hz, rfl⟩ | ⟨j, rfl⟩)
    · show σ (A.io z) = A.io z
      rw [hio, hz u u.2]
    · exact hy j
  have hsub : (Subfield.closure (A.io '' fixSet A.U ∪ Set.range S.y) : Set CC) ⊆
      {b | σ b = b} := fun b hb => hle hb
  have h2 := closure_minimal hsub hcl
  rw [← A.H0_eq] at h2
  exact h2 ha

theorem exists_finiteIndex_inert_lift [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {S : gaussFieldSetting p CC}
    (A : GaussFieldArithmeticForm S) (res : isometricAutFixing A.H →* A.U) (hres : IsRes A res) :
    ∃ W : Subgroup A.U, W.FiniteIndex ∧ ∀ u ∈ W, ∃ σ : isometricAutFixing A.H, Inert σ.1 ∧ res σ = u := by
  classical
  choose σ hσn hσio hσy hσin using fun u : A.U => exists_inert_lift_fixing_variables A (u : padicInertiaSubgroup p)
  have hH0 : ∀ u a, a ∈ A.H0 → σ u a = a := fun u =>
    fixes_H0_of_isometric_lift A u (σ u) (hσn u) (hσio u) (hσy u)
  let s : A.U → isometricAutFixing A.H0 := fun u => ⟨σ u, hσn u, hH0 u⟩
  have hs : ∀ u, s u ∈ inertSubgroup A.H0 := fun u => hσin u
  obtain ⟨q, hq0, hqc, hqx⟩ := A.x_alg
  have hroot : ∀ u, σ u S.x ∈ q.roots := by
    intro u
    rw [Polynomial.mem_roots hq0]
    have hm : q.map (σ u).toRingHom = q := by
      ext n
      rw [Polynomial.coeff_map]
      exact hH0 u _ (hqc n)
    rw [Polynomial.IsRoot.def, ← hm, Polynomial.eval_map]
    show q.eval₂ (σ u).toRingHom ((σ u).toRingHom S.x) = 0
    rw [Polynomial.eval₂_at_apply, hqx, map_zero]
  let W : Subgroup A.U := (inertSubgroup A.H).map res
  have key : ∀ u v : A.U, σ u S.x = σ v S.x → v⁻¹ * u ∈ W := by
    intro u v huv
    let τ : isometricAutFixing A.H0 := (s v)⁻¹ * s u
    have hτin : τ ∈ inertSubgroup A.H0 := mul_mem (inv_mem (hs v)) (hs u)
    have hsym : ∀ b, (s v)⁻¹.1 b = (σ v).symm b := fun b => rfl
    have hvfix : ∀ a, σ v a = a → (σ v).symm a = a := fun a ha =>
      (RingEquiv.symm_apply_eq _).2 ha.symm
    have hτfix : ∀ a ∈ A.H, τ.1 a = a := by
      intro a ha
      rw [A.H_eq] at ha
      have hle : Subfield.closure ((A.H0 : Set CC) ∪ {S.x}) ≤
          (τ.1.toRingHom).eqLocusField (RingHom.id CC) := by
        rw [Subfield.closure_le]
        rintro c (hc | hc)
        · exact isometricAutFixing_fix τ hc
        · rw [Set.mem_singleton_iff] at hc
          subst hc
          show τ.1 S.x = S.x
          rw [isometricAutFixing_mul_apply, hsym]
          show (σ v).symm (σ u S.x) = S.x
          rw [huv, RingEquiv.symm_apply_apply]
      exact hle ha
    have hτ : τ.1 ∈ isometricAutFixing A.H := ⟨τ.2.1, hτfix⟩
    refine Subgroup.mem_map.mpr ⟨⟨τ.1, hτ⟩, hτin, ?_⟩
    apply Subtype.ext
    apply padicInertia_eq_of_smul_eq
    intro z
    apply A.io.injective
    rw [← hres ⟨τ.1, hτ⟩ z]
    show (σ v).symm (σ u (A.io z)) = _
    rw [hσio u, RingEquiv.symm_apply_eq, hσio v]
    congr 1
    simp only [re_smul_coe, Subgroup.coe_mul, Subgroup.coe_inv]
    calc _ = (((v : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * (((v : padicInertiaSubgroup p) : padicAbsGaloisGroup p)⁻¹ *
          ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p))) • z := by rw [mul_inv_cancel_left]
      _ = _ := mul_smul _ _ _
  let R : Finset CC := q.roots.toFinset
  let ψ : R → A.U ⧸ W := fun ξ =>
    if h : ∃ u : A.U, σ u S.x = ξ.1 then QuotientGroup.mk (Classical.choose h)
    else QuotientGroup.mk (1 : A.U)
  have hsurj : Function.Surjective ψ := by
    intro c
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
    refine ⟨⟨σ u S.x, Multiset.mem_toFinset.mpr (hroot u)⟩, ?_⟩
    have h : ∃ u' : A.U, σ u' S.x = σ u S.x := ⟨u, rfl⟩
    dsimp only [ψ]
    rw [dif_pos h]
    exact QuotientGroup.eq.mpr (key _ _ (Classical.choose_spec h).symm)
  haveI : Finite (A.U ⧸ W) := Finite.of_surjective ψ hsurj
  refine ⟨W, Subgroup.finiteIndex_of_finite_quotient, fun w hw => ?_⟩
  obtain ⟨σ', hσ', rfl⟩ := Subgroup.mem_map.mp hw
  exact ⟨σ', hσ', rfl⟩

end AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

end
