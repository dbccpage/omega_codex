import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
open AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : Ctx p} {A : Arith X} {A' : Arith X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}
  (h : towerTransportData A A' σ φ)

theorem exists_open_fixing_transportAction (T : Pre0 A) (z : T.KK) : ∃ (N : Subgroup X'.F) (U : Subgroup (padicAbsGaloisGroup p)),
    IsOpen (N : Set X'.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : partnerSubgroup h T, (e : ArithSemidirectProduct₂ A').left ∈ N →
      (((e : ArithSemidirectProduct₂ A').right : A'.G1) : padicAbsGaloisGroup p) ∈ U → transportAction h T e z = z := by
  obtain ⟨N, U, hN, hU, hz⟩ := T.cont z
  obtain ⟨W, hW, hW1⟩ := h.l2 N hN
  refine ⟨N.comap φ.symm.toMonoidHom, W ⊓ U.comap (MulAut.conj σ⁻¹).toMonoidHom, hN.preimage h.c2,
    hW.inter (isOpen_comap_conj₂ _ hU), fun e' h1 h2 => ?_⟩
  obtain ⟨e, k1, k2⟩ := hW1 e' h2.1
  have k3 := partnerHom_eq h T (rel_of_rel_symm k1)
  rw [transportAction_apply]
  refine hz _ ?_ ?_
  · have k4 : φ.symm (e' : ArithSemidirectProduct₂ A').left ∈ N := h1
    rw [k3]
    simpa using N.mul_mem k4 k2
  · rw [k3, k1.1]; exact h2.2

theorem exists_open_subset_image_partnerSubgroup (T : Pre0 A) (N : Subgroup X'.F) (hN : IsOpen (N : Set X'.F)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ τ ∈ U, ∃ e : partnerSubgroup h T, (e : ArithSemidirectProduct₂ A').left ∈ N ∧ (((e : ArithSemidirectProduct₂ A').right : A'.G1) : padicAbsGaloisGroup p) = τ := by
  obtain ⟨U, hU, hU1⟩ := T.img (N.comap φ.toMonoidHom) (hN.preimage h.c1)
  obtain ⟨W, hW, hW1⟩ := h.l1 N hN
  refine ⟨(U ⊓ W).comap (MulAut.conj σ⁻¹).toMonoidHom, isOpen_comap_conj₂ _ (hU.inter hW), fun τ hτ => ?_⟩
  have ht : σ⁻¹ * τ * σ⁻¹⁻¹ ∈ U ⊓ W := hτ
  obtain ⟨e, k1, k2⟩ := hU1 _ ht.1
  obtain ⟨e', k3, k4⟩ := hW1 e (by show (((e : ArithSemidirectProduct₂ A).right : A.G1) : padicAbsGaloisGroup p) ∈ W; rw [k2]; exact ht.2)
  refine ⟨⟨e', e, e.2, k3⟩, ?_, ?_⟩
  · have k5 : φ (e : ArithSemidirectProduct₂ A).left ∈ N := k1
    simpa using N.mul_mem k5 k4
  · show ((e'.right : A'.G1) : padicAbsGaloisGroup p) = τ
    rw [k3.1, k2]; group

def transportBarePretower (T : Pre0 A) : Pre0 A' where
  KK := TwistedConstantsField T σ⁻¹
  iF := inferInstance
  iR := twistedField_algebra_ratFunc T _
  iK := omAlgQ T _
  iT := twistedField_isScalarTower T _
  E := partnerSubgroup h T
  act := transportAction h T
  faith := T.faith.comp (partnerHom_inj h T)
  semi := transportAction_algebraMap_semilinear h T
  cont := exists_open_fixing_transportAction h T
  img := exists_open_subset_image_partnerSubgroup h T
  D_closed := isClosed_transport_geometricGroup h T
  fixX := transportAction_algebraMap_ratFunc₂ h T
  fin := exists_finset_span_fixed_transportAction h T

def placeToTwisted (T : Pre0 A) (σ : padicAbsGaloisGroup p) (O : Place (Qb p) T.KK) : Place (Qb p) (TwistedConstantsField T σ⁻¹) :=
  ⟨O.1, fun _ => O.2.1 _, O.2.2⟩

def placeOfTwisted (T : Pre0 A) (σ : padicAbsGaloisGroup p) (O : Place (Qb p) (TwistedConstantsField T σ⁻¹)) : Place (Qb p) T.KK :=
  ⟨O.1, fun c => by
    have k := O.2.1 (σ c)
    rw [show algebraMap (Qb p) (TwistedConstantsField T σ⁻¹) (σ c) = (algebraMap (Qb p) T.KK (σ⁻¹ (σ c)) : T.KK) from rfl,
      ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at k
    exact k, O.2.2⟩

variable (T : Pre A)

theorem exists_finite_ramified_places_transportAction : ∃ S : Finset (Place (Qb p) (TwistedConstantsField T.toPre0 σ⁻¹)),
    ∀ (O : Place (Qb p) (TwistedConstantsField T.toPre0 σ⁻¹)) (e : partnerSubgroup h T.toPre0), (e : ArithSemidirectProduct₂ A').right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ transportAction h T.toPre0 e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : partnerSubgroup h T.toPre0,
      (d : ArithSemidirectProduct₂ A').right = 1 ∧ ∀ z, z ∈ O0.1 ↔ transportAction h T.toPre0 d z ∈ O.1 := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S.image (placeToTwisted T.toPre0 σ), fun O e he1 he2 he3 => ?_⟩
  have k1 : (partnerHom h T.toPre0 e : ArithSemidirectProduct₂ A).right = 1 := by rw [partnerHom_inl h _ e he1]; rfl
  have k2 : partnerHom h T.toPre0 e ≠ 1 := fun k => he2 (partnerHom_inj h _ (k.trans (map_one _).symm))
  obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS (placeOfTwisted T.toPre0 σ O) _ k1 k2 he3
  obtain ⟨d', k3, k4⟩ := exists_partnerHom_eq_of_right_eq_one₂ h T.toPre0 d hd1
  subst k4
  exact ⟨placeToTwisted T.toPre0 σ O0, Finset.mem_image_of_mem _ hO0, d', k3, hd2⟩

theorem exists_cusp_place_transportAction (hK : PreservesCuspClasses X.x X'.x φ) (O : Place (Qb p) (TwistedConstantsField T.toPre0 σ⁻¹)) : ∃ (c : Fin X'.n) (t : X'.F),
    ∀ e : partnerSubgroup h T.toPre0, (e : ArithSemidirectProduct₂ A').right = 1 → (∀ z, z ∈ O.1 ↔ transportAction h T.toPre0 e z ∈ O.1) →
      (e : ArithSemidirectProduct₂ A').left ∈ Cyc (t * X'.x c * t⁻¹) := by
  obtain ⟨c, t, ht⟩ := T.cusp (placeOfTwisted T.toPre0 σ O)
  obtain ⟨c', t', hc⟩ := hK.1 c
  refine ⟨c', φ t * t', fun e he hst => ?_⟩
  have k0 := partnerHom_inl h _ e he
  have k2 := ht _ (by rw [k0]; rfl) hst
  rw [k0, SemidirectProduct.left_inl, CP.mem_cyc_conj_iff_conj_mem_cyc, hc, CP.mem_cyc_conj_iff_conj_mem_cyc, map_mul, map_mul, map_inv,
    MulEquiv.apply_symm_apply] at k2
  rw [CP.mem_cyc_conj_iff_conj_mem_cyc]
  convert k2 using 1
  group

def transportPretower (hK : PreservesCuspClasses X.x X'.x φ) : Pre A' where
  toPre0 := transportBarePretower h T.toPre0
  ram := exists_finite_ramified_places_transportAction h T
  cusp := exists_cusp_place_transportAction h T hK

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
