import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.TransportedTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.Action

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
open AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}
  (h : towerTransportDataAtEveryPrime A A' σ φ)

theorem exists_open_fixing_transportAction_atEveryPrime (T : Pre0AtEveryPrime A) (z : T.KK) : ∃ (N : Subgroup X'.F) (U : Subgroup (padicAbsGaloisGroup p)),
    IsOpen (N : Set X'.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : partnerSubgroupAtEveryPrime h T, (e : ArithSemidirectProduct₂AtEveryPrime A').left ∈ N →
      (((e : ArithSemidirectProduct₂AtEveryPrime A').right : A'.G1) : padicAbsGaloisGroup p) ∈ U → transportActionAtEveryPrime h T e z = z := by
  obtain ⟨N, U, hN, hU, hz⟩ := T.cont z
  obtain ⟨W, hW, hW1⟩ := h.l2 N hN
  refine ⟨N.comap φ.symm.toMonoidHom, W ⊓ U.comap (MulAut.conj σ⁻¹).toMonoidHom, hN.preimage h.c2,
    hW.inter (isOpen_comap_conj₂ _ hU), fun e' h1 h2 => ?_⟩
  obtain ⟨e, k1, k2⟩ := hW1 e' h2.1
  have k3 := partnerHom_eq_atEveryPrime h T (rel_of_rel_symm_atEveryPrime k1)
  rw [transportAction_apply_atEveryPrime]
  refine hz _ ?_ ?_
  · have k4 : φ.symm (e' : ArithSemidirectProduct₂AtEveryPrime A').left ∈ N := h1
    rw [k3]
    simpa using N.mul_mem k4 k2
  · rw [k3, k1.1]; exact h2.2

theorem exists_open_subset_image_partnerSubgroup_atEveryPrime (T : Pre0AtEveryPrime A) (N : Subgroup X'.F) (hN : IsOpen (N : Set X'.F)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ τ ∈ U, ∃ e : partnerSubgroupAtEveryPrime h T, (e : ArithSemidirectProduct₂AtEveryPrime A').left ∈ N ∧ (((e : ArithSemidirectProduct₂AtEveryPrime A').right : A'.G1) : padicAbsGaloisGroup p) = τ := by
  obtain ⟨U, hU, hU1⟩ := T.img (N.comap φ.toMonoidHom) (hN.preimage h.c1)
  obtain ⟨W, hW, hW1⟩ := h.l1 N hN
  refine ⟨(U ⊓ W).comap (MulAut.conj σ⁻¹).toMonoidHom, isOpen_comap_conj₂ _ (hU.inter hW), fun τ hτ => ?_⟩
  have ht : σ⁻¹ * τ * σ⁻¹⁻¹ ∈ U ⊓ W := hτ
  obtain ⟨e, k1, k2⟩ := hU1 _ ht.1
  obtain ⟨e', k3, k4⟩ := hW1 e (by show (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ∈ W; rw [k2]; exact ht.2)
  refine ⟨⟨e', e, e.2, k3⟩, ?_, ?_⟩
  · have k5 : φ (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ N := k1
    simpa using N.mul_mem k5 k4
  · show ((e'.right : A'.G1) : padicAbsGaloisGroup p) = τ
    rw [k3.1, k2]; group

def transportBarePretowerAtEveryPrime (T : Pre0AtEveryPrime A) : Pre0AtEveryPrime A' where
  KK := TwistedConstantsFieldAtEveryPrime T σ⁻¹
  iF := inferInstance
  iR := twistedField_algebra_ratFunc_atEveryPrime T _
  iK := omAlgQAtEveryPrime T _
  iT := twistedField_isScalarTower_atEveryPrime T _
  E := partnerSubgroupAtEveryPrime h T
  act := transportActionAtEveryPrime h T
  faith := T.faith.comp (partnerHom_inj_atEveryPrime h T)
  semi := transportAction_algebraMap_semilinear_atEveryPrime h T
  cont := exists_open_fixing_transportAction_atEveryPrime h T
  img := exists_open_subset_image_partnerSubgroup_atEveryPrime h T
  D_closed := isClosed_transport_geometricGroup_atEveryPrime h T
  fixX := transportAction_algebraMap_ratFunc₂_atEveryPrime h T
  fin := exists_finset_span_fixed_transportAction_atEveryPrime h T

def placeToTwistedAtEveryPrime (T : Pre0AtEveryPrime A) (σ : padicAbsGaloisGroup p) (O : Place (Qb p) T.KK) : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) :=
  ⟨O.1, fun _ => O.2.1 _, O.2.2⟩

def placeOfTwistedAtEveryPrime (T : Pre0AtEveryPrime A) (σ : padicAbsGaloisGroup p) (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T σ⁻¹)) : Place (Qb p) T.KK :=
  ⟨O.1, fun c => by
    have k := O.2.1 (σ c)
    rw [show algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) (σ c) = (algebraMap (Qb p) T.KK (σ⁻¹ (σ c)) : T.KK) from rfl,
      ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at k
    exact k, O.2.2⟩
variable (T : PreAtEveryPrime A)

theorem exists_finite_ramified_places_transportAction_atEveryPrime : ∃ S : Finset (Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime σ⁻¹)),
    ∀ (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime σ⁻¹)) (e : partnerSubgroupAtEveryPrime h T.toPre0AtEveryPrime), (e : ArithSemidirectProduct₂AtEveryPrime A').right = 1 → e ≠ 1 →
    (∀ z, z ∈ O.1 ↔ transportActionAtEveryPrime h T.toPre0AtEveryPrime e z ∈ O.1) → ∃ O0 ∈ S, ∃ d : partnerSubgroupAtEveryPrime h T.toPre0AtEveryPrime,
      (d : ArithSemidirectProduct₂AtEveryPrime A').right = 1 ∧ ∀ z, z ∈ O0.1 ↔ transportActionAtEveryPrime h T.toPre0AtEveryPrime d z ∈ O.1 := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨S.image (placeToTwistedAtEveryPrime T.toPre0AtEveryPrime σ), fun O e he1 he2 he3 => ?_⟩
  have k1 : (partnerHomAtEveryPrime h T.toPre0AtEveryPrime e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 := by rw [partnerHom_inl_atEveryPrime h _ e he1]; rfl
  have k2 : partnerHomAtEveryPrime h T.toPre0AtEveryPrime e ≠ 1 := fun k => he2 (partnerHom_inj_atEveryPrime h _ (k.trans (map_one _).symm))
  obtain ⟨O0, hO0, d, hd1, hd2⟩ := hS (placeOfTwistedAtEveryPrime T.toPre0AtEveryPrime σ O) _ k1 k2 he3
  obtain ⟨d', k3, k4⟩ := exists_partnerHom_eq_of_right_eq_one₂_atEveryPrime h T.toPre0AtEveryPrime d hd1
  subst k4
  exact ⟨placeToTwistedAtEveryPrime T.toPre0AtEveryPrime σ O0, Finset.mem_image_of_mem _ hO0, d', k3, hd2⟩

theorem exists_cusp_place_transportAction_atEveryPrime (hK : PreservesCuspClasses X.x X'.x φ) (O : Place (Qb p) (TwistedConstantsFieldAtEveryPrime T.toPre0AtEveryPrime σ⁻¹)) : ∃ (c : Fin X'.n) (t : X'.F),
    ∀ e : partnerSubgroupAtEveryPrime h T.toPre0AtEveryPrime, (e : ArithSemidirectProduct₂AtEveryPrime A').right = 1 → (∀ z, z ∈ O.1 ↔ transportActionAtEveryPrime h T.toPre0AtEveryPrime e z ∈ O.1) →
      (e : ArithSemidirectProduct₂AtEveryPrime A').left ∈ Cyc (t * X'.x c * t⁻¹) := by
  obtain ⟨c, t, ht⟩ := T.cusp (placeOfTwistedAtEveryPrime T.toPre0AtEveryPrime σ O)
  obtain ⟨c', t', hc⟩ := hK.1 c
  refine ⟨c', φ t * t', fun e he hst => ?_⟩
  have k0 := partnerHom_inl_atEveryPrime h _ e he
  have k2 := ht _ (by rw [k0]; rfl) hst
  rw [k0, SemidirectProduct.left_inl, CP.mem_cyc_conj_iff_conj_mem_cyc, hc, CP.mem_cyc_conj_iff_conj_mem_cyc, map_mul, map_mul, map_inv,
    MulEquiv.apply_symm_apply] at k2
  rw [CP.mem_cyc_conj_iff_conj_mem_cyc]
  convert k2 using 1
  group

def transportPretowerAtEveryPrime (hK : PreservesCuspClasses X.x X'.x φ) : PreAtEveryPrime A' where
  toPre0AtEveryPrime := transportBarePretowerAtEveryPrime h T.toPre0AtEveryPrime
  ram := exists_finite_ramified_places_transportAction_atEveryPrime h T
  cusp := exists_cusp_place_transportAction_atEveryPrime h T hK

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
