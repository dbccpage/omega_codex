import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.Action
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.ConjugateTower.Finiteness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.GroupCorrespondence

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
open AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}
  (h : towerTransportDataAtEveryPrime A A' σ φ) (T : Pre0AtEveryPrime A)

def partnerSubgroupAtEveryPrime (_h : towerTransportDataAtEveryPrime A A' σ φ) (T : Pre0AtEveryPrime A) : Subgroup (ArithSemidirectProduct₂AtEveryPrime A') where
  carrier := {e' | ∃ e ∈ T.E, RelAtEveryPrime σ φ e e'}
  one_mem' := ⟨1, T.E.one_mem, towerTransport_rel_one_atEveryPrime⟩
  mul_mem' := fun ⟨e, he, h1⟩ ⟨f, hf, h2⟩ => ⟨e * f, T.E.mul_mem he hf, rel_mul_mul_atEveryPrime h1 h2⟩
  inv_mem' := fun ⟨e, he, h1⟩ => ⟨e⁻¹, T.E.inv_mem he, rel_inv_inv_atEveryPrime h1⟩

def partnerChoiceAtEveryPrime (e' : partnerSubgroupAtEveryPrime h T) : T.E :=
  ⟨Exists.choose (p := fun e => e ∈ T.E ∧ RelAtEveryPrime σ φ e (e' : ArithSemidirectProduct₂AtEveryPrime A')) e'.2,
    (Exists.choose_spec (p := fun e => e ∈ T.E ∧ RelAtEveryPrime σ φ e (e' : ArithSemidirectProduct₂AtEveryPrime A')) e'.2).1⟩

theorem partnerChoice_rel_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) : RelAtEveryPrime σ φ (partnerChoiceAtEveryPrime h T e' : ArithSemidirectProduct₂AtEveryPrime A) (e' : ArithSemidirectProduct₂AtEveryPrime A') :=
  (Exists.choose_spec (p := fun e => e ∈ T.E ∧ RelAtEveryPrime σ φ e (e' : ArithSemidirectProduct₂AtEveryPrime A')) e'.2).2

def partnerHomAtEveryPrime : partnerSubgroupAtEveryPrime h T →* T.E := MonoidHom.mk' (partnerChoiceAtEveryPrime h T) fun a b =>
  Subtype.ext (rel_left_unique_of_towerTransportData_atEveryPrime h (partnerChoice_rel_atEveryPrime h T (a * b)) (rel_mul_mul_atEveryPrime (partnerChoice_rel_atEveryPrime h T a) (partnerChoice_rel_atEveryPrime h T b)))

theorem partnerHom_rel_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) : RelAtEveryPrime σ φ (partnerHomAtEveryPrime h T e' : ArithSemidirectProduct₂AtEveryPrime A) (e' : ArithSemidirectProduct₂AtEveryPrime A') := partnerChoice_rel_atEveryPrime h T e'

theorem partnerHom_eq_atEveryPrime {e : ArithSemidirectProduct₂AtEveryPrime A} {e' : partnerSubgroupAtEveryPrime h T} (he : RelAtEveryPrime σ φ e (e' : ArithSemidirectProduct₂AtEveryPrime A')) : (partnerHomAtEveryPrime h T e' : ArithSemidirectProduct₂AtEveryPrime A) = e :=
  rel_left_unique_of_towerTransportData_atEveryPrime h (partnerHom_rel_atEveryPrime h T e') he

theorem partnerHom_inj_atEveryPrime : Function.Injective (partnerHomAtEveryPrime h T) := fun a b hab =>
  Subtype.ext (rel_right_unique_of_center_trivial_atEveryPrime h.z2 (partnerHom_rel_atEveryPrime h T a) (hab ▸ partnerHom_rel_atEveryPrime h T b))

theorem rel_inl_symm_atEveryPrime (d : X'.F) :
    RelAtEveryPrime (A := A) (A' := A') σ φ (SemidirectProduct.inl (φ.symm d)) (SemidirectProduct.inl d) := by
  have k := rel_inl₂_atEveryPrime (A := A) (A' := A') (σ := σ) (φ := φ) (φ.symm d)
  rwa [MulEquiv.apply_symm_apply] at k

theorem eq_inl_left_of_right_eq_one₂_atEveryPrime {e : ArithSemidirectProduct₂AtEveryPrime A} (he : e.right = 1) : e = SemidirectProduct.inl e.left :=
  SemidirectProduct.ext rfl he

theorem partnerHom_inl_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) (he : (e' : ArithSemidirectProduct₂AtEveryPrime A').right = 1) :
    (partnerHomAtEveryPrime h T e' : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl (φ.symm (e' : ArithSemidirectProduct₂AtEveryPrime A').left) :=
  partnerHom_eq_atEveryPrime h T (by
    have k := rel_inl_symm_atEveryPrime (A := A) (A' := A') (σ := σ) (φ := φ) (e' : ArithSemidirectProduct₂AtEveryPrime A').left
    rwa [← eq_inl_left_of_right_eq_one₂_atEveryPrime he] at k)

theorem inl_mem_partnerSubgroup_iff₂_atEveryPrime (d : X'.F) :
    SemidirectProduct.inl d ∈ partnerSubgroupAtEveryPrime h T ↔ SemidirectProduct.inl (φ.symm d) ∈ T.E :=
  ⟨fun ⟨_, he, h1⟩ => rel_left_unique_of_towerTransportData_atEveryPrime h h1 (rel_inl_symm_atEveryPrime d) ▸ he, fun hd => ⟨_, hd, rel_inl_symm_atEveryPrime d⟩⟩

theorem exists_partnerHom_eq_of_right_eq_one₂_atEveryPrime (e : T.E) (he : (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1) :
    ∃ e' : partnerSubgroupAtEveryPrime h T, (e' : ArithSemidirectProduct₂AtEveryPrime A').right = 1 ∧ partnerHomAtEveryPrime h T e' = e := by
  have k := rel_inl₂_atEveryPrime (A := A) (A' := A') (σ := σ) (φ := φ) (e : ArithSemidirectProduct₂AtEveryPrime A).left
  rw [← eq_inl_left_of_right_eq_one₂_atEveryPrime he] at k
  exact ⟨⟨_, e, e.2, k⟩, rfl, Subtype.ext (partnerHom_eq_atEveryPrime h T k)⟩

def transportActionAtEveryPrime : partnerSubgroupAtEveryPrime h T →* RingAut (TwistedConstantsFieldAtEveryPrime T σ⁻¹) := T.act.comp (partnerHomAtEveryPrime h T)

theorem transportAction_apply_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) (z : T.KK) : transportActionAtEveryPrime h T e' z = T.act (partnerHomAtEveryPrime h T e') z := rfl

theorem transportAction_algebraMap_semilinear_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) (s : Qb p) :
    transportActionAtEveryPrime h T e' (algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) s) =
      algebraMap (Qb p) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) ((((e' : ArithSemidirectProduct₂AtEveryPrime A').right : A'.G1) : padicAbsGaloisGroup p) s) := by
  rw [twistedConstantsField_algebraMap_atEveryPrime, twistedConstantsField_algebraMap_atEveryPrime, transportAction_apply_atEveryPrime, T.semi, (partnerHom_rel_atEveryPrime h T e').1]
  congr 1
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
  congr 1
  group

theorem transportAction_algebraMap_ratFunc₂_atEveryPrime (e' : partnerSubgroupAtEveryPrime h T) (he : (e' : ArithSemidirectProduct₂AtEveryPrime A').right = 1) (r : RatFunc (Qb p)) :
    transportActionAtEveryPrime h T e' (algebraMap (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) r) =
      algebraMap (RatFunc (Qb p)) (TwistedConstantsFieldAtEveryPrime T σ⁻¹) r := by
  rw [twistedConstantsField_algebraMap_ratFunc_atEveryPrime, transportAction_apply_atEveryPrime]
  refine T.fixX _ ?_ _
  rw [partnerHom_inl_atEveryPrime h T e' he]; rfl

theorem isClosed_transport_geometricGroup_atEveryPrime : IsClosed {d : X'.F | SemidirectProduct.inl d ∈ partnerSubgroupAtEveryPrime h T} := by
  have k : {d : X'.F | SemidirectProduct.inl d ∈ partnerSubgroupAtEveryPrime h T} =
      φ.symm ⁻¹' {d : X.F | SemidirectProduct.inl d ∈ T.E} := Set.ext fun d => inl_mem_partnerSubgroup_iff₂_atEveryPrime h T d
  rw [k]
  exact T.D_closed.preimage h.c2

theorem exists_finset_span_fixed_transportAction_atEveryPrime : ∃ B : Finset (TwistedConstantsFieldAtEveryPrime T σ⁻¹), ∀ z : TwistedConstantsFieldAtEveryPrime T σ⁻¹,
    (∀ e : partnerSubgroupAtEveryPrime h T, (e : ArithSemidirectProduct₂AtEveryPrime A').right = 1 → transportActionAtEveryPrime h T e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (TwistedConstantsFieldAtEveryPrime T σ⁻¹)) := by
  obtain ⟨B, hB⟩ := T.fin
  refine ⟨B, fun z hz => ?_⟩
  have h1 := hB z fun e he => by
    obtain ⟨e', k1, k2⟩ := exists_partnerHom_eq_of_right_eq_one₂_atEveryPrime h T e he
    rw [← k2]
    exact hz e' k1
  exact mem_span_twistedConstantsField₆_atEveryPrime T _ B z h1

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
