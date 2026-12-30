import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerTransport.LocalCorrespondence

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
open AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X X' : Ctx p} {A : Arith X} {A' : Arith X'} {σ : padicAbsGaloisGroup p} {φ : X.F ≃* X'.F}
  (h : towerTransportData A A' σ φ) (T : Pre0 A)

def partnerSubgroup (_h : towerTransportData A A' σ φ) (T : Pre0 A) : Subgroup (ArithSemidirectProduct₂ A') where
  carrier := {e' | ∃ e ∈ T.E, Rel σ φ e e'}
  one_mem' := ⟨1, T.E.one_mem, towerTransport_rel_one⟩
  mul_mem' := fun ⟨e, he, h1⟩ ⟨f, hf, h2⟩ => ⟨e * f, T.E.mul_mem he hf, rel_mul_mul h1 h2⟩
  inv_mem' := fun ⟨e, he, h1⟩ => ⟨e⁻¹, T.E.inv_mem he, rel_inv_inv h1⟩

def partnerChoice (e' : partnerSubgroup h T) : T.E :=
  ⟨Exists.choose (p := fun e => e ∈ T.E ∧ Rel σ φ e (e' : ArithSemidirectProduct₂ A')) e'.2,
    (Exists.choose_spec (p := fun e => e ∈ T.E ∧ Rel σ φ e (e' : ArithSemidirectProduct₂ A')) e'.2).1⟩

theorem partnerChoice_rel (e' : partnerSubgroup h T) : Rel σ φ (partnerChoice h T e' : ArithSemidirectProduct₂ A) (e' : ArithSemidirectProduct₂ A') :=
  (Exists.choose_spec (p := fun e => e ∈ T.E ∧ Rel σ φ e (e' : ArithSemidirectProduct₂ A')) e'.2).2

def partnerHom : partnerSubgroup h T →* T.E := MonoidHom.mk' (partnerChoice h T) fun a b =>
  Subtype.ext (rel_left_unique_of_towerTransportData h (partnerChoice_rel h T (a * b)) (rel_mul_mul (partnerChoice_rel h T a) (partnerChoice_rel h T b)))

theorem partnerHom_rel (e' : partnerSubgroup h T) : Rel σ φ (partnerHom h T e' : ArithSemidirectProduct₂ A) (e' : ArithSemidirectProduct₂ A') := partnerChoice_rel h T e'

theorem partnerHom_eq {e : ArithSemidirectProduct₂ A} {e' : partnerSubgroup h T} (he : Rel σ φ e (e' : ArithSemidirectProduct₂ A')) : (partnerHom h T e' : ArithSemidirectProduct₂ A) = e :=
  rel_left_unique_of_towerTransportData h (partnerHom_rel h T e') he

theorem partnerHom_inj : Function.Injective (partnerHom h T) := fun a b hab =>
  Subtype.ext (rel_right_unique_of_center_trivial h.z2 (partnerHom_rel h T a) (hab ▸ partnerHom_rel h T b))

theorem rel_inl_symm (d : X'.F) :
    Rel (A := A) (A' := A') σ φ (SemidirectProduct.inl (φ.symm d)) (SemidirectProduct.inl d) := by
  have k := rel_inl₂ (A := A) (A' := A') (σ := σ) (φ := φ) (φ.symm d)
  rwa [MulEquiv.apply_symm_apply] at k

theorem eq_inl_left_of_right_eq_one₂ {e : ArithSemidirectProduct₂ A} (he : e.right = 1) : e = SemidirectProduct.inl e.left :=
  SemidirectProduct.ext rfl he

theorem partnerHom_inl (e' : partnerSubgroup h T) (he : (e' : ArithSemidirectProduct₂ A').right = 1) :
    (partnerHom h T e' : ArithSemidirectProduct₂ A) = SemidirectProduct.inl (φ.symm (e' : ArithSemidirectProduct₂ A').left) :=
  partnerHom_eq h T (by
    have k := rel_inl_symm (A := A) (A' := A') (σ := σ) (φ := φ) (e' : ArithSemidirectProduct₂ A').left
    rwa [← eq_inl_left_of_right_eq_one₂ he] at k)

theorem inl_mem_partnerSubgroup_iff₂ (d : X'.F) :
    SemidirectProduct.inl d ∈ partnerSubgroup h T ↔ SemidirectProduct.inl (φ.symm d) ∈ T.E :=
  ⟨fun ⟨_, he, h1⟩ => rel_left_unique_of_towerTransportData h h1 (rel_inl_symm d) ▸ he, fun hd => ⟨_, hd, rel_inl_symm d⟩⟩

theorem exists_partnerHom_eq_of_right_eq_one₂ (e : T.E) (he : (e : ArithSemidirectProduct₂ A).right = 1) :
    ∃ e' : partnerSubgroup h T, (e' : ArithSemidirectProduct₂ A').right = 1 ∧ partnerHom h T e' = e := by
  have k := rel_inl₂ (A := A) (A' := A') (σ := σ) (φ := φ) (e : ArithSemidirectProduct₂ A).left
  rw [← eq_inl_left_of_right_eq_one₂ he] at k
  exact ⟨⟨_, e, e.2, k⟩, rfl, Subtype.ext (partnerHom_eq h T k)⟩

def transportAction : partnerSubgroup h T →* RingAut (TwistedConstantsField T σ⁻¹) := T.act.comp (partnerHom h T)

theorem transportAction_apply (e' : partnerSubgroup h T) (z : T.KK) : transportAction h T e' z = T.act (partnerHom h T e') z := rfl

theorem transportAction_algebraMap_semilinear (e' : partnerSubgroup h T) (s : Qb p) :
    transportAction h T e' (algebraMap (Qb p) (TwistedConstantsField T σ⁻¹) s) =
      algebraMap (Qb p) (TwistedConstantsField T σ⁻¹) ((((e' : ArithSemidirectProduct₂ A').right : A'.G1) : padicAbsGaloisGroup p) s) := by
  rw [twistedConstantsField_algebraMap, twistedConstantsField_algebraMap, transportAction_apply, T.semi, (partnerHom_rel h T e').1]
  congr 1
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
  congr 1
  group

theorem transportAction_algebraMap_ratFunc₂ (e' : partnerSubgroup h T) (he : (e' : ArithSemidirectProduct₂ A').right = 1) (r : RatFunc (Qb p)) :
    transportAction h T e' (algebraMap (RatFunc (Qb p)) (TwistedConstantsField T σ⁻¹) r) =
      algebraMap (RatFunc (Qb p)) (TwistedConstantsField T σ⁻¹) r := by
  rw [twistedConstantsField_algebraMap_ratFunc, transportAction_apply]
  refine T.fixX _ ?_ _
  rw [partnerHom_inl h T e' he]; rfl

theorem isClosed_transport_geometricGroup : IsClosed {d : X'.F | SemidirectProduct.inl d ∈ partnerSubgroup h T} := by
  have k : {d : X'.F | SemidirectProduct.inl d ∈ partnerSubgroup h T} =
      φ.symm ⁻¹' {d : X.F | SemidirectProduct.inl d ∈ T.E} := Set.ext fun d => inl_mem_partnerSubgroup_iff₂ h T d
  rw [k]
  exact T.D_closed.preimage h.c2

theorem exists_finset_span_fixed_transportAction : ∃ B : Finset (TwistedConstantsField T σ⁻¹), ∀ z : TwistedConstantsField T σ⁻¹,
    (∀ e : partnerSubgroup h T, (e : ArithSemidirectProduct₂ A').right = 1 → transportAction h T e z = z) →
    z ∈ Submodule.span (RatFunc (Qb p)) (B : Set (TwistedConstantsField T σ⁻¹)) := by
  obtain ⟨B, hB⟩ := T.fin
  refine ⟨B, fun z hz => ?_⟩
  have h1 := hB z fun e he => by
    obtain ⟨e', k1, k2⟩ := exists_partnerHom_eq_of_right_eq_one₂ h T e he
    rw [← k2]
    exact hz e' k1
  exact mem_span_twistedConstantsField₆ T _ B z h1

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.Tr
