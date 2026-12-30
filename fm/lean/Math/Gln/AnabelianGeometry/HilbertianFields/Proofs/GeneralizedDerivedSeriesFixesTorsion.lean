import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open MulAction

namespace TorsionRepresentation₂
variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

theorem mem_torsionFixingSubgroup_iff_forall {m : ℕ} {g : G} : g ∈ torsionFixingSubgroup₃ G A m ↔ ∀ P : A, m • P = 0 → g • P = P := mem_fixingSubgroup_iff G

theorem nsmul_smul_eq_zero₂ {m : ℕ} (g : G) {P : A} (h : m • P = 0) : m • g • P = 0 := by rw [← smul_comm, h, smul_zero]

theorem coe_torsionFixingSubgroup (m : ℕ) : (torsionFixingSubgroup₃ G A m : Set G) = ⋂ P ∈ {P : A | m • P = 0}, (stabilizer G P : Set G) := by
  ext g
  simp only [SetLike.mem_coe, mem_torsionFixingSubgroup_iff_forall, Set.mem_iInter, mem_stabilizer_iff]
  rfl

theorem smul_smul_eq_of_sq_torsion {m : ℕ} {g h : G} (hg : g ∈ torsionFixingSubgroup₃ G A m) (hh : h ∈ torsionFixingSubgroup₃ G A m) {P : A} (hP : m ^ 2 • P = 0) :
    g • h • P = g • P + h • P - P := by
  have h1 : m • (h • P - P) = 0 := by
    rw [smul_sub, ← smul_comm, mem_torsionFixingSubgroup_iff_forall.1 hh (m • P) (by rw [← mul_smul, ← pow_two, hP]), sub_self]
  have h2 := mem_torsionFixingSubgroup_iff_forall.1 hg _ h1
  rw [smul_sub, sub_eq_iff_eq_add] at h2
  rw [h2]
  abel

def TorsionPoints (A : Type) [AddCommGroup A] (m : ℕ) : AddSubgroup A where
  carrier := {P | m • P = 0}
  add_mem' := fun {a b} (ha : m • a = 0) (hb : m • b = 0) => by
    show m • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  zero_mem' := smul_zero m
  neg_mem' := fun {a} (ha : m • a = 0) => by
    show m • (-a) = 0
    rw [smul_neg, ha, neg_zero]

def torsionPointsAction (m : ℕ) (g : G) : TorsionPoints A m →+ TorsionPoints A m where
  toFun P := ⟨g • P.1, nsmul_smul_eq_zero₂ g P.2⟩
  map_zero' := Subtype.ext (smul_zero g)
  map_add' P Q := Subtype.ext (smul_add g P.1 Q.1)

def torsionRepresentation₃ (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] (m : ℕ) [Module (ZMod m) (TorsionPoints A m)] :
    G →* Module.End (ZMod m) (TorsionPoints A m) where
  toFun g := (torsionPointsAction m g).toZModLinearMap m
  map_one' := LinearMap.ext fun P => Subtype.ext (one_smul G P.1)
  map_mul' g h := LinearMap.ext fun P => Subtype.ext (mul_smul g h P.1)

theorem finrank_zmod_le_of_card_le {ℓ n : ℕ} [p : Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Finite V] [Module (ZMod ℓ) V] (h : Nat.card V ≤ ℓ ^ n) :
    FiniteDimensional (ZMod ℓ) V ∧ Module.finrank (ZMod ℓ) V ≤ n := by
  have f : Module.Finite (ZMod ℓ) V := Module.Finite.of_finite
  have e : Nat.card V = Nat.card (ZMod ℓ) ^ Module.finrank (ZMod ℓ) V := Module.natCard_eq_pow_finrank
  rw [e, Nat.card_zmod] at h
  exact ⟨f, (Nat.pow_le_pow_iff_right p.out.one_lt).1 h⟩
end TorsionRepresentation₂

open TorsionRepresentation₂ in
theorem generalizedDerivedSeriesFixesTorsion_of_linearGroupLength (hL : HilbertianFields.LinearGroupLengthBounded) (hP : HilbertianFields.GeneralizedDerivedSeriesLeKernel) (hD : HilbertianFields.GeneralizedDerivedSubgroupNormal) : HilbertianFields.GeneralizedDerivedSeriesFixesTorsion := by
  intro n
  obtain ⟨c, hc⟩ := hL n
  refine ⟨c + 1, fun G A _ _ _ _ _ ℓ pr card op => ?_⟩
  haveI := Fact.mk pr
  have card' : {P : A | ℓ • P = 0}.encard ≤ (ℓ ^ n : ℕ) := by simpa using card
  have fin : {P : A | ℓ • P = 0}.Finite := Set.finite_of_encard_le_coe card'
  haveI : Finite (TorsionPoints A ℓ) := fin.to_subtype
  obtain ⟨_⟩ : Nonempty (Module (ZMod ℓ) (TorsionPoints A ℓ)) := ⟨AddCommGroup.zmodModule fun P => Subtype.ext P.2⟩
  obtain ⟨fd, rk⟩ := TorsionRepresentation₂.finrank_zmod_le_of_card_le (ℓ := ℓ) (n := n) (V := TorsionPoints A ℓ) (by
    rw [← fin.cast_ncard_eq, Nat.cast_le] at card'
    exact card')
  haveI : Finite (Module.End (ZMod ℓ) (TorsionPoints A ℓ)) := Finite.of_injective _ DFunLike.coe_injective
  have ker : (torsionRepresentation₃ G A ℓ).toHomUnits.ker = torsionFixingSubgroup₃ G A ℓ := by
    ext g
    rw [MonoidHom.mem_ker, mem_torsionFixingSubgroup_iff_forall, Units.ext_iff]
    exact ⟨fun h P hP => congrArg Subtype.val (LinearMap.congr_fun h ⟨P, hP⟩), fun h => LinearMap.ext fun P => Subtype.ext (h P.1 P.2)⟩
  have le := hP G _ (torsionRepresentation₃ G A ℓ).toHomUnits c (by rw [ker, coe_torsionFixingSubgroup]; exact fin.isOpen_biInter fun P _ => op P)
    (hc (ZMod ℓ) _ (TorsionPoints A ℓ) ((Units.coeHom _).comp (torsionRepresentation₃ G A ℓ).toHomUnits.range.subtype)
      (Units.val_injective.comp Subtype.val_injective) rk)
  rw [ker] at le
  have cl : ∀ j, IsClosed (closedGeneralizedDerivedSubgroup^[j] (⊤ : Subgroup G) : Set G) := fun j => by
    induction j with
    | zero => exact isClosed_univ
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (hD.2 G _ ih).2.1
  rw [Function.iterate_succ_apply']
  have cB := cl c
  generalize closedGeneralizedDerivedSubgroup^[c] (⊤ : Subgroup G) = B at le cB
  suffices h : B ⊓ torsionFixingSubgroup₃ G A (ℓ ^ 2) ∈ {U : Subgroup G | IsClosed (U : Set G) ∧ IsAbelianSimpleQuotient B U} from (sInf_le h).trans inf_le_right
  refine ⟨?_, inf_le_left, fun b hb u hu => Subgroup.mem_inf.2 ⟨mul_mem (mul_mem hb hu.1) (inv_mem hb), ?_⟩, .inl ?_⟩
  · rw [Subgroup.coe_inf, coe_torsionFixingSubgroup]
    exact cB.inter (isClosed_biInter fun P _ => Subgroup.isClosed_of_isOpen _ (op P))
  · refine mem_torsionFixingSubgroup_iff_forall.2 fun P h => ?_
    rw [mul_smul, mul_smul, mem_torsionFixingSubgroup_iff_forall.1 hu.2 _ (nsmul_smul_eq_zero₂ b⁻¹ h), smul_inv_smul]
  · refine Subgroup.commutator_le.2 fun g hg h hh =>
      Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh), mem_torsionFixingSubgroup_iff_forall.2 fun P hP => ?_⟩
    have k := nsmul_smul_eq_zero₂ g⁻¹ (nsmul_smul_eq_zero₂ h⁻¹ hP)
    rw [commutatorElement_def, mul_smul, mul_smul, mul_smul, smul_smul_eq_of_sq_torsion (le hg) (le hh) k, add_comm, ← smul_smul_eq_of_sq_torsion (le hh) (le hg) k, smul_inv_smul,
      smul_inv_smul]
end HilbertianFields.HilbertianProofs
