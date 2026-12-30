import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs
open MulAction

theorem tiedOfGeneralizedDerivedSeries_of_diamondCommutation (dia : HilbertianFields.TiedOfDiamondCommutation) (qq : HilbertianFields.SimultaneousLiftSimpleQuotients) (dnm : HilbertianFields.GeneralizedDerivedSubgroupNormal) : HilbertianFields.TiedOfGeneralizedDerivedSeries := by
  intro G E _ _ _ _ _ M B hB n op
  induction n generalizing B with
  | zero => exact fun _ a b => (b a).elim
  | succ n ih =>
  intro cl mv nm
  obtain ⟨-, cl', nr⟩ := dnm.2 G B cl
  by_cases h : MovesSomePoint (closedGeneralizedDerivedSubgroup B) M
  · exact @ih (closedGeneralizedDerivedSubgroup B) (nr hB) cl' h nm
  obtain ⟨c, hc, x₀, hx₀, ne⟩ := id mv
  refine dia G E M B c (fun x => ?_) mv ⟨x₀, hx₀, ne⟩ fun L _ inv x hx f hf fL => ?_
  · have := Subgroup.quotient_finite_of_isOpen (stabilizer G x) (op x)
    exact Finite.of_equiv _ (orbitEquivQuotientStabilizer G x).symm
  obtain ⟨T, hT⟩ := (op x).isClosed_compl.isCompact.elim_finite_subcover
    (fun U : {U : Subgroup G // IsClosed (U : Set G) ∧ IsAbelianSimpleQuotient B U} => (U.1 : Set G)ᶜ) (fun U => U.2.1.isOpen_compl) fun g hg => by
      by_contra q
      refine h ⟨g, Subgroup.mem_sInf.2 fun U hU => ?_, x, hx, hg⟩
      by_contra r
      exact q (Set.mem_iUnion.2 ⟨⟨U, hU⟩, r⟩)
  have mW : ∀ g, g ∈ B ⊓ fixingSubgroup G L ↔ g ∈ B ∧ ∀ y ∈ L, g • y = y := fun g =>
    Subgroup.mem_inf.trans (and_congr Iff.rfl (mem_fixingSubgroup_iff G))
  obtain ⟨w, hw, H⟩ := qq G B (B ⊓ fixingSubgroup G L) (Subtype.val '' (T : Set {U : Subgroup G // IsClosed (U : Set G) ∧ IsAbelianSimpleQuotient B U})) c
    (T.finite_toSet.image _) (by rintro _ ⟨U, -, rfl⟩; exact U.2.2) inf_le_left (fun b _ u hu => (mW _).2
      ⟨hB.conj_mem u ((mW u).1 hu).1 b, fun y hy => by
        rw [mul_smul, mul_smul, ((mW u).1 hu).2 _ (inv b⁻¹ y hy), smul_inv_smul]⟩) hc
  refine ⟨w, ((mW w).1 hw).2, ?_⟩
  have gB : c * w ∈ B := mul_mem hc ((mW w).1 hw).1
  generalize c * w = g at H gB ⊢
  have z : f⁻¹ * g⁻¹ * f * g ∈ stabilizer G x := by
    by_contra q
    obtain ⟨U, hU, r⟩ := Set.mem_iUnion₂.1 (hT q)
    refine r ?_
    change f⁻¹ * g⁻¹ * f * g ∈ U.1
    rcases H U.1 ⟨U, hU, rfl⟩ with a | a | a
    · have := a (Subgroup.commutator_mem_commutator (inv_mem hf) (inv_mem gB))
      rwa [commutatorElement_def, inv_inv, inv_inv] at this
    · have fU : f ∈ U.1 := a ((mW f).2 ⟨hf, fL⟩)
      have := mul_mem (inv_mem fU) (U.2.2.2.1 g⁻¹ (inv_mem gB) f fU)
      rwa [inv_inv, ← mul_assoc, ← mul_assoc] at this
    · have := mul_mem (U.2.2.2.1 f⁻¹ (inv_mem hf) g⁻¹ (inv_mem a)) a
      rwa [inv_inv] at this
  have e : f * g = g * f * (f⁻¹ * g⁻¹ * f * g) := by group
  rw [e, mul_smul (g * f), mem_stabilizer_iff.1 z]

end HilbertianFields.HilbertianProofs
