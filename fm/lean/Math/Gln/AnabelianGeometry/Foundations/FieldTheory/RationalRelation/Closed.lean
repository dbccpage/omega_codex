import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalRelation.Subgroup

noncomputable section

namespace PadicSections
namespace G

theorem isOpen_galois_stabilizer₂ {K : Type} [Field K] (x : HE.Cl K) :
    IsOpen {g : HE.GK K | g x = x} := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have ho := IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin K {x})
  have hle : (IntermediateField.adjoin K {x}).fixingSubgroup ≤ MulAction.stabilizer (HE.GK K) x := by
    intro g hg
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x
      (IntermediateField.subset_adjoin K {x} rfl)
  have := Subgroup.isOpen_mono hle ho
  convert this using 1
  ext g; simp [AlgEquiv.smul_def]

theorem isClosed_galois_stabilizer {K : Type} [Field K] (x : HE.Cl K) :
    IsClosed {g : HE.GK K | g x = x} := by
  have ho := isOpen_galois_stabilizer₂ x
  have e : {g : HE.GK K | g x = x} = (MulAction.stabilizer (HE.GK K) x : Set (HE.GK K)) := by
    ext g; simp [AlgEquiv.smul_def]
  rw [e] at ho ⊢
  exact Subgroup.isClosed_of_isOpen _ ho

theorem isClosed_fixingSubgroup_closure {K : Type} [Field K] (E : IntermediateField K (HE.Cl K)) :
    IsClosed (E.fixingSubgroup : Set (HE.GK K)) := by
  have e : (E.fixingSubgroup : Set (HE.GK K)) = ⋂ x ∈ (E : Set (HE.Cl K)), {g : HE.GK K | g x = x} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_setOf_eq]
    exact IntermediateField.mem_fixingSubgroup_iff _ _
  rw [e]
  exact isClosed_biInter fun x _ => isClosed_galois_stabilizer x

end G
end PadicSections

namespace PadicSections
namespace G

theorem geometric_identity_set_isClosed : GeometricIdentitySetClosed := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk y si0 si0' hy hF hP hA0 m' hm'
    si si' hA
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hDom := fun g hg b hb => geometric_element_in_all_levels p l hl hpl K D m' g hg b hb
  have hDset : {g : HE.GK K | IsGeometricOfLevel p l D m' g} =
      (⋂ x ∈ HE.kSet (K := K) p, {g : HE.GK K | g x = x}) ∩ (HE.GLa l D m' 1 : Set (HE.GK K)) := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, SetLike.mem_coe]
    constructor
    · intro hg; exact ⟨hg.1.2, hDom g hg 1 le_rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨Subgroup.mem_top _, h1⟩, 1, le_rfl, h2⟩
  have hDcl : IsClosed {g : HE.GK K | IsGeometricOfLevel p l D m' g} := by
    rw [hDset]
    exact (isClosed_biInter fun x _ => isClosed_galois_stabilizer x).inter (isClosed_fixingSubgroup_closure _)
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  by_cases hd : IsGeometricOfLevel p l D m' g
  · have hne : ¬ KummerCharacterIdentityAt p l D io ch t y si0 si' m' g := fun h => hg ⟨hd, h⟩
    simp only [KummerCharacterIdentityAt, not_forall] at hne
    obtain ⟨P, Q, hk, hm, hP0, hQ0, hh, b, hb, hgb, w, hw, hneq⟩ := hne
    have hne0 : P.eval t / Q.eval t ≠ 0 :=
      div_ne_zero (eval_ne_zero_of_notMem_algebraicConstants D hR.1 hR.2.2.1 htk P (fun n => (hk n).1) hP0)
        (eval_ne_zero_of_notMem_algebraicConstants D hR.1 hR.2.2.1 htk Q (fun n => (hk n).2) hQ0)
    have hbe : P.eval t / Q.eval t ∈ HE.LevelCompositumField l D m' b := by
      show _ ∈ D.Omm m' ⊔ _
      exact (le_sup_left : D.Omm m' ≤ _) hh
    have hf := hKo.2.1 m' b hb _ hbe hne0
    obtain ⟨N, ⟨hNle, hNo, -⟩, hN1⟩ := hf.2.1
    refine ⟨(fun x => g⁻¹ * x) ⁻¹' ((N : Set (HE.GK K)) ∩ {n : HE.GK K | n w = w}), ?_, ?_, ?_⟩
    · rintro g' ⟨hg'N, hg'w⟩ ⟨hd', he'⟩
      apply hneq
      have hg'b := hDom g' hd' b hb
      have e' := he' P Q hk hm hP0 hQ0 hh b hb hg'b w hw
      have hgg : g' = g * (g⁻¹ * g') := by group
      have hnb : g⁻¹ * g' ∈ HE.GLa l D m' b := hNle hg'N
      rw [hgg, hf.1 g hgb _ hnb, hN1 _ hg'N, mul_one] at e'
      rw [e', AlgEquiv.mul_apply]
      simp only [Set.mem_setOf_eq] at hg'w
      rw [hg'w]
    · exact (hNo.inter (isOpen_galois_stabilizer₂ w)).preimage (continuous_const.mul continuous_id)
    · show g⁻¹ * g ∈ (N : Set (HE.GK K)) ∧ (g⁻¹ * g) w = w
      rw [inv_mul_cancel]
      exact ⟨N.one_mem, AlgEquiv.one_apply _⟩
  · refine ⟨{g : HE.GK K | IsGeometricOfLevel p l D m' g}ᶜ, fun x hx hx' => hx hx'.1, hDcl.isOpen_compl, hd⟩

end G
end PadicSections
