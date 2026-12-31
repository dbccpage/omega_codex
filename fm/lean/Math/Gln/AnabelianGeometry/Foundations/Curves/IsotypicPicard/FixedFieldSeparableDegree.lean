import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.FixedFieldRank
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.PrimaryNonvanishingStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties Module

theorem sum_ite_mem_smul_eq_smul_sum_subgroup {Q A : Type} [Group Q] [Fintype Q] [AddCommGroup A] (K : Subgroup Q) [Fintype K]
    (c : ℤ) (P : Q → A) : ∑ x, (if x ∈ K then c else 0) • P x = c • ∑ x : K, P x := by
  rw [Finset.smul_sum]
  calc ∑ x, (if x ∈ K then c else 0) • P x = ∑ x ∈ Finset.univ.filter (fun x => x ∈ K), c • P x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
    _ = ∑ x : K, c • P x := Finset.sum_subtype _ (by simp) _

theorem sum_ramanujanSum_smul {Ω Q A : Type} [Field Ω] [Group Q] [Fintype Q] [AddCommGroup A] (χQ : Q →* Ωˣ) (l s : ℕ)
    (P : Q → A) :
    ∑ x, rm l s χQ x • P x = ((l : ℤ) ^ s) • ∑ x : χQ.ker, P x - ((l : ℤ) ^ (s - 1)) • ∑ x : (χQ ^ l).ker, P x := by
  have e1 : ∀ x, (χQ x = 1) ↔ x ∈ χQ.ker := fun x => (MonoidHom.mem_ker).symm
  have e2 : ∀ x, (χQ x ^ l = 1) ↔ x ∈ (χQ ^ l).ker := fun x => by
    rw [MonoidHom.mem_ker, MonoidHom.pow_apply]
  unfold rm
  simp only [sub_smul, Finset.sum_sub_distrib, e1, e2]
  congr 1
  · convert sum_ite_mem_smul_eq_smul_sum_subgroup χQ.ker ((l : ℤ) ^ s) P
  · convert sum_ite_mem_smul_eq_smul_sum_subgroup (χQ ^ l).ker ((l : ℤ) ^ (s - 1)) P

theorem sum_subgroup_eq_sum_map_of_injective {Q R A : Type} [Group Q] [Group R] [AddCommGroup A] (σ : Q →* R)
    (hσ : Function.Injective σ) (K : Subgroup Q) [Fintype K] [Fintype (K.map σ)] (f : R → A) :
    ∑ x : K, f (σ x) = ∑ h : K.map σ, f h :=
  Fintype.sum_equiv (K.equivMapOfInjective σ hσ) _ _ (fun x => rfl)

theorem kAut_ext {k E : Type} [Field k] [Field E] [Algebra k E] (s₁ s₂ : B.ConstantPreservingAut₃ k E)
    (h : ∀ z, s₁.σ z = s₂.σ z) : s₁ = s₂ := by
  cases s₁; cases s₂
  congr 1
  exact RingEquiv.ext h

theorem fR4_sep2 {k E : Type} [Field k] [Field E] [Algebra k E] {H H' : Subgroup (E ≃ₐ[k] E)}
    [Fintype H] [Fintype H'] (hle : H ≤ H') (hlt : Fintype.card H < Fintype.card H') :
    2 ≤ @Field.finSepDegree (IntermediateField.fixedField H') (IntermediateField.fixedField H) _ _
      (IntermediateField.inclusion (fixedField_le_fixedField_of_le hle)).toRingHom.toAlgebra := by
  set E₁ := IntermediateField.fixedField H
  set E₂ := IntermediateField.fixedField H'
  letI alg : Algebra E₂ E₁ := (IntermediateField.inclusion (fixedField_le_fixedField_of_le hle)).toRingHom.toAlgebra
  haveI : IsScalarTower E₂ E₁ E := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  haveI : FiniteDimensional E₂ E := PadicSections.G.FixedFieldFunctionField.fd H'
  haveI : FiniteDimensional E₂ E₁ := FiniteDimensional.left E₂ E₁ E
  haveI hsep : Algebra.IsSeparable E₂ E := by
    change Algebra.IsSeparable (FixedPoints.subfield H' E) E
    infer_instance
  haveI : Algebra.IsSeparable E₂ E₁ := Algebra.isSeparable_tower_bot_of_isSeparable E₂ E₁ E
  rw [Field.finSepDegree_eq_finrank_of_isSeparable E₂ E₁]
  have htow := Module.finrank_mul_finrank E₂ E₁ E
  have h1 : finrank E₁ E = Fintype.card H := finrank_fixedField_eq_card_subgroup H
  have h2 : finrank E₂ E = Fintype.card H' := finrank_fixedField_eq_card_subgroup H'
  rw [h1, h2] at htow
  have hpos : 0 < Fintype.card H := Fintype.card_pos
  by_contra hc
  push_neg at hc
  have : finrank E₂ E₁ * Fintype.card H ≤ 1 * Fintype.card H := Nat.mul_le_mul_right _ (by omega)
  omega

end PadicSections.G.Mv
