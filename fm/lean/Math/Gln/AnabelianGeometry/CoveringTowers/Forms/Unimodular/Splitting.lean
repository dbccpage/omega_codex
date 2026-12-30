import Gln.AnabelianGeometry.CoveringTowers.Forms.Unimodular.Weil
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Cotangent

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular

open Iwasawa Function

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}}

theorem exists_splitting_of_cocycle {Δ M : Type} [Group Δ] [TopologicalSpace Δ] [CommGroup M]
    [TopologicalSpace M] [T1Space M] {X : Extension Δ G} {α : X.group → M →ₜ* M} {β : X.group → M}
    (hα : ∀ x ∈ X.kernel, α x = .id M) (hc : Continuous β) (hβ : ∀ e e', β (e * e') = α e (β e') * β e)
    (hb : Bijective fun x : X.kernel => β x) :
    ∃ s : G →ₜ* X.group, ∀ γ, X.proj (s γ) = γ ∧ β (s γ) = 1 := by
  have h₁ : β 1 = 1 := by simpa [hα 1 (one_mem _)] using hβ 1 1
  let S : Subgroup X.group :=
    { carrier := {e | β e = 1}
      one_mem' := h₁
      mul_mem' := fun {a b} (ha : β a = 1) (hb : β b = 1) => by simp [hβ, ha, hb]
      inv_mem' := fun {a} (ha : β a = 1) => by simpa [ha, h₁] using (hβ a⁻¹ a).symm }
  have : CompactSpace S := Profinite.compactSpace_of_isClosed (isClosed_singleton.preimage hc)
  let i : S →ₜ* X.group := ⟨S.subtype, continuous_subtype_val⟩
  have hi : Bijective (X.proj.comp i) := by
    refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, X.proj_surjective.forall.2 fun e => ?_⟩
    · have : (⟨x, hx⟩ : X.kernel) = 1 := hb.1 (Eq.trans x.2 h₁.symm)
      exact Subtype.ext congr(($this).1)
    · obtain ⟨x, hx : β x = _⟩ := hb.2 (β e)⁻¹
      exact ⟨⟨x * e, show β _ = 1 by simp [hβ, hα x x.2, hx]⟩,
        (map_mul X.proj x.1 e).trans (mul_eq_right.2 x.2)⟩
  let f := Profinite.equivOfBijective _ hi
  exact ⟨i.comp f.symm, fun γ => ⟨f.apply_symm_apply γ, (f.symm γ).2⟩⟩

variable {ρ : FullRepresentation p g G} {X : Level p g 1 G} {V : Family p X.group} {z : X.group}

theorem hom_commutator (hz : ρ.hom (X.proj z) = -1) (e : X.group) :
    ρ.hom (X.proj (e * z * e⁻¹ * z⁻¹)) = 1 := by
  have : ρ.hom (X.proj (e * z)) = ρ.hom (X.proj (z * e)) := by simp [hz]
  rw [mul_assoc, map_mul, map_mul, this, ← map_mul, ← map_mul]
  simp [mul_assoc]

variable (hV : IsIntegralFamily ρ X V) (h : Standing ρ X)
include hV h

theorem exists_splitting (hz : ρ.hom (X.proj z) = -1) : ∃ s : G →ₜ* X.group, ∀ γ, X.proj (s γ) = γ ∧
    detMeasure V (s γ * z * (s γ)⁻¹ * z⁻¹) - 1 ∈ augmentationIdeal p (Layer X.kernel) ^ 2 := by
  have := isFree_layer h
  have descentField1 (e) := mem_layerCentralizer_of_eq_one h (hom_commutator hz e)
  have haug (e) := augmentation_detMeasure hV h (hom_commutator hz e)
  simp only [sub_one_mem_sq_iff, haug, true_and]
  refine exists_splitting_of_cocycle (α := act) (β := fun e => barycentre (detMeasure V (e * z * e⁻¹ * z⁻¹)))
    (fun x hx => Layer.act_of_mem hx)
    (continuous_barycentre.comp (continuous_detMeasure hV h (by fun_prop) descentField1)) (fun e e' => ?_) ?_
  · rw [show e * e' * z * (e * e')⁻¹ * z⁻¹ = e * (e' * z * e'⁻¹ * z⁻¹) * e⁻¹ * (e * z * e⁻¹ * z⁻¹) by group,
      detMeasure_mul hV h (conj_mem_layerCentralizer e (by simp) (descentField1 e')) (descentField1 e),
      detMeasure_conj hV h e (descentField1 e'),
      barycentre_mul_of_augmentation ((augmentation_map _ _).trans (haug e')) (haug e), barycentre_map]
  have hmk : Bijective (Layer.mk X.kernel) := ⟨(injective_iff_map_eq_one _).2 fun x hx => by
    simpa [X.derived_kernel_eq_bot] using Layer.mk_eq_one_iff.1 hx, Layer.mk_surjective _⟩
  obtain ⟨u, hu⟩ : IsUnit ((2 * (2 * g - 2) : ℕ) : ℤ_[p]) := by
    have := h.genus
    have := h.prime
    exact isUnit_natCast_iff.2 (Nat.coprime_of_lt_prime (by omega) (by omega) Fact.out)
  convert (IsFree.powerEquiv u).bijective.comp hmk with x
  have hx : x * z * (x : X.group)⁻¹ * z⁻¹ = (x * MulAut.conjNormal z x⁻¹ : X.kernel) := by
    simp [mul_assoc]
  have hzx : Layer.mk _ (MulAut.conjNormal z x⁻¹) = _ := act_of_eq_neg_one h hz (Layer.mk _ x⁻¹)
  rw [hx, detMeasure_coe hV h, barycentre_of, map_mul, hzx, map_inv, inv_inv, ← sq, ← pow_mul,
    ← IsFree.powerMap_natCast (p := p), ← hu]
  rfl

theorem isUnimodular (hW : HasIntegerTraces ρ X V) : IsUnimodular ρ X V := by
  obtain ⟨z, hz⟩ := X.proj_surjective.exists.1 (ρ.full _ (SymplecticGroup.neg_mem (one_mem _)))
  obtain ⟨s, hs⟩ := exists_splitting hV h hz
  refine ⟨s, fun γ => (hs γ).1, fun χ' hχ' hχ₁ => ?_⟩
  obtain ⟨χ, hχ, rfl⟩ := Layer.exists_character χ' hχ'
  replace hχ₁ : χ ≠ 1 := Layer.comp_mk_eq_one_iff.not.1 hχ₁
  have key {γ : G} (he : s γ ∈ stabilizer χ) :
      memberDet V χ (s γ) = algebraMap ℤ_[p] _ (ρ.multiplier γ) ^ (g - 1) := by
    obtain ⟨hγ, hI⟩ := hs γ
    generalize s γ = e at he hγ hI
    subst hγ
    have descentField1 := mem_layerCentralizer_of_eq_one h (hom_commutator hz e)
    have hn := layerCentralizer_le_characterStabilizer χ descentField1
    have hmul : e * z * e⁻¹ * z⁻¹ * (z * e * z⁻¹) = e := by group
    have heq := memberDet_mul hV hχ hχ₁ hn (e' := z * e * z⁻¹)
      ((mul_mem_cancel_left hn).1 (by rwa [hmul]))
    rw [hmul, ← eval_detMeasure hV hχ hχ₁ h descentField1, detMeasure_eq_one hV hW h (hom_commutator hz e) hI,
      map_one, one_mul, memberDet_conj hV hχ] at heq
    have hsq := memberDet_mul_inv hV hW hχ hχ₁ h (χ' := χ.comp (act z).toMonoidHom)
      (fun x => by simp [act_of_eq_neg_one h hz]) he
    rw [← heq, ← sq, sq_eq_sq_iff_eq_or_eq_neg] at hsq
    exact hsq.resolve_right (memberDet_ne_neg hV hχ hχ₁ h he)
  obtain ⟨r, -, ht, hd⟩ := exists_representation hV hχ hχ₁
  exact ⟨_, r.comp ⟨s.toMonoidHom.subgroupComap _, (s.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun γ => ⟨(ht _ γ.2).symm, (hd _ γ.2).symm.trans (key γ.2)⟩⟩

end MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular
