import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Function Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
attribute [local instance] normal_sInf_pcS
theorem exists_proP_quotient_extension₂ {p : ℕ} [Fact p.Prime] {g : ℕ} {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)}
    {a b : Fin g → P} (xt : IsGaloisExtensionByGroup j π) (hg : 2 ≤ g) (pa : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P)) :
    ∃ (Q E' : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (r : P →* Q) (φ : E →* E') (jq : Q →* E') (πq : E' →* (κ ≃ₐ[K] κ)),
      AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Up p ⊤ (r.comp (Subgroup.subtype ⊤)) ∧ Continuous φ ∧ Surjective φ ∧ (∀ y, φ (j y) = jq (r y)) ∧ (∀ e, πq (φ e) = π e) ∧ IsGaloisExtensionByGroup jq πq ∧ (∀ O : OpenSubgroup Q, ∃ e, O.toSubgroup.index = p ^ e) ∧
      IsProPSurfaceGroup p (r ∘ a) (r ∘ b) ∧ ∀ l : P →* Multiplicative ℤ_[p], Continuous l → ∃ l' : Q →* Multiplicative ℤ_[p], Continuous l' ∧ ∀ x, l' (r x) = l x := by
  obtain ⟨κa, k1, k2⟩ := k_act xt
  have kc : ∀ e, Continuous (κa e) := fun e => k2.comp (continuous_const.prodMk continuous_id)
  have nM : ((sInf (pcS p P)).map j).Normal := ⟨by
    rintro _ ⟨x, hx, rfl⟩ e
    exact ⟨κa e x, mulAut_apply_mem_sInf_pcS (κa e) (kc e) hx, k1 e x⟩⟩
  have cM : IsClosed (((sInf (pcS p P)).map j : Subgroup E) : Set E) := by
    rw [Subgroup.coe_map]
    exact (isClosed_sInf_pcS.isCompact.image xt.1).isClosed
  have pQ : Pf (P ⧸ sInf (pcS p P)) := SO.V.profinite_quo _ isClosed_sInf_pcS
  have pE : Pf (E ⧸ (sInf (pcS p P)).map j) := SO.V.profinite_quo _ cM
  let r : P →* P ⧸ sInf (pcS p P) := QuotientGroup.mk' _
  let φ : E →* E ⧸ (sInf (pcS p P)).map j := QuotientGroup.mk' _
  let jq : P ⧸ sInf (pcS p P) →* E ⧸ (sInf (pcS p P)).map j := QuotientGroup.map _ _ j fun x hx => ⟨x, hx, rfl⟩
  have jqc : Continuous jq := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_quot_mk.comp xt.1)
  have jqi : Injective jq := (injective_iff_map_eq_one jq).2 fun y hy => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨n, hn, e⟩ := (QuotientGroup.eq_one_iff (j x)).1 hy
    exact (QuotientGroup.eq_one_iff x).2 (xt.2.1 e ▸ hn)
  let πq : E ⧸ (sInf (pcS p P)).map j →* (κ ≃ₐ[K] κ) := QuotientGroup.lift _ π (by
    rintro _ ⟨x, -, rfl⟩
    exact xt.2.2.2.2.ge ⟨x, rfl⟩)
  have πqc : Continuous πq := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 xt.2.2.1
  refine ⟨P ⧸ sInf (pcS p P), E ⧸ (sInf (pcS p P)).map j, inferInstance, inferInstance, pQ, inferInstance, inferInstance, pE, r, φ, jq, πq, proP_quotient_universal, continuous_quot_mk, QuotientGroup.mk_surjective,
    fun _ => rfl, fun _ => rfl, ⟨jqc, jqi, πqc, fun s => ?_, Subgroup.ext fun e' => ?_⟩, index_eq_prime_pow_quotient_sInf_pcS, sf_quotient_sInf_pcS (isProPSurfaceGroup_of_presentation pa hg p), fun l cl => ?_⟩
  · obtain ⟨e, rfl⟩ := xt.2.2.2.1 s
    exact ⟨φ e, rfl⟩
  · obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective e'
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := xt.2.2.2.2.le (show π e = 1 from h)
      exact ⟨r x, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      rw [← hy]
      exact xt.2.2.2.2.ge ⟨x, rfl⟩
  · have v : ∀ x ∈ sInf (pcS p P), l x = 1 := fun x hx => by
      have := apply_eq_zero_of_mem_proP_kernel (p := p) (⊤ : OpenSubgroup P) le_top (S := ∅) (l := fun y => zC p (l y.1).toAdd)
        ⟨((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val : Continuous (zC p)).comp (continuous_toAdd.comp (cl.comp continuous_subtype_val)), fun y z => by simp, fun _ h => h.elim⟩ ⟨x, trivial⟩ hx
      exact toAdd_eq_zero.1 (((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective : Injective (zC p)) (this.trans (map_zero _).symm))
    exact ⟨QuotientGroup.lift _ l v, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 cl, fun _ => rfl⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
