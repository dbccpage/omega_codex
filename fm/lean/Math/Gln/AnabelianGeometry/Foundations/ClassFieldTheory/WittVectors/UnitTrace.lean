import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.WittVectors.Part03
import Gln.AnabelianGeometry.Foundations.Valuations.ConjugatePlaces.SameValuationRing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.FixedField
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.PositiveOrder
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.ResidueMap
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
open FunctionFieldLFunctionRoots₂
section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p]
theorem exists_pow_pow_mem_range_of_galois_fixed (c : Cl K) (h : ∀ g : GK K, g c = c) : ∃ e : ℕ, c ^ p ^ e ∈ (algebraMap K (Cl K)).range := by
  let P := perfectClosure K (Cl K)
  have : IsAlgClosure P (Cl K) := ⟨inferInstance, inferInstance⟩
  have : IsGalois P (Cl K) := {}
  obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := P) c).2 fun g => h (g.restrictScalars K)
  exact (mem_perfectClosure_iff_pow_mem p).1 a.2
include hp in
theorem isGalois_fixedField_closure (H : Subgroup (GK K)) : IsGalois (IntermediateField.fixedField H) (Cl K) := by
  let L := IntermediateField.fixedField H
  have : PerfectRing L p := PerfectRing.ofSurjective L p fun a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : Cl K) hp.out.pos
    refine ⟨⟨z, (IntermediateField.mem_fixedField_iff H z).2 fun g hg => frobenius_inj (Cl K) p ?_⟩, Subtype.ext hz⟩
    rw [frobenius_def, frobenius_def, ← map_pow, hz]
    exact (IntermediateField.mem_fixedField_iff H _).1 a.2 g hg
  have : PerfectField L := PerfectRing.toPerfectField L p
  have : IsAlgClosure L (Cl K) := ⟨inferInstance, inferInstance⟩
  exact {}
include hp in
theorem mem_of_valuation_sub_lt_one_of_inertAt (H : Subgroup (GK K)) (ho : IsOpen (H : Set (GK K))) (s : ClosureValuationSubring K) (hI : ∀ i, InertAt i s → i ∈ H) (g : GK K)
    (hg : ∀ b, (∀ h ∈ H, h b = b) → (∀ σ : GK K, σ b ∈ s) → s.valuation (g b - b) < 1) : g ∈ H := by
  let L := IntermediateField.fixedField H
  have := isGalois_fixedField_closure (p := p) H
  have hH : ∀ σ : Cl K ≃ₐ[L] Cl K, σ.restrictScalars K ∈ H := fun σ => by
    rw [← OpenSubgroupFixedField₄.fixingSubgroup_fixedField_of_isOpen₂ H ho, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => σ.commutes ⟨x, hx.1⟩
  let W := s.comap (algebraMap L (Cl K))
  have hint : ∀ b : L, b ∈ (integralClosure (PadicSections.K.S3ValT.A0 K L W) L).toSubring → ∀ σ : GK K, σ b ∈ s := fun b hb σ =>
    PadicSections.K.IntegralClosureLeadingCoeff.intCl_le _ (s.comap ((σ : Cl K →+* Cl K).comp (algebraMap L (Cl K)))) (by
      rintro a ⟨ha, k, rfl⟩
      show σ (algebraMap K (Cl K) k) ∈ s
      rw [σ.commutes]; exact ha) b hb
  have h1 : ∀ a : L, (a : Cl K) ∈ s → s.valuation (g a - a) < 1 := by
    intro a ha
    obtain ⟨b, c, hb, hc, hv, e⟩ := exists_integral_fraction_unit_denom K L W a ha
    have hb' := hg b ((IntermediateField.mem_fixedField_iff H _).1 b.2) (hint b hb)
    have hc' := hg c ((IntermediateField.mem_fixedField_iff H _).1 c.2) (hint c hc)
    have hc1 : s.valuation (c : Cl K) = 1 := le_antisymm ((s.valuation_le_one_iff _).2 (hint c hc 1))
      (not_lt.1 fun h => ((valuation_comap_lt_one_iff₅ (algebraMap L (Cl K)) s c).2 h).ne hv)
    have hgc : s.valuation (g c) = 1 := by
      rw [← hc1]; exact Valuation.map_eq_of_sub_lt _ (hc1 ▸ hc')
    have e' : (a : Cl K) * c = b := congrArg Subtype.val e
    have : (g a - a) * g c = (g b - b) - a * (g c - c) := by rw [← e', map_mul]; ring
    rw [← mul_one (s.valuation _), ← hgc, ← map_mul, this, hgc]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb' ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((s.valuation_le_one_iff _).2 ha)) hc'
  obtain ⟨σ, hσ⟩ := ConjugatePlacesOfClosure.conj L (s.comap (g : Cl K →+* Cl K)) s (by
    ext a
    show g a ∈ s ↔ (a : Cl K) ∈ s
    refine ⟨fun h => by_contra fun h0 => ?_, fun h => ?_⟩
    · have a0 : (a : Cl K) ≠ 0 := fun e => h0 (e ▸ s.zero_mem)
      have a1 : s.valuation (a : Cl K)⁻¹ < 1 := (valuation_lt_one_iff_inv_notMem₂ s _).2 fun _ => by rwa [inv_inv]
      have a2 : s.valuation (g (a : Cl K)⁻¹ - (a : Cl K)⁻¹) < 1 := h1 a⁻¹ ((s.valuation_le_one_iff _).1 a1.le)
      have a3 := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt a2 a1)
      rw [sub_add_cancel, map_inv₀, valuation_lt_one_iff_inv_notMem₂, inv_inv] at a3
      exact a3 (by simpa using a0) h
    · simpa using s.add_mem _ _ ((s.valuation_le_one_iff _).1 (h1 a h).le) h)
  let g' : GK K := g * σ.restrictScalars K
  have hg' : ∀ x, g' x ∈ s ↔ x ∈ s := hσ
  let γ : s →+* s := ((g' : Cl K →+* Cl K).comp s.subtype).codRestrict s fun a => (hg' a).2 a.2
  have : IsLocalHom γ := ⟨fun a ha => by_contra fun h0 =>
    ((s.valuation_lt_one_iff (γ a)).2 ((InertiaResidueHom.val_stab s g'.toRingEquiv hg' a).2 ((s.valuation_lt_one_iff a).1 h0))) ha⟩
  obtain ⟨h, hh, hr⟩ := exists_algEquiv_stabilizer_conj_residue_maps L (Cl K) _ s ((IsLocalRing.residue s).comp γ) (IsLocalRing.residue s) (by
    rintro a ha ⟨-, k, rfl⟩
    refine (residue_eq_iff_valuation_sub_lt_one₆ s _ _).2 ?_
    show s.valuation (g (σ (algebraMap L (Cl K) k)) - algebraMap L (Cl K) k) < 1
    rw [σ.commutes]; exact h1 k ha)
  have hi : g' * (h.restrictScalars K)⁻¹ ∈ H := hI _ ⟨fun a => by
    show g' (h.symm a) ∈ s ↔ _
    rw [hg', hh, h.apply_symm_apply], fun a ha => by
    have a1 : h (h.symm a) ∈ s := by rwa [h.apply_symm_apply]
    have a2 := (residue_eq_iff_valuation_sub_lt_one₆ s _ _).1 (hr (h.symm a) ((hh _).2 a1) a1).symm
    simp only [h.apply_symm_apply] at a2
    exact a2⟩
  exact (H.mul_mem_cancel_right (hH σ)).1 ((H.mul_mem_cancel_right (H.inv_mem (hH h))).1 hi)
include hp in
theorem exists_fixed_integral_trace_valuation_not_lt_one (H : Subgroup (GK K)) [hN : H.Normal] [Fintype (GK K ⧸ H)] (ho : IsOpen (H : Set (GK K))) (s : ClosureValuationSubring K)
    (hI : ∀ i, InertAt i s → i ∈ H) : ∃ b, (∀ h ∈ H, h b = b) ∧ (∀ σ : GK K, σ b ∈ s) ∧
      ¬ s.valuation (∑ q : GK K ⧸ H, q.out b) < 1 := by
  let B0 : Submonoid (Cl K) :=
    { carrier := {b | (∀ h ∈ H, h b = b) ∧ ∀ σ : GK K, σ b ∈ s}
      mul_mem' := fun ha hb => ⟨fun h hh => by rw [map_mul, ha.1 h hh, hb.1 h hh],
        fun σ => by rw [map_mul]; exact s.mul_mem _ _ (ha.2 σ) (hb.2 σ)⟩
      one_mem' := ⟨fun h _ => map_one h, fun σ => by rw [map_one]; exact s.one_mem⟩ }
  let φ : GK K ⧸ H → B0 →* IsLocalRing.ResidueField s := fun q => (IsLocalRing.residue s).toMonoidHom.comp
    ((((q.out : Cl K →+* Cl K) : Cl K →* Cl K).comp B0.subtype).codRestrict s fun b => b.2.2 q.out)
  have hφ : Function.Injective φ := fun q q' e => by
    have : q.out * q'.out⁻¹ ∈ H := mem_of_valuation_sub_lt_one_of_inertAt (p := p) H ho s hI _ fun b h1 h2 => by
      have hb : q'.out⁻¹ b ∈ B0 := ⟨fun h hh => by
        have := h1 _ (hN.conj_mem h hh q'.out)
        apply q'.out.injective
        rw [← AlgEquiv.mul_apply q'.out q'.out⁻¹, mul_inv_cancel]; exact this, fun σ => h2 (σ * q'.out⁻¹)⟩
      have a1 := (residue_eq_iff_valuation_sub_lt_one₆ s _ _).1 (DFunLike.congr_fun e (⟨_, hb⟩ : B0))
      have a2 : s.valuation (q.out (q'.out⁻¹ b) - (q'.out * q'.out⁻¹) b) < 1 := a1
      rwa [mul_inv_cancel] at a2
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientGroup.eq_iff_div_mem.2 (by rwa [div_eq_mul_inv])
  have hl := (linearIndependent_monoidHom B0 (IsLocalRing.ResidueField s)).comp φ hφ
  by_contra hc
  push Not at hc
  refine one_ne_zero (Fintype.linearIndependent_iff.1 hl (fun _ => 1) ?_ 1)
  ext b
  simp only [one_smul, Finset.sum_apply, Function.comp_apply, Pi.zero_apply]
  have := (residue_eq_iff_valuation_sub_lt_one₆ s (∑ q : GK K ⧸ H, ⟨q.out b, b.2.2 q.out⟩) 0).2 (by simpa using hc b b.2.1 b.2.2)
  rw [map_sum, map_zero] at this
  exact this
end

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
