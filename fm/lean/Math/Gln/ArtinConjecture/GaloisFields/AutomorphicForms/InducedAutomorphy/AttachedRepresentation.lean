import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
set_option autoImplicit false
open scoped NumberField
open NumberField DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.StepWeightsRepresentation
variable {p : ℕ} [Fact p.Prime]

theorem nodup_stepW (b κ : ℕ) (hκ : 0 < κ) : (stepWeights b κ).Nodup := by
  unfold stepWeights
  refine Multiset.Nodup.map_on ?_ (Finset.Icc (-(b : ℤ)) b).nodup
  intro x _ y _ h
  have hk : (κ : ℤ) ≠ 0 := by exact_mod_cast hκ.ne'
  exact mul_right_cancel₀ hk h

theorem exists_j (K : Fld) (ι : Ql p ≃+* ℂ) (τ : K →+* ℂ) :
    ∃ j : Qb →+* Ql p, ι.toRingHom.comp (j.comp (algebraMap K Qb)) = τ := by
  let _ : Algebra K (Ql p) := (ι.symm.toRingHom.comp τ).toAlgebra
  have _ : Module.IsTorsionFree K (Ql p) :=
    Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
      rcases eq_or_ne r 0 with hr | hr
      · exact Or.inl hr
      · right; rwa [Algebra.smul_def, mul_eq_zero, or_iff_right (by simpa using hr)] at h
  refine ⟨(IsAlgClosed.lift : Qb →ₐ[K] Ql p).toRingHom, ?_⟩
  ext x
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  show ι (ι.symm (τ x)) = τ x
  simp

theorem satAE_of_attached {K : Fld} [NumberField K] {n : ℕ} {ι : Ql p ≃+* ℂ} {φ : RamanujanSelberg.G K n → ℂ} {e : ℤ}
    {ρ : Rep p n} (h : RegularReciprocity.St.AttachedAlmostEverywhere ι φ e ρ) : RegularReciprocity.St.HasSatakeAlmostEverywhere φ := by
  obtain ⟨B, hB⟩ := h
  rw [RegularReciprocity.St.HasSatakeAlmostEverywhere, Filter.eventually_cofinite]
  refine (Set.Finite.biUnion (s := ((B.filter Nat.Prime : Finset ℕ) : Set ℕ)) (Finset.finite_toSet _)
    (t := fun ℓ => {v : RamanujanSelberg.Pl K | v.asIdeal ∣ Ideal.span {(ℓ : 𝓞 K)}})
    fun ℓ hℓ => Ideal.finite_factors ?_).subset ?_
  · have hℓ' : ℓ.Prime := (Finset.mem_filter.1 hℓ).2
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hℓ'.ne_zero
  · intro v hv
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    by_contra hne
    push_neg at hne
    apply hv
    have hinj : Function.Injective (algebraMap (𝓞 K) Zb) := FaithfulSMul.algebraMap_injective _ _
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal
      (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
    have hoff : Off B Q := by
      intro ℓ hℓB hℓp hℓQ
      refine hne ℓ (by simp [hℓB, hℓp]) ?_
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← hQv, Ideal.mem_comap]
      simpa using hℓQ
    obtain ⟨a, ha, -⟩ := hB Q v hQ hoff hQv.symm
    exact ⟨a, ha⟩

theorem regAlgTw_of_wt {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) (f : RamanujanSelberg.Form K) (e : ℤ) (b κ : ℕ) (hκ : 0 < κ)
    (hw : RegularReciprocity.St.Wt ι f.φ e (fun _ => stepWeights b κ)) : UnitaryTraceFormula.RegAlgTw f e := by
  intro τ
  obtain ⟨j, rfl⟩ := exists_j K ι τ
  refine ⟨_, hw j, ?_, ?_⟩
  · refine (nodup_stepW b κ hκ).map_on ?_
    intro x _ y _ h
    have : (x : ℂ) = y := by linear_combination -h
    exact_mod_cast this
  · intro z hz
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨-m, by push_cast; ring⟩

theorem belongs_of (hR : RegularReciprocity.St.ReciprocityCompatibleEverywhere) {K : Fld} [NumberField K] [IsCMField K] (ι : Ql p ≃+* ℂ)
    (f : RamanujanSelberg.Form K) (e : ℤ) (he : e = (f.n : ℤ) - 1) (ρ : Rep p f.n) (hra : UnitaryTraceFormula.RegAlgTw f e)
    (hsat : RegularReciprocity.St.HasSatakeAlmostEverywhere f.φ) (hrep : IsRep K ρ) (hss : RegularReciprocity.St.IsSemisimpleOver K ρ) (hatt : RegularReciprocity.St.AttachedAlmostEverywhere ι f.φ e ρ) :
    ArtinGalois.Aut.Belongs ι f ρ := by
  have hs : ((1 : ℂ) - (f.n : ℂ) + (e : ℂ)) / 2 = 0 := by rw [he]; push_cast; ring
  refine ⟨hsat, hrep, hss, fun a ε r hL v σ i hloc hov => ⟨fun hpv => ?_, fun hpv => ?_⟩⟩
  · have := hR.2.2.1 p K ι f e (Or.inr inferInstance) hra hsat ρ hrep hss hatt a ε r hL v σ i hloc.2 hov hpv
    rwa [hs] at this
  · have := hR.1.2.1 p K ι f e (Or.inr inferInstance) hra hsat ρ hrep hss hatt a ε r hL v σ i hloc.2 hov hpv
    rwa [hs] at this

end ArtinGaloisProofs.StepWeightsRepresentation
