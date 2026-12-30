import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.BranchCycleArgument
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.GeneratorAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.RootsOfUnity

namespace AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] [IsAlgClosure (RatFunc K) Ω] in
theorem map_eq_mul_of_pow_eq_pow {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : γ ∈ Geo K Ω) {M : ℕ} (hM : 0 < M) {r s η : Ω} (hr0 : r ≠ 0)
    (h : s ^ M = r ^ M) (hr : γ r = η * r) : γ s = η * s := by
  have h1 : (s / r) ^ M = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hr0)]
  have h2 := hγ _ (isAlgebraic_of_pow_eq_one₂ hM h1)
  have e : s = s / r * r := (div_mul_cancel₀ _ hr0).symm
  rw [e, map_mul, h2, hr]; ring

omit [CharZero K] [IsAlgClosure (RatFunc K) Ω] in
theorem exists_kummer_character_of_root {M : ℕ} (hM : 0 < M) {r : Ω} (hr0 : r ≠ 0) (hf : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, γ (r ^ M) = r ^ M) :
    ∃ χ : Geo K Ω →* Ωˣ, ∀ γ : Geo K Ω, (γ : Ω ≃ₐ[RatFunc K] Ω) r = χ γ * r := by
  have hp : ∀ γ : Ω ≃ₐ[RatFunc K] Ω, (γ r / r) ^ M = 1 := fun γ => by
    rw [div_pow, ← map_pow, hf, div_self (pow_ne_zero _ hr0)]
  let χ : Geo K Ω →* Ω :=
    { toFun := fun γ => (γ : Ω ≃ₐ[RatFunc K] Ω) r / r
      map_one' := div_self hr0
      map_mul' := fun a b => by
        have h1 := a.2 _ (isAlgebraic_of_pow_eq_one₂ hM (hp b))
        rw [map_div₀] at h1
        have h2 : (a : Ω ≃ₐ[RatFunc K] Ω) r ≠ 0 := (_root_.map_ne_zero _).2 hr0
        rw [Subgroup.coe_mul, AlgEquiv.mul_apply, ← h1]
        field_simp }
  exact ⟨χ.toHomUnits, fun γ => (div_mul_cancel₀ _ hr0).symm⟩

theorem exists_rootSystem_of_numberField (k : Type) [Field k] [NumberField k] {L : Type} [Field L] [IsAlgClosed L] [Algebra k L] :
    ∃ ζ : ℕ+ → L, Sys ζ := by
  obtain ⟨ε, h⟩ := exists_compatible_primitiveRoots_numberField k
  let j : Kb k →ₐ[k] L := IsAlgClosed.lift
  exact ⟨fun M => j (ε M), fun M => (h.1 M).map_of_injective j.toRingHom.injective,
    fun M N => by rw [← map_pow, h.2]⟩

include K in
theorem exists_primitiveRootSystem : ∃ ζ : ℕ+ → Ω, Sys ζ := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  exact exists_rootSystem_of_numberField ℚ

theorem generator_acts_on_root_by_primitiveRoot {m : ℕ} {y : Fin m → K} {δ : Fin (m + 1) → Geo K Ω} (hy : Function.Injective y) (h : IsInertiaGeneratingTuple K y δ)
    (c : Fin m) {M : ℕ} (hM : 0 < M) {η : Ω} (hη0 : η ≠ 0)
    (hs : ∀ s : Ω, s ^ M = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ →
      (δ (Fin.last m) : Ω ≃ₐ[RatFunc K] Ω) s = η * s)
    {r : Ω} (hr : r ^ M = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c)) :
    (δ c.castSucc : Ω ≃ₐ[RatFunc K] Ω) r = η * r ∧ ∀ l : ℕ, η ^ l = 1 → M ∣ l := by
  have := IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)
  have hal : IsAlgebraic K (algebraMap K Ω (y c)) := isAlgebraic_algebraMap _
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hM.ne'] at hr
    exact X_sub_ne_zero_of_isAlgebraic hal hr.symm
  obtain ⟨χ, hχ⟩ := exists_kummer_character_of_root (K := K) hM hr0 fun γ => by rw [hr, map_sub, AlgEquiv.commutes, cl_K]
  have hv : ∀ (γ : Geo K Ω) (u : Ω), (γ : Ω ≃ₐ[RatFunc K] Ω) r = u * r → (χ γ : Ω) = u := fun γ u e =>
    mul_right_cancel₀ hr0 ((hχ γ).symm.trans e)
  have h1 : ∀ γ : Geo K Ω, (γ : Ω ≃ₐ[RatFunc K] Ω) r = r → χ γ = 1 := fun γ e =>
    Units.ext (hv γ 1 (e.trans (one_mul r).symm))
  have hA : Adm K y χ.ker := by
    refine ⟨inferInstance, ?_, ?_⟩
    · have e : (χ.ker : Set (Geo K Ω)) = Subtype.val ⁻¹' {γ : Ω ≃ₐ[RatFunc K] Ω | γ r = r} :=
        Set.ext fun γ => ⟨fun e => (hχ γ).trans (by rw [show χ γ = 1 from e, Units.val_one, one_mul]), h1 γ⟩
      rw [e]
      exact ((ge_ev_lc r).isOpen_fiber r).preimage continuous_subtype_val
    · rintro γ ⟨O, a, hO, ha, hI⟩
      exact h1 γ (ac_fixF hO hal (ha c) hI hM hr)
  obtain ⟨hp, hg⟩ := h.2.2 _ hA
  obtain ⟨OI, hOI, hII⟩ := h.2.1
  have hl := hv _ _ (ac_inf hOI hM hη0 hII hs hal hr)
  have ho : ∀ c' : Fin m, c' ≠ c → χ (δ c'.castSucc) = 1 := fun c' hc => by
    obtain ⟨O, hO, hI⟩ := h.1 c'
    exact h1 _ (ac_fixF hO hal (fun e => hc (hy ((algebraMap K Ω).injective e))) hI hM hr)
  rw [MonoidHom.mem_ker, map_list_prod, List.map_ofFn, List.prod_ofFn, Fin.prod_univ_castSucc] at hp
  simp only [Function.comp] at hp
  rw [Finset.prod_eq_single c (fun c' _ hc => ho c' hc) (by simp)] at hp
  have hc : (χ (δ c.castSucc) : Ω) = η := by
    have e := congrArg Units.val hp
    simp only [Units.val_mul, Units.val_one, hl] at e
    exact (mul_inv_eq_one₀ hη0).1 e
  refine ⟨by rw [hχ, hc], fun l hl1 => ?_⟩
  have ht : ∀ γ : Geo K Ω, γ ∈ ((powMonoidHom l).comp χ).ker := fun γ => by
    have hγ : γ ∈ Subgroup.closure (Set.range δ) ⊔ χ.ker := hg ▸ Subgroup.mem_top γ
    refine (sup_le ((Subgroup.closure_le _).2 ?_) fun g e => ?_ : _ ≤ ((powMonoidHom l).comp χ).ker) hγ
    · rintro _ ⟨i, rfl⟩
      show χ (δ i) ^ l = 1
      refine Fin.lastCases ?_ (fun c' => ?_) i
      · exact Units.ext (by rw [Units.val_pow_eq_pow_val, hl, inv_pow, hl1, inv_one, Units.val_one])
      · by_cases e : c' = c
        · exact Units.ext (by rw [Units.val_pow_eq_pow_val, e, hc, hl1, Units.val_one])
        · rw [ho c' e, one_pow]
    · show χ g ^ l = 1
      rw [show χ g = 1 from e, one_pow]
  obtain ⟨ζ, hζ⟩ := exists_primitiveRootSystem (K := K) (Ω := Ω)
  obtain ⟨O, hO, -⟩ := h.1 c
  obtain ⟨ν, hν, hνr⟩ := ge_gen K Ω O _ ⟨M, hM⟩ _ hO (hζ.1 ⟨M, hM⟩)
  have e : χ ⟨ν, hν.1⟩ ^ l = 1 := ht ⟨ν, hν.1⟩
  have e' := congrArg Units.val e
  rw [Units.val_pow_eq_pow_val, hv ⟨ν, hν.1⟩ _ (hνr r hr), Units.val_one] at e'
  exact (hζ.1 ⟨M, hM⟩).dvd_of_pow_eq_one l e'

end
end AbsoluteGrothendieck.PuncturedLineGroup.IsRestrictionAlongEmbedding
