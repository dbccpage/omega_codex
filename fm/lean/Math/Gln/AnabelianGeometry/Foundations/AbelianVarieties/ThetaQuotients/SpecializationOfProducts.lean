import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements

noncomputable section

namespace PadicSections.G.FixedIntegerCombinations

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem fx_intLinearCombination (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) {n : ℕ} (v : Fin n → ℤ)
    (Y : Fin n → T.M) (hY : ∀ j, T.IsFixedOverSubfield L (Y j)) : T.IsFixedOverSubfield L (T.intLinearCombination v Y) := by
  intro σ hσ
  unfold ThetaVarietyData.intLinearCombination
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : σ • (v j • Y j) = v j • (σ • Y j) := by
    simpa using map_zsmul (DistribSMul.toAddMonoidHom T.M σ) (v j) (Y j)
  rw [h1, hY j σ hσ]

theorem isRationalPoint_mono_field (T : ThetaVarietyData K Ω) {L L' : IntermediateField K Ω} (h : L ≤ L') {X : T.M}
    (hX : T.IsFixedOverSubfield L X) : T.IsFixedOverSubfield L' X := fun σ hσ => hX σ (fun c hc => hσ c (h hc))

theorem fx_finCons (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) {r : ℕ} {X : T.M} {B : Fin r → T.M}
    (hX : T.IsFixedOverSubfield L X) (hB : ∀ j, T.IsFixedOverSubfield L (B j)) : ∀ j, T.IsFixedOverSubfield L ((Fin.cons X B : Fin (r + 1) → T.M) j) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa using hX
  · simpa using hB i

theorem pointField_le_of_isRationalPoint (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω)
    (hfix : ∀ a : Ω, (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ a = a) → a ∈ L)
    (h5f : ∀ X (σ : Ω ≃ₐ[K] Ω), σ • X - X ∈ T.Λ → ∀ a ∈ T.fl X, σ a = a)
    {X : T.M} (hX : T.IsFixedOverSubfield L X) : T.fl X ≤ L := by
  intro a ha
  refine hfix a fun σ hσ => h5f X σ ?_ a ha
  rw [hX σ hσ, sub_self]; exact T.Λ.zero_mem

theorem to_mul (s : Sp Ω) {a b a' b' : Ω} (h : s.SpecializesTo₂ a b) (h' : s.SpecializesTo₂ a' b') :
    s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨ha', rfl⟩ := h'
  exact ⟨mul_mem ha ha', map_mul s.ρ ⟨_, ha⟩ ⟨_, ha'⟩⟩

theorem to_one (s : Sp Ω) : s.SpecializesTo₂ 1 1 := ⟨one_mem _, map_one s.ρ⟩

theorem to_inv (s : Sp Ω) {a b : Ω} (h : s.SpecializesTo₂ a b) (hb : b ≠ 0) : s.SpecializesTo₂ a⁻¹ b⁻¹ := by
  obtain ⟨ha, rfl⟩ := h
  have := s.loc
  obtain ⟨u, hu⟩ := isUnit_of_map_unit s.ρ ⟨a, ha⟩ (isUnit_iff_ne_zero.2 hb)
  have h1 : (((u⁻¹ : s.wˣ) : s.w) : Ω) * a = 1 := by
    have := congrArg (fun z : s.w => (z : Ω)) (u.inv_mul)
    rw [hu] at this
    simpa using this
  have h2 : (((u⁻¹ : s.wˣ) : s.w) : Ω) = a⁻¹ := eq_inv_of_mul_eq_one_left h1
  refine ⟨h2 ▸ ((u⁻¹ : s.wˣ) : s.w).2, ?_⟩
  have h3 : s.ρ ((u⁻¹ : s.wˣ) : s.w) * s.ρ ⟨a, ha⟩ = 1 := by
    rw [← map_mul, ← hu, Units.inv_mul, map_one]
  rw [← eq_inv_of_mul_eq_one_left h3]
  congr 1
  exact Subtype.ext h2.symm

theorem to_zpow (s : Sp Ω) {a b : Ω} (h : s.SpecializesTo₂ a b) (n : ℤ) (hn : b ≠ 0 ∨ 0 ≤ n) :
    s.SpecializesTo₂ (a ^ n) (b ^ n) := by
  have hpow : ∀ m : ℕ, s.SpecializesTo₂ (a ^ m) (b ^ m) := by
    intro m
    induction m with
    | zero => simpa using to_one s
    | succ m ih => rw [pow_succ, pow_succ]; exact to_mul s ih h
  rcases n with m | m
  · simpa using hpow m
  · rcases hn with hb | hn
    · rw [zpow_negSucc, zpow_negSucc]
      exact to_inv s (hpow (m + 1)) (pow_ne_zero _ hb)
    · exact absurd hn (by omega)

theorem to_fprod (s : Sp Ω) {ι : Type} (S : Finset ι) (a b : ι → Ω)
    (h : ∀ v ∈ S, s.SpecializesTo₂ (a v) (b v)) : s.SpecializesTo₂ (∏ v ∈ S, a v) (∏ v ∈ S, b v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using to_one s
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact to_mul s (h x (Finset.mem_insert_self _ _))
      (ih fun v hv => h v (Finset.mem_insert_of_mem hv))

theorem to_prod (s : Sp Ω) {ι : Type} (ν : ι →₀ ℤ) (a b : ι → Ω)
    (h : ∀ v ∈ ν.support, s.SpecializesTo₂ (a v) (b v) ∧ (b v ≠ 0 ∨ 0 ≤ ν v)) :
    s.SpecializesTo₂ (ν.prod fun v n => a v ^ n) (ν.prod fun v n => b v ^ n) :=
  to_fprod s _ _ _ fun v hv => to_zpow s (h v hv).1 _ (h v hv).2

theorem to_self (s : Sp Ω) (L : IntermediateField K Ω) (hs : s.IsSpecializationOver L) {a : Ω} (ha : a ∈ L) :
    s.SpecializesTo₂ a a := hs a ha

end PadicSections.G.FixedIntegerCombinations
