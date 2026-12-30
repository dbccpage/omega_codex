import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Steps

set_option autoImplicit false

open scoped MatrixGroups Topology UpperHalfPlane
open Filter

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Transport

variable {l q : ℕ} [Fact l.Prime] [Fact q.Prime]

abbrev toRat : SL(2, ℤ) →* SL(2, ℚ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)

def integersAway (l : ℕ) : Subring ℚ where
  carrier := {x | ∃ (n : ℕ) (m : ℤ), (l : ℚ) ^ n * x = m}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  neg_mem' := fun ⟨n, m, h⟩ => ⟨n, -m, by simp [h]⟩
  add_mem' := fun ⟨n, m, h⟩ ⟨n', m', h'⟩ =>
    ⟨n + n', l ^ n' * m + l ^ n * m', by push_cast [← h, ← h']; ring⟩
  mul_mem' := fun ⟨n, m, h⟩ ⟨n', m', h'⟩ => ⟨n + n', m * m', by push_cast [← h, ← h']; ring⟩

theorem exists_intCast {x : ℚ} (hx : x ∈ integersAway l) (h : ‖(x : ℚ_[l])‖ ≤ 1) : ∃ m : ℤ, m = x := by
  obtain ⟨n, m, hm⟩ := hx
  obtain ⟨k, rfl⟩ : (l : ℤ) ^ n ∣ m := by
    rw [← Padic.norm_int_le_pow_iff_dvd, ← Rat.cast_intCast, ← hm]
    push_cast
    rw [norm_mul, Padic.norm_p_pow]
    exact mul_le_of_le_one_right (by positivity) h
  exact ⟨k, by simpa [(Fact.out : l.Prime).ne_zero] using hm.symm⟩

theorem exists_eq_toRat_mul {χ ψ : SL(2, ℚ)} (hχ : IsIntegralAway l χ) (hψ : IsIntegralAway l ψ)
    (h : ∀ a b, ‖toPadic l (χ * ψ⁻¹) a b‖ ≤ 1) : ∃ γ, χ = toRat γ * ψ := by
  have hinv (a b) : ψ⁻¹ a b ∈ integersAway l := by
    have hψ : ∀ a b, ψ a b ∈ integersAway l := hψ
    fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_two, hψ]
  have hmem (a b) : (χ * ψ⁻¹) a b ∈ integersAway l := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    exact sum_mem fun c _ => (integersAway l).mul_mem (hχ a c) (hinv c b)
  choose m hm using fun a b => exists_intCast (hmem a b) (h a b)
  refine ⟨⟨Matrix.of m, ?_⟩, mul_inv_eq_iff_eq_mul.1
    (Matrix.SpecialLinearGroup.ext _ _ fun a b => (hm a b).symm)⟩
  have hdet := (χ * ψ⁻¹).2
  simp only [Matrix.det_fin_two, ← hm] at hdet
  rw [Matrix.det_fin_two]
  exact_mod_cast hdet

theorem continuous_entry {F : Type} [CommRing F] [TopologicalSpace F] (a b : Fin 2) :
    Continuous fun m : SL(2, F) => m a b :=
  Continuous.matrix_elem continuous_subtype_val a b

variable {j : ℂ →+* ℂ_[q]} {u : SL(2, ℚ_[l])} {M : SL(2, ℂ_[q])}

theorem exists_ultrafilter (h : IsSymmetry j u M) : ∃ L : Ultrafilter SL(2, ℚ),
    Tendsto (toPadic l) L (𝓝 u) ∧ (∀ᶠ χ in L, IsIntegralAway l χ) ∧
      ∀ k f, IsFormOver (integersAt j) k f → ∀ᶠ χ in L, ActsAs j χ M k f := by
  let F := ⨅ f : {f : ℤ × (ℍ → ℂ) // IsFormOver (integersAt j) f.1 f.2},
    𝓟 {χ | ActsAs j χ M f.1.1 f.1.2}
  have : (comap (toPadic l) (𝓝 u) ⊓ F ⊓ 𝓟 {χ | IsIntegralAway l χ}).NeBot := by
    rw [((((𝓝 u).basis_sets.comap _).inf (hasBasis_iInf_principal_finite _)).inf_principal _).neBot_iff]
    rintro ⟨U, s⟩ ⟨hU, hs⟩
    obtain ⟨χ, h₁, h₂, h₃⟩ := h.2 _ (hs.image Subtype.val) (Set.forall_mem_image.2 fun f _ => f.2) U hU
    exact ⟨χ, ⟨h₂, Set.mem_iInter₂.2 fun f hf => h₃ _ ⟨f, hf, rfl⟩⟩, h₁⟩
  obtain ⟨L, hL⟩ := exists_ultrafilter_iff.2 this
  simp only [F, le_inf_iff, le_iInf_iff, le_principal_iff] at hL
  exact ⟨L, tendsto_iff_comap.2 hL.1.1, hL.2, fun k f hf => hL.1.2 ⟨(k, f), hf⟩⟩

theorem eventually_congruent {L : Ultrafilter SL(2, ℚ)} (hu : Tendsto (toPadic l) L (𝓝 u))
    (hl : ∀ᶠ χ in L, IsIntegralAway l χ) {N : ℕ} (hN : N ≠ 0) :
    ∀ᶠ χ in L, ∀ᶠ χ' in L, ∃ γ ∈ CongruenceSubgroup.Gamma N, χ = toRat γ * χ' := by
  have : NeZero N := ⟨hN⟩
  have hopen {m : SL(2, ℚ_[l])} (hm : ∀ a b, ‖m a b‖ ≤ 1) : ∀ᶠ m' in 𝓝 m, ∀ a b, ‖m' a b‖ ≤ 1 := by
    simp only [eventually_all, ← mem_closedBall_zero_iff] at hm ⊢
    exact fun a b => (continuous_entry a b).continuousAt.eventually_mem
      ((IsUltrametricDist.isOpen_closedBall _ one_ne_zero).mem_nhds (hm a b))
  obtain ⟨ψ, hψ, hnear⟩ := (hl.and ((hu.inv.const_mul u).eventually (hopen fun a b => by
    rw [mul_inv_cancel]; fin_cases a <;> fin_cases b <;> simp))).exists
  have h : ∀ᶠ χ in L, ∃ c : SL(2, ZMod N), ∃ γ : SL(2, ℤ),
      Matrix.SpecialLinearGroup.map (Int.castRingHom _) γ = c ∧ χ = toRat γ * ψ := by
    filter_upwards [hl, (hu.mul_const _).eventually (hopen hnear)] with χ hχ h
    obtain ⟨γ, hγ⟩ := exists_eq_toRat_mul hχ hψ (by rwa [map_mul, map_inv])
    exact ⟨_, γ, rfl, hγ⟩
  obtain ⟨c, hc⟩ := Ultrafilter.eventually_exists_iff.1 h
  filter_upwards [hc] with χ ⟨γ, hγ, e⟩
  filter_upwards [hc] with χ' ⟨γ', hγ', e'⟩
  refine ⟨γ * γ'⁻¹, ?_, by rw [e, e', map_mul, map_inv]; group⟩
  rw [CongruenceSubgroup.Gamma_mem', map_mul, map_inv, hγ, hγ', mul_inv_cancel]

end MainClauses.AnabelianReciprocity.ProP.Seeds.Transport
