import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.Statement
noncomputable section
namespace PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction
open PadicSections.G.SectionDatumSenTheory PadicSections.G.ArtinSchreierPicard.FrobeniusLiftStatement Polynomial

variable {l : ℕ} [Fact l.Prime]

theorem lt_add {x y : ℂ_[l]} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max x y) (max_lt hx hy)

theorem pw {a b : ℂ_[l]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (q : ℕ) : ‖a ^ q - b ^ q‖ < 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : a ^ (q + 1) - b ^ (q + 1) = a * (a ^ q - b ^ q) + (a - b) * b ^ q := by ring
    rw [e]
    apply lt_add
    · rw [norm_mul]
      calc ‖a‖ * ‖a ^ q - b ^ q‖ ≤ 1 * ‖a ^ q - b ^ q‖ := by gcongr
        _ < 1 := by simpa using ih
    · rw [norm_mul, norm_pow]
      calc ‖a - b‖ * ‖b‖ ^ q ≤ ‖a - b‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hb
        _ < 1 := by simpa using h

theorem teich (hRS : UnitHasCoprimePowerCongruentOne) (c : ℂ_[l]) (hc : ‖c‖ ≤ 1) :
    ∃ ζ : ℂ_[l], (ζ = 0 ∨ ∃ n, 0 < n ∧ ¬ l ∣ n ∧ ζ ^ n = 1) ∧ ‖c - ζ‖ < 1 := by
  by_cases h : ‖c‖ < 1
  · exact ⟨0, Or.inl rfl, by simpa using h⟩
  have h1 : ‖c‖ = 1 := le_antisymm hc (not_lt.mp h)
  obtain ⟨m, hm0, hml, hcm⟩ := hRS l c h1
  haveI : NeZero ((m : ℕ) : ℂ_[l]) := ⟨by exact_mod_cast hm0.ne'⟩
  obtain ⟨θ, hθ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[l] m
  have e := congrArg (Polynomial.eval c) (X_pow_sub_one_eq_prod hm0 hθ)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at e
  by_contra hne
  push Not at hne
  have : (1 : ℝ) ≤ ‖c ^ m - 1‖ := by
    rw [e, norm_prod]
    calc (1 : ℝ) = ∏ _ζ ∈ nthRootsFinset m (1 : ℂ_[l]), (1 : ℝ) := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        intro ζ hζ
        have hz : ζ ^ m = 1 := (mem_nthRootsFinset hm0 (1 : ℂ_[l])).mp hζ
        exact hne ζ (Or.inr ⟨m, hm0, hml, hz⟩)
  linarith

theorem norm_root {ζ : ℂ_[l]} {n : ℕ} (hn : 0 < n) (h : ζ ^ n = 1) : ‖ζ‖ = 1 := by
  have : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp this

theorem pow_map (σ : ℂ_[l] ≃+* ℂ_[l]) {n : ℕ} (hn : 0 < n) : ∃ a : ℕ, ∀ x : ℂ_[l], x ^ n = 1 → σ x = x ^ a := by
  haveI : NeZero ((n : ℕ) : ℂ_[l]) := ⟨by exact_mod_cast hn.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨θ, hθ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[l] n
  have hs : (σ θ) ^ n = 1 := by rw [← map_pow, hθ.pow_eq_one, map_one]
  obtain ⟨a, -, ha⟩ := hθ.eq_pow_of_pow_eq_one hs
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨i, -, hi⟩ := hθ.eq_pow_of_pow_eq_one hx
  rw [← hi, map_pow, ← ha, ← pow_mul, ← pow_mul, mul_comm]

theorem iso_inv {σ : Au l} (h : Iso σ) : Iso σ⁻¹ := fun z => by
  have := h (σ⁻¹ z)
  rw [show σ (σ⁻¹ z) = z from σ.apply_symm_apply z] at this
  exact this.symm

theorem comm_root (σ σ' : Au l) {n : ℕ} (hn : 0 < n) {ζ : ℂ_[l]} (hζ : ζ ^ n = 1) :
    (σ * σ' * σ⁻¹ * σ'⁻¹) ζ = ζ := by
  obtain ⟨a, ha⟩ := pow_map σ hn
  obtain ⟨b, hb⟩ := pow_map σ' hn
  set y := σ⁻¹ (σ'⁻¹ ζ) with hy
  have hy1 : y ^ n = 1 := by
    rw [hy, ← map_pow, ← map_pow, hζ, map_one, map_one]
  have hyb : (y ^ b) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hy1, one_pow]
  have hya : (y ^ a) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hy1, one_pow]
  have h1 : σ (σ' y) = σ' (σ y) := by
    rw [hb y hy1, ha _ hyb, ha y hy1, hb _ hya, ← pow_mul, ← pow_mul, mul_comm]
  have h2 : σ' (σ y) = ζ := by
    rw [hy]; show σ' (σ (σ.symm (σ'.symm ζ))) = ζ
    rw [σ.apply_symm_apply, σ'.apply_symm_apply]
  show σ (σ' y) = ζ
  rw [h1, h2]

theorem part2 (hRS : UnitHasCoprimePowerCongruentOne) : ∀ σ σ' : Au l, Iso σ → Iso σ' → ∀ c : ℂ_[l], ‖c‖ ≤ 1 →
    ‖(σ * σ' * σ⁻¹ * σ'⁻¹) c - c‖ < 1 := by
  intro σ σ' hs hs' c hc
  obtain ⟨ζ, hz, hcz⟩ := teich hRS c hc
  have hfix : (σ * σ' * σ⁻¹ * σ'⁻¹) ζ = ζ := by
    rcases hz with rfl | ⟨n, hn, -, hn1⟩
    · exact map_zero _
    · exact comm_root σ σ' hn hn1
  have hiso : Iso (σ * σ' * σ⁻¹ * σ'⁻¹) := fun z => by
    show ‖σ (σ' (σ⁻¹ (σ'⁻¹ z)))‖ = ‖z‖
    rw [hs, hs', iso_inv hs, iso_inv hs']
  have e : (σ * σ' * σ⁻¹ * σ'⁻¹) c - c = (σ * σ' * σ⁻¹ * σ'⁻¹) (c - ζ) + (ζ - c) := by
    rw [map_sub, hfix]; ring
  rw [e]
  apply lt_add
  · rw [hiso]; exact hcz
  · rw [norm_sub_rev]; exact hcz

theorem part1 (hRS : UnitHasCoprimePowerCongruentOne) (hFU : FrobeniusLiftOnRootsOfUnity) : ∀ k : FinitePadicSubfield l, ∃ (σ : Au l) (f : ℕ), 0 < f ∧ IsIsometryFixingField k σ ∧
    ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ f‖ < 1 := by
  intro k
  obtain ⟨σ, f, hf, hk, hσ⟩ := hFU l k
  refine ⟨σ, f, hf, hk, fun c hc => ?_⟩
  obtain ⟨ζ, hz, hcz⟩ := teich hRS c hc
  have hq : 0 < l ^ f := pow_pos (Fact.out : l.Prime).pos f
  have hζσ : σ ζ = ζ ^ l ^ f := by
    rcases hz with rfl | ⟨n, hn, hnl, hn1⟩
    · rw [map_zero, zero_pow hq.ne']
    · exact hσ ζ n hn hnl hn1
  have hζ1 : ‖ζ‖ ≤ 1 := by
    rcases hz with rfl | ⟨n, hn, -, hn1⟩
    · simp
    · exact (norm_root hn hn1).le
  have e : σ c - c ^ l ^ f = σ (c - ζ) + (ζ ^ l ^ f - c ^ l ^ f) := by
    rw [map_sub, hζσ]; ring
  rw [e]
  apply lt_add
  · rw [hk.1]; exact hcz
  · exact pw hζ1 hc (by rw [norm_sub_rev]; exact hcz) _

theorem glue (hRS : UnitHasCoprimePowerCongruentOne) (hFU : FrobeniusLiftOnRootsOfUnity) : FrobeniusLiftExists₂ := fun l _ => ⟨part1 hRS hFU, part2 hRS⟩

end PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction
