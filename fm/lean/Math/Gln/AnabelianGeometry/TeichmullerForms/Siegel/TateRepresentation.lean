import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Moduli

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology Galois

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
  {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ}

theorem IsThetaNull.exists_finset_similitude (h : IsThetaNull ψ ϑ) (N : ℕ) :
    ∃ S : Finset ℂ, ↑S ⊆ Set.range ϑ ∪ Set.range ψ ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ S, σ x = x) →
      ∃ (ν : ℤ_[p]ˣ) (ρ : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]), IsSimilitude ν ρ ∧
        (∀ i j, (p : ℤ_[p]) ^ N ∣ (ρ - 1) i j) ∧ (∀ t, σ (ψ t) = ψ ((ν : ℤ_[p]) * t)) ∧
        ∀ y, σ (ϑ y) = ϑ (act ρ y) := by
  classical
  obtain ⟨τ, w, H⟩ := h
  obtain ⟨ν, hw, hψ⟩ := H.marking
  have hp := NeZero.pos p
  by_cases h0 : ϑ = 0
  · refine ⟨{e (1 / (p ^ N : ℕ))}, ?_, fun σ hσ => ⟨_, _, isSimilitude_diagonal _, ?_, map_character H σ, by simp [h0]⟩⟩
    · rw [Finset.coe_singleton, Set.singleton_subset_iff]
      refine .inr ⟨((ν⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((1 / p ^ N : ℚ) : ℚ_[p]), ?_⟩
      rw [hψ, ← mul_assoc, ← PadicInt.coe_mul, ν.mul_inv, PadicInt.coe_one, one_mul,
        stdChar_ratCast ⟨N, 1, by simp [hp.ne']⟩]
      simp
    · have : (p : ℤ_[p]) ^ N ∣ padicCyclotomic p σ - 1 := by
        simpa [padicCyclotomic] using
          map_dvd (toPadic p) ((cyclotomic_spec (σ := σ) (pow_pos hp N) (k := 1)).1 (by simpa using hσ))
      rintro (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij, this]
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 h0
  obtain ⟨M, -, hM⟩ := (hasBasis_congr 1).eventually_iff.1
    (((isLocallyConstant_of_hasPeriod H).comp_continuous (continuous_act_left y₀)).eventually_eq 1)
  obtain ⟨T, hT, hmod, hfix⟩ := exists_moduli H.mem (q := p ^ N * p ^ M) (by positivity)
  have hX : (Set.range ϑ ∪ Set.range ψ).Countable := (countable_range_of_hasPeriod H).union
    ((Algebraic.countable ℚ ℂ).mono (Set.range_subset_iff.2 (isAlgebraic_character H)))
  obtain ⟨S, hS, agree⟩ := exists_finset_agree hX hT fun t ht =>
    (hmod t ht).isAlgebraic H h0 (countable_closure hX) fun y => Subfield.subset_closure (.inl ⟨y, rfl⟩)
  refine ⟨insert (ϑ y₀) S, by simp [Set.insert_subset_iff, hS], fun σ hσ => ?_⟩
  rw [Finset.forall_mem_insert] at hσ
  obtain ⟨α, hα, hαT⟩ := agree σ hσ.2
  obtain ⟨u, hu, hu₁⟩ := hfix α hαT
  obtain ⟨c, hc⟩ := hu.act_eq H h0
  have hs := (hw.inv.mul (hu.isSimilitude p)).mul hw
  have hρ := hu₁.conj hw.isUnit
  generalize w⁻¹ * u.map (toPadic p) * w = ρ at hc hs hρ
  simp only [fun y => hα _ (.inl ⟨y, rfl⟩)] at hc
  have h₁ : ϑ (act ρ y₀) = ϑ y₀ := (hM (hρ.of_dvd (dvd_mul_left ..))).trans (by simp [act_identity])
  obtain rfl : c = 1 := (right_eq_mul₀ hy₀).1 (by simpa only [hσ.1, h₁] using hc y₀)
  exact ⟨padicCyclotomic p α, ρ, by simpa using hs, fun i j => by simpa using hρ.of_dvd (dvd_mul_right ..) i j,
    fun t => by rw [← hα _ (.inr ⟨t, rfl⟩), map_character H], by simpa using hc⟩

theorem IsThetaNull.eq_one_of_act (h : IsThetaNull ψ ϑ) (h0 : ϑ ≠ 0) {ρ : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}
    (hρ : ∀ i j, (p : ℤ_[p]) ^ 2 ∣ (ρ - 1) i j) {c : ℂ} (hc : ∀ y, ϑ (act ρ y) = c * ϑ y) : ρ = 1 :=
  eq_of_act h h0 (.refl 1) (fun i j => by simpa using hρ i j) (c := c) fun y => (hc y).trans (by simp [act_identity])

variable (p n) in
theorem tateRepresentation : TateRepresentation p n := by
  intro ι ψ ϑ h
  by_cases h0 : ϑ = 0
  · exact ⟨fun _ => 1, tendsto_const_nhds, by simp [h0]⟩
  have key (N : ℕ) : ∀ᶠ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ in 𝓝 1,
      ∃ ρ, Congr (p ^ N) ρ 1 ∧ ∀ y, σ (ϑ y) = ϑ (act ρ y) := by
    obtain ⟨S, hS, k⟩ := h.exists_finset_similitude N
    obtain ⟨τ, w, H⟩ := h
    have (z) (hz : z ∈ S) : ∃ x, ι x = z := by
      obtain ⟨y, rfl⟩ | ⟨t, rfl⟩ := hS hz
      exacts [⟨_, rfl⟩, (isAlgebraic_iff_mem_range ι).1 (isAlgebraic_character H t)]
    choose! x hx using this
    filter_upwards [S.eventually_all.2 fun z _ => eventually_fixed (x z)] with σ hσ
    obtain ⟨α, hα⟩ := exists_extension ι σ
    obtain ⟨-, ρ, -, h₁, -, h₂⟩ := k α fun z hz => by rw [← hx z hz, hα, hσ z hz]
    exact ⟨ρ, fun i j => by simpa using h₁ i j, fun y => ι.injective ((hα _).symm.trans (h₂ y))⟩
  obtain ⟨ρ, hρ⟩ := (key 2).choice
  refine ⟨ρ, (hasBasis_congr 1).tendsto_right_iff.2 fun N _ => ?_, hρ.mono fun _ => And.right⟩
  filter_upwards [hρ, key (N + 2)] with σ hσ ⟨ρ', h₁, h₂⟩
  obtain rfl : ρ' = ρ σ := eq_of_act h (by simpa [funext_iff] using h0) hσ.1
    (h₁.of_dvd (pow_dvd_pow p (by omega))) (c := 1) fun y => by simp [← h₂, hσ.2]
  exact h₁.of_dvd (pow_dvd_pow p (by omega))

end MainClauses.AnabelianReciprocity.Forms.Siegel
