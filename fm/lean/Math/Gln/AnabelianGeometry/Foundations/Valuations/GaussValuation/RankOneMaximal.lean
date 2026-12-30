import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Statements
noncomputable section
open Classical Polynomial
namespace PadicSections.G.RankOneValuationMaximal
open PadicSections.B PadicSections.V IsLocalRing

theorem algebraMap_mem_of_rankOne_of_notMem {Ω E : Type} [Field Ω] [Field E] [Algebra Ω E] {u : ValuationSubring Ω} (hC : ClosedRk1 Ω u)
    (W : ValuationSubring E) (hu : ∀ c ∈ u, algebraMap Ω E c ∈ W) (c : Ω) (hc : c ∉ u)
    (hcW : algebraMap Ω E c ∈ W) (d : Ω) : algebraMap Ω E d ∈ W := by
  by_cases hd : d ∈ u
  · exact hu d hd
  have hd0 : d ≠ 0 := fun h => hd (h ▸ u.zero_mem)
  have hc0 : c ≠ 0 := fun h => hc (h ▸ u.zero_mem)
  have hdi : d⁻¹ ∈ u := (u.mem_or_inv_mem d).resolve_left hd
  have hci : c⁻¹ ∈ u := (u.mem_or_inv_mem c).resolve_left hc
  have hx0 : (⟨d⁻¹, hdi⟩ : u) ≠ 0 := by
    intro h; apply inv_ne_zero hd0; exact congrArg Subtype.val h
  have hym : (⟨c⁻¹, hci⟩ : u) ∈ maximalIdeal u := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hU
    obtain ⟨v, hv⟩ := hU
    apply hc
    have h2 := congrArg Subtype.val (v.inv_mul)
    rw [hv] at h2
    have h3 : (((v⁻¹ : uˣ) : u) : Ω) * c⁻¹ = 1 := by simpa using h2
    have hcv : c = (((v⁻¹ : uˣ) : u) : Ω) := by
      field_simp at h3; exact h3.symm
    rw [hcv]; exact ((v⁻¹ : uˣ) : u).2
  obtain ⟨n, hn⟩ := hC.2.2.2.2 _ hx0 _ hym
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp hn
  have he' : e.1 * d⁻¹ = (c⁻¹) ^ n := by
    have := congrArg Subtype.val he
    simpa using this
  have hdd : d = e.1 * c ^ n := by
    field_simp at he'
    rw [he', mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hc0, one_pow, mul_one]
  rw [hdd, map_mul, map_pow]
  exact W.mul_mem _ _ (hu _ e.2) (W.pow_mem hcW n)

end PadicSections.G.RankOneValuationMaximal
