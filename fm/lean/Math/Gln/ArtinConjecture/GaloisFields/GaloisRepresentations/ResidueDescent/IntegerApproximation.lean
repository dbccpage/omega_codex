import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.NoetherDeuringDescent
variable {p : ℕ} [Fact p.Prime]

theorem closedE (E : Cf p) [FiniteDimensional ℚ_[p] E] : IsClosed (E : Set (Ql p)) := by
  have : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule E.toSubalgebra) := ‹FiniteDimensional ℚ_[p] E›
  exact Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule E.toSubalgebra)

theorem mem_padicIntegers_iff_norm_le_one₆ (z : Ql p) : z ∈ Ol p ↔ ‖z‖ ≤ 1 := by
  show Valued.v z ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe]
  rfl

theorem norm_p : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.valuation_p p
  have : ‖(p : Ql p)‖ = ((Valued.v (p : Ql p) : NNReal) : ℝ) := rfl
  rw [this, h]
  simp

theorem mem_integers_iff_mem_and_norm_le_one (E : Cf p) (z : Ql p) : z ∈ OE E ↔ z ∈ E ∧ ‖z‖ ≤ 1 := by
  rw [← mem_padicIntegers_iff_norm_le_one₆]
  exact Iff.rfl

theorem mem_integers_of_approx (E : Cf p) [FiniteDimensional ℚ_[p] E] (z : Ql p)
    (h : ∀ j : ℕ, ∃ o ∈ OE E, ‖z - o‖ ≤ ((p : ℝ)⁻¹) ^ j) : z ∈ OE E := by
  rw [mem_integers_iff_mem_and_norm_le_one]
  refine ⟨?_, ?_⟩
  · show z ∈ (E : Set (Ql p))
    rw [← (closedE E).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
    obtain ⟨o, ho, hzo⟩ := h j
    exact ⟨o, ((mem_integers_iff_mem_and_norm_le_one E o).1 ho).1, by rw [dist_eq_norm]; linarith⟩
  · obtain ⟨o, ho, hzo⟩ := h 0
    have h1 : ‖o‖ ≤ 1 := ((mem_integers_iff_mem_and_norm_le_one E o).1 ho).2
    have h2 : ‖z - o‖ ≤ 1 := by simpa using hzo
    have := IsUltrametricDist.norm_add_le_max (z - o) o
    rw [sub_add_cancel] at this
    exact this.trans (max_le h2 h1)

theorem sub_mem_span (E : Cf p) (o r : OE E) (j : ℕ) (h : ‖(o : Ql p) - r‖ ≤ ((p : ℝ)⁻¹) ^ j) :
    o - r ∈ Ideal.span {(p : OE E) ^ j} := by
  have hp0 : (p : Ql p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set q : Ql p := ((o : Ql p) - r) / (p : Ql p) ^ j with hq
  have hqE : q ∈ E := by
    have ho : (o : Ql p) ∈ E := ((mem_integers_iff_mem_and_norm_le_one E o).1 o.2).1
    have hr : (r : Ql p) ∈ E := ((mem_integers_iff_mem_and_norm_le_one E r).1 r.2).1
    exact div_mem (sub_mem ho hr) (pow_mem (natCast_mem E p) j)
  have hqn : ‖q‖ ≤ 1 := by
    rw [hq, norm_div, norm_pow, norm_p]
    have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ j := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    rw [div_le_one hpos]; exact h
  have hqO : q ∈ OE E := (mem_integers_iff_mem_and_norm_le_one E q).2 ⟨hqE, hqn⟩
  refine Ideal.mem_span_singleton'.2 ⟨⟨q, hqO⟩, ?_⟩
  apply Subtype.ext
  simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
  rw [hq, div_mul_cancel₀ _ (pow_ne_zero _ hp0)]
  rfl

end ArtinGaloisProofs.NoetherDeuringDescent
