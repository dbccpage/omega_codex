import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Tate

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine

variable {p : ℕ} [Fact p.Prime]

theorem norm_sub_lt_trans {x y z : ℂ_[p]} (h : ‖x - y‖ < 1) (h' : ‖y - z‖ < 1) : ‖x - z‖ < 1 := by
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')

theorem exists_teichmuller {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    ∃ ζ, (ζ = 0 ∨ ∃ m ≠ 0, ζ ^ m = 1) ∧ ‖x - ζ‖ < 1 := by
  obtain ⟨z, near⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt x one_pos
  have hz : ‖z‖ ≤ 1 := by
    simpa using (dist_triangle_max 0 x z).trans (max_le (by simpa using hx) near.le)
  rw [dist_eq_norm] at near
  rcases hz.lt_or_eq with h | h
  · exact ⟨0, .inl rfl, norm_sub_lt_trans near (by simpa using h)⟩
  obtain ⟨m, hm, ζ, hζ, near'⟩ := Density.UnramifiedDescent.exists_teichmuller h
  refine ⟨algebraMap _ _ ζ, .inr ⟨m, by rintro rfl; simp at hm, by rw [← map_pow, hζ, map_one]⟩,
    norm_sub_lt_trans near ?_⟩
  rwa [← norm_algebraMap' ℂ_[p], map_sub] at near'

theorem norm_commutator_lt {ι : ℂ ≃+* ℂ_[p]} {σ τ : ℂ ≃+* ℂ} (hσ : Count.IsLocal ι σ)
    (hτ : Count.IsLocal ι τ) {x : ℂ} (hx : ‖ι x‖ ≤ 1) : ‖ι (σ (τ x)) - ι (τ (σ x))‖ < 1 := by
  obtain ⟨ζ, hζ, near⟩ := ι.surjective.exists.1 (exists_teichmuller hx)
  have comm : σ (τ ζ) = τ (σ ζ) := by
    obtain h | ⟨m, hm, h⟩ := hζ
    · simp [ι.map_eq_zero_iff.1 h]
    have : NeZero m := ⟨hm⟩
    have root : ζ ^ m = 1 := ι.injective (by simpa using h)
    obtain ⟨a, (ha : σ ζ = ζ ^ a)⟩ := map_rootsOfUnity_eq_pow_self σ (rootsOfUnity.mkOfPowEq ζ root)
    obtain ⟨b, (hb : τ ζ = ζ ^ b)⟩ := map_rootsOfUnity_eq_pow_self τ (rootsOfUnity.mkOfPowEq ζ root)
    simp only [ha, hb, map_pow, pow_right_comm]
  refine norm_sub_lt_trans (y := ι (σ (τ ζ))) ?_ ?_
  · simpa only [← map_sub, hσ _, hτ _] using near
  · rw [comm, norm_sub_rev]
    simpa only [← map_sub, hσ _, hτ _] using near

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
