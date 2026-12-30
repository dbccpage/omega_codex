import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.PadicComplexIsomorphism
open Cardinal

theorem mk_le_continuum_of_denseRange {X : Type} {Y : Type} [TopologicalSpace Y] [T2Space Y] [FrechetUrysohnSpace Y]
    [Nonempty Y] {i : X → Y} (hi : DenseRange i) (hX : #X ≤ 𝔠) : #Y ≤ 𝔠 := by
  have hs : Function.Surjective fun s : ℕ → X => Filter.limUnder Filter.atTop fun k => i (s k) := by
    intro y
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hi y)
    choose s hs using hu
    exact ⟨s, Filter.Tendsto.limUnder_eq (by simpa [hs] using hlim)⟩
  calc #Y ≤ #(ℕ → X) := mk_le_of_surjective hs
    _ = #X ^ (ℵ₀ : Cardinal) := by simp
    _ ≤ 𝔠 ^ (ℵ₀ : Cardinal) := power_le_power_right hX
    _ = 𝔠 := continuum_power_aleph0

variable (p : ℕ) [Fact p.Prime]

theorem mk_padic_le : #ℚ_[p] ≤ 𝔠 :=
  mk_le_continuum_of_denseRange (Padic.denseRange_ratCast p)
    ((Cardinal.mk_le_aleph0 (α := ℚ)).trans aleph0_le_continuum)

theorem mk_padicAlgCl_le : #(PadicAlgCl p) ≤ 𝔠 :=
  (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
    (max_le (mk_padic_le p) aleph0_le_continuum)

theorem mk_padicComplex : #ℂ_[p] = 𝔠 :=
  le_antisymm (mk_le_continuum_of_denseRange UniformSpace.Completion.denseRange_coe (mk_padicAlgCl_le p))
    (continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p])

variable {p} in
theorem exists_iota : Nonempty (ℂ_[p] ≃+* ℂ) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [mk_padicComplex]; exact aleph0_lt_continuum)
    (Cardinal.eq.mp (by rw [mk_padicComplex, mk_complex]))

end ArtinAllFieldsProofs.PadicComplexIsomorphism
