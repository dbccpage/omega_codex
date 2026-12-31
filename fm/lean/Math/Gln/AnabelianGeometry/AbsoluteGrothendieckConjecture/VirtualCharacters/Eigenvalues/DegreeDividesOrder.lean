import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Eigenvalues.CentralElement
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues

set_option autoImplicit false

theorem scalar_integral {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (hd : 0 < d) (c : ℂ)
    (hc : ∑ g, (ρ g⁻¹).trace • ρ g = c • (1 : Matrix (Fin d) (Fin d) ℂ)) : IsIntegral ℤ c := by
  classical
  let R := integralClosure ℤ ℂ
  have hχ : ∀ g, (ρ g).trace ∈ R := fun g =>
    trace_integral _ Fintype.card_pos (rep_pow_card ρ g)
  let N : Submodule R (Matrix (Fin d) (Fin d) ℂ) := Submodule.span R (Set.range ρ)
  have hNfg : N.FG := Submodule.fg_span (Set.finite_range _)
  have hN0 : N ≠ ⊥ := by
    intro h
    have h1 : ρ 1 ∈ N := Submodule.subset_span ⟨1, rfl⟩
    rw [h, Submodule.mem_bot, map_one] at h1
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact one_ne_zero h1
  have hEN : ∀ m ∈ N, (∑ g, (ρ g⁻¹).trace • ρ g) * m ∈ N := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun g _ => ?_
      rw [Matrix.smul_mul, ← map_mul]
      exact N.smul_mem (⟨_, hχ g⁻¹⟩ : R) (Submodule.subset_span ⟨g * k, rfl⟩)
    | zero => rw [Matrix.mul_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [Matrix.mul_add]; exact N.add_mem hx hy
    | smul r x _ hx => rw [Matrix.mul_smul]; exact N.smul_mem r hx
  have hcR : IsIntegral R c := by
    refine isIntegral_of_smul_mem_submodule N hN0 hNfg c fun m hm => ?_
    have : c • m = (∑ g, (ρ g⁻¹).trace • ρ g) * m := by rw [hc, Matrix.smul_mul, Matrix.one_mul]
    rw [this]
    exact hEN m hm
  exact isIntegral_trans (A := R) c hcR

theorem deg_of (hS : SchurLemmaMatrix) (hO : IrreducibleCharactersOrthonormal) : IrreducibleDegreeDvdCard := by
  intro G _ _ d ρ hρ
  have hd : 0 < d := hρ.1
  obtain ⟨c, hc⟩ := hS G d ρ (∑ g, (ρ g⁻¹).trace • ρ g) hρ (central_comm ρ)
  have hcd : c * d = Fintype.card G := by
    rw [← central_trace hO ρ hρ, hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
  have hint := scalar_integral ρ hd c hc
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hcq : c = algebraMap ℚ ℂ ((Fintype.card G : ℚ) / d) := by
    have : c = (Fintype.card G : ℂ) / d := by rw [eq_div_iff hd0]; exact hcd
    rw [this]; simp
  have hq : IsIntegral ℤ ((Fintype.card G : ℚ) / d) :=
    (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp (by rw [← hcq]; exact hint)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have hyq : (y : ℚ) * d = Fintype.card G := by
    rw [← eq_div_iff (by exact_mod_cast hd.ne')]; simpa using hy
  have hyz : y * d = Fintype.card G := by exact_mod_cast hyq
  exact Int.natCast_dvd_natCast.mp ⟨y, by rw [← hyz, mul_comm]⟩

end AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues
