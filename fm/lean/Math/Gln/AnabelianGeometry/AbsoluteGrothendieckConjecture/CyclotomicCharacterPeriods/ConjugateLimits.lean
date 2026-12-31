import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.IntermediateStatements

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial IntermediateField Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem ringHom_map_aeval_int {R S : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S]
    (f : R →+* S) (x : R) (P : ℤ[X]) : f (aeval x P) = aeval (f x) P := by
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ R)) (algebraMap ℤ S)]

theorem norm_algebraMap_padicAlgCl (x : PadicAlgCl p) : ‖algebraMap (PadicAlgCl p) ℂ_[p] x‖ = ‖x‖ := by
  rw [← PadicComplex.coe_eq, PadicComplex.norm_extends]

theorem continuous_algebraMap_padicAlgCl : Continuous (algebraMap (PadicAlgCl p) ℂ_[p]) :=
  (AddMonoidHomClass.isometry_of_norm _ norm_algebraMap_padicAlgCl).continuous

theorem aeval_int_mem_adjoin_simple (ζ : PadicAlgCl p) (P : ℤ[X]) : aeval ζ P ∈ ℚ_[p]⟮ζ⟯ := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using add_mem hf hg
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact mul_mem (by simp) (pow_mem (mem_adjoin_simple_self _ _) _)

theorem conjugateLimitFamily_holds : conjugateLimitFamily p := by
  intro ζ Y Y' ρ hρ hY hN
  choose P hP using hN
  set c : ℕ → PadicAlgCl p := fun N => aeval ζ (P N) with hc
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans ((hP 1 1).trans (pow_one ρ).le)
  have hg : ∀ (g : padicAbsGaloisGroup p) (N : ℕ), g (c N) = aeval (g ζ) (P N) := fun g N =>
    ringHom_map_aeval_int (g : PadicAlgCl p →+* PadicAlgCl p) ζ (P N)
  have h1 : ∀ N : ℕ, ‖Y' 1 - algebraMap (PadicAlgCl p) ℂ_[p] (c N) * Y 1‖ ≤ ρ ^ N := by
    intro N
    have h := hP N 1
    rwa [AlgEquiv.one_apply] at h
  have hY0 : 0 < ‖Y 1‖ := norm_pos_iff.2 hY
  have hd : ∀ n m N : ℕ, N ≤ n → N ≤ m → dist (c n) (c m) ≤ 2 * ρ ^ N / ‖Y 1‖ := by
    intro n m N hn hm
    rw [dist_eq_norm, ← norm_algebraMap_padicAlgCl, map_sub, le_div_iff₀ hY0, ← norm_mul, sub_mul]
    have e : algebraMap (PadicAlgCl p) ℂ_[p] (c n) * Y 1 - algebraMap (PadicAlgCl p) ℂ_[p] (c m) * Y 1
        = (Y' 1 - algebraMap (PadicAlgCl p) ℂ_[p] (c m) * Y 1) -
          (Y' 1 - algebraMap (PadicAlgCl p) ℂ_[p] (c n) * Y 1) := by ring
    rw [e]
    calc _ ≤ ‖Y' 1 - algebraMap (PadicAlgCl p) ℂ_[p] (c m) * Y 1‖ +
          ‖Y' 1 - algebraMap (PadicAlgCl p) ℂ_[p] (c n) * Y 1‖ := norm_sub_le _ _
      _ ≤ ρ ^ m + ρ ^ n := add_le_add (h1 m) (h1 n)
      _ ≤ ρ ^ N + ρ ^ N := add_le_add (pow_le_pow_of_le_one hρ0 hρ.le hm)
          (pow_le_pow_of_le_one hρ0 hρ.le hn)
      _ = 2 * ρ ^ N := by ring
  have hρN : Tendsto (fun N : ℕ => ρ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ
  have hb : Tendsto (fun N : ℕ => 2 * ρ ^ N / ‖Y 1‖) atTop (𝓝 0) := by
    have h := (hρN.const_mul 2).div_const ‖Y 1‖
    rwa [mul_zero, zero_div] at h
  have hcs : CauchySeq c := cauchySeq_of_le_tendsto_0 _ hd hb
  have hint : IsIntegral ℚ_[p] ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have hfd : FiniteDimensional ℚ_[p] ℚ_[p]⟮ζ⟯ := adjoin.finiteDimensional hint
  have hfd' : FiniteDimensional ℚ_[p]
      (Subalgebra.toSubmodule (ℚ_[p]⟮ζ⟯).toSubalgebra) := hfd
  have hsc := Submodule.complete_of_finiteDimensional
    (Subalgebra.toSubmodule (ℚ_[p]⟮ζ⟯).toSubalgebra)
  obtain ⟨c0, hc0s, hlim⟩ := cauchySeq_tendsto_of_isComplete hsc
    (fun N => aeval_int_mem_adjoin_simple ζ (P N)) hcs
  refine ⟨c0, hc0s, fun g => ?_⟩
  have hgl : Tendsto (fun N : ℕ => ‖Y' g - algebraMap (PadicAlgCl p) ℂ_[p] (g (c N)) * Y g‖)
      atTop (𝓝 ‖Y' g - algebraMap (PadicAlgCl p) ℂ_[p] (g c0) * Y g‖) := by
    have hcont : Continuous fun x : PadicAlgCl p => algebraMap (PadicAlgCl p) ℂ_[p] (g x) :=
      continuous_algebraMap_padicAlgCl.comp (isometry_bar g).continuous
    exact (tendsto_const_nhds.sub (((hcont.tendsto c0).comp hlim).mul_const (Y g))).norm
  have hbd : ∀ N : ℕ, ‖Y' g - algebraMap (PadicAlgCl p) ℂ_[p] (g (c N)) * Y g‖ ≤ ρ ^ N := by
    intro N
    rw [hg]
    exact hP N g
  have h0 := le_of_tendsto_of_tendsto' hgl hρN hbd
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
