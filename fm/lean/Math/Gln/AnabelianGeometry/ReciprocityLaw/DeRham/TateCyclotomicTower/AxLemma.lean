import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.AxLemma.Induction
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.TateCyclotomicTower.AlmostEtale

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Tate

variable {p : ℕ} [hp : Fact p.Prime] {ε : ℝ}

theorem exists_algebraMap_near (F : Type) {E : Type} [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharZero F] [NormedField E] [Algebra F E]
    [IsAlgClosed E] [Algebra.IsAlgebraic F E] (hF : ∀ y, ‖algebraMap F E y‖ = ‖y‖)
    (hE : ‖(p : E)‖ = (p : ℝ)⁻¹) (x : E) (hε : 0 ≤ ε) (hx : ∀ g : E ≃ₐ[F] E, ‖g x - x‖ ≤ ε) :
    ∃ y, ‖x - algebraMap F E y‖ ≤ p ^ 2 * ε := by
  have hnorm (z : E) : ‖z‖ = spectralNorm F E z :=
    spectralNorm_unique_field_norm_ext (f := NormedField.toAbsoluteValue E) hF z
  rw [← map_natCast (algebraMap F E), hF] at hE
  simp only [hnorm] at hx ⊢
  obtain ⟨y, hy⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma.ax_exists_spectralNorm_sub_algebraMap_le_of_conj_le hp.out hE _ x rfl ε hx
  refine ⟨y, hy.trans (mul_le_mul_of_nonneg_right ?_ hε)⟩
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (one_lt_prime p).le (AbsoluteGrothendieck.PadicPeriodAnalysis.AxLemma.axExponent_le_two _ _)

theorem exists_mem_near {E : Type} [NormedField E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E]
    [IsAlgClosed E] [Algebra.IsAlgebraic ℚ_[p] E] (L : IntermediateField ℚ_[p] E)
    [FiniteDimensional ℚ_[p] L] (x : E) (hε : 0 ≤ ε)
    (hx : ∀ g : E ≃ₐ[ℚ_[p]] E, (∀ z ∈ L, g z = z) → ‖g x - x‖ ≤ ε) :
    ∃ y ∈ L, ‖x - y‖ ≤ p ^ 2 * ε := by
  have : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  have : IsUltrametricDist L := ⟨fun a b c => IsUltrametricDist.dist_triangle_max a.1 b.1 c.1⟩
  have hE : ‖(p : E)‖ = (p : ℝ)⁻¹ := by
    rw [← Padic.norm_p, ← norm_algebraMap' E (p : ℚ_[p]), map_natCast]
  obtain ⟨y, hy⟩ := exists_algebraMap_near (↥L) (E := E) (fun _ => rfl) hE x hε
    fun g => hx (g.restrictScalars ℚ_[p]) fun z hz => g.commutes ⟨z, hz⟩
  exact ⟨y, y.2, hy⟩

theorem exists_openSubgroup (x : PadicAlgCl p) (hε : 0 ≤ ε) :
    ∃ G : OpenSubgroup (LocalGroup p), ∀ g, g ∈ G ↔ ‖g x - x‖ ≤ ε := by
  have hfix (g : LocalGroup p) (hg : g x = x) : ‖g x - x‖ ≤ ε := by rwa [hg, sub_self, norm_zero]
  have hdiv (g : LocalGroup p) (hg : ‖g x - x‖ ≤ ε) (h : LocalGroup p) (hh : ‖h x - x‖ ≤ ε) :
      ‖(g * h⁻¹) x - x‖ ≤ ε := by
    rw [← norm_conj (g * h⁻¹), map_sub, ← AlgEquiv.mul_apply, inv_mul_cancel_right] at hh
    simpa only [sub_sub_sub_cancel_left] using norm_sub_le_of_le hg hh
  exact ⟨⟨.ofDiv {g : LocalGroup p | ‖g x - x‖ ≤ ε} ⟨1, hfix 1 rfl⟩ hdiv,
    Subgroup.isOpen_mono (H₁ := (openStabilizer x).1) hfix (openStabilizer x).isOpen⟩, fun _ => .rfl⟩

theorem exists_fixed_near (x : PadicAlgCl p) (hε : 0 ≤ ε) :
    ∃ y, ‖x - y‖ ≤ p ^ 2 * ε ∧ ∀ g : LocalGroup p, ‖g x - x‖ ≤ ε → g y = y := by
  obtain ⟨G, hG⟩ := exists_openSubgroup x hε
  obtain ⟨L, _, hL, hU⟩ := exists_fixedField G
  simp only [hG] at hL hU
  obtain ⟨y, hy, hxy⟩ := exists_mem_near L x hε hU
  exact ⟨y, hxy, (hL y).1 hy⟩

theorem le_prime_sq_mul (hε : 0 ≤ ε) : ε ≤ p ^ 2 * ε :=
  le_mul_of_one_le_left hε (one_le_pow₀ (one_lt_prime p).le)

theorem exists_algebraic_fixed_near (z : ℂ_[p]) (hε : 0 < ε) :
    ∃ y : PadicAlgCl p, ‖z - y‖ ≤ p ^ 2 * ε ∧ ∀ g, ‖act g z - z‖ ≤ ε → g y = y := by
  obtain ⟨x, hx⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt z hε
  rw [dist_eq_norm] at hx
  obtain ⟨y, hy, hfix⟩ := exists_fixed_near x hε.le
  simp_rw [norm_sub_rev x, ← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub] at hy hfix
  refine ⟨y, by simpa using norm_sub_le_of_le (hx.le.trans (le_prime_sq_mul hε.le)) hy,
    fun g hg => hfix g ?_⟩
  refine (congrArg (‖·‖) ?_).trans_le
    (norm_sub_le_of_le hg (norm_sub_le_of_le ((norm_act g _).trans_le hx.le) hx.le))
  rw [map_sub, act_coe]
  ring

theorem exists_eq_coe (G : OpenSubgroup (LocalGroup p)) (z : ℂ_[p]) (hz : ∀ g ∈ G, act g z = z) :
    ∃ x : PadicAlgCl p, z = x := by
  obtain ⟨L, _, hL, -⟩ := exists_fixedField G
  let f := ((IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp L.val).toLinearMap
  suffices z ∈ LinearMap.range f from this.elim fun x hx => ⟨x, hx.symm⟩
  refine (LinearMap.range f).closed_of_finiteDimensional.closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hlt⟩ := exists_pos_mul_lt hε (p ^ 2)
  obtain ⟨y, hy, hfix⟩ := exists_algebraic_fixed_near z hδ
  exact ⟨y, ⟨⟨y, (hL y).2 fun g hg => hfix g (by simp [hz g hg, hδ.le])⟩, rfl⟩,
    (dist_eq_norm _ _).trans_lt (hy.trans_lt hlt)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Tate
