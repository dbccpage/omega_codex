import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.Defs

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {k : IntermediateField ℚ_[p] ℂ_[p]}
theorem exists_basis_norm_le_one_repr {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] (σ : L →+* ℂ_[p]) (T : Set L) (hT : T.Finite) (h : ∀ x ∈ T, ‖σ x‖ ≤ 1) :
    ∃ ω : Module.Basis (Fin (Module.finrank F L)) F L, (∀ a, ‖σ (ω a)‖ ≤ 1) ∧ ∀ x ∈ T, ∀ a, ‖σ (algebraMap F L (ω.repr x a))‖ ≤ 1 := by
  classical
  have hpC : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hr : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends,
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
    exact (PadicAlgCl.norm_extends p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
  have hpF : (p : F) ≠ 0 := by
    intro h0; apply hpC
    have := congrArg (fun c : F => σ (algebraMap F L c)) h0
    simpa using this
  have hinj : ∀ c : F, c ≠ 0 → 0 < ‖σ (algebraMap F L c)‖ := by
    intro c hc
    rw [norm_pos_iff, map_ne_zero, map_ne_zero]
    exact hc
  let b := Module.finBasis F L
  let C : ℝ := ∑ i, ‖σ (b i)‖ + 1
  have hC0 : 0 < C := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC0) hr
  let u : Fin (Module.finrank F L) → Fˣ := fun _ => Units.mk0 ((p : F) ^ m) (pow_ne_zero _ hpF)
  let b0 := b.unitsSMul u
  have hb0 : ∀ i, ‖σ (b0 i)‖ ≤ 1 := by
    intro i
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, Algebra.smul_def, map_mul, norm_mul]
    simp only [u, Units.val_mk0, map_pow, map_natCast, norm_pow]
    have hbi : ‖σ (b i)‖ ≤ C := by
      have := Finset.single_le_sum (f := fun j => ‖σ (b j)‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ i)
      simp only [C]
      linarith
    calc ‖(p : ℂ_[p])‖ ^ m * ‖σ (b i)‖ ≤ C⁻¹ * C :=
          mul_le_mul hm.le hbi (norm_nonneg _) (inv_pos.mpr hC0).le
      _ = 1 := inv_mul_cancel₀ hC0.ne'
  let S : Set L := T ∪ Set.range b0
  have hS : S.Finite := hT.union (Set.finite_range _)
  haveI : Finite S := hS.to_subtype
  have hSle : ∀ y ∈ S, ‖σ y‖ ≤ 1 := by
    rintro y (hy | ⟨i, rfl⟩)
    · exact h y hy
    · exact hb0 i
  let f : (Fin (Module.finrank F L) → S) → ℝ :=
    fun v => ‖σ (algebraMap F L (b.det (fun i => (v i : L))))‖
  let v0 : Fin (Module.finrank F L) → S := fun i => ⟨b0 i, Or.inr ⟨i, rfl⟩⟩
  haveI : Nonempty (Fin (Module.finrank F L) → S) := ⟨v0⟩
  obtain ⟨v, hv⟩ := Finite.exists_max f
  have hdet0 : b.det (⇑b0) ≠ 0 :=
    ((b.is_basis_iff_det).mp ⟨b0.linearIndependent, b0.span_eq⟩).ne_zero
  have hfv : 0 < f v := lt_of_lt_of_le (hinj _ hdet0) (hv v0)
  have hdet : b.det (fun i => (v i : L)) ≠ 0 := by
    intro h0
    have : f v = 0 := by simp only [f, h0, map_zero, norm_zero]
    linarith
  obtain ⟨hli, hsp⟩ := (b.is_basis_iff_det).mpr (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨Module.Basis.mk hli hsp.ge, ?_, ?_⟩
  · intro a
    rw [Module.Basis.mk_apply]
    exact hSle _ (v a).2
  · intro x hx a
    rw [← Module.Basis.coord_apply]
    have key := congrArg (fun φ => φ x) (b.det_smul_mk_coord_eq_det_update hli hsp.ge a)
    simp only [LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply,
      AlternatingMap.coe_multilinearMap] at key
    have hup : f (Function.update v a ⟨x, Or.inl hx⟩) ≤ f v := hv _
    have hupeq : (fun i => ((Function.update v a ⟨x, Or.inl hx⟩ i : S) : L)) =
        Function.update (fun i => (v i : L)) a x := by
      funext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    simp only [f, hupeq, ← key, map_mul, norm_mul] at hup
    have hpos := hinj _ hdet
    nlinarith [norm_nonneg (σ (algebraMap F L ((Module.Basis.mk hli hsp.ge).coord a x)))]
end MumfordTateTateForms.LU
