import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.Ring
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FrobeniusLiftSlice
namespace ArtinSoluble.R.SliceRing
open IsLocalRing
variable {p : ℕ} [Fact p.Prime] {d : ℕ} (A : SliceRing p d)

instance charP_residueField : CharP (ResidueField A.Λ) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    simpa only [map_natCast] using (residue_eq_zero_iff _).2 A.p_mem_maximalIdeal)

theorem axis_residue_bijective : Function.Bijective
    (((Ideal.Quotient.factor A.𝔓_le).comp A.axis).comp MvPowerSeries.C : A.𝔽 →+* ResidueField A.Λ) := by
  let g : MvPowerSeries (Fin d) A.𝔽 →+* ResidueField A.Λ := (Ideal.Quotient.factor A.𝔓_le).comp A.axis
  have hg : g.Finite := (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective _)).comp A.axis_finite
  have := Ideal.bot_isMaximal (K := ResidueField A.Λ)
  have hk := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' g hg.to_isIntegral ⊥)
  have he : g = (g.comp MvPowerSeries.C).comp MvPowerSeries.constantCoeff := RingHom.ext fun f => by
    have : f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈ maximalIdeal _ := by
      simp [MvPowerSeries.isUnit_iff_constantCoeff]
    rw [← hk] at this
    simpa [sub_eq_zero] using this
  rw [he] at hg
  exact IsAlgClosed.ringHom_bijective_of_isIntegral (g.comp MvPowerSeries.C) hg.of_comp_finite.to_isIntegral

instance isAlgClosed_residueField : IsAlgClosed (ResidueField A.Λ) :=
  IsAlgClosed.of_ringEquiv A.𝔽 _ (RingEquiv.ofBijective _ A.axis_residue_bijective)

theorem exists_principal : ∃ (A' : SliceRing p d) (_ : A'.Principal) (_ : CA.HasBigCM A'.Λ)
    (f : A.Λ →ₐ[ℤ_[p]] A'.Λ) (h : A'.𝔓.comap f.toRingHom = A.𝔓), Function.Injective f ∧ IsLocalHom f.toRingHom ∧
      (Ideal.quotientMap A'.𝔓 f.toRingHom h.ge).comp A.axis₀ = A'.axis₀ ∧
      Function.Surjective (residue A'.Λ ∘ f) := by
  obtain ⟨Λ', _, _, hB, f, hl, u, hi, hr, hu, hc, hn, hf, -, -⟩ :=
    CA.exists_goodSlice p A.Λ A.𝔓 A.height_eq A.p_mem
  have : (Ideal.span {u}).IsPrime := (Ideal.span_singleton_prime hu.ne_zero).2 hu
  have : CharZero Λ' := charZero_of_injective_ringHom hi
  let _ : Algebra ℤ_[p] Λ' := (f.comp (algebraMap _ _)).toAlgebra
  refine ⟨{
      Λ := Λ', 𝔓 := Ideal.span {u}, 𝔽 := A.𝔽
      height_eq := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hu.ne_zero) hu.not_unit
      p_mem := by simpa using hc.ge A.p_mem
      axis := (Ideal.quotientMap _ f hc.ge).comp A.axis
      axis_injective := (Ideal.quotientMap_injective' (H := hc.ge) hc.le).comp A.axis_injective
      axis_finite := RingHom.Finite.comp (.of_comp_finite (f := Ideal.Quotient.mk A.𝔓) hf) A.axis_finite },
    ?_, hB, ⟨f, fun _ => rfl⟩, hc, hi, hl, rfl, hr.2.comp residue_surjective⟩
  first | exact ⟨u, rfl, hn⟩ | exact ⟨u, rfl, hn, hB⟩

end ArtinSoluble.R.SliceRing
