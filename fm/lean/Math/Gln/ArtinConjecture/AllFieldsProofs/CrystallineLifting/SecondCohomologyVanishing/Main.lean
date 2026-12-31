import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.LocalInvariant
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.PowerSeriesValues
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.SecondCohomologyVanishing.InverseLimit
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath.FiniteModuleSecondCohomology
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open scoped ArtinAllFields.EF.MC.Annihilation
variable {p : ℕ} [Fact p.Prime]

def padicIntToFieldIntegers (E : PField p) : ℤ_[p] →+* IntegerSubring₂ E :=
  RingHom.codRestrict ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom) (IntegerSubring₂ E) fun a =>
    ⟨E.algebraMap_mem _, (norm_algebraMap' _ _).trans_le a.2⟩

theorem finite_res (E : PField p) [FiniteDimensional ℚ_[p] E] : Finite (IntegralPowerSeries₄ E ⧸ maximalIdeal (IntegralPowerSeries₄ E)) := by
  let f : IntegralPowerSeries₄ E →+* ResidueField (IntegerSubring₂ E) := (residue (IntegerSubring₂ E)).comp PowerSeries.constantCoeff
  have s : Function.Surjective f := residue_surjective.comp fun x => ⟨PowerSeries.C x, PowerSeries.constantCoeff_C x⟩
  rw [← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f s)]
  exact Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective s).symm.toEquiv

theorem p_mem (E : PField p) [FiniteDimensional ℚ_[p] E] : (p : IntegralPowerSeries₄ E) ∈ maximalIdeal (IntegralPowerSeries₄ E) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro h
  have h'' := h.map (PowerSeries.constantCoeff (R := IntegerSubring₂ E))
  obtain ⟨u, hu⟩ := h''
  have e : ((u : IntegerSubring₂ E) : PadicAlgCl p) * ((↑u⁻¹ : IntegerSubring₂ E) : PadicAlgCl p) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  have e' := congrArg norm e
  rw [norm_mul, norm_one, hu, map_natCast, Subring.coe_natCast,
    ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p] at e'
  have l := (↑u⁻¹ : IntegerSubring₂ E).2.2
  have hp1 : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  nlinarith [norm_nonneg ((↑u⁻¹ : IntegerSubring₂ E) : PadicAlgCl p), inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) p)]

theorem kills_one (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (E : PField p) [FiniteDimensional ℚ_[p] E]
    (e : 𝒦.fixingSubgroup →* (IntegerSubring₂ E)ˣ) (he : ∀ s, ((e s : IntegerSubring₂ E) : PadicAlgCl p) = toQ (epsL s.1))
    (ψ : 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ) (hψ : IsCont (IntegralPowerSeries₄ E) fun s => (ψ s : IntegralPowerSeries₄ E)) (g : 𝒦.fixingSubgroup) (c : IntegerSubring₂ E)
    (hg : (ψ g : IntegralPowerSeries₄ E) = cX ((e g : IntegerSubring₂ E) * (1 + c))) (σ : 𝒦.fixingSubgroup → 𝒦.fixingSubgroup → IntegralPowerSeries₄ E)
    (hσ : IsPowerSeriesTwoCocycle ψ σ) :
    ∃ τ, IsCont (IntegralPowerSeries₄ E) τ ∧ ∀ x y, cX c * σ x y = (ψ x : IntegralPowerSeries₄ E) * τ y - τ (x * y) + τ x := by
  obtain ⟨C⟩ := ArtinSoluble.P.DeRhamPeriods₂.nonempty_chart (H := 𝒦.fixingSubgroup) (IntermediateField.fixingSubgroup_isOpen 𝒦)
  let χ : Tate.Loc C.K.toSubgroup C.w →* IntegralPowerSeries₄ E := ((Units.coeHom (IntegralPowerSeries₄ E)).comp ψ).comp C.e.toMonoidHom
  have ce : Continuous C.e := C.e.continuous
  have k : padicIntToFieldIntegers E (ArtinSoluble.eps p (C.e.symm g : 𝔾 p) : ℤ_[p]) = (e g : IntegerSubring₂ E) := Subtype.ext <| by
    have h := C.eps (C.e.symm g)
    rw [C.e.apply_symm_apply] at h
    rw [he g]
    exact h.symm.trans rfl
  have hg' : χ (C.e.symm g) =
      (PowerSeries.C (R := IntegerSubring₂ E)).comp (padicIntToFieldIntegers E) (ArtinSoluble.eps p (C.e.symm g : 𝔾 p) : ℤ_[p]) * (1 + cX c) := by
    show (ψ (C.e (C.e.symm g)) : IntegralPowerSeries₄ E) = _
    rw [C.e.apply_symm_apply, hg, RingHom.comp_apply, k]
    simp [cX]
  have hz : ∀ a b d, χ a * σ (C.e b) (C.e d) - σ (C.e (a * b)) (C.e d) + σ (C.e a) (C.e (b * d)) -
      σ (C.e a) (C.e b) = 0 := fun a b d => by
    rw [map_mul, map_mul]
    exact hσ.2 _ _ _
  obtain ⟨τ, cτ, hτ⟩ := kills (finite_res E) (p_mem E) ((PowerSeries.C (R := IntegerSubring₂ E)).comp (padicIntToFieldIntegers E)) χ
    (hψ.comp ce) (C.e.symm g) (cX c) hg' (fun a b => σ (C.e a) (C.e b)) (hσ.1.comp (ce.prodMap ce)) hz
  refine ⟨fun x => τ (C.e.symm x), cτ.comp C.e.symm.continuous, fun x y => ?_⟩
  have := hτ (C.e.symm x) (C.e.symm y)
  rw [show χ (C.e.symm x) = (ψ (C.e (C.e.symm x)) : IntegralPowerSeries₄ E) from rfl, ← map_mul] at this
  simpa only [C.e.apply_symm_apply] using this

end ArtinAllFieldsProofs.CrystallinePath.FiniteModuleSecondCohomology
end
