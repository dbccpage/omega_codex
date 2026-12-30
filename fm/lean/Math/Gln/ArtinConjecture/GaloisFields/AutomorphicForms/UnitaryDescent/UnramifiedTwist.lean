import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryDescent.LocalComponents
set_option autoImplicit false
open scoped Classical NumberField
open NumberField

namespace ArtinGaloisProofs.UnitaryDescentSetup

theorem repIso_symm₉ {H : Type} [Group H] {ρ ρ' : AutomorphicComparison.Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g y => e.injective ?_⟩
  rw [he, e.apply_symm_apply, e.apply_symm_apply]

section tw
variable {k : Type} [Field k] [NumberField k] {w : AdelicSymplecticBasics.Pl k} {n : ℕ}

theorem det_rad (c : Fin n) (g : AutomorphicComparison.GLv (Fin n) w)
    (hg : g ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin n => if a ≤ c then (1 : ℤ) else 0) (AdelicSymplecticBasics.Fv k w)) :
    Matrix.GeneralLinearGroup.det g = 1 := by
  have hle : SymplecticTransfer.unipotentRadicalGL (fun a : Fin n => if a ≤ c then (1 : ℤ) else 0) (AdelicSymplecticBasics.Fv k w) ≤
      (Matrix.GeneralLinearGroup.det (n := Fin n) (R := AdelicSymplecticBasics.Fv k w)).ker := by
    refine (Subgroup.closure_le _).2 ?_
    intro x hx
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_eq_one
      intro i _
      have := hx i i le_rfl
      simpa using this
    · intro i j hij
      have hij' : j < i := hij
      have h2 := hx i j (by
        show (if i ≤ c then (1 : ℤ) else 0) ≤ (if j ≤ c then 1 else 0)
        split_ifs with h1 h3 <;> first | exact absurd (le_of_lt (lt_of_lt_of_le hij' h1)) h3 | norm_num)
      rw [h2]
      exact Matrix.one_apply_ne (ne_of_gt hij')
  exact hle hg

theorem v_det_integralGLSubgroup {g : AutomorphicComparison.GLv (Fin n) w} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) :
    Valued.v ((Matrix.GeneralLinearGroup.det g : (AdelicSymplecticBasics.Fv k w)ˣ) : AdelicSymplecticBasics.Fv k w) = 1 := by
  have h := SymplecticTransfer.norm_det_integralGLSubgroup hg
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  have h1 := (Valued.toNormedField.norm_le_one_iff).1 h.le
  have h2 : ¬ Valued.v (g : Matrix (Fin n) (Fin n) (AdelicSymplecticBasics.Fv k w)).det < 1 := fun hlt => by
    have := (Valued.toNormedField.norm_lt_one_iff).2 hlt
    linarith
  exact le_antisymm h1 (not_lt.1 h2)


theorem chi_integralGLSubgroup (χ : (AdelicSymplecticBasics.Fv k w)ˣ →* ℂˣ)
    (hχ : ∀ u : (AdelicSymplecticBasics.Fv k w)ˣ, Valued.v (u : AdelicSymplecticBasics.Fv k w) = 1 → χ u = 1)
    {g : AutomorphicComparison.GLv (Fin n) w} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) : χ (Matrix.GeneralLinearGroup.det g) = 1 :=
  hχ _ (v_det_integralGLSubgroup hg)

theorem smooth_tw (χ : (AdelicSymplecticBasics.Fv k w)ˣ →* ℂˣ)
    (hχ : ∀ u : (AdelicSymplecticBasics.Fv k w)ˣ, Valued.v (u : AdelicSymplecticBasics.Fv k w) = 1 → χ u = 1)
    (τ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)) (hs : SymplecticTransfer.Smooth τ.π) (ξ : τ.Y) :
    IsOpen {h : AutomorphicComparison.GLv (Fin n) w | ((χ (Matrix.GeneralLinearGroup.det h) : ℂˣ) : ℂ) • τ.π h ξ = ξ} := by
  rw [isOpen_iff_mem_nhds]
  intro h0 hh0
  have hh0' : ((χ (Matrix.GeneralLinearGroup.det h0) : ℂˣ) : ℂ) • τ.π h0 ξ = ξ := hh0
  have hU : IsOpen ({g | τ.π g ξ = ξ} ∩ (SymplecticTransfer.IntegralGLSubgroup w (Fin n) : Set (AutomorphicComparison.GLv (Fin n) w))) :=
    (hs ξ).inter SymplecticTransfer.integralGLSubgroup_open
  have h1 : (1 : AutomorphicComparison.GLv (Fin n) w) ∈ {g | τ.π g ξ = ξ} ∩ (SymplecticTransfer.IntegralGLSubgroup w (Fin n) : Set (AutomorphicComparison.GLv (Fin n) w)) := by
    refine ⟨?_, one_mem _⟩
    show τ.π 1 ξ = ξ
    rw [map_one]; rfl
  have hn : (fun g => h0 * g) '' ({g | τ.π g ξ = ξ} ∩ (SymplecticTransfer.IntegralGLSubgroup w (Fin n) : Set (AutomorphicComparison.GLv (Fin n) w))) ∈ nhds h0 :=
    ((Homeomorph.mulLeft h0).isOpenMap _ hU).mem_nhds ⟨1, h1, mul_one _⟩
  refine Filter.mem_of_superset hn ?_
  rintro _ ⟨g, ⟨hg1, hg2⟩, rfl⟩
  have hg1' : τ.π g ξ = ξ := hg1
  show ((χ (Matrix.GeneralLinearGroup.det (h0 * g)) : ℂˣ) : ℂ) • τ.π (h0 * g) ξ = ξ
  rw [map_mul, map_mul, chi_integralGLSubgroup χ hχ hg2, mul_one, map_mul, Module.End.mul_apply, hg1', hh0']

theorem good_twist_det₂ (χ : (AdelicSymplecticBasics.Fv k w)ˣ →* ℂˣ)
    (hχ : ∀ u : (AdelicSymplecticBasics.Fv k w)ˣ, Valued.v (u : AdelicSymplecticBasics.Fv k w) = 1 → χ u = 1)
    (τ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)) (hg : τ.Good) :
    (AutomorphicRepresentationsGL.twC τ (χ.comp Matrix.GeneralLinearGroup.det)).Good := by
  obtain ⟨hs, hnt, hirr⟩ := hg
  refine ⟨fun ξ => smooth_tw χ hχ τ hs ξ, hnt, fun W hW => hirr W fun h ξ hξ => ?_⟩
  have := hW h (((χ (Matrix.GeneralLinearGroup.det h) : ℂˣ) : ℂ) • ξ) (W.smul_mem _ hξ)
  have e : (AutomorphicRepresentationsGL.twC τ (χ.comp Matrix.GeneralLinearGroup.det)).π h
      (((χ (Matrix.GeneralLinearGroup.det h) : ℂˣ) : ℂ) • ξ) =
      (((χ (Matrix.GeneralLinearGroup.det h) : ℂˣ) : ℂ) * ((χ (Matrix.GeneralLinearGroup.det h) : ℂˣ) : ℂ)) •
        τ.π h ξ := by
    show ((χ (Matrix.GeneralLinearGroup.det h) : ℂˣ) : ℂ) • τ.π h (((χ (Matrix.GeneralLinearGroup.det h) : ℂˣ) : ℂ) • ξ) = _
    rw [map_smul, smul_smul]
  rw [e] at this
  have hu : IsUnit (((χ (Matrix.GeneralLinearGroup.det h) : ℂˣ) : ℂ) * ((χ (Matrix.GeneralLinearGroup.det h) : ℂˣ) : ℂ)) :=
    (Units.isUnit _).mul (Units.isUnit _)
  exact (Submodule.smul_mem_iff_of_isUnit W hu).1 this

theorem supercuspidal_twist_det (χ : (AdelicSymplecticBasics.Fv k w)ˣ →* ℂˣ) (τ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)) (hs : AutomorphicRepresentationsGL.SCusp τ) :
    AutomorphicRepresentationsGL.SCusp (AutomorphicRepresentationsGL.twC τ (χ.comp Matrix.GeneralLinearGroup.det)) := by
  intro c hc y
  have h := hs c hc y
  have hAB : {x : τ.Y | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin n => if a ≤ c then (1 : ℤ) else 0) (AdelicSymplecticBasics.Fv k w),
      ∃ y' : τ.Y, x = ((χ (Matrix.GeneralLinearGroup.det u) : ℂˣ) : ℂ) • τ.π u y' - y'} =
      {x : τ.Y | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin n => if a ≤ c then (1 : ℤ) else 0) (AdelicSymplecticBasics.Fv k w),
      ∃ y' : τ.Y, x = τ.π u y' - y'} := by
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, hu, y', rfl⟩
      exact ⟨u, hu, y', by rw [det_rad c u hu, map_one, Units.val_one, one_smul]⟩
    · rintro ⟨u, hu, y', rfl⟩
      exact ⟨u, hu, y', by rw [det_rad c u hu, map_one, Units.val_one, one_smul]⟩
  show y ∈ Submodule.span ℂ {x : τ.Y | ∃ u ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin n => if a ≤ c then (1 : ℤ) else 0) (AdelicSymplecticBasics.Fv k w),
      ∃ y' : τ.Y, x = ((χ (Matrix.GeneralLinearGroup.det u) : ℂˣ) : ℂ) • τ.π u y' - y'}
  rw [hAB]; exact h

theorem supercuspidal_of_unramifiedTwist {σ' τ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)} (h : DefiniteUnitaryGroup.IsUnramifiedTwist σ' τ) (hs : AutomorphicRepresentationsGL.SC τ) : AutomorphicRepresentationsGL.SC σ' := by
  obtain ⟨χ, hχ, e⟩ := h
  have e' := repIso_symm₉ e
  exact ⟨hs.1, good_of_iso e' (good_twist_det₂ χ hχ τ hs.2.1), RamanujanSelberg.CompletionIsometryTransport.sc_iso e' (supercuspidal_twist_det χ τ hs.2.2)⟩

theorem exists_fixed_vector_of_unramifiedTwist {σ' τ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)} (h : DefiniteUnitaryGroup.IsUnramifiedTwist σ' τ) (S : Set (AutomorphicComparison.GLv (Fin n) w))
    (hS : S ⊆ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (y : τ.Y) (hy : y ≠ 0) (hfix : ∀ g ∈ S, τ.π g y = y) :
    ∃ y' : σ'.Y, y' ≠ 0 ∧ ∀ g ∈ S, σ'.π g y' = y' := by
  obtain ⟨χ, hχ, E, hE⟩ := h
  let y0 : (AutomorphicRepresentationsGL.twC τ (χ.comp Matrix.GeneralLinearGroup.det)).Y := y
  refine ⟨E.symm y0, fun h0 => hy ((LinearEquiv.map_eq_zero_iff E.symm).1 h0), fun g hg => E.injective ?_⟩
  rw [hE]
  simp only [LinearEquiv.apply_symm_apply]
  show ((χ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) • τ.π g y = y
  rw [chi_integralGLSubgroup χ hχ (hS hg), Units.val_one, one_smul, hfix g hg]

end tw
end ArtinGaloisProofs.UnitaryDescentSetup
