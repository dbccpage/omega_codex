import Gln.ForMathlib.PowerSeries.Adic

namespace RingHom

variable {R A S B : Type*} [CommRing R] [CommRing A] [CommRing S] [CommRing B] {f : R →+* A}

theorem FormallyEtale.formallyUnramified (hf : f.FormallyEtale) : f.FormallyUnramified := by
  algebraize [f]
  exact inferInstanceAs (Algebra.FormallyUnramified R A)

theorem FormallyEtale.formallySmooth (hf : f.FormallyEtale) : f.FormallySmooth := by
  algebraize [f]
  exact inferInstanceAs (Algebra.FormallySmooth R A)

theorem FormallyUnramified.ext_of_isHausdorff (hf : f.FormallyUnramified) (π : S →+* B)
    [separated : IsHausdorff (ker π) S] {g g' : A →+* S} (base : g.comp f = g'.comp f)
    (reduction : π.comp g = π.comp g') : g = g' := by
  algebraize [f, g.comp f]
  have eq : (⟨g, fun _ ↦ rfl⟩ : A →ₐ[R] S) = ⟨g', fun r ↦ congr($base.symm r)⟩ :=
    Algebra.FormallyUnramified.ext_of_iInf (ker π) (by simpa using separated.iInf_pow_smul)
      fun a ↦ Ideal.Quotient.eq.2 ((sub_mem_ker_iff π).2 congr($reduction a))
  exact congrArg AlgHom.toRingHom eq

theorem FormallySmooth.exists_lift_of_isAdicComplete (hf : f.FormallySmooth) {π : S →+* B}
    (surjective : Function.Surjective π) [IsAdicComplete (ker π) S] (α : R →+* S) (x : A →+* B)
    (commutes : x.comp f = π.comp α) : ∃ g : A →+* S, g.comp f = α ∧ π.comp g = x := by
  algebraize [f, α]
  let e := quotientKerEquivOfSurjective surjective
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := R)
    (I := ker π) ⟨e.symm.toRingHom.comp x, fun r ↦ e.symm_apply_eq.2 congr($commutes r)⟩
  exact ⟨g, g.comp_algebraMap, ext fun a ↦ e.eq_symm_apply.1 congr($hg a)⟩

open MvPowerSeries in
theorem FormallySmooth.exists_taylor_expansion {σ ι : Type*} [Fintype ι] [Algebra R A] [Algebra R B]
    {y : σ → A} (smooth : (MvPolynomial.aeval (R := R) y).toRingHom.FormallySmooth) (χ : A →ₐ[R] B)
    (e : σ → ι) :
    ∃ τ : A →ₐ[R] MvPowerSeries ι B, (∀ i, τ (y i) = C (χ (y i)) + X (e i)) ∧
      ∀ a, constantCoeff (τ a) = χ a := by
  obtain ⟨τ, lifts, reduces⟩ :=
    smooth.exists_lift_of_isAdicComplete (π := constantCoeff (σ := ι)) (⟨C ·, rfl⟩)
    (MvPolynomial.aeval fun i ↦ C (χ (y i)) + X (e i)).toRingHom χ.toRingHom
      (by ext <;> simp [MvPowerSeries.algebraMap_apply])
  exact ⟨⟨τ, fun c ↦ by simpa using congr($lifts (.C c))⟩, fun i ↦ by simpa using congr($lifts (.X i)),
    fun a ↦ congr($reduces a)⟩

end RingHom
