import Gln.AnabelianGeometry.RiemannExistence.Statement
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.EtaleChart.Part02

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open MvPolynomial

theorem chart (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] (x : Pts A) :
    ∃ g : A, (show A →ₐ[ℂ] ℂ from x) g ≠ 0 ∧ ∃ (n : ℕ) (h : MvPolynomial (Fin n) ℂ) (P : Polynomial (MvPolynomial (Fin n) ℂ)),
      h ≠ 0 ∧ P.Monic ∧ IsUnit (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h) P.discr) ∧
      Nonempty (Localization.Away g ≃ₐ[ℂ] AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h)))) := by
  classical
  let xh : A →ₐ[ℂ] ℂ := x
  let m : Ideal A := RingHom.ker (xh : A →+* ℂ)
  haveI : m.IsPrime := RingHom.ker_isPrime _
  haveI : Algebra.FormallySmooth A (Localization.AtPrime m) :=
    Algebra.FormallySmooth.of_isLocalization m.primeCompl
  haveI : Algebra.IsSmoothAt ℂ m := Algebra.FormallySmooth.comp ℂ A (Localization.AtPrime m)
  obtain ⟨f₀, hf₀, n, instR, htow, hstd⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := ℂ) (S := A) (p := m)
  letI := instR
  haveI := htow
  have hxf₀ : xh f₀ ≠ 0 := fun h0 => hf₀ (RingHom.mem_ker.2 h0)
  obtain ⟨P₀⟩ := hstd.nonempty_standardEtalePresentation
  let S := Localization.Away f₀
  let B := AdjoinRoot P₀.f
  let L := Localization.Away (AdjoinRoot.mk P₀.f P₀.g)
  let Θ : S ≃ₐ[MvPolynomial (Fin n) ℂ] L := P₀.equivRing.trans P₀.equivAwayAdjoinRoot
  have hpow : ∀ y : Submonoid.powers f₀, IsUnit ((xh : A →+* ℂ) (y : A)) := by
    rintro ⟨_, k, rfl⟩
    rw [map_pow]; exact (Ne.isUnit hxf₀).pow k
  let χ : S →+* ℂ := IsLocalization.lift (M := Submonoid.powers f₀) (S := S) hpow
  have hχ : ∀ a, χ (algebraMap A S a) = xh a := fun a => IsLocalization.lift_eq hpow a
  have hχC : ∀ c : ℂ, χ (algebraMap (MvPolynomial (Fin n) ℂ) S (MvPolynomial.C c)) = c := by
    intro c
    have e1 : algebraMap (MvPolynomial (Fin n) ℂ) S (MvPolynomial.C c) = algebraMap A S (algebraMap ℂ A c) := by
      rw [← IsScalarTower.algebraMap_apply ℂ A S, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) S]
    rw [e1, hχ]; simp
  let ζ : B →+* ℂ := (χ.comp (Θ.symm : L →+* S)).comp (algebraMap B L)
  have hζ : ∀ b, ζ b = χ (Θ.symm (algebraMap B L b)) := fun b => rfl
  have hBL : ∀ r : MvPolynomial (Fin n) ℂ,
      algebraMap B L (AdjoinRoot.of P₀.f r) = algebraMap (MvPolynomial (Fin n) ℂ) L r := by
    intro r; rw [← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hζC : ∀ c : ℂ, ζ (AdjoinRoot.of P₀.f (MvPolynomial.C c)) = c := by
    intro c; rw [hζ, hBL, AlgEquiv.commutes]; exact hχC c
  have hζg : ζ (AdjoinRoot.mk P₀.f P₀.g) ≠ 0 := by
    rw [hζ]
    exact ((IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.mk P₀.f P₀.g)).map
      (χ.comp (Θ.symm : L →+* S))).ne_zero
  obtain ⟨Gh, h, P, hgGh, hζGh, hh, hPm, hdisc, μB, hμC, hμu, hμsurj, hμker⟩ :=
    NonPolarizableAndCovers.ChartAux.core P₀.monic_f P₀.cond ζ hζC hζg
  have hgu : IsUnit (μB (AdjoinRoot.mk P₀.f P₀.g)) := by
    obtain ⟨k, hk⟩ := hgGh
    apply isUnit_of_mul_isUnit_left (y := μB (AdjoinRoot.mk P₀.f k))
    rw [← map_mul, ← map_mul, ← hk]; exact hμu
  have hpowL : ∀ y : Submonoid.powers (AdjoinRoot.mk P₀.f P₀.g), IsUnit (μB (y : B)) := by
    rintro ⟨_, k, rfl⟩; rw [map_pow]; exact hgu.pow k
  let μL := IsLocalization.lift (M := Submonoid.powers (AdjoinRoot.mk P₀.f P₀.g)) (S := L) hpowL
  have hμL : ∀ b, μL (algebraMap B L b) = μB b := fun b => IsLocalization.lift_eq hpowL b
  let μ := μL.comp (Θ : S →+* L)
  have hμ : ∀ s, μ s = μL (Θ s) := fun s => rfl
  set E : S := Θ.symm (algebraMap B L (AdjoinRoot.mk P₀.f Gh)) with hE
  have hμE : μ E = μB (AdjoinRoot.mk P₀.f Gh) := by rw [hμ, hE, AlgEquiv.apply_symm_apply, hμL]
  have hχE : χ E ≠ 0 := hζGh
  have hker : ∀ s, μ s = 0 → ∃ k : ℕ, E ^ k * s = 0 := by
    intro s hs
    obtain ⟨⟨b, ⟨_, j, rfl⟩⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers (AdjoinRoot.mk P₀.f P₀.g)) (Θ s)
    obtain ⟨F, rfl⟩ := AdjoinRoot.mk_surjective b
    have h1 : μB (AdjoinRoot.mk P₀.f F) = 0 := by
      have h3 := IsLocalization.mk'_spec L (AdjoinRoot.mk P₀.f F)
        (⟨_, j, rfl⟩ : Submonoid.powers (AdjoinRoot.mk P₀.f P₀.g))
      have h2 := congrArg μL h3
      simp only at hb
      rw [map_mul, hb, ← hμ, hs, zero_mul, hμL] at h2
      exact h2.symm
    obtain ⟨k, hk⟩ := hμker F h1
    refine ⟨k, ?_⟩
    apply Θ.injective
    rw [map_mul, map_zero, map_pow, hE, AlgEquiv.apply_symm_apply]
    simp only at hb
    rw [← hb, ← map_pow, IsLocalization.mul_mk'_eq_mk'_of_mul, ← map_pow, ← map_mul,
      (AdjoinRoot.mk_eq_zero).2 hk, IsLocalization.mk'_zero]
  letI algS : Algebra S (AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h)))) :=
    μ.toAlgebra
  have hloc : IsLocalization.Away E (AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h)))) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      rw [RingHom.algebraMap_toAlgebra, map_pow, hμE]; exact hμu.pow k
    · intro t
      obtain ⟨F, k, hF⟩ := hμsurj t
      refine ⟨⟨Θ.symm (algebraMap B L (AdjoinRoot.mk P₀.f F)), ⟨E ^ k, k, rfl⟩⟩, ?_⟩
      simp only [RingHom.algebraMap_toAlgebra, map_pow, hμE]
      rw [hF, hμ, AlgEquiv.apply_symm_apply, hμL]
    · intro s₁ s₂ h12
      rw [RingHom.algebraMap_toAlgebra] at h12
      obtain ⟨k, hk⟩ := hker (s₁ - s₂) (by rw [map_sub, h12, sub_self])
      exact ⟨⟨E ^ k, k, rfl⟩, by rw [← sub_eq_zero, ← mul_sub]; exact hk⟩
  obtain ⟨⟨y, ⟨_, j, rfl⟩⟩, hy⟩ := IsLocalization.mk'_surjective (Submonoid.powers f₀) E
  simp only at hy
  have hyE : algebraMap A S y = E * algebraMap A S (f₀ ^ j) := by
    rw [← hy]; exact (IsLocalization.mk'_spec S y _).symm
  have hassoc : Associated E (algebraMap A S y) := by
    rw [hyE]
    exact associated_mul_unit_right E _ (IsLocalization.map_units S (⟨f₀ ^ j, j, rfl⟩ : Submonoid.powers f₀))
  haveI := hloc
  haveI hloc' : IsLocalization.Away (algebraMap A S y)
      (AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h)))) :=
    IsLocalization.Away.of_associated hassoc
  letI algA : Algebra A (AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h)))) :=
    (μ.comp (algebraMap A S)).toAlgebra
  haveI : IsScalarTower A S (AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h)))) :=
    IsScalarTower.of_algebraMap_eq (fun a => rfl)
  haveI hmul : IsLocalization.Away (y * f₀)
      (AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h)))) :=
    IsLocalization.Away.mul S _ f₀ y
  refine ⟨y * f₀, ?_, n, h, P, hh, hPm, hdisc, ⟨?_⟩⟩
  · show xh (y * f₀) ≠ 0
    rw [map_mul]
    refine mul_ne_zero ?_ hxf₀
    rw [← hχ y, hyE, map_mul, hχ, map_pow]
    exact mul_ne_zero hχE (pow_ne_zero _ hxf₀)
  · let e := IsLocalization.algEquiv (Submonoid.powers (y * f₀)) (Localization.Away (y * f₀))
      (AdjoinRoot (P.map (algebraMap (MvPolynomial (Fin n) ℂ) (Localization.Away h))))
    refine AlgEquiv.ofRingEquiv (f := e.toRingEquiv) ?_
    intro c
    show e (algebraMap ℂ (Localization.Away (y * f₀)) c) = _
    rw [IsScalarTower.algebraMap_apply ℂ A (Localization.Away (y * f₀)), AlgEquiv.commutes,
      RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply ℂ A S,
      IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) S, hμ, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, ← hBL, hμL, hμC]

end NonPolarizableAndCovers

end
