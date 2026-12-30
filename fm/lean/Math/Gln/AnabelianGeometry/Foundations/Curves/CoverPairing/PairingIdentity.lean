import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.QuadraticDifferentials

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

namespace PairingIdentity

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem pair_core (p : ℕ) [CharP Ω p] (hp : p.Prime) {C C' Cm Cm' : Cv k Ω}
    (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') (Δm : CoordinateDerivation₂ Cm) (Δm' : CoordinateDerivation₂ Cm')
    (j : C.F →ₐ[Ω] Cm.F) (j' : C'.F →ₐ[Ω] Cm'.F) {G G' : Type} [CommGroup G] [Fintype G]
    [CommGroup G'] [Fintype G'] (ρ' : G' →* (Cm'.F ≃ₐ[Ω] Cm'.F))
    (hG0 : ((Fintype.card G : ℕ) : Ω) ≠ 0) (hG0' : ((Fintype.card G' : ℕ) : Ω) ≠ 0)
    (A₀ : Δm.FormsWithBoundedPoles 0 →ₗ[Ω] Δm'.FormsWithBoundedPoles 0) (B₀ : Δm'.FormsWithBoundedPoles 0 →ₗ[Ω] Δm.FormsWithBoundedPoles 0)
    (hCaA : ∀ h h' : Δm.FormsWithBoundedPoles 0, (h' : Cm.F) = Δm.CartierOperator p h → ((A₀ h' : Δm'.FormsWithBoundedPoles 0) : Cm'.F) = Δm'.CartierOperator p (A₀ h))
    (hCaB : ∀ η η' : Δm'.FormsWithBoundedPoles 0, (η' : Cm'.F) = Δm'.CartierOperator p η → ((B₀ η' : Δm.FormsWithBoundedPoles 0) : Cm.F) = Δm.CartierOperator p (B₀ η))
    (ks : C.F → Ω) (ks' : C'.F → Ω) (ks₂ : Cm.F → Ω) (ks₂' : Cm'.F → Ω)
    (hl₂ : ∀ q ∈ B.LSp (2 • Δm.K₀), ∀ q' ∈ B.LSp (2 • Δm.K₀), ∀ a : Ω, ks₂ (a • q + q') = a * ks₂ q + ks₂ q')
    (hl₂' : ∀ q ∈ B.LSp (2 • Δm'.K₀), ∀ q' ∈ B.LSp (2 • Δm'.K₀), ∀ a : Ω,
      ks₂' (a • q + q') = a * ks₂' q + ks₂' q')
    (htr : ∀ q ∈ B.LSp (2 • Δ.K₀), ks₂ (j q) = Fintype.card G * ks q)
    (htr' : ∀ q ∈ B.LSp (2 • Δ'.K₀), ks₂' (j' q) = Fintype.card G' * ks' q)
    (hinv' : ∀ (g : G'), ∀ q ∈ B.LSp (2 • Δm'.K₀), ks₂' (ρ' g q) = ks₂' q)
    (hpair : ∀ (h : Δm.FormsWithBoundedPoles 0) (η : Δm'.FormsWithBoundedPoles 0), ks₂' ((A₀ h : Cm'.F) * η) = -ks₂ ((h : Cm.F) * (B₀ η : Cm.F)))
    (haddm : ∀ h h' : Cm.F, Δm.CartierOperator p (h + h') = Δm.CartierOperator p h + Δm.CartierOperator p h')
    (hfpm : ∀ f h : Cm.F, Δm.CartierOperator p (f ^ p * h) = f * Δm.CartierOperator p h)
    (hOmm : ∀ (D : Cm.Dv) (h : Cm.F), h ∈ Δm.FormsWithBoundedPoles (p • D) → Δm.CartierOperator p h ∈ Δm.FormsWithBoundedPoles D)
    (haddm' : ∀ h h' : Cm'.F, Δm'.CartierOperator p (h + h') = Δm'.CartierOperator p h + Δm'.CartierOperator p h')
    (hfpm' : ∀ f h : Cm'.F, Δm'.CartierOperator p (f ^ p * h) = f * Δm'.CartierOperator p h)
    (hOmm' : ∀ (D : Cm'.Dv) (h : Cm'.F), h ∈ Δm'.FormsWithBoundedPoles (p • D) → Δm'.CartierOperator p h ∈ Δm'.FormsWithBoundedPoles D)
    (braidFactA : ∀ (D : C.Dv) (h : C.F), h ∈ Δ.FormsWithBoundedPoles (p • D) → Δ.CartierOperator p h ∈ Δ.FormsWithBoundedPoles D)
    (hOmC' : ∀ (D : C'.Dv) (h : C'.F), h ∈ Δ'.FormsWithBoundedPoles (p • D) → Δ'.CartierOperator p h ∈ Δ'.FormsWithBoundedPoles D)
    (hcomm' : ∀ g (h : Cm'.F), Δm'.CartierOperator p (ρ' g h) = ρ' g (Δm'.CartierOperator p h))
    (hρOm' : ∀ g, ∀ h ∈ Δm'.FormsWithBoundedPoles 0, ρ' g h ∈ Δm'.FormsWithBoundedPoles 0)
    (hj' : ∀ g (x : C'.F), ρ' g (j' x) = j' x)
    (ψ₁ : G' →* Ωˣ) (y₁ : Cm.F) (y₁' : Cm'.F) (hy0 : y₁ ≠ 0) (hy0' : y₁' ≠ 0) (hEy' : IsCharacterEigenvector ρ' ψ₁ y₁')
    (D₁ : C.Dv) (D₁' : C'.Dv) (E : ℕ)
    (dA : ∀ e ≤ E, ∀ w : C.F, (Δm.CartierOperator p)^[e] (y₁ ^ ((1 : ℤ) * (p : ℤ) ^ E) * j w) =
      y₁ ^ ((1 : ℤ) * (p : ℤ) ^ (E - e)) * j ((Δ.CartierOperator p)^[e] w))
    (dB : ∀ e ≤ E, ∀ w : C.F, (Δm.CartierOperator p)^[e] (y₁ ^ ((-1 : ℤ) * (p : ℤ) ^ E) * j w) =
      y₁ ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e)) * j ((Δ.CartierOperator p)^[e] w))
    (dA' : ∀ e ≤ E, ∀ w : C'.F, (Δm'.CartierOperator p)^[e] (y₁' ^ ((1 : ℤ) * (p : ℤ) ^ E) * j' w) =
      y₁' ^ ((1 : ℤ) * (p : ℤ) ^ (E - e)) * j' ((Δ'.CartierOperator p)^[e] w))
    (dB' : ∀ e ≤ E, ∀ w : C'.F, (Δm'.CartierOperator p)^[e] (y₁' ^ ((-1 : ℤ) * (p : ℤ) ^ E) * j' w) =
      y₁' ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e)) * j' ((Δ'.CartierOperator p)^[e] w))
    (e : ℕ) (he : e ≤ E) (h : C.F) (hh : h ∈ Δ.FormsWithBoundedPoles (p ^ E • D₁)) (η : C'.F)
    (hη : η ∈ Δ'.FormsWithBoundedPoles (-(p ^ E • D₁'))) (Hh : Δm.FormsWithBoundedPoles 0)
    (hHh : (Hh : Cm.F) = y₁ ^ ((1 : ℤ) * (p : ℤ) ^ E) * j h) (Yη : Δm'.FormsWithBoundedPoles 0)
    (hYη : (Yη : Cm'.F) = y₁' ^ ((-1 : ℤ) * (p : ℤ) ^ E) * j' η) (Ah : C'.F) (Bη : C.F)
    (hAm : Ah ∈ Δ'.FormsWithBoundedPoles (p ^ E • D₁')) (hBm : Bη ∈ Δ.FormsWithBoundedPoles (-(p ^ E • D₁)))
    (hAh : CharacterProjectorCartier.CharacterIsotypicProjector ρ' (ψ₁ ^ (p ^ E)) (A₀ Hh) = y₁' ^ ((1 : ℤ) * (p : ℤ) ^ E) * j' Ah)
    (hBη : (-((Fintype.card G : Ω) * ((Fintype.card G' : Ω))⁻¹)) • ((B₀ Yη : Δm.FormsWithBoundedPoles 0) : Cm.F) =
      y₁ ^ ((-1 : ℤ) * (p : ℤ) ^ E) * j Bη) :
    ks' ((Δ'.CartierOperator p)^[e] Ah * (Δ'.CartierOperator p)^[e] η) = ks ((Δ.CartierOperator p)^[e] h * (Δ.CartierOperator p)^[e] Bη) := by
  set κ : Ω := -((Fintype.card G : Ω) * ((Fintype.card G' : Ω))⁻¹) with hκ
  set κi : Ω := -((Fintype.card G' : Ω) * ((Fintype.card G : Ω))⁻¹) with hκi
  have hκκ : κi * κ = 1 := by rw [hκ, hκi]; field_simp
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact neg_ne_zero.mpr (mul_ne_zero hG0 (inv_ne_zero hG0'))
  have hcan : ∀ (F : Type) [Field F] (y : F), y ≠ 0 →
      y ^ ((1 : ℤ) * (p : ℤ) ^ (E - e)) * y ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e)) = 1 := by
    intro F _ y hy
    rw [← zpow_add₀ hy, show (1 : ℤ) * (p : ℤ) ^ (E - e) + (-1 : ℤ) * (p : ℤ) ^ (E - e) = 0 by ring,
      zpow_zero]
  set X : Cm'.F := ((A₀ Hh : Δm'.FormsWithBoundedPoles 0) : Cm'.F) with hX
  have hPX : (Δm'.CartierOperator p)^[e] (CharacterProjectorCartier.CharacterIsotypicProjector ρ' (ψ₁ ^ (p ^ E)) X) =
      y₁' ^ ((1 : ℤ) * (p : ℤ) ^ (E - e)) * j' ((Δ'.CartierOperator p)^[e] Ah) := by rw [hAh, dA' e he]
  have hY : (Δm'.CartierOperator p)^[e] (Yη : Cm'.F) =
      y₁' ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e)) * j' ((Δ'.CartierOperator p)^[e] η) := by rw [hYη, dB' e he]
  have prod1 : (Δm'.CartierOperator p)^[e] (CharacterProjectorCartier.CharacterIsotypicProjector ρ' (ψ₁ ^ (p ^ E)) X) * (Δm'.CartierOperator p)^[e] (Yη : Cm'.F) =
      j' ((Δ'.CartierOperator p)^[e] Ah * (Δ'.CartierOperator p)^[e] η) := by
    rw [hPX, hY, map_mul]
    calc _ = (y₁' ^ ((1 : ℤ) * (p : ℤ) ^ (E - e)) * y₁' ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e))) *
          (j' ((Δ'.CartierOperator p)^[e] Ah) * j' ((Δ'.CartierOperator p)^[e] η)) := by ring
      _ = _ := by rw [hcan _ y₁' hy0', one_mul]
  have hq₁ : (Δ'.CartierOperator p)^[e] Ah * (Δ'.CartierOperator p)^[e] η ∈ B.LSp (2 • Δ'.K₀) := by
    refine QuadraticDifferentialProducts.mem_two Δ' D₁' (p ^ (E - e)) _ _ (cartier_iterate_mem_differentials Δ' p hOmC' E e he D₁' Ah hAm) ?_
    exact cartier_iterate_mem_differentials Δ' p hOmC' E e he (-D₁') η (by rw [smul_neg]; exact hη)
  have step3 : ks' ((Δ'.CartierOperator p)^[e] Ah * (Δ'.CartierOperator p)^[e] η) =
      ((Fintype.card G' : Ω))⁻¹ * ks₂' ((Δm'.CartierOperator p)^[e] (CharacterProjectorCartier.CharacterIsotypicProjector ρ' (ψ₁ ^ (p ^ E)) X) *
        (Δm'.CartierOperator p)^[e] (Yη : Cm'.F)) := by
    rw [prod1, htr' _ hq₁, ← mul_assoc, inv_mul_cancel₀ hG0', one_mul]
  set u : Cm'.F := (Δm'.CartierOperator p)^[e] X with hu
  set v : Cm'.F := (Δm'.CartierOperator p)^[e] (Yη : Cm'.F) with hv
  have hXm : X ∈ Δm'.FormsWithBoundedPoles 0 := (A₀ Hh).2
  have hum : u ∈ Δm'.FormsWithBoundedPoles 0 := CartierIterateAdditive.cartier_iterate_mem_regular Δm' p hOmm' e X hXm
  have hvm : v ∈ Δm'.FormsWithBoundedPoles 0 := CartierIterateAdditive.cartier_iterate_mem_regular Δm' p hOmm' e _ Yη.2
  let μ : G' → Ω := fun g => ((Fintype.card G' : Ω))⁻¹ * ((((ψ₁ g : Ωˣ) : Ω) ^ (p ^ (E - e)))⁻¹)
  have hμ : ∀ g, μ g ^ (p ^ e) = ((Fintype.card G' : Ω))⁻¹ * ((((ψ₁ ^ (p ^ E)) g)⁻¹ : Ωˣ) : Ω) := by
    intro g
    simp only [μ]
    rw [mul_pow, CartierIterateAdditive.frob_fix hp e _ ⟨0, Fintype.card G', Or.inr rfl⟩, inv_pow, ← pow_mul,
      ← pow_add, Nat.sub_add_cancel he]
    simp [MonoidHom.pow_apply]
  have hcartierIterProj : (Δm'.CartierOperator p)^[e] (CharacterProjectorCartier.CharacterIsotypicProjector ρ' (ψ₁ ^ (p ^ E)) X) = ∑ g : G', μ g • ρ' g u := by
    rw [CharacterProjectorCartier.isotypicProjector_apply, Finset.smul_sum, ← CartierIterateAdditive.cartierIterateAddHom_apply Δm' p haddm' e, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [CartierIterateAdditive.cartierIterateAddHom_apply, smul_smul, ← hμ g, CartierIterateAdditive.cartier_iterate_pow_smul Δm' p hfpm' e,
      CartierIterateAdditive.cartier_iterate_comm Δm' p ρ' hcomm' e]
  have hvE : IsCharacterEigenvector ρ' (ψ₁ ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e))) v := by
    rw [hY]; exact QuadraticDifferentialProducts.isCharacterEigenvector_zpow_mul j' ρ' hj' ψ₁ y₁' hEy' _ _
  have havg := CharacterProjectorCartier.ks_sum_smul_mul_eq_sum_mul ρ' (B.LSp (2 • Δm'.K₀)) ks₂' hl₂' hinv'
    (ψ₁ ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e))) u v hvE
    (fun g => QuadraticDifferentialProducts.mul_mem_riemannRochSpace_two_canonical Δm' _ _ (hρOm' g u hum) hvm) (QuadraticDifferentialProducts.mul_mem_riemannRochSpace_two_canonical Δm' _ _ hum hvm) μ
  have hsum1 : (∑ g : G', μ g * ((((ψ₁ ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e))) g)⁻¹ : Ωˣ) : Ω)) = 1 := by
    have : ∀ g : G', μ g * ((((ψ₁ ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e))) g)⁻¹ : Ωˣ) : Ω) =
        ((Fintype.card G' : Ω))⁻¹ := by
      intro g
      simp only [μ, LinearPullback.zpow_neg_one_mul_pow, inv_inv]
      have hpsi : (((ψ₁ g : Ωˣ) : Ω) ^ (p ^ (E - e))) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
      simp [MonoidHom.pow_apply, hpsi]
    rw [Finset.sum_congr rfl (fun g _ => this g), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hG0']
  have step4 : ks₂' ((Δm'.CartierOperator p)^[e] (CharacterProjectorCartier.CharacterIsotypicProjector ρ' (ψ₁ ^ (p ^ E)) X) * v) = ks₂' (u * v) := by
    rw [hcartierIterProj, havg, hsum1, one_mul]
  obtain ⟨He, hHe1, hHe2⟩ := QuadraticDifferentialProducts.cartier_iterate_intertwine p Δm Δm' A₀ hCaA
    (fun h hh => hOmm 0 h (by rw [smul_zero]; exact hh)) e Hh
  obtain ⟨Ye, hYe1, hYe2⟩ := QuadraticDifferentialProducts.cartier_iterate_intertwine p Δm' Δm B₀ hCaB
    (fun h hh => hOmm' 0 h (by rw [smul_zero]; exact hh)) e Yη
  have step5 : ks₂' (u * v) = -ks₂ ((Δm.CartierOperator p)^[e] (Hh : Cm.F) * (Δm.CartierOperator p)^[e] ((B₀ Yη : Δm.FormsWithBoundedPoles 0) : Cm.F)) := by
    rw [hu, hv, ← hHe2, ← hYe1, hpair He Ye, hHe1, hYe2]
  have hB0 : ((B₀ Yη : Δm.FormsWithBoundedPoles 0) : Cm.F) = κi • (y₁ ^ ((-1 : ℤ) * (p : ℤ) ^ E) * j Bη) := by
    rw [← hBη, smul_smul, hκκ, one_smul]
  have hκi_fix : κi ^ p ^ e = κi := CartierIterateAdditive.frob_fix hp e _ ⟨Fintype.card G', Fintype.card G, Or.inl rfl⟩
  have hcartierIterEq : (Δm.CartierOperator p)^[e] ((B₀ Yη : Δm.FormsWithBoundedPoles 0) : Cm.F) =
      κi • (y₁ ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e)) * j ((Δ.CartierOperator p)^[e] Bη)) := by
    rw [hB0]
    conv_lhs => rw [← hκi_fix]
    rw [CartierIterateAdditive.cartier_iterate_pow_smul Δm p hfpm e, dB e he]
  have prod2 : (Δm.CartierOperator p)^[e] (Hh : Cm.F) * (Δm.CartierOperator p)^[e] ((B₀ Yη : Δm.FormsWithBoundedPoles 0) : Cm.F) =
      κi • j ((Δ.CartierOperator p)^[e] h * (Δ.CartierOperator p)^[e] Bη) := by
    rw [hHh, dA e he, hcartierIterEq, mul_smul_comm, map_mul]
    congr 1
    calc _ = (y₁ ^ ((1 : ℤ) * (p : ℤ) ^ (E - e)) * y₁ ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e))) *
          (j ((Δ.CartierOperator p)^[e] h) * j ((Δ.CartierOperator p)^[e] Bη)) := by ring
      _ = _ := by rw [hcan _ y₁ hy0, one_mul]
  have hq₂ : (Δ.CartierOperator p)^[e] h * (Δ.CartierOperator p)^[e] Bη ∈ B.LSp (2 • Δ.K₀) := by
    refine QuadraticDifferentialProducts.mem_two Δ D₁ (p ^ (E - e)) _ _ (cartier_iterate_mem_differentials Δ p braidFactA E e he D₁ h hh) ?_
    exact cartier_iterate_mem_differentials Δ p braidFactA E e he (-D₁) Bη (by rw [smul_neg]; exact hBm)
  have hjq : j ((Δ.CartierOperator p)^[e] h * (Δ.CartierOperator p)^[e] Bη) ∈ B.LSp (2 • Δm.K₀) := by
    have h1 : (Δm.CartierOperator p)^[e] (Hh : Cm.F) * (Δm.CartierOperator p)^[e] ((B₀ Yη : Δm.FormsWithBoundedPoles 0) : Cm.F) ∈ B.LSp (2 • Δm.K₀) :=
      QuadraticDifferentialProducts.mul_mem_riemannRochSpace_two_canonical Δm _ _ (CartierIterateAdditive.cartier_iterate_mem_regular Δm p hOmm e _ Hh.2)
        (CartierIterateAdditive.cartier_iterate_mem_regular Δm p hOmm e _ (B₀ Yη).2)
    rw [prod2] at h1
    have := (B.LSp (2 • Δm.K₀)).smul_mem κ h1
    rwa [smul_smul, mul_comm, hκκ, one_smul] at this
  have step6 : ks₂ ((Δm.CartierOperator p)^[e] (Hh : Cm.F) * (Δm.CartierOperator p)^[e] ((B₀ Yη : Δm.FormsWithBoundedPoles 0) : Cm.F)) =
      κi * ((Fintype.card G : Ω) * ks ((Δ.CartierOperator p)^[e] h * (Δ.CartierOperator p)^[e] Bη)) := by
    rw [prod2, SemilinearSurjectivity.map_smul_of_linear_on _ ks₂ hl₂ hjq, htr _ hq₂]
  rw [step3, step4, step5, step6, hκi]
  field_simp

end PairingIdentity

end PadicSections.G.Mv
