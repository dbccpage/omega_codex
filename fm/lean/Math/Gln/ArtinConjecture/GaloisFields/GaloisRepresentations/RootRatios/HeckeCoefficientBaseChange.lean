import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.LevelKernel
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.DeterminantPowers
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeries.AlgebraicIsConstant
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial ArtinGalois.ReciprocityTheoremAssembly
noncomputable section
namespace ArtinGaloisProofs.r15_1a

theorem nonunit_sub {R : Type} [CommRing R] [IsLocalRing R] {a b : R} (ha : ¬IsUnit a) (hb : ¬IsUnit b) :
    ¬IsUnit (a - b) := by
  intro h
  have h1 : a - b ∈ maximalIdeal R :=
    (maximalIdeal R).sub_mem ((mem_maximalIdeal _).2 ha) ((mem_maximalIdeal _).2 hb)
  exact (mem_maximalIdeal _).1 h1 h

theorem unit_sub {R : Type} [CommRing R] [IsLocalRing R] {a b : R} (ha : IsUnit a) (hb : ¬IsUnit b) :
    IsUnit (a - b) := by
  by_contra h
  have : a = (a - b) + b := by ring
  rw [this] at ha
  have h2 : a - b + b ∈ maximalIdeal R :=
    (maximalIdeal R).add_mem ((mem_maximalIdeal _).2 h) ((mem_maximalIdeal _).2 hb)
  exact (mem_maximalIdeal _).1 h2 ha

theorem eq_of_powRoots_one {R L : Type} [CommRing R] [Field L] [IsAlgClosed L] (y : R →+* L) (hy : Function.Injective y)
    {N : ℕ} {P Q : R[X]} (h : PowRoots N 1 P Q) : P = Q := by
  obtain ⟨α, h1, h2⟩ := h L y
  simp only [pow_one] at h2
  exact Polynomial.map_injective y hy (h1.trans h2.symm)

theorem noeth {p : ℕ} [Fact p.Prime] {D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} (X : Fam D k m) : IsNoetherianRing X.T := by
  have := X.cover.2.2.2.1
  exact Algebra.FiniteType.isNoetherianRing (WeightAlgebra k m) X.T

theorem prime_mem_axisPrime {p : ℕ} [Fact p.Prime] {D₀ D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} {X : Fam D k m}
    {ρ : Det D.GK (ZMod p) X.T} (a : AxOn D₀ X ρ) : (p : X.T) ∈ a.P := by
  show a.red p = 0
  simp only [AxOn.red, map_natCast]
  rw [← map_natCast (MvPowerSeries.C (σ := Fin D₀.d) (R := ResidueField k.O)), ← map_natCast (residue k.O),
    (residue_eq_zero_iff _).2 (ArtinGaloisProofs.PadicCharacterResidue.p_nonunit p k.O), map_zero]

theorem hatFacts (hAlg : Alg) {p : ℕ} [Fact p.Prime] {D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} (X : Fam D k m)
    (𝔭 : Ideal X.T) [𝔭.IsPrime] (hp : (p : X.T) ∈ 𝔭) :
    ∃ _ : IsLocalRing (Hat 𝔭), IsDomain (Hat 𝔭) ∧ Function.Injective (toHat 𝔭) ∧
      (∀ a, IsUnit (toHat 𝔭 a) ↔ a ∉ 𝔭) ∧ (∀ x : Hat 𝔭, ∃ a, ∃ s ∉ 𝔭, ¬ IsUnit (x * toHat 𝔭 s - toHat 𝔭 a)) := by
  have := noeth X
  obtain ⟨hE, hB, hF, -⟩ := hAlg.2
  obtain ⟨⟨-, hl, -⟩, hinj, hu, happ, -⟩ := hB X.T 𝔭
  obtain ⟨hd, -⟩ := hE p k.O m X.T 𝔭 X.cover hp
  have := X.cover.1
  exact ⟨hl, hd, hinj this, hu, happ⟩


section
variable {p : ℕ} [Fact p.Prime] {𝓦 : FamilySystem p} (𝔰 : CyclicExtensionSetting 𝓦)

theorem gam_red (t : (𝓦.Y 𝔰.i' 𝔰.k).T) : 𝔰.γ t - t ∈ 𝔰.a'.P := by
  show (𝔰.a'.red) (𝔰.γ t - t) = 0
  have h : 𝔰.a'.ax (𝔰.γ t) = 𝔰.a'.ax t := by
    rw [𝔰.pull.1, RingHom.comp_apply, RingHom.comp_apply, 𝔰.gam.inv]
  simp only [AxOn.red, RingHom.comp_apply, map_sub, h, sub_self]

theorem not_isUnit_gammaHat_sub_self (hAlg : Alg) (hl : IsLocalRing (Hat 𝔰.a'.P)) (x : Hat 𝔰.a'.P) : ¬ IsUnit (𝔰.γh x - x) := by
  have := noeth (𝓦.Y 𝔰.i' 𝔰.k)
  obtain ⟨-, hB, -⟩ := hAlg.2
  obtain ⟨-, -, hu, happ, -⟩ := hB _ 𝔰.a'.P
  obtain ⟨a, s, hs, hx⟩ := happ x
  have hγ := 𝔰.hγ
  have n1 : ¬ IsUnit (𝔰.γh (x * toHat _ s - toHat _ a)) := fun h => hx (hγ.1.map_nonunit _ h)
  rw [map_sub, map_mul, hγ.2, hγ.2] at n1
  have n2 : ¬ IsUnit (toHat 𝔰.a'.P (𝔰.γ s - s)) := fun h => ((hu _).1 h) (gam_red 𝔰 s)
  have n3 : ¬ IsUnit (toHat 𝔰.a'.P (𝔰.γ a - a)) := fun h => ((hu _).1 h) (gam_red 𝔰 a)
  have hsu : IsUnit (toHat 𝔰.a'.P s) := (hu s).2 hs
  intro h
  have e : (𝔰.γh x - x) * toHat _ s = (𝔰.γh x * toHat _ (𝔰.γ.toRingHom s) - toHat _ (𝔰.γ.toRingHom a))
      + toHat _ (𝔰.γ a - a) - 𝔰.γh x * toHat _ (𝔰.γ s - s) - (x * toHat _ s - toHat _ a) := by
    simp only [map_sub, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]; ring
  have hm : (𝔰.γh x - x) * toHat _ s ∈ maximalIdeal (Hat 𝔰.a'.P) := by
    rw [e]
    refine sub_mem (sub_mem (add_mem ((mem_maximalIdeal _).2 n1) ((mem_maximalIdeal _).2 n3))
      (Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).2 n2))) ((mem_maximalIdeal _).2 hx)
  exact (mem_maximalIdeal _).1 hm (h.mul hsu)

end

section
variable {p : ℕ} [Fact p.Prime] {𝓦 : FamilySystem p} (𝔰 : CyclicExtensionSetting 𝓦)

theorem eT_inj (hAlg : Alg) : Function.Injective 𝔰.Φ.eT := by
  obtain ⟨-, -, hinj, -⟩ := hatFacts hAlg (𝓦.Y 𝔰.i 𝔰.k) (𝓦.ax 𝔰.i 𝔰.k).P (prime_mem_axisPrime _)
  exact 𝔰.Φ.inj.comp hinj

theorem charZeroK (hAlg : Alg) : CharZero 𝔰.Φ.𝕂 :=
  charZero_of_injective_ringHom (f := (𝔰.Φ.eT.comp (algebraMap (WeightAlgebra (𝓦.cf 𝔰.k) (𝓦.m 𝔰.i)) _)).comp MvPowerSeries.C)
    (((eT_inj 𝔰 hAlg).comp (𝓦.Y 𝔰.i 𝔰.k).cover.2.2.2.2).comp MvPowerSeries.C_injective)

theorem heckeCoeff_fixed_by_automorphism (hL : 𝓦.Laws) (c : ℕ) : 𝔰.γ (((𝓦.Y 𝔰.i' 𝔰.k).H 𝔰.z).coeff c) = ((𝓦.Y 𝔰.i' 𝔰.k).H 𝔰.z).coeff c := by
  have hE := hL.ext 𝔰.h
  have h1 := 𝔰.gam.H 𝔰.z (not_mem_badPlaces_of_split hE 𝔰.spl)
  have h2 : (𝔰.τ : 𝔾 p) • 𝔰.z = 𝔰.z := Place.I_le_D _ 𝔰.tau.1.1
  rw [h2] at h1
  have := congrArg (fun q => q.coeff c) h1
  simpa using this

theorem baseChange_heckePolynomial_coeff (hAlg : Alg) (hL : 𝓦.Laws) (c : ℕ) :
    (𝓦.bc 𝔰.h 𝔰.k).b (((𝓦.Y 𝔰.i' 𝔰.k).H 𝔰.z).coeff c) = ((𝓦.Y 𝔰.i 𝔰.k).H 𝔰.z).coeff c := by
  have hE := hL.ext 𝔰.h
  have h := (𝓦.bc 𝔰.h 𝔰.k).pow 𝔰.z 𝔰.spl.1 (by rw [hL.lev]; exact fun h => h) (by rw [hL.lev]; exact fun h => h) 1
    (resDeg_tot hE 𝔰.cuts 𝔰.spl 𝔰.tot)
  have := eq_of_powRoots_one _ (eT_inj 𝔰 hAlg) h
  rw [this, Polynomial.coeff_map]

end
end ArtinGaloisProofs.r15_1a
