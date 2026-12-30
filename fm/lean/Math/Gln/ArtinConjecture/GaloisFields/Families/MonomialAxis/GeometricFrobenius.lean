import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.FiniteIndexSubgroup
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinSoluble

variable {p : ℕ} [Fact p.Prime]

theorem mk_inv_frobenius_pow_smul {v : QPlace} {F : GQ} (hF : v.IsFrob F) (n : ℕ) (x : AlgebraicIntegers₃) :
    Ideal.Quotient.mk v.ideal ((F⁻¹) ^ n • x) = Ideal.Quotient.mk v.ideal x ^ (v.char ^ n) := by
  have h := (QPlace.isFrob_iff_isFrob_ideal_inv).1 hF
  have hc := FrobeniusInertiaGalois₂.card_bot v.char_prime v.isMaximal v.char_mem
  have := FrobeniusInertiaGalois₂.frob_pow h n x
  rwa [hc] at this

theorem mk_inertia_smul {v : QPlace} {i : GQ} (hi : i ∈ v.I) (x : AlgebraicIntegers₃) :
    Ideal.Quotient.mk v.ideal (i • x) = Ideal.Quotient.mk v.ideal x :=
  Ideal.Quotient.eq.2 (hi x)

theorem frob_bridge {F0 : DworkFamily.St.Fld} [NumberField F0] {K : LimitField p}
    (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois p g ∈ DworkFamily.St.Gal F0) {w : Place p} {v : QPlace}
    (hD : Set.BijOn (toAbsoluteGalois p) w.D v.D) (hI : Set.BijOn (toAbsoluteGalois p) w.I v.I)
    (hFr : ∀ φ, w.IsFrobQ φ → v.IsFrob (toAbsoluteGalois p φ)) {φ : 𝔾 p} (hφ : w.IsFrob K φ) :
    DworkFamily.St.IsFrob F0 v.ideal (toAbsoluteGalois p φ)⁻¹ := by
  obtain ⟨hφK, φ₀, h0, hrel⟩ := hφ
  haveI := v.isMaximal
  set r := w.resDeg K with hr
  set P := v.ideal with hP
  have hF : v.IsFrob (toAbsoluteGalois p φ₀) := hFr φ₀ h0
  have hA : ∀ x, Ideal.Quotient.mk P ((toAbsoluteGalois p φ)⁻¹ • x) = Ideal.Quotient.mk P x ^ (v.char ^ r) := by
    intro x
    have hi : toAbsoluteGalois p ((φ₀ ^ r)⁻¹ * φ) ∈ v.I := hI.mapsTo hrel
    have e : (toAbsoluteGalois p φ)⁻¹ = (toAbsoluteGalois p ((φ₀ ^ r)⁻¹ * φ))⁻¹ * ((toAbsoluteGalois p φ₀)⁻¹) ^ r := by
      rw [map_mul, map_inv, map_pow]; group
    rw [e, mul_smul, mk_inertia_smul (inv_mem hi), mk_inv_frobenius_pow_smul hF]
  set R0 := NumberField.RingOfIntegers F0 ⧸ P.under (NumberField.RingOfIntegers F0)
  haveI : Finite R0 := Ideal.finiteQuotientOfFreeOfNeBot _ (FrobeniusInertiaGalois₂.under_ne_bot F0 P)
  letI : Fintype R0 := Fintype.ofFinite R0
  letI : Field R0 := Ideal.Quotient.field _
  let ι : R0 →+* AlgebraicIntegers₃ ⧸ P := Ideal.quotientMap P (algebraMap _ _) le_rfl
  have hι : Function.Injective ι := Ideal.quotientMap_injective
  have hfix : ∀ a : R0, a ^ (v.char ^ r) = a := by
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    apply hι
    have h1 : ι (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk P (algebraMap _ AlgebraicIntegers₃ b) := rfl
    rw [map_pow, h1, ← hA, FrobeniusInertiaGalois₂.smul_alg (inv_mem ((hK φ).1 hφK))]
  have hl : 1 < v.char ^ r := Nat.one_lt_pow (Place.resDeg_pos K w).ne' v.char_prime.one_lt
  have hB1 : Fintype.card R0 ≤ v.char ^ r := by
    have hne := FiniteField.X_pow_card_sub_X_ne_zero R0 hl
    have := Polynomial.card_le_degree_of_subset_roots (p := (Polynomial.X ^ (v.char ^ r) - Polynomial.X : Polynomial R0))
      (Z := Finset.univ) (fun a _ => by
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, hfix a, sub_self])
    rwa [FiniteField.X_pow_card_sub_X_natDegree_eq R0 hl, Finset.card_univ] at this
  haveI : CharP R0 v.char := (CharP.charP_iff_prime_eq_zero v.char_prime).2 (by
    have : ((v.char : NumberField.RingOfIntegers F0)) ∈ P.under (NumberField.RingOfIntegers F0) :=
      (FrobeniusInertiaGalois₂.nat_mem_under F0 P v.char).2 v.char_mem
    simpa using (Ideal.Quotient.eq_zero_iff_mem.2 this))
  obtain ⟨s, -, hs⟩ := FiniteField.card R0 v.char
  obtain ⟨g, hg⟩ := FrobeniusInertiaGalois₂.exists_frob F0 P
  have hq : Nat.card R0 = v.char ^ (s : ℕ) := by rw [Nat.card_eq_fintype_card, hs]
  have hgD : g⁻¹ ∈ v.D := by rw [QPlace.D_eq]; exact inv_mem (FrobeniusInertiaGalois₂.frob_Dec hg)
  obtain ⟨y, hyD, hy⟩ := hD.surjOn hgD
  have hyK : y ∈ K := (hK y).2 (by rw [hy]; exact inv_mem hg.1)
  have hmemD : (φ₀ ^ (s : ℕ))⁻¹ * y ∈ w.D := mul_mem (inv_mem (pow_mem (Place.Aux.frob_mem h0) _)) hyD
  have hmemI' : toAbsoluteGalois p ((φ₀ ^ (s : ℕ))⁻¹ * y) ∈ v.I := by
    intro x
    rw [map_mul, map_inv, map_pow, hy]
    have e1 : Ideal.Quotient.mk P (g • (g⁻¹ • x)) = Ideal.Quotient.mk P (g⁻¹ • x) ^ Nat.card R0 :=
      Ideal.Quotient.eq.2 (hg.2 _)
    rw [smul_inv_smul] at e1
    change (((toAbsoluteGalois p) φ₀ ^ (s : ℕ))⁻¹ * g⁻¹) • x - x ∈ v.ideal
    rw [← Ideal.Quotient.eq, mul_smul, ← inv_pow, mk_inv_frobenius_pow_smul hF, ← hq, ← e1]
  have hmemI : (φ₀ ^ (s : ℕ))⁻¹ * y ∈ w.I := by
    obtain ⟨i, hiI, hi⟩ := hI.surjOn hmemI'
    rw [← hD.injOn (Place.I_le_D w hiI) hmemD hi]; exact hiI
  have hdvd : r ∣ (s : ℕ) := (Place.Aux.resDeg_dvd_iff h0 K s).2 ⟨y, hyK, hmemI⟩
  have hB2 : v.char ^ r ≤ Fintype.card R0 := by
    rw [hs]; exact Nat.le_of_dvd (pow_pos v.char_prime.pos _) (pow_dvd_pow _ (Nat.le_of_dvd s.pos hdvd))
  have hcard : Nat.card R0 = v.char ^ r := by rw [Nat.card_eq_fintype_card]; exact le_antisymm hB1 hB2
  refine ⟨inv_mem ((hK φ).1 hφK), fun x => ?_⟩
  rw [← Ideal.Quotient.eq, hA, map_pow]
  show _ = _ ^ Nat.card R0
  rw [hcard]

end ArtinGaloisProofs.rk_ax
