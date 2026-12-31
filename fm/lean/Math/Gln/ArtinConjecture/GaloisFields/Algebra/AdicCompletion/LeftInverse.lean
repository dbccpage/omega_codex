import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Cocycles
import Gln.ArtinConjecture.GaloisFields.Algebra.AdicCompletion.CoefficientRing
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.NeumannSeries.SeriesOrders
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
open scoped TensorProduct
open ArtinGalois.AinfAnnulus

namespace ArtinGaloisProofs.qrmod
noncomputable section
variable (p : ℕ) [Fact p.Prime]

lemma algebraMap_polynomial_C (c : ℤ_[p]) :
    algebraMap (Polynomial ℤ_[p]) (Q p) (Polynomial.C c) = algebraMap ℤ_[p] (Q p) c := by
  rw [algebraMap_annulus_eq_aeval, Polynomial.aeval_C]

lemma N_step (hAS : AnnulusQuotModPIsoCircle p) (q : Q p) (a : Polynomial ℤ_[p])
    (h : algebraMap (Polynomial ℤ_[p]) (Q p) a = (p : Q p) * q) :
    ∃ b : Polynomial ℤ_[p], q = algebraMap (Polynomial ℤ_[p]) (Q p) b := by
  have hN : (p : Polynomial ℤ_[p]) • (Submodule.Quotient.mk q : N p) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨a, ?_⟩
    rw [Algebra.linearMap_apply, h, Algebra.smul_def, map_natCast]
  have h2 := hAS.2 _ hN
  rw [Submodule.Quotient.mk_eq_zero] at h2
  obtain ⟨b, hb⟩ := h2
  exact ⟨b, hb.symm⟩

lemma p_ne : (p : Polynomial ℤ_[p]) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

lemma exists_eq_p_mul_of_algebraMap_eq_p_mul (hAS : AnnulusQuotModPIsoCircle p) (hinj : Function.Injective (algebraMap (Polynomial ℤ_[p]) (Q p)))
    (a : Polynomial ℤ_[p]) (q : Q p) (h : algebraMap _ (Q p) a = (p : Q p) * q) :
    ∃ b : Polynomial ℤ_[p], a = (p : Polynomial ℤ_[p]) * b := by
  obtain ⟨b, hb⟩ := N_step p hAS q a h
  refine ⟨b, hinj ?_⟩
  rw [h, hb, map_mul, map_natCast]

lemma p_reg (hAS : AnnulusQuotModPIsoCircle p) (hinj : Function.Injective (algebraMap (Polynomial ℤ_[p]) (Q p)))
    (q : Q p) (h : (p : Q p) * q = 0) : q = 0 := by
  obtain ⟨b, hb⟩ := N_step p hAS q 0 (by rw [map_zero, h])
  have h1 : algebraMap (Polynomial ℤ_[p]) (Q p) ((p : Polynomial ℤ_[p]) * b) = 0 := by
    rw [map_mul, map_natCast, ← hb, h]
  have h2 : (p : Polynomial ℤ_[p]) * b = 0 := hinj (by rw [h1, map_zero])
  rw [hb, (mul_eq_zero.mp h2).resolve_left (p_ne p), map_zero]

lemma X_reg (h7 : 7 ≤ p) (hAS : AnnulusQuotModPIsoCircle p) (q a : Q p) (h : X p * q = (p : Q p) * a) :
    ∃ b, q = (p : Q p) * b := by
  obtain ⟨hinj, z, hz⟩ := ArtinGalois.TorVanishingStrictness.qFactsC_holds p h7
  obtain ⟨Φ, -, hker, hX, -⟩ := hAS.1 z hz
  have h0 : Φ (X p * q) = 0 := (hker _).2 ⟨a, 0, by rw [h, map_zero, add_zero]⟩
  rw [hX] at h0
  have hΦ : Φ q = 0 := by
    unfold ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow at h0
    have h1 := Finsupp.mapDomain_injective (add_left_injective ((1 : ℕ) : ℤ))
      (h0.trans Finsupp.mapDomain_zero.symm)
    rw [pow_one] at h1
    exact (smul_eq_zero.mp h1).resolve_left (ArtinGaloisProofs.gap178k.varpi_ne hz)
  obtain ⟨a', r, hq⟩ := (hker q).1 hΦ
  have hr : algebraMap (Polynomial ℤ_[p]) (Q p) (Polynomial.X * r) = (p : Q p) * (a - X p * a') := by
    rw [map_mul, algebraMap_annulus_X]
    rw [hq] at h
    linear_combination h
  obtain ⟨b, hb⟩ := exists_eq_p_mul_of_algebraMap_eq_p_mul p hAS hinj _ _ hr
  have hdvd : Polynomial.C (p : ℤ_[p]) ∣ r := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← Polynomial.coeff_X_mul, hb, ← map_natCast Polynomial.C p, Polynomial.coeff_C_mul]
    exact dvd_mul_right _ _
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨a' + algebraMap _ (Q p) c, ?_⟩
  rw [hq, hc, map_mul, algebraMap_polynomial_C, map_natCast]
  ring

lemma flat_padicInt_of_annulusQuotModPIsoCircle (hAS : AnnulusQuotModPIsoCircle p) (hinj : Function.Injective (algebraMap (Polynomial ℤ_[p]) (Q p))) :
    Module.Flat ℤ_[p] (Q p) := by
  have : Module.IsTorsionFree ℤ_[p] (Q p) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c q hcq
    by_cases hc : c = 0
    · exact Or.inl hc
    right
    rw [PadicInt.unitCoeff_spec hc] at hcq
    replace hcq : algebraMap ℤ_[p] (Q p) ((PadicInt.unitCoeff hc : ℤ_[p]) * (p : ℤ_[p]) ^ c.valuation) * q = 0 := by
      rw [← Algebra.smul_def]; exact hcq
    rw [map_mul, map_pow, map_natCast] at hcq
    have hu : IsUnit (algebraMap ℤ_[p] (Q p) (PadicInt.unitCoeff hc : ℤ_[p])) :=
      (Units.isUnit _).map _
    rw [mul_assoc, hu.mul_right_eq_zero] at hcq
    have hpow : ∀ (n : ℕ) (q : Q p), (p : Q p) ^ n * q = 0 → q = 0 := by
      intro n
      induction n with
      | zero => intro q hq; simpa using hq
      | succ n ih =>
        intro q hq
        exact p_reg p hAS hinj q (ih _ (by rw [← mul_assoc, ← pow_succ]; exact hq))
    exact hpow _ q hcq
  infer_instance

abbrev P : Submodule ℤ_[p] (Q p) := IsLocalRing.maximalIdeal ℤ_[p] • (⊤ : Submodule ℤ_[p] (Q p))

lemma mem_P (q : Q p) : q ∈ P p ↔ ∃ b, (p : Q p) * b = q := by
  show q ∈ IsLocalRing.maximalIdeal ℤ_[p] • (⊤ : Submodule ℤ_[p] (Q p)) ↔ _
  rw [PadicInt.maximalIdeal_eq_span_p, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  have e : ∀ b : Q p, (p : ℤ_[p]) • b = (p : Q p) * b := fun b => by
    have h := Algebra.smul_def (R := ℤ_[p]) (A := Q p) (p : ℤ_[p]) b
    rw [map_natCast] at h
    exact h
  simp [e]

lemma exists_lam (h7 : 7 ≤ p) (hAS : AnnulusQuotModPIsoCircle p) :
    ∃ lam : Q p →ₗ[ℤ_[p]] Q p ⧸ P p, ∀ q, lam (X p * q) = (P p).mkQ q := by
  have hle : P p ≤ (P p).comap (LinearMap.mulLeft ℤ_[p] (X p)) := by
    intro q hq
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mem_P]
    rw [mem_P] at hq
    obtain ⟨b, rfl⟩ := hq
    exact ⟨X p * b, by ring⟩
  let Xb : Q p ⧸ P p →ₗ[ℤ_[p]] Q p ⧸ P p := (P p).mapQ (P p) (LinearMap.mulLeft ℤ_[p] (X p)) hle
  have hsmK : ∀ (c : ℤ_[p]) (v : Q p ⧸ P p), (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p]) c : ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) • v = c • v :=
    fun c v => by rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
  let Xk : Q p ⧸ P p →ₗ[ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]] Q p ⧸ P p :=
    { toFun := Xb
      map_add' := Xb.map_add
      map_smul' := fun k v => by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective k
        simp only [RingHom.id_apply]
        rw [hsmK, hsmK, Xb.map_smul] }
  have hinjX : ∀ v, Xk v = 0 → v = 0 := by
    intro v hv
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have h1 : Xb (Submodule.Quotient.mk q) = 0 := hv
    rw [Submodule.mapQ_apply, LinearMap.mulLeft_apply, Submodule.Quotient.mk_eq_zero, mem_P] at h1
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := X_reg p h7 hAS q a ha.symm
    rw [Submodule.Quotient.mk_eq_zero, mem_P]
    exact ⟨b, hb.symm⟩
  letI : Field (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) := Ideal.Quotient.field _
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (K := ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) Xk
    (LinearMap.ker_eq_bot (f := Xk) |>.mpr ((injective_iff_map_eq_zero Xk).mpr hinjX))
  let lam0 : Q p ⧸ P p →ₗ[ℤ_[p]] Q p ⧸ P p := g.restrictScalars ℤ_[p]
  refine ⟨lam0.comp (P p).mkQ, fun q => ?_⟩
  have h2 := LinearMap.congr_fun hg (Submodule.Quotient.mk q)
  simpa [lam0, Xk, Xb] using h2

end
end ArtinGaloisProofs.qrmod
