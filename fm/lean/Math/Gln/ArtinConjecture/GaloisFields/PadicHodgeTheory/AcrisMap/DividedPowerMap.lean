import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AcrisMap.AdicCompletion
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.AinfAnnulus ArtinGaloisProofs.annulusQuotModPIsoCircle_holds
namespace ArtinGaloisProofs.beta178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem φA_tm' (x : Fl p) : φA (tm x) = tm (x ^ p) := by
  simp [φA, WittVector.map_teichmuller, frobenius_def]

def itA : ℕ → (Ainf p →+* Ainf p)
  | 0 => RingHom.id _
  | k + 1 => (φA (p := p)).toRingHom.comp (itA k)

theorem iterFrobeniusAinf_succ (k : ℕ) (a : Ainf p) : itA (k + 1) a = φA (itA k a) := rfl

theorem iterFrobeniusAinf_apply (k : ℕ) (a : Ainf p) : itA k a = (⇑(φA (p := p)))^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterFrobeniusAinf_succ, ih, Function.iterate_succ_apply']

theorem iterFrobeniusAinf_u (k : ℕ) : itA k (u p) = u p ^ p ^ k := by
  induction k with
  | zero => simp [itA]
  | succ k ih =>
    rw [iterFrobeniusAinf_succ, ih, map_pow, u, φA_tm']
    change (WittVector.teichmuller p (tiltOfP p ^ p)) ^ p ^ k = (WittVector.teichmuller p (tiltOfP p)) ^ p ^ (k + 1)
    rw [map_pow, ← pow_mul, pow_succ']

theorem iterFrobeniusAinf_galois (k : ℕ) (g : Γ p) (a : Ainf p) : itA k (σA g a) = σA g (itA k a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterFrobeniusAinf_succ, iterFrobeniusAinf_succ, ih, σA_φA]

theorem iterFrobeniusAinf_xi (k : ℕ) : itA k (xi p) = (p : Ainf p) - u p ^ p ^ k := by
  rw [xi, map_sub, map_natCast, ← iterFrobeniusAinf_u]; rfl

theorem u_pow_p : algebraMap (Ainf p) (Q p) (u p ^ p) = X p * Z p := by
  rw [X, mul_assoc, Y_mul_Z, ← map_mul, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le]

section S
variable (n : ℕ)

abbrev DividedPowerQuotientRing : Type := DividedPowerRelationQuotient (p := p) (p ^ n)

def ψ0 : Ainf p →+* DividedPowerQuotientRing (p := p) n :=
  (Ideal.Quotient.mk _).comp (Polynomial.C.comp ((algebraMap (Ainf p) (Q p)).comp (itA (n + 1))))

def DividedPowerGenerator : DividedPowerQuotientRing (p := p) n := Ideal.Quotient.mk _ Polynomial.X

def OneSubGeneratorMulPow : DividedPowerQuotientRing (p := p) n := 1 - DividedPowerGenerator n * Ideal.Quotient.mk _ (Polynomial.C (Z p ^ p ^ n))

theorem quotient_mk_X_pow : (Ideal.Quotient.mk (Ideal.span {pMulSubXPowRelation (p := p) (p ^ n)}) (Polynomial.C (X p ^ p ^ n))) =
    (p : DividedPowerQuotientRing (p := p) n) * DividedPowerGenerator n := by
  have : Ideal.Quotient.mk (Ideal.span {pMulSubXPowRelation (p := p) (p ^ n)})
      (Polynomial.C (p : Q p) * Polynomial.X - Polynomial.C (X p ^ p ^ n)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  rw [map_sub, map_mul, sub_eq_zero] at this
  rw [← this, map_natCast Polynomial.C, map_natCast, DividedPowerGenerator]

theorem ψ0_xi : ψ0 n (xi p) = (p : DividedPowerQuotientRing (p := p) n) * OneSubGeneratorMulPow n := by
  have e : ψ0 n (xi p) = Ideal.Quotient.mk _ (Polynomial.C (algebraMap (Ainf p) (Q p) (itA (n + 1) (xi p)))) := rfl
  rw [e, iterFrobeniusAinf_xi, pow_succ', pow_mul, map_sub, map_pow, u_pow_p, mul_pow]
  simp only [map_sub, map_mul, map_natCast]
  rw [quotient_mk_X_pow, OneSubGeneratorMulPow]; ring

abbrev DividedPowerQuotientInvertP : Type := Localization.Away (p : DividedPowerQuotientRing (p := p) n)

theorem SN_nonZeroDivisor (k : ℕ) (s : DividedPowerQuotientRing (p := p) n) (h : s * (p : DividedPowerQuotientRing (p := p) n) ^ k = 0) : s = 0 := by
  induction k generalizing s with
  | zero => simpa using h
  | succ k ih => exact relationQuotient_p_torsionFree _ s (ih _ (by rw [← h]; ring))

theorem ιS_inj : Function.Injective (algebraMap (DividedPowerQuotientRing (p := p) n) (DividedPowerQuotientInvertP (p := p) n)) := by
  apply IsLocalization.injective (M := Submonoid.powers (p : DividedPowerQuotientRing (p := p) n))
  rintro _ ⟨k, rfl⟩
  exact mem_nonZeroDivisors_iff.2 ⟨fun s hs => SN_nonZeroDivisor n k s (by rw [mul_comm]; exact hs), fun s hs => SN_nonZeroDivisor n k s hs⟩

theorem p_unit : IsUnit ((p : DividedPowerQuotientInvertP (p := p) n)) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := DividedPowerQuotientInvertP (p := p) n) (p : DividedPowerQuotientRing (p := p) n)

theorem unit_p : IsUnit (((algebraMap (DividedPowerQuotientRing (p := p) n) (DividedPowerQuotientInvertP (p := p) n)).comp (ψ0 n)) (p : Ainf p)) := by
  rw [map_natCast]; exact p_unit n

def Λ : AinfP p →+* DividedPowerQuotientInvertP (p := p) n := IsLocalization.Away.lift (p : Ainf p) (unit_p n)

theorem Λ_alg (a : Ainf p) : Λ n (algebraMap (Ainf p) (AinfP p) a) = algebraMap (DividedPowerQuotientRing (p := p) n) (DividedPowerQuotientInvertP (p := p) n) (ψ0 n a) :=
  IsLocalization.Away.lift_eq _ _ _

theorem fact_unit (m : ℕ) : IsUnit ((m.factorial : ℕ) : DividedPowerQuotientInvertP (p := p) n) := by
  obtain ⟨c, hc⟩ := exists_pow_div_factorial (p := p) m
  have h := congrArg (((algebraMap (DividedPowerQuotientRing (p := p) n) (DividedPowerQuotientInvertP (p := p) n)).comp (ψ0 n)).comp (algebraMap ℤ_[p] (Ainf p))) hc
  simp only [map_mul, map_natCast, map_pow] at h
  exact isUnit_of_mul_isUnit_left (h ▸ (p_unit n).pow m)

theorem range_mem (y : AinfP p) (hy : y ∈ Acris0 p) : ∃ s, algebraMap (DividedPowerQuotientRing (p := p) n) (DividedPowerQuotientInvertP (p := p) n) s = Λ n y := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, m, hm⟩ := hy
    have hx' : x ∈ Ideal.span {xi p} := by rw [← ker_θ]; exact hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx'
    obtain ⟨c, hc⟩ := exists_pow_div_factorial (p := p) m
    have hc' : (m.factorial : DividedPowerQuotientRing (p := p) n) * ψ0 n (algebraMap ℤ_[p] (Ainf p) c) = (p : DividedPowerQuotientRing (p := p) n) ^ m := by
      have := congrArg (fun t => ψ0 n (algebraMap ℤ_[p] (Ainf p) t)) hc
      simpa using this
    have hs : (m.factorial : DividedPowerQuotientRing (p := p) n) * (ψ0 n (algebraMap ℤ_[p] (Ainf p) c) * (ψ0 n a * OneSubGeneratorMulPow n) ^ m) =
        ψ0 n (a * xi p) ^ m := by
      rw [map_mul, ψ0_xi]
      linear_combination (ψ0 n a * OneSubGeneratorMulPow n) ^ m * hc'
    refine ⟨ψ0 n (algebraMap ℤ_[p] (Ainf p) c) * (ψ0 n a * OneSubGeneratorMulPow n) ^ m, ?_⟩
    apply (fact_unit n m).mul_left_cancel
    calc ((m.factorial : ℕ) : DividedPowerQuotientInvertP (p := p) n) * algebraMap (DividedPowerQuotientRing (p := p) n) (DividedPowerQuotientInvertP (p := p) n) (ψ0 n (algebraMap ℤ_[p] (Ainf p) c) * (ψ0 n a * OneSubGeneratorMulPow n) ^ m)
        = algebraMap (DividedPowerQuotientRing (p := p) n) (DividedPowerQuotientInvertP (p := p) n) ((m.factorial : DividedPowerQuotientRing (p := p) n) * (ψ0 n (algebraMap ℤ_[p] (Ainf p) c) * (ψ0 n a * OneSubGeneratorMulPow n) ^ m)) := by
          simp only [map_mul, map_natCast, map_pow]
      _ = Λ n (algebraMap (Ainf p) (AinfP p) (a * xi p)) ^ m := by rw [hs, map_pow, Λ_alg]
      _ = Λ n (((m.factorial : ℕ) : AinfP p) * y) := by rw [← map_pow, ← hm]
      _ = _ := by rw [map_mul, map_natCast]
  | algebraMap r => exact ⟨ψ0 n r, by rw [Λ_alg]⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx; obtain ⟨t, ht⟩ := hy; exact ⟨s + t, by rw [map_add, map_add, hs, ht]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx; obtain ⟨t, ht⟩ := hy; exact ⟨s * t, by rw [map_mul, map_mul, hs, ht]⟩

def e0 : DividedPowerQuotientRing (p := p) n ≃+* (algebraMap (DividedPowerQuotientRing (p := p) n) (DividedPowerQuotientInvertP (p := p) n)).range :=
  RingEquiv.ofBijective (algebraMap (DividedPowerQuotientRing (p := p) n) (DividedPowerQuotientInvertP (p := p) n)).rangeRestrict
    ⟨fun _ _ h => ιS_inj n (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

def β0 : Acris0 p →+* DividedPowerQuotientRing (p := p) n :=
  (e0 n).symm.toRingHom.comp (((Λ n).comp (Acris0 p).val.toRingHom).codRestrict _ fun y => by
    obtain ⟨s, hs⟩ := range_mem n y.1 y.2; exact ⟨s, hs⟩)

theorem ιS_β0 (y : Acris0 p) : algebraMap (DividedPowerQuotientRing (p := p) n) (DividedPowerQuotientInvertP (p := p) n) (β0 n y) = Λ n y.1 :=
  congrArg Subtype.val ((e0 n).apply_symm_apply _)

theorem β0_alg (a : Ainf p) : β0 n (algebraMap (Ainf p) (Acris0 p) a) = ψ0 n a := by
  apply ιS_inj n
  rw [ιS_β0, ← Λ_alg]; rfl
end S

end
end ArtinGaloisProofs.beta178
