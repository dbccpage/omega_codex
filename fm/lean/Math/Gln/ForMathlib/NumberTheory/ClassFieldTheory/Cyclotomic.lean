import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Frobenius.Basic
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.NormGroup
import Gln.ForMathlib.NumberTheory.NumberField.RootsOfUnityValuation

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical Pointwise IsMulCommutative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem IsFrobeniusAbove.apply_of_pow_eq_one (k : ℕ) (v : NonzeroPrime K) (hv : ¬ v.asIdeal ∣ Ideal.span {(k : 𝓞 K)}) (σ : Gal(L/K))
    (h : IsFrobeniusAbove v σ) (ζ : L) (hζ : ζ ^ k = 1) : σ ζ = ζ ^ (Ideal.absNorm v.asIdeal) := by
  obtain ⟨w, rfl, hw⟩ := h
  have hk := natCast_notMem_of_not_under_dvd k w hv
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (by simp)
  let ζ' : 𝓞 L := ⟨ζ, IsIntegral.of_pow (Nat.pos_of_ne_zero hk0) (hζ ▸ isIntegral_one)⟩
  have h1 : ζ' ^ k = 1 := RingOfIntegers.ext (by simp only [map_pow, map_one]; exact hζ)
  have h2 := congrArg (fun x : 𝓞 L => (x : L)) (hw.apply_of_pow_eq_one h1 hk)
  rw [Ideal.absNorm_apply]
  exact h2

omit [NumberField K] in
theorem apply_eq_of_mem_inertia_of_pow_eq_one (k : ℕ) (w : NonzeroPrime L) (hk : (k : 𝓞 L) ∉ w.asIdeal) (σ : Gal(L/K))
    (hσ : σ ∈ w.asIdeal.inertia Gal(L/K)) (ζ : L) (hζ : ζ ^ k = 1) : σ ζ = ζ := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hk (by simp)
  let ζ' : 𝓞 L := ⟨ζ, IsIntegral.of_pow (Nat.pos_of_ne_zero hk0) (hζ ▸ isIntegral_one)⟩
  exact eq_of_pow_eq_one_of_valuation_sub_lt (w.valuation L) (Nat.pos_of_ne_zero hk0)
    (valuation_natCast_eq_one k w (by rwa [Ideal.dvd_span_singleton])) (by rw [← map_pow, hζ, map_one]) hζ
    ((w.valuation_lt_one_iff_mem (σ • ζ' - ζ')).2 (hσ ζ'))

theorem map_principalIdeal_eq_absNorm (k : ℕ) [NeZero k] (ψ : IdealGroup K →* (ZMod k)ˣ)
    (hψ : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ Ideal.span {(k : 𝓞 K)} →
      (ψ (ofPrime v) : ZMod k) = (Ideal.absNorm v.asIdeal : ℕ))
    (a : 𝓞 K) (ha : a ≠ 0) (hak : a - 1 ∈ Ideal.span {(k : 𝓞 K)}) :
    (ψ (principalIdeal (a : K)) : ZMod k) = (Ideal.absNorm (Ideal.span {a}) : ℕ) := by
  suffices ∀ I : Ideal (𝓞 K), I ≠ 0 → (∀ v : NonzeroPrime K, v.asIdeal ∣ I → ¬ v.asIdeal ∣ Ideal.span {(k : 𝓞 K)}) →
      (ψ (ofIdeal I) : ZMod k) = (Ideal.absNorm I : ℕ) by
    rw [← ofIdeal_span_singleton ha]
    refine this _ (by simpa using ha) fun v hv hvk => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    simpa using Ideal.sub_mem _ (Ideal.dvd_span_singleton.1 hv) (Ideal.le_of_dvd hvk hak)
  intro I
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h
  | h₂ I hI =>
    intro _ _
    rw [isUnit_iff_eq_one.1 hI, ofIdeal_one, map_one, map_one, Units.val_one, Nat.cast_one]
  | h₃ I P hI hP ih =>
    intro _ hco
    let v : NonzeroPrime K := .ofPrime hP
    rw [ofIdeal_mul hP.ne_zero hI, map_mul, Units.val_mul, ih hI (fun u hu => hco u (hu.mul_left P)),
      show ofIdeal P = ofPrime v from ofIdeal_asIdeal v, hψ v (hco v (dvd_mul_right _ _)), map_mul, Nat.cast_mul]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem totient_le_finrank (k : ℕ) [NeZero k] (hk : IsCoprime (k : ℤ) (discr K))
    (ζ : L) (hζ : IsPrimitiveRoot ζ k) : k.totient ≤ Module.finrank K L := by
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsGalois ℚ (IntermediateField.adjoin ℚ {ζ}) := IsCyclotomicExtension.isGalois {k} ℚ _
  set K₂ := (IsScalarTower.toAlgHom ℚ K L).fieldRange
  let f : K ≃ₐ[ℚ] K₂ := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ K L)
  have h : IsCoprime (discr (IntermediateField.adjoin ℚ {ζ})) (discr K₂) := by
    rw [← NumberField.discr_eq_discr_of_algEquiv K f, Int.isCoprime_iff_nat_coprime,
      IsCyclotomicExtension.Rat.natAbs_discr k]
    refine Nat.Coprime.coprime_div_left ?_ (Nat.prod_primeFactors_pow_totient_ediv_dvd (NeZero.pos _))
    refine Nat.Coprime.pow_left _ ?_
    simpa using Int.isCoprime_iff_nat_coprime.1 hk
  have hd := (NumberField.linearDisjoint_of_isGalois_isCoprime_discr L _ _ h).finrank_sup
  rw [IsCyclotomicExtension.finrank (IntermediateField.adjoin ℚ {ζ})
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos k)), ← f.toLinearEquiv.finrank_eq] at hd
  have hle := Submodule.finrank_le (IntermediateField.adjoin ℚ {ζ} ⊔ K₂).toSubalgebra.toSubmodule
  rw [← Module.finrank_mul_finrank ℚ K L] at hle
  change Module.finrank ℚ ↥(IntermediateField.adjoin ℚ {ζ} ⊔ K₂) ≤ _ at hle
  rw [hd, mul_comm] at hle
  exact Nat.le_of_mul_le_mul_left hle Module.finrank_pos

theorem unramifiedOutside_cyclotomic (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} K L] : UnramifiedOutside L (Ideal.span {(k : 𝓞 K)}) := by
  have : IsGalois K L := IsCyclotomicExtension.isGalois {k} K L
  intro v hv
  obtain ⟨w, rfl⟩ := exists_under_eq (L := L) v
  rw [isUnramifiedIn_under_iff_inertia_eq_bot, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  have hζ := IsCyclotomicExtension.zeta_spec k K L
  apply hζ.autToPow_injective K
  rw [map_one]
  apply Units.ext
  have h := hζ.autToPow_spec K σ
  rw [apply_eq_of_mem_inertia_of_pow_eq_one k w (natCast_notMem_of_not_under_dvd k w hv) σ hσ _ hζ.pow_eq_one] at h
  replace h := h.trans (pow_one (IsCyclotomicExtension.zeta k K L)).symm
  rw [pow_eq_pow_mod 1 hζ.pow_eq_one] at h
  have h' := hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt _ (NeZero.pos k)) h
  rw [← ZMod.natCast_zmod_val (((hζ.autToPow K) σ : (ZMod k)ˣ) : ZMod k), h', ZMod.natCast_mod]
  simp

theorem rayIdeals_le_ker_artinMap_cyclotomic (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} K L] [IsAbelianGalois K L] :
    rayIdeals (Ideal.span {(k : 𝓞 K)}) ≤ (artinMap L).ker := by
  have hζ := IsCyclotomicExtension.zeta_spec k K L
  rw [rayIdeals, Subgroup.closure_le]
  rintro d ⟨a, ha, hak, hpos, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  apply hζ.autToPow_injective K
  rw [map_one]
  apply Units.ext
  have h := map_principalIdeal_eq_absNorm k ((hζ.autToPow K).comp (artinMap L)) (fun v hv => ?_) a ha hak
  · rw [MonoidHom.comp_apply] at h
    rw [h, Ideal.absNorm_span_singleton, ← Int.cast_natCast,
      Int.natAbs_of_nonneg (norm_int_pos_of_isTotallyPositive a ha hpos).le, norm_intCast_eq_of_sub_mem_span k hak]
    simp
  · have h1 := IsFrobeniusAbove.apply_of_pow_eq_one k v hv _ (isFrobeniusAbove_frobeniusElement (L := L) v) _ hζ.pow_eq_one
    rw [← hζ.autToPow_spec K (frobeniusElement L v), pow_eq_pow_mod _ hζ.pow_eq_one] at h1
    have h1 := hζ.pow_inj (Nat.mod_lt _ (NeZero.pos k)) (Nat.mod_lt _ (NeZero.pos k))
      (h1.trans (pow_eq_pow_mod _ hζ.pow_eq_one))
    rw [MonoidHom.comp_apply, artinMap_ofPrime, ← ZMod.natCast_zmod_val (((hζ.autToPow K) (frobeniusElement L v) : (ZMod k)ˣ) : ZMod k)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h1

theorem exists_gal_apply_eq_pow_of_coprime_discr (k : ℕ) [NeZero k] [IsCyclotomicExtension {k} K L] (hk : IsCoprime (k : ℤ) (discr K))
    (ζ : L) (hζ : IsPrimitiveRoot ζ k) (j : ℕ) (hj : j.Coprime k) : ∃ σ : Gal(L/K), σ ζ = ζ ^ j := by
  have : IsGalois K L := IsCyclotomicExtension.isGalois {k} K L
  have hb : Function.Bijective (hζ.autToPow K) := by
    refine (hζ.autToPow_injective K).bijective_of_nat_card_le ?_
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, IsGalois.card_aut_eq_finrank]
    exact totient_le_finrank k hk ζ hζ
  obtain ⟨σ, hσ⟩ := hb.2 (ZMod.unitOfCoprime j hj)
  refine ⟨σ, ?_⟩
  rw [← hζ.autToPow_spec K σ, hσ, ZMod.coe_unitOfCoprime, ZMod.val_natCast, ← pow_eq_pow_mod _ hζ.pow_eq_one]

end ClassFieldTheory
