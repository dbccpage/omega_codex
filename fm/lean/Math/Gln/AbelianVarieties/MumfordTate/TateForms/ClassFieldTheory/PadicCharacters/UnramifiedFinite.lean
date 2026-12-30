import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.HilbertTheorem94.ClassNumberBound
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.TameInertia
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.PlacesAndInertia
import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.GaloisQuotient
import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.PrincipalUnitsTorsionFree

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem isTotallyComplex_of_I_mem (F₁ : IntermediateField ℚ ℂ) [NumberField F₁] (hI : I ∈ F₁) :
    NumberField.IsTotallyComplex F₁ := by
  refine ⟨fun v => ?_⟩
  rw [NumberField.InfinitePlace.isComplex_iff]
  intro hreal
  rw [NumberField.ComplexEmbedding.isReal_iff] at hreal
  have hi2 : (⟨I, hI⟩ : F₁) ^ 2 = -1 := Subtype.ext (by simp [Complex.I_sq])
  have h1 : v.embedding ⟨I, hI⟩ ^ 2 = -1 := by
    rw [← map_pow, hi2, map_neg, map_one]
  have h2 : (v.embedding ⟨I, hI⟩).im = 0 := by
    have := RingHom.congr_fun hreal ⟨I, hI⟩
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq] at this
    exact Complex.conj_eq_iff_im.1 this
  have h3 := congrArg Complex.re h1
  simp only [sq, Complex.mul_re, h2, mul_zero, sub_zero, Complex.neg_re, Complex.one_re] at h3
  nlinarith [mul_self_nonneg (v.embedding ⟨I, hI⟩).re]

theorem toZModPow_char_pow_factorial_mul_classNumber_eq_one {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F] {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) (c : (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ) (hc : Cont c) (m₀ : ℕ)
    (h : ∀ (q : ℕ) [Fact q.Prime], q = p ∨ m₀ < q → ∀ (ι : Qb →+* PadicAlgCl q) γ,
      Inert ι γ.toRingEquiv → c γ = 1)
    (F₁ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F₁] [NumberField F₁]
    [NumberField.IsTotallyComplex F₁] (hFF₁ : F ≤ F₁)
    (h1p : ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → PadicInt.toZModPow 1 (c γ : ℤ_[p]) = 1)
    (ν : ℕ) (γ : ℂ ≃ₐ[F] ℂ) (hγ : ∀ z ∈ F₁, γ z = z) :
    PadicInt.toZModPow ν ((c γ : ℤ_[p]) ^ ((m₀ ^ Module.finrank ℚ F₁).factorial *
      (NumberField.classNumber F₁).factorial)) = 1 := by
  classical
  set M₀ := (m₀ ^ Module.finrank ℚ F₁).factorial with hM₀
  let e₁ : (ℂ ≃ₐ[F] ℂ) →* (ZMod (p ^ ν))ˣ :=
    (Units.map (PadicInt.toZModPow ν : ℤ_[p] →+* ZMod (p ^ ν)).toMonoidHom).comp c
  have he₁ : ∀ γ, ((e₁ γ : (ZMod (p ^ ν))ˣ) : ZMod (p ^ ν)) = PadicInt.toZModPow ν (c γ : ℤ_[p]) :=
    fun γ => rfl
  let d : (ℂ ≃ₐ[F] ℂ) →* (ZMod (p ^ ν))ˣ := (powMonoidHom M₀).comp e₁
  have hd : ∀ γ, d γ = e₁ γ ^ M₀ := fun γ => rfl
  obtain ⟨Fν, hFν, hcν⟩ := hc ν
  have he₁open : ∃ F₂ : IntermediateField ℚ ℂ, FiniteDimensional ℚ F₂ ∧
      ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₂, γ z = z) → e₁ γ = 1 :=
    ⟨Fν, hFν, fun γ hγ => Units.ext (by rw [he₁]; exact hcν γ hγ)⟩
  have hdopen : ∃ F₂ : IntermediateField ℚ ℂ, FiniteDimensional ℚ F₂ ∧
      ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₂, γ z = z) → d γ = 1 := by
    obtain ⟨F₂, hF₂, hF₂'⟩ := he₁open
    exact ⟨F₂, hF₂, fun γ hγ => by rw [hd, hF₂' γ hγ, one_pow]⟩
  obtain ⟨L₁, hL₁, hL₁fin, mem₁, closed₁, st₁⟩ := fixedField_kernel_fixes_and_stable hFF₁ e₁ he₁open
  obtain ⟨L, hL, hIsLocallyFiniteVector, mem, closed, st⟩ := fixedField_kernel_fixes_and_stable hFF₁ d hdopen
  haveI := hL₁fin
  haveI := hIsLocallyFiniteVector
  haveI : Fact (F₁ ≤ L₁) := ⟨hL₁⟩
  haveI : Fact (F₁ ≤ L) := ⟨hL⟩
  haveI : NumberField L₁ := ⟨⟩
  haveI : NumberField L := ⟨⟩
  haveI : IsGalois F₁ L₁ := isGalois_of_forall_exists_restrict hFF₁ (exists_algEquiv_restrict_of_stable st₁)
  haveI : IsGalois F₁ L := isGalois_of_forall_exists_restrict hFF₁ (exists_algEquiv_restrict_of_stable st)
  haveI : FiniteDimensional F₁ L := FiniteDimensional.right ℚ F₁ L
  obtain ⟨φ₁, hφ₁inj, hφ₁⟩ := exists_injective_hom_galois_eq_on_restrict hFF₁ e₁ mem₁ closed₁
  obtain ⟨φ, hφinj, hφ⟩ := exists_injective_hom_galois_eq_on_restrict hFF₁ d mem closed
  haveI : IsCyclic (ZMod (p ^ ν))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p (Fact.out) (by omega) ν
  haveI : IsCyclic (L ≃ₐ[F₁] L) := isCyclic_of_injective φ hφinj
  have ab₁ : ∀ σ τ : L₁ ≃ₐ[F₁] L₁, σ * τ = τ * σ := fun σ τ =>
    hφ₁inj (by rw [map_mul, map_mul, mul_comm])
  have hle : L₁ ≤ Qb := fun x hx => (mem_algebraicClosure_iff').2
    ((IsIntegral.of_finite ℚ (⟨x, hx⟩ : L₁)).map L₁.val)
  have tame : ∀ (q : ℕ) [Fact q.Prime], q ≠ p → q ≤ m₀ → ∀ (ι : Qb →+* PadicAlgCl q)
      (γ : ℂ ≃ₐ[F] ℂ), (∀ z ∈ F₁, γ z = z) → Inert ι γ.toRingEquiv → d γ = 1 := by
    intro q _ hqp hqm ι γ hγ hin
    obtain ⟨τ₁, hτ₁⟩ := exists_algEquiv_restrict_of_stable st₁ γ hγ
    let incl : L₁ →+* Qb := (IntermediateField.inclusion hle).toRingHom
    let jO : 𝓞 L₁ →+* PadicAlgCl q := (ι.comp incl).comp (algebraMap (𝓞 L₁) L₁)
    have hjint : ∀ x : 𝓞 L₁, ‖jO x‖ ≤ 1 := fun x => padicAlgCl_norm_le_one_of_isIntegral
      ((NumberField.RingOfIntegers.isIntegral_coe x).map (ι.comp incl).toIntAlgHom)
    have hjq : ‖jO (q : 𝓞 L₁)‖ = (q : ℝ)⁻¹ := by
      rw [map_natCast, padicAlgCl_norm_natCast₂, Padic.norm_p]
    have hq1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
    let P₁ : Ideal (𝓞 L₁) :=
      { carrier := {x | ‖jO x‖ < 1}
        add_mem' := fun {a b} ha hb => by
          show ‖jO (a + b)‖ < 1
          rw [map_add]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
        zero_mem' := by
          show ‖jO 0‖ < 1
          rw [map_zero, norm_zero]
          exact one_pos
        smul_mem' := fun c x hx => by
          show ‖jO (c • x)‖ < 1
          rw [smul_eq_mul, map_mul, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hjint c)).trans_lt hx }
    have hP₁mem : ∀ x, x ∈ P₁ ↔ ‖jO x‖ < 1 := fun x => Iff.rfl
    have hqP : (q : 𝓞 L₁) ∈ P₁ := by rw [hP₁mem, hjq]; exact hq1
    have hprime : P₁.IsPrime := by
      refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
      · have h1 : (1 : 𝓞 L₁) ∈ P₁ := htop ▸ Submodule.mem_top
        rw [hP₁mem, map_one, norm_one] at h1
        exact lt_irrefl _ h1
      · rw [hP₁mem, map_mul, norm_mul] at hxy
        by_contra hcon
        push_neg at hcon
        rw [hP₁mem, hP₁mem, not_lt, not_lt] at hcon
        nlinarith [hcon.1, hcon.2]
    have hne : P₁ ≠ ⊥ := by
      intro hb
      have h1 : (q : 𝓞 L₁) ∈ (⊥ : Ideal (𝓞 L₁)) := hb ▸ hqP
      rw [Ideal.mem_bot] at h1
      have h2 := hjq
      rw [h1, map_zero, norm_zero] at h2
      have : (0 : ℝ) < (q : ℝ)⁻¹ := by
        have : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
        positivity
      exact this.ne h2
    haveI hmax : P₁.IsMaximal := hprime.isMaximal hne
    have hinert : ∀ x y : 𝓞 L₁, (y : L₁) = τ₁ x → y - x ∈ P₁ := by
      intro x y hxy
      rw [hP₁mem, map_sub]
      refine hin (incl (x : L₁)) (incl (y : L₁)) ?_ (hjint x)
      show ((y : L₁) : ℂ) = γ ((x : L₁) : ℂ)
      rw [hxy]
      exact hτ₁ x
    have hord : orderOf τ₁ ∣ p ^ ν := by
      apply orderOf_dvd_of_pow_eq_one
      apply hφ₁inj
      rw [map_pow, hφ₁ γ hγ τ₁ hτ₁, map_one]
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, he₁, ← map_pow, Units.val_one]
      exact toZModPow_pow_prime_pow_eq_one_of_odd hp (norm_sub_one_lt_one_of_toZModPow_one _ (h1p γ hγ)) ν
    obtain ⟨i, _, hieq⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hord
    have ho : ((orderOf τ₁ : ℕ) : 𝓞 L₁) ∉ P₁ := by
      rw [hieq, hP₁mem, map_natCast, padicAlgCl_norm_natCast₂, Nat.cast_pow, norm_pow]
      have : ‖(p : ℚ_[q])‖ = 1 := Padic.norm_natCast_eq_one_iff.2
        ((Nat.coprime_primes (Fact.out) (Fact.out)).2 hqp)
      rw [this, one_pow]
      exact lt_irrefl 1
    have hpow := inertia_pow_eq_one ab₁ P₁ τ₁ hinert ho
    set N := Ideal.absNorm (P₁.under (𝓞 F₁)) with hN
    have hqU : (q : 𝓞 F₁) ∈ P₁.under (𝓞 F₁) := by
      rw [Ideal.mem_under, map_natCast]
      exact hqP
    have hNdvd : N ∣ q ^ Module.finrank ℚ F₁ := by
      have h1 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hqU)
      rw [Ideal.absNorm_span_singleton] at h1
      have h2 : Algebra.norm ℤ (q : 𝓞 F₁) = (q : ℤ) ^ Module.finrank ℚ F₁ := by
        have := Algebra.norm_algebraMap (S := 𝓞 F₁) (q : ℤ)
        rw [NumberField.RingOfIntegers.rank, map_natCast] at this
        exact this
      rw [h2, Int.natAbs_pow, Int.natAbs_natCast] at h1
      exact h1
    have hN0 : N ≠ 0 := fun h0 => by
      rw [h0, zero_dvd_iff] at hNdvd
      exact pow_ne_zero _ (Fact.out : q.Prime).ne_zero hNdvd
    have hN1 : N ≠ 1 := by
      intro h1
      rw [hN, Ideal.absNorm_eq_one_iff] at h1
      have h2 : (1 : 𝓞 F₁) ∈ P₁.under (𝓞 F₁) := h1 ▸ Submodule.mem_top
      rw [Ideal.mem_under, map_one] at h2
      exact hprime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
    have hNle : N ≤ m₀ ^ Module.finrank ℚ F₁ :=
      (Nat.le_of_dvd (pow_pos (Fact.out : q.Prime).pos _) hNdvd).trans
        (Nat.pow_le_pow_left hqm _)
    have hdvd : N - 1 ∣ M₀ := Nat.dvd_factorial (by omega) (by omega)
    have hτM : τ₁ ^ M₀ = 1 := by
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, pow_mul, hpow, one_pow]
    rw [hd, ← hφ₁ γ hγ τ₁ hτ₁, ← map_pow, hτM, map_one]
  have unr : ∀ (P : Ideal (𝓞 L)), P.IsMaximal → ∀ τ : L ≃ₐ[F₁] L,
      (∀ x y : 𝓞 L, (y : L) = τ x → y - x ∈ P) → τ = 1 := by
    intro P hP τ hτ
    obtain ⟨q, hq, ι, _, hplace⟩ := exists_place P
    haveI := hq
    have hlift : ∀ (x : 𝓞 L) (y y' : Qb), (y : ℂ) = (x : L) → (y' : ℂ) = τ.toRingEquiv x →
        ‖ι y' - ι y‖ < 1 := by
      intro x y y' hy hy'
      let x' : 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv x
      have hx' : (x' : L) = τ x := rfl
      have hmem : x' - x ∈ P := hτ x x' hx'
      have h2 : ((y' - y : Qb) : ℂ) = ((x' - x : 𝓞 L) : L) := by
        have e1 : ((y' - y : Qb) : ℂ) = (y' : ℂ) - (y : ℂ) := rfl
        have e2 : (((x' - x : 𝓞 L) : L) : ℂ) = ((x' : L) : ℂ) - ((x : L) : ℂ) := by
          rw [show ((x' - x : 𝓞 L) : L) = (x' : L) - (x : L) from map_sub _ _ _]
          rfl
        rw [e1, e2, hy, hy', hx']
        rfl
      have := (hplace (x' - x) (y' - y) h2).1 hmem
      rwa [map_sub] at this
    obtain ⟨σ, hσin, hστ⟩ := exists_inert_lift ι τ.toRingEquiv hlift
    have hσ1 : ∀ z ∈ F₁, σ z = z := fun z hz => by
      have h3 := hστ (algebraMap F₁ L ⟨z, hz⟩)
      calc σ z = σ ((algebraMap F₁ L ⟨z, hz⟩ : L) : ℂ) := rfl
        _ = ((τ.toRingEquiv (algebraMap F₁ L ⟨z, hz⟩) : L) : ℂ) := h3
        _ = z := by
          show ((τ (algebraMap F₁ L ⟨z, hz⟩) : L) : ℂ) = z
          rw [τ.commutes]
          rfl
    let γ := algEquivOfFixingRingEquiv σ (fun z hz => hσ1 z (hFF₁ hz))
    have hγ1 : ∀ z ∈ F₁, γ z = z := hσ1
    have hγin : Inert ι γ.toRingEquiv := hσin
    have hdγ : d γ = 1 := by
      by_cases hq' : q = p ∨ m₀ < q
      · have hcγ := h q hq' ι γ hγin
        rw [hd]
        have : e₁ γ = 1 := by
          show Units.map _ (c γ) = 1
          rw [hcγ, map_one]
        rw [this, one_pow]
      · push_neg at hq'
        exact tame q hq'.1 hq'.2 ι γ hγ1 hγin
    refine AlgEquiv.ext fun x => Subtype.ext ?_
    calc ((τ x : L) : ℂ) = σ (x : ℂ) := (hστ x).symm
      _ = γ (x : ℂ) := rfl
      _ = (x : ℂ) := mem γ hγ1 hdγ x x.2
  have hdeg : Module.finrank F₁ L ≤ NumberField.classNumber F₁ := finrank_le_classNumber unr
  obtain ⟨τ, hτ⟩ := exists_algEquiv_restrict_of_stable st γ hγ
  have hφτ : φ τ = d γ := hφ γ hγ τ hτ
  have hτpow : τ ^ (NumberField.classNumber F₁).factorial = 1 := by
    obtain ⟨m, hm⟩ : Nat.card (L ≃ₐ[F₁] L) ∣ (NumberField.classNumber F₁).factorial :=
      Nat.dvd_factorial Nat.card_pos (by rw [IsGalois.card_aut_eq_finrank]; exact hdeg)
    rw [hm, pow_mul, pow_card_eq_one', one_pow]
  have hfin : d γ ^ (NumberField.classNumber F₁).factorial = 1 := by
    rw [← hφτ, ← map_pow, hτpow, map_one]
  rw [hd, ← pow_mul] at hfin
  have := congrArg (fun u : (ZMod (p ^ ν))ˣ => (u : ZMod (p ^ ν))) hfin
  simp only [Units.val_pow_eq_pow_val, Units.val_one, he₁] at this
  rw [map_pow]
  exact this

theorem char_finite {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F] {p : ℕ} [Fact p.Prime]
    (hp : 2 < p) (c : (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ) (hc : Cont c) (m₀ : ℕ)
    (h : ∀ (q : ℕ) [Fact q.Prime], q = p ∨ m₀ < q → ∀ (ι : Qb →+* PadicAlgCl q) γ,
      Inert ι γ.toRingEquiv → c γ = 1) :
    ∃ F' : IntermediateField ℚ ℂ, FiniteDimensional ℚ F' ∧
      ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F', γ z = z) → c γ = 1 := by
  classical
  obtain ⟨F₀, hF₀, h₀⟩ := hc 1
  have hIi : IsIntegral ℚ I :=
    ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.monic_X_pow_add_C 1 two_ne_zero, by simp⟩
  haveI : FiniteDimensional ℚ F₀ := hF₀
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {I}) :=
    IntermediateField.adjoin.finiteDimensional hIi
  set F₁ : IntermediateField ℚ ℂ := F ⊔ F₀ ⊔ IntermediateField.adjoin ℚ {I} with hF₁
  haveI hF₁fin : FiniteDimensional ℚ F₁ := by rw [hF₁]; infer_instance
  haveI : NumberField F₁ := ⟨⟩
  have hFF₁ : F ≤ F₁ := le_sup_left.trans le_sup_left
  have hF₀F₁ : F₀ ≤ F₁ := le_sup_right.trans le_sup_left
  have hIF₁ : I ∈ F₁ := by
    have hle : IntermediateField.adjoin ℚ {I} ≤ F₁ := le_sup_right
    exact hle (IntermediateField.mem_adjoin_simple_self ℚ I)
  haveI : NumberField.IsTotallyComplex F₁ := isTotallyComplex_of_I_mem F₁ hIF₁
  have h1p : ∀ γ : ℂ ≃ₐ[F] ℂ, (∀ z ∈ F₁, γ z = z) → PadicInt.toZModPow 1 (c γ : ℤ_[p]) = 1 :=
    fun γ hγ => h₀ γ (fun z hz => hγ z (hF₀F₁ hz))
  refine ⟨F₁, hF₁fin, fun γ hγ => ?_⟩
  have hu : ‖(c γ : ℤ_[p]) - 1‖ < 1 := norm_sub_one_lt_one_of_toZModPow_one _ (h1p γ hγ)
  set k := (m₀ ^ Module.finrank ℚ F₁).factorial * (NumberField.classNumber F₁).factorial
  have hk : 0 < k := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hpow : (c γ : ℤ_[p]) ^ k = 1 := PadicInt.ext_of_toZModPow.1 fun ν => by
    rw [toZModPow_char_pow_factorial_mul_classNumber_eq_one hp c hc m₀ h F₁ hFF₁ h1p ν γ hγ, map_one]
  exact Units.ext (principalUnit_eq_one_of_pow_eq_one hp k hu hk hpow)

end MumfordTateTateForms
