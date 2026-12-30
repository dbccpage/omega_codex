import Gln.ForMathlib.NumberField.Prime.Counting
import Gln.ForMathlib.WittJet.Teichmuller

open NumberField

variable {F : Type*} [Field F] [NumberField F]

theorem PadicInt.castHom_toZModPow {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0) (x : ℤ_[p]) :
    ZMod.castHom (dvd_pow_self p hn) (ZMod p) (toZModPow n x) = toZMod x := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (appr_spec n x)
  rw [sub_eq_iff_eq_add.1 hc]
  simp [hn]

theorem NumberField.absNorm_ker {m : ℕ} (f : 𝓞 F →+* ZMod m) :
    Ideal.absNorm (RingHom.ker f) = m := by
  have quotient := RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)
  rw [Ideal.absNorm_eq_natCard, Nat.card_congr quotient.toEquiv, Nat.card_zmod]

theorem PadicInt.ker_toZModPow_comp {p : ℕ} [Fact p.Prime] (f : 𝓞 F →+* ℤ_[p]) (n : ℕ) :
    RingHom.ker ((toZModPow n).comp f) = RingHom.ker (toZMod.comp f) ^ n := by
  have pow_le : RingHom.ker (toZMod.comp f) ^ n ≤ RingHom.ker ((toZModPow n).comp f) := by
    rw [← RingHom.comap_ker, ← RingHom.comap_ker, ker_toZModPow, ker_toZMod,
      maximalIdeal_eq_span_p, ← Ideal.span_singleton_pow]
    exact Ideal.le_comap_pow f n
  obtain ⟨J, factor⟩ := Ideal.dvd_iff_le.2 pow_le
  have unit : J = ⊤ := by simpa [absNorm_ker, NeZero.ne] using congr(Ideal.absNorm $factor)
  rw [factor, unit, Ideal.mul_top]

theorem PadicInt.ringHom_eq_of_ker_eq {p : ℕ} [Fact p.Prime] {f g : 𝓞 F →+* ℤ_[p]}
    (ker_eq : RingHom.ker (toZMod.comp f) = RingHom.ker (toZMod.comp g)) : f = g :=
  toZModPow_eq_iff_ext.1 fun _ ↦
    ZMod.ringHom_eq_of_ker_eq _ _ (by simp only [ker_toZModPow_comp, ker_eq])

theorem PadicInt.surjective_toZModPow_of_injective {ι : Type*} [Finite ι] {p : ℕ} [Fact p.Prime]
    {f : ι → 𝓞 F →+* ℤ_[p]} (hf : Function.Injective f) (n : ι → ℕ) :
    Function.Surjective fun x i ↦ toZModPow (n i) (f i x) := by
  have maximal (i : ι) : (RingHom.ker (toZMod.comp (f i))).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (ZMod.ringHom_surjective _)
  have coprime : Pairwise (Function.onFun IsCoprime
      fun i ↦ RingHom.ker ((toZModPow (n i)).comp (f i))) := fun i j hij ↦ by
    simp only [Function.onFun, ker_toZModPow_comp]
    exact (Ideal.isCoprime_of_isMaximal (mt ringHom_eq_of_ker_eq (hf.ne hij))).pow
  intro r
  choose y hy using fun i ↦ ZMod.ringHom_surjective ((toZModPow (n i)).comp (f i)) (r i)
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal coprime y
  exact ⟨x, funext fun i ↦ ((RingHom.sub_mem_ker_iff _).1 (hx i)).trans (hy i)⟩

structure PadicPoint (A : Type*) [CommRing A] where
  p : ℕ
  [prime : Fact p.Prime]
  toPadicInt : A →+* ℤ_[p]

attribute [instance] PadicPoint.prime

namespace PadicPoint

variable {A : Type*} [CommRing A] (v : PadicPoint A)

noncomputable def toZModPow (n : ℕ) : A →+* ZMod (v.p ^ n) :=
  (PadicInt.toZModPow n).comp v.toPadicInt

noncomputable def toWittVector : A →+* WittVector v.p (AlgebraicClosure (ZMod v.p)) :=
  (WittVector.ofPadicInt v.p _).comp v.toPadicInt

end PadicPoint

theorem PadicPoint.toPadicInt_injective (v : PadicPoint (𝓞 F)) :
    Function.Injective v.toPadicInt := by
  rw [RingHom.injective_iff_ker_eq_bot, ← Ideal.absNorm_eq_zero_iff]
  simpa using Ideal.absNorm_mem (RingHom.ker v.toPadicInt)

theorem PadicPoint.surjective_toZModPow_smul (v : PadicPoint (𝓞 F)) (n : Gal(F/ℚ) → ℕ) :
    Function.Surjective fun (x : 𝓞 F) (τ : Gal(F/ℚ)) ↦ v.toZModPow (n τ) (τ • x) := by
  have distinct : Function.Injective fun τ : Gal(F/ℚ) ↦
      v.toPadicInt.comp (MulSemiringAction.toRingHom _ (𝓞 F) τ) := fun σ τ eq ↦ by
    have smul_eq (x : 𝓞 F) : σ • x = τ • x := v.toPadicInt_injective (RingHom.congr_fun eq x)
    have on_field : (σ : F →+* F) = τ :=
      IsFractionRing.ringHom_ext (A := 𝓞 F) fun x ↦ congrArg (algebraMap (𝓞 F) F) (smul_eq x)
    exact AlgEquiv.ext (RingHom.congr_fun on_field)
  exact PadicInt.surjective_toZModPow_of_injective distinct n

theorem PadicPoint.exists_specialisation (v : PadicPoint (𝓞 F)) {ι : Type*} (x : ι → F)
    (hx : ∀ l, ∃ y d : 𝓞 F, IsUnit (v.toPadicInt d) ∧ (y : F) = d * x l) : ∃ z : ι → ℤ_[v.p],
      ∀ f, MvPolynomial.aeval x f = 0 → MvPolynomial.eval₂ v.toPadicInt z f = 0 := by
  choose y d unit eq using hx
  have divides (l) : ∃ z, v.toPadicInt (y l) = v.toPadicInt (d l) * z := (unit l).dvd
  choose z z_eq using divides
  let φ : F →+* ℚ_[v.p] := IsFractionRing.map v.toPadicInt_injective
  have φ_coe (a : 𝓞 F) : φ a = v.toPadicInt a := IsLocalization.map_eq _ a
  have coe_z (l) : (z l : ℚ_[v.p]) = φ (x l) := by
    simpa [eq, z_eq, φ_coe, (unit l).ne_zero] using (φ_coe (y l)).symm
  refine ⟨z, fun f hf ↦ ?_⟩
  have commutes : (f.eval₂ v.toPadicInt z : ℤ_[v.p]) = φ (f.aeval x) := by
    clear hf
    induction f using MvPolynomial.induction_on <;> simp [*]
  simpa [hf] using commutes
