import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.TotallyComplexGaloisField

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [CharZero Ω] {K : Type} [Field K] [NumberField K]

def ap_F (ι : K →+* Ω) (f : (Ω ≃ₐ[ℚ] Ω) → ℂ_[p]) (d : Ideal (𝓞 K) → Multiplicative ℂ_[p]) : Prop :=
  ∀ (g : Ω ≃ₐ[ℚ] Ω) (q : Ideal (𝓞 Ω)), (∀ x, g (ι x) = ι x) → q.IsMaximal → (p : 𝓞 Ω) ∉ q →
    (∀ z : 𝓞 Ω, g • z - z ^ Ideal.absNorm (q.comap (RingOfIntegers.mapRingHom ι)) ∈ q) → (d (q.comap (RingOfIntegers.mapRingHom ι))).toAdd = f g

def ap_R (lg : ℂ_[p] → ℂ_[p]) (ι : K →+* Ω) (f : (Ω ≃ₐ[ℚ] Ω) → ℂ_[p]) (α : (Ω →+* ℂ_[p]) → ℂ_[p]) : Prop :=
  (∀ g h : Ω ≃ₐ[ℚ] Ω, (∀ x, g (ι x) = ι x) → (∀ x, h (ι x) = ι x) → f (g * h) = f g + f h) ∧
    ∃ (d : Ideal (𝓞 K) → Multiplicative ℂ_[p]) (b : (K →+* ℂ_[p]) → ℂ_[p]), ap_F ι f d ∧
      (∀ x : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → (om d (Ideal.span {x})).toAdd = ∑ σ, b σ * lg (σ x)) ∧ ∀ τ, α τ = b (τ.comp ι)

variable {lg : ℂ_[p] → ℂ_[p]} {f f' : (Ω ≃ₐ[ℚ] Ω) → ℂ_[p]} {α α' : (Ω →+* ℂ_[p]) → ℂ_[p]}

theorem ap_fd [Algebra K Ω] (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative ℂ_[p]) (hψ : ∀ g, (ψ g).toAdd = f (g.restrictScalars ℚ))
    (d : Ideal (𝓞 K) → Multiplicative ℂ_[p]) : Fd p ψ d ↔ ap_F (algebraMap K Ω) f d := by
  constructor
  · intro h g q hg h1 h2 h3
    let g' : Ω ≃ₐ[K] Ω := { g.toRingEquiv with commutes' := hg }
    exact (congrArg toAdd (h g' q h1 h2 h3)).trans (hψ g')
  · intro h g q h1 h2 h3
    exact toAdd.injective ((h (g.restrictScalars ℚ) q g.commutes h1 h2 h3).trans (hψ g).symm)

theorem ap_psi [Algebra K Ω] (h : ∀ g h : Ω ≃ₐ[ℚ] Ω, (∀ x, g (algebraMap K Ω x) = algebraMap K Ω x) →
    (∀ x, h (algebraMap K Ω x) = algebraMap K Ω x) → f (g * h) = f g + f h) :
    ∃ ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative ℂ_[p], ∀ g, (ψ g).toAdd = f (g.restrictScalars ℚ) :=
  ⟨MonoidHom.mk' (fun g => ofAdd (f (g.restrictScalars ℚ))) fun a b => congrArg ofAdd (h (a.restrictScalars ℚ) (b.restrictScalars ℚ) a.commutes b.commutes), fun _ => rfl⟩

theorem ap_lin (ι : K →+* Ω) (c : ℂ_[p]) (h : ap_R lg ι f α) (h' : ap_R lg ι f' α') : ap_R lg ι (c • f + f') (c • α + α') := by
  obtain ⟨h1, d, b, h2, h3, h4⟩ := h
  obtain ⟨h1', d', b', h2', h3', h4'⟩ := h'
  refine ⟨fun g h hg hh => ?_, fun q => ofAdd (c * (d q).toAdd + (d' q).toAdd), fun σ => c * b σ + b' σ, fun g q a1 a2 a3 a4 => ?_,
    fun x hx => ?_, fun τ => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1 g h hg hh, h1' g h hg hh]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toAdd_ofAdd, h2 g q a1 a2 a3 a4, h2' g q a1 a2 a3 a4]
  · rw [toAdd_idealExtension_linear, h3 x hx, h3' x hx, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h4, h4']

theorem ap_conj (ι : K →+* Ω) (g : Ω ≃ₐ[ℚ] Ω) (h : ap_R lg ι f α) :
    ap_R lg ((g : Ω →+* Ω).comp ι) (fun x => f (g⁻¹ * x * g)) (fun τ => α (τ.comp g)) := by
  obtain ⟨h1, d, b, h2, h3, h4⟩ := h
  have fx : ∀ y : Ω ≃ₐ[ℚ] Ω, (∀ x, y (((g : Ω →+* Ω).comp ι) x) = ((g : Ω →+* Ω).comp ι) x) → ∀ x, (g⁻¹ * y * g) (ι x) = ι x := fun y hy x => by
    have : y (g (ι x)) = g (ι x) := hy x
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this]
    exact g.symm_apply_apply _
  refine ⟨fun y z hy hz => ?_, d, b, fun y q a1 a2 a3 a4 => ?_, h3, fun τ => h4 _⟩
  · have := h1 _ _ (fx y hy) (fx z hz)
    simp only
    rw [← this]; congr 1; group
  · let e : 𝓞 Ω ≃+* 𝓞 Ω := MulSemiringAction.toRingEquiv _ _ g
    have he : q.comap (RingOfIntegers.mapRingHom ((g : Ω →+* Ω).comp ι)) = (q.comap e).comap (RingOfIntegers.mapRingHom ι) :=
      Ideal.ext fun _ => Iff.rfl
    rw [he] at a4 ⊢
    refine h2 _ _ (fx y a1) (Ideal.comap_isMaximal_of_surjective e e.surjective) (by simpa using a3) fun z => ?_
    rw [Ideal.mem_comap, map_sub, map_pow]
    have := a4 (g • z)
    convert this using 2
    · change g • (g⁻¹ * y * g) • z = _
      simp [mul_smul]
    · rfl

variable [IsAlgClosure ℚ Ω]

theorem ap_cl (Ω K : Type) [Field Ω] [CharZero Ω] [Field K] [NumberField K] [IsAlgClosure ℚ Ω] [Algebra K Ω] : IsAlgClosure K Ω :=
  ⟨IsAlgClosure.isAlgClosed ℚ, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩

theorem ap_up (hNF : NormFrobeniusCompatibility) (hlg : IsPadicLogOnNormOne lg) [Algebra K Ω] (E : IntermediateField K Ω) [NumberField E] (h : ap_R lg (algebraMap K Ω) f α) :
    ap_R lg (algebraMap E Ω) f α := by
  obtain ⟨h1, d, b, h2, h3, h4⟩ := h
  have := ap_cl Ω K
  obtain ⟨ψ, hψ⟩ := ap_psi h1
  obtain ⟨n1, n2⟩ := hNF K Ω E _ p ψ d ((ap_fd ψ hψ d).2 h2)
  refine ⟨fun g h hg hh => h1 g h (fun x => hg (algebraMap K E x)) (fun x => hh (algebraMap K E x)), _,
    fun τ => b (τ.comp (algebraMap K E)), (ap_fd (ψ.comp (rs E)) (fun g => hψ (rs E g)) _).1 n1, fun x hx => ?_, fun τ => h4 τ⟩
  obtain ⟨m1, m2⟩ := sum_padicLog_intNorm_eq_sum_padicLog hlg K E b x hx
  rw [n2 _ hx.1, Ideal.relNorm_singleton, h3 _ m1, m2]

theorem ap_up' (hNF : NormFrobeniusCompatibility) (hlg : IsPadicLogOnNormOne lg) (ι : K →+* Ω) (M : Subfield Ω) [hM : NumberField M] (hι : ∀ x, ι x ∈ M) (h : ap_R lg ι f α) :
    ap_R lg M.subtype f α := by
  let := ι.toAlgebra
  exact @ap_up p _ Ω _ _ K _ _ lg f α _ hNF hlg _ (M.toIntermediateField hι) hM h

theorem frobeniusValues_padicLog_unique (hLA : LA) (hFE : FrobeniusElementProperties) (hlg : IsPadicLogOnNormOne lg) (ι : K →+* Ω) (h : ap_R lg ι f α) (h' : ap_R lg ι f α') : α = α' := by
  let := ι.toAlgebra
  have := ap_cl Ω K
  obtain ⟨-, d, b, h2, h3, h4⟩ := h
  obtain ⟨-, d', b', h2', h3', h4'⟩ := h'
  have hd : ∀ q : Ideal (𝓞 K), q.IsMaximal → (p : 𝓞 K) ∉ q → d q = d' q := fun q hq hp => by
    obtain ⟨w, hw, rfl⟩ := gal_over K Ω q
    obtain ⟨g, hg⟩ := (hFE K Ω).1 w hw
    have hp' : (p : 𝓞 Ω) ∉ w := by simpa using hp
    exact toAdd.injective ((h2 (g.restrictScalars ℚ) w g.commutes hw hp' hg).trans (h2' (g.restrictScalars ℚ) w g.commutes hw hp' hg).symm)
  have hu := (hLA p K lg (fun _ => 0) hlg (by simp) (fun ε hε => ⟨0, fun _ _ => by simpa using hε⟩)).unique (y₁ := b - b') (y₂ := 0)
    (fun x hx => by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [← h3 x hx, ← h3' x hx, idealExtension_congr_of_coprime d d' hd _ hx, sub_self]) (by simp)
  funext τ
  rw [h4, h4', sub_eq_zero.1 hu]

theorem ap_uniq (hLA : LA) (hFE : FrobeniusElementProperties) (hNF : NormFrobeniusCompatibility) (hlg : IsPadicLogOnNormOne lg) {K' : Type} [Field K'] [NumberField K'] (ι : K →+* Ω) (ι' : K' →+* Ω)
    (h : ap_R lg ι f α) (h' : ap_R lg ι' f α') : α = α' := by
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange := ι.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ ι'.toRatAlgHom.fieldRange := ι'.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M := ι.toRatAlgHom.fieldRange ⊔ ι'.toRatAlgHom.fieldRange
  have h0 : NumberField M := NumberField.of_module_finite ℚ M
  have : NumberField M.toSubfield := h0
  exact frobeniusValues_padicLog_unique hLA hFE hlg _ (ap_up' hNF hlg ι M.toSubfield (fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩) h)
    (ap_up' hNF hlg ι' M.toSubfield (fun x => (le_sup_right : _ ≤ M) ⟨x, rfl⟩) h')
end ProPGrothendieck.MeasureValuedCocycles
