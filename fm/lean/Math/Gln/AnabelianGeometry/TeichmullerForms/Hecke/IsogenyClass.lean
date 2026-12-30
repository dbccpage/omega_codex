import Gln.AnabelianGeometry.TeichmullerForms.Hecke.ThetaForms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

namespace Orbits
open Siegel (theta HasPeriod)

theorem exists_extension {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B} (hφ : φ.IsIntegral) (x : A →+* ℂ)
    {𝔮 : Ideal B} (h : 𝔮.comap φ ≤ RingHom.ker x) : ∃ y : B →+* ℂ, 𝔮 ≤ RingHom.ker y ∧ ∀ a, y (φ a) = x a := by
  algebraize [φ]
  have := RingHom.ker_isPrime x
  obtain ⟨Q, hle, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker x) 𝔮 h
  have : Q.LiesOver (RingHom.ker x) := ⟨e.symm⟩
  let := x.kerLift.toAlgebra
  have : FaithfulSMul (A ⧸ RingHom.ker x) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 x.kerLift_injective
  have : Module.IsTorsionFree (A ⧸ RingHom.ker x) (B ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.2 (Ideal.Quotient.instFaithfulSMul Q (RingHom.ker x))
  let y : B ⧸ Q →ₐ[A ⧸ RingHom.ker x] ℂ := IsAlgClosed.lift
  exact ⟨y.toRingHom.comp (Ideal.Quotient.mk Q), fun b hb => by simp [Ideal.Quotient.eq_zero_iff_mem.2 (hle hb)],
    fun a => y.commutes (Ideal.Quotient.mk _ a)⟩

theorem finite_values (I : OrbitInputs) {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (ι : k →+* ℂ)
    (ψ : ℚ_[p] → ℂ) {θ : (SymplecticIndex g → ℚ_[p]) → R} (hθ : (MvPolynomial.aeval (R := k) θ).toRingHom.IsIntegral)
    {y₀ : SymplecticIndex g → ℚ_[p]} (hy₀ : θ y₀ = 1) {h : R}
    (hno : ∀ 𝔩 τ, Nor 𝔩 τ → (∀ᶠ σ in 𝓝[ws 𝔩 τ] τ, ∃ x : R →+* ℂ, (∀ c, x (algebraMap k R c) = ι c) ∧ x h ≠ 0 ∧
      ∃ u, HasPeriod ψ (x ∘ θ) σ u) → md 𝔩 τ = 0) {s : Pt g} (hs : s ∈ siegel g) (f : R) :
    {v | ∃ x : R →+* ℂ, x f = v ∧ (∀ c, x (algebraMap k R c) = ι c) ∧ x h ≠ 0 ∧
      ∃ τ ∈ AndrePinkZannierTheory.quotients g s, ∃ u, HasPeriod ψ (x ∘ θ) τ u}.Finite := by
  by_contra hinf
  have v := Set.Infinite.natEmbedding _ hinf
  choose x hxf hxι hxh τ hτ u' hu' using fun n => (v n).2
  let 𝒰 := hyperfilter ℕ
  obtain ⟨𝔩, τ₀, γ, hn, hγ, hws, hgen⟩ := exists_generic I 𝒰 hs hτ (principal g 2)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Pt g, ∀ n, act (γ n).1 (τ n) = σ n := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Mat g ℤ_[p], ∀ n, HasPeriod ψ (x n ∘ θ) (σ n) (u n) :=
    ⟨_, fun n => hσ n ▸ hasPeriod_act (hu' n) (isSimilitude_of_mem (hγ n))⟩
  simp only [hσ] at hws hgen
  obtain ⟨u₀, hu₀, hlim⟩ := (isCompact_isMarking ψ).ultrafilter_le_nhds' (𝒰.map u)
    (univ_mem' (f := (𝒰 : Filter ℕ)) fun n => (hu n).marking)
  have hconst : ∀ y, ∀ᶠ n in 𝒰, ∀ τ : Pt g, theta τ (Siegel.act (u n) y) = theta τ (Siegel.act u₀ y) := fun y =>
    ((((continuous_id.matrix_map continuous_subtype_val).matrix_mulVec (continuous_const (y := y))).tendsto u₀).comp
      (f := u) hlim).eventually (eventually_theta_eq (Siegel.act u₀ y))
  have hratio : ∀ y, ∀ᶠ n in 𝒰, theta (σ n) (Siegel.act u₀ y₀) ≠ 0 ∧
      x n (θ y) = theta (σ n) (Siegel.act u₀ y) / theta (σ n) (Siegel.act u₀ y₀) := fun y => by
    filter_upwards [hconst y, hconst y₀] with n h1 h2
    obtain ⟨κ, hκ⟩ := (hu n).eq
    have e : κ * theta (σ n) (Siegel.act u₀ y₀) = 1 := by rw [← h2, ← hκ]; simp [hy₀]
    exact ⟨right_ne_zero_of_mul_eq_one e, (hκ y).trans (by rw [h1, eq_inv_of_mul_eq_one_left e, inv_mul_eq_div])⟩
  let ev (ρ : Pt g) := MvPolynomial.eval₂Hom ι fun y => theta ρ (Siegel.act u₀ y) / theta ρ (Siegel.act u₀ y₀)
  have hev : ∀ Q, ∀ᶠ n in 𝒰, x n (MvPolynomial.aeval θ Q) = ev (σ n) Q := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [ev, hxι]
    | add P Q hP hQ => filter_upwards [hP, hQ] with n a b; simp only [map_add, a, b]
    | mul_X P y hP => filter_upwards [hP, hratio y] with n a b; simp [a, b.2, ev]
  let 𝔮 : Ideal R := RingHom.ker ((Germ.coeRingHom (𝒰 : Filter ℕ)).comp (RingHom.pi x))
  have h𝔮 : ∀ r, r ∈ 𝔮 ↔ ∀ᶠ n in 𝒰, x n r = 0 := fun r => Germ.coe_eq
  have : 𝔮.IsPrime := RingHom.ker_isPrime _
  have hrel : ∀ ρ ∈ ws 𝔩 τ₀, theta ρ (Siegel.act u₀ y₀) ≠ 0 →
      𝔮.comap (MvPolynomial.aeval (R := k) θ).toRingHom ≤ RingHom.ker (ev ρ) := fun ρ hρ h0 Q hQ => by
    obtain ⟨m, G, hG, e⟩ := exists_isThetaForm ι (Siegel.act u₀) (Siegel.act u₀ y₀) Q
    obtain ⟨Γ, hle, hΓ, hcl⟩ := hG.exists_closed I
    have := (hgen Γ hle hΓ _ hcl (by
      filter_upwards [(h𝔮 _).1 hQ, hev Q, hratio y₀] with n a b c
      exact ⟨(hu n).mem, (e _ c.1).trans (mul_eq_zero_of_right _ (b.symm.trans a))⟩) hρ).2
    exact (mul_eq_zero.1 ((e ρ h0).symm.trans this)).resolve_left (pow_ne_zero _ h0)
  obtain ⟨B, hB, hB0⟩ : ∃ B : MvPolynomial _ k,
      MvPolynomial.aeval θ B ∈ 𝔮 ⊔ Ideal.span {h} ∧ MvPolynomial.aeval θ B ∉ 𝔮 := by
    let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    have := ι.domain_nontrivial
    exact SetLike.exists_of_lt (Ideal.under_lt_under_of_integral_mem_sdiff (R := MvPolynomial (SymplecticIndex g → ℚ_[p]) k)
      (le_sup_left : 𝔮 ≤ 𝔮 ⊔ Ideal.span {h}) ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton_self h),
        fun hh => ((h𝔮 _).1 hh).exists.elim hxh⟩ (hθ h))
  obtain ⟨n, h1, h2, h3, h4, -⟩ :=
    (hws.and ((Ultrafilter.eventually_not.2 (mt (h𝔮 _).2 hB0)).and ((hev B).and (hratio y₀)))).exists
  obtain ⟨hn', hw', hd'⟩ := (L9_holds g 𝔩 τ₀ hn).2.1 _ h1
  have hd : md 𝔩 τ₀ = 0 := hd' ▸ hno 𝔩 (σ n) hn' (by
    obtain ⟨m, G, hG, e⟩ := exists_isThetaForm ι (Siegel.act u₀) (Siegel.act u₀ y₀) B
    rw [hw']
    filter_upwards [self_mem_nhdsWithin, ((((isThetaForm_theta (Siegel.act u₀ y₀)).mul hG).continuousOn I).mono
      (show ws 𝔩 τ₀ ⊆ _ from fun _ h => h.1) _ h1).tendsto.eventually_ne
        (mul_ne_zero h4 (e _ h4 ▸ mul_ne_zero (pow_ne_zero _ h4) fun h => h2 (h3.trans h)))] with ρ hρ hne
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨z, hz, hze⟩ := exists_extension hθ (ev ρ) (hrel ρ hρ a)
    refine ⟨z, fun c => by simpa [ev] using hze (.C c), fun h0 => b ((e ρ a).trans (mul_eq_zero_of_right _
      ((hze B).symm.trans (sup_le hz ((Ideal.span_singleton_le_iff_mem _).2 h0) hB)))),
      u₀, hρ.1, hu₀, (theta ρ (Siegel.act u₀ y₀))⁻¹, fun y => by simpa [ev, inv_mul_eq_div] using hze (.X y)⟩)
  obtain ⟨P, hP, hP0⟩ := hθ f
  refine ((Polynomial.finite_setOfPred_isRoot (hP.map (ev τ₀)).ne_zero).preimage
    (Subtype.val_injective.comp v.injective).injOn).notMem_hyperfilter ?_
  filter_upwards [hws, P.support.eventually_all.2 fun i _ => hev (P.coeff i)] with n a b
  rw [eq_of_invariant_eq_zero hn hd a] at b
  change (P.map (ev τ₀)).eval (v n).1 = 0
  rw [← hxf, ← map_zero (x n), ← hP0, Polynomial.hom_eval₂, Polynomial.eval_map, Polynomial.eval₂_eq_sum,
    Polynomial.eval₂_eq_sum]
  exact Finset.sum_congr rfl fun i hi => congrArg (· * _) (b i hi).symm

theorem mem_quotients_of_isTateRepresentation (faltings : Siegel.Faltings p (Fin g) (Fin g))
    {ι : AlgebraicClosure ℚ →+* ℂ} {ψ : ℚ_[p] → ℂ} {ϑ ϑ' : (SymplecticIndex g → ℚ_[p]) → AlgebraicClosure ℚ} {τ τ' u u' ρ}
    (h0 : ϑ ≠ 0) (h0' : ϑ' ≠ 0) (h : HasPeriod ψ (ι ∘ ϑ) τ u) (h' : HasPeriod ψ (ι ∘ ϑ') τ' u')
    (hρ : Siegel.IsTateRepresentation ϑ ρ) (hρ' : Siegel.IsTateRepresentation ϑ' ρ) :
    τ' ∈ AndrePinkZannierTheory.quotients g τ := by
  refine ⟨h'.mem, fun v hv => ?_⟩
  have hm := faltings ι ψ ψ ϑ ϑ' τ u τ' u' ρ ρ 1 h0 h0' h h' hρ hρ' (by simp)
  have hu : IsUnit (u' * 1 * u⁻¹) :=
    (h'.marking.choose_spec.1.isUnit.mul isUnit_one).mul h.marking.choose_spec.1.inv.isUnit
  suffices (fun i => (v i : ℤ_[p])) ᵥ* (u' * 1 * u⁻¹) = 0 from funext fun i => by
    simpa using congrFun (eq_zero_of_vecMul_eq_zero ((isUnit_iff_isUnit_det _).1 hu).ne_zero this) i
  refine Submodule.span_induction (p := fun A _ => (fun i => (v i : ℤ_[p])) ᵥ* A = 0) ?_ (by simp)
    (fun _ _ _ _ a b => by rw [vecMul_add, a, b, add_zero]) (fun _ _ _ a => by rw [vecMul_smul, a, smul_zero]) hm
  rintro _ ⟨A, hA, rfl⟩
  ext1 i
  exact ((Int.castRingHom ℤ_[p]).map_vecMul A v i).symm.trans (by rw [hv A (Eq.symm hA)]; simp)

end Orbits
end MainClauses.AnabelianReciprocity.Forms.Hecke
