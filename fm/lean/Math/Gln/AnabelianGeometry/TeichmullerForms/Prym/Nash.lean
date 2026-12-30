import Gln.AnabelianGeometry.TeichmullerForms.Prym.Nash.Splitting
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Nash.Embeddings
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Nash.Taylor
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.SmoothPoints
import Gln.AnabelianGeometry.TeichmullerForms.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Topology Filter Nash

variable {d : ℕ} {A : Type} [CommRing A] [Algebra Qbar A] {z : Fin d → A}

structure IsParametrisation (z : Fin d → A) (t : (Fin d → ℂ) → A →+* ℂ) (U : Set (Fin d → ℂ)) : Prop where
  isOpen : IsOpen U
  coordinate : ∀ ζ ∈ U, ∀ i, t ζ (z i) = ζ i
  const : ∀ ζ ζ' c, t ζ (algebraMap Qbar A c) = t ζ' (algebraMap Qbar A c)
  analytic : ∀ a, AnalyticOnNhd ℂ (fun ζ => t ζ a) U

variable (hz : (MvPolynomial.aeval (R := Qbar) z).toRingHom.Etale)
include hz

theorem exists_isParametrisation (x : A →+* ℂ) : ∃ t U, IsParametrisation z t U ∧ x ∘ z ∈ U ∧ t (x ∘ z) = x := by
  let := (x.comp (algebraMap Qbar A)).toAlgebra
  have := Nash.smooth_of_coordinates hz
  obtain ⟨b, hb⟩ := Nash.exists_basis hz
  obtain ⟨Φ, h₁, h₂⟩ := (Hecke.SmoothPoints.areCoordinates_of_basis ⟨x, fun _ => rfl⟩ b hb).exists_chart
  obtain ⟨U, h, hU, hx⟩ := eventually_nhds_iff.1 h₂
  have e := Hecke.SmoothPoints.self_of_nhdsPoint h₁
  exact ⟨fun ζ => Φ ζ, U, ⟨hU, fun ζ hζ => (h ζ hζ).2, by simp, fun a ζ hζ => (h ζ hζ).1 a⟩, hx,
    RingHom.ext fun a => congr($e a)⟩

theorem exists_derivation_of_etale (c : Fin d → A) : ∃ δ : Derivation Qbar A A, ∀ i, δ (z i) = c i := by
  obtain ⟨b, hb⟩ := Nash.exists_basis hz
  exact ⟨(b.constr ℕ c).compDer (KaehlerDifferential.D Qbar A),
    fun i => (congrArg (b.constr ℕ c) (hb i)).symm.trans (b.constr_basis ..)⟩

variable {t : (Fin d → ℂ) → A →+* ℂ} {U : Set (Fin d → ℂ)} {ζ₀ : Fin d → ℂ}

omit hz in
theorem IsParametrisation.eventuallyEq (ht : IsParametrisation z t U) (hζ₀ : ζ₀ ∈ U) (i : Fin d) :
    (t · (z i)) =ᶠ[𝓝 ζ₀] (· i) :=
  eventually_of_mem (ht.isOpen.mem_nhds hζ₀) fun ζ hζ => ht.coordinate ζ hζ i

theorem IsParametrisation.fderiv_eq (ht : IsParametrisation z t U) (hζ₀ : ζ₀ ∈ U) (δ : Derivation Qbar A A)
    (a : A) : fderiv ℂ (fun ζ => t ζ a) ζ₀ (fun i => t ζ₀ (δ (z i))) = t ζ₀ (δ a) := by
  have h (a) := (ht.analytic a ζ₀ hζ₀).differentiableAt
  refine Nash.derivation_eq hz (t ζ₀) (.id _ _) (t ζ₀) (fun _ => rfl) δ (fun a => fderiv ℂ (t · a) ζ₀ _)
    (fun a b => ?_) (fun a b => ?_) (fun c => ?_) (fun i => ?_) a
  · simp [fderiv_fun_add (h a) (h b)]
  · simp [fderiv_fun_mul (h a) (h b)]
  · simp [funext fun ζ => ht.const ζ ζ₀ c]
  · simp [(ht.eventuallyEq hζ₀ i).fderiv_eq, (hasFDerivAt_apply (𝕜 := ℂ) i ζ₀).fderiv]

theorem IsParametrisation.exists_expansion (ht : IsParametrisation z t U) (hζ₀ : ζ₀ ∈ U) :
    ∃ _ : Algebra A (MvPowerSeries (Fin d) ℂ), Module.Flat A (MvPowerSeries (Fin d) ℂ) ∧
      (∀ a, algebraMap A _ a = taylor ζ₀ (t · a)) ∧
      (∀ c, algebraMap A (MvPowerSeries (Fin d) ℂ) (algebraMap Qbar A c) = .C (t ζ₀ (algebraMap Qbar A c))) ∧
      ∀ i, algebraMap A (MvPowerSeries (Fin d) ℂ) (z i) = .X i + .C (ζ₀ i) := by
  have h (a) := ht.analytic a ζ₀ hζ₀
  obtain ⟨τ, hτ⟩ : ∃ τ : A →+* MvPowerSeries (Fin d) ℂ, ∀ a, τ a = taylor ζ₀ (t · a) :=
    ⟨.mk' ⟨⟨fun a => taylor ζ₀ (t · a), by simp⟩, fun a b => by simp [taylor_mul (h a) (h b)]⟩
      fun a b => by simp [taylor_add (h a) (h b)], fun _ => rfl⟩
  have hC (c) : τ (algebraMap Qbar A c) = .C (t ζ₀ (algebraMap Qbar A c)) := by
    simp [hτ, funext fun ζ => ht.const ζ ζ₀ c]
  have hX (i) : τ (z i) = .X i + .C (ζ₀ i) := by rw [hτ, taylor_congr (ht.eventuallyEq hζ₀ i), taylor_coordinate]
  refine ⟨τ.toAlgebra, ?_, hτ, hC, hX⟩
  have H := flat_expansion (τ.comp (MvPolynomial.aeval (R := Qbar) z).toRingHom)
    ((t ζ₀).comp (algebraMap Qbar A)) ζ₀ (by simpa using hC) (by simpa using hX)
  algebraize [(MvPolynomial.aeval (R := Qbar) z).toRingHom, τ, τ.comp (MvPolynomial.aeval (R := Qbar) z).toRingHom]
  exact Algebra.FormallyUnramified.flat_of_restrictScalars (MvPolynomial (Fin d) Qbar) A _

theorem IsParametrisation.exists_formal_branch {K L V : Type} [Field K] [Field L] [Algebra A K] [Algebra A L]
    [FaithfulSMul A K] [Algebra.IsAlgebraic A K] (ht : IsParametrisation z t U) (hζ₀ : ζ₀ ∈ U) {θ : V → K}
    (hθ : θ ≠ 0) {𝒯 : Set (V → (Fin d → ℂ) → ℂ)} (hcount : (⋃ Θ ∈ 𝒯, Set.range Θ).Countable)
    (han : ∀ Θ ∈ 𝒯, ∀ y, AnalyticOnNhd ℂ (Θ y) U)
    (hval : ∀ ζ ∈ U, ∀ η : K →+* ℂ, η.comp (algebraMap A K) = t ζ →
      ∃ Θ ∈ 𝒯, ∃ κ : ℂ, ∀ y, η (θ y) = κ * Θ y ζ)
    (j : MvPowerSeries (Fin d) ℂ →+* L) (hj : Function.Injective j)
    (hA : ∀ a, j (taylor ζ₀ (t · a)) = algebraMap A L a) (ψ : K →ₐ[A] L) :
    ∃ Θ ∈ 𝒯, ∃ κ ≠ 0, ∀ y, ψ (θ y) = κ * j (taylor ζ₀ (Θ y)) := by
  obtain ⟨T, _, hT⟩ : ∃ T : Set ((Fin d → ℂ) → ℂ), Countable T ∧ ∀ f, f ∈ T ↔ ∃ Θ ∈ 𝒯, ∃ y, Θ y = f :=
    ⟨_, hcount.to_subtype, by simp⟩
  have : Countable (MvPolynomial T A) := by
    have H (σ R : Type) [CommRing R] [Countable σ] [Countable R] : Countable (MvPolynomial σ R) :=
      Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
    have : Countable Qbar := Set.countable_univ_iff.1 <|
      (Algebraic.countable ℚ Qbar).mono fun c _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic c
    have := Nash.smooth_of_coordinates hz
    obtain ⟨n, π, hπ, -⟩ := Algebra.FinitePresentation.out (R := Qbar) (A := A)
    have := hπ.countable
    exact H T A
  let α := MvPolynomial.aeval (R := A) fun f : T => j (taylor ζ₀ f)
  let β (ζ) := MvPolynomial.eval₂Hom (t ζ) fun f : T => f.1 ζ
  have H (p) : AnalyticOnNhd ℂ (β · p) U ∧ j (taylor ζ₀ (β · p)) = α p := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa [α, β, hA] using ht.analytic a
    | add p q hp hq => simpa [taylor_add (hp.1 _ hζ₀) (hq.1 _ hζ₀), hp.2, hq.2] using! hp.1.add hq.1
    | mul_X p f hp =>
      have hf : AnalyticOnNhd ℂ f.1 U := let ⟨Θ, h, y, e⟩ := (hT f).1 f.2; e ▸ han Θ h y
      have e (ζ) : β ζ (.X f) = f.1 ζ := MvPolynomial.eval₂Hom_X' ..
      simpa [e, taylor_mul (hp.1 _ hζ₀) (hf _ hζ₀), hp.2, α] using! hp.1.mul hf
  obtain ⟨ζ, hζ, h⟩ := exists_veryGeneral ht.isOpen hζ₀ fun p => (H p).1
  replace h (p) : α p = 0 ↔ β ζ p = 0 := by rw [← h, ← (H p).2, map_eq_zero_iff j hj]
  obtain ⟨η, hη, transfer⟩ := Nash.exists_embedding ψ α (β ζ) h
  obtain ⟨Θ, hΘ, κ, hκ⟩ := hval ζ hζ η (RingHom.ext fun a => by simp [hη, β])
  obtain ⟨y₀, (h₀ : θ y₀ ≠ 0)⟩ := Function.ne_iff.1 hθ
  let p (y) : MvPolynomial T A := .X ⟨Θ y, (hT _).2 ⟨Θ, hΘ, y, rfl⟩⟩
  have hβ (y) : β ζ (p y) = Θ y ζ := MvPolynomial.eval₂Hom_X' ..
  have h₁ : α (p y₀) ≠ 0 := fun e => (map_ne_zero η).2 h₀ (by rw [hκ, ← hβ, (h _).1 e, mul_zero])
  refine ⟨Θ, hΘ, _, div_ne_zero ((map_ne_zero ψ).2 h₀) h₁, fun y => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff h₁, transfer _ (θ y₀) _ (p y) (by rw [hκ, hκ, hβ, hβ, mul_right_comm])]
  simp [α, p]

variable {K V : Type} [IsDomain A] [Field K] [Algebra Qbar K] [Algebra A K]
  [IsScalarTower Qbar A K] [FaithfulSMul A K] [Algebra.IsAlgebraic A K]

theorem IsParametrisation.exists_branch (ht : IsParametrisation z t U) (hζ₀ : ζ₀ ∈ U) {θ : V → K} (hθ : θ ≠ 0)
    (𝒯 : Set (V → (Fin d → ℂ) → ℂ)) (hcount : (⋃ Θ ∈ 𝒯, Set.range Θ).Countable)
    (han : ∀ Θ ∈ 𝒯, ∀ y, AnalyticOnNhd ℂ (Θ y) U)
    (hval : ∀ ζ ∈ U, ∀ η : K →+* ℂ, η.comp (algebraMap A K) = t ζ →
      ∃ Θ ∈ 𝒯, ∃ κ : ℂ, ∀ y, η (θ y) = κ * Θ y ζ)
    (O : ValuationSubring K) (x : O →+* ℂ) [IsLocalHom x]
    (hx : ∀ a, ∃ h : algebraMap A K a ∈ O, x ⟨_, h⟩ = t ζ₀ a) :
    ∃ Θ ∈ 𝒯, ∀ y', Θ y' ζ₀ ≠ 0 → θ y' ≠ 0 ∧ ∀ y, θ y / θ y' ∈ henselization A O ∧
      (∃ h : θ y / θ y' ∈ O, x ⟨_, h⟩ = Θ y ζ₀ / Θ y' ζ₀) ∧
      ∀ (D : Derivation Qbar K K) (c : Fin d → A), (∀ i, D (algebraMap A K (z i)) = algebraMap A K (c i)) →
        ∃ h : D (θ y / θ y') ∈ O, x ⟨_, h⟩ = fderiv ℂ (fun ζ => Θ y ζ / Θ y' ζ) ζ₀ fun i => t ζ₀ (c i) := by
  have := Nash.smooth_of_coordinates hz
  have := isIntegrallyClosed_of_smooth Qbar A
  have := Algebra.FiniteType.isNoetherianRing Qbar A
  have := Algebra.charZero_of_charZero Qbar A
  have := NoZeroDivisors.to_isDomain (MvPowerSeries (Fin d) ℂ)
  have := isIntegrallyClosed_mvPowerSeries ℂ d
  obtain ⟨_, _, hτ, hC, hX⟩ := ht.exists_expansion hz hζ₀
  obtain ⟨L, _, _, _, j, Φ, hj, hO⟩ := exists_compositum (A := A) O x (MvPowerSeries.constantCoeff (σ := Fin d))
    (by simpa [hτ] using hx)
  have branch := ht.exists_formal_branch (L := L) hz hζ₀ hθ hcount han hval j hj fun a => hτ a ▸ j.commutes a
  simp only [RingHom.coe_coe] at branch
  obtain ⟨Θ, hΘ, κ, hκ, e⟩ := branch Φ
  refine ⟨Θ, hΘ, fun y' hy' => ?_⟩
  have h₀ : j (taylor ζ₀ (Θ y')) ≠ 0 :=
    (map_ne_zero_iff j hj).2 fun h => hy' (by simpa using congr(MvPowerSeries.constantCoeff $h))
  refine ⟨(map_ne_zero Φ).1 (e y' ▸ mul_ne_zero hκ h₀), fun y => ?_⟩
  have ha (y) := han Θ hΘ y ζ₀ hζ₀
  have hg := (ha y).fun_div (ha y') hy'
  have hf : j (taylor ζ₀ fun ζ => Θ y ζ / Θ y' ζ) = Φ (θ y / θ y') := by
    rw [map_div₀, e, e, mul_div_mul_left _ _ hκ, eq_div_iff h₀, ← map_mul, ← taylor_mul hg (ha y'), taylor_congr]
    exact ((ha y').continuousAt.eventually_ne hy').mono fun _ => div_mul_cancel₀ _
  refine ⟨?_, by simpa using hO _ _ hf, fun D c hD => ?_⟩
  · refine mem_henselization_of_conjugates hj (k := Qbar) MvPowerSeries.pderiv (fun i => ?_)
      exists_isUnit_of_pderiv_mem (fun f ⟨s, hs⟩ => (hO f s hs).1) ⟨_, hf⟩ fun ψ => ?_
    · refine (exists_derivation_of_etale hz (Pi.single i 1)).imp fun δ hδ => ?_
      exact Nash.derivation_eq hz (algebraMap A _) (.id _ _) (algebraMap A _) (fun _ => rfl) δ _ (by simp) (by simp)
        (by simp [hC]) (by simp [hX, hδ, MvPowerSeries.pderiv_X, Pi.single_apply])
    · obtain ⟨Θ, -, κ, hκ, e⟩ := branch ψ
      rw [map_div₀, e, e, mul_div_mul_left _ _ hκ]
      exact div_mem (Subfield.subset_closure ⟨_, rfl⟩) (Subfield.subset_closure ⟨_, rfl⟩)
  obtain ⟨E, hE⟩ : ∃ E : Derivation ℂ (MvPowerSeries (Fin d) ℂ) (MvPowerSeries (Fin d) ℂ),
      ∀ s, E s = ∑ i, algebraMap A _ (c i) * MvPowerSeries.pderiv i s :=
    ⟨∑ i, algebraMap A (MvPowerSeries (Fin d) ℂ) (c i) • MvPowerSeries.pderiv i,
      fun s => by rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]; rfl⟩
  have H := Nash.derivation_eq hz (algebraMap A L) (IsScalarTower.toAlgHom Qbar A K) Φ Φ.commutes D
    (fun a => j (E (algebraMap A _ a))) (by simp) (by simp) (by simp [hC, hE])
    (by simp [hX, hE, hD, MvPowerSeries.pderiv_X, Pi.single_apply])
  rw [apply_eq_sum]
  simpa [hE, hτ, pderiv_taylor hg, partialDeriv] using hO _ _ (map_derivation Φ hj D E H hf)

end MainClauses.AnabelianReciprocity.Forms.Prym
