import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.RiemannSumProduct
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
open scoped TensorProduct

section EvMain
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B] [Algebra O B]
variable {G : Type} [CommGroup G] [TopologicalSpace G]

omit [Algebra O B] in
theorem S_zero_fun {φ : B →+* R} (C : Coords φ) {Q : Type} (z : MonoidAlgebra (MC.𝕆 B) Q) :
    C.S (fun _ : Q => (0 : R)) z = 0 := by
  unfold Coords.S
  simp [TensorProduct.zero_tmul]

omit [Algebra O B] in
theorem lim_zero {φ : B →+* R} (C : Coords φ) (θ : MC.𝔸 B G) : C.Lim θ (fun _ => 0) 0 ⊥ :=
  ⟨Submodule.fg_bot, Submodule.zero_mem _, fun e => ⟨⊤, fun U _ => by
    rw [show (fun q : G ⧸ U.toSubgroup => (fun _ : G => (0 : R)) q.out) = fun _ => 0 from rfl, S_zero_fun, sub_zero]
    exact Submodule.zero_mem _⟩⟩

theorem isCont_mem {p : ℕ} [IsFiniteZpModule p G] {F : G → R} (c : IsCont E.Λ F) :
    ∃ N : Submodule E.Λ R, N.FG ∧ (∀ t, F t ∈ N) ∧ ∀ n : ℕ, ∃ U : OpenSubgroup G, ∀ x, ∀ u ∈ U,
      F (x * u) - F x ∈ maximalIdeal E.Λ ^ n • N := by
  obtain ⟨N, hN, hmem, hloc⟩ := c
  exact ⟨N, hN, hmem, fun n => uniform (p := p) (maximalIdeal E.Λ ^ n • N).toAddSubgroup F
    (fun t => (hloc n t).mono fun t' ht' => jac_smul_le n N ht')⟩

theorem mk_mul_out {U : OpenSubgroup G} (q q' : G ⧸ U.toSubgroup) :
    ∃ u ∈ U, (q * q').out = q.out * q'.out * u := by
  have : q * q' = ((q.out * q'.out : G) : G ⧸ U.toSubgroup) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  obtain ⟨u, hu, he⟩ := out_mk_eq U.toSubgroup (q.out * q'.out)
  exact ⟨u, hu, by rw [this, he]⟩

theorem exists_ringHom {p : ℕ} [IsFiniteZpModule p G] (y : Tay E B R) [IsLocalHom y.pt] {ψ : G →* R} (c : IsCont E.Λ ψ) :
    ∃ φ : MC.𝔸 B G →+* R ⊗[E.κ] E.W, (∀ θ, integ (y.f ∘ meas θ) ψ = φ θ) ∧
      (∀ b : B, φ (algebraMap _ _ b) = y.f b ⊗ₜ 1) ∧ (∀ g, φ (Iwasawa.of _ g) = ψ g ⊗ₜ 1) := by
  obtain ⟨C⟩ := (IntegralPushforward.good y).coords
  have hsingle := fun b g => integ_single (p := p) y c b g
  have hmul : ∀ θ θ' : MC.𝔸 B G, integ (y.f ∘ meas (θ * θ')) ψ = integ (y.f ∘ meas θ) ψ * integ (y.f ∘ meas θ') ψ := by
    intro θ θ'
    obtain ⟨t1, L1, h1⟩ := C.exists_Lim (p := p) θ c
    obtain ⟨t2, L2, h2⟩ := C.exists_Lim (p := p) θ' c
    obtain ⟨N, hN, hmem, hunif⟩ := isCont_mem (p := p) c
    have hw := C.isConvergentIntegral_mul_leibniz (p := p) (F3 := ψ) h1 h2 (lim_zero C θ) (lim_zero C θ') hN (fun e => by
      obtain ⟨U₀, hU₀⟩ := hunif e
      refine ⟨U₀, fun U hU q q' => ?_⟩
      obtain ⟨u, hu, he⟩ := mk_mul_out q q'
      rw [he, mul_zero, add_zero, ← map_mul]
      exact hU₀ _ u (hU hu))
    rw [show integ (y.f ∘ meas (θ * θ')) ψ = _ from hw.integ_eq, show integ (y.f ∘ meas θ) ψ = _ from h1.isConvergentIntegral_of_lim.integ_eq,
      show integ (y.f ∘ meas θ') ψ = _ from h2.isConvergentIntegral_of_lim.integ_eq, mul_zero, add_zero, ιt_mul]
  refine ⟨{ toFun := fun θ => integ (y.f ∘ meas θ) ψ
            map_one' := ?_
            map_mul' := hmul
            map_zero' := ?_
            map_add' := fun θ θ' => integ_meas_add (p := p) y c θ θ' }, fun θ => rfl, fun b => ?_, fun g => ?_⟩
  · have := hsingle 1 1
    rw [map_one, map_one, mul_one, map_one, map_one, one_mul] at this
    rw [this]; rfl
  · have := integ_meas_add (p := p) y c 0 0
    rw [add_zero] at this
    linear_combination -this
  · have := hsingle b 1
    rw [map_one, mul_one, map_one, mul_one] at this
    exact this
  · have := hsingle 1 g
    rw [map_one, one_mul, map_one, one_mul] at this
    exact this
end EvMain

section Leib
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B] [Algebra O B]
variable {G : Type} [CommGroup G] [TopologicalSpace G]

theorem max_le_jac (n : ℕ) (N : Submodule E.Λ R) : maximalIdeal E.Λ ^ n • N ≤ Ring.jacobson E.Λ ^ n • N := by
  rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

theorem isCont_twist {p : ℕ} [IsFiniteZpModule p G] {ψ : G →* R} (c : IsCont E.Λ ψ) (A : G → E.Λ)
    (hA : ∀ x y, A (x * y) = A x + A y) (hAc : ∀ n : ℕ, ∃ U : OpenSubgroup G, ∀ u ∈ U, A u ∈ maximalIdeal E.Λ ^ n) :
    IsCont E.Λ (fun g => A g • ψ g) := by
  obtain ⟨N, hN, hmem, hloc⟩ := c
  refine ⟨N, hN, fun t => N.smul_mem _ (hmem t), fun n t => ?_⟩
  obtain ⟨U, hU⟩ := hAc n
  have hUt : {t' : G | t⁻¹ * t' ∈ U} ∈ nhds t := by
    have hc : ContinuousAt (fun g : G => t⁻¹ * g) t := (continuous_const_mul t⁻¹).continuousAt
    have := hc.preimage_mem_nhds (U.isOpen.mem_nhds (by rw [inv_mul_cancel]; exact U.one_mem))
    exact this
  refine ((hloc n t).and hUt).mono fun t' ⟨h1, h2⟩ => ?_
  have e1 : t' = t * (t⁻¹ * t') := by rw [mul_inv_cancel_left]
  have : A t' • ψ t' - A t • ψ t = A t • (ψ t' - ψ t) + A (t⁻¹ * t') • ψ t' := by
    conv_lhs => rw [e1, hA, ← e1]
    rw [add_smul, smul_sub]; abel
  rw [this]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (max_le_jac n N (Submodule.smul_mem_smul (hU _ h2) (hmem t')))

theorem leibniz {p : ℕ} [IsFiniteZpModule p G] (y : Tay E B R) [IsLocalHom y.pt] {ψ : G →* R} (c : IsCont E.Λ ψ) (A : G → E.Λ)
    (hA : ∀ x y, A (x * y) = A x + A y) (hAc : ∀ n : ℕ, ∃ U : OpenSubgroup G, ∀ u ∈ U, A u ∈ maximalIdeal E.Λ ^ n)
    (θ θ' : MC.𝔸 B G) :
    integ (y.f ∘ meas (θ * θ')) (fun g => A g • ψ g) = integ (y.f ∘ meas θ) (fun g => A g • ψ g) * integ (y.f ∘ meas θ') ψ +
      integ (y.f ∘ meas θ) ψ * integ (y.f ∘ meas θ') (fun g => A g • ψ g) := by
  obtain ⟨C⟩ := (IntegralPushforward.good y).coords
  have cA := isCont_twist (p := p) c A hA hAc
  obtain ⟨t1, L1, h1⟩ := C.exists_Lim (p := p) θ c
  obtain ⟨t2, L2, h2⟩ := C.exists_Lim (p := p) θ' c
  obtain ⟨s1, K1, g1⟩ := C.exists_Lim (p := p) θ cA
  obtain ⟨s2, K2, g2⟩ := C.exists_Lim (p := p) θ' cA
  obtain ⟨N, hN, hmem, hunif⟩ := isCont_mem (p := p) c
  have hw := C.isConvergentIntegral_mul_leibniz (p := p) (F3 := fun g => A g • ψ g) g1 h2 h1 g2 hN (fun e => by
    obtain ⟨U₀, hU₀⟩ := hunif e
    obtain ⟨U₁, hU₁⟩ := hAc e
    refine ⟨U₀ ⊓ U₁, fun U hU q q' => ?_⟩
    obtain ⟨u, hu, he⟩ := mk_mul_out q q'
    rw [he]
    set x := q.out
    set x' := q'.out
    have : A (x * x' * u) • ψ (x * x' * u) - (A x • ψ x * ψ x' + ψ x * (A x' • ψ x')) =
        (A x + A x') • (ψ (x * x' * u) - ψ (x * x')) + A u • ψ (x * x' * u) := by
      rw [hA, hA, map_mul ψ x x']
      simp only [Algebra.smul_def, map_add]
      ring
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hU₀ _ u ((hU.trans inf_le_left) hu)))
      (Submodule.smul_mem_smul (hU₁ u ((hU.trans inf_le_right) hu)) (hmem _)))
  rw [show integ (y.f ∘ meas (θ * θ')) (fun g => A g • ψ g) = _ from hw.integ_eq,
    show integ (y.f ∘ meas θ) (fun g => A g • ψ g) = _ from g1.isConvergentIntegral_of_lim.integ_eq,
    show integ (y.f ∘ meas θ') (fun g => A g • ψ g) = _ from g2.isConvergentIntegral_of_lim.integ_eq,
    show integ (y.f ∘ meas θ) ψ = _ from h1.isConvergentIntegral_of_lim.integ_eq, show integ (y.f ∘ meas θ') ψ = _ from h2.isConvergentIntegral_of_lim.integ_eq,
    map_add, ιt_mul, ιt_mul]

theorem supp_zero {p : ℕ} [IsFiniteZpModule p G] (y : Tay E B R) [IsLocalHom y.pt] {ψ : G →* R} (c : IsCont E.Λ ψ) (A : G → E.Λ)
    (hA : ∀ x y, A (x * y) = A x + A y) (hAc : ∀ n : ℕ, ∃ U : OpenSubgroup G, ∀ u ∈ U, A u ∈ maximalIdeal E.Λ ^ n)
    {s : Set G} (hs : ∀ g ∈ s, A g = 0) (a : MC.𝔸 B G) (ha : MC.Supp s a) :
    integ (y.f ∘ meas a) (fun g => A g • ψ g) = 0 := by
  show integ ((y.f : B →+* R) ∘ meas a) (fun g => A g • ψ g) = 0
  apply IsConvergentIntegral.integ_eq
  obtain ⟨N, hN, hmem, -⟩ := c
  obtain ⟨My, hMy, hfin⟩ := y.fin
  refine ⟨0, hasCoeff_zero', N * My, hN.mul hMy, fun e k => ?_⟩
  obtain ⟨U₁, hU₁⟩ := hAc e
  rw [Filter.eventually_atBot]
  refine ⟨U₁, fun U hU => ?_⟩
  rw [finsum_eq_L' (p := p) (y.f : B →+* R) (fun g => A g • ψ g), Pi.zero_apply, sub_zero]
  unfold L'
  rw [Finsupp.sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  obtain ⟨g, hg, rfl⟩ := ha U q (Finsupp.mem_support_iff.1 hq)
  obtain ⟨u, hu, he⟩ := out_mk_eq U.toSubgroup g
  beta_reduce
  rw [he, hA, hs g hg, zero_add, smul_mul_assoc]
  exact Submodule.smul_mem_smul (hU₁ u (hU hu)) (Submodule.mul_mem_mul (hmem _) (hfin _))
end Leib
end ArtinAllFieldsProofs.KuranishiAtP
