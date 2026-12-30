import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralLeibnizRule
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
open scoped TensorProduct

section C3Ev
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B]
variable {G : Type} [CommGroup G] [TopologicalSpace G]

theorem c3_integ_meas_add {p : ℕ} [IsFiniteZpModule p G] {φ : B →+* R} (hφ : Good φ) {F : G → R} (c : IsCont E.Λ F)
    (θ θ' : MC.𝔸 B G) : integ (φ ∘ meas (θ + θ')) F = integ (φ ∘ meas θ) F + integ (φ ∘ meas θ') F := by
  have h1 : (φ ∘ meas (θ + θ') : Meas R G) = (1 : R) • (φ ∘ meas θ) + φ ∘ meas θ' := by
    rw [one_smul, meas_add]
    funext t
    simp
  rw [h1]
  have := add_integ' (p := p) (hφ.isMeas θ) (hφ.isMeas θ') c 1
  simp only [one_smul] at this ⊢
  exact this

theorem c3_integ_single {p : ℕ} [IsFiniteZpModule p G] {φ : B →+* R} (hφ : Good φ) {F : G → R} (c : IsCont E.Λ F) (b : B) (g : G) :
    integ (φ ∘ meas (algebraMap B (MC.𝔸 B G) b * Iwasawa.of _ g)) F = (φ b * F g) ⊗ₜ[E.κ] (1 : E.W) := by
  apply IsConvergentIntegral.integ_eq
  obtain ⟨N, hN, hmem, hloc⟩ := c
  obtain ⟨My, hMy, hfin, -⟩ := hφ
  choose U0 hU0 using fun n : ℕ => uniform (p := p) (maximalIdeal E.Λ ^ n • N).toAddSubgroup F
    (fun t => (hloc n t).mono fun t' ht' => jac_smul_le n N ht')
  refine ⟨(φ b * F g) • fun k => algebraMap E.Λ R (MC.𝕆.coeff k (1 : MC.𝕆 E.Λ)), ?_, N * My, hN.mul hMy, fun e k => ?_⟩
  · rw [one_tmul_eq]
    exact hasCoeff_smul _ (Submodule.subset_span ⟨1, rfl⟩)
  rw [Filter.eventually_atBot]
  refine ⟨U0 e, fun U hU => ?_⟩
  rw [finsum_eq_L' (p := p) φ F]
  have e1 : Iwasawa.proj U (algebraMap B (MC.𝔸 B G) b * Iwasawa.of (MC.𝕆 B) g) =
      MonoidAlgebra.single (g : G ⧸ U.toSubgroup) (algebraMap B (MC.𝕆 B) b) := by
    rw [map_mul]
    show MonoidAlgebra.single 1 (algebraMap B (MC.𝕆 B) b) * MonoidAlgebra.single (g : G ⧸ U.toSubgroup) 1 = _
    rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
  rw [e1, L'_single, coeff_algebraMap]
  have e2 : (φ (if k = 0 then b else 0)) = φ b * algebraMap E.Λ R (MC.𝕆.coeff k (1 : MC.𝕆 E.Λ)) := by
    rw [← map_one (algebraMap E.Λ (MC.𝕆 E.Λ)), coeff_algebraMap]
    split_ifs <;> simp
  obtain ⟨u, hu, he⟩ := out_mk_eq U.toSubgroup g
  have hF := hU0 e g u (hU hu)
  rw [← he] at hF
  have hm : φ (if k = 0 then b else 0) ∈ My := hfin _
  rw [e2] at hm ⊢
  have : F ((g : G ⧸ U.toSubgroup).out) * (φ b * algebraMap E.Λ R (MC.𝕆.coeff k (1 : MC.𝕆 E.Λ))) -
      ((φ b * F g) • fun k => algebraMap E.Λ R (MC.𝕆.coeff k (1 : MC.𝕆 E.Λ))) k =
      (F ((g : G ⧸ U.toSubgroup).out) - F g) * (φ b * algebraMap E.Λ R (MC.𝕆.coeff k (1 : MC.𝕆 E.Λ))) := by
    rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [this]
  exact Submodule.smul_induction_on (p := fun z => z * _ ∈ maximalIdeal E.Λ ^ e • (N * My)) hF
    (fun a ha n hn => by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul ha (Submodule.mul_mem_mul hn hm))
    (fun z z' hz hz' => by rw [add_mul]; exact Submodule.add_mem _ hz hz')

theorem c3_ringHom {p : ℕ} [IsFiniteZpModule p G] {φ : B →+* R} (hφ : Good φ) {ψ : G →* R} (c : IsCont E.Λ ψ) :
    ∃ ev : MC.𝔸 B G →+* R ⊗[E.κ] E.W, (∀ θ, integ (φ ∘ meas θ) ψ = ev θ) ∧
      (∀ b : B, ev (algebraMap _ _ b) = φ b ⊗ₜ 1) ∧ (∀ g, ev (Iwasawa.of _ g) = ψ g ⊗ₜ 1) := by
  obtain ⟨C⟩ := hφ.coords
  have hsingle := fun b g => c3_integ_single (p := p) hφ c b g
  have hmul : ∀ θ θ' : MC.𝔸 B G, integ (φ ∘ meas (θ * θ')) ψ = integ (φ ∘ meas θ) ψ * integ (φ ∘ meas θ') ψ := by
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
    rw [show integ (φ ∘ meas (θ * θ')) ψ = _ from hw.integ_eq, show integ (φ ∘ meas θ) ψ = _ from h1.isConvergentIntegral_of_lim.integ_eq,
      show integ (φ ∘ meas θ') ψ = _ from h2.isConvergentIntegral_of_lim.integ_eq, mul_zero, add_zero, ιt_mul]
  refine ⟨{ toFun := fun θ => integ (φ ∘ meas θ) ψ
            map_one' := ?_
            map_mul' := hmul
            map_zero' := ?_
            map_add' := fun θ θ' => c3_integ_meas_add (p := p) hφ c θ θ' }, fun θ => rfl, fun b => ?_, fun g => ?_⟩
  · have := hsingle 1 1
    rw [map_one, map_one, mul_one, map_one, map_one, one_mul] at this
    rw [this]; rfl
  · have := c3_integ_meas_add (p := p) hφ c 0 0
    rw [add_zero] at this
    linear_combination -this
  · have := hsingle b 1
    rw [map_one, mul_one, map_one, mul_one] at this
    exact this
  · have := hsingle 1 g
    rw [map_one, one_mul, map_one, one_mul] at this
    exact this

theorem c3_leibniz {p : ℕ} [IsFiniteZpModule p G] {φ : B →+* R} (hφ : Good φ) {ψ : G →* R} (c : IsCont E.Λ ψ) (A : G → E.Λ)
    (hA : ∀ x y, A (x * y) = A x + A y) (hAc : ∀ n : ℕ, ∃ U : OpenSubgroup G, ∀ u ∈ U, A u ∈ maximalIdeal E.Λ ^ n)
    (θ θ' : MC.𝔸 B G) :
    integ (φ ∘ meas (θ * θ')) (fun g => A g • ψ g) = integ (φ ∘ meas θ) (fun g => A g • ψ g) * integ (φ ∘ meas θ') ψ +
      integ (φ ∘ meas θ) ψ * integ (φ ∘ meas θ') (fun g => A g • ψ g) := by
  obtain ⟨C⟩ := hφ.coords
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
  rw [show integ (φ ∘ meas (θ * θ')) (fun g => A g • ψ g) = _ from hw.integ_eq,
    show integ (φ ∘ meas θ) (fun g => A g • ψ g) = _ from g1.isConvergentIntegral_of_lim.integ_eq,
    show integ (φ ∘ meas θ') (fun g => A g • ψ g) = _ from g2.isConvergentIntegral_of_lim.integ_eq,
    show integ (φ ∘ meas θ) ψ = _ from h1.isConvergentIntegral_of_lim.integ_eq, show integ (φ ∘ meas θ') ψ = _ from h2.isConvergentIntegral_of_lim.integ_eq,
    map_add, ιt_mul, ιt_mul]
end C3Ev
end ArtinAllFieldsProofs.KuranishiAtP
