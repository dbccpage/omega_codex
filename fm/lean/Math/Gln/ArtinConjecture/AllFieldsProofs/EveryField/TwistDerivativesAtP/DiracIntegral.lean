import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA Filter IsLocalRing
open scoped TensorProduct

theorem coeff_algebraMap {A : Type} [CommRing A] [IsCNL A] (r : A) (k : ℤ) :
    MC.𝕆.coeff k (algebraMap A (MC.𝕆 A) r) = if k = 0 then r else 0 := by
  rw [← MC.𝕆.of_C, MC.𝕆.coeff_of, PowerSeries.coeff_C]
  by_cases hk : k = 0
  · subst hk; simp
  · rcases lt_or_gt_of_ne hk with h | h
    · simp [hk, not_le.2 h]
    · have : k.toNat ≠ 0 := by omega
      simp [hk, h.le, this]

section Ev
variable {O : Type} [CommRing O] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {B : Type} [CommRing B] [IsCNL B] [Algebra O B]
variable {G : Type} [CommGroup G] [TopologicalSpace G]

theorem meas_add (θ θ' : MC.𝔸 B G) : meas (θ + θ') = meas θ + meas θ' := by
  funext t
  simp only [meas, MC.co, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Pi.add_apply, coeff_add']

theorem integ_meas_add {p : ℕ} [IsFiniteZpModule p G] (y : Tay E B R) [IsLocalHom y.pt] {F : G → R} (c : IsCont E.Λ F)
    (θ θ' : MC.𝔸 B G) : integ (y.f ∘ meas (θ + θ')) F = integ (y.f ∘ meas θ) F + integ (y.f ∘ meas θ') F := by
  have h1 : (y.f ∘ meas (θ + θ') : Meas R G) = (1 : R) • (y.f ∘ meas θ) + y.f ∘ meas θ' := by
    rw [one_smul, meas_add]
    funext t
    simp
  rw [h1]
  have := add_integ' (p := p) ((IntegralPushforward.good y).isMeas θ) ((IntegralPushforward.good y).isMeas θ') c 1
  simp only [one_smul] at this ⊢
  exact this

omit [Algebra O B] in
theorem L'_single (φ : B →+* R) {Q : Type} (Fq : Q → R) (k : ℤ) (q : Q) (r : MC.𝕆 B) :
    L' φ Fq k (MonoidAlgebra.single q r) = Fq q * φ (MC.𝕆.coeff k r) := by
  unfold L'
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by rw [coeff_zero', map_zero, mul_zero])]

theorem one_tmul_eq (x : R) : (x ⊗ₜ[E.κ] (1 : E.W) : R ⊗[E.κ] E.W) =
    x • ((1 : R) ⊗ₜ[E.κ] ((1 : E.κ) ⊗ₜ[E.Λ] algebraMap (MC.𝕆 E.Λ) (FractionRing (MC.𝕆 E.Λ)) 1)) := by
  rw [map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

theorem integ_single {p : ℕ} [IsFiniteZpModule p G] (y : Tay E B R) [IsLocalHom y.pt] {F : G → R} (c : IsCont E.Λ F) (b : B) (g : G) :
    integ (y.f ∘ meas (algebraMap B (MC.𝔸 B G) b * Iwasawa.of _ g)) F = (y.f b * F g) ⊗ₜ[E.κ] (1 : E.W) := by
  show integ ((y.f : B →+* R) ∘ meas (algebraMap B (MC.𝔸 B G) b * Iwasawa.of _ g)) F = _
  apply IsConvergentIntegral.integ_eq
  obtain ⟨N, hN, hmem, hloc⟩ := c
  obtain ⟨My, hMy, hfin⟩ := y.fin
  choose U0 hU0 using fun n : ℕ => uniform (p := p) (maximalIdeal E.Λ ^ n • N).toAddSubgroup F
    (fun t => (hloc n t).mono fun t' ht' => jac_smul_le n N ht')
  refine ⟨(y.f b * F g) • fun k => algebraMap E.Λ R (MC.𝕆.coeff k (1 : MC.𝕆 E.Λ)), ?_, N * My, hN.mul hMy, fun e k => ?_⟩
  · rw [one_tmul_eq]
    exact hasCoeff_smul _ (Submodule.subset_span ⟨1, rfl⟩)
  rw [Filter.eventually_atBot]
  refine ⟨U0 e, fun U hU => ?_⟩
  rw [finsum_eq_L' (p := p) (y.f : B →+* R) F]
  have e1 : Iwasawa.proj U (algebraMap B (MC.𝔸 B G) b * Iwasawa.of (MC.𝕆 B) g) =
      MonoidAlgebra.single (g : G ⧸ U.toSubgroup) (algebraMap B (MC.𝕆 B) b) := by
    rw [map_mul]
    show MonoidAlgebra.single 1 (algebraMap B (MC.𝕆 B) b) * MonoidAlgebra.single (g : G ⧸ U.toSubgroup) 1 = _
    rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
  rw [e1, L'_single, coeff_algebraMap]
  have e2 : ((y.f : B →+* R) (if k = 0 then b else 0)) = y.f b * algebraMap E.Λ R (MC.𝕆.coeff k (1 : MC.𝕆 E.Λ)) := by
    rw [← map_one (algebraMap E.Λ (MC.𝕆 E.Λ)), coeff_algebraMap]
    split_ifs <;> simp
  obtain ⟨u, hu, he⟩ := out_mk_eq U.toSubgroup g
  have hF := hU0 e g u (hU hu)
  rw [← he] at hF
  have hm : (y.f : B →+* R) (if k = 0 then b else 0) ∈ My := hfin _
  rw [e2] at hm ⊢
  have : F ((g : G ⧸ U.toSubgroup).out) * (y.f b * algebraMap E.Λ R (MC.𝕆.coeff k (1 : MC.𝕆 E.Λ))) -
      ((y.f b * F g) • fun k => algebraMap E.Λ R (MC.𝕆.coeff k (1 : MC.𝕆 E.Λ))) k =
      (F ((g : G ⧸ U.toSubgroup).out) - F g) * (y.f b * algebraMap E.Λ R (MC.𝕆.coeff k (1 : MC.𝕆 E.Λ))) := by
    rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [this]
  exact Submodule.smul_induction_on (p := fun z => z * _ ∈ maximalIdeal E.Λ ^ e • (N * My)) hF
    (fun a ha n hn => by rw [smul_mul_assoc]; exact Submodule.smul_mem_smul ha (Submodule.mul_mem_mul hn hm))
    (fun z z' hz hz' => by rw [add_mul]; exact Submodule.add_mem _ hz hz')
end Ev
end ArtinAllFieldsProofs.KuranishiAtP
