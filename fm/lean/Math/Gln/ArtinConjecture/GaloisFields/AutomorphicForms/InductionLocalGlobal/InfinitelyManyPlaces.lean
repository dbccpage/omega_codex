import Gln.ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors
import Gln.ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e51
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem dim_eq_of_trace_pow {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin k) (Fin k) ℂ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (h : ∀ m : ℕ, 0 < m → (A ^ m).trace = (B ^ m).trace) : n = k := by
  set r := A.charpoly * B.charpoly with hr
  have hrA : Polynomial.aeval A r = 0 := by simp [hr, Matrix.aeval_self_charpoly]
  have hrB : Polynomial.aeval B r = 0 := by simp [hr, Matrix.aeval_self_charpoly]
  have key : ∀ {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ), (Polynomial.aeval M r).trace =
      ∑ i ∈ Finset.range r.natDegree, r.coeff (i + 1) * (M ^ (i + 1)).trace + r.coeff 0 * p := by
    intro p M
    rw [Polynomial.aeval_eq_sum_range, Matrix.trace_sum, Finset.sum_range_succ']
    simp [Matrix.trace_smul, Matrix.trace_one]
  have h0 : r.coeff 0 ≠ 0 := by
    rw [hr, Polynomial.mul_coeff_zero]
    refine mul_ne_zero ?_ ?_
    · intro hc; apply hA; rw [Matrix.det_eq_sign_charpoly_coeff, hc, mul_zero]
    · intro hc; apply hB; rw [Matrix.det_eq_sign_charpoly_coeff, hc, mul_zero]
  have e1 := key A
  have e2 := key B
  rw [hrA, Matrix.trace_zero] at e1
  rw [hrB, Matrix.trace_zero] at e2
  have hs : ∑ i ∈ Finset.range r.natDegree, r.coeff (i + 1) * (A ^ (i + 1)).trace =
      ∑ i ∈ Finset.range r.natDegree, r.coeff (i + 1) * (B ^ (i + 1)).trace :=
    Finset.sum_congr rfl fun i _ => by rw [h (i + 1) (Nat.succ_pos i)]
  have : r.coeff 0 * (n : ℂ) = r.coeff 0 * (k : ℂ) := by linear_combination e2 - e1 - hs
  exact_mod_cast mul_left_cancel₀ h0 this

section wd
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem mult_le_of_conj (V U : WD x n) (T : GL (Fin n) ℂ) (h : ∀ w, U.ρ w * T.val = T.val * V.ρ w)
    (μ : x.W →* ℂˣ) : mult V μ ≤ mult U μ := by
  unfold mult
  set f := T.val.mulVecLin
  have hinj : Function.Injective f := by
    intro a b hab
    have := congrArg (fun c => Matrix.mulVec (T⁻¹).val c) hab
    simpa [f, Matrix.mulVec_mulVec] using this
  refine le_trans (le_of_eq (Submodule.equivMapOfInjective f hinj _).finrank_eq) (Submodule.finrank_mono ?_)
  rintro _ ⟨a, ha, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
  intro w
  have hw := ha w
  simp only [f, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  calc Matrix.mulVec ((U.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)) * T.val) a
      = Matrix.mulVec (T.val * (V.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n))) a := by
        rw [Matrix.sub_mul, Matrix.mul_sub, h w, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    _ = Matrix.mulVec T.val (Matrix.mulVec (V.ρ w - (μ w : ℂ) • (1 : LocalCorrespondence.Mat n)) a) := by
        rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hw, Matrix.mulVec_zero]

theorem mult_eq_of_conj (V U : WD x n) (T : GL (Fin n) ℂ) (h : ∀ w, U.ρ w * T.val = T.val * V.ρ w)
    (μ : x.W →* ℂˣ) : mult V μ = mult U μ := by
  refine le_antisymm (mult_le_of_conj V U T h μ) (mult_le_of_conj U V T⁻¹ (fun w => ?_) μ)
  have := congrArg (fun M => (T⁻¹).val * M * (T⁻¹).val) (h w)
  simp only [Matrix.mul_assoc] at this
  simpa [← Matrix.mul_assoc] using this.symm

theorem conj_of_res {y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hs : ∀ w', ∃ w, e.Im w' w) (V₁ V₂ : WD x n) (U₁ U₂ : WD y n)
    (M : GL (Fin n) ℂ) (hM : ∀ w, V₂.ρ w * M.val = M.val * V₁.ρ w) (h₁ : WD.IsRes e V₁ U₁) (h₂ : WD.IsRes e V₂ U₂) :
    ∃ T : GL (Fin n) ℂ, ∀ w', U₂.ρ w' * T.val = T.val * U₁.ρ w' := by
  obtain ⟨X₁, -, hX₁⟩ := h₁
  obtain ⟨X₂, -, hX₂⟩ := h₂
  refine ⟨X₂ * M * X₁⁻¹, fun w' => ?_⟩
  obtain ⟨w, hw⟩ := hs w'
  have e1 : U₁.ρ w' = X₁.val * V₁.ρ w * (X₁⁻¹).val := by
    rw [← hX₁ w' w hw, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have e2 : U₂.ρ w' * X₂.val = X₂.val * V₂.ρ w := hX₂ w' w hw
  simp only [Units.val_mul]
  rw [e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, Matrix.mul_assoc X₂.val, hM w]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (X₁⁻¹).val, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
end wd

section places
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem exists_over (l : RamanujanSelberg.Pl F) : ∃ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = l := by
  haveI : l.asIdeal.IsMaximal := l.isMaximal
  have hker : RingHom.ker (algebraMap (𝓞 F) (𝓞 K)) ≤ l.asIdeal := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K))]
    exact bot_le
  obtain ⟨Q, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral l.asIdeal hker
  have hQb : Q ≠ ⊥ := by
    rintro rfl
    apply l.ne_bot
    rw [← hc, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K))]
  refine ⟨⟨Q, hQ.isPrime, hQb⟩, ?_⟩
  ext1
  exact hc

theorem finite_over (l : RamanujanSelberg.Pl F) : Finite {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = l} := by
  have hI : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) l.asIdeal ≠ 0 :=
    Ideal.map_ne_bot_of_ne_bot l.ne_bot
  refine Set.Finite.to_subtype ((Ideal.finite_factors hI).subset ?_)
  intro w hw
  simp only [Set.mem_setOf_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, ← hw]
  exact le_rfl

theorem infinite_places₄ (K : Type) [Field K] [NumberField K] : Infinite (RamanujanSelberg.Pl K) := by
  have key : ∀ p : ℕ, p.Prime → ∃ w : RamanujanSelberg.Pl K,
      Ideal.comap (algebraMap ℤ (𝓞 K)) w.asIdeal = Ideal.span {(p : ℤ)} := by
    intro p hp
    have hpr : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
    have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
    haveI : (Ideal.span {(p : ℤ)}).IsMaximal := hpr.isMaximal hne
    have hinj := FaithfulSMul.algebraMap_injective ℤ (𝓞 K)
    have hker : RingHom.ker (algebraMap ℤ (𝓞 K)) ≤ Ideal.span {(p : ℤ)} := by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le
    obtain ⟨Q, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral _ hker
    have hQb : Q ≠ ⊥ := by
      rintro rfl
      apply hne
      rw [← hc, Ideal.comap_bot_of_injective _ hinj]
    exact ⟨⟨Q, hQ.isPrime, hQb⟩, hc⟩
  choose f hf using key
  let g : {p : ℕ // p.Prime} → RamanujanSelberg.Pl K := fun p => f p.1 p.2
  have hg : Function.Injective g := by
    intro p q h
    have h' : Ideal.span {(p.1 : ℤ)} = Ideal.span {(q.1 : ℤ)} := by
      rw [← hf p.1 p.2, ← hf q.1 q.2]
      exact congrArg (fun w : RamanujanSelberg.Pl K => Ideal.comap (algebraMap ℤ (𝓞 K)) w.asIdeal) h
    rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at h'
    exact Subtype.ext (by simpa using h')
  haveI : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOf_prime.to_subtype
  exact Infinite.of_injective g hg
end places
end ArtinGaloisProofs.e_e51
