import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.LocalLemmas
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_loc3
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem mulVec_mem_monodromyInvariants (V : WD x n) (Φ : x.W) : ∀ a ∈ V.inertiaInvariantsKerMonodromy, V.ρ Φ *ᵥ a ∈ V.inertiaInvariantsKerMonodromy := by
  intro a ha
  simp only [WD.inertiaInvariantsKerMonodromy, WD.inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at ha ⊢
  constructor
  · intro w hw
    have hdeg : deg (Φ⁻¹ * w * Φ) = 0 := by simp [deg] at hw ⊢; omega
    have h := ha.1 (Φ⁻¹ * w * Φ) hdeg
    have : V.ρ w *ᵥ V.ρ Φ *ᵥ a = V.ρ Φ *ᵥ V.ρ (Φ⁻¹ * w * Φ) *ᵥ a := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
      congr 2
      group
    rw [this, h]
  · have e := congrArg (· *ᵥ a) (V.rel Φ)
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ha.2, Matrix.mulVec_zero] at e
    refine (smul_eq_zero.1 e.symm).resolve_left ?_
    have hq : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 x.v.ne_bot)
    simpa [nrm] using zpow_ne_zero (deg Φ) hq

theorem L_stable (V : WD x n) (Φ : x.W) (s : ℂ) :
    ∀ a ∈ V.inertiaInvariantsKerMonodromy, (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy := fun a ha => by
  simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  exact V.inertiaInvariantsKerMonodromy.sub_mem ha (V.inertiaInvariantsKerMonodromy.smul_mem _ (mulVec_mem_monodromyInvariants V Φ a ha))

theorem sum_equiv {k : ℕ} {d : Fin k → ℕ} {U : ∀ i, WD x (d i)} {V : WD x n} (h : WD.IsSum U 0 V) :
    ∃ ψ : (∀ i, Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      (∀ c, V.N *ᵥ ψ c = ψ fun i => (U i).N *ᵥ c i) ∧ ∀ w c, V.ρ w *ᵥ ψ c = ψ fun i => (U i).ρ w *ᵥ c i := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  let f : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
  have hf : ∀ c, f c = ∑ i, j i *ᵥ c i := fun c => by simp [f, LinearMap.sum_apply]
  have hs : Function.Surjective f := by
    refine LinearMap.range_eq_top.1 ?_
    rw [eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨Pi.single i b, ?_⟩
    rw [hf, Finset.sum_eq_single i (fun o _ ho => by simp [ho]) (by simp)]
    simp
  have hi : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_pi_fintype, hn])).2 hs
  refine ⟨LinearEquiv.ofBijective f ⟨hi, hs⟩, fun c => ?_, fun w c => ?_⟩
  · show V.N *ᵥ f c = f _
    simp only [hf, Matrix.mulVec_sum, Matrix.mulVec_mulVec, (hj _).1]
  · show V.ρ w *ᵥ f c = f _
    simp only [hf, Matrix.mulVec_sum, Matrix.mulVec_mulVec, (hj _).2 w]
    simp [nrm]

theorem det_pi_comp_proj₂ {ι : Type} [Fintype ι] [LinearOrder ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, FiniteDimensional ℂ (M i)] (f : ∀ i, M i →ₗ[ℂ] M i) :
    LinearMap.det (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i) = ∏ i, LinearMap.det (f i) := by
  let b := fun i => Module.finBasis ℂ (M i)
  have e : LinearMap.toMatrix (Pi.basis b) (Pi.basis b) (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i) =
      Matrix.blockDiagonal' fun i => LinearMap.toMatrix (b i) (b i) (f i) := by
    ext ⟨i, a⟩ ⟨j, c⟩
    by_cases h : i = j
    · subst h
      simp [LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr]
    · simp [LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr, Matrix.blockDiagonal'_apply_ne _ _ _ h,
        Pi.single_eq_of_ne h]
  rw [← LinearMap.det_toMatrix (Pi.basis b), e, (Matrix.blockTriangular_blockDiagonal' _).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← LinearMap.det_toMatrix (b i) (f i), ← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
  congr 1
  ext a c
  simp [Matrix.toSquareBlock_def, Equiv.sigmaSubtype]

theorem det_sum {k : ℕ} {d : Fin k → ℕ} (U : ∀ i, WD x (d i)) (V : WD x n) (h : WD.IsSum U 0 V) (w : x.W) :
    (V.ρ w).det = ∏ i, ((U i).ρ w).det := by
  obtain ⟨ψ, -, hρ⟩ := sum_equiv h
  have e : (V.ρ w).mulVecLin = (ψ : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ)) ∘ₗ
      (LinearMap.pi fun i => ((U i).ρ w).mulVecLin ∘ₗ LinearMap.proj i) ∘ₗ (ψ.symm : (Fin n → ℂ) →ₗ[ℂ] _) :=
    LinearMap.ext fun a => by
      have := hρ w (ψ.symm a)
      rw [LinearEquiv.apply_symm_apply] at this
      exact this
  rw [← LinearMap.det_toLin', Matrix.toLin'_apply', e, LinearMap.det_conj, det_pi_comp_proj₂]
  exact Finset.prod_congr rfl fun i _ => by rw [← Matrix.toLin'_apply', LinearMap.det_toLin']

theorem inverse_lFactor_directSum {k : ℕ} {d : Fin k → ℕ} (U : ∀ i, WD x (d i)) (V : WD x n) (h : WD.IsSum U 0 V) (Φ : x.W) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = ∏ i, (U i).WeilDeligneLFactorInv Φ s := by
  obtain ⟨ψ, hN, hρ⟩ := sum_equiv h
  have hm : ∀ c, ψ c ∈ V.inertiaInvariantsKerMonodromy ↔ ∀ i, c i ∈ (U i).inertiaInvariantsKerMonodromy := fun c => by
    simp only [WD.inertiaInvariantsKerMonodromy, WD.inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, hN, hρ, map_eq_zero_iff ψ ψ.injective, ψ.injective.eq_iff,
      funext_iff (f := fun i => (U i).N *ᵥ c i), funext_iff (g := c), Pi.zero_apply]
    exact ⟨fun h i => ⟨fun w hw => h.1 w hw i, h.2 i⟩, fun h => ⟨fun w hw i => (h i).1 w hw, fun i => (h i).2⟩⟩
  let E : (∀ i, (U i).inertiaInvariantsKerMonodromy) ≃ₗ[ℂ] V.inertiaInvariantsKerMonodromy :=
    { toFun := fun c => ⟨ψ fun i => (c i).1, (hm _).2 fun i => (c i).2⟩
      map_add' := fun a b => Subtype.ext (map_add ψ (fun i => (a i).1) fun i => (b i).1)
      map_smul' := fun z a => Subtype.ext (map_smul ψ z fun i => (a i).1)
      invFun := fun a i => ⟨ψ.symm a.1 i, (hm (ψ.symm a.1)).1 (by rw [LinearEquiv.apply_symm_apply]; exact a.2) i⟩
      left_inv := fun c => by
        funext i
        exact Subtype.ext (congrFun (ψ.symm_apply_apply fun i => (c i).1) i)
      right_inv := fun a => Subtype.ext (ψ.apply_symm_apply a.1) }
  simp only [WD.WeilDeligneLFactorInv, detOn]
  rw [dif_pos (L_stable V Φ s)]
  refine Eq.trans ?_ ((det_pi_comp_proj₂ fun i => (1 - (x.q : ℂ) ^ (-s) • (U i).ρ Φ).mulVecLin.restrict (L_stable (U i) Φ s)).trans
    (Finset.prod_congr rfl fun i _ => by rw [dif_pos (L_stable (U i) Φ s)]))
  rw [← LinearMap.det_conj (LinearMap.pi _) E]
  congr 1
  refine LinearMap.ext fun a => Subtype.ext ?_
  show (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) *ᵥ a.1 = ψ fun i => (1 - (x.q : ℂ) ^ (-s) • (U i).ρ Φ) *ᵥ ψ.symm a.1 i
  conv_lhs => rw [← ψ.apply_symm_apply a.1]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hρ, ← map_smul, ← map_sub]
  congr 1
  funext i
  simp [Matrix.sub_mulVec, Matrix.smul_mulVec]

theorem directSumDetLFactor_holds : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor := fun _ _ _ _ U V h => ⟨det_sum U V h, fun Φ s _ => inverse_lFactor_directSum U V h Φ s⟩

theorem inverse_lFactor_eq_polynomial_eval (V : WD x n) (Φ : x.W) :
    ∃ P : Polynomial ℂ, P.eval 0 = 1 ∧ ∀ s, V.WeilDeligneLFactorInv Φ s = P.eval ((x.q : ℂ) ^ (-s)) := by
  let T : V.inertiaInvariantsKerMonodromy →ₗ[ℂ] V.inertiaInvariantsKerMonodromy := (V.ρ Φ).mulVecLin.restrict (mulVec_mem_monodromyInvariants V Φ)
  let b := Module.finBasis ℂ V.inertiaInvariantsKerMonodromy
  let M := LinearMap.toMatrix b b T
  refine ⟨M.charpolyRev, Matrix.eval_charpolyRev, fun s => ?_⟩
  rw [WD.WeilDeligneLFactorInv, detOn, dif_pos (L_stable V Φ s), ← LinearMap.det_toMatrix b]
  have e : (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict (L_stable V Φ s) = 1 - (x.q : ℂ) ^ (-s) • T :=
    LinearMap.ext fun a => Subtype.ext (by
      simp [T, Matrix.sub_mulVec, Matrix.smul_mulVec]
      rfl)
  rw [e, map_sub (LinearMap.toMatrix b b) (1 : Module.End ℂ V.inertiaInvariantsKerMonodromy) ((x.q : ℂ) ^ (-s) • T), map_smul, LinearMap.toMatrix_one, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext a c
  simp [M, Matrix.one_apply, apply_ite]
  ring

theorem inverseLFactorZerosCountable_holds : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable := by
  intro x n V Φ _
  obtain ⟨P, hP0, hP⟩ := inverse_lFactor_eq_polynomial_eval V Φ
  have hq1 : 1 < x.q := by
    have h0 : x.q ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 x.v.ne_bot
    have h1 : x.q ≠ 1 := mt Ideal.absNorm_eq_one_iff.1 x.v.isPrime.ne_top
    omega
  have hq : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hP' : P ≠ 0 := fun h => by simp [h] at hP0
  constructor
  · rw [show V.WeilDeligneLFactorInv Φ = fun s => P.eval ((x.q : ℂ) ^ (-s)) from funext hP]
    exact P.differentiable.comp (differentiable_neg.const_cpow (Or.inl hq))
  · have hl : Complex.log x.q ≠ 0 := by
      rw [← Complex.natCast_log, Complex.ofReal_ne_zero]
      exact (Real.log_pos (by exact_mod_cast hq1)).ne'
    refine (Set.countable_iUnion fun m : ℤ => ((Polynomial.rootSet_finite P ℂ).countable.image
      fun c => -(Complex.log c + m * (2 * Real.pi * Complex.I)) / Complex.log x.q)).mono ?_
    intro s (hs : V.WeilDeligneLFactorInv Φ s = 0)
    rw [hP] at hs
    set c := (x.q : ℂ) ^ (-s) with hc
    have hc0 : c ≠ 0 := by simp [hc, Complex.cpow_eq_zero_iff, hq]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, Complex.log x.q * -s = Complex.log c + m * (2 * Real.pi * Complex.I) := by
      rw [← Complex.exp_eq_exp_iff_exists_int, Complex.exp_log hc0, hc, Complex.cpow_def_of_ne_zero hq]
    refine Set.mem_iUnion.2 ⟨m, c, ?_, ?_⟩
    · rw [Polynomial.mem_rootSet_of_ne hP', Polynomial.coe_aeval_eq_eval]
      exact hs
    · show -(Complex.log c + m * (2 * Real.pi * Complex.I)) / Complex.log x.q = s
      rw [← hm]
      field_simp

end ArtinGaloisProofs.e_loc3
