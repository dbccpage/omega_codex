import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExactPoleOrder.DistinctRootProducts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped TensorProduct Matrix
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L PadicHodge
open ArtinAllFieldsProofs.CrystallinePath
namespace ArtinAllFieldsProofs.ExactPoleOrder.LineB
variable {p : ℕ} [Fact p.Prime]

section Alg
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem map_mulVec' (σ : R →+* R) (M : Matrix ι ι R) (v : ι → R) : σ ∘ (M *ᵥ v) = M.map σ *ᵥ (σ ∘ v) :=
  funext fun i => RingHom.map_mulVec σ M v i

theorem inv_lemma (σ : R →+* R) (Cm Ci Vm : Matrix ι ι R) (e η ηi : R) (v : ι → R)
    (hCi : Ci * Cm = 1) (hCm : Cm * Ci = 1) (hW : Vm * Cm.map σ = Cm) (hη : η * σ e = e) (hηi : ηi * η = 1)
    (hv : ηi • (Vm *ᵥ (σ ∘ v)) = v) :
    σ ∘ (e • (Ci *ᵥ v)) = e • (Ci *ᵥ v) := by
  have h1 : Cm.map σ * Ci.map σ = 1 := by
    rw [← Matrix.map_mul, hCm, Matrix.map_one _ (map_zero σ) (map_one σ)]
  have h2 : Ci.map σ = Ci * Vm := by
    calc Ci.map σ = Ci * Cm * Ci.map σ := by rw [hCi, Matrix.one_mul]
      _ = Ci * (Vm * Cm.map σ) * Ci.map σ := by rw [hW]
      _ = Ci * Vm * (Cm.map σ * Ci.map σ) := by simp only [Matrix.mul_assoc]
      _ = Ci * Vm := by rw [h1, Matrix.mul_one]
  have h3 : Vm *ᵥ (σ ∘ v) = η • v := by
    have := congrArg (η • ·) hv
    simp only [smul_smul, mul_comm η ηi, hηi, one_smul] at this
    exact this
  have h4 : σ ∘ (e • (Ci *ᵥ v)) = σ e • (Ci.map σ *ᵥ (σ ∘ v)) := by
    funext i
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [RingHom.map_mulVec]
  rw [h4, h2, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_smul, smul_smul, mul_comm (σ e), hη]

theorem phi_lemma (Φ : R →+* R) (Cm Ci : Matrix ι ι R) (d : ι → R) (e e' γ : R) (v : ι → R)
    (hCi : Ci * Cm = 1) (hCm : Cm * Ci = 1) (he : e * e' = 1) (hΦe : Φ e' * γ = e')
    (hv : Φ ∘ v = v) (hc : Φ ∘ (e • (Ci *ᵥ v)) = e • (Ci *ᵥ v))
    (hF : Cm.map Φ = Cm * Matrix.diagonal d) (s : ι) :
    γ * (e • (Ci *ᵥ v)) s = d s * (e • (Ci *ᵥ v)) s := by
  set c := e • (Ci *ᵥ v) with hcdef
  clear_value c
  have hvc : v = e' • (Cm *ᵥ c) := by
    rw [hcdef, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCm, Matrix.one_mulVec, smul_smul, mul_comm, he, one_smul]
  have hv2 : γ • v = e' • (Cm *ᵥ (d * c)) := by
    have : Φ ∘ v = Φ e' • (Cm.map Φ *ᵥ (Φ ∘ c)) := by
      conv_lhs => rw [hvc]
      funext i
      simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [RingHom.map_mulVec]
    have hd : Matrix.diagonal d *ᵥ c = d * c := funext fun i => Matrix.mulVec_diagonal d c i
    rw [hv, hc, hF, ← Matrix.mulVec_mulVec, hd] at this
    rw [this, smul_smul, mul_comm γ, hΦe]
  have hv3 : γ • v = e' • (Cm *ᵥ (γ • c)) := by
    calc γ • v = γ • (e' • (Cm *ᵥ c)) := by rw [← hvc]
      _ = e' • (Cm *ᵥ (γ • c)) := by rw [Matrix.mulVec_smul, smul_smul, smul_smul, mul_comm γ e']
  have key : Cm *ᵥ (d * c) = Cm *ᵥ (γ • c) := by
    have h := hv2.symm.trans hv3
    have := congrArg (e • ·) h
    simpa only [smul_smul, he, one_smul] using this
  have := congrArg (Ci *ᵥ ·) key
  simp only [Matrix.mulVec_mulVec, hCi, Matrix.one_mulVec] at this
  have := congrFun this s
  simpa [Pi.mul_apply, smul_eq_mul] using this.symm

end Alg

theorem incl_inj : Function.Injective (coeffTensorMap (Qp p) (ArtinSoluble.P.Cris.incl p)) := by
  have := (ArtinSoluble.P.Cris.regular (⊥ : PadicCoeffField p)).dom
  have : FaithfulSMul ℤ_[p] (Qp p) := .trans _ ℚ_[p] _
  intro x y h
  exact Module.Flat.lTensor_preserves_injective_linearMap (ArtinSoluble.P.Cris.incl p).toLinearMap
    ArtinSoluble.P.Cris.incl_injective h

theorem lift {x : ArtinSoluble.P.BdRScalarExtension p} (hx : x ∈ ArtinSoluble.P.DeRhamPeriods₂.ee p) :
    ∃ y : EichlerShimuraIwahori.BQ p, coeffTensorMap (Qp p) (φB (p := p)) y = y ∧ coeffTensorMap (Qp p) (ArtinSoluble.P.Cris.incl p) y = x := by
  obtain ⟨n, a, b, hb, rfl⟩ := ArtinSoluble.P.DeRhamPeriods₂.mem_spn_iff_exists_sum_tmul.1 hx
  choose c hc using fun i => ArtinSoluble.P.Cris.mem_bcrisFrobeniusInvariants_iff.1 (hb i)
  refine ⟨∑ i, a i ⊗ₜ c i, ?_, ?_⟩
  · simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show Algebra.TensorProduct.map _ _ _ = _
    rw [Algebra.TensorProduct.map_tmul, (hc i).1]; rfl
  · simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show Algebra.TensorProduct.map _ _ _ = _
    rw [Algebra.TensorProduct.map_tmul, (hc i).2]; rfl

theorem inclusion_cris_galois_equivariant (g : Γ p) (y : EichlerShimuraIwahori.BQ p) :
    coeffTensorMap (Qp p) (ArtinSoluble.P.Cris.incl p) (algClosureTensorMap (σB g) y) = ArtinSoluble.P.DeRhamPeriods₂.ga g (coeffTensorMap (Qp p) (ArtinSoluble.P.Cris.incl p) y) :=
  ArtinSoluble.P.Cris.cmap_tmap_comm (ArtinSoluble.P.Cris.incl_σ g) y

theorem incl_alg (a : Qp p) :
    coeffTensorMap (Qp p) (ArtinSoluble.P.Cris.incl p) (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) a) = algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) a :=
  (coeffTensorMap (Qp p) (ArtinSoluble.P.Cris.incl p)).commutes a

end ArtinAllFieldsProofs.ExactPoleOrder.LineB
