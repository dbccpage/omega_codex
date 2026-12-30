import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.InverseRootBound
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.MonodromyKernelEigenvalues
set_option autoImplicit false
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.msd
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF}

theorem sum_equiv_tw {n k : ℕ} {d : Fin k → ℕ} {U : ∀ i, WD x (d i)} {s : Fin k → ℂ} {V : WD x n}
    (h : WD.IsSum U s V) :
    ∃ ψ : (∀ i, Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      (∀ c, V.N *ᵥ ψ c = ψ fun i => (U i).N *ᵥ c i) ∧
      ∀ w c, V.ρ w *ᵥ ψ c = ψ fun i => nrm (s i) w • ((U i).ρ w *ᵥ c i) := by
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
    simp only [hf, Matrix.mulVec_sum, Matrix.mulVec_mulVec, (hj _).2 w, Matrix.smul_mulVec, Matrix.mulVec_smul]

theorem core {n : ℕ} (U : WD x n) (θ : ℝ)
    (hE : ∃ (k : ℕ) (d : Fin k → ℕ) (V : ∀ i, WD x (d i)) (t : Fin k → ℝ), (∀ i, (V i).IsEssentiallyDiscreteParameter 0 ∧ |t i| ≤ θ) ∧
      WD.IsSum V (fun i => (t i : ℂ)) U)
    (Φ : x.W) (hΦ : deg Φ = -1) (z : ℂ) (a : Fin n → ℂ) (ha : a ≠ 0) (hN : U.N *ᵥ a = 0)
    (he : U.ρ Φ *ᵥ a = z • a) : ‖z‖ ≤ (x.q : ℝ) ^ θ := by
  obtain ⟨k, d, V, t, hV, hs⟩ := hE
  obtain ⟨ψ, hψN, hψρ⟩ := sum_equiv_tw hs
  have hac : a = ψ (ψ.symm a) := (ψ.apply_symm_apply a).symm
  generalize ψ.symm a = c at hac
  subst hac
  rw [hψN] at hN
  rw [hψρ, ← map_smul] at he
  have hN' := ψ.injective (hN.trans (map_zero ψ).symm)
  have he' := ψ.injective he
  have hc0 : c ≠ 0 := by rintro rfl; exact ha (map_zero ψ)
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra hh; exact hc0 (funext fun i => by_contra fun h => hh ⟨i, h⟩)
  have hNi : (V i).N *ᵥ c i = 0 := congrFun hN' i
  have hei : nrm (t i : ℂ) Φ • ((V i).ρ Φ *ᵥ c i) = z • c i := congrFun he' i
  have hne := ArtinGaloisProofs.SmallParameterLocalFactorBounds.nrm_ne (x := x) ((t i : ℂ)) Φ
  have hei' : (V i).ρ Φ *ᵥ c i = (z / nrm (t i : ℂ) Φ) • c i := by
    rw [div_eq_inv_mul, mul_smul, ← hei, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hb := (ArtinGaloisProofs.SmallParameterLocalFactorBounds.frobenius_eigenvalue_bounds_on_ker (hV i).1 Φ hΦ _ (c i) hi).1 hNi hei'
  rw [norm_div, div_le_one (norm_pos_iff.2 hne), ArtinGaloisProofs.SmallParameterLocalFactorBounds.norm_nrm, hΦ] at hb
  refine hb.trans (Real.rpow_le_rpow_of_exponent_le (ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt x).le ?_)
  have h1 := (hV i).2
  simp only [Complex.ofReal_re]
  push_cast
  linarith [neg_abs_le (t i)]

theorem mat_eig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} (hz : z ∈ M.charpoly.roots) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  have hev : Module.End.HasEigenvalue (Matrix.toLin' M) z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact (Polynomial.mem_roots'.1 hz).2
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  exact ⟨v, hv.2, by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul⟩

theorem root_bound {n m : ℕ} (h : n = m) (V : WD x n) (U : WD x m) (hI : (h ▸ V : WD x m).Iso U) (θ : ℝ)
    (hE : ∃ (k : ℕ) (d : Fin k → ℕ) (W : ∀ i, WD x (d i)) (t : Fin k → ℝ), (∀ i, (W i).IsEssentiallyDiscreteParameter 0 ∧ |t i| ≤ θ) ∧
      WD.IsSum W (fun i => (t i : ℂ)) U)
    (Φ : x.W) (hΦ : deg Φ = -1) (hst : ∀ y ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin y ∈ V.inertiaInvariantsKerMonodromy)
    (z : ℂ) (hz : z ∈ (LinearMap.charpoly ((V.ρ Φ).mulVecLin.restrict hst)).roots) : ‖z‖ ≤ (x.q : ℝ) ^ θ := by
  subst h
  obtain ⟨X, hXN, hXρ⟩ := hI
  have hev : Module.End.HasEigenvalue ((V.ρ Φ).mulVecLin.restrict hst) z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]; exact (Polynomial.mem_roots'.1 hz).2
  obtain ⟨y, hy⟩ := hev.exists_hasEigenvector
  have hy0 : (y : Fin n → ℂ) ≠ 0 := fun h0 => hy.2 (Subtype.ext h0)
  have hyN : V.N *ᵥ (y : Fin n → ℂ) = 0 := (Submodule.mem_inf.1 y.2).2
  have hyρ : V.ρ Φ *ᵥ (y : Fin n → ℂ) = z • (y : Fin n → ℂ) := congrArg Subtype.val hy.apply_eq_smul
  refine core U θ hE Φ hΦ z (X.val *ᵥ (y : Fin n → ℂ)) ?_ ?_ ?_
  · intro h0
    apply hy0
    have h2 := congrArg (fun v => (X⁻¹ : GL (Fin n) ℂ).val *ᵥ v) h0
    simpa [Matrix.mulVec_mulVec] using h2
  · rw [Matrix.mulVec_mulVec, hXN, ← Matrix.mulVec_mulVec, hyN, Matrix.mulVec_zero]
  · rw [Matrix.mulVec_mulVec, hXρ, ← Matrix.mulVec_mulVec, hyρ, Matrix.mulVec_smul]

end ArtinGaloisProofs.msd
