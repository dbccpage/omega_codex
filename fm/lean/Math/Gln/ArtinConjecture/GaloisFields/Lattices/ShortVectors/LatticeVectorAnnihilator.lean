import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.CapLabels
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortRegion.Hadamard
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.HadamardShortVectorsDependent
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinGaloisProofs.ScaleFreeHadamard

theorem norm_det_lt_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.PosSemidef)
    (ht : A.trace.re < N) : ‖A.det‖ < 1 := by
  set ev := hA.isHermitian.eigenvalues with hev
  have h0 : ∀ i, 0 ≤ ev i := fun i => hA.eigenvalues_nonneg i
  have hs : ∑ i, ev i < N := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa using ht
  rw [hA.isHermitian.det_eq_prod_eigenvalues, norm_prod]
  have hn : ∀ i, ‖(ev i : ℂ)‖ = ev i := fun i => by simp [abs_of_nonneg (h0 i)]
  refine Eq.trans_lt (Finset.prod_congr rfl fun i _ => hn i) ?_
  calc ∏ i, ev i ≤ ∏ i, Real.exp (ev i - 1) :=
        Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => by linarith [Real.add_one_le_exp (ev i - 1)]
    _ = Real.exp (∑ i, (ev i - 1)) := (Real.exp_sum _ _).symm
    _ < 1 := Real.exp_lt_one_iff.2 (by simpa [Finset.sum_sub_distrib] using hs)

theorem place_step1 {N : ℕ} (hN : 0 < N) (H X : Matrix (Fin N) (Fin N) ℂ) (hH : H.PosDef)
    (hd : ∀ i, (star (fun a => X a i) ⬝ᵥ (H⁻¹ *ᵥ fun a => X a i)).re < 1) :
    ‖X.det‖ ^ 2 < ‖H.det‖ := by
  have hA := hH.inv.posSemidef.conjTranspose_mul_mul_same X
  have ht : (Xᴴ * H⁻¹ * X).trace.re < N := by
    have e : ∀ i, (Xᴴ * H⁻¹ * X) i i = star (fun a => X a i) ⬝ᵥ (H⁻¹ *ᵥ fun a => X a i) := by
      intro i
      rw [Matrix.mul_assoc]
      rfl
    simp only [Matrix.trace, Matrix.diag, e, Complex.re_sum]
    calc _ < ∑ _i : Fin N, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i _ => hd i)
      _ = N := by simp
  have h := norm_det_lt_one _ hA ht
  have hp : (0 : ℝ) < ‖H.det‖ := norm_pos_iff.2 hH.det_pos.ne'
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_nonsing_inv,
    norm_mul, norm_mul, norm_star, Ring.inverse_eq_inv', norm_inv] at h
  field_simp at h
  linarith

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem hadamard_det_eq_zero_of_scaleFreeLength_lt_one {z : X.Z} (hz : z.1 ∈ X.cone) (v : Fin N → Fin N → K) (hl : ∀ i, Setup.InLat z.2.out (v i))
    (hn : ∀ i, X.scaleFreeLength z (v i) < 1) : (Matrix.of fun r i => v i r).det = 0 := by
  by_contra h0
  have := phi_nonempty X
  set D := (Matrix.of fun r i => v i r).det with hD
  set d := Fintype.card X.Φ with hd
  have hd0 : 0 < d := Fintype.card_pos
  have hpos : ∀ σ : X.Φ, (hm (z.1 σ)).PosDef := fun σ => hz σ
  have hdet : ∀ σ : X.Φ, 0 < (hm (z.1 σ)).det.re ∧ ‖(hm (z.1 σ)).det‖ = (hm (z.1 σ)).det.re := fun σ => by
    obtain ⟨h1, h2⟩ := Complex.lt_def.1 (hpos σ).det_pos
    refine ⟨by simpa using h1, ?_⟩
    rw [← Complex.abs_re_eq_norm.2 (by simpa using h2.symm), abs_of_pos (by simpa using h1)]
  have hdete : 0 < X.detProduct₂ z.1 := Finset.prod_pos fun σ _ => (hdet σ).1
  have hA : 0 < Setup.adet z.2.out := ArtinGaloisProofs.z6quo.adelicDet_pos₃ _
  have hmp : 0 < X.m z := mul_pos hdete hA
  set r := X.m z ^ ((1 : ℝ) / (N * d)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hmp _
  have hrp : r ^ (N * d) = X.m z := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hmp.le, Nat.cast_mul, one_div_mul_cancel, Real.rpow_one]
    exact mul_ne_zero (Nat.cast_ne_zero.2 X.pos.ne') (Nat.cast_ne_zero.2 hd0.ne')
  have key : ∀ σ : X.Φ, ‖σ.1 D‖ ^ 2 * r ^ N < (hm (z.1 σ)).det.re := by
    intro σ
    have hc : (0 : ℂ) < ((r⁻¹ : ℝ) : ℂ) := by exact_mod_cast inv_pos.2 hr0
    have hinv : (((r⁻¹ : ℝ) : ℂ) • hm (z.1 σ))⁻¹ = (r : ℂ) • (hm (z.1 σ))⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one,
        one_smul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hpos σ).isUnit)]
    have hp := place_step1 X.pos (((r⁻¹ : ℝ) : ℂ) • hm (z.1 σ)) (σ.1.mapMatrix (Matrix.of fun r i => v i r))
      ((hpos σ).smul hc) fun i => by
        rw [hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        refine lt_of_le_of_lt ?_ (hn i)
        rw [mul_comm, Setup.scaleFreeLength, ← hd, ← hr]
        refine mul_le_mul_of_nonneg_right ?_ hr0.le
        exact Finset.single_le_sum (f := fun τ : X.Φ =>
            (star (fun a => τ.1 (v i a)) ⬝ᵥ ((hm (z.1 τ))⁻¹ *ᵥ fun a => τ.1 (v i a))).re)
          (fun τ _ => ((Complex.le_def.1 ((hpos τ).inv.posSemidef.dotProduct_mulVec_nonneg _)).1))
          (Finset.mem_univ σ)
    rw [← RingHom.map_det, ← hD, det_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr0), Fintype.card_fin, (hdet σ).2, inv_pow] at hp
    rwa [← div_eq_inv_mul, lt_div_iff₀ (pow_pos hr0 N)] at hp
  have hlt : ∏ σ : X.Φ, ‖σ.1 D‖ ^ 2 * r ^ N < X.detProduct₂ z.1 :=
    Finset.prod_lt_prod_of_nonempty₀
      (fun σ _ => mul_pos (pow_pos (norm_pos_iff.2 (by simpa using h0)) 2) (pow_pos hr0 N))
      (fun σ _ => key σ) Finset.univ_nonempty
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hd, ← pow_mul, hrp, ArtinGaloisProofs.z6quo.prod_Phi] at hlt
  have h1 := one_le_adet_mul_abs_norm_det v hl h0
  rw [← hD] at h1
  have : X.m z = X.detProduct₂ z.1 * Setup.adet z.2.out := rfl
  rw [this] at hlt
  nlinarith [mul_le_mul_of_nonneg_left h1 hdete.le]

theorem exists_kill {z : X.Z} (hz : z.1 ∈ X.cone) {d : ℕ} (v : Fin d → Fin N → K)
    (hl : ∀ i, Setup.InLat z.2.out (v i)) (hn : ∀ i, X.scaleFreeLength z (v i) < 1) :
    ∃ x : Fin N → K, x ≠ 0 ∧ ∀ i, x ⬝ᵥ v i = 0 := by
  have hne : Submodule.span K (Set.range v) ≠ ⊤ := by
    intro htop
    obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent K (Set.range v)
    rw [htop] at hspan
    let B : Module.Basis b K (Fin N → K) := Module.Basis.mk hli (by simp [hspan])
    let e : Fin N ≃ b := (Pi.basisFun K (Fin N)).indexEquiv B
    have hli' : LinearIndependent K fun k : Fin N => ((e k : b) : Fin N → K) := hli.comp e e.injective
    choose f hf using fun k : Fin N => hbs (e k).2
    have hu : IsUnit (Matrix.of fun r k => v (f k) r) := by
      refine Matrix.linearIndependent_cols_iff_isUnit.1 ?_
      show LinearIndependent K fun k => v (f k)
      simpa only [hf] using hli'
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
      (hadamard_det_eq_zero_of_scaleFreeLength_lt_one X hz _ (fun k => hl (f k)) fun k => hn (f k))
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
  have hrep : ∀ u : Fin N → K, φ u = (fun j => φ (Pi.single j 1)) ⬝ᵥ u := fun u => by
    conv_lhs => rw [pi_eq_sum_univ' u]
    simp [map_sum, dotProduct, mul_comm]
  refine ⟨fun j => φ (Pi.single j 1), fun h => hφ0 (LinearMap.ext fun u => ?_), fun i => ?_⟩
  · rw [hrep, h]; simp
  · rw [← hrep, ← Submodule.mem_bot K, ← hφ]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)

end ArtinGaloisProofs.HadamardShortVectorsDependent

theorem ArtinGalois.LabelledCapChange.hadamardShortLatticeVectorsSubspace_holds : ArtinGalois.LabelledCapChange.HadamardShortLatticeVectorsSubspace := by
  unfold ArtinGalois.LabelledCapChange.HadamardShortLatticeVectorsSubspace
  intro K _ _ N X z d v _ hz hl hn
  exact ArtinGaloisProofs.HadamardShortVectorsDependent.exists_kill X hz v hl hn
