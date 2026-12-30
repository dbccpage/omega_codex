import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.RankLemmas
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.RelativeBounds

open Matrix Fintype
open scoped Kronecker

noncomputable section
namespace MumfordTateTateForms.N
variable {ι Q P I L : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q] [Fintype P] [Fintype I] [Field L]

theorem gauss_dense (σ : P → L →+* ℂ) (g : GaussianInt →+* L) (hg : ∀ p x, σ p (g x) = GaussianInt.toComplex x) (z : ℂ) (ε : ℝ)
    (h : 0 < ε) : ∃ x : L, ∀ p, ‖σ p x - z‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNe : (2 : ℝ) < N * ε := (div_lt_iff₀ h).1 hN
  refine ⟨g ⟨⌊(N : ℝ) * z.re⌋, ⌊(N : ℝ) * z.im⌋⟩ / (N : L), fun p => ?_⟩
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  rw [map_div₀, hg, map_natCast, GaussianInt.toComplex_def']
  set w : ℂ := ((⌊(N : ℝ) * z.re⌋ : ℤ) : ℂ) + ((⌊(N : ℝ) * z.im⌋ : ℤ) : ℂ) * Complex.I with hw
  have hre : (w - N * z).re = (⌊(N : ℝ) * z.re⌋ : ℝ) - N * z.re := by simp [hw]
  have him : (w - N * z).im = (⌊(N : ℝ) * z.im⌋ : ℝ) - N * z.im := by simp [hw]
  have a1 : |(⌊(N : ℝ) * z.re⌋ : ℝ) - N * z.re| < 1 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]
    linarith [Int.lt_floor_add_one ((N : ℝ) * z.re)]
  have a2 : |(⌊(N : ℝ) * z.im⌋ : ℝ) - N * z.im| < 1 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]
    linarith [Int.lt_floor_add_one ((N : ℝ) * z.im)]
  have h1 : ‖w - N * z‖ < 2 := by
    have := Complex.norm_le_abs_re_add_abs_im (w - N * z)
    rw [hre, him] at this
    linarith
  have h2 : w / N - z = (w - N * z) / N := by field_simp
  rw [h2, norm_div, Complex.norm_natCast, div_lt_iff₀ hN0]
  linarith

theorem exists_isUnit_add_rank_le {k : Type} [Field k] (A : Matrix ι ι k) : ∃ B : Matrix ι ι k, IsUnit (A + B) ∧ B.rank + A.rank ≤ card ι := by
  classical
  obtain ⟨C, hC⟩ := (LinearMap.range A.mulVecLin).exists_isCompl
  obtain ⟨K', hK'⟩ := (LinearMap.ker A.mulVecLin).exists_isCompl
  have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hc := Submodule.finrank_add_eq_of_isCompl hC
  have hdim : Module.finrank k (LinearMap.ker A.mulVecLin) = Module.finrank k C := by omega
  let e : LinearMap.ker A.mulVecLin ≃ₗ[k] C := LinearEquiv.ofFinrankEq _ _ hdim
  let g0 : (ι → k) →ₗ[k] C := LinearMap.ofIsCompl hK' e.toLinearMap 0
  let g : (ι → k) →ₗ[k] (ι → k) := C.subtype ∘ₗ g0
  have hg : ∀ u : LinearMap.ker A.mulVecLin, g u = (e u : ι → k) := fun u =>
    congrArg Subtype.val (LinearMap.ofIsCompl_apply_left hK' u)
  have hBl : (LinearMap.toMatrix' g).mulVecLin = g := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hBv : ∀ u, LinearMap.toMatrix' g *ᵥ u = g u := fun u => by
    rw [← Matrix.mulVecLin_apply, hBl]
  refine ⟨LinearMap.toMatrix' g, ?_, ?_⟩
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    have key : ∀ u, (A + LinearMap.toMatrix' g) *ᵥ u = 0 → u = 0 := by
      intro u hu
      rw [Matrix.add_mulVec, hBv] at hu
      have h1 : A *ᵥ u ∈ LinearMap.range A.mulVecLin := ⟨u, rfl⟩
      have h2 : A *ᵥ u ∈ C := by
        rw [eq_neg_of_add_eq_zero_left hu]
        exact C.neg_mem (g0 u).2
      have h3 : A *ᵥ u = 0 := (Submodule.disjoint_def.1 hC.disjoint) _ h1 h2
      have hker : u ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.2 h3
      have h4 : g u = 0 := by rw [h3, zero_add] at hu; exact hu
      rw [hg ⟨u, hker⟩] at h4
      have h5 : e ⟨u, hker⟩ = 0 := Subtype.ext h4
      exact congrArg Subtype.val (e.map_eq_zero_iff.1 h5)
    intro v w hvw
    exact sub_eq_zero.1 (key (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self]))
  · have hB : (LinearMap.toMatrix' g).rank ≤ Module.finrank k C := by
      rw [Matrix.rank, hBl]
      exact Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; exact (g0 v).2)
    have hA : A.rank = Module.finrank k (LinearMap.range A.mulVecLin) := rfl
    rw [Module.finrank_fintype_fun_eq_card] at hc
    omega

def TensorOneConjugation (X : Matrix (ι × Q) (ι × Q) ℂ) (M : Matrix ι ι ℂ) : Matrix (ι × Q) (ι × Q) ℂ :=
  (M ⊗ₖ (1 : Matrix Q Q ℂ)) * X * (M ⊗ₖ (1 : Matrix Q Q ℂ))⁻¹

theorem isUnit_kronecker_one {k : Type} [Field k] {M : Matrix ι ι k} (hM : IsUnit M) :
    IsUnit (M ⊗ₖ (1 : Matrix Q Q k)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hM).pow _

theorem kronecker_one_map_ringHom {k k' : Type} [Field k] [Field k'] (f : k →+* k') (M : Matrix ι ι k) :
    (M ⊗ₖ (1 : Matrix Q Q k)).map f = M.map f ⊗ₖ (1 : Matrix Q Q k') := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases hbd : b = d <;> simp [Matrix.one_apply, hbd]

theorem matrix_inv_map_ringHom {k k' n : Type} [Field k] [Field k'] [Fintype n] [DecidableEq n] (f : k →+* k')
    (M : Matrix n n k) (hM : IsUnit M) : (M⁻¹).map f = (M.map f)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).1 hM),
    Matrix.map_one f f.map_zero f.map_one]

theorem continuousAt_tensorOneConjugation (X : Matrix (ι × Q) (ι × Q) ℂ) (A : Matrix ι ι ℂ) (hA : IsUnit A) :
    ContinuousAt (TensorOneConjugation X) A := by
  have hK : Continuous (fun M : Matrix ι ι ℂ => M ⊗ₖ (1 : Matrix Q Q ℂ)) :=
    continuous_matrix fun x y => (continuous_id.matrix_elem x.1 y.1).mul continuous_const
  have hdet : (A ⊗ₖ (1 : Matrix Q Q ℂ)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_kronecker_one hA)).ne_zero
  have hinv : ContinuousAt Inv.inv (A ⊗ₖ (1 : Matrix Q Q ℂ)) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  have hI : ContinuousAt (fun M : Matrix ι ι ℂ => (M ⊗ₖ (1 : Matrix Q Q ℂ))⁻¹) A :=
    hinv.comp (f := fun M : Matrix ι ι ℂ => M ⊗ₖ (1 : Matrix Q Q ℂ)) hK.continuousAt
  exact (hK.continuousAt.mul continuousAt_const).mul hI

theorem upper_bound_conj_sub_of_relBound {κ : Type} [Fintype κ] [DecidableEq κ] {E h : ℝ} (Φ1 Z X Pi' : Matrix κ κ ℂ)
    (hA : IsUnit (Φ1 + Z)) (hR : Rel E h (Φ1 * X - Pi' * Φ1) Φ1) :
    Up (E + 3 * Z.rank) (h + 2) ((Φ1 + Z) * X * (Φ1 + Z)⁻¹ - Pi') := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have h0 : Rel Z.rank 1 Φ1 (Φ1 + Z) := by
    have := Rel.add (Rel.refl (Φ1 + Z)) (Rel.of_rank (-Z) (Φ1 + Z) 0)
    rwa [add_neg_cancel_right, rk_neg, zero_add, zero_add] at this
  have h2 := Rel.add (Rel.trans hR h0) (Rel.of_rank (Z * X - Pi' * Z) (Φ1 + Z) (h + 1))
  have hr : ((Z * X - Pi' * Z).rank : ℝ) ≤ 2 * Z.rank := by
    have a := rk_add (Z * X) (-(Pi' * Z))
    rw [rk_neg, ← sub_eq_add_neg] at a
    have b := Matrix.rank_mul_le_left Z X
    have c := Matrix.rank_mul_le_right Pi' Z
    have : (Z * X - Pi' * Z).rank ≤ 2 * Z.rank := by omega
    exact_mod_cast this
  have h3 := Rel.mul h2 (Φ1 + Z)⁻¹
  have e1 : (Φ1 * X - Pi' * Φ1 + (Z * X - Pi' * Z)) * (Φ1 + Z)⁻¹ = (Φ1 + Z) * X * (Φ1 + Z)⁻¹ - Pi' := by
    have : Φ1 * X - Pi' * Φ1 + (Z * X - Pi' * Z) = (Φ1 + Z) * X - Pi' * (Φ1 + Z) := by noncomm_ring
    rw [this, sub_mul, mul_assoc Pi', Matrix.mul_nonsing_inv _ hdet, mul_one]
  rw [e1, Matrix.mul_nonsing_inv _ hdet] at h3
  exact Rel.mono h3 (by linarith) (by linarith)

theorem approx (σ : P → L →+* ℂ) (hd : ∀ (z : ℂ) (ε : ℝ), 0 < ε → ∃ x : L, ∀ p, ‖σ p x - z‖ < ε) (Φ : Matrix ι ι ℂ)
    (θ : I → Matrix (ι × Q) (ι × Q) L) (Pi : I → Matrix (ι × Q) (ι × Q) ℂ) (E h : ℝ) :
    ∃ Φ' : Matrix ι ι L, IsUnit Φ' ∧ ∀ i, ∃ θ' : Matrix (ι × Q) (ι × Q) L,
      θ' * (Φ' ⊗ₖ (1 : Matrix Q Q L)) = (Φ' ⊗ₖ (1 : Matrix Q Q L)) * θ i ∧ ∀ p,
      Rel E h ((Φ ⊗ₖ (1 : Matrix Q Q ℂ)) * (θ i).map (σ p) - Pi i * (Φ ⊗ₖ (1 : Matrix Q Q ℂ))) (Φ ⊗ₖ (1 : Matrix Q Q ℂ)) →
      Up (E + 3 * ((card ι : ℝ) - Φ.rank) * card Q) (h + 5) (Pi i - θ'.map (σ p)) := by
  classical
  rcases isEmpty_or_nonempty P with hP | ⟨⟨p0⟩⟩
  · refine ⟨1, isUnit_one, fun i => ⟨θ i, ?_, fun p => isEmptyElim p⟩⟩
    rw [Matrix.one_kronecker_one, mul_one, one_mul]
  obtain ⟨pad, hpu, hpr⟩ := exists_isUnit_add_rank_le Φ
  have hAdelicDetProperties : (Φ + pad).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hpu).ne_zero
  choose f hf using hd
  obtain ⟨S, hSd⟩ : ∃ S : ℕ → Matrix ι ι L, ∀ n a b,
      S n a b = f ((Φ + pad) a b) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat :=
    ⟨fun n => Matrix.of fun a b => f ((Φ + pad) a b) (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat,
      fun _ _ _ => rfl⟩
  have hS : ∀ p, Filter.Tendsto (fun n => (S n).map (σ p)) Filter.atTop (nhds (Φ + pad)) := by
    intro p
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [Matrix.map_apply, hSd]
    exact (hf _ _ _ p).le
  have hev : ∀ᶠ n in Filter.atTop, ((S n).map (σ p0)).det ≠ 0 ∧ ∀ i p x y,
      ‖TensorOneConjugation ((θ i).map (σ p)) ((S n).map (σ p)) x y - TensorOneConjugation ((θ i).map (σ p)) (Φ + pad) x y‖ <
        Real.exp (h + 2 - 2 * Real.log (card (ι × Q))) := by
    refine Filter.Eventually.and ?_ ?_
    · exact (((continuous_id.matrix_det).tendsto _).comp (hS p0)).eventually_ne hAdelicDetProperties
    · refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun p =>
        Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun y => ?_
      have t1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1
        ((continuousAt_tensorOneConjugation ((θ i).map (σ p)) (Φ + pad) hpu).tendsto.comp (hS p)) x) y
      exact (tendsto_iff_norm_sub_tendsto_zero.1 t1).eventually_lt_const (Real.exp_pos _)
  obtain ⟨n, hn0, hn⟩ := hev.exists
  have hSu : IsUnit (S n) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    apply hn0
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have hBu : IsUnit (S n ⊗ₖ (1 : Matrix Q Q L)) := isUnit_kronecker_one hSu
  refine ⟨S n, hSu, fun i => ⟨(S n ⊗ₖ (1 : Matrix Q Q L)) * θ i * (S n ⊗ₖ (1 : Matrix Q Q L))⁻¹, ?_, fun p hR => ?_⟩⟩
  · rw [mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hBu), mul_one]
  have hY : ((S n ⊗ₖ (1 : Matrix Q Q L)) * θ i * (S n ⊗ₖ (1 : Matrix Q Q L))⁻¹).map (σ p) =
      TensorOneConjugation ((θ i).map (σ p)) ((S n).map (σ p)) := by
    rw [Matrix.map_mul, Matrix.map_mul, matrix_inv_map_ringHom _ _ hBu, kronecker_one_map_ringHom]
    rfl
  rw [hY]
  have hAu : IsUnit (Φ ⊗ₖ (1 : Matrix Q Q ℂ) + pad ⊗ₖ (1 : Matrix Q Q ℂ)) := by
    rw [← Matrix.add_kronecker]; exact isUnit_kronecker_one hpu
  have hD := upper_bound_conj_sub_of_relBound _ _ _ _ hAu hR
  rw [← Matrix.add_kronecker] at hD
  have hW : Up 0 (h + 2) (TensorOneConjugation ((θ i).map (σ p)) ((S n).map (σ p)) - TensorOneConjugation ((θ i).map (σ p)) (Φ + pad)) := by
    rcases isEmpty_or_nonempty (ι × Q) with hE | hE
    · have hr := Matrix.rank_le_card_width
        (TensorOneConjugation ((θ i).map (σ p)) ((S n).map (σ p)) - TensorOneConjugation ((θ i).map (σ p)) (Φ + pad))
      rw [Fintype.card_eq_zero, Nat.le_zero] at hr
      refine Rel.mono (Rel.of_rank _ _ (h + 2)) (by rw [hr]; simp) le_rfl
    · have hι : Nonempty ι := ⟨hE.some.1⟩
      have hQ : Nonempty Q := ⟨hE.some.2⟩
      refine Rel.mono (up_of_entries fun x y => (hn i p x y).le) le_rfl (le_of_eq ?_)
      ring
  have hZ : (((pad ⊗ₖ (1 : Matrix Q Q ℂ)).rank : ℕ) : ℝ) ≤ ((card ι : ℝ) - Φ.rank) * card Q := by
    rw [rk_kron, Matrix.rank_one]
    push_cast
    have h6 : (pad.rank : ℝ) + Φ.rank ≤ card ι := by exact_mod_cast hpr
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have h5 := Rel.neg (Rel.add hD hW)
  have e2 : -(((Φ + pad) ⊗ₖ (1 : Matrix Q Q ℂ)) * (θ i).map (σ p) * ((Φ + pad) ⊗ₖ (1 : Matrix Q Q ℂ))⁻¹ - Pi i +
      (TensorOneConjugation ((θ i).map (σ p)) ((S n).map (σ p)) - TensorOneConjugation ((θ i).map (σ p)) (Φ + pad))) =
      Pi i - TensorOneConjugation ((θ i).map (σ p)) ((S n).map (σ p)) := by
    unfold TensorOneConjugation; abel
  rw [e2] at h5
  exact Rel.mono h5 (by nlinarith) (by linarith)

end MumfordTateTateForms.N
