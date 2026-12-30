import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
open Matrix
namespace ArtinSoluble.L.Op.ThetaComparison
set_option linter.unusedSectionVars false
open Loc
open Highest
variable {N : ℕ} (𝒱 : Weight N)

section
variable {S : Type} [CommRing S]

theorem dvd_minor {A Y : Matrix (Fin N) (Fin N) S} {δ : S} (h : A * Y = δ • 1) (k : Fin N) : ∏ _i ∈ Finset.Iic k, δ ∣ A.det * minor k Y := by
  let Z : Matrix (Fin N) (Fin N) S := .of fun i j => if j ∈ Finset.Iic k then Y i j else (1 : Matrix _ _ S) i j
  have : minor k Y = Z.det := by
    rw [twoBlockTriangular_det' Z (· ∈ Finset.Iic k) fun i hi j hj => (if_neg hj).trans (one_apply_ne (by grind)),
      show Z.toSquareBlockProp (· ∉ Finset.Iic k) = 1 from Matrix.ext fun i j => (if_neg j.2).trans (by simp [one_apply, Subtype.ext_iff]),
      det_one, mul_one, minor]
    congr! 1
    exact Matrix.ext fun i j => (if_pos j.2).symm
  refine ⟨det (.of fun i j => if j ∈ Finset.Iic k then (1 : Matrix _ _ S) i j else A i j), ?_⟩
  rw [this, ← det_mul, ← Fintype.prod_ite_mem, ← det_mul_row]
  congr 1; ext i j
  rw [mul_apply]
  by_cases l : j ≤ k <;> simp [Z, l, ← mul_apply, h]

theorem dvd_top {A Y : Matrix (Fin N) (Fin N) S} {δ : S} (h : A * Y = δ • 1) (d : A.det ∣ δ) :
    δ ^ ∑ i, 𝒱.hw i ∣ δ ^ (∑ i, diffs 𝒱 i) * Highest.top (diffs 𝒱) Y := by
  have t := blockTriangular_diagonal (b := id) fun _ : Fin N => δ
  have := top_upper (diffs 𝒱) t
  simp only [sum_diffs, diagonal_apply_eq, Finset.prod_pow_eq_pow_sum, Highest.top, minor_upper _ t] at this
  rw [← this, ← Finset.prod_pow_eq_pow_sum, Highest.top, ← Finset.prod_mul_distrib]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun k _ => mul_pow δ _ _ ▸ pow_dvd_pow_of_dvd ((dvd_minor h k).trans (mul_dvd_mul_right d _)) _

variable [Algebra ℂ S]

theorem dvd_of_ρ {δ : S} (a : 𝒱.d → 𝒱.d → S) (h : ∀ g : GL (Fin N) S, δ ∣ ∑ u, ∑ v, 𝒱.ρ g.1 u v * a u v) (u v) : δ ∣ a u v := by
  simp only [← Ideal.mem_span_singleton] at h ⊢
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ((Ideal.span {δ}).restrictScalars ℂ) _).1 fun f hf =>
    congrFun₂ (indep_ρ 𝒱 (fun u v => f (a u v)) fun g => ?_) u v
  have e (u v) : 𝒱.ρ (g.map (algebraMap ℂ S)).1 u v = _ := (apply_ρ 𝒱 _ g.1 u v).symm
  have := (Submodule.mem_dualAnnihilator f).1 hf _ (h (g.map (algebraMap ℂ S)))
  simp only [e, ← Algebra.smul_def, map_sum, map_smul] at this
  simpa [mul_comm] using this

theorem dvd_ρ (A : Matrix (Fin N) (Fin N) S) (x y) : A.det ^ ∑ i, 𝒱.hw i ∣ A.det ^ (∑ i, diffs 𝒱 i) * 𝒱.ρ A.adjugate x y := by
  obtain ⟨u, ne, e⟩ := Highest.exists_covec 𝒱
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  have U {n : ℤ} (h : n ≠ 0) : IsUnit (n : S) := by simpa only [map_intCast] using (Int.cast_ne_zero.2 h).isUnit.map (algebraMap ℂ S)
  set c := A.det ^ ∑ i, diffs 𝒱 i
  refine (U (right_ne_zero_of_mul hi)).dvd_mul_right.1 (dvd_of_ρ 𝒱 (fun y i => c * 𝒱.ρ A.adjugate x y * 𝒱.vec i) (fun h => ?_) y i)
  obtain ⟨v, hv⟩ : ∃ v, 𝒱.ρ A.adjugate *ᵥ 𝒱.ρ h.1 *ᵥ (fun i => (𝒱.vec i : S)) = v := ⟨_, rfl⟩
  refine ((U (left_ne_zero_of_mul hi)).dvd_mul_right.1 (dvd_of_ρ 𝒱 (fun i x => c * v x * u i) (fun g => ?_) i x)).trans (dvd_of_eq ?_)
  · refine ((dvd_top 𝒱 (A := h⁻¹.1 * A * g⁻¹.1) (Y := g.1 * (A.adjugate * h.1)) ?_ ?_).mul_left (u ⬝ᵥ 𝒱.vec : ℤ)).trans (dvd_of_eq ?_)
    · rw [mul_assoc, g.inv_mul_cancel_left, mul_assoc, ← mul_assoc A, mul_adjugate]; simp
    · rw [det_mul, det_mul]; exact (g⁻¹.det.mul_right_dvd).2 ((h⁻¹.det.mul_left_dvd).2 dvd_rfl)
    · rw [mul_left_comm, ← e, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hv]
      simp only [mulVec, dotProduct, Finset.mul_sum]
      congr! 2; ring
  · simp only [← hv, mulVec, dotProduct, Finset.mul_sum]
    congr! 2; ring

end

theorem homog_det {σ : Type} {n : ℕ} (f : Fin n → Fin n → σ) : (det (.of fun i j => (.X (f i j) : MvPolynomial σ ℂ))).IsHomogeneous n := by
  rw [det_apply]
  refine .sum _ _ _ fun π _ => zsmul_mem (K := MvPolynomial.homogeneousSubmodule σ ℂ n) ?_ _
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ => MvPolynomial.isHomogeneous_X ℂ (f (π i) i)

theorem homog_ρ {σ : Type} {n : ℕ} {A : Matrix (Fin N) (Fin N) (MvPolynomial σ ℂ)} (h : ∀ i j, (A i j).IsHomogeneous n) (x y) :
    (𝒱.ρ A x y).IsHomogeneous (n * ∑ i, 𝒱.hw i) := (𝒱.homog x y).aeval _ fun e => h e.1 e.2

theorem homog_div {σ : Type} {a b : MvPolynomial σ ℂ} {i n : ℕ} (ha : a.IsHomogeneous i) (hb : b.IsHomogeneous n) (d : a ∣ b) (j : ℕ)
    (e : n = i + j) : ∃ f : MvPolynomial σ ℂ, f.IsHomogeneous j ∧ b = a * f := by
  obtain ⟨f, rfl⟩ := d
  subst e
  letI := MvPolynomial.gradedAlgebra (σ := σ) (R := ℂ)
  exact ⟨_, (DirectSum.decompose (MvPolynomial.homogeneousSubmodule σ ℂ) f j).2,
    (DirectSum.decompose_of_mem_same (MvPolynomial.homogeneousSubmodule σ ℂ) hb).symm.trans
      (DirectSum.coe_decompose_mul_add_of_left_mem _ ha)⟩

variable {R : Type} [Field R] {w : ℤ}

def fin (w : ℤ) (A : Matrix (Fin N) (Fin N) R) : Matrix 𝒱.d 𝒱.d R := A.det ^ (w + 𝒱.shift - N).toNat • 𝒱.ρ A

def offTypeSymbol (w : ℤ) (A : Matrix (Fin N) (Fin N) R) : Matrix 𝒱.d 𝒱.d R := A.det ^ (-(w + 𝒱.shift)) • 𝒱.ρ A⁻¹

def deg (w : ℤ) : ℤ := (∑ i, 𝒱.hw i : ℕ) + N * (w + 𝒱.shift)

theorem deg_eq : deg 𝒱 w = N.choose 2 + ∑ i, (𝒱.wt i + w) := by
  have := Fintype.sum_congr _ _ 𝒱.highestWeightEq
  rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range]
  simp only [deg, Weight.shift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_sum] at this ⊢
  linarith

theorem le_shift (h : ∀ i, 1 ≤ 𝒱.wt i + w) : N ≤ w + 𝒱.shift := by
  obtain ⟨i, e⟩ := 𝒱.isLeast.1
  have := h i
  rw [Weight.shift]; omega

theorem exists_hom (j : ℂ →+* R) (A : Matrix (Fin N) (Fin N) R) : ∃ φ : MvPolynomial (Fin N × Fin N) ℂ →+* R,
    φ.mapMatrix (mvPolynomialX _ _ ℂ) = A ∧ ∀ f : MvPolynomial _ ℂ, f.eval₂ j (fun e => A e.1 e.2) = φ f :=
  ⟨MvPolynomial.eval₂Hom j _, mvPolynomialX_map_eval₂ j A, fun _ => rfl⟩

theorem exists_fin (h : ∀ i, 1 ≤ 𝒱.wt i + w) (x y) : ∃ (n : ℕ) (f : MvPolynomial (Fin N × Fin N) ℂ), n = deg 𝒱 w - N * N ∧ f.IsHomogeneous n ∧
    ∀ {R : Type} [Field R] (j : ℂ →+* R) (A : Matrix (Fin N) (Fin N) R), f.eval₂ j (fun e => A e.1 e.2) = fin 𝒱 w A x y := by
  refine ⟨_, (mvPolynomialX _ _ ℂ).det ^ (w + 𝒱.shift - N).toNat * 𝒱.ρ (mvPolynomialX _ _ ℂ) x y, ?_,
    ((homog_det Prod.mk).pow _).mul (homog_ρ 𝒱 (fun _ _ => MvPolynomial.isHomogeneous_X ℂ _) x y), fun j A => ?_⟩
  · rw [Nat.cast_add, Nat.cast_mul, Int.toNat_sub_of_le (le_shift 𝒱 h), deg, one_mul]; ring
  · obtain ⟨φ, e, k⟩ := exists_hom j A
    rw [k, map_mul, map_pow, φ.map_det, apply_ρ, ← φ.mapMatrix_apply, e]; rfl

theorem exists_offTypeSymbol (h : ∀ i, ¬ 1 ≤ 𝒱.wt i + w) (x y) : ∃ (n : ℕ) (f : MvPolynomial (Fin N × Fin N) ℂ), n = -deg 𝒱 w ∧ f.IsHomogeneous n ∧
    ∀ {R : Type} [Field R] (j : ℂ →+* R) (A : Matrix (Fin N) (Fin N) R), A.det ≠ 0 → f.eval₂ j (fun e => A e.1 e.2) = offTypeSymbol 𝒱 w A x y := by
  obtain _ | N := N
  · exact 𝒱.isLeast.1.choose.elim0
  obtain ⟨m, hm, le⟩ : ∃ m : ℕ, w + 𝒱.shift = -m ∧ 𝒱.hw 0 ≤ m := ⟨(-(w + 𝒱.shift)).toNat, by
    have := h 0; have := 𝒱.highestWeightEq 0; simp only [Weight.shift, Fin.val_zero] at *; omega⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Finset.univ.sum_le_card_nsmul _ _ fun i _ => (highestWeight_antitone 𝒱 (Fin.zero_le i)).trans le)
  rw [Finset.card_fin, smul_eq_mul] at hn
  have hd : (mvPolynomialX (Fin (N + 1)) (Fin (N + 1)) ℂ).det.IsHomogeneous _ := homog_det Prod.mk
  have ha (i j) : ((mvPolynomialX (Fin (N + 1)) (Fin (N + 1)) ℂ).adjugate i j).IsHomogeneous N := by
    rw [adjugate_fin_succ_eq_det_submatrix, ← MvPolynomial.C_1, ← map_neg, ← map_pow]
    exact (homog_det _).C_mul _
  rw [← sum_diffs, show Finset.Ici (0 : Fin (N + 1)) = .univ by ext; simp] at le
  obtain ⟨f, hf, E⟩ := homog_div (hd.pow _) ((hd.pow m).mul (homog_ρ 𝒱 ha x y))
    ((dvd_ρ 𝒱 _ x y).trans (mul_dvd_mul_right (pow_dvd_pow _ le) _)) n (by linarith)
  refine ⟨n, f, by rw [deg, hm]; zify at hn ⊢; linarith, hf, fun j A ne => ?_⟩
  obtain ⟨φ, e, k⟩ := exists_hom j A
  have := congrArg φ E
  simp only [map_mul, map_pow, φ.map_det, apply_ρ, ← φ.mapMatrix_apply, φ.map_adjugate, e] at this
  rw [k, offTypeSymbol, hm, neg_neg, zpow_natCast, inv_def, 𝒱.ρ_smul, smul_comm]
  simp [this, ne]

end ArtinSoluble.L.Op.ThetaComparison
