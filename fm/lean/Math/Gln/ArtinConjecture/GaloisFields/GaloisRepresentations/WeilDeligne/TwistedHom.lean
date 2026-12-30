import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.UnramifiedTwist
set_option autoImplicit false
open LocalCorrespondence
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneUnramifiedTwist
open LocalCorrespondence.LF Matrix
variable {x : LocalCorrespondence.LF} {n m : ℕ}

section sums
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

def ConcatenatedColumns (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) : Matrix (Fin n) (Σ i, Fin (d i)) ℂ := fun r p => j p.1 r p.2

theorem Jm_mulVec_uncurry_single (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (i : ι) (a : Fin (d i) → ℂ) :
    ConcatenatedColumns j *ᵥ Sigma.uncurry (Pi.single (M := fun i => Fin (d i) → ℂ) i a) = j i *ᵥ a := by
  ext r
  simp only [mulVec, dotProduct, ConcatenatedColumns, Fintype.sum_sigma, Sigma.uncurry]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

theorem isSum_split {s : ι → ℂ} {V : ∀ i, WD x (d i)} {U : WD x n} (h : WD.IsSum V s U) :
    ∃ (A : Matrix (Fin n) (Σ i, Fin (d i)) ℂ) (B : Matrix (Σ i, Fin (d i)) (Fin n) ℂ), A * B = 1 ∧ B * A = 1 ∧
      (∀ w, U.ρ w * A = A * blockDiagonal' (fun i => nrm (s i) w • (V i).ρ w)) ∧
      U.N * A = A * blockDiagonal' (fun i => (V i).N) := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  set A := ConcatenatedColumns j
  have hsurj : Function.Surjective A.mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hsp]
    refine iSup_le fun i => ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, Jm_mulVec_uncurry_single j i a⟩
  have hdim : Module.finrank ℂ ((Σ i, Fin (d i)) → ℂ) = Module.finrank ℂ (Fin n → ℂ) := by
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, hn]
  have hinj : Function.Injective A.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  set E := LinearEquiv.ofBijective A.mulVecLin ⟨hinj, hsurj⟩
  set B : Matrix (Σ i, Fin (d i)) (Fin n) ℂ := LinearMap.toMatrix' (E.symm : (Fin n → ℂ) →ₗ[ℂ] _)
  have hAB : A * B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    refine LinearMap.ext fun v => ?_
    exact E.apply_symm_apply v
  have hBA : B * A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    refine LinearMap.ext fun v => ?_
    exact E.symm_apply_apply v
  refine ⟨A, B, hAB, hBA, fun w => ?_, ?_⟩
  · ext r ⟨i, b⟩
    have := congrFun (congrFun ((hj i).2 w) r) b
    simp only [A, ConcatenatedColumns, Matrix.mul_apply, Fintype.sum_sigma, blockDiagonal'_apply] at this ⊢
    rw [this, Finset.sum_eq_single i]
    · simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
    · intro c _ hc; simp [hc]
    · simp
  · ext r ⟨i, b⟩
    have := congrFun (congrFun (hj i).1 r) b
    simp only [A, ConcatenatedColumns, Matrix.mul_apply, Fintype.sum_sigma, blockDiagonal'_apply] at this ⊢
    rw [this, Finset.sum_eq_single i]
    · simp
    · intro c _ hc; simp [hc]
    · simp

theorem norm_triple_mul_apply_le {a b c e : Type} [Fintype b] [Fintype c] (P : Matrix a b ℂ) (Q : Matrix b c ℂ) (R : Matrix c e ℂ)
    (K : ℝ) (hQ : ∀ i j, ‖Q i j‖ ≤ K) (i : a) (k : e) :
    ‖(P * Q * R) i k‖ ≤ (∑ j, ‖P i j‖) * K * (∑ l, ‖R l k‖) := by
  have h1 : ∀ l, ‖∑ j, P i j * Q j l‖ ≤ (∑ j, ‖P i j‖) * K := fun l => by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hQ j l) (norm_nonneg _)
  simp only [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h1 l) (norm_nonneg _)

theorem exists_bound_triple_matrix_product {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e] (P : Matrix a b ℂ) (R : Matrix c e ℂ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (Q : Matrix b c ℂ) (K : ℝ), 0 ≤ K → (∀ i j, ‖Q i j‖ ≤ K) → ∀ i k, ‖(P * Q * R) i k‖ ≤ L * K := by
  refine ⟨(∑ i, ∑ j, ‖P i j‖) * (∑ k, ∑ l, ‖R l k‖), by positivity, fun Q K hK hQ i k => ?_⟩
  refine (norm_triple_mul_apply_le P Q R K hQ i k).trans ?_
  have h1 : ∑ j, ‖P i j‖ ≤ ∑ i, ∑ j, ‖P i j‖ :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖P i j‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  have h2 : ∑ l, ‖R l k‖ ≤ ∑ k, ∑ l, ‖R l k‖ :=
    Finset.single_le_sum (f := fun k => ∑ l, ‖R l k‖) (fun _ _ => by positivity) (Finset.mem_univ k)
  calc (∑ j, ‖P i j‖) * K * (∑ l, ‖R l k‖) ≤ (∑ i, ∑ j, ‖P i j‖) * K * (∑ k, ∑ l, ‖R l k‖) := by gcongr
    _ = _ := by ring

theorem bdd_of_isSum {s : ι → ℂ} {V : ∀ i, WD x (d i)} {U : WD x n} (h : WD.IsSum V s U)
    (hb : ∀ i, ∃ C : ℝ, ∀ w a b, ‖nrm (s i) w * (V i).ρ w a b‖ ≤ C) : ArtinGalois.ConverseMainTheoremsReduction.Bdd U := by
  obtain ⟨A, B, hAB, hBA, hρ, -⟩ := isSum_split h
  choose C hC using hb
  obtain ⟨L, hL0, hL⟩ := exists_bound_triple_matrix_product A B
  refine ⟨L * ∑ i, max (C i) 0, fun w r c => ?_⟩
  have e : U.ρ w = A * blockDiagonal' (fun i => nrm (s i) w • (V i).ρ w) * B := by
    rw [← hρ w, Matrix.mul_assoc, hAB, Matrix.mul_one]
  rw [e]
  refine hL _ _ (Finset.sum_nonneg fun _ _ => le_max_right _ _) ?_ r c
  rintro ⟨i, a⟩ ⟨k, b⟩
  by_cases hik : i = k
  · subst hik
    rw [blockDiagonal'_apply_eq, Matrix.smul_apply, smul_eq_mul]
    refine (hC i w a b).trans ((le_max_left (C i) 0).trans ?_)
    exact Finset.single_le_sum (f := fun i => max (C i) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
  · rw [blockDiagonal'_apply_ne _ _ _ hik]
    simp only [norm_zero]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem bdd_piece_of_isSum {s : ι → ℂ} {V : ∀ i, WD x (d i)} {U : WD x n} (h : WD.IsSum V s U)
    (hb : ArtinGalois.ConverseMainTheoremsReduction.Bdd U) (i : ι) : ∃ C : ℝ, ∀ w a b, ‖nrm (s i) w * (V i).ρ w a b‖ ≤ C := by
  obtain ⟨A, B, hAB, hBA, hρ, -⟩ := isSum_split h
  obtain ⟨C, hC⟩ := hb
  obtain ⟨L, hL0, hL⟩ := exists_bound_triple_matrix_product B A
  refine ⟨L * max C 0, fun w a b => ?_⟩
  have e : blockDiagonal' (fun i => nrm (s i) w • (V i).ρ w) = B * U.ρ w * A := by
    rw [Matrix.mul_assoc, hρ w, ← Matrix.mul_assoc, hBA, Matrix.one_mul]
  have := hL (U.ρ w) (max C 0) (le_max_right _ _) (fun r c => (hC w r c).trans (le_max_left _ _)) ⟨i, a⟩ ⟨i, b⟩
  rw [← e, blockDiagonal'_apply_eq] at this
  simpa using this

end sums

theorem unit_split {z : ℂ} {V U : WD x n} (h : WD.IsSum (fun _ : Unit => V) (fun _ => z) U) :
    ∃ J : Matrix (Fin n) (Fin n) ℂ, IsUnit J ∧ (∀ w, U.ρ w * J = nrm z w • (J * V.ρ w)) ∧ U.N * J = J * V.N := by
  obtain ⟨-, j, hsp, hj⟩ := h
  refine ⟨j (), ?_, fun w => (hj ()).2 w, (hj ()).1⟩
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  have : LinearMap.range (j ()).mulVecLin = ⊤ := by simpa using hsp
  intro v
  obtain ⟨a, ha⟩ := LinearMap.range_eq_top.1 this v
  exact ⟨a, ha⟩

def HomT (V : WD x n) (z : ℂ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {M | ∀ w, V.ρ w * M = nrm z w • (M * V.ρ w)}
  zero_mem' := by intro w; simp
  add_mem' := by intro a b ha hb w; rw [Matrix.mul_add, Matrix.add_mul, ha w, hb w, smul_add]
  smul_mem' := by intro c a ha w; rw [Matrix.mul_smul, Matrix.smul_mul, ha w, smul_comm]

theorem hom_twist {z : ℂ} {V U : WD x n} (h : WD.IsSum (fun _ : Unit => V) (fun _ => z) U) :
    ArtinGalois.EL.hom V U = Module.finrank ℂ (HomT V z) := by
  obtain ⟨J, hJ, hρ, -⟩ := unit_split h
  have hd : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).1 hJ
  have h1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hd
  have h2 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hd
  let f : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M => M * J, invFun := fun M => M * J⁻¹
      map_add' := fun a b => Matrix.add_mul _ _ _
      map_smul' := fun c a => Matrix.smul_mul _ _ _
      left_inv := fun M => by simp only; rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      right_inv := fun M => by simp only; rw [Matrix.mul_assoc, h2, Matrix.mul_one] }
  unfold ArtinGalois.EL.hom
  rw [← LinearEquiv.finrank_map_eq f]
  suffices hh : Submodule.map (f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) (ArtinGalois.EL.Hom V U) = HomT V z by
    rw [hh]
  ext M
  rw [Submodule.mem_map_equiv]
  show (∀ w, V.ρ w * (M * J⁻¹) = M * J⁻¹ * U.ρ w) ↔ ∀ w, V.ρ w * M = nrm z w • (M * V.ρ w)
  have key : ∀ w, J⁻¹ * U.ρ w = nrm z w • (V.ρ w * J⁻¹) := fun w => by
    have := congrArg (fun X => J⁻¹ * X * J⁻¹) (hρ w)
    simp only [Matrix.mul_smul, Matrix.smul_mul] at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc J⁻¹ J, h2,
      Matrix.one_mul] at this
  refine forall_congr' fun w => ?_
  rw [Matrix.mul_assoc M, key w, Matrix.mul_smul, ← Matrix.mul_assoc]
  constructor
  · intro e
    have := congrArg (· * J) e
    simp only [Matrix.smul_mul, Matrix.mul_assoc, h2, Matrix.mul_one] at this
    exact this
  · intro e; rw [← Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.mul_assoc]

end ArtinGaloisProofs.WeilDeligneUnramifiedTwist
