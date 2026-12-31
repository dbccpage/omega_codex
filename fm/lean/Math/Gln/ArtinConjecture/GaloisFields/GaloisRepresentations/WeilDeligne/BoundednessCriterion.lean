import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistedHomVanishing
set_option autoImplicit false
open LocalCorrespondence
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneUnramifiedTwist
open LocalCorrespondence.LF Matrix
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem bdd_conj (U V₀ : WD x n) (J : Matrix (Fin n) (Fin n) ℂ) (hJ : IsUnit J)
    (h : ∀ w, U.ρ w * J = J * V₀.ρ w) (hb : ArtinGalois.ConverseMainTheoremsReduction.Bdd V₀) : ArtinGalois.ConverseMainTheoremsReduction.Bdd U := by
  obtain ⟨C, hC⟩ := hb
  have hd : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).1 hJ
  obtain ⟨L, hL0, hL⟩ := exists_bound_triple_matrix_product J J⁻¹
  refine ⟨L * max C 0, fun w a b => ?_⟩
  have e : U.ρ w = J * V₀.ρ w * J⁻¹ := by
    rw [← h w, Matrix.mul_assoc, Matrix.mul_nonsing_inv J hd, Matrix.mul_one]
  rw [e]
  exact hL _ _ (le_max_right _ _) (fun i j => (hC w i j).trans (le_max_left _ _)) a b

theorem ess_bdd (Φ : x.W) (hΦ : deg Φ = -1) (U : WD x n) (hE : U.IsEssentiallyDiscreteParameter 0) (hN : U.N = 0) : ArtinGalois.ConverseMainTheoremsReduction.Bdd U := by
  obtain ⟨⟨m, k, V₀, hV₀, hn, j, hsp, hj⟩, hdet⟩ := hE
  have hr : LinearMap.range j.mulVecLin = ⊤ := by
    rw [eq_top_iff, ← hsp]
    refine iSup_le fun a => ?_
    rcases a with _ | a
    · simp
    · simp [hN, zero_pow (Nat.succ_ne_zero a)]
  have hle : n ≤ m := by
    have := LinearMap.finrank_range_le j.mulVecLin
    rw [hr, finrank_top] at this
    simpa using this
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : n = 0 := by omega
    subst this
    exact ⟨0, fun w a => a.elim0⟩
  have hk : k = 0 := by
    by_contra hk
    have : (k + 1) * m ≥ 2 * m := Nat.mul_le_mul_right _ (by omega)
    omega
  subst hk
  obtain rfl : m = n := by omega
  have hJ : IsUnit j := by
    rw [← Matrix.mulVec_surjective_iff_isUnit]
    intro v; obtain ⟨a, ha⟩ := LinearMap.range_eq_top.1 hr v; exact ⟨a, ha⟩
  have hj' : ∀ w, U.ρ w * j = j * V₀.ρ w := fun w => by
    rw [hj w]; simp [nrm_zero]
  refine bdd_conj U V₀ j hJ hj' (bdd_of_irr V₀ hV₀ Φ hΦ fun w => ?_)
  have hd : IsUnit j.det := (Matrix.isUnit_iff_isUnit_det j).1 hJ
  have e := congrArg Matrix.det (hj' w)
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at e
  have e' := mul_left_cancel₀ hd.ne_zero e
  rw [← e', hdet w]
  simp [nrm_zero]

theorem monodromy_mem_twisted_hom (V : WD x n) : V.N ∈ HomT V ((1 : ℝ) : ℂ) := fun w => by
  rw [Complex.ofReal_one]; exact V.rel w

theorem smul_bd {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} (c : ℂ)
    (g : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ) : c • blockDiagonal' g = blockDiagonal' (fun k => c • g k) := by
  ext ⟨a, b⟩ ⟨e, f⟩
  simp only [Matrix.smul_apply, blockDiagonal'_apply]
  split_ifs <;> simp

theorem nrm_split (t : ℝ) (w : x.W) : nrm (t : ℂ) w = nrm ((2 * t : ℝ) : ℂ) w * nrm (-(t : ℂ)) w := by
  rw [← nrm_add]; congr 1; push_cast; ring

theorem bdd_of_small (Φ : x.W) (hΦ : deg Φ = -1) (V : WD x n) (hS : ArtinGalois.Par.SmallF V)
    (hh : ∀ t : ℝ, t ≠ 0 → HomT V (t : ℂ) = ⊥) : ArtinGalois.ConverseMainTheoremsReduction.Bdd V := by
  have hN : V.N = 0 := by
    have := monodromy_mem_twisted_hom V
    rw [hh 1 one_ne_zero, Submodule.mem_bot] at this
    exact this
  obtain ⟨k, d, Vi, t, hVi, h1, h2⟩ := hS
  obtain ⟨A1, B1, hAB1, hBA1, hρ1, hN1⟩ := isSum_split h1
  obtain ⟨A2, B2, hAB2, hBA2, hρ2, -⟩ := isSum_split h2
  have hNi : ∀ i, (Vi i).N = 0 := by
    have e : blockDiagonal' (fun i => (Vi i).N) = 0 := by
      rw [← Matrix.one_mul (blockDiagonal' _), ← hBA1, Matrix.mul_assoc, ← hN1, hN, Matrix.zero_mul,
        Matrix.mul_zero]
    intro i; ext a b
    have := congrFun (congrFun e ⟨i, a⟩) ⟨i, b⟩
    rwa [blockDiagonal'_apply_eq] at this
  have hb : ∀ i, ArtinGalois.ConverseMainTheoremsReduction.Bdd (Vi i) := fun i => ess_bdd Φ hΦ (Vi i) (hVi i).1 (hNi i)
  by_cases hall : ∀ i, d i = 0 ∨ t i = 0
  · refine bdd_of_isSum h1 fun i => ?_
    rcases hall i with hd | ht
    · exact ⟨0, fun w a => absurd a.isLt (by omega)⟩
    · obtain ⟨C, hC⟩ := hb i
      exact ⟨C, fun w a b => by rw [ht]; simpa [nrm_zero] using hC w a b⟩
  exfalso
  simp only [not_forall, not_or] at hall
  obtain ⟨i, hdi, hti⟩ := hall
  set E : Matrix (Σ k, Fin (d k)) (Σ k, Fin (d k)) ℂ :=
    blockDiagonal' (fun k => if k = i then (1 : Matrix (Fin (d k)) (Fin (d k)) ℂ) else 0)
  set M := A1 * E * B2
  have hDE : ∀ w, blockDiagonal' (fun k => nrm ((t k : ℝ) : ℂ) w • (Vi k).ρ w) * E =
      nrm ((2 * t i : ℝ) : ℂ) w • (E * blockDiagonal' (fun k => nrm (-((t k : ℝ) : ℂ)) w • (Vi k).ρ w)) := by
    intro w
    simp only [E, ← blockDiagonal'_mul, smul_bd]
    congr 1; funext k
    split_ifs with hk
    · subst hk
      rw [Matrix.mul_one, Matrix.one_mul, smul_smul, nrm_split (t k) w]
    · simp
  have hDB : ∀ w, blockDiagonal' (fun k => nrm (-((t k : ℝ) : ℂ)) w • (Vi k).ρ w) * B2 = B2 * V.ρ w := by
    intro w
    have := congrArg (fun X => B2 * X * B2) (hρ2 w)
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hAB2, Matrix.mul_one, ← Matrix.mul_assoc B2 A2, hBA2,
      Matrix.one_mul] at this
    exact this.symm
  have hM : M ∈ HomT V ((2 * t i : ℝ) : ℂ) := by
    intro w
    calc V.ρ w * (A1 * E * B2) = (V.ρ w * A1) * E * B2 := by simp only [Matrix.mul_assoc]
      _ = A1 * (blockDiagonal' (fun k => nrm ((t k : ℝ) : ℂ) w • (Vi k).ρ w) * E) * B2 := by
          rw [hρ1 w]; simp only [Matrix.mul_assoc]
      _ = A1 * (nrm ((2 * t i : ℝ) : ℂ) w • (E * blockDiagonal' (fun k => nrm (-((t k : ℝ) : ℂ)) w • (Vi k).ρ w))) * B2 := by
          rw [hDE w]
      _ = nrm ((2 * t i : ℝ) : ℂ) w • (A1 * E * (blockDiagonal' (fun k => nrm (-((t k : ℝ) : ℂ)) w • (Vi k).ρ w) * B2)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = nrm ((2 * t i : ℝ) : ℂ) w • (A1 * E * B2 * V.ρ w) := by rw [hDB w]; simp only [Matrix.mul_assoc]
  have hM0 : M = 0 := by
    have := hh (2 * t i) (by positivity)
    rw [this] at hM
    exact (Submodule.mem_bot ℂ).1 hM
  have hE : B1 * M * A2 = E := by
    simp only [M, ← Matrix.mul_assoc]
    rw [hBA1, Matrix.one_mul, Matrix.mul_assoc, hBA2, Matrix.mul_one]
  rw [hM0, Matrix.mul_zero, Matrix.zero_mul] at hE
  have := congrFun (congrFun hE ⟨i, ⟨0, by omega⟩⟩) ⟨i, ⟨0, by omega⟩⟩
  simp [E, blockDiagonal'_apply_eq] at this

theorem part6 (Φ : x.W) (hΦ : deg Φ = -1) (V : WD x n) (hS : ArtinGalois.Par.SmallF V) :
    (V.Irr → ArtinGalois.ConverseMainTheoremsReduction.Bdd V) ∧ (ArtinGalois.ConverseMainTheoremsReduction.Bdd V ↔ ∀ (t : ℝ) (U : WD x n), t ≠ 0 →
      WD.IsSum (fun _ : Unit => V) (fun _ => (t : ℂ)) U → ArtinGalois.EL.hom V U = 0) := by
  refine ⟨fun hV => bdd_of_small Φ hΦ V hS fun t ht => twisted_hom_eq_bot_of_irreducible Φ hΦ V hV t ht, ?_, ?_⟩
  · intro hb t U ht hU
    rw [hom_twist hU, twisted_hom_eq_bot_of_bounded Φ hΦ V hb t ht, finrank_bot]
  · intro hh
    refine bdd_of_small Φ hΦ V hS fun t ht => ?_
    have := hh t (tw V t) ht (isSum_tw V t)
    rw [hom_twist (isSum_tw V t), Submodule.finrank_eq_zero] at this
    exact this

end ArtinGaloisProofs.WeilDeligneUnramifiedTwist
