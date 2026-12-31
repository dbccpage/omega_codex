import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligneRegularity.SpecialRepresentation
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.RegularOfSmall
variable {x : LocalCorrespondence.LF}

def sh {K : ℕ} {m kk : Fin K → ℕ} (c : (p : Σ i, Fin (kk i + 1)) → Fin (m p.1) → ℂ) :
    (p : Σ i, Fin (kk i + 1)) → Fin (m p.1) → ℂ :=
  fun p => if h : (p.2 : ℕ) = 0 then 0 else c ⟨p.1, ⟨(p.2 : ℕ) - 1, by omega⟩⟩

theorem sh_iter {K : ℕ} {m kk : Fin K → ℕ} (s : ℕ) (c : (p : Σ i, Fin (kk i + 1)) → Fin (m p.1) → ℂ)
    (j : Fin K) (b : ℕ) (hb : b + s < kk j + 1) :
    (sh^[s] c) ⟨j, ⟨b + s, hb⟩⟩ = c ⟨j, ⟨b, by omega⟩⟩ := by
  induction s generalizing b with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    simp only [sh, show b + (s + 1) ≠ 0 by omega, dite_false]
    convert ih b (by omega) using 4
    all_goals omega

theorem sh_zero {K : ℕ} {m kk : Fin K → ℕ} (c : (p : Σ i, Fin (kk i + 1)) → Fin (m p.1) → ℂ) (j : Fin K) :
    sh c ⟨j, 0⟩ = 0 := by
  unfold sh; rw [dif_pos (by simp)]

theorem sh_succ {K : ℕ} {m kk : Fin K → ℕ} (c : (p : Σ i, Fin (kk i + 1)) → Fin (m p.1) → ℂ) (j : Fin K)
    (b : Fin (kk j)) : sh c ⟨j, b.succ⟩ = c ⟨j, b.castSucc⟩ := by
  unfold sh; rw [dif_neg (by simp)]; rfl

theorem mulVec_sum_pow_mul_eq_sum_shift {n K : ℕ} (N : Mat n) (m kk : Fin K → ℕ) (E : ∀ i, Matrix (Fin n) (Fin (m i)) ℂ)
    (htop : ∀ i, N ^ (kk i + 1) * E i = 0) (c : (p : Σ i, Fin (kk i + 1)) → Fin (m p.1) → ℂ) :
    N *ᵥ ∑ p, (N ^ (p.2 : ℕ) * E p.1) *ᵥ c p = ∑ p, (N ^ (p.2 : ℕ) * E p.1) *ᵥ sh c p := by
  rw [Matrix.mulVec_sum, Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, sh_zero, Matrix.mulVec_zero, zero_add]
  simp_rw [sh_succ]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', Fin.val_last, htop, Matrix.zero_mulVec, add_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', Fin.val_succ, Fin.val_castSucc]

theorem regular_of_frame {n K : ℕ} (U : WD x n) (m kk : Fin K → ℕ) (ρ' : ∀ i, x.W → Mat (m i))
    (E : ∀ i, Matrix (Fin n) (Fin (m i)) ℂ) (e : Fin K → ℝ)
    (hirr : ∀ i, ∀ S : Submodule ℂ (Fin (m i) → ℂ), (∀ w, ∀ v ∈ S, ρ' i w *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hm : ∀ i, 0 < m i) (hdet : ∀ i w, ‖(ρ' i w).det‖ = 1)
    (hρ : ∀ i w, U.ρ w * E i = nrm (e i : ℂ) w • (E i * ρ' i w))
    (htop : ∀ i, U.N ^ (kk i + 1) * E i = 0)
    (hspan : ∀ u, ∃ c : (p : Σ i, Fin (kk i + 1)) → Fin (m p.1) → ℂ, u = ∑ p, (U.N ^ (p.2 : ℕ) * E p.1) *ᵥ c p)
    (hdim : n = ∑ i, (kk i + 1) * m i)
    (hgap : ∀ i j (b : ℕ), kk j < b + kk i + 1 → e j + b ≠ e i - 1) :
    WeilDeligneDictionary.Regular U := by
  intro Z hZρ hZN
  let P : ∀ p : (Σ i, Fin (kk i + 1)), Matrix (Fin n) (Fin (m p.1)) ℂ := fun p => U.N ^ (p.2 : ℕ) * E p.1
  let L : ((p : Σ i, Fin (kk i + 1)) → Fin (m p.1) → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    ∑ p, (Matrix.toLin' (P p)).comp (LinearMap.proj p)
  have hL : ∀ c, L c = ∑ p, P p *ᵥ c p := by intro c; simp [L, LinearMap.sum_apply, Matrix.toLin'_apply]
  have hLsurj : Function.Surjective L := fun u => by
    obtain ⟨c, hc⟩ := hspan u; exact ⟨c, by rw [hL, hc]⟩
  have hLinj : Function.Injective L := by
    have hf : Module.finrank ℂ ((p : Σ i, Fin (kk i + 1)) → Fin (m p.1) → ℂ) = Module.finrank ℂ (Fin n → ℂ) := by
      simp [Module.finrank_pi_fintype, hdim, Fintype.sum_sigma, mul_comm]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mpr hLsurj
  let ep : (Σ i, Fin (kk i + 1)) → ℝ := fun p => e p.1 + (p.2 : ℕ)
  have hnrm : ∀ (p : Σ i, Fin (kk i + 1)) (w : x.W), nrm ((ep p : ℝ) : ℂ) w = nrm 1 w ^ (p.2 : ℕ) * nrm (e p.1 : ℂ) w := by
    intro p w; simp only [ep]; push_cast; rw [nrm_add, nrm_nat, mul_comm]
  have hPρ : ∀ p w, U.ρ w * P p = nrm ((ep p : ℝ) : ℂ) w • (P p * ρ' p.1 w) := by
    intro p w; simp only [P]
    rw [hnrm, ← Matrix.mul_assoc, rho_Npow, Matrix.smul_mul, Matrix.mul_assoc, hρ, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
  have hLρ : ∀ w c, U.ρ w *ᵥ L c = L (fun p => nrm ((ep p : ℝ) : ℂ) w • (ρ' p.1 w *ᵥ c p)) := by
    intro w c
    rw [hL, hL, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec_mulVec, hPρ, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
  have hLN : ∀ s c, U.N ^ s *ᵥ L c = L (sh^[s] c) := by
    intro s; induction s with
    | zero => intro c; simp
    | succ s ih =>
      intro c
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply', hL, hL]
      exact mulVec_sum_pow_mul_eq_sum_shift U.N m kk E htop _
  have hcomm : ∀ s, Z * U.N ^ s = U.N ^ s * Z := fun s => ((Commute.pow_right hZN s) : _)
  obtain ⟨Φ, hΦ⟩ := ArtinSoluble.Z.Form.FC.exists_frob x
  have hq : (1 : ℝ) < x.q := by exact_mod_cast q_gt_one x
  have hE : ∀ i v, Z *ᵥ (E i *ᵥ v) = 0 := by
    intro i v
    let X : (Fin (m i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := Matrix.toLin' (Z * E i)
    let Ls := LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩
    let Y : ∀ p : (Σ i, Fin (kk i + 1)), (Fin (m i) → ℂ) →ₗ[ℂ] (Fin (m p.1) → ℂ) :=
      fun p => (LinearMap.proj (R := ℂ) (φ := fun q : (Σ i, Fin (kk i + 1)) => Fin (m q.1) → ℂ) p).comp
        ((Ls.symm : (Fin n → ℂ) →ₗ[ℂ] ((q : Σ i, Fin (kk i + 1)) → Fin (m q.1) → ℂ)).comp X)
    have hLY : ∀ u, L (fun p => Y p u) = X u := fun u => Ls.apply_symm_apply (X u)
    let cA : x.W → ℂ := fun w => nrm (-1) w * nrm (e i : ℂ) w
    have hXρ : ∀ w u, U.ρ w *ᵥ X u = cA w • X (ρ' i w *ᵥ u) := by
      intro w u
      simp only [X, cA, Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hZρ, Matrix.smul_mul, Matrix.mul_assoc, hρ, Matrix.mul_smul,
        smul_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hYρ : ∀ p w u, nrm ((ep p : ℝ) : ℂ) w • (ρ' p.1 w *ᵥ Y p u) = cA w • Y p (ρ' i w *ᵥ u) := by
      intro p w u
      have h := hLinj (a₁ := fun p => nrm ((ep p : ℝ) : ℂ) w • (ρ' p.1 w *ᵥ Y p u))
        (a₂ := fun p => cA w • Y p (ρ' i w *ᵥ u)) (by
          calc L (fun p => nrm ((ep p : ℝ) : ℂ) w • (ρ' p.1 w *ᵥ Y p u)) = U.ρ w *ᵥ L (fun p => Y p u) :=
                (hLρ w _).symm
            _ = U.ρ w *ᵥ X u := by rw [hLY]
            _ = cA w • X (ρ' i w *ᵥ u) := hXρ w u
            _ = cA w • L (fun p => Y p (ρ' i w *ᵥ u)) := by rw [hLY]
            _ = L (fun p => cA w • Y p (ρ' i w *ᵥ u)) := (map_smul L (cA w) _).symm)
      exact congrFun h p
    have hXtop : ∀ u, U.N ^ (kk i + 1) *ᵥ X u = 0 := by
      intro u
      simp only [X, Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, htop, Matrix.mul_zero,
        Matrix.zero_mulVec]
    have hdeep : ∀ (j : Fin K) (b : ℕ) (hb : b + (kk i + 1) < kk j + 1) u, Y ⟨j, ⟨b, by omega⟩⟩ u = 0 := by
      intro j b hb u
      have h0 : sh^[kk i + 1] (fun p => Y p u) = 0 := by
        apply hLinj
        rw [← hLN, hLY, hXtop, map_zero]
      have := sh_iter (kk i + 1) (fun p => Y p u) j b hb
      rw [h0] at this
      exact this.symm
    have hY0 : ∀ p, Y p = 0 := by
      rintro ⟨j, ⟨b, hb⟩⟩
      by_cases hd : b + (kk i + 1) < kk j + 1
      · exact LinearMap.ext fun u => hdeep j b hd u
      · by_contra hne
        have hcA : ∀ w, cA w ≠ 0 := fun w => mul_ne_zero (nrm_ne_zero _ _) (nrm_ne_zero _ _)
        obtain ⟨-, hs⟩ := schur_det (ρ' i) (ρ' j) (hirr i) (hirr j) cA (fun w => nrm ((ep ⟨j, ⟨b, hb⟩⟩ : ℝ) : ℂ) w)
          hcA (fun w => nrm_ne_zero _ _) (Y ⟨j, ⟨b, hb⟩⟩) (fun w u => hYρ ⟨j, ⟨b, hb⟩⟩ w u) hne
        have h1 := hs Φ
        rw [hdet, hdet, mul_one, mul_one] at h1
        have h2 := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (hm i).ne').mp h1
        have hcA' : cA Φ = nrm ((((-1 : ℝ) + e i : ℝ)) : ℂ) Φ := by
          simp only [cA]; push_cast; rw [nrm_add]
        rw [hcA', norm_nrm, norm_nrm, hΦ] at h2
        have h3 := congrArg Real.log h2
        rw [Real.log_rpow (by linarith), Real.log_rpow (by linarith)] at h3
        have hlog : 0 < Real.log (x.q : ℝ) := Real.log_pos hq
        have h4 := mul_right_cancel₀ hlog.ne' h3
        push_cast at h4
        exact hgap i j b (by omega) (by simp only [ep] at h4; linarith)
    have hX : X v = 0 := by
      rw [← hLY]
      have : (fun p => Y p v) = 0 := funext fun p => by rw [hY0 p]; rfl
      rw [this, map_zero]
    simpa [X, Matrix.toLin'_apply, Matrix.mulVec_mulVec] using hX
  have hZu : ∀ u, Z *ᵥ u = 0 := by
    intro u
    obtain ⟨c, rfl⟩ := hLsurj u
    rw [hL, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [P]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hE, Matrix.mulVec_zero]
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro u
  rw [Matrix.toLin'_apply, hZu, map_zero, LinearMap.zero_apply]

end ArtinGaloisProofs.RegularOfSmall
