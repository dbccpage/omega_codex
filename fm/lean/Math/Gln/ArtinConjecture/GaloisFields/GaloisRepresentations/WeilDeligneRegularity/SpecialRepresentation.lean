import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligneRegularity.SchurLemma
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.RegularOfSmall
variable {x : LocalCorrespondence.LF}

theorem rho_Npow {d : ℕ} (V : WD x d) (i : ℕ) (w : x.W) :
    V.ρ w * V.N ^ i = nrm 1 w ^ i • (V.N ^ i * V.ρ w) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc V.ρ w * V.N ^ (i + 1) = (V.ρ w * V.N ^ i) * V.N := by rw [pow_succ, Matrix.mul_assoc]
      _ = nrm 1 w ^ i • (V.N ^ i * (V.ρ w * V.N)) := by rw [ih, Matrix.smul_mul, Matrix.mul_assoc]
      _ = nrm 1 w ^ (i + 1) • (V.N ^ (i + 1) * V.ρ w) := by
        rw [V.rel w, Matrix.mul_smul, smul_smul, ← pow_succ, pow_succ V.N i, Matrix.mul_assoc]

theorem prod_norm_one (k : ℕ) (w : x.W) :
    ∏ a : Fin (k + 1), (‖nrm 1 w‖ ^ (a : ℕ) * ‖nrm (-(k : ℂ) / 2) w‖) = 1 := by
  set r := ‖nrm 1 w‖
  set s := ‖nrm (-(k : ℂ) / 2) w‖
  have hrs : r ^ k * s ^ 2 = 1 := by
    have h : nrm 1 w ^ k * nrm (-(k : ℂ) / 2) w ^ 2 = 1 := by
      rw [← nrm_nat, sq, ← nrm_add, ← nrm_add, ← nrm_zero w]; congr 1; ring
    have := congrArg norm h
    rwa [norm_mul, norm_pow, norm_pow, norm_one] at this
  have hS : (∑ a : Fin (k + 1), (a : ℕ)) * 2 = k * (k + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => a) (k + 1), Finset.sum_range_id_mul_two]; simp [mul_comm]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnn : 0 ≤ r ^ (∑ a : Fin (k + 1), (a : ℕ)) * s ^ (k + 1) := by positivity
  rw [← pow_eq_one_iff_of_nonneg hnn (two_ne_zero), mul_pow, ← pow_mul, ← pow_mul, hS, pow_mul, mul_comm (k + 1) 2,
    pow_mul, ← mul_pow, hrs, one_pow]

theorem specialRepresentation_structure {m d k : ℕ} (V' : WD x m) (V : WD x d) (hI : V'.Irr) (h : V'.IsSpecialTwist k V) :
    d = (k + 1) * m ∧ ∃ j : Matrix (Fin d) (Fin m) ℂ,
      (∀ w, V.ρ w * j = nrm (-(k : ℂ) / 2) w • (j * V'.ρ w)) ∧ V.N ^ (k + 1) * j = 0 ∧
      (∀ u : Fin d → ℂ, ∃ c : Fin (k + 1) → Fin m → ℂ, u = ∑ a : Fin (k + 1), (V.N ^ (a : ℕ) * j) *ᵥ c a) ∧
      (∀ w, ‖(V'.ρ w).det‖ ^ (k + 1) = ‖(V.ρ w).det‖) := by
  obtain ⟨hd, j, hspan, hρ⟩ := h
  refine ⟨hd, j, hρ, ?_⟩
  set P : ℕ → Matrix (Fin d) (Fin m) ℂ := fun i => V.N ^ i * j with hPdef
  have hP : ∀ i w, V.ρ w * P i = (nrm 1 w ^ i * nrm (-(k : ℂ) / 2) w) • (P i * V'.ρ w) := by
    intro i w
    simp only [hPdef]
    rw [← Matrix.mul_assoc, rho_Npow, Matrix.smul_mul, Matrix.mul_assoc, hρ, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
  have hc : ∀ (i : ℕ) (w : x.W), (nrm 1 w ^ i * nrm (-(k : ℂ) / 2) w) ≠ 0 := fun i w =>
    mul_ne_zero (pow_ne_zero _ (nrm_ne_zero _ _)) (nrm_ne_zero _ _)
  have hshift : ∀ i r, V.N ^ r * P i = P (r + i) := by
    intro i r; simp only [hPdef]; rw [← Matrix.mul_assoc, ← pow_add]
  obtain ⟨r, hr⟩ := V.nil
  have hex : ∃ i, P i = 0 := ⟨r, by simp only [hPdef]; rw [hr, Matrix.zero_mul]⟩
  obtain ⟨i0, hz, hnz⟩ : ∃ i0, (∀ i, i0 ≤ i → P i = 0) ∧ (∀ i < i0, P i ≠ 0) := by
    classical
    refine ⟨Nat.find hex, fun i hi => ?_, fun i hi => Nat.find_min hex hi⟩
    rw [← Nat.sub_add_cancel hi, ← hshift, Nat.find_spec hex, Matrix.mul_zero]
  have hinj : ∀ i < i0, ∀ v, P i *ᵥ v = 0 → v = 0 := by
    intro i hi v hv
    rcases hI.2 (LinearMap.ker (Matrix.toLin' (P i))) (fun w u hu => by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hu ⊢
      have h1 : V.ρ w *ᵥ (P i *ᵥ u) = (nrm 1 w ^ i * nrm (-(k : ℂ) / 2) w) • (P i *ᵥ (V'.ρ w *ᵥ u)) := by
        rw [Matrix.mulVec_mulVec, hP, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
      rw [hu, Matrix.mulVec_zero] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left (hc i w)) with h | h
    · have : v ∈ LinearMap.ker (Matrix.toLin' (P i)) := by rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact hv
      rw [h] at this; exact this
    · exfalso; apply hnz i hi
      have : Matrix.toLin' (P i) = 0 := LinearMap.ker_eq_top.mp h
      exact Matrix.toLin'.injective (by rw [this, map_zero])
  have hind : ∀ c : Fin i0 → Fin m → ℂ, ∑ a : Fin i0, P a *ᵥ c a = 0 → c = 0 := by
    intro c hsum
    have key : ∀ a (ha : a < i0), c ⟨a, ha⟩ = 0 := by
      intro a
      induction a using Nat.strong_induction_on with
      | _ a ih =>
        intro ha
        have h2 : V.N ^ (i0 - 1 - a) *ᵥ ∑ b : Fin i0, P b *ᵥ c b = P (i0 - 1) *ᵥ c ⟨a, ha⟩ := by
          rw [Matrix.mulVec_sum, Finset.sum_eq_single (⟨a, ha⟩ : Fin i0)]
          · rw [Matrix.mulVec_mulVec, hshift]; congr 2; simp only [Fin.val_mk]; omega
          · intro b _ hb
            rw [Matrix.mulVec_mulVec, hshift]
            rcases lt_or_gt_of_ne (show (b : ℕ) ≠ a from fun h => hb (Fin.ext h)) with hlt | hgt
            · have := ih b hlt b.2
              simp only [Fin.eta] at this
              rw [this, Matrix.mulVec_zero]
            · rw [hz _ (by omega), Matrix.zero_mulVec]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, Matrix.mulVec_zero] at h2
        exact hinj (i0 - 1) (by omega) _ h2.symm
    funext a; exact key a a.2
  let L0 : (Fin i0 → Fin m → ℂ) →ₗ[ℂ] (Fin d → ℂ) := ∑ a : Fin i0, (Matrix.toLin' (P a)).comp (LinearMap.proj a)
  have hL0 : ∀ c, L0 c = ∑ a : Fin i0, P a *ᵥ c a := by
    intro c; simp [L0, LinearMap.sum_apply, Matrix.toLin'_apply]
  have hLZeroInj : Function.Injective L0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc; rw [hL0] at hc; exact hind c hc
  have hLZeroSurj : Function.Surjective L0 := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan]
    refine iSup_le fun i => ?_
    by_cases hi : i < i0
    · rintro u ⟨v, rfl⟩
      refine ⟨Pi.single ⟨i, hi⟩ v, ?_⟩
      rw [hL0, Finset.sum_eq_single (⟨i, hi⟩ : Fin i0)]
      · simp [P]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have : V.N ^ i * j = 0 := hz i (by omega)
      rw [this]; rintro u ⟨v, rfl⟩; simp
  have hm : 0 < m := hI.1
  have hle1 : i0 * m ≤ d := by
    have := LinearMap.finrank_le_finrank_of_injective hLZeroInj
    simpa [Module.finrank_pi_fintype, mul_comm] using this
  have hle2 : d ≤ i0 * m := by
    have := LinearMap.finrank_range_le L0
    rw [LinearMap.range_eq_top.mpr hLZeroSurj, finrank_top] at this
    simpa [Module.finrank_pi_fintype, mul_comm] using this
  have hi0 : i0 = k + 1 := by
    apply Nat.eq_of_mul_eq_mul_right hm; omega
  subst hi0
  refine ⟨hz _ le_rfl, fun u => ?_, fun w => ?_⟩
  · obtain ⟨c, rfl⟩ := hLZeroSurj u
    exact ⟨c, hL0 c⟩
  · let e := LinearEquiv.ofBijective L0 ⟨hLZeroInj, hLZeroSurj⟩
    let cc : Fin (k + 1) → ℂ := fun a => nrm 1 w ^ (a : ℕ) * nrm (-(k : ℂ) / 2) w
    let D := LinearMap.pi (fun a : Fin (k + 1) => (cc a • Matrix.toLin' (V'.ρ w)).comp (LinearMap.proj a))
    have hconj : Matrix.toLin' (V.ρ w) = (e : (Fin (k + 1) → Fin m → ℂ) →ₗ[ℂ] (Fin d → ℂ)) ∘ₗ D ∘ₗ
        (e.symm : (Fin d → ℂ) →ₗ[ℂ] (Fin (k + 1) → Fin m → ℂ)) := by
      apply LinearMap.ext; intro u
      obtain ⟨c, rfl⟩ := e.surjective u
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply]
      show V.ρ w *ᵥ L0 c = L0 (D c)
      rw [hL0, hL0, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [D, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smul_apply,
        Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec, hP, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    have hdet := congrArg LinearMap.det hconj
    rw [LinearMap.det_toLin', LinearMap.det_conj, LinearMap.det_pi] at hdet
    simp only [LinearMap.det_smul, LinearMap.det_toLin', Module.finrank_fin_fun] at hdet
    rw [hdet, norm_prod]
    simp only [norm_mul, norm_pow, cc]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, prod_norm_one, one_pow, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]

end ArtinGaloisProofs.RegularOfSmall
