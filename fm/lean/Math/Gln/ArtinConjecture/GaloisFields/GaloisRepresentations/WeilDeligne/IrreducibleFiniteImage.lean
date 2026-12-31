import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.FiniteInertiaImage
set_option autoImplicit false
open LocalCorrespondence
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneUnramifiedTwist
open LocalCorrespondence.LF Matrix
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem periodic (ρ : x.W →* LocalCorrespondence.Mat n) (hρ : IsOpen {w | ρ w = 1}) (Φ : x.W) :
    ∃ e : ℤ, e ≠ 0 ∧ ∀ i : x.W, deg i = 0 → ρ (Φ ^ e * i * (Φ ^ e)⁻¹) = ρ i := by
  have hF := finite_I ρ hρ
  set Fs := ρ '' {w : x.W | deg w = 0}
  haveI : Finite Fs := hF.to_subtype
  have hmem : ∀ (k : ℤ) (M : Fs), ρ (Φ ^ k) * M.1 * ρ ((Φ ^ k)⁻¹) ∈ Fs := by
    rintro k ⟨_, i, hi, rfl⟩
    refine ⟨Φ ^ k * i * (Φ ^ k)⁻¹, ?_, by simp only [map_mul]⟩
    simp only [Set.mem_setOf_eq] at hi ⊢
    rw [deg_mul, deg_mul, deg_inv, hi]; ring
  let ψ : ℕ → Fs → Fs := fun k M => ⟨_, hmem k M⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite ψ
  refine ⟨(b : ℤ) - a, by omega, fun i hi => ?_⟩
  have key : ρ (Φ ^ (a : ℤ) * i * (Φ ^ (a : ℤ))⁻¹) = ρ (Φ ^ (b : ℤ) * i * (Φ ^ (b : ℤ))⁻¹) := by
    have := congrArg Subtype.val (congrFun he ⟨ρ i, i, hi, rfl⟩)
    simpa only [ψ, map_mul] using this
  have e1 : Φ ^ ((b : ℤ) - a) * i * (Φ ^ ((b : ℤ) - a))⁻¹ =
      (Φ ^ (a : ℤ))⁻¹ * (Φ ^ (b : ℤ) * i * (Φ ^ (b : ℤ))⁻¹) * Φ ^ (a : ℤ) := by group
  rw [e1, map_mul, map_mul, ← key, ← map_mul, ← map_mul]
  congr 1; group

theorem conj_all (ρ : x.W →* LocalCorrespondence.Mat n) (Φ : x.W) (hΦ : deg Φ = -1) (e : ℤ)
    (he : ∀ i : x.W, deg i = 0 → ρ (Φ ^ e * i * (Φ ^ e)⁻¹) = ρ i) (w : x.W) :
    ρ (Φ ^ e * w) = ρ (w * Φ ^ e) := by
  set d := deg w
  set i := Φ ^ d * w
  have hi : deg i = 0 := by simp only [i, deg_mul, deg_zpow, hΦ]; ring
  have e1 : Φ ^ e * w = Φ ^ (-d) * (Φ ^ e * i * (Φ ^ e)⁻¹) * Φ ^ e := by simp only [i]; group
  have e2 : w * Φ ^ e = Φ ^ (-d) * i * Φ ^ e := by simp only [i]; group
  rw [e1, e2, map_mul, map_mul, he i hi, ← map_mul, ← map_mul]

theorem log_q_ne : Complex.log (x.q : ℂ) ≠ 0 := by
  have hq : (1 : ℝ) < x.q := by exact_mod_cast q_gt_one
  rw [show ((x.q : ℂ)) = ((x.q : ℝ) : ℂ) by simp, ← Complex.ofReal_log (by linarith)]
  exact_mod_cast (Real.log_pos hq).ne'

theorem exists_nrm (Ψ : x.W) (hΨ : deg Ψ ≠ 0) (c : ℂ) (hc : c ≠ 0) : ∃ z : ℂ, nrm z Ψ = c := by
  refine ⟨Complex.log c / (deg Ψ * Complex.log x.q), ?_⟩
  unfold nrm
  rw [Complex.cpow_def_of_ne_zero residue_card_cast_ne_zero₂]
  have hD : ((deg Ψ : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hΨ
  rw [show Complex.log x.q * (deg Ψ * (Complex.log c / (deg Ψ * Complex.log x.q))) = Complex.log c by
    field_simp [log_q_ne]]
  exact Complex.exp_log hc

theorem tw_tw (V : WD x n) (z : ℂ) (w : x.W) : V.ρ w = nrm z w • (tw V (-z)).ρ w := by
  rw [tw_ρ, smul_smul, mul_comm, nrm_neg_mul, one_smul]

theorem isSum_twist_neg (V : WD x n) (z : ℂ) : WD.IsSum (fun _ : Unit => tw V (-z)) (fun _ => z) V := by
  refine ⟨by simp, fun _ => 1, ?_, ?_⟩
  · apply eq_top_iff.2
    intro a _
    exact Submodule.mem_iSup_of_mem () ⟨a, by simp⟩
  · intro _; refine ⟨by simp, fun w => ?_⟩
    rw [Matrix.mul_one, Matrix.one_mul, ← tw_tw]

theorem irr_tw (V : WD x n) (z : ℂ) (hV : V.Irr) : (tw V z).Irr := by
  refine ⟨hV.1, fun S hS => hV.2 S fun w a ha => ?_⟩
  have := S.smul_mem (nrm (-z) w) (hS w a ha)
  rwa [tw_ρ, Matrix.smul_mulVec, smul_smul, nrm_neg_mul, one_smul] at this

theorem irr_twist (V : WD x n) (hV : V.Irr) (Φ : x.W) (hΦ : deg Φ = -1) :
    ∃ z : ℂ, (Set.range (tw V (-z)).ρ).Finite := by
  obtain ⟨e, he0, he⟩ := periodic V.ρ V.smooth Φ
  set Ψ := Φ ^ e
  have hc := conj_all V.ρ Φ hΦ e he
  obtain ⟨c, hcP⟩ := schur V hV (V.ρ Ψ) (fun w => by rw [← map_mul, ← map_mul]; exact hc w)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h1 : V.ρ Ψ * V.ρ Ψ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [hcP, zero_smul, Matrix.zero_mul] at h1
    haveI : Nonempty (Fin n) := ⟨⟨0, hV.1⟩⟩
    exact zero_ne_one h1
  have hΨd : deg Ψ ≠ 0 := by simp only [Ψ, deg_zpow, hΦ]; omega
  obtain ⟨z, hz⟩ := exists_nrm Ψ hΨd c hc0
  refine ⟨z, ?_⟩
  set ρ₀ := (tw V (-z)).ρ
  have hΨ1 : ρ₀ Ψ = 1 := by
    simp only [ρ₀, tw_ρ, hcP, smul_smul]
    rw [← hz, nrm_neg_mul, one_smul]
  have hΨk : ∀ k : ℤ, ρ₀ (Ψ ^ k) = 1 := fun k => by
    have : Ψ ∈ ρ₀.ker := hΨ1
    exact ρ₀.ker.zpow_mem this k
  have hF := finite_I V.ρ V.smooth
  refine ((Set.finite_lt_nat e.natAbs).prod hF |>.image fun p : ℕ × LocalCorrespondence.Mat n => ρ₀ Φ ^ p.1 * p.2).subset ?_
  rintro _ ⟨w, rfl⟩
  set d := deg w
  set i := Φ ^ d * w
  have hi : deg i = 0 := by simp only [i, deg_mul, deg_zpow, hΦ]; ring
  set r := (-d) % e
  have hr0 : 0 ≤ r := Int.emod_nonneg _ he0
  have hr1 : r < e.natAbs := Int.emod_lt _ he0
  have hw : w = Φ ^ r.toNat * Ψ ^ ((-d) / e) * i := by
    have h1 : (Φ ^ r.toNat : x.W) = Φ ^ r := by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]
    rw [h1]
    simp only [Ψ, i, ← _root_.zpow_mul]
    rw [← _root_.zpow_add, ← mul_assoc, ← _root_.zpow_add]
    have : r + e * (-d / e) + d = 0 := by have := Int.mul_ediv_add_emod (-d) e; omega
    rw [this, zpow_zero, one_mul]
  clear_value r i d
  refine ⟨(r.toNat, V.ρ i), ⟨?_, i, hi, rfl⟩, ?_⟩
  · show r.toNat < e.natAbs; omega
  · show ρ₀ Φ ^ r.toNat * V.ρ i = ρ₀ w
    rw [hw, map_mul, map_mul, hΨk, mul_one, map_pow]
    congr 1
    simp only [ρ₀, tw_ρ, nrm_deg0 _ i hi, one_smul]

theorem finite_order (ρ : x.W →* LocalCorrespondence.Mat n) (h : (Set.range ρ).Finite) (w : x.W) :
    ∃ k : ℕ, 0 < k ∧ ρ w ^ k = 1 := by
  haveI : Finite (Set.range ρ) := h.to_subtype
  let f : ℕ → Set.range ρ := fun k => ⟨ρ (w ^ k), w ^ k, rfl⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have he' : ρ (w ^ a) = ρ (w ^ b) := congrArg Subtype.val he
  have key : ∀ a b : ℕ, a < b → ρ (w ^ a) = ρ (w ^ b) → ρ w ^ (b - a) = 1 := by
    intro a b hlt hh
    rw [← map_pow]
    have : w ^ (b - a) = (w ^ a)⁻¹ * w ^ b := by
      rw [← pow_sub_mul_pow w (le_of_lt hlt)]; group
    rw [this, map_mul, ← hh, ← map_mul, inv_mul_cancel, map_one]
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1
  · exact ⟨b - a, by omega, key a b h1 he'⟩
  · exact ⟨a - b, by omega, key b a h1 he'.symm⟩

theorem bdd_of_irr (V : WD x n) (hV : V.Irr) (Φ : x.W) (hΦ : deg Φ = -1)
    (hdet : ∀ w, ‖(V.ρ w).det‖ = 1) : ArtinGalois.ConverseMainTheoremsReduction.Bdd V := by
  obtain ⟨z, hz⟩ := irr_twist V hV Φ hΦ
  set ρ₀ := (tw V (-z)).ρ
  have habs : ∀ w : x.W, ‖nrm z w‖ = 1 := by
    intro w
    obtain ⟨k, hk, hk1⟩ := finite_order ρ₀ hz w
    have h1 : ‖(ρ₀ w).det‖ = 1 := by
      have := congrArg (fun M => ‖M.det‖) hk1
      simp only [Matrix.det_pow, Matrix.det_one, norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 this
    have h2 := hdet w
    rw [tw_tw V z w, Matrix.det_smul, norm_mul, h1, mul_one, norm_pow, Fintype.card_fin] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hV.1.ne').1 h2
  refine ⟨∑ M ∈ hz.toFinset, ∑ a, ∑ b, ‖M a b‖, fun w a b => ?_⟩
  rw [tw_tw V z w, Matrix.smul_apply, smul_eq_mul, norm_mul, habs, one_mul]
  have hm : ρ₀ w ∈ hz.toFinset := by simp
  calc ‖ρ₀ w a b‖ ≤ ∑ b, ‖ρ₀ w a b‖ :=
        Finset.single_le_sum (f := fun b => ‖ρ₀ w a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
    _ ≤ ∑ a, ∑ b, ‖ρ₀ w a b‖ :=
        Finset.single_le_sum (f := fun a => ∑ b, ‖ρ₀ w a b‖) (fun _ _ => by positivity) (Finset.mem_univ a)
    _ ≤ _ := Finset.single_le_sum (f := fun M : LocalCorrespondence.Mat n => ∑ a, ∑ b, ‖M a b‖) (fun _ _ => by positivity) hm

theorem part5 (Φ : x.W) (hΦ : deg Φ = -1) (V : WD x n) (hV : V.Irr) :
    V.N = 0 ∧ ∃ V₀ : WD x n, V₀.Irr ∧ (Set.range V₀.ρ).Finite ∧ ArtinGalois.ConverseMainTheoremsReduction.UTw V₀ V := by
  refine ⟨N_eq_zero V hV, ?_⟩
  obtain ⟨z, hz⟩ := irr_twist V hV Φ hΦ
  exact ⟨tw V (-z), irr_tw V (-z) hV, hz, z, isSum_twist_neg V z⟩

end ArtinGaloisProofs.WeilDeligneUnramifiedTwist
