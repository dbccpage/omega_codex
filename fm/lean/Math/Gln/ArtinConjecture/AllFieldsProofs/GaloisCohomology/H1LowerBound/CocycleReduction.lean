import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1LowerBound.ApproximateCoboundary
set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge ArtinGalois.TateEulerIntegralRep
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1LowerBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H : Subgroup (Γ p)} {m n : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}

def toPadicInt₃ (x : ℚ_[p]) : ℤ_[p] := if h : ‖x‖ ≤ 1 then ⟨x, h⟩ else 0

theorem coe_toPadicInt_of_norm_le_one {x : ℚ_[p]} (h : ‖x‖ ≤ 1) : ((toPadicInt₃ x : ℤ_[p]) : ℚ_[p]) = x := by
  simp [toPadicInt₃, h]

theorem integralMatrixRep_apply (g : Γ p) (w : Fin m → ℚ_[p]) (l : Fin m) :
    ArtinGalois.TateEulerLimit.integralMatrixRep p R g w l = ∑ j, ((R g l j : ℤ_[p]) : ℚ_[p]) * w j := by
  simp [ArtinGalois.TateEulerLimit.integralMatrixRep, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]

theorem modPrimePowAction_apply {k : ℕ} {g : Γ p} (hg : g ∈ H) (x : Fin m → ZMod (p ^ k)) (l : Fin m) :
    modPrimePowAction p k H R g x l = ∑ j, PadicInt.toZModPow k (R g l j) * x j := by
  simp [modPrimePowAction, hg, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]

theorem red_zero {k : ℕ} {x : ℚ_[p]} (h1 : ‖x‖ ≤ (p : ℝ)⁻¹ ^ k) : PadicInt.toZModPow k (toPadicInt₃ x) = 0 := by
  have hp : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hx1 : ‖x‖ ≤ 1 := h1.trans (pow_le_one₀ (by positivity) hp)
  have h2 : ‖toPadicInt₃ x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [PadicInt.norm_def, coe_toPadicInt_of_norm_le_one hx1]
    simpa [zpow_neg, zpow_natCast, inv_pow] using h1
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact h2

def cZ (k : ℕ) (H : Subgroup (Γ p)) (c : Γ p → Fin m → ℚ_[p]) (g : Γ p) : Fin m → ZMod (p ^ k) :=
  if g ∈ H then fun l => PadicInt.toZModPow k (toPadicInt₃ (c g l)) else 0

def fk (k : ℕ) (H : Subgroup (Γ p)) (c : Fin n → Γ p → Fin m → ℚ_[p]) (a : Fin n → ZMod (p ^ k)) (g : Γ p) :
    Fin m → ZMod (p ^ k) :=
  ∑ i, a i • cZ k H (c i) g

theorem reducedCocycle_mul {c : Γ p → Fin m → ℚ_[p]} (hc : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + ArtinGalois.TateEulerLimit.integralMatrixRep p R a (c b))
    (hT : ∀ g ∈ H, ∀ l, ‖c g l‖ ≤ 1) (k : ℕ) {a b : Γ p} (ha : a ∈ H) (hb : b ∈ H) :
    cZ k H c (a * b) = cZ k H c a + modPrimePowAction p k H R a (cZ k H c b) := by
  have hab := H.mul_mem ha hb
  have hbj : ∀ j, ((toPadicInt₃ (c b j) : ℤ_[p]) : ℚ_[p]) = c b j := fun j => coe_toPadicInt_of_norm_le_one (hT b hb j)
  have hint : ∀ l, toPadicInt₃ (c (a * b) l) = toPadicInt₃ (c a l) + ∑ j, R a l j * toPadicInt₃ (c b j) := by
    intro l
    apply PadicInt.ext
    simp only [PadicInt.coe_add, PadicInt.coe_sum, PadicInt.coe_mul]
    rw [coe_toPadicInt_of_norm_le_one (hT _ hab l), coe_toPadicInt_of_norm_le_one (hT _ ha l), hc a ha b hb, Pi.add_apply, integralMatrixRep_apply]
    simp only [hbj]
  funext l
  simp only [cZ, if_pos hab, if_pos ha, if_pos hb, Pi.add_apply, modPrimePowAction_apply ha]
  rw [hint l, map_add, map_sum]
  simp [map_mul]

theorem integralMatrixRep_one (hI : IntRep p H R) (w : Fin m → ℚ_[p]) : ArtinGalois.TateEulerLimit.integralMatrixRep p R 1 w = w := by
  rw [ArtinGalois.TateEulerLimit.integralMatrixRep, hI.one, Matrix.map_one _ (map_zero _) (map_one _)]
  simp

theorem cocycleCombination_isCocycle (hI : IntRep p H R) {c : Fin n → Γ p → Fin m → ℚ_[p]}
    (hc : ∀ i, ∀ a ∈ H, ∀ b ∈ H, c i (a * b) = c i a + ArtinGalois.TateEulerLimit.integralMatrixRep p R a (c i b))
    (hT : ∀ i, ∀ g ∈ H, ∀ l, ‖c i g l‖ ≤ 1) (hcont : ∀ i l, ContinuousOn (fun g => c i g l) H) (k : ℕ) :
    ∀ a : Fin n → ZMod (p ^ k), ArtinSoluble.PoitouTate₃.Z1 (modPrimePowAction p k H R) H (fk k H c a) := by
  have hr : ((p : ℝ)⁻¹ ^ k) ≠ 0 := pow_ne_zero _ (inv_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  let f : Γ p → (Fin n → Fin m → ℚ_[p]) := fun g i l => c i g l
  let t : Set (Fin n → Fin m → ℚ_[p]) := ⋂ i, ⋂ l, (fun x => x i l) ⁻¹' Metric.closedBall 0 ((p : ℝ)⁻¹ ^ k)
  have ht : IsOpen t := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun l =>
    ((continuous_apply l).comp (continuous_apply i)).isOpen_preimage _ (IsUltrametricDist.isOpen_closedBall 0 hr)
  have hf : ContinuousOn f H := continuousOn_pi.2 fun i => continuousOn_pi.2 fun l => hcont i l
  have hU : IsOpen ((H : Set (Γ p)) ∩ f ⁻¹' t) := hf.isOpen_inter_preimage hI.isOpen ht
  have hc1 : ∀ i, c i 1 = 0 := fun i => by
    have h := hc i 1 H.one_mem 1 H.one_mem
    rw [mul_one, integralMatrixRep_one hI] at h
    exact left_eq_add.1 h
  have h1U : (1 : Γ p) ∈ (H : Set (Γ p)) ∩ f ⁻¹' t := ⟨H.one_mem, by
    simp only [t, f, Set.mem_preimage, Set.mem_iInter, hc1]
    intro i l; simp [pow_nonneg]⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1U
  intro a
  refine ⟨⟨N, fun g j hj => ?_⟩, fun g hg h hh => ?_⟩
  · obtain ⟨hjH', hjt⟩ := hN hj
    have hjH : j ∈ H := hjH'
    simp only [t, f, Set.mem_preimage, Set.mem_iInter, Metric.mem_closedBall, dist_zero_right] at hjt
    have hz : ∀ i, cZ k H (c i) j = 0 := fun i => by
      rw [cZ, if_pos hjH]; funext l; exact red_zero (hjt i l)
    have e : ∀ i, cZ k H (c i) (g * j) = cZ k H (c i) g := fun i => by
      by_cases hg : g ∈ H
      · rw [reducedCocycle_mul (hc i) (hT i) k hg hjH, hz i, map_zero, add_zero]
      · have hgj : g * j ∉ H := fun h => hg (by simpa using H.mul_mem h (H.inv_mem hjH))
        simp only [cZ, if_neg hg, if_neg hgj]
    simp only [fk, e]
  · have e : ∀ i, cZ k H (c i) (g * h) = cZ k H (c i) g + modPrimePowAction p k H R g (cZ k H (c i) h) :=
      fun i => reducedCocycle_mul (hc i) (hT i) k hg hh
    simp only [fk, e, smul_add, Finset.sum_add_distrib]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [modPrimePowAction, if_pos hg, LinearMap.toAddMonoidHom_coe, map_smul]

theorem near_of_bd {c : Fin n → Γ p → Fin m → ℚ_[p]} (hT : ∀ i, ∀ g ∈ H, ∀ l, ‖c i g l‖ ≤ 1) (k : ℕ)
    (a : Fin n → ZMod (p ^ k)) (x : Fin m → ZMod (p ^ k))
    (h : ∀ g ∈ H, fk k H c a g = modPrimePowAction p k H R g x - x) :
    Near H R c ((p : ℝ)⁻¹ ^ k) (fun i => (((a i).val : ℤ_[p]) : ℚ_[p])) := by
  refine ⟨fun l => (((x l).val : ℤ_[p]) : ℚ_[p]), fun g hg l => ?_⟩
  obtain ⟨W, hWd⟩ : ∃ W : ℤ_[p], W = ∑ i, ((a i).val : ℤ_[p]) * toPadicInt₃ (c i g l) -
    (∑ j, R g l j * ((x j).val : ℤ_[p]) - ((x l).val : ℤ_[p])) := ⟨_, rfl⟩
  have hil : ∀ i, ((toPadicInt₃ (c i g l) : ℤ_[p]) : ℚ_[p]) = c i g l := fun i => coe_toPadicInt_of_norm_le_one (hT i g hg l)
  have hW : (W : ℚ_[p]) = (∑ i, (fun i => (((a i).val : ℤ_[p]) : ℚ_[p])) i • c i g -
      (ArtinGalois.TateEulerLimit.integralMatrixRep p R g (fun l => (((x l).val : ℤ_[p]) : ℚ_[p])) - fun l => (((x l).val : ℤ_[p]) : ℚ_[p]))) l := by
    rw [hWd]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, integralMatrixRep_apply, PadicInt.coe_sub,
      PadicInt.coe_sum, PadicInt.coe_mul, hil]
  have hW0 : PadicInt.toZModPow k W = 0 := by
    have h2 := congrFun (h g hg) l
    simp only [fk, cZ, if_pos hg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      modPrimePowAction_apply hg] at h2
    rw [hWd]
    simp only [map_sub, map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val]
    rw [h2, sub_self]
  rw [← hW, ← PadicInt.norm_def]
  have h3 := (PadicInt.norm_le_pow_iff_mem_span_pow W k).2 (by rw [← PadicInt.ker_toZModPow]; exact hW0)
  simpa [zpow_neg, zpow_natCast, inv_pow] using h3

end
end ArtinGaloisProofs.TorsionH1LowerBound
