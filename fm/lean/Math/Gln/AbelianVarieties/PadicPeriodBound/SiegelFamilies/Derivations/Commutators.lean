import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.LogarithmicHessian

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.Q
variable {K₀ : IntermediateField ℚ ℂ} {n n' g l : ℕ} {Φ : Raw K₀ n g} {S : Set (Fin n → ℂ)}

abbrev AmbientFunctionRing (Φ : Raw K₀ n g) (S : Set (Fin n → ℂ)) := AnalyticRestrictionSubring (pp Φ S)
variable (h : Φ.Fam l) (hS : S ⊆ Φ.T)
def bs (G : Fn n) (a : AnalyticOnNhd ℂ G Φ.T) : AmbientFunctionRing Φ S := res (fun w => G w.1) fun _ hw => an1 (a _ (hS hw.1))
@[simp] theorem eval_baseFunction (G a w) : ev w (bs hS G a) = G w.1.1 := rfl
def xx (j : Fin (g + g)) : AmbientFunctionRing Φ S := res (fun w => w.2 j) fun w _ => an2 j w
def yR (μ : Fin n) : AmbientFunctionRing Φ S := bs hS (fun τ => Φ.y τ μ) fun τ a => analyticAt_pi_iff.1 (h.chart.1 τ a) μ
def pR : Mx g (AmbientFunctionRing Φ S) := fun s t => bs hS (fun τ => Φ.per τ s t) (h.an.2.1 s t)
def om (s : Fin (g + g)) : AmbientFunctionRing Φ S := cs (Real.pi * I) * ∑ j, pR h hS s j * xx j
theorem eval_periodCoordinate (s w) : ev w (om h hS s) = 2 * Real.pi * I * (Φ.per w.1.1 *ᵥ w.1.2) s / 2 := by
  simp only [om, map_mul, map_sum, ev_cs]
  change _ * (Φ.per w.1.1 *ᵥ w.1.2) s = _
  ring
variable {d : Fin (g + g) → Derivation ℤ (AmbientFunctionRing Φ S) (AmbientFunctionRing Φ S)} {D : Fin n' → Derivation ℤ (AmbientFunctionRing Φ S) (AmbientFunctionRing Φ S)} {r : Fin n' → Fin n} {C : Fin n' → Mx g (AmbientFunctionRing Φ S)}
theorem fibreDerivation_baseFunction_eq_zero (hd : ∀ s, IsDerivativeAlong (d s) (vd Φ s)) (s G a) : d s (bs hS G a) = 0 := ev_ext fun w => by
  rw [bs, (hd s).2, fd1 (a _ (hS w.2.1))]; simp [vd]
theorem fibreDerivation_periodCoordinate (hd : ∀ s, IsDerivativeAlong (d s) (vd Φ s)) (s t) : d s (om h hS t) = if s = t then cs (1 / 2) else 0 := ev_ext fun w => by
  simp only [om, pR, xx, Derivation.leibniz, (hd s).cs, fibreDerivation_baseFunction_eq_zero hS hd, map_sum, smul_eq_mul, mul_zero, add_zero, map_mul, (hd s).2, fd2, ev_cs, eval_baseFunction]
  have := per_dir h (hS w.2.1) s 1 t
  change _ * (Φ.per w.1.1 *ᵥ dir Φ w.1.1 s 1) t = _
  rw [one_smul, Pi.single_apply] at this
  by_cases e : s = t
  · simp only [e, if_true, ev_cs] at this ⊢; linear_combination this / 2
  · simp only [e, Ne.symm e, if_false, map_zero] at this ⊢; linear_combination this / 2
theorem baseDerivation_coordinate_eq_zero (hD : ∀ ν, IsDerivativeAlong (D ν) (vD Φ (r ν))) (ν j) : D ν (xx j) = 0 := ev_ext fun w => by
  rw [xx, (hD ν).2, fd2]; rfl
theorem D_lin {ν} (hC : ∀ s t, D ν (pR h hS s t) = ∑ u, C ν s u * pR h hS u t) (x : Fin (g + g) → AmbientFunctionRing Φ S) (hx : ∀ j, D ν (x j) = 0) (s) :
    D ν (∑ j, pR h hS s j * x j) = ∑ t, C ν s t * ∑ j, pR h hS t j * x j := by
  simp only [map_sum, Derivation.leibniz, hx, hC, smul_eq_mul, mul_zero, zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem baseDerivation_periodCoordinate (hD : ∀ ν, IsDerivativeAlong (D ν) (vD Φ (r ν))) {ν} (hC : ∀ s t, D ν (pR h hS s t) = ∑ u, C ν s u * pR h hS u t) (s) :
    D ν (om h hS s) = ∑ t, C ν s t * om h hS t := by
  simp only [om, Derivation.leibniz, (hD ν).cs, D_lin h hS hC _ (baseDerivation_coordinate_eq_zero hD ν), smul_eq_mul, mul_zero, add_zero]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem symp (hE : ∀ ν c, D ν (cs c) = 0) {ν} (hC : ∀ s t, D ν (pR h hS s t) = ∑ u, C ν s u * pR h hS u t) (k m) :
    C ν (wi k) (wi m) = -C ν (zi m) (zi k) ∧ C ν (wi k) (zi m) = C ν (wi m) (zi k) := by
  have key : ∀ w s t, ∃ a b : Fin (g + g) → AmbientFunctionRing Φ S, (∀ u, ev w (a u) = if u = s then 1 else 0) ∧ (∀ u, ev w (b u) = if u = t then 1 else 0) ∧
      ∑ j, (b (wi j) * ∑ u, C ν (zi j) u * a u + a (zi j) * ∑ u, C ν (wi j) u * b u) -
        ∑ j, (a (wi j) * ∑ u, C ν (zi j) u * b u + b (zi j) * ∑ u, C ν (wi j) u * a u) = 0 := fun w s t => by
    let q := fun s u => ∑ j, pR h hS u j * cs (2 * Real.pi * I * dir Φ w.1.1 s 1 j)
    have e : ∀ s u w', ev w' (q s u) = 2 * Real.pi * I * (Φ.per w'.1.1 *ᵥ dir Φ w.1.1 s 1) u := fun s u w' => by
      simp only [q, map_sum, map_mul, ev_cs, pR, eval_baseFunction, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    have e' : ∀ s u, ev w (q s u) = if u = s then 1 else 0 := fun s u => by rw [e, per_dir h (hS w.2.1), one_smul, Pi.single_apply]
    have k : ∑ j, q t (wi j) * q s (zi j) - ∑ j, q s (wi j) * q t (zi j) = cs _ := ev_ext fun w' => by
      simp only [map_sub, map_sum, map_mul, e, ← P_eq, ← η_eq]
      exact leg h (hS w'.2.1) _ _
    have dq : ∀ s u, D ν (q s u) = ∑ t, C ν u t * q s t := fun s u => D_lin h hS hC _ (fun _ => hE _ _) u
    refine ⟨q s, q t, e' s, e' t, ?_⟩
    simpa only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, dq, hE] using congrArg (D ν) k
  refine ⟨ev_ext fun w => ?_, ev_ext fun w => ?_⟩
  · obtain ⟨a, b, ha, hb, e⟩ := key w (zi k) (wi m)
    have := congrArg (ev w) e
    simp [ha, hb, zw, (zw _ _).symm, Finset.sum_add_distrib, -Fin.natAdd_eq_addNat] at this
    rw [map_neg]; linear_combination this
  · obtain ⟨a, b, ha, hb, e⟩ := key w (zi k) (zi m)
    have := congrArg (ev w) e
    simp [ha, hb, zw, (zw _ _).symm, Finset.sum_add_distrib, -Fin.natAdd_eq_addNat] at this
    linear_combination this

theorem tan {w : Tot Φ S} {L : AmbientFunctionRing Φ S → ℂ} {B : DerivationAmbientSpace n g} (hB : ∀ F a, L (res F a) = fderiv ℂ F w.1 B) (hy : ∀ μ, L (yR h hS μ) = 0) : B.1 = 0 :=
  y_inj h (hS w.2.1) fun μ => by rw [← fd1 (analyticAt_pi_iff.1 (h.chart.1 _ (hS w.2.1)) μ)]; exact (hB _ fun _ hw => an1 (analyticAt_pi_iff.1 (h.chart.1 _ (hS hw.1)) μ)).symm.trans (hy μ)
theorem tan_d (hd : ∀ s, IsDerivativeAlong (d s) (vd Φ s)) {w : Tot Φ S} {L : AmbientFunctionRing Φ S → ℂ} {B : DerivationAmbientSpace n g} (hB : ∀ F a, L (res F a) = fderiv ℂ F w.1 B)
    (hy : ∀ μ, L (yR h hS μ) = 0) (f) : L f = ∑ s, 2 * L (om h hS s) * ev w (d s f) := by
  have : ∃ a : Fin (g + g) → ℂ, B = ∑ s, a s • vd Φ s w.1 := by
    refine ⟨(2 * Real.pi * I : ℂ) • Φ.per w.1.1 *ᵥ B.2, Prod.ext (by simp [tan h hS hB hy, Prod.fst_sum, vd]) ?_⟩
    refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (per_det h (hS w.2.1)).isUnit) (funext fun t => mul_left_cancel₀ two_pi_I_ne_zero ?_)
    simp only [Prod.snd_sum, Prod.smul_snd, vd, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_left_comm (2 * Real.pi * I : ℂ) (_ * _), per_dir h (hS w.2.1)]
    simp [Pi.single_apply]
  obtain ⟨a, rfl⟩ := this
  have k : ∀ f, L f = ∑ s, a s * ev w (d s f) := res_ind fun F b => by simp only [hB, (hd _).2, map_sum, map_smul, smul_eq_mul]
  rw [k]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [k (om h hS s), fibreDerivation_periodCoordinate h hS hd, apply_ite (ev w), ev_cs, map_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
theorem derivations_commutation_relations (hd : ∀ s, IsDerivativeAlong (d s) (vd Φ s)) (hD : ∀ ν, IsDerivativeAlong (D ν) (vD Φ (r ν))) (hC : ∀ ν s t, D ν (pR h hS s t) = ∑ u, C ν s u * pR h hS u t)
    (dC : ∀ ν s t u, d u (C ν s t) = 0) (hy : ∀ ν μ, D ν (yR h hS μ) = if r ν = μ then 1 else 0) :
    (∀ s t x, d s (d t x) = d t (d s x)) ∧ (∀ s t x, D s (D t x) = D t (D s x)) ∧ ∀ ν s x, D ν (d s x) = d s (D ν x) - ∑ t, C ν t s * d t x := by
  have dy : ∀ s μ, d s (yR h hS μ) = 0 := fun s μ => fibreDerivation_baseFunction_eq_zero hS hd ..
  refine ⟨fun s t x => sub_eq_zero.1 (ev_ext fun w => ?_), fun s t => res_ind fun F a => sub_eq_zero.1 (ev_ext fun w => ?_), fun ν s x => ev_ext fun w => ?_⟩
  · obtain ⟨B, hB⟩ := (hd s).br (hd t) w
    rw [tan_d h hS hd (L := fun f => ev w (d s (d t f) - d t (d s f))) hB (by simp [dy])]
    simp [fibreDerivation_periodCoordinate h hS hd, apply_ite (d _), (hd _).cs]
  · obtain ⟨B, hB⟩ := (hD s).br (hD t) w
    have : B = 0 := Prod.ext (tan h hS (L := fun f => ev w (D s (D t f) - D t (D s f))) hB (by simp [hy, apply_ite (D _)])) (funext fun j => by
      rw [← fd2 j w.1 B, ← hB _ fun w _ => an2 j w]
      simp [← xx.eq_1, baseDerivation_coordinate_eq_zero hD])
    rw [hB, this, map_zero, map_zero]
  · obtain ⟨B, hB⟩ := (hD ν).br (hd s) w
    have := tan_d h hS hd (L := fun f => ev w (D ν (d s f) - d s (D ν f))) hB (by simp [dy, hy, apply_ite (d _)]) x
    simp [fibreDerivation_periodCoordinate h hS hd, apply_ite (D _), (hD _).cs, baseDerivation_periodCoordinate h hS hD (hC ν), dC, mul_left_comm (2 : ℂ)] at this
    simp only [map_sub, map_sum, map_mul]
    linear_combination this

end MumfordTateTateForms.LG.LevelRing.Q
