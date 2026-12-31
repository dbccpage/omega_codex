import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.Descent.AutomorphismEstimates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.Descent.FiniteResidueClasses

namespace AbsoluteGrothendieck.WittFrames.De
noncomputable section
open AbsoluteGrothendieck.WittFrames Matrix

variable {K : Type} [NormedField K] [IsUltrametricDist K] {h : ℕ}

theorem orth (fi : Matrix (Fin h) (Fin h) K) {l : ℕ} (W : Fin h → K) (Ev : Fin l → Fin h → K)
    (y : Fin l → K) (ρ : K) (hρ : ρ ≠ 0)
    (hON : ∀ c : Fin l → K, ‖fi *ᵥ ∑ a, c a • Ev a‖ = ‖c‖)
    (hmin : ∀ y' : Fin l → K,
      ‖fi *ᵥ (W - ∑ a, y a • Ev a)‖ ≤ ‖fi *ᵥ (W - ∑ a, y' a • Ev a)‖)
    (hρn : ‖ρ‖ = ‖fi *ᵥ (W - ∑ a, y a • Ev a)‖) (c : K) (cv : Fin l → K) :
    max ‖c‖ ‖cv‖ ≤
      ‖c • (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) + ∑ a, cv a • (fi *ᵥ Ev a)‖ := by
  have hS : ∑ a, cv a • (fi *ᵥ Ev a) = fi *ᵥ ∑ a, cv a • Ev a := by
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  have hND : 0 < ‖fi *ᵥ (W - ∑ a, y a • Ev a)‖ := by rw [← hρn]; exact norm_pos_iff.2 hρ
  have hz1 : ‖ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))‖ = 1 := by
    rw [norm_smul, norm_inv, ← hρn, inv_mul_cancel₀ (norm_ne_zero_iff.2 hρ)]
  have hlow : ‖c‖ ≤ ‖c • (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) + ∑ a, cv a • (fi *ᵥ Ev a)‖ := by
    by_cases hc : c = 0
    · rw [hc, norm_zero]
      exact norm_nonneg _
    · have e1 : ∑ a, (y a - ρ / c * cv a) • Ev a =
          ∑ a, y a • Ev a - (ρ / c) • ∑ a, cv a • Ev a := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sub_smul, mul_smul]
      have e2 : W - (∑ a, y a • Ev a - (ρ / c) • ∑ a, cv a • Ev a) =
          (W - ∑ a, y a • Ev a) + (ρ / c) • ∑ a, cv a • Ev a := by abel
      have key : c • (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))) + ∑ a, cv a • (fi *ᵥ Ev a) =
          (c / ρ) • (fi *ᵥ (W - ∑ a, (y a - ρ / c * cv a) • Ev a)) := by
        rw [e1, e2, Matrix.mulVec_add, Matrix.mulVec_smul, hS]
        match_scalars <;> field_simp
      rw [key, norm_smul, norm_div, hρn, div_mul_eq_mul_div, le_div_iff₀ hND]
      exact mul_le_mul_of_nonneg_left (hmin fun a => y a - ρ / c * cv a) (norm_nonneg _)
  refine max_le hlow ?_
  by_cases hle : ‖cv‖ ≤ ‖c‖
  · exact hle.trans hlow
  · push Not at hle
    have hne : ‖c • (ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a)))‖ ≠ ‖∑ a, cv a • (fi *ᵥ Ev a)‖ := by
      rw [norm_smul, hz1, mul_one, hS, hON]
      exact hle.ne
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, hS, hON]
    exact le_max_right _ _

theorem step {E : Type} [Field E] [IsAlgClosed E] (hB : BestApproximationExistence) (h1 : ResidueSurjectiveFieldStep) (h2 : AutomorphismMovesOffFiniteSet)
    (j : E →+* K) (hBig : Big K) (hR : ResOnto j) (f fi : Matrix (Fin h) (Fin h) K)
    (hff : f * fi = 1) (H1 : ∀ i : K →+* K, Aut j i → IsIntegralMatrix (fi * f.map i))
    (H2 : ∀ a b : Fin h, ∃ T : Finset K, ∀ i : K →+* K, Aut j i →
      ∃ t : K, t ∈ T ∧ ‖(fi * f.map i) a b - t‖ < 1)
    {l : ℕ} (e : Fin l → Fin h → E) (w : Fin h → E)
    (hON : IsOrthonormalFamilyFor (fun x : Fin h → K => ‖fi *ᵥ x‖) (fun (a : Fin l) (b : Fin h) => j (e a b)))
    (hsp : ∀ y : Fin l → K,
      (fun b : Fin h => j (w b)) ≠ ∑ a : Fin l, y a • (fun b : Fin h => j (e a b))) :
    ∃ (y : Fin l → E) (ρ : E),
      ‖fi *ᵥ ((fun b : Fin h => j (w b)) - ∑ a : Fin l, j (y a) • (fun b : Fin h => j (e a b)))‖ =
        ‖j ρ‖ ∧
      ∀ y' : Fin l → K, ‖j ρ‖ ≤
        ‖fi *ᵥ ((fun b : Fin h => j (w b)) - ∑ a : Fin l, y' a • (fun b : Fin h => j (e a b)))‖ := by
  classical
  set W : Fin h → K := fun b => j (w b) with hWd
  set Ev : Fin l → Fin h → K := fun a b => j (e a b) with hEd
  have hNO := normOn_inv f fi hff
  obtain ⟨y, hy⟩ := hB K h l (fun x : Fin h → K => ‖fi *ᵥ x‖) Ev W hBig.sph hNO hON
  have hy' : ∀ y' : Fin l → K,
      ‖fi *ᵥ (W - ∑ a, y a • Ev a)‖ ≤ ‖fi *ᵥ (W - ∑ a, y' a • Ev a)‖ := hy
  have hONv : ∀ c : Fin l → K, ‖fi *ᵥ ∑ a, c a • Ev a‖ = ‖c‖ := hON
  have hr : 0 < ‖fi *ᵥ (W - ∑ a, y a • Ev a)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 => hsp y ?_)
    exact sub_eq_zero.1 (hNO.eq_zero _ h0)
  have hWf : ∀ i : K →+* K, Aut j i → vmap i W = W := fun i hi => funext fun b => hi.2 (w b)
  have hEf : ∀ i : K →+* K, Aut j i → ∀ a : Fin l, vmap i (Ev a) = Ev a :=
    fun i hi a => funext fun b => hi.2 (e a b)
  have hzc : ∀ ρ : K, ‖ρ‖ = ‖fi *ᵥ (W - ∑ a, y a • Ev a)‖ →
      ‖ρ⁻¹ • (fi *ᵥ (W - ∑ a, y a • Ev a))‖ ≤ 1 := by
    intro ρ hρn
    rw [norm_smul, norm_inv, hρn, inv_mul_cancel₀ hr.ne']
  have hρ0 : ∀ ρ : K, ‖ρ‖ = ‖fi *ᵥ (W - ∑ a, y a • Ev a)‖ → ρ ≠ 0 := by
    intro ρ hρn h0
    rw [h0, norm_zero] at hρn
    exact hr.ne hρn
  obtain ⟨ρ, hρn⟩ := hBig.full _ hr
  obtain ⟨⟨T1, hT1⟩, -⟩ := core j hR f fi hff H1 H2 W Ev hWf hEf y ρ (hρ0 ρ hρn) (hzc ρ hρn)
    (orth fi W Ev y ρ (hρ0 ρ hρn) hONv hy' hρn)
  obtain ⟨ρ₀, hρ₀⟩ := h1 E K j ρ T1 hBig hR hT1
  have hρ₀n : ‖j ρ₀‖ = ‖fi *ᵥ (W - ∑ a, y a • Ev a)‖ := hρ₀.trans hρn
  have hj0 : j ρ₀ ≠ 0 := hρ0 _ hρ₀n
  obtain ⟨-, hc2⟩ := core j hR f fi hff H1 H2 W Ev hWf hEf y (j ρ₀) hj0 (hzc _ hρ₀n)
    (orth fi W Ev y _ hj0 hONv hy' hρ₀n)
  have hb : ∀ a : Fin l, ∃ b : E, ‖y a / j ρ₀ - j b‖ ≤ 1 := by
    intro a
    obtain ⟨T2, hT2⟩ := hc2 a
    refine h2 E K j (y a / j ρ₀) 1 (T2.image Neg.neg) hBig hR one_pos (fun i hi => ?_)
    obtain ⟨t, ht, hlt⟩ := hT2 i hi
    refine ⟨-t, Finset.mem_image_of_mem _ ht, ?_⟩
    have hij : i (j ρ₀) = j ρ₀ := hi.2 ρ₀
    have h4 : (i (y a / j ρ₀) - y a / j ρ₀) ^ 1 - -t = -((y a - i (y a)) / i (j ρ₀) - t) := by
      rw [pow_one, map_div₀, hij]
      ring
    rw [h4, norm_neg]
    exact hlt
  choose b hb using hb
  refine ⟨fun a => ρ₀ * b a, ρ₀, le_antisymm ?_ ?_, fun y' => hρ₀n.trans_le (hy' y')⟩
  · beta_reduce
    have hd : W - ∑ a, j (ρ₀ * b a) • Ev a =
        (W - ∑ a, y a • Ev a) + ∑ a, (y a - j (ρ₀ * b a)) • Ev a := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    rw [hd, Matrix.mulVec_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hρ₀n.ge ?_)
    refine (hONv fun a => y a - j (ρ₀ * b a)).le.trans ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_
    have h5 : y a - j (ρ₀ * b a) = j ρ₀ * (y a / j ρ₀ - j (b a)) := by
      rw [map_mul]
      field_simp
    rw [h5, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb a)
  · exact hρ₀n.le.trans (hy' _)

theorem descentModP_of_bestApproximation (hB : BestApproximationExistence) (hO : OrthonormalBasisExistence) (h1 : ResidueSurjectiveFieldStep) (h2 : AutomorphismMovesOffFiniteSet) : DescentModP := by
  intro E _ _ K _ j h f fi hBig hR hff H H2
  have := hBig.ultra
  have hff' : fi * f = 1 := mul_eq_one_comm.1 hff
  obtain ⟨e, he⟩ := hO E K j h (fun x => ‖fi *ᵥ x‖) (normOn_inv f fi hff)
    (fun l e w hON hsp => step hB h1 h2 j hBig hR f fi hff (fun i hi => (H i hi).1) H2 e w hON hsp)
  have hM : ∀ x : Fin h → K, ‖(fi * e.map j) *ᵥ x‖ = ‖x‖ := fun x => by
    rw [← Matrix.mulVec_mulVec]
    exact he x
  have hdet : (fi * e.map j).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h6 := hM v
    rw [hv0, norm_zero] at h6
    exact hv (norm_eq_zero.1 h6.symm)
  have hdete : e.det ≠ 0 := by
    intro h0
    apply hdet
    rw [Matrix.det_mul]
    have h7 : (e.map j).det = j e.det := (RingHom.map_det j e).symm
    rw [h7, h0, map_zero, mul_zero]
  have hei : e * e⁻¹ = 1 := Matrix.mul_nonsing_inv e (isUnit_iff_ne_zero.2 hdete)
  refine ⟨e, e⁻¹, hei, intF_of_le _ fun x => (hM x).le, intF_of_le _ fun x => ?_⟩
  have h3 : (fi * e.map j) * (e⁻¹.map j * f) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (e.map j), ← Matrix.map_mul, hei,
      Matrix.map_one _ (map_zero j) (map_one j), Matrix.one_mul, hff']
  have h8 := hM ((e⁻¹.map j * f) *ᵥ x)
  rw [Matrix.mulVec_mulVec, h3, Matrix.one_mulVec] at h8
  exact h8.symm.le

end
end AbsoluteGrothendieck.WittFrames.De
