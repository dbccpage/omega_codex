import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraMaps.ResidueFieldEmbedding

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.T0 MvPowerSeries Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}
  {K Ψ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra CC K]
  [NontriviallyNormedField Ψ] [NormedAlgebra CC Ψ] {S S' : Fin (m + 1) → Prop} {ρ ρ' : Fin (m + 1) → ℝ}
  {i : Fin (m + 1)}

def phi_sl (i : Fin (m + 1)) (k : ℕ) (f : PS m CC) : PS m CC := fun J => coeff (J + Finsupp.single i k) f

theorem phi_sl_coeff (k : ℕ) (f : PS m CC) (J : Fin (m + 1) →₀ ℕ) :
    coeff J (phi_sl i k f) = coeff (J + Finsupp.single i k) f := rfl

theorem coeff_kill_mul_X_pow (hi : S i) (g : PS m CC) (l : ℕ) (M : Fin (m + 1) →₀ ℕ) :
    coeff M (kill S g * X i ^ l) = if l = M i then coeff (M.erase i) (kill S g) else 0 := by
  classical
  rw [X_pow_eq, coeff_mul_monomial]
  by_cases h : l = M i
  · have e : M - Finsupp.single i l = M.erase i := by
      rw [h]; exact tsub_eq_of_eq_add (Finsupp.erase_add_single i M).symm
    rw [if_pos h, if_pos (by rw [h]; exact Finsupp.single_le_iff.2 le_rfl), e, mul_one]
  · rw [if_neg h]
    split_ifs with h2
    · have h3 : l ≤ M i := Finsupp.single_le_iff.1 h2
      rw [kill_coeff, if_neg, zero_mul]
      intro h4
      have := h4 i hi
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at this
      omega
    · rfl

open Classical in
theorem phi_coeff_sum (hi : S i) (g : (Fin 1 →₀ ℕ) → PS m CC) (s : Finset (Fin 1 →₀ ℕ)) (M : Fin (m + 1) →₀ ℕ) :
    coeff M (∑ I ∈ s, kill S (g I) * X i ^ (I 0)) = if Finsupp.single 0 (M i) ∈ s then
      coeff (M.erase i) (kill S (g (Finsupp.single 0 (M i)))) else 0 := by
  rw [map_sum, ← Finset.sum_ite_eq' s (Finsupp.single 0 (M i)) fun I => coeff (M.erase i) (kill S (g I))]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [coeff_kill_mul_X_pow hi]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]; simp⟩ rfl rfl
  refine Finsupp.ext fun j => ?_
  rw [Fin.fin_one_eq_zero j, h]; simp

theorem phi_w {r : ℝ} (h : Over i r S ρ S' ρ') (hi : ¬ S' i) (hr : ρ' i = r) (hp : ∀ j, 0 < ρ' j)
    (f : PS m CC) (k : ℕ) (J : Fin (m + 1) →₀ ℕ) :
    ‖coeff J (kill S (phi_sl i k f))‖ * J.prod (ρ · ^ ·) * r ^ k ≤
      ‖coeff (J + Finsupp.single i k) (kill S' f)‖ * (J + Finsupp.single i k).prod (ρ' · ^ ·) := by
  classical
  rw [← norm_coeff_kill_mul_prod_congr S h.2.2.1, kill_coeff]
  split_ifs with hJ
  · rw [kill_coeff, if_pos, phi_sl_coeff, polyradius_prod_pow_add₂, Finsupp.prod_single_index (by simp), hr, mul_assoc]
    intro j hj
    have e : j ≠ i := fun e => hi (e ▸ hj)
    simp [hJ j ((h.2.1 j e).1 hj), Finsupp.single_eq_of_ne e]
  · rw [norm_zero, zero_mul, zero_mul]
    exact mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ hp _).le

theorem convergentOnFace_slice {r : ℝ} (h : Over i r S ρ S' ρ') (hi : ¬ S' i) (hr : ρ' i = r) (hp : ∀ j, 0 < ρ' j)
    (hp0 : ∀ j, 0 < ρ j) {f : PS m CC} (hf : Cv S' ρ' f) (k : ℕ) : Cv S ρ (phi_sl i k f) := by
  have hr0 : 0 < r ^ k := pow_pos (hr ▸ hp i) k
  have h1 := (Tendsto.comp hf (add_left_injective (Finsupp.single i k)).tendsto_cofinite).div_const (r ^ k)
  rw [zero_div] at h1
  exact squeeze_zero (fun J => mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ hp0 _).le)
    (fun J => (le_div_iff₀ hr0).2 (phi_w h hi hr hp f k J)) h1

theorem phi_sl_le {r : ℝ} (h : Over i r S ρ S' ρ') (hi : ¬ S' i) (hr : ρ' i = r) (hp : ∀ j, 0 < ρ' j)
    (f : PS m CC) (k : ℕ) {b : ℝ} (hb : 0 ≤ b) (H : ∀ M : Fin (m + 1) →₀ ℕ, k ≤ M i →
      ‖coeff M (kill S' f)‖ * M.prod (ρ' · ^ ·) ≤ b) :
    polyradiusGaussNorm ρ (kill S (phi_sl i k f)) * r ^ k ≤ b := by
  have hr0 : 0 < r ^ k := pow_pos (hr ▸ hp i) k
  rw [← le_div_iff₀ hr0]
  refine polyradiusGaussNorm_le_of_forall_le (div_nonneg hb hr0.le) fun J => (le_div_iff₀ hr0).2 ?_
  exact (phi_w h hi hr hp f k J).trans (H _ (by simp))

theorem phi_sl_tend {r : ℝ} (h : Over i r S ρ S' ρ') (hi : ¬ S' i) (hr : ρ' i = r) (hp : ∀ j, 0 < ρ' j)
    {f : PS m CC} (hf : Cv S' ρ' f) :
    Tendsto (fun I : Fin 1 →₀ ℕ => polyradiusGaussNorm ρ (kill S (phi_sl i (I 0) f)) * r ^ (I 0)) cofinite (𝓝 0) := by
  have inj : Function.Injective fun I : Fin 1 →₀ ℕ => I 0 := fun I J e =>
    Finsupp.ext fun j => by rw [Fin.fin_one_eq_zero j]; exact e
  have := inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at this
  refine Tendsto.comp (g := fun k => polyradiusGaussNorm ρ (kill S (phi_sl i k f)) * r ^ k) ?_ this
  rw [Metric.tendsto_atTop]
  intro ε hε
  have fin := eventually_cofinite.1 (Tendsto.eventually hf (gt_mem_nhds (half_pos hε)))
  refine ⟨fin.toFinset.sup (fun M => M i) + 1, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (polyradiusGaussNorm_nonneg _ _) (pow_pos (hr ▸ hp i) k).le)]
  refine (phi_sl_le h hi hr hp f k (half_pos hε).le fun M hM => ?_).trans_lt (half_lt_self hε)
  by_contra hc
  have := Finset.le_sup (f := fun M : Fin (m + 1) →₀ ℕ => M i)
    (fin.mem_toFinset.2 (show M ∈ _ from fun h1 => hc (le_of_lt h1)))
  omega

end
end AbsoluteGrothendieck.DifferentialModuleFamily
