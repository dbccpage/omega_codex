import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.LargeCase
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Z
variable {n g q : ℕ} [Fact q.Prime]

def adj {S : Type} [CommRing S] (T : Mx g S) : Mx g S := -StandardAlternatingMatrix₂ S g * Tᵀ * StandardAlternatingMatrix₂ S g
theorem adj_mul {S : Type} [CommRing S] {T : Mx g S} {c : ℕ} (h : Tᵀ * StandardAlternatingMatrix₂ S g * T = c • StandardAlternatingMatrix₂ S g) : adj T * T = c • 1 := by
  rw [adj, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, h, Matrix.mul_smul, Matrix.neg_mul, symplecticForm_mul_self_eq_neg_one, neg_neg]
theorem standardSymplectic_apply_eq_intCast {S : Type} [CommRing S] (i j) : StandardAlternatingMatrix₂ S g i j = (StandardAlternatingMatrix₂ ℤ g i j : ℤ) := by rw [← symplecticForm_map_intCast (S := S), map_apply]
theorem norm_q : ‖(q : ℂ_[q])‖ = (q : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[q] ℂ_[q]), norm_algebraMap', Padic.norm_p]

def Bd (N : ℕ) (B : ℝ) (M : Mx g (PS n q)) : Prop := ∀ i j d, d.degree ≤ N → ‖MvPowerSeries.coeff d (M i j)‖ ≤ B
theorem Bd.mul {N a b} {M M' : Mx g (PS n q)} (h : Bd N a M) (h' : Bd N b M') (a0 : 0 ≤ a) (b0 : 0 ≤ b) : Bd N (a * b) (M * M') := by
  classical
  intro i j d hd
  rw [mul_apply, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg a0 b0) fun k _ => ?_
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg a0 b0) fun s hs => ?_
  have := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hs)
  rw [map_add] at this
  rw [norm_mul]
  exact mul_le_mul (h _ _ _ (by omega)) (h' _ _ _ (by omega)) (norm_nonneg _) a0
theorem co_C {c : ℂ_[q]} (h : ‖c‖ ≤ 1) (d) : ‖MvPowerSeries.coeff d (MvPowerSeries.C c : PS n q)‖ ≤ 1 := by
  classical
  rw [MvPowerSeries.coeff_C]
  split_ifs <;> simp [h]
theorem bounded_standardSymplectic (N) : Bd N 1 (StandardAlternatingMatrix₂ (PS n q) g) := fun i j d _ => by
  rw [standardSymplectic_apply_eq_intCast, ← map_intCast (MvPowerSeries.C : ℂ_[q] →+* PS n q)]
  exact co_C (IsUltrametricDist.norm_intCast_le_one _ _) d
end Z
open Z

theorem cntRow : CntRow := by
  intro n g q hq J ⟨T, J', s, hs, h, hm, e⟩
  have q1 := hq.out.one_lt
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq.out.pos
  have key : ∀ N : ℕ, Bd N (max 1 N) J := fun N => by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro i j d hd
    by_cases c : d.degree < q
    · exact ((h i j d).2.2.2 c).trans (le_max_left _ _)
    have qN : (q : ℝ) ≤ N := by exact_mod_cast (not_lt.1 c).trans hd
    have b1 : Bd N (N / q) J' := fun i j d hd => by
      by_cases k : ∀ d', d ≠ q • d'
      · rw [(h i j d).2.2.1 k, norm_zero]
        positivity
      push Not at k
      obtain ⟨d, rfl⟩ := k
      rw [map_nsmul, smul_eq_mul] at hd
      rw [(h i j d).2.1, hs]
      refine (ih d.degree (by nlinarith [not_lt.1 c]) i j d le_rfl).trans (max_le ((one_le_div q0).2 qN) ((le_div_iff₀' q0).2 ?_))
      exact_mod_cast hd
    have b2 : Bd N (1 * 1 * 1) (adj T) := (Bd.mul (fun i j d hd => by simpa using bounded_standardSymplectic N i j d hd) (fun i j d _ => (h j i d).1) zero_le_one zero_le_one).mul
      (bounded_standardSymplectic N) (by norm_num) zero_le_one
    have b3 := b2.mul (b1.mul (M' := T.map fun f => MvPowerSeries.C (MvPowerSeries.coeff 0 f)) (fun i j d _ => co_C (h i j 0).1 d) (by positivity) zero_le_one)
      (by norm_num) (by positivity) i j d hd
    rw [← e, ← Matrix.mul_assoc, adj_mul hm, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, map_nsmul, nsmul_eq_mul, norm_mul, norm_q] at b3
    refine le_trans (le_of_mul_le_mul_left (b3.trans_eq ?_) (inv_pos.2 q0)) (le_max_right _ _)
    ring
  intro i j d
  have : (0 : ℝ) ≤ d.degree := Nat.cast_nonneg _
  exact (key _ i j d le_rfl).trans (max_le (by nlinarith) (by nlinarith))

theorem slowJoin : SlowJoin := by
  intro hD hC K₀ n g Φ Z c l _ hS hF z hz
  obtain ⟨C, H⟩ := hD K₀ n g Φ Z c l hS hF z hz
  have := hz.2
  have lg : ∀ x ∈ Φ.fld z, ∃ M, ∀ p [Fact p.Prime] (j : ℂ →+* ℂ_[p]), M < p → ‖j x‖ ≤ 1 := fun x hx => by
    obtain ⟨M, h⟩ := large ⟨x, mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨x, hx⟩ : Φ.fld z)).algHom (Φ.fld z).val)⟩
    exact ⟨M, fun p _ j k => h p (j.comp (algebraMap Qb ℂ)) k⟩
  have m := reg_fld Φ z (Algebra.subset_adjoin (.inr (.inl rfl)))
  obtain ⟨M₁, h1⟩ := lg _ m
  obtain ⟨M₂, h2⟩ := lg _ (inv_mem m)
  choose M h3 using fun i => lg _ (reg_fld Φ z (Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩))))
  refine ⟨C + M₁ + M₂ + Finset.univ.sup M + Φ.b + 1, fun q _ j h => ?_⟩
  have s : Φ.Slow j 2 z := fun d s t => by simpa using hC n g q _ (H q j (by omega)) s t d
  refine ⟨⟨Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hF.b_dvd.2.1) (by omega), fun i => h3 i q j ?_, ?_, 2, s⟩, s⟩
  · exact (Finset.le_sup (Finset.mem_univ i)).trans_lt (by omega)
  · have a := h1 q j (by omega)
    have b := h2 q j (by omega)
    rw [inv_inv] at b
    rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero j).2 (hF.dom.2.2 z hz.1)))] at a
    exact b.antisymm a

end MumfordTateTateForms.LG.LevelRing
