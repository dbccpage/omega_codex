import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.Saturation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.DerivationKernel

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
variable {q : ℕ} [Fact q.Prime] {E : Type} [NormedCommRing E] [IsUltrametricDist E] [NormedAlgebra ℚ_[q] E] {g : ℕ}

structure Pw (q : ℕ) (d : Fin g → Derivation ℤ E E) (ph : Fin g → E) (S R : Subring E) : Prop where
  dis : Dis q E
  bd : ∀ k x, ‖d k x‖ ≤ ‖x‖
  hS : ∀ k, ∀ x ∈ S, d k x = 0
  hp : ∀ k l, d k (ph l) = if k = l then -1 else 0
  pr : AdicSubringCondition q R
  le : R ≤ Subring.closure ((S : Set E) ∪ Set.range ph)
  sr : S ≤ R
  mem : ∀ k, ph k ∈ R

variable {d : Fin g → Derivation ℤ E E} {ph : Fin g → E} {S R B : Subring E} (h : Pw q d ph S R)

theorem coef_q {T : Type} [CommRing T] (k m : ℕ) (P : MvPolynomial (Fin g) T) (a) : ((k : MvPolynomial (Fin g) T) ^ m * P).coeff a = k ^ m * P.coeff a := by
  rw [← map_natCast (C : T →+* MvPolynomial (Fin g) T), ← map_pow, coeff_C_mul]

include h
omit [IsUltrametricDist E] in
theorem Pw.div (P : MvPolynomial (Fin g) S) (hP : ‖ev S ph P‖ < 1) : (q : MvPolynomial (Fin g) S) ∣ P := by
  obtain ⟨y, hy, h1⟩ := h.pr.2 _ (ev_mem R ph h.mem P fun a => h.sr (P.coeff a).2) hP
  obtain ⟨P', -, rfl⟩ := ex_poly le_rfl ph (h.le hy)
  refine ⟨P', sub_eq_zero.1 (MvPolynomial.ext _ _ fun a => Subtype.ext ?_)⟩
  exact coef_mem h.hS h.hp ⊥ (fun k x hx => by rw [Ideal.mem_bot.1 hx, map_zero]; rfl)
    (fun N x hx => eq_zero_of_natCast_mul_eq_zero q N.succ_ne_zero (by simpa using hx)) (P - q * P') (by rw [map_sub, map_mul, map_natCast, h1, sub_self]; rfl) a

omit [IsUltrametricDist E] in
theorem Pw.coef (P : MvPolynomial (Fin g) S) (a) : ‖((P.coeff a : S) : E)‖ ≤ ‖ev S ph P‖ := by
  refine h.dis.le (h.pr.1 _ (ev_mem R ph h.mem P fun a => h.sr (P.coeff a).2)) fun m hm => ?_
  obtain ⟨P', rfl⟩ := dvd_pow_of _ h.div m P hm
  rw [coef_q]
  exact le_of_dvd S.subtype (fun x => h.pr.1 _ (h.sr x.2)) (dvd_mul_right _ _)

omit [IsUltrametricDist E] in
theorem Pw.prG (hB : B ≤ S) (pB : AdicSubringCondition q B) : AdicSubringCondition q (Subring.closure ((B : Set E) ∪ Set.range ph)) := by
  refine ⟨fun x hx => h.pr.1 x (Subring.closure_le.2 ?_ hx), fun x hx h1 => ?_⟩
  · rintro y (hy | ⟨k, rfl⟩)
    exacts [h.sr (hB hy), h.mem k]
  · obtain ⟨P, h2, rfl⟩ := ex_poly hB ph hx
    have h3 := fun a => pB.2 _ (h2 a) ((h.coef P a).trans_lt h1)
    obtain ⟨P', rfl⟩ := h.div P h1
    refine ⟨ev S ph P', ev_mem _ ph (fun k => Subring.subset_closure (.inr ⟨k, rfl⟩)) _ fun a => Subring.subset_closure (.inl ?_),
      by rw [map_mul, map_natCast]⟩
    obtain ⟨y, hy, h4⟩ := h3 a
    have h5 := coef_q q 1 P' a
    rw [pow_one, pow_one] at h5
    rw [h5] at h4
    have h6 : ((P'.coeff a : S) : E) = y := eq_of_natCast_mul_eq (q := q) (by simpa using h4)
    exact h6 ▸ hy

theorem Pw.const (hB : B ≤ S) {x : E} (hx : x ∈ (Subring.closure ((B : Set E) ∪ Set.range ph)).topologicalClosure)
    (h0 : ∀ k, d k x = 0) : x ∈ B.topologicalClosure := by
  have key : ∀ ε > (0 : ℝ), ∃ y ∈ B, ‖x - y‖ ≤ ε := by
    intro ε hε
    obtain ⟨y, hy, h1⟩ := near_of_cl hx hε
    obtain ⟨P, h2, rfl⟩ := ex_poly hB ph hy
    have h3 : ‖ev S ph P - (P.coeff 0 : S)‖ ≤ ε := ev_sub S ph (cb E ε hε.le) P fun a ha => by
      obtain ⟨k, b, rfl⟩ := ex_succ ha
      have hc : 0 < ‖((b k + 1 : ℕ) : ℚ_[q])‖ := norm_pos_iff.2 (by exact_mod_cast (b k).succ_ne_zero)
      obtain ⟨y', hy', h4⟩ := near_of_cl hx (lt_min hε (mul_pos hc hε))
      obtain ⟨P', -, rfl⟩ := ex_poly hB ph hy'
      have h5 := h.coef (pderiv k P') b
      have h6 := h.bd k (x - ev S ph P')
      rw [map_sub, h0, d_ev h.hS h.hp, zero_sub, neg_neg] at h6
      have h7 : (((pderiv k P').coeff b : S) : E) = ((b k + 1 : ℕ) : ℚ_[q]) • ((P'.coeff (b + Finsupp.single k 1) : S) : E) := by
        rw [coeff_pderiv, Algebra.smul_def, map_natCast, mul_comm]; simp
      rw [h7, norm_smul] at h5
      have h8 := lt_of_mul_lt_mul_left ((h5.trans h6).trans_lt (h4.trans_le (min_le_right _ _))) hc.le
      have h9 := h.coef (P - P') (b + Finsupp.single k 1)
      have h10 := ultrametric_norm_sub_lt₇ (h4.trans_le (min_le_left _ _)) h1
      rw [sub_sub_sub_cancel_left, ← map_sub] at h10
      have h11 := ultrametric_norm_add_lt₉ (h9.trans_lt h10) h8
      rw [coeff_sub, AddSubgroupClass.coe_sub, sub_add_cancel] at h11
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (h.pr.1 _ (prod_mem fun i _ => pow_mem (h.mem i) _))).trans h11.le)
    exact ⟨_, h2 0, by simpa using ultrametric_norm_add_le₁₀ h1.le h3⟩
  refine cl_of_near fun ε hε => ?_
  obtain ⟨y, hy, h1⟩ := key _ (half_pos hε)
  exact ⟨y, hy, h1.trans_lt (half_lt_self hε)⟩

end MumfordTateTateForms.LG.LevelRing.M
