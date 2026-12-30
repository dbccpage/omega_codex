import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.TwistedWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.Families

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation GeneralLinearForms.Proofs₂.MirabolicTowerConvergence GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

open GeneralLinearForms.Proofs₂.UnipotentFamily

theorem fam_tr {T : Finset (Pl k)} {c : k} {W : G k n → ℂ} (hW : Fam T c W) (z : G k n) : Fam T c fun x => W (x * z) :=
  ⟨fun g h e0 e => hW.1 _ _ (by rw [map_mul, map_mul, e0]) fun v hv => by rw [map_mul, map_mul, e v hv],
    fun y g hy hT => by
      show W (y * g * z) = _ * W (g * z)
      rw [mul_assoc]; exact hW.2 y _ hy hT⟩

theorem ne (hB : St_base) (T : Finset (Pl k)) (W : G k (m + 1) → ℂ) (a : G k m → ℂ)
    (hW : Fam T 1 W) (ha : IsWhittakerWeight T a) : IsUnipotentEquivariant₃ 1 (rs W a) := by
  intro y g hy
  have hc := hB.cmp k m
  have hb := hB.bas k
  have hM := hB.mat (Ad k) m
  have hM1 := hB.mat (Ad k) (m + 1)
  obtain ⟨y1, e0, e1⟩ := hc.ex 1 (fun v => if v ∈ T then gv v y else 1) (by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with v hv
    rw [if_neg (by simpa using hv)]; exact one_mem _)
  have u1 : Uni y1 := uni_cmp hb (by rw [e0]; exact uni_one) (fun v => by
    rw [e1]; split_ifs; exacts [uni_map _ hy, uni_one])
  obtain ⟨y2, ey⟩ : ∃ y2, y = y1 * y2 := ⟨y1⁻¹ * y, by simp⟩
  subst ey
  have u2 : Uni y2 := by
    have : y2 = y1⁻¹ * (y1 * y2) := by simp
    rw [this]
    exact (hM.z0 _).1.2 ((hM.qs 0).2.1 _ _ ((hM.qs 0).2.2 _ ((hM.z0 _).1.1 u1)) ((hM.z0 _).1.1 hy))
  have t2 : ∀ v ∈ T, gv v y2 = 1 := by
    intro v hv
    have := e1 v
    rw [if_pos hv, map_mul] at this
    exact mul_left_cancel (a := gv v y1) (by rw [mul_one]; exact this.symm)
  have on1 : IsTrivialOffPlaces T y1 := ⟨e0, fun v hv => by rw [e1, if_neg (by simpa using hv)]⟩
  have A : a (y1 * y2 * g) = psi (sup 0 y1) * a g := by
    rw [← ha.typ y1 g u1 on1]; apply ha.dep; intro v hv
    rw [map_mul, map_mul, map_mul, t2 v hv, mul_one]
  have gu0 : ∀ x : G k m, glInfiniteComponent (up m.le_succ x) = up m.le_succ (glInfiniteComponent x) := (hM1.map _ pinf).2.1 m _
  have guv : ∀ v (x : G k m), gv v (up m.le_succ x) = up m.le_succ (gv v x) := fun v => (hM1.map _ (pv v)).2.1 m _
  have B : W (up m.le_succ (y1 * y2 * g)) = psi (algebraMap k _ 1 * sup 0 y2) * W (up m.le_succ g) := by
    have := hW.2 (up m.le_succ y2) (up m.le_succ g)
      ((hM1.z0 _).2.1.2 ((hM1.up m _ y2).2.2.1 0 ((hM.z0 _).2.1.1 u2))) (fun v hv => by rw [guv, t2 v hv, map_one])
    rw [(hM1.up m _ y2).2.2.2.1 0] at this
    rw [← this]
    apply hW.1
    · simp only [map_mul, gu0, e0, map_one, one_mul]
    · intro v hv
      have e1' : gv v y1 = 1 := on1.2 v (by simpa using hv)
      simp only [map_mul, guv, e1', map_one, one_mul]
  show W (up m.le_succ (y1 * y2 * g)) * a (y1 * y2 * g) = _ * (W (up m.le_succ g) * a g)
  rw [A, B, hM.sup 0 y1 y2 u1 u2, map_one, one_mul, one_mul, (hB.psi k).1]; ring

theorem term (hb : St_base) {T : Finset (Pl k)} {a : G k m → ℂ} {W : G k (m + 1) → ℂ} (ha : IsWhittakerWeight T a) (hW : Fam T 1 W) {h₁ : G k m}
    {b : Fin m → Ad k} (hbb : ∀ i, pinf (b i) = 0 ∧ ∀ v ∉ T, pv v (b i) = 0) (ν₁ : GL (Fin m) k) (β : Fin m → k) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ h, a (h * h₁) ≠ 0 → ∀ v ∈ T, ∀ i, ‖RankinSelbergDefinitions.lastRow₄ (gv v h) i‖ ≤ C) {Ma : (Ad k)ˣ} (hMa : Lev (↑T) Ma a)
    (hν : Cong T Ma (h₁⁻¹ * rat ν₁)) (hβ : ∀ i, ∀ v ∈ T, ‖pv v (b i) - pv v (ra β i)‖ ≤ C⁻¹) (y : G k (m + 1)) (γ : GL (Fin m) k) :
    W (up m.le_succ (rat γ) * y) * mirabolicTwistedWeight a h₁ b (rat γ) =
      W (up m.le_succ (rat (γ * ν₁)) * ((rat (col m β * up m.le_succ ν₁))⁻¹ * y)) * a (rat (γ * ν₁)) := by
  have hA := hb.mat (Ad k) (m + 1)
  have ea : a (rat (γ * ν₁)) = a (rat γ * h₁) := by
    obtain ⟨κ, hκ1, hκ2⟩ := exists_adelicGL_truncation (hb.cmp k m) T (h₁⁻¹ * rat ν₁)
    rw [← hMa κ (rat γ * h₁) (near_of T Ma κ hκ1 (fun v hv => by rw [hκ2]; exact if_neg fun h => hv h)
      fun v hv => by rw [hκ2, if_pos hv]; exact hν v hv)]
    refine ha.dep _ _ fun v hv => ?_
    rw [map_mul, map_mul, map_mul (gv v) _ κ, hκ2, if_pos hv, map_mul, map_mul, map_inv]
    group
  choose βT hT1 hT2 using fun i => exists_adele_truncation (hb.bas k) T (ra β i)
  have eg : up m.le_succ (rat (γ * ν₁)) * ((rat (col m β * up m.le_succ ν₁))⁻¹ * y) =
      col m ((rat γ).val *ᵥ (-ra β)) * (up m.le_succ (rat γ) * y) := by
    rw [← mul_assoc (RankinSelbergDefinitions.col m _), ← (hA.cj m m.le_succ (rat γ) (-ra β)).1, ← col_inv, map_mul rat (RankinSelbergDefinitions.col m β), rat_col (hb.mat k (m + 1)),
      rat_up (hb.mat k (m + 1)), map_mul, map_mul]
    group
  rw [eg, ea, W_col hA hW _ ((rat γ).val *ᵥ (-βT)) ?_ ?_]
  · unfold mirabolicTwistedWeight
    by_cases h0 : a (rat γ * h₁) = 0
    · rw [h0]; simp
    have e1 : lastEntry ((rat γ).val *ᵥ (-ra β) - (rat γ).val *ᵥ (-βT)) = RankinSelbergDefinitions.lastRow₄ (rat γ : G k m) ⬝ᵥ (βT - ra β) := by
      rw [← mulVec_sub, lst_mulVec_eq_dotProduct hb, neg_sub_neg]
    have hr : psi (RankinSelbergDefinitions.lastRow₄ (rat γ : G k m) ⬝ᵥ ra β) = 1 := by rw [lastRow_rational_eq (hb.mat k m), rational_dotProduct_eq_algebraMap, (hb.psi k).2.2.2.1]
    have e2 : psi (RankinSelbergDefinitions.lastRow₄ (rat γ : G k m) ⬝ᵥ (βT - ra β)) = psi (RankinSelbergDefinitions.lastRow₄ (rat γ : G k m) ⬝ᵥ βT) := by
      have := (hb.psi k).1 (RankinSelbergDefinitions.lastRow₄ (rat γ : G k m) ⬝ᵥ (βT - ra β)) (RankinSelbergDefinitions.lastRow₄ (rat γ : G k m) ⬝ᵥ ra β)
      rw [← dotProduct_add, sub_add_cancel, hr, mul_one] at this
      exact this.symm
    have s : psi (RankinSelbergDefinitions.lastRow₄ (rat γ : G k m) ⬝ᵥ (b - βT)) = 1 := by
      rw [← lst_mulVec_eq_dotProduct hb]
      refine psi_last_mulVec_eq_one_of_small hb (T := T) _ _ C hC0 (fun i => ?_) (fun i v hv => ?_) (fun i v hv => ?_) (hC _ h0)
      · rw [Pi.sub_apply, map_sub, (hbb i).1, hT1, sub_zero]
      · rw [Pi.sub_apply, map_sub, (hbb i).2 v hv, hT2, if_neg hv, sub_zero]
      · rw [Pi.sub_apply, map_sub, hT2, if_pos hv]; exact hβ i v hv
    have e3 : psi (RankinSelbergDefinitions.lastRow₄ (rat γ : G k m) ⬝ᵥ b) = psi (RankinSelbergDefinitions.lastRow₄ (rat γ : G k m) ⬝ᵥ βT) := by
      have := (hb.psi k).1 (RankinSelbergDefinitions.lastRow₄ (rat γ : G k m) ⬝ᵥ (b - βT)) (RankinSelbergDefinitions.lastRow₄ (rat γ : G k m) ⬝ᵥ βT)
      rw [← dotProduct_add, sub_add_cancel, s, one_mul] at this
      exact this
    rw [map_one, one_mul, e1, e2, lst_mulVec_eq_dotProduct hb, e3]; ring
  · intro i
    rw [mulVec, dotProduct, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, Pi.neg_apply, map_neg, hT1, neg_zero, mul_zero]
  · intro i v
    rw [mulVec, dotProduct, map_sum]
    by_cases hv : v ∈ T
    · rw [if_pos hv, mulVec, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, hT2, if_pos hv]
    · rw [if_neg hv]
      exact Finset.sum_eq_zero fun j _ => by rw [map_mul, Pi.neg_apply, map_neg, hT2, if_neg hv, neg_zero, mul_zero]

end GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates
