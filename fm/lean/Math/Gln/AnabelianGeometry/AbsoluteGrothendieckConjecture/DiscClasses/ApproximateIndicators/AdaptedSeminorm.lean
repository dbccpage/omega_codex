import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.ApproximateIndicators.ConeForSeminorm

namespace AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem Polynomial
noncomputable section

theorem le_mul_of_forall_lt_le_mul {a s t : ℝ} (ha : 0 ≤ a) (h : ∀ K, t < K → s ≤ a * K) : s ≤ a * t := by
  refine le_of_forall_pos_le_add fun e he => (h (t + e / (a + 1)) (by linarith [div_pos he (by linarith : 0 < a + 1)])).trans ?_
  have : a * (e / (a + 1)) ≤ e := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
  linarith [mul_add a t (e / (a + 1))]

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ : ℝ} {G : Finset CC}
  {V : Type} [AddCommGroup V] [Module CC V]

omit [IsUltrametricDist CC] in
theorem coe_aeval_restrict_apply₂ (A : Module.End CC V) (W : Submodule CC V) (h : ∀ x ∈ W, A x ∈ W) (Q : CC[X]) (x : W) :
    ((aeval (A.restrict h : Module.End CC W) Q x : W) : V) = aeval A Q (x : V) := by
  induction Q using Polynomial.induction_on generalizing x with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add P Q hP hQ => simp [hP, hQ]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval A), Module.End.mul_apply, Module.End.mul_apply, ih]
    simp

theorem exists_adapted_seminorm (hμ : 0 < μ) {B : V → ℝ → Prop} (hB : AbsoluteGrothendieck.DiscClassDeformation.UltrametricBound CC B) (A : Module.End CC V) (K0 : ℝ)
    (h0 : ∀ (P : CC[X]) (B0 : ℝ) (x : V) (K : ℝ), PLe G μ P B0 → B x K → B (aeval A P x) (K0 * B0 * K)) :
    ∃ (W : Submodule CC V) (n : Seminorm CC W) (A' : Module.End CC W) (K1 : ℝ), 0 < K1 ∧
      (∀ x K, B x K → x ∈ W) ∧ (∀ x y : W, n (x + y) ≤ max (n x) (n y)) ∧
      (∀ (Q : CC[X]) (x : W), ((aeval A' Q x : W) : V) = aeval A Q (x : V)) ∧
      (∀ (Q : CC[X]) (B0 : ℝ) (x : W), 0 ≤ B0 → PLe G μ Q B0 → n (aeval A' Q x) ≤ B0 * n x) ∧
      (∀ (x : W) (K : ℝ), n x < K → B x K) ∧ ∀ (x : W) (K : ℝ), 0 ≤ K → B x K → n x ≤ K1 * K := by
  let W : Submodule CC V :=
    { carrier := {x | ∃ K, B x K}
      add_mem' := fun {x y} ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', hB.add _ _ _ (hB.mono _ _ _ hK (le_max_left _ _))
        (hB.mono _ _ _ hK' (le_max_right _ _))⟩
      zero_mem' := ⟨0, hB.zero 0 le_rfl⟩
      smul_mem' := fun c x ⟨K, hK⟩ => ⟨_, hB.smul c x K hK⟩ }
  have hW : ∀ x ∈ W, A x ∈ W := fun x ⟨K, hK⟩ => by
    have := h0 X (∑ g ∈ G, discGaussNorm g μ X) x K ((polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun g hg =>
      Finset.single_le_sum (f := fun g => discGaussNorm g μ X) (fun g _ => discGaussNorm_nonneg₃ hμ _ _) hg) hK
    rw [aeval_X] at this
    exact ⟨_, this⟩
  let S : V → Set ℝ := fun x => {K | 0 ≤ K ∧ ∀ (Q : CC[X]) (B0 : ℝ), 0 ≤ B0 → PLe G μ Q B0 →
    B (aeval A Q x) (B0 * K)}
  have hK1 : 0 < max K0 1 := lt_max_of_lt_right one_pos
  have hS : ∀ x K, 0 ≤ K → B x K → max K0 1 * K ∈ S x := fun x K hK h =>
    ⟨by positivity, fun Q B0 hB0 hQ => hB.mono _ _ _ (h0 Q B0 x K hQ h) (by
      nlinarith [mul_nonneg hB0 hK, le_max_left K0 1])⟩
  have hne : ∀ x : W, (S x).Nonempty := fun ⟨x, K, hK⟩ =>
    ⟨_, hS x (max K 0) (le_max_right _ _) (hB.mono _ _ _ hK (le_max_left _ _))⟩
  have hle : ∀ x K, K ∈ S x → sInf (S x) ≤ K := fun x K h => csInf_le ⟨0, fun K hK => hK.1⟩ h
  have hlt : ∀ (x : W) K, sInf (S x) < K → K ∈ S x := fun x K h => by
    obtain ⟨K', h1, h2⟩ := exists_lt_of_csInf_lt (hne x) h
    exact ⟨h1.1.trans h2.le, fun Q B0 hB0 hQ => hB.mono _ _ _ (h1.2 Q B0 hB0 hQ) (by gcongr)⟩
  have hnn : ∀ x : W, 0 ≤ sInf (S x) := fun x => le_csInf (hne x) fun K hK => hK.1
  have hu : ∀ x y : W, sInf (S (x + y : W)) ≤ max (sInf (S x)) (sInf (S y)) := fun x y =>
    le_of_forall_gt_imp_ge_of_dense fun K hK => by
      have h1 := hlt x K (lt_of_le_of_lt (le_max_left _ _) hK)
      have h2 := hlt y K (lt_of_le_of_lt (le_max_right _ _) hK)
      refine hle _ K ⟨h1.1, fun Q B0 hB0 hQ => ?_⟩
      rw [Submodule.coe_add, map_add]
      exact hB.add _ _ _ (h1.2 Q B0 hB0 hQ) (h2.2 Q B0 hB0 hQ)
  let n : Seminorm CC W := Seminorm.ofSMulLE (fun x => sInf (S x))
    (le_antisymm (by simpa using hle 0 _ (hS 0 0 le_rfl (hB.zero 0 le_rfl))) (hnn 0))
    (fun x y => (hu x y).trans (max_le (by linarith [hnn y]) (by linarith [hnn x])))
    (fun c x => le_mul_of_forall_lt_le_mul (norm_nonneg c) fun K hK => by
      have h1 := hlt x K hK
      refine hle _ _ ⟨mul_nonneg (norm_nonneg c) h1.1, fun Q B0 hB0 hQ => ?_⟩
      rw [Submodule.coe_smul, map_smul, mul_left_comm]
      exact hB.smul _ _ _ (h1.2 Q B0 hB0 hQ))
  refine ⟨W, n, A.restrict hW, max K0 1, hK1, fun x K h => ⟨K, h⟩, hu, coe_aeval_restrict_apply₂ A W hW,
    fun Q B0 x hB0 hQ => ?_, fun x K h => ?_, fun x K hK h => hle _ _ (hS x K hK h)⟩
  · refine le_mul_of_forall_lt_le_mul hB0 fun K hK => ?_
    have h1 := hlt x K hK
    refine hle _ _ ⟨mul_nonneg hB0 h1.1, fun Q' B1 hB1 hQ' => ?_⟩
    rw [coe_aeval_restrict_apply₂, ← Module.End.mul_apply, ← map_mul, ← mul_assoc]
    refine h1.2 _ _ (mul_nonneg hB1 hB0) ((polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun g hg => ?_)
    rw [discGaussNorm_mul₂ hμ]
    exact mul_le_mul ((polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).1 hQ' g hg) ((polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).1 hQ g hg)
      (discGaussNorm_nonneg₃ hμ _ _) hB1
  · simpa using (hlt x K h).2 1 1 zero_le_one
      ((polyBoundOnDiscs_iff_forall_discGaussNorm_le hμ _ _ _).2 fun g _ => (discGaussNorm_one hμ g).le)

end
end AbsoluteGrothendieck.DiscClassDeformation.ApproximateIndicators
