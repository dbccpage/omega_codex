import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.LevelChange

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTranslateBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

def IsTransversalInvariant (u : Pl k) (n : ℕ) (M : (Ad k)ˣ) (T : Finset (GL (Fin n) (u.adicCompletion k))) : Prop :=
  ∀ Ξ : GL (Fin n) (u.adicCompletion k) → ℂ,
    (∀ κ ∈ KO u n, ∀ y ∈ KO u n, (∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M.val‖) → Ξ (κ * y) = Ξ κ) → ∀ p ∈ KO u n, ∑ κ ∈ T, Ξ (p * κ) = ∑ κ ∈ T, Ξ κ ∧ ∑ κ ∈ T, Ξ (κ * p) = ∑ κ ∈ T, Ξ κ

theorem T_sum (hb : St_bas) (hc : St_cmp) {n : ℕ} {M : (Ad k)ˣ} {T : Finset (GL (Fin n) (u.adicCompletion k))} (hT : IsTransversalInvariant u n M T)
    (Θ : GL (Fin n) (u.adicCompletion k) → ℂ)
    (hΘ : ∀ κ ∈ KO u n, ∀ y ∈ KO u n, (∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M.val‖) → Θ (κ * y) = Θ κ)
    {p : GL (Fin n) (u.adicCompletion k)} (hp : p ∈ KO u n) : ∑ κ ∈ T, Θ (p * κ⁻¹) = ∑ κ ∈ T, Θ κ⁻¹ := by
  have h := (hT (fun κ => Θ κ⁻¹) (fun κ hκ y hy h => by
    show Θ (κ * y)⁻¹ = Θ κ⁻¹
    have e : (κ * y)⁻¹ = κ⁻¹ * (κ * y⁻¹ * κ⁻¹) := by group
    rw [e]
    exact hΘ _ (inv_mem hκ) _ (mul_mem (mul_mem hκ (inv_mem hy)) (inv_mem hκ)) (norm_conj_inv_sub_one_le hb hc (norm_nonneg _) hκ hy h)) p⁻¹ (inv_mem hp)).2
  simpa [_root_.mul_inv_rev] using h

theorem k1_of (M : (Ad k)ˣ) {y : GL (Fin (J + 1)) (u.adicCompletion k)} (hy : y ∈ KO u (J + 1))
    (h : ∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M.val‖) : K1 u M y := ⟨hy, fun b => h _ b⟩

theorem count (hb : St_bas) (hc : St_cmp) {M : (Ad k)ˣ} {T : Finset (GL (Fin (J + 1)) (u.adicCompletion k))} (hT : IsTransversalInvariant u (J + 1) M T)
    (hT1 : ∀ κ ∈ T, κ ∈ KO u (J + 1)) (h0 : ∃ κ ∈ T, ∀ a b, ‖(κ.val - 1) a b‖ ≤ ‖pv u M.val‖) :
    ∃ c₁ : ℕ, 0 < c₁ ∧ ∀ κ ∈ KO u (J + 1), (T.filter fun κ' => K1 u M (κ * κ')).card = c₁ := by
  refine ⟨(T.filter fun κ' => K1 u M κ').card, ?_, fun κ hκ => ?_⟩
  · obtain ⟨κ, hκ, h⟩ := h0
    exact Finset.card_pos.2 ⟨κ, Finset.mem_filter.2 ⟨hκ, k1_of M (hT1 κ hκ) h⟩⟩
  · have h := (hT (fun κ => if K1 u M κ then 1 else 0) (fun κ _ y hy h => by
      have hy1 := k1_of M hy h
      have : K1 u M (κ * y) ↔ K1 u M κ :=
        ⟨fun h' => by simpa using k1_mul hb hc M h' (k1_inv hb hc M hy1), fun h' => k1_mul hb hc M h' hy1⟩
      simp only [this]) κ hκ).1
    apply Nat.cast_injective (R := ℂ)
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    exact h

theorem act_sum {H ι : Type} [Group H] (T : Finset ι) (a : ι → H) (w : ι → ℂ) (F : H → ℂ) (g : H) :
    act (∑ κ ∈ T, Finsupp.single (a κ) (w κ)) F g = ∑ κ ∈ T, w κ * F (g * a κ) := by
  induction T using Finset.induction_on with
  | empty => simp [act]
  | insert κ T hκ ih =>
    rw [Finset.sum_insert hκ, Finset.sum_insert hκ, ← ih, ← act_single]
    unfold act
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem supp_sum {H ι : Type} (T : Finset ι) (a : ι → H) (w : ι → ℂ) :
    ∀ y ∈ (∑ κ ∈ T, Finsupp.single (a κ) (w κ)).support, ∃ κ ∈ T, y = a κ := by
  intro y hy
  by_contra hn
  push Not at hn
  rw [Finsupp.mem_support_iff] at hy
  apply hy
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun κ hκ => Finsupp.single_eq_of_ne (hn κ hκ)

def mu (T : Finset (GL (Fin (J + 1)) (u.adicCompletion k))) (c : k) (ϖ : (u.adicCompletion k)ˣ) (x : Fin (J + 1) → u.adicCompletion k) (j : ℤ) :
    G k (J + 1) →₀ ℂ := ∑ κ ∈ T, Finsupp.single (finitePlaceEmbedding u κ⁻¹) (chi c ϖ x j κ⁻¹)

theorem act_mu (T : Finset (GL (Fin (J + 1)) (u.adicCompletion k))) (c : k) (ϖ : (u.adicCompletion k)ˣ) (x : Fin (J + 1) → u.adicCompletion k) (j : ℤ)
    (F : G k (J + 1) → ℂ) (g : G k (J + 1)) : act (mu T c ϖ x j) F g = ∑ κ ∈ T, chi c ϖ x j κ⁻¹ * F (g * finitePlaceEmbedding u κ⁻¹) :=
  act_sum T _ _ F g

structure TransversalLocalData (c : k) (ϖ : (u.adicCompletion k)ˣ) (x : Fin (J + 1) → u.adicCompletion k) (X : ℝ) (M' : (Ad k)ˣ)
    (T : Finset (GL (Fin (J + 1)) (u.adicCompletion k))) : Prop where
  K : AdelicBasicFacts
  hU : IsUnramifiedCharacterOff c {u}ᶜ
  hϖ : Unif u ϖ
  hX : 0 ≤ X
  hx : ∀ a, ‖x a‖ ≤ X
  hM : ‖pv u M'.val‖ * X ≤ 1
  hε : ‖pv u M'.val‖ < 1
  hT1 : ∀ κ ∈ T, κ ∈ KO u (J + 1)
  hT : IsTransversalInvariant u (J + 1) M' T

variable {c : k} {ϖ : (u.adicCompletion k)ˣ} {x : Fin (J + 1) → u.adicCompletion k} {X : ℝ} {M' : (Ad k)ˣ}
  {T : Finset (GL (Fin (J + 1)) (u.adicCompletion k))}

theorem tw (D : TransversalLocalData c ϖ x X M' T) {F : G k (J + 1) → ℂ}
    (hF : ∀ y ∈ KO u (J + 1), (∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M'.val‖) → ∀ g, F (g * finitePlaceEmbedding u y) = F g)
    {j : ℤ} (hj : 0 ≤ j) (g : G k (J + 1)) {p : GL (Fin (J + 1)) (u.adicCompletion k)} (hp : p ∈ KO u (J + 1)) :
    ∑ κ ∈ T, chi c ϖ x j (p * κ⁻¹) * F (g * finitePlaceEmbedding u (p * κ⁻¹)) = ∑ κ ∈ T, chi c ϖ x j κ⁻¹ * F (g * finitePlaceEmbedding u κ⁻¹) :=
  T_sum D.K.bas D.K.cmp D.hT (fun κ => chi c ϖ x j κ * F (g * finitePlaceEmbedding u κ)) (fun κ hκ y hy h => by
    show chi c ϖ x j (κ * y) * F (g * finitePlaceEmbedding u (κ * y)) = _
    rw [chi_right D.K D.hU D.hϖ D.hX D.hx (norm_nonneg _) D.hM hj hκ h, map_mul, ← mul_assoc, hF y hy h]) hp

theorem phi_k1 (D : TransversalLocalData c ϖ x X M' T) {F : G k (J + 1) → ℂ}
    (hF : ∀ y ∈ KO u (J + 1), (∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M'.val‖) → ∀ g, F (g * finitePlaceEmbedding u y) = F g)
    {j : ℤ} (hj : 0 ≤ j) (g : G k (J + 1)) {p : GL (Fin (J + 1)) (u.adicCompletion k)} (hp : K1 u M' p) :
    act (mu T c ϖ x j) F (g * finitePlaceEmbedding u p) = act (mu T c ϖ x j) F g := by
  rw [act_mu, act_mu, ← tw D hF hj g hp.1]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [chi_left D.K D.hU D.hϖ D.hX D.hx D.hM hj hp (inv_mem (D.hT1 κ hκ)), map_mul, mul_assoc]

theorem mirahoric_invariant_act_transversalSum (D : TransversalLocalData c ϖ x X M' T) {F : G k (J + 1) → ℂ}
    (hF : ∀ y ∈ KO u (J + 1), (∀ a b, ‖(y.val - 1) a b‖ ≤ ‖pv u M'.val‖) → ∀ g, F (g * finitePlaceEmbedding u y) = F g)
    {j : ℤ} (hj : 0 ≤ j) : K1F u M' (act (mu T c ϖ x j) F) := by
  refine ⟨fun p hp hq g => phi_k1 D hF hj g ⟨hp, fun b => ?_⟩, fun y g hy => ?_⟩
  · rw [Matrix.sub_apply, hq (Fin.last J) b (by simp) (Fin.le_last b), Matrix.one_apply, sub_self, norm_zero]
    exact norm_nonneg _
  · have e : y = finitePlaceEmbedding u (gv u y) := by
      refine (D.K.cmp k _).ext _ _ ?_ fun w => ?_
      · rw [((D.K.cmp k _).jF u _).1]
        exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
      · by_cases hw : w = u
        · subst hw; rw [((D.K.cmp k _).jF w _).2.1]
        · rw [((D.K.cmp k _).jF u _).2.2 w hw]; exact hy.2.1 w hw
    rw [e]
    exact phi_k1 D hF hj g (k1_of M' (hy.2.2 u).1 (hy.2.2 u).2)

end GeneralLinearForms.Proofs₂.WhittakerTranslateBound
