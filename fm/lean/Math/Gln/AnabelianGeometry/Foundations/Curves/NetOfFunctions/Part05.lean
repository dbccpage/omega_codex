import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.Part04
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.TangentReduction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

namespace PadicSections
namespace G

open PadicSections.B MvPolynomial

section Val

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_aeval_sub_eval_lt_one₂ (V : ValuationSubring F) (hV : ∀ a : k, algebraMap k F a ∈ V)
    (w : Fin 3 → F) (t : Fin 3 → k) (hw : ∀ i, V.valuation (w i - algebraMap k F (t i)) < 1)
    (G : MvPolynomial (Fin 3) k) :
    V.valuation (aeval w G) ≤ 1 ∧ V.valuation (aeval w G - algebraMap k F (eval t G)) < 1 := by
  have hc : ∀ a : k, V.valuation (algebraMap k F a) ≤ 1 :=
    fun a => (V.valuation_le_one_iff _).2 (hV a)
  have hwi : ∀ i, V.valuation (w i) ≤ 1 := by
    intro i
    have : w i = (w i - algebraMap k F (t i)) + algebraMap k F (t i) := by ring
    rw [this]
    exact (V.valuation.map_add _ _).trans (max_le (le_of_lt (hw i)) (hc _))
  refine MvPolynomial.induction_on (motive := fun G => V.valuation (aeval w G) ≤ 1 ∧
    V.valuation (aeval w G - algebraMap k F (eval t G)) < 1) G ?_ ?_ ?_
  · intro a
    refine ⟨by simpa using hc a, ?_⟩
    simp
  · rintro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    refine ⟨?_, ?_⟩
    · rw [map_add]
      exact (V.valuation.map_add _ _).trans (max_le hp1 hq1)
    · have : aeval w (p + q) - algebraMap k F (eval t (p + q)) =
          (aeval w p - algebraMap k F (eval t p)) + (aeval w q - algebraMap k F (eval t q)) := by
        simp only [map_add]; ring
      rw [this]
      exact V.valuation.map_add_lt hp2 hq2
  · rintro p i ⟨hp1, hp2⟩
    refine ⟨?_, ?_⟩
    · rw [map_mul, aeval_X, map_mul]
      exact (mul_le_of_le_one_left' hp1).trans (hwi i)
    · have : aeval w (p * X i) - algebraMap k F (eval t (p * X i)) =
          aeval w p * (w i - algebraMap k F (t i)) +
            (aeval w p - algebraMap k F (eval t p)) * algebraMap k F (t i) := by
        simp only [map_mul, aeval_X, eval_X]; ring
      rw [this]
      refine V.valuation.map_add_lt ?_ ?_
      · rw [map_mul]; exact (mul_le_of_le_one_left' hp1).trans_lt (hw i)
      · rw [map_mul]; exact (mul_le_of_le_one_right' (hc _)).trans_lt hp2

theorem valuation_algebraMap_eq_one_of_forall_mem {V : ValuationSubring F} (hV : ∀ a : k, algebraMap k F a ∈ V) {a : k}
    (ha : a ≠ 0) : V.valuation (algebraMap k F a) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hV a)
  have h2 := (V.valuation_le_one_iff _).2 (hV a⁻¹)
  have hm : V.valuation (algebraMap k F a) * V.valuation (algebraMap k F a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  by_contra hne
  have hlt := lt_of_le_of_ne h1 hne
  have := (mul_le_of_le_one_right' h2).trans_lt hlt
  rw [hm] at this
  exact lt_irrefl _ this

theorem finite_places_valuation_ne_one₄ [IsAlgClosed k] (hF : IsFunField k F) {f : F} (hf : f ≠ 0) :
    {x : HPlace k F | x.1.valuation f ≠ 1}.Finite := by
  obtain ⟨D, hD⟩ := PadicSections.K.exists_isDivOf_of_ne_zero₃ hF hf
  refine D.support.finite_toSet.subset fun x hx => ?_
  simp only [Set.mem_setOf_eq] at hx
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  obtain ⟨t, ht⟩ := PadicSections.K.exists_isUnif_of_isFunField₄ hF x
  exact hx (by rw [hD x t ht, h0, zpow_zero])

theorem aeval_mul_eq_pow_mul_of_isHomogeneous (c : Fin 3 → F) {G : MvPolynomial (Fin 3) k} {n : ℕ} (hG : G.IsHomogeneous n)
    (μ : F) : aeval (fun i => μ * c i) G = μ ^ n * aeval c G := by
  have h := congrArg (MvPolynomial.eval (fun _ : Fin 1 => μ)) (lineRestrictionHom_hom c hG)
  have e : ((MvPolynomial.aeval (fun _ : Fin 1 => μ) : MvPolynomial (Fin 1) F →ₐ[F] F).restrictScalars k).comp
      (LineRestrictionHom c) = aeval (fun i => μ * c i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [LineRestrictionHom, mul_comm]
  have e2 := congrArg (fun φ => φ G) e
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at e2
  rw [← e2]
  change (MvPolynomial.eval fun _ : Fin 1 => μ) (LineRestrictionHom c G) = _
  rw [h, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow, MvPolynomial.eval_X,
    mul_comm]

end Val

theorem homogeneousDualFormProperty_holds (k F : Type) [Field k] [Field F] [Algebra k F] (p : ℕ) :
    HomogeneousDualFormProperty k F p := by
  intro y g Z B0 W δ De H hG hδ hDh hiff
  obtain ⟨d, hd⟩ := hDh
  have hk : IsAlgClosed k := H.2.1
  have hFF : IsFunField k F := H.1
  have hK := tangentReducesToDualPoint_holds k F p y g Z B0 W δ H hG hδ
  set c : Fin 3 → F := ![-(g - y * δ g), -(δ g), 1] with hc
  have hDc : aeval c De = 0 := (hiff De ⟨d, hd⟩).2 dvd_rfl
  constructor
  · intro x t ht
    obtain ⟨μ, hμ⟩ := hK x t ht
    have h := (valuation_aeval_sub_eval_lt_one₂ x.1 x.2.1 (fun i => μ * c i) t hμ De).2
    rw [aeval_mul_eq_pow_mul_of_isHomogeneous c hd μ, hDc, mul_zero, zero_sub, Valuation.map_neg] at h
    by_contra hne
    rw [valuation_algebraMap_eq_one_of_forall_mem x.2.1 hne] at h
    exact lt_irrefl _ h
  · rintro G ⟨n, hn⟩ hinf
    apply (hiff G ⟨n, hn⟩).1
    by_contra hne
    apply hinf
    have hfin : ∀ f : F, {x : HPlace k F | 1 < x.1.valuation f}.Finite := by
      intro f
      by_cases hf : f = 0
      · simp [hf]
      · exact (finite_places_valuation_ne_one₄ hFF hf).subset fun x hx => ne_of_gt hx
    refine ((hfin (c 0)).union ((hfin (c 1)).union (finite_places_valuation_ne_one₄ hFF hne))).subset ?_
    rintro x ⟨t, ht, hGt⟩
    obtain ⟨μ, hμ⟩ := hK x t ht
    by_contra hx
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, not_not] at hx
    obtain ⟨h0, h1, h2⟩ := hx
    have hci : ∀ i, x.1.valuation (c i) ≤ 1 := by
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · simp [hc]
    have hcon := fun a : k => (x.1.valuation_le_one_iff (algebraMap k F a)).2 (x.2.1 a)
    have hμ1 : x.1.valuation μ ≤ 1 := by
      have e : μ = (μ * c 2 - algebraMap k F (t 2)) + algebraMap k F (t 2) := by simp [hc]
      rw [e]
      exact (x.1.valuation.map_add _ _).trans (max_le (le_of_lt (hμ 2)) (hcon _))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ht.1
    have hμc : x.1.valuation (μ * c i) = 1 := by
      have hT := valuation_algebraMap_eq_one_of_forall_mem x.2.1 hi
      rw [← hT]
      apply Valuation.map_eq_of_sub_lt
      rw [hT]
      exact hμ i
    have hμ1' : x.1.valuation μ = 1 := by
      refine le_antisymm hμ1 ?_
      by_contra hlt
      push_neg at hlt
      rw [map_mul] at hμc
      have := (mul_le_of_le_one_right' (hci i)).trans_lt hlt
      rw [hμc] at this
      exact lt_irrefl _ this
    have h := (valuation_aeval_sub_eval_lt_one₂ x.1 x.2.1 (fun i => μ * c i) t hμ G).2
    rw [aeval_mul_eq_pow_mul_of_isHomogeneous c hn μ, hGt, map_zero, sub_zero, map_mul, map_pow, hμ1', one_pow, one_mul,
      h2] at h
    exact lt_irrefl _ h

end G
end PadicSections
