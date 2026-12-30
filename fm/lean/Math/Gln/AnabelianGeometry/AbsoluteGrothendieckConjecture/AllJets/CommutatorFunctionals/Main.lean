import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.CommutatorFunctionals.BinomialSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
open AbsoluteGrothendieck.DepthThreeToAllJets.FiniteOrderOperators MvPolynomial

theorem commutatorFunctionals_of_lowDegreeFormRelations (hT : TensorStep) : FunctionalsProportionalToCommutator := by
  intro G K _ _ _ g b x U ν hg hx hν
  have hD := H_D b x (fun r => (hx r).2.1) fun r => (hx r).2.2
  have hU := binomialProduct_mem x U fun r => (hx r).1
  let π : Equiv.Perm (Fin g × Bool) := Function.Involutive.toPerm (fun r => (r.1, !r.2)) fun r => by simp
  have hπ : ∀ r, π r = (r.1, !r.2) := fun r => rfl
  let ε : Fin g × Bool → K := fun r => if r.2 then 1 else -1
  let ρ : Fin g × Bool → MvPolynomial (Fin g × Bool) K := fun r => C (ε r) * X (π r)
  have hR : ∀ (θ : (G → K) →ₗ[K] K) r, functionalSeriesPart x 0 (θ ∘ₗ relatorCoordinate b r) = 0 ∧
      ∀ n, functionalSeriesPart x (n + 1) (θ ∘ₗ relatorCoordinate b r) = ρ r * functionalSeriesPart x n θ := by
    rintro θ ⟨i, c⟩
    cases c
    · have e : θ ∘ₗ relatorCoordinate b (i, false) = -(θ ∘ₗ generatorDifference b (i, true)) := by simp [relatorCoordinate]
      rw [e]
      simp only [map_neg, (hD θ _).1, (hD θ _).2]
      exact ⟨neg_zero, fun n => by simp [ρ, ε, hπ]⟩
    · have e : θ ∘ₗ relatorCoordinate b (i, true) = θ ∘ₗ generatorDifference b (i, false) := by simp [relatorCoordinate]
      rw [e]
      simp only [(hD θ _).1, (hD θ _).2]
      exact ⟨trivial, fun n => by simp [ρ, ε, hπ]⟩
  have hm : ∀ (θ : (G → K) →ₗ[K] K) r s t, functionalSeriesPart x 0 (θ ∘ₗ curlComponent b r s t) = 0 ∧ ∀ n, functionalSeriesPart x (n + 1) (θ ∘ₗ curlComponent b r s t) =
      ((if t = r then ρ s else 0) - if t = s then ρ r else 0) * functionalSeriesPart x n θ := by
    intro θ r s t
    unfold curlComponent
    rw [LinearMap.comp_sub]
    simp only [map_sub]
    split_ifs <;> simp [(hR θ _).1, (hR θ _).2, sub_mul]
  let ev : (G → K) →ₗ[K] K := LinearMap.proj 1
  have hev : functionalSeriesPart x 0 ev = 1 := by
    ext a
    rw [coeff_functionalSeriesPart, CompatibilityTheory.MvPolynomial.coeff_one]
    by_cases e : a = 0
    · subst e; simp [binomialProduct_zero, ev]
    · rw [if_neg (fun h => e ((Finsupp.degree_eq_zero_iff a).1 h)), if_neg (Ne.symm e)]
  have hP : ∀ r s i j, ev ∘ₗ commutatorValueOperator b r s i j = (ev ∘ₗ generatorDifference b i) ∘ₗ curlComponent b r s j - (ev ∘ₗ generatorDifference b j) ∘ₗ curlComponent b r s i :=
    fun r s i j => rfl
  have key := fun (n : ℕ) (hn : n ≤ 2) => hT K (Fin g × Bool) π ε n (fun r s i j => functionalSeriesPart x n (ν r s i j)) ρ
    (by simp; omega) hn (fun r => ⟨by simp [hπ], by by_cases h : r.2 <;> simp [ε, h], by by_cases h : r.2 <;> simp [ε, hπ, h], rfl⟩)
    (fun r s i j => ⟨H_hom x n _, by
      rw [← add_eq_zero_iff_eq_neg, ← map_add]
      exact functionalSeriesPart_eq_zero x n _ fun a => by rw [LinearMap.add_apply, hν.a1 _ (hU a), neg_add_cancel], by
      rw [← add_eq_zero_iff_eq_neg, ← map_add]
      exact functionalSeriesPart_eq_zero x n _ fun a => by rw [LinearMap.add_apply, hν.a2 _ (hU a), neg_add_cancel]⟩)
    (fun r s t i j => by
      rw [← (hR _ _).2, ← (hR _ _).2, ← (hR _ _).2, ← map_add, ← map_add]
      exact functionalSeriesPart_eq_zero x _ _ fun a => hν.c1 _ (hU a) r s t i j)
    (fun r s i j k => by
      rw [← (hD _ _).2, ← (hD _ _).2, ← (hD _ _).2, ← map_add, ← map_add]
      exact functionalSeriesPart_eq_zero x _ _ fun a => hν.c2 _ (hU a) r s i j k)
    (fun s i j => by
      simp only [← (hD _ _).2]
      rw [← map_sum]
      exact functionalSeriesPart_eq_zero x _ _ fun a => by rw [LinearMap.sum_apply]; exact hν.dv _ (hU a) s i j)
  obtain ⟨κ0, h0, e0⟩ := key 0 (by omega)
  obtain ⟨κ1, h1, e1⟩ := key 1 (by omega)
  obtain ⟨κ, -, e2⟩ := key 2 le_rfl
  obtain rfl : κ0 = 0 := h0.resolve_left (by omega)
  obtain rfl : κ1 = 0 := h1.resolve_left (by omega)
  refine ⟨-κ, fun J S y hS hy r s i j => ?_⟩
  let θ : (G → K) →ₗ[K] K := ν r s i j + κ • (ev ∘ₗ commutatorValueOperator b r s i j)
  have hθ : ∀ n ≤ 2, functionalSeriesPart x n θ = 0 := by
    intro n hn
    simp only [θ, map_add, map_smul, hP, map_sub]
    interval_cases n
    · rw [e0, (hm _ _ _ _).1, (hm _ _ _ _).1]; simp
    · rw [e1, (hm _ _ _ _).2, (hm _ _ _ _).2, (hD _ _).1, (hD _ _).1]; simp
    · rw [e2, (hm _ _ _ _).2, (hm _ _ _ _).2, (hD _ _).2, (hD _ _).2, hev, smul_eq_C_mul]
      simp only [eq_comm (a := i), eq_comm (a := j)]
      split_ifs <;> ring
  have hB : ∀ a : Fin g × Bool →₀ ℕ, a.degree ≤ 2 → θ (binomialProduct₂ x a) = 0 := fun a ha => by
    have := coeff_functionalSeriesPart x a.degree θ a
    rw [hθ _ ha, if_pos rfl] at this
    exact this.symm
  have hx1 : ∀ u, x u = binomialProduct₂ x (Finsupp.single u 1) := fun u => by
    simpa [binomialProduct_zero] using mul_binomialProduct x 0 u
  have k1 : ∀ z ∈ Submodule.span K (Set.range x), θ z = 0 := fun z hz =>
    (Submodule.span_le (p := LinearMap.ker θ)).2 (by
      rintro _ ⟨u, rfl⟩
      exact (congrArg θ (hx1 u)).trans (hB _ (by simp))) hz
  have k2 : ∀ z ∈ Submodule.span K (Set.range x), ∀ z2 ∈ Submodule.span K (Set.range x), θ (z * z2) = 0 :=
    fun z hz z2 hz2 => (Submodule.span_le (p := LinearMap.ker (θ ∘ₗ LinearMap.mulRight K z2))).2 (by
      rintro _ ⟨u, rfl⟩
      exact (Submodule.span_le (p := LinearMap.ker (θ ∘ₗ LinearMap.mulLeft K (x u)))).2 (by
        rintro _ ⟨v, rfl⟩
        show θ (x u * x v) = 0
        rw [hx1 v, mul_binomialProduct, map_add, map_smul, map_smul, hB _ (by simp), hB _ (by simp), smul_zero, smul_zero,
          add_zero]) hz2) hz
  have k3 : θ (∏ a ∈ S, y a) = 0 := by
    classical
    obtain h | h | h : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    · rw [Finset.card_eq_zero.1 h, Finset.prod_empty, ← binomialProduct_zero x]
      exact hB 0 (by simp)
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      rw [Finset.prod_singleton]
      exact k1 _ (hy a (by simp))
    · obtain ⟨a, a2, hne, rfl⟩ := Finset.card_eq_two.1 h
      rw [Finset.prod_pair hne]
      exact k2 _ (hy a (by simp)) _ (hy a2 (by simp))
  have k4 : θ (∏ a ∈ S, y a) = ν r s i j (∏ a ∈ S, y a) + κ * commutatorValueOperator b r s i j (∏ a ∈ S, y a) 1 := rfl
  linear_combination k3 - k4

end AbsoluteGrothendieck.DepthThreeToAllJets.CommutatorFunctionals
