import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.ValueStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem determinantEqCharSumOfStages_holds (q : ℕ) : DeterminantEqCharSumOfStages.{u} q := by
  intro hCart hRR hFin hDeg1 hConst hPrinDeg hEulerProductNewtonIdentity hLRec hTrPow hDim hCoef hEvMul hValNe
  intro k F _ _ _ _ _ hq hk hFF g hg hg2 hgq m C P hC hP M D a hT hdeg hnp L hL
  classical
  obtain ⟨hfd, hrank⟩ := hDim k F hq hk hFF g hg hg2 hgq m hRR hPrinDeg D hdeg hnp
  let σ : Equiv.Perm (HPlace k F) :=
    ⟨HPlace.push m.pi, HPlace.push m.pi.inv, HPlace.inv_push m.pi, HPlace.push_inv m.pi⟩
  have hσ1 : ∀ x, σ x = HPlace.push m.pi x := fun x => rfl
  have hσ : ∀ i : ℕ, ⇑(σ ^ i) = (HPlace.push m.pi)^[i] := fun i => by
    rw [Equiv.Perm.coe_pow]; rfl
  set n0 : ℕ := (g - 1).toNat with hn0
  have hn0z : (n0 : ℤ) = g - 1 := by rw [hn0]; omega
  let χ : (HPlace k F →₀ ℤ) → k := DivisorValue a
  let c : ℕ → k := fun n => ∑ᶠ E ∈ {E : HPlace k F →₀ ℤ | (∀ x, 0 ≤ E x) ∧
      (∀ x, E (σ x) = E x) ∧ E.sum (fun _ e => e) = (n : ℤ)}, χ E
  have hper : ∀ x : HPlace k F, (∃ i : ℕ, 0 < i ∧ i ≤ n0 ∧ (σ ^ i) x = x) → PlaceValue₂ x a ≠ 0 := by
    rintro x ⟨i, hi, hin, hx⟩
    rw [hσ] at hx
    have hig : (i : ℤ) < g := by omega
    have hD1 : D x = 0 := hT.off i x hi hig hx
    have hx' : (HPlace.push m.pi)^[i] (HPlace.push m.pi x) = HPlace.push m.pi x := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hx]
    have hD2 : D (HPlace.push m.pi x) = 0 := hT.off i _ hi hig hx'
    have hpi : HDiv.push m.pi.inv D x = D (HPlace.push m.pi x) := by
      have := HDiv.push_apply m.pi.inv D (HPlace.push m.pi x)
      rwa [HPlace.inv_push] at this
    have hB : (D - m.Q • HDiv.push m.pi.inv D) x = 0 := by
      simp [Finsupp.sub_apply, Finsupp.smul_apply, hpi, hD1, hD2]
    exact hValNe k F hq hk hFF g hg hg2 hgq m hCart hPrinDeg a _ x hT.ne hT.div hB
  have hmul : ∀ E E' : HPlace k F →₀ ℤ, (∀ x, 0 ≤ E x) → (∀ x, 0 ≤ E' x) →
      (∀ x, E x ≠ 0 ∨ E' x ≠ 0 → ∃ i : ℕ, 0 < i ∧ i ≤ n0 ∧ (σ ^ i) x = x) →
      χ (E + E') = χ E * χ E' := by
    intro E E' _ _ hs
    exact hEvMul k F hq hk hFF g hg hg2 hgq m a E E' (fun V hV => hper V (hs V (Or.inl hV)))
      (fun V hV => hper V (hs V (Or.inr hV)))
  have hfinσ : ∀ i : ℕ, 0 < i → {x : HPlace k F | (σ ^ i) x = x}.Finite := by
    intro i hi
    simp only [hσ]
    exact hFin k F hq hk hFF g hg hg2 hgq m i hi
  have hχ0 : χ 0 = 1 := by simp [χ, DivisorValue]
  have hR := hLRec k (HPlace k F) σ χ n0 hfinσ hχ0 hmul
  have hc0 : c 0 = 1 := by
    have hset : {E : HPlace k F →₀ ℤ | (∀ x, 0 ≤ E x) ∧ (∀ x, E (σ x) = E x) ∧
        E.sum (fun _ e => e) = ((0 : ℕ) : ℤ)} = {0} := by
      ext E
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, -, h3⟩
        ext x
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hx
        have hxs : x ∈ E.support := Finsupp.mem_support_iff.2 hx
        have h4 : ∑ y ∈ E.support, E y = 0 := by simpa [Finsupp.sum] using h3
        exact hx ((Finset.sum_eq_zero_iff_of_nonneg (fun y _ => h1 y)).1 h4 x hxs)
      · rintro rfl
        simp
    simp only [c]
    rw [hset, finsum_mem_singleton]
    exact hχ0
  have hunit : ∀ n : ℕ, 0 < n → n ≤ Module.finrank k (BoundedPoleForms k F D) → (n : k) ≠ 0 := by
    intro n hn hnr h
    rw [CharP.cast_eq_zero_iff k q] at h
    have := Nat.le_of_dvd hn h
    omega
  have hrec : ∀ n : ℕ, 0 < n → n ≤ Module.finrank k (BoundedPoleForms k F D) →
      (n : k) * c n = - ∑ i ∈ Finset.Icc 1 n,
        LinearMap.trace k (BoundedPoleForms k F D) (L ^ i) * c (n - i) := by
    intro n hn hnr
    have hnn0 : n ≤ n0 := by omega
    refine (hR n hn hnn0).trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [hTrPow k F hq hk hFF g hg hg2 hgq m C P hC hP M D a hT hdeg hnp L hL i (by omega)
      (by omega), neg_mul, neg_neg]
    congr 1
  have hN := hEulerProductNewtonIdentity k (BoundedPoleForms k F D) L c hc0 hunit hrec
  rw [hN, hCoef k F hq hk hFF g hg hg2 hgq m hPrinDeg hCart hConst hDeg1 M D a hT]
  have hrat : ∀ E : HDiv k F, m.IsRat E ↔ ∀ x, E (σ x) = E x := by
    intro E
    constructor
    · intro h x
      have h' : HDiv.push m.pi E = E := h
      rw [hσ1]
      calc E (HPlace.push m.pi x) = HDiv.push m.pi E (HPlace.push m.pi x) := by rw [h']
        _ = E x := HDiv.push_apply m.pi E x
    · intro h
      show HDiv.push m.pi E = E
      ext V
      have h1 := HDiv.push_apply m.pi E (HPlace.push m.pi.inv V)
      rw [HPlace.push_inv] at h1
      have h2 := h (HPlace.push m.pi.inv V)
      rw [hσ1, HPlace.push_inv] at h2
      rw [h1, h2]
  have hdg : ∀ E : HDiv k F, E.deg = E.sum (fun _ e => e) := by
    intro E
    unfold HDiv.deg
    refine Finsupp.sum_congr fun V _ => ?_
    rw [hDeg1 k F hq hk hFF g hg hg2 hgq m V]
    simp
  have hset : {E : HPlace k F →₀ ℤ | (∀ x, 0 ≤ E x) ∧ (∀ x, E (σ x) = E x) ∧
      E.sum (fun _ e => e) = ((Module.finrank k (BoundedPoleForms k F D) : ℕ) : ℤ)} =
      {E : HDiv k F | m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E.deg = g - 1} := by
    ext E
    simp only [Set.mem_ofPred_eq, hrat, hdg, hrank]
    tauto
  simp only [c]
  rw [hset]

end O
end PadicSections
