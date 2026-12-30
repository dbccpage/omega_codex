import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BoundedDegreePoints.OpenStabiliser
import Gln.AnabelianGeometry.Foundations.Curves.Models.ComponentPlaces
noncomputable section
open Classical
namespace PadicSections.G.LtL_XTo_B
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LtL_XTo_A
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (Q Q' : HPlace Ω F)

def D (n : ℤ) (m : ℕ) : HDiv Ω F := Finsupp.single Q n - Finsupp.single Q' n + Finsupp.single Q' (m : ℤ)

theorem D_succ (n : ℤ) (m : ℕ) : D Q Q' n (m + 1) = D Q Q' n m + Finsupp.single Q' 1 := by
  unfold D; rw [add_assoc, ← Finsupp.single_add]; push_cast; rfl

theorem D_add (n : ℤ) (m k : ℕ) : D Q Q' n (m + k) = D Q Q' n m + Finsupp.single Q' (k : ℤ) := by
  unfold D; rw [add_assoc, ← Finsupp.single_add]; push_cast; rfl

theorem D_deg (hd : ∀ V : HPlace Ω F, V.deg = 1) (n : ℤ) (m : ℕ) : HDiv.deg (D Q Q' n m) = m := by
  unfold D
  rw [divisor_deg_add₄, divisor_deg_sub₄, deg_single1 hd, deg_single1 hd, deg_single1 hd]; ring

theorem D_push (s : ConstantPreservingAut₃ Ω F) (hQ : HPlace.push s Q = Q) (hQ' : HPlace.push s Q' = Q') (n : ℤ) (m : ℕ) :
    HDiv.push s (D Q Q' n m) = D Q Q' n m := by
  unfold D
  rw [map_add, map_sub, push_single, push_single, push_single, hQ, hQ']

def HasEffectiveSection (n : ℤ) (m : ℕ) : Prop := ∃ (f : F) (E : HDiv Ω F), IsPrincipalDivisorOf f E ∧ 0 ≤ E + D Q Q' n m

variable [IsAlgClosed Ω] (hF : IsFunField Ω F)
include hF

omit [IsAlgClosed Ω] hF in
theorem val_le_of (V : HPlace Ω F) (t : F) (ht : IsUnif V t) {f : F} {E : HDiv Ω F} (hf : IsDivOf Ω F f E)
    {a : ℤ} (ha : a ≤ E V) : V.1.valuation f ≤ V.1.valuation t ^ a := by
  rw [hf V t ht]; exact (valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).2 ha

theorem uniq (n : ℤ) (m : ℕ) (hmin : ∀ m' < m, ¬ HasEffectiveSection Q Q' n m') {f1 f2 : F} {E1 E2 : HDiv Ω F}
    (h1 : IsPrincipalDivisorOf f1 E1) (h1' : 0 ≤ E1 + D Q Q' n m) (h2 : IsPrincipalDivisorOf f2 E2) (h2' : 0 ≤ E2 + D Q Q' n m) : E1 = E2 := by
  obtain ⟨-, hu, hdiv, -, -, hd, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  rcases Nat.eq_zero_or_eq_succ_pred m with hm | hm
  · subst hm
    have z : ∀ {f : F} {E : HDiv Ω F}, IsPrincipalDivisorOf f E → 0 ≤ E + D Q Q' n 0 → E + D Q Q' n 0 = 0 := by
      intro f E hf hE
      refine PadicSections.G.LocalCurveModels.LtL_E2_G.deg_zero hd (fun W => hE W) ?_
      rw [divisor_deg_add₄, PadicSections.G.LocalCurveModels.deg_principalDivisor_eq_zero hF hf, D_deg Q Q' hd]; simp
    have e1 := z h1 h1'
    have e2 := z h2 h2'
    rw [← sub_eq_zero, ← add_sub_add_right_eq_sub E1 E2 (D Q Q' n 0), e1, e2, sub_zero]
  set m0 := m.pred
  have hQ0 : ∀ {f : F} {E : HDiv Ω F}, IsPrincipalDivisorOf f E → 0 ≤ E + D Q Q' n m → (E + D Q Q' n m) Q' = 0 := by
    intro f E hf hE
    by_contra hne
    have hpos : 1 ≤ (E + D Q Q' n m) Q' := by
      have h0 : (0 : ℤ) ≤ (E + D Q Q' n m) Q' := hE Q'
      omega
    apply hmin m0 (by omega)
    refine ⟨f, E, hf, fun V => ?_⟩
    have e : E + D Q Q' n m = (E + D Q Q' n m0) + Finsupp.single Q' 1 := by
      rw [hm, D_succ, add_assoc]
    have := hE V
    rw [e] at this hpos
    by_cases hV : V = Q'
    · subst hV; simp at hpos ⊢; omega
    · simp [Finsupp.single_eq_of_ne hV] at this ⊢; omega
  have a1 := hQ0 h1 h1'
  have a2 := hQ0 h2 h2'
  have c1 : E1 Q' + D Q Q' n m Q' = 0 := a1
  have c2 : E2 Q' + D Q Q' n m Q' = 0 := a2
  have eQ : E1 Q' = E2 Q' := by omega
  obtain ⟨t, ht⟩ := hu Q'
  have hf2 : f2 ≠ 0 := h2.1
  have hv : Q'.1.valuation f1 = Q'.1.valuation f2 := by rw [h1.2 Q' t ht, h2.2 Q' t ht, eQ]
  have hvu : Q'.1.valuation (f1 / f2) = 1 := by
    rw [map_div₀, hv, div_self]; exact (Valuation.ne_zero_iff _).2 hf2
  have huQ : f1 / f2 ∈ Q'.1 := (Q'.1.valuation_le_one_iff _).1 hvu.le
  obtain ⟨c, hc⟩ := PadicSections.G.LocalCurveModels.Q.DeL.exists_value_of_deg_one Q' (hd Q') huQ
  have hc' : Q'.1.valuation (f1 / f2 - algebraMap Ω F c) < 1 := hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero, sub_zero, hvu] at hc'
    exact lt_irrefl _ hc'
  have hfac : f1 - algebraMap Ω F c * f2 = f2 * (f1 / f2 - algebraMap Ω F c) := by
    field_simp
  by_cases hh : f1 - algebraMap Ω F c * f2 = 0
  · have ef : f1 = algebraMap Ω F c * f2 := sub_eq_zero.1 hh
    have h3 := h1.2
    rw [ef] at h3
    exact PadicSections.G.LocalCurveModels.DivisorConstantReduction.div_uniq hF (PadicSections.G.LtL_XS3_B.div_const hc0 h3) h2.2
  · exfalso
    obtain ⟨Eh, hEh⟩ := hdiv _ hh
    apply hmin m0 (by omega)
    refine ⟨_, Eh, ⟨hh, hEh⟩, fun V => ?_⟩
    have eD : D Q Q' n m = D Q Q' n m0 + Finsupp.single Q' 1 := by rw [hm, D_succ]
    show (0 : ℤ) ≤ Eh V + D Q Q' n m0 V
    by_cases hV : V = Q'
    · rw [hV]
      have vq : Q'.1.valuation (f1 / f2 - algebraMap Ω F c) ≤ Q'.1.valuation t := ht.2 _ hc'
      have vh2 : Q'.1.valuation (f1 - algebraMap Ω F c * f2) ≤ Q'.1.valuation t ^ (E2 Q' + 1) := by
        rw [hfac, map_mul, zpow_add_one₀ (valuation_ne_zero_of_isUnif₄ ht), h2.2 Q' t ht]
        exact mul_le_mul_of_nonneg_left vq zero_le
      rw [hEh Q' t ht] at vh2
      have k1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).1 vh2
      have e3 : D Q Q' n m Q' = D Q Q' n m0 Q' + 1 := by rw [eD]; simp
      omega
    · obtain ⟨tV, htV⟩ := hu V
      have b1 : -(D Q Q' n m V) ≤ E1 V := by have : (0 : ℤ) ≤ E1 V + D Q Q' n m V := h1' V; omega
      have b2 : -(D Q Q' n m V) ≤ E2 V := by have : (0 : ℤ) ≤ E2 V + D Q Q' n m V := h2' V; omega
      have v1 := val_le_of V tV htV h1.2 b1
      have v2 := val_le_of V tV htV h2.2 b2
      have hvc : V.1.valuation (algebraMap Ω F c * f2) = V.1.valuation f2 := by
        rw [map_mul, PadicSections.G.LtL_XS3_B.val_const V hc0, one_mul]
      have vh : V.1.valuation (f1 - algebraMap Ω F c * f2) ≤ V.1.valuation tV ^ (-(D Q Q' n m V)) :=
        (Valuation.map_sub _ _ _).trans (max_le v1 (hvc ▸ v2))
      rw [hEh V tV htV] at vh
      have k1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ htV _ _).1 vh
      have eV : D Q Q' n m V = D Q Q' n m0 V := by rw [eD]; simp [Finsupp.single_eq_of_ne hV]
      omega


theorem eff (g0 : ℕ) (iota_sec1_eq_coord : ∀ D : HDiv Ω F, (g0 : ℤ) ≤ D.deg → ∃ f E, IsPrincipalDivisorOf f E ∧ 0 ≤ E + D) (n : ℤ) :
    ∃ A : HDiv Ω F, 0 ≤ A ∧ HDiv.deg A = g0 ∧ (∃ f, IsPrincipalDivisorOf f (A - D Q Q' n g0)) ∧
      ∀ s : ConstantPreservingAut₃ Ω F, HPlace.push s Q = Q → HPlace.push s Q' = Q' → HDiv.push s A = A := by
  obtain ⟨-, -, -, -, -, hd, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  have hg : HasEffectiveSection Q Q' n g0 := iota_sec1_eq_coord _ (by rw [D_deg Q Q' hd])
  have hex : ∃ m, HasEffectiveSection Q Q' n m := ⟨g0, hg⟩
  obtain ⟨f, E, hfE, hE⟩ := Nat.find_spec hex
  have hmin : ∀ m' < Nat.find hex, ¬ HasEffectiveSection Q Q' n m' := fun m' h => Nat.find_min hex h
  have hle : Nat.find hex ≤ g0 := Nat.find_min' hex hg
  have eg : D Q Q' n g0 = D Q Q' n (Nat.find hex) + Finsupp.single Q' ((g0 - Nat.find hex : ℕ) : ℤ) := by
    rw [← D_add]; congr 1; omega
  refine ⟨E + D Q Q' n g0, ?_, ?_, ⟨f, by rw [add_sub_cancel_right]; exact hfE⟩, ?_⟩
  · rw [eg, ← add_assoc]
    exact add_nonneg hE (Finsupp.single_nonneg.2 (by positivity))
  · rw [divisor_deg_add₄, PadicSections.G.LocalCurveModels.deg_principalDivisor_eq_zero hF hfE, D_deg Q Q' hd, zero_add]
  · intro s hQ hQ'
    rw [map_add, D_push Q Q' s hQ hQ']
    congr 1
    have h1 : IsPrincipalDivisorOf (s.σ f) (HDiv.push s E) := ⟨by simpa using hfE.1, div_push s hfE.2⟩
    have h2 : 0 ≤ HDiv.push s E + D Q Q' n (Nat.find hex) := by
      rw [← D_push Q Q' s hQ hQ' n (Nat.find hex), ← map_add]; exact push_nonneg s hE
    exact uniq Q Q' hF n _ hmin h1 h2 hfE hE


omit [IsAlgClosed Ω] hF in
theorem decomp (hd : ∀ V : HPlace Ω F, V.deg = 1) : ∀ (d : ℕ) (A : HDiv Ω F), 0 ≤ A → HDiv.deg A = d →
    ∃ P : Fin d → HPlace Ω F, A = ∑ i, Finsupp.single (P i) 1 := by
  intro d
  induction d with
  | zero =>
    intro A hA hdeg
    refine ⟨Fin.elim0, ?_⟩
    rw [PadicSections.G.LocalCurveModels.LtL_E2_G.deg_zero hd (fun W => hA W) (by simpa using hdeg)]
    simp
  | succ d ih =>
    intro A hA hdeg
    obtain ⟨P0, hP0⟩ : ∃ P0, A P0 ≠ 0 := by
      by_contra h
      push Not at h
      have : A = 0 := Finsupp.ext h
      rw [this] at hdeg
      simp [HDiv.deg] at hdeg
      omega
    have hP1 : 1 ≤ A P0 := by have : (0 : ℤ) ≤ A P0 := hA P0; omega
    have hA' : 0 ≤ A - Finsupp.single P0 1 := by
      intro V
      show (0 : ℤ) ≤ A V - Finsupp.single P0 1 V
      by_cases hV : V = P0
      · rw [hV, Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hV]; have : (0 : ℤ) ≤ A V := hA V; omega
    have hdeg' : HDiv.deg (A - Finsupp.single P0 1) = d := by
      rw [divisor_deg_sub₄, deg_single1 hd, hdeg]; push_cast; ring
    obtain ⟨P', hP'⟩ := ih _ hA' hdeg'
    refine ⟨Fin.cons P0 P', ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← hP', add_sub_cancel]

omit [IsAlgClosed Ω] hF in
theorem orb (d : ℕ) (P : Fin d → HPlace Ω F) (s : ConstantPreservingAut₃ Ω F)
    (hs : HDiv.push s (∑ i, Finsupp.single (P i) (1 : ℤ)) = ∑ i, Finsupp.single (P i) 1) (i : Fin d) :
    HPlace.push s (P i) ∈ Set.range P := by
  set A : HDiv Ω F := ∑ i, Finsupp.single (P i) 1
  have h1 : 1 ≤ A (P i) := by
    simp only [A, Finsupp.finsetSum_apply]
    have := Finset.single_le_sum (f := fun j => (Finsupp.single (P j) (1 : ℤ)) (P i))
      (fun j _ => by
        show (0 : ℤ) ≤ Finsupp.single (P j) 1 (P i)
        by_cases h : P j = P i
        · rw [h, Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne (Ne.symm h)]) (Finset.mem_univ i)
    simpa using this
  have h2 : A (HPlace.push s (P i)) = A (P i) := by
    conv_lhs => rw [← hs]
    exact HDiv.push_apply _ _ _
  by_contra hn
  have h3 : A (HPlace.push s (P i)) = 0 := by
    simp only [A, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact Finsupp.single_eq_of_ne (fun h => hn ⟨j, h.symm⟩)
  omega

end PadicSections.G.LtL_XTo_B
