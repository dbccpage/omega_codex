import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.SumAndDifference

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

def TheoremOfSquare : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → ∀ a b e g : T.M, T.IsFixedOverSubfield L a → T.IsFixedOverSubfield L b → T.IsFixedOverSubfield L e → T.IsFixedOverSubfield L g →
    (T.prod T).IsRationalPeriodicFunction L
      (fun X : T.M × T.M => T.ϑ (X.1 + e) * T.ϑ (X.1 + (a + b - e)) *
        (T.ϑ (X.2 + g) * T.ϑ (X.2 + (a - b - g))))
      (fun X : T.M × T.M => T.ϑ (X.1 + X.2 + a) * T.ϑ (X.1 - X.2 + b) /
        (T.ϑ (X.1 + e) * T.ϑ (X.1 + (a + b - e)) * (T.ϑ (X.2 + g) * T.ϑ (X.2 + (a - b - g)))))

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem denominator_prod_eq_mul (T T' : ThetaVarietyData K Ω) {n : ℕ} (B : Fin n → T.M × T'.M) (X : T.M × T'.M) :
    (T.prod T').ThetaTranslateProduct B X = T.ThetaTranslateProduct (fun i => (B i).1) X.1 * T'.ThetaTranslateProduct (fun i => (B i).2) X.2 := by
  show (∏ i, T.ϑ (X.1 + (B i).1) * T'.ϑ (X.2 + (B i).2)) = _
  rw [Finset.prod_mul_distrib]; rfl

theorem prod_sum_fst (T T' : ThetaVarietyData K Ω) {n : ℕ} (B : Fin n → (T.prod T').M) :
    (∑ i, B i).1 = ∑ i, (B i).1 := Prod.fst_sum (s := Finset.univ) (f := B)

theorem prod_sum_snd (T T' : ThetaVarietyData K Ω) {n : ℕ} (B : Fin n → (T.prod T').M) :
    (∑ i, B i).2 = ∑ i, (B i).2 := Prod.snd_sum (s := Finset.univ) (f := B)

theorem rg_one_one (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) :
    T.IsRationalPeriodicFunction L (fun _ => 1) (fun _ => 1) :=
  ⟨fun _ _ => ⟨one_mem _, fun _ _ => rfl, fun σ _ => (map_one σ).symm⟩,
    fun s _ _ _ => ⟨one_mem _, map_one s.ρ⟩⟩

theorem rg_fin_prod (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) :
    ∀ (n : ℕ) (d g : Fin n → T.M → Ω), (∀ i, T.IsRationalPeriodicFunction L (d i) (g i)) →
      T.IsRationalPeriodicFunction L (fun X => ∏ i, d i X) (fun X => ∏ i, g i X) := by
  intro n
  induction n with
  | zero => intro d g _; simpa using rg_one_one T L
  | succ m ih =>
    intro d g hR
    have H := ThetaVarietyData.isRationalPeriodicFunction_mul T (hR 0) (ih (fun i => d i.succ) (fun i => g i.succ) fun i => hR i.succ)
    refine ThetaVarietyData.isRationalPeriodicFunction_congr T H (fun X hX => ?_) (fun X => ?_)
    · rwa [Fin.prod_univ_succ] at hX
    · simp only [Fin.prod_univ_succ]

theorem fixed_fst_of_prod (T T' : ThetaVarietyData K Ω) {L : IntermediateField K Ω} {X : T.M × T'.M}
    (hX : (T.prod T').IsFixedOverSubfield L X) : T.IsFixedOverSubfield L X.1 := fun σ hσ => congrArg Prod.fst (hX σ hσ)

theorem fixed_snd_of_prod (T T' : ThetaVarietyData K Ω) {L : IntermediateField K Ω} {X : T.M × T'.M}
    (hX : (T.prod T').IsFixedOverSubfield L X) : T'.IsFixedOverSubfield L X.2 := fun σ hσ => congrArg Prod.snd (hX σ hσ)

theorem fixed_prod_mk (T T' : ThetaVarietyData K Ω) {L : IntermediateField K Ω} {X : T.M} {X' : T'.M}
    (hX : T.IsFixedOverSubfield L X) (hX' : T'.IsFixedOverSubfield L X') : (T.prod T').IsFixedOverSubfield L ((X, X') : T.M × T'.M) :=
  fun σ hσ => Prod.ext (hX σ hσ) (hX' σ hσ)

theorem mul_mem_prod_sec (T T' : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (n : ℕ) (A : T.M) (A' : T'.M)
    (f : T.M → Ω) (f' : T'.M → Ω) (hf : f ∈ T.Sec L n A) (hf' : f' ∈ T'.Sec L n A') :
    (fun X : T.M × T'.M => f X.1 * f' X.2) ∈ (T.prod T').Sec L n ((A, A') : T.M × T'.M) := by
  intro B hB hs
  have hs1 : ∑ i, (B i).1 = A := by
    rw [← prod_sum_fst T T' B, hs]
  have hs2 : ∑ i, (B i).2 = A' := by
    rw [← prod_sum_snd T T' B, hs]
  have H := rg_external_product T T' L (hf _ (fun i => fixed_fst_of_prod T T' (hB i)) hs1)
    (hf' _ (fun i => fixed_snd_of_prod T T' (hB i)) hs2)
  refine ThetaVarietyData.isRationalPeriodicFunction_congr (T.prod T') H (fun X hX => ?_) (fun X => ?_)
  · have e : (T.prod T').ThetaTranslateProduct B X = _ := denominator_prod_eq_mul T T' B X
    rwa [e] at hX
  · have e : (T.prod T').ThetaTranslateProduct B X = _ := denominator_prod_eq_mul T T' B X
    show f X.1 / T.ThetaTranslateProduct (fun i => (B i).1) X.1 * (f' X.2 / T'.ThetaTranslateProduct (fun i => (B i).2) X.2) =
      f X.1 * f' X.2 / (T.prod T').ThetaTranslateProduct B X
    rw [e, mul_div_mul_comm]

end PadicSections.G.ZarhinThetaJacobians
