import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxMagnusCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.TwistedAction

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem g5_cases {h : ℕ} (w : nonemptyWordLe h 2) :
    (∃ x, w = wordOfLetter x) ∨ ∃ x y, w = wordOfPair x y := by
  rcases w with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩, hl1, hl2⟩
  · simp at hl1
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨a, b, rfl⟩
  · simp at hl2

theorem g5_w1_inj {h : ℕ} {x y : Fin h} : wordOfLetter x = wordOfLetter y ↔ x = y := by
  simp [wordOfLetter, Subtype.ext_iff]

theorem g5_w2_inj {h : ℕ} {a b c d : Fin h} :
    wordOfPair a b = wordOfPair c d ↔ a = c ∧ b = d := by
  simp [wordOfPair, Subtype.ext_iff]

theorem g5_w12 {h : ℕ} (x a b : Fin h) : wordOfLetter x ≠ wordOfPair a b := by
  simp [wordOfLetter, wordOfPair, Subtype.ext_iff]

theorem g5_m1 {V : Type} [Group V] {h : ℕ} {μ : V → List (Fin h) → ℤ_[p]}
    (h0 : ∀ v, μ v [] = 1) (hm : ∀ u v, μ (u * v) = wordSeriesMul (μ u) (μ v)) (u v : V) (a : Fin h) :
    μ (u * v) [a] = μ u [a] + μ v [a] := by
  rw [hm]
  simp [wordSeriesMul, Finset.sum_range_succ, h0]
  ring

theorem g5_m2 {V : Type} [Group V] {h : ℕ} {μ : V → List (Fin h) → ℤ_[p]}
    (h0 : ∀ v, μ v [] = 1) (hm : ∀ u v, μ (u * v) = wordSeriesMul (μ u) (μ v)) (u v : V)
    (a b : Fin h) : μ (u * v) [a, b] = μ u [a, b] + μ u [a] * μ v [b] + μ v [a, b] := by
  rw [hm]
  simp [wordSeriesMul, Finset.sum_range_succ, h0]
  ring

theorem g5_w21 {h : ℕ} (x a b : Fin h) : wordOfPair a b ≠ wordOfLetter x := fun h' =>
  g5_w12 x a b h'.symm

def stuffleMatrix {h : ℕ} : Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℂ_[p] := fun w w' =>
  match w.1 with
  | [a, b] => (if w' = wordOfPair a b then 1 else 0) + (if w' = wordOfPair b a then 1 else 0) +
      (if a = b ∧ w' = wordOfLetter a then 1 else 0)
  | _ => 0

theorem stuffleMatrix_w1 {h : ℕ} (x : Fin h) (w' : nonemptyWordLe h 2) :
    (stuffleMatrix (p := p)) (wordOfLetter x) w' = 0 := rfl

theorem stuffleMatrix_w2 {h : ℕ} (a b : Fin h) (w' : nonemptyWordLe h 2) :
    (stuffleMatrix (p := p)) (wordOfPair a b) w' = (if w' = wordOfPair a b then 1 else 0) +
      (if w' = wordOfPair b a then 1 else 0) + (if a = b ∧ w' = wordOfLetter a then 1 else 0) := rfl

theorem stuffleMatrix_col1 {h : ℕ} (w' : nonemptyWordLe h 2) (j : Fin h) :
    (stuffleMatrix (p := p)) w' (wordOfLetter j) = if w' = wordOfPair j j then 1 else 0 := by
  rcases g5_cases w' with ⟨x, rfl⟩ | ⟨a, b, rfl⟩
  · rw [stuffleMatrix_w1, if_neg (g5_w12 _ _ _)]
  · rw [stuffleMatrix_w2]
    simp only [g5_w12, g5_w1_inj, g5_w2_inj, if_false, zero_add]
    by_cases h1 : a = j <;> by_cases h2 : b = j <;> simp_all [eq_comm]

theorem stuffleMatrix_col2 {h : ℕ} (w' : nonemptyWordLe h 2) (m j : Fin h) :
    (stuffleMatrix (p := p)) w' (wordOfPair m j) =
      (if w' = wordOfPair m j then 1 else 0) + (if w' = wordOfPair j m then 1 else 0) := by
  rcases g5_cases w' with ⟨x, rfl⟩ | ⟨a, b, rfl⟩
  · rw [stuffleMatrix_w1, if_neg (g5_w12 _ _ _), if_neg (g5_w12 _ _ _)]
    simp
  · rw [stuffleMatrix_w2]
    simp only [g5_w21, g5_w2_inj, and_false, if_false, add_zero]
    by_cases h1 : a = m <;> by_cases h2 : b = j <;> by_cases h3 : a = j <;>
      by_cases h4 : b = m <;> simp_all [eq_comm]

theorem stuffleMatrix_mul_apply {h : ℕ} (M : Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℂ_[p]) (a b : Fin h)
    (w'' : nonemptyWordLe h 2) :
    (stuffleMatrix (p := p) (h := h) * M) (wordOfPair a b) w'' = M (wordOfPair a b) w'' + M (wordOfPair b a) w'' +
      (if a = b then M (wordOfLetter a) w'' else 0) := by
  rw [Matrix.mul_apply]
  simp only [stuffleMatrix_w2, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab]

theorem g5_Q0 {h : ℕ} (M : Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℂ_[p]) (x : Fin h)
    (w'' : nonemptyWordLe h 2) : (stuffleMatrix (p := p) (h := h) * M) (wordOfLetter x) w'' = 0 := by
  rw [Matrix.mul_apply]
  simp [stuffleMatrix_w1]

theorem g5_mulQ1 {h : ℕ} (M : Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℂ_[p])
    (w : nonemptyWordLe h 2) (j : Fin h) : (M * stuffleMatrix (p := p) (h := h)) w (wordOfLetter j) = M w (wordOfPair j j) := by
  rw [Matrix.mul_apply]
  simp only [stuffleMatrix_col1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

theorem g5_mulQ2 {h : ℕ} (M : Matrix (nonemptyWordLe h 2) (nonemptyWordLe h 2) ℂ_[p])
    (w : nonemptyWordLe h 2) (m j : Fin h) :
    (M * stuffleMatrix (p := p) (h := h)) w (wordOfPair m j) = M w (wordOfPair m j) + M w (wordOfPair j m) := by
  rw [Matrix.mul_apply]
  simp only [stuffleMatrix_col2, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem g5_smul_nat (σ : padicInertiaSubgroup p) (n : ℕ) : σ • (n : ℂ_[p]) = n := by
  have := AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.padicInertiaSubgroup_smul_padicInt_coe σ (n : ℤ_[p])
  simpa only [map_natCast] using this

theorem stuffleMatrix_nat {h : ℕ} (w w' : nonemptyWordLe h 2) :
    ∃ n : ℕ, (stuffleMatrix (p := p)) w w' = n := by
  rcases g5_cases w with ⟨x, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨0, by rw [stuffleMatrix_w1, Nat.cast_zero]⟩
  · refine ⟨(if w' = wordOfPair a b then 1 else 0) + (if w' = wordOfPair b a then 1 else 0) +
      (if a = b ∧ w' = wordOfLetter a then 1 else 0), ?_⟩
    rw [stuffleMatrix_w2]
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem stuffleMatrix_fix {h : ℕ} (σ : padicInertiaSubgroup p) (w w' : nonemptyWordLe h 2) :
    σ • (stuffleMatrix (p := p)) w w' = stuffleMatrix w w' := by
  obtain ⟨n, hn⟩ := stuffleMatrix_nat (p := p) w w'
  rw [hn, g5_smul_nat]

section Group

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {g : ℕ}
  {gen : Fin g × Fin 2 → V} {ρ : H0 →* MulAut V} {e : Multiplicative ℤ_[p] →* V}
  {μ : V → List (Fin (g * 2)) → ℤ_[p]}

theorem magnus_stuffle_lengthTwo (hyp : oneCuspSurfaceHypotheses p H0 V g gen ρ e) (hμ : isMagnusSeries p gen μ) (v : V)
    (a b : Fin (g * 2)) :
    μ v [a, b] + μ v [b, a] + (if a = b then μ v [a] else 0) = μ v [a] * μ v [b] := by
  obtain ⟨hc, h0, hm, hg⟩ := hμ
  set Δ : V → ℤ_[p] := fun v =>
    μ v [a, b] + μ v [b, a] + (if a = b then μ v [a] else 0) - μ v [a] * μ v [b] with hΔ
  suffices hz : Δ v = 0 by
    simp only [hΔ] at hz
    linear_combination hz
  have hadd : ∀ u w, Δ (u * w) = Δ u + Δ w := by
    intro u w
    simp only [hΔ, g5_m1 h0 hm, g5_m2 h0 hm]
    split_ifs <;> ring
  have hgen : ∀ j, Δ (surfaceBasisTop gen j : V) = 0 := by
    intro j
    simp only [hΔ, hg j, wordSeriesOnePlusX]
    by_cases hab : a = b <;> by_cases haj : a = j <;> by_cases hbj : b = j <;> simp_all
  have hif : Continuous fun v => (if a = b then μ v [a] else 0) := by
    split_ifs
    · exact hc _
    · exact continuous_const
  have hcont : Continuous Δ :=
    (((hc _).add (hc _)).add hif).sub ((hc _).mul (hc _))
  have hx := AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.hom_eq_sum_mul_padicAbelianization hyp.2.2.2.1 (fun x : (⊤ : Subgroup V) => Δ x.1)
    (fun x y => hadd x.1 y.1)
    (fun k => (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ k).comp_continuous
      (hcont.comp continuous_subtype_val)) ⟨v, Subgroup.mem_top v⟩
  simp only at hx
  rw [hx]
  simp [hgen]

variable {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 2) (nonemptyWordLe (g * 2) 2) ℤ_[p]}

theorem g5_col (hμ : isMagnusSeries p gen μ) (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0)
    (w : nonemptyWordLe (g * 2) 2) (j : Fin (g * 2)) :
    μ (ρ σ (surfaceBasisTop gen j : V)) w.1 = A σ w (wordOfLetter j) := by
  rw [hA.1 σ _ w, hμ.2.2.2 j]
  exact sum_mul_wordSeriesOnePlusX (fun w' => A σ w w') j

theorem g5_tensor (hμ : isMagnusSeries p gen μ) (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0)
    (k l m j : Fin (g * 2)) :
    A σ (wordOfPair k l) (wordOfPair m j) = A σ (wordOfLetter k) (wordOfLetter m) * A σ (wordOfLetter l) (wordOfLetter j) := by
  obtain ⟨hc, h0, hm, hg⟩ := hμ
  have e1 := hA.1 σ ((surfaceBasisTop gen m : V) * (surfaceBasisTop gen j : V)) (wordOfPair k l)
  rw [hm, hg, hg] at e1
  rw [sum_mul_wordSeriesMul_onePlusX (fun w' => A σ (wordOfPair k l) w') m j] at e1
  have e2 : μ (ρ σ ((surfaceBasisTop gen m : V) * (surfaceBasisTop gen j : V))) [k, l] =
      μ (ρ σ (surfaceBasisTop gen m : V)) [k, l] + μ (ρ σ (surfaceBasisTop gen m : V)) [k] *
        μ (ρ σ (surfaceBasisTop gen j : V)) [l] + μ (ρ σ (surfaceBasisTop gen j : V)) [k, l] := by
    rw [map_mul]
    exact g5_m2 h0 hm _ _ k l
  have c1 := g5_col ⟨hc, h0, hm, hg⟩ hA σ (wordOfPair k l) m
  have c2 := g5_col ⟨hc, h0, hm, hg⟩ hA σ (wordOfPair k l) j
  have c3 := g5_col ⟨hc, h0, hm, hg⟩ hA σ (wordOfLetter k) m
  have c4 := g5_col ⟨hc, h0, hm, hg⟩ hA σ (wordOfLetter l) j
  change μ _ [k, l] = _ at c1 c2
  change μ _ [k] = _ at c3
  change μ _ [l] = _ at c4
  rw [c1, c2, c3, c4] at e2
  have e3 : A σ (wordOfPair k l) (wordOfLetter m) + A σ (wordOfPair k l) (wordOfLetter j) +
      A σ (wordOfPair k l) (wordOfPair m j) = A σ (wordOfPair k l) (wordOfLetter m) +
      A σ (wordOfLetter k) (wordOfLetter m) * A σ (wordOfLetter l) (wordOfLetter j) +
      A σ (wordOfPair k l) (wordOfLetter j) := by
    rw [← e2]
    exact e1.symm
  linear_combination e3

theorem g5_R1 (hyp : oneCuspSurfaceHypotheses p H0 V g gen ρ e) (hμ : isMagnusSeries p gen μ)
    (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0) (a b j : Fin (g * 2)) :
    A σ (wordOfPair a b) (wordOfLetter j) + A σ (wordOfPair b a) (wordOfLetter j) +
      (if a = b then A σ (wordOfLetter a) (wordOfLetter j) else 0) =
      A σ (wordOfLetter a) (wordOfLetter j) * A σ (wordOfLetter b) (wordOfLetter j) := by
  have s := magnus_stuffle_lengthTwo hyp hμ (ρ σ (surfaceBasisTop gen j : V)) a b
  have c1 : μ (ρ σ (surfaceBasisTop gen j : V)) [a, b] = _ := g5_col hμ hA σ (wordOfPair a b) j
  have c2 : μ (ρ σ (surfaceBasisTop gen j : V)) [b, a] = _ := g5_col hμ hA σ (wordOfPair b a) j
  have c3 : μ (ρ σ (surfaceBasisTop gen j : V)) [a] = _ := g5_col hμ hA σ (wordOfLetter a) j
  have c4 : μ (ρ σ (surfaceBasisTop gen j : V)) [b] = _ := g5_col hμ hA σ (wordOfLetter b) j
  rw [c1, c2, c3, c4] at s
  exact s

theorem stuffleMatrix_magnusCoordAction (hyp : oneCuspSurfaceHypotheses p H0 V g gen ρ e) (hμ : isMagnusSeries p gen μ)
    (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0) :
    (stuffleMatrix (p := p) (h := g * 2)) * Matrix.of (repMatrixComplexPadic p A σ) =
      Matrix.of (repMatrixComplexPadic p A σ) * stuffleMatrix (p := p) (h := g * 2) := by
  have hz : ∀ x m j, A σ (wordOfLetter x) (wordOfPair m j) = 0 := fun x m j =>
    hA.2.1 σ _ _ (by simp [wordOfLetter, wordOfPair])
  ext w w''
  rcases g5_cases w with ⟨x, rfl⟩ | ⟨a, b, rfl⟩ <;>
    rcases g5_cases w'' with ⟨j, rfl⟩ | ⟨m, j, rfl⟩
  · rw [g5_Q0, g5_mulQ1]
    simp [Matrix.of_apply, repMatrixComplexPadic, hz]
  · rw [g5_Q0, g5_mulQ2]
    simp [Matrix.of_apply, repMatrixComplexPadic, hz]
  · rw [stuffleMatrix_mul_apply, g5_mulQ1]
    simp only [Matrix.of_apply, repMatrixComplexPadic]
    rw [g5_tensor hμ hA σ a b j j]
    have hR := congrArg (padicIntToComplexPadic p) (g5_R1 hyp hμ hA σ a b j)
    simp only [map_add, map_mul, apply_ite (padicIntToComplexPadic p), map_zero] at hR
    simp only [padicIntToComplexPadic] at hR ⊢
    rw [map_mul]
    exact hR
  · rw [stuffleMatrix_mul_apply, g5_mulQ2]
    simp only [Matrix.of_apply, repMatrixComplexPadic]
    rw [g5_tensor hμ hA σ a b m j, g5_tensor hμ hA σ b a m j,
      g5_tensor hμ hA σ a b j m, hz]
    simp only [map_mul, map_zero, ite_self, add_zero]
    ring

end Group

section Deriv

theorem g5_vnorm_nonneg {I : Type} (x : I → ℂ_[p]) : 0 ≤ vectorSupNorm p x :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem g5_le_vnorm {I : Type} [Finite I] (x : I → ℂ_[p]) (i : I) :
    ‖x i‖ ≤ vectorSupNorm p x := by
  unfold vectorSupNorm
  exact le_ciSup (f := fun i => ‖x i‖) (Set.finite_range (fun i => ‖x i‖)).bddAbove i

theorem g5_vnorm_mulVec {I : Type} [Fintype I] (M : Matrix I I ℂ_[p]) (x : I → ℂ_[p]) :
    vectorSupNorm p (M.mulVec x) ≤ (∑ i, ∑ j, ‖M i j‖) * vectorSupNorm p x := by
  have hC : 0 ≤ ∑ i, ∑ j, ‖M i j‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  unfold vectorSupNorm
  refine Real.iSup_le (fun i => ?_) (mul_nonneg hC (g5_vnorm_nonneg x))
  calc ‖M.mulVec x i‖ = ‖∑ j, M i j * x j‖ := rfl
    _ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖M i j‖ * vectorSupNorm p x := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (g5_le_vnorm x j) (norm_nonneg _)
    _ = (∑ j, ‖M i j‖) * vectorSupNorm p x := by rw [Finset.sum_mul]
    _ ≤ (∑ i, ∑ j, ‖M i j‖) * vectorSupNorm p x := by
        refine mul_le_mul_of_nonneg_right ?_ (g5_vnorm_nonneg x)
        exact Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
          (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)

theorem g5_app {I : Type} [Fintype I] (M : I → I → ℂ_[p]) (v : I → ℂ_[p]) :
    infiniteMatrixMulVec p M v = (Matrix.of M).mulVec v := by
  funext i
  simp [infiniteMatrixMulVec, Matrix.mulVec, dotProduct, tsum_fintype]

theorem g5_rho {I : Type} [Fintype I] (Vm : padicInertiaSubgroup p → I → I → ℂ_[p]) (σ : padicInertiaSubgroup p)
    (v : I → ℂ_[p]) :
    semilinearMatrixAction p Vm σ v = (Matrix.of (Vm σ)).mulVec (fun j => σ • v j) := by
  funext i
  simp [semilinearMatrixAction, Matrix.mulVec, dotProduct, tsum_fintype]

theorem commute_senDerivMatrix_of_commute_action {I : Type} [Fintype I] [DecidableEq I] (H : Subgroup (padicInertiaSubgroup p))
    (Vm : padicInertiaSubgroup p → I → I → ℂ_[p]) (Θ : I → I → ℂ_[p]) (Q : Matrix I I ℂ_[p])
    (hQf : ∀ σ : padicInertiaSubgroup p, ∀ i j, σ • Q i j = Q i j)
    (hQV : ∀ σ ∈ H, Q * Matrix.of (Vm σ) = Matrix.of (Vm σ) * Q)
    (hΘ : isSenDerivMatrix p H Vm Θ) : Q * Matrix.of Θ = Matrix.of Θ * Q := by
  have hC0 : ∀ x : I → ℂ_[p], tendstoZeroCofinite p x := fun x => by
    simp [tendstoZeroCofinite, Filter.cofinite_eq_bot]
  have hQs : ∀ (σ : padicInertiaSubgroup p) (v : I → ℂ_[p]),
      (fun j => σ • (Q.mulVec v) j) = Q.mulVec (fun j => σ • v j) := by
    intro σ v
    funext i
    simp only [Matrix.mulVec, dotProduct, AbsoluteGrothendieck.MultivariableSenOperator.TA.inertia_smul_finset_sum, AbsoluteGrothendieck.MultivariableSenOperator.TA.inertia_smul_mul₂,
      hQf]
  have hrQ : ∀ σ ∈ H, ∀ v, semilinearMatrixAction p Vm σ (Q.mulVec v) = Q.mulVec (semilinearMatrixAction p Vm σ v) := by
    intro σ hσ v
    rw [g5_rho, g5_rho, hQs, Matrix.mulVec_mulVec, ← hQV σ hσ, ← Matrix.mulVec_mulVec]
  have hdiff : ∀ v w, hasSenDerivAt p H Vm v w → hasSenDerivAt p H Vm (Q.mulVec v) (Q.mulVec w) := by
    rintro v w ⟨-, Hv, hHvo, hHvH, hfix, hlim⟩
    refine ⟨hC0 _, Hv, hHvo, hHvH, fun σ hσ hχ => ?_, ?_⟩
    · rw [hrQ σ (hHvH hσ), hfix σ hσ hχ]
    · set C := ∑ i, ∑ j, ‖Q i j‖
      have hlim' := hlim.const_mul C
      rw [mul_zero] at hlim'
      refine squeeze_zero' (Eventually.of_forall fun σ => g5_vnorm_nonneg _) ?_ hlim'
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have e : (fun i => (cyclotomicCharCp p σ - 1)⁻¹ *
          (semilinearMatrixAction p Vm σ (Q.mulVec v) i - Q.mulVec v i) - Q.mulVec w i) =
          Q.mulVec (fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p Vm σ v i - v i) - w i) := by
        rw [hrQ σ (hHvH hσ.1)]
        funext i
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        refine congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl <;>
          exact Finset.sum_congr rfl fun j _ => by ring
      rw [e]
      exact g5_vnorm_mulVec Q _
  have hone : ∀ v w, hasSenDerivAt p H Vm v w →
      (Matrix.of Θ).mulVec (Q.mulVec v) = Q.mulVec ((Matrix.of Θ).mulVec v) := by
    intro v w hD
    have h1 := hΘ.1 v w (hC0 v) hD
    have h2 := hΘ.1 (Q.mulVec v) (Q.mulVec w) (hC0 _) (hdiff v w hD)
    rw [g5_app] at h1 h2
    rw [← h2, h1]
  set N := Matrix.of Θ * Q - Q * Matrix.of Θ with hN
  have hNd : ∀ u, (∃ w, hasSenDerivAt p H Vm u w) → N.mulVec u = 0 := by
    rintro u ⟨w, hD⟩
    rw [hN, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hone u w hD,
      sub_self]
  have hNv : ∀ v, N.mulVec v = 0 := by
    intro v
    set CN := ∑ i, ∑ j, ‖N i j‖
    have hCN : 0 ≤ CN := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    have hle : vectorSupNorm p (N.mulVec v) ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨k, a, u, hu, hvu⟩ := hΘ.2 v (hC0 v) (ε / (CN + 1)) (by positivity)
      have hs : N.mulVec (∑ l, a l • u l) = 0 := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [Matrix.mulVec_smul, hNd (u l) (hu l).2, smul_zero]
      have e : N.mulVec v = N.mulVec (v - ∑ l, a l • u l) := by
        rw [Matrix.mulVec_sub, hs, sub_zero]
      rw [e, zero_add]
      calc vectorSupNorm p (N.mulVec (v - ∑ l, a l • u l))
          ≤ CN * vectorSupNorm p (v - ∑ l, a l • u l) := g5_vnorm_mulVec N _
        _ ≤ CN * (ε / (CN + 1)) := mul_le_mul_of_nonneg_left hvu.le hCN
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    funext i
    have := (g5_le_vnorm (N.mulVec v) i).trans hle
    exact norm_le_zero_iff.mp this
  have hN0 : N = 0 := by
    ext i j
    have := congrFun (hNv (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  rw [hN, sub_eq_zero] at hN0
  exact hN0.symm

end Deriv

theorem deriv_symmPart_of_tensor_sum (hG2 : derivLengthTwoTensorSum p) : derivDegreeRaisingSymmPart p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e μ A Θ hg i l j
  obtain ⟨hp, hyp, hμ, hA, hΘ⟩ := hg
  have hc : (stuffleMatrix (p := p) (h := g * 2)) * Matrix.of Θ =
      Matrix.of Θ * stuffleMatrix (p := p) (h := g * 2) :=
    commute_senDerivMatrix_of_commute_action H0 (repMatrixComplexPadic p A) Θ stuffleMatrix (fun σ w w' => stuffleMatrix_fix σ w w')
      (fun σ hσ => stuffleMatrix_magnusCoordAction hyp hμ hA ⟨σ, hσ⟩) hΘ
  have h1 := congrFun (congrFun hc (wordOfPair i l)) (wordOfLetter j)
  rw [stuffleMatrix_mul_apply, g5_mulQ1] at h1
  simp only [Matrix.of_apply] at h1
  have h2 := (hG2 H0 V g gen ρ e μ A Θ ⟨hp, hyp, hμ, hA, hΘ⟩).2 i l j j
  rw [h2] at h1
  simp only [lengthOneBlock] at h1 ⊢
  split_ifs at h1 ⊢ <;> (try subst_vars) <;>
    first | linear_combination h1 | (exfalso; simp_all)

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
