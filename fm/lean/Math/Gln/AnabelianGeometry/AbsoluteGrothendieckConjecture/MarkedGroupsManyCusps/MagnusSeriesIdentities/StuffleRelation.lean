import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SymmetricPart
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.ActionDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis

namespace AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Grp

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {R : ℕ}
  {bv : Fin R → (⊤ : Subgroup V)} {ρ : H0 →* MulAut V}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem magnus_stuffle_length_two (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) R bv) (hμ : IsMagnusSeries₂ p bv μ) (v : V)
    (a b : Fin R) :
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
  have hgen : ∀ j, Δ (bv j : V) = 0 := by
    intro j
    simp only [hΔ, hg j, wordSeriesOnePlusX]
    by_cases hab : a = b <;> by_cases haj : a = j <;> by_cases hbj : b = j <;> simp_all
  have hif : Continuous fun v => (if a = b then μ v [a] else 0) := by
    split_ifs
    · exact hc _
    · exact continuous_const
  have hcont : Continuous Δ :=
    (((hc _).add (hc _)).add hif).sub ((hc _).mul (hc _))
  have hx := AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.hom_eq_sum_mul_padicAbelianization hPicZeroTorsionFree (fun x : (⊤ : Subgroup V) => Δ x.1)
    (fun x y => hadd x.1 y.1)
    (fun k => (AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices.isLocallyConstant_toZModPow₃ k).comp_continuous
      (hcont.comp continuous_subtype_val)) ⟨v, Subgroup.mem_top v⟩
  simp only at hx
  rw [hx]
  simp [hgen]

variable {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe R 2) (nonemptyWordLe R 2) ℤ_[p]}

theorem magnus_act_basis_eq_wordOfLetter_column (hμ : IsMagnusSeries₂ p bv μ) (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0)
    (w : nonemptyWordLe R 2) (j : Fin R) :
    μ (ρ σ (bv j : V)) w.1 = A σ w (wordOfLetter j) := by
  rw [hA.1 σ _ w, hμ.2.2.2 j]
  exact sum_mul_wordSeriesOnePlusX (fun w' => A σ w w') j

theorem magnusAction_wordOfPair_wordOfPair (hμ : IsMagnusSeries₂ p bv μ) (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0)
    (k l m j : Fin R) :
    A σ (wordOfPair k l) (wordOfPair m j) = A σ (wordOfLetter k) (wordOfLetter m) * A σ (wordOfLetter l) (wordOfLetter j) := by
  obtain ⟨hc, h0, hm, hg⟩ := hμ
  have e1 := hA.1 σ ((bv m : V) * (bv j : V)) (wordOfPair k l)
  rw [hm, hg, hg] at e1
  rw [sum_mul_wordSeriesMul_onePlusX (fun w' => A σ (wordOfPair k l) w') m j] at e1
  have e2 : μ (ρ σ ((bv m : V) * (bv j : V))) [k, l] =
      μ (ρ σ (bv m : V)) [k, l] + μ (ρ σ (bv m : V)) [k] *
        μ (ρ σ (bv j : V)) [l] + μ (ρ σ (bv j : V)) [k, l] := by
    rw [map_mul]
    exact g5_m2 h0 hm _ _ k l
  have c1 := magnus_act_basis_eq_wordOfLetter_column ⟨hc, h0, hm, hg⟩ hA σ (wordOfPair k l) m
  have c2 := magnus_act_basis_eq_wordOfLetter_column ⟨hc, h0, hm, hg⟩ hA σ (wordOfPair k l) j
  have c3 := magnus_act_basis_eq_wordOfLetter_column ⟨hc, h0, hm, hg⟩ hA σ (wordOfLetter k) m
  have c4 := magnus_act_basis_eq_wordOfLetter_column ⟨hc, h0, hm, hg⟩ hA σ (wordOfLetter l) j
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

theorem magnusAction_column_stuffle (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) R bv) (hμ : IsMagnusSeries₂ p bv μ)
    (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0) (a b j : Fin R) :
    A σ (wordOfPair a b) (wordOfLetter j) + A σ (wordOfPair b a) (wordOfLetter j) +
      (if a = b then A σ (wordOfLetter a) (wordOfLetter j) else 0) =
      A σ (wordOfLetter a) (wordOfLetter j) * A σ (wordOfLetter b) (wordOfLetter j) := by
  have s := magnus_stuffle_length_two hPicZeroTorsionFree hμ (ρ σ (bv j : V)) a b
  have c1 : μ (ρ σ (bv j : V)) [a, b] = _ := magnus_act_basis_eq_wordOfLetter_column hμ hA σ (wordOfPair a b) j
  have c2 : μ (ρ σ (bv j : V)) [b, a] = _ := magnus_act_basis_eq_wordOfLetter_column hμ hA σ (wordOfPair b a) j
  have c3 : μ (ρ σ (bv j : V)) [a] = _ := magnus_act_basis_eq_wordOfLetter_column hμ hA σ (wordOfLetter a) j
  have c4 : μ (ρ σ (bv j : V)) [b] = _ := magnus_act_basis_eq_wordOfLetter_column hμ hA σ (wordOfLetter b) j
  rw [c1, c2, c3, c4] at s
  exact s

theorem stuffleMatrix_magnusAction_relation (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) R bv) (hμ : IsMagnusSeries₂ p bv μ)
    (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0) :
    (stuffleMatrix (p := p) (h := R)) * Matrix.of (repMatrixComplexPadic p A σ) =
      Matrix.of (repMatrixComplexPadic p A σ) * stuffleMatrix (p := p) (h := R) := by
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
    rw [magnusAction_wordOfPair_wordOfPair hμ hA σ a b j j]
    have hR := congrArg (padicIntToComplexPadic p) (magnusAction_column_stuffle hPicZeroTorsionFree hμ hA σ a b j)
    simp only [map_add, map_mul, apply_ite (padicIntToComplexPadic p), map_zero] at hR
    simp only [padicIntToComplexPadic] at hR ⊢
    rw [map_mul]
    exact hR
  · rw [stuffleMatrix_mul_apply, g5_mulQ2]
    simp only [Matrix.of_apply, repMatrixComplexPadic]
    rw [magnusAction_wordOfPair_wordOfPair hμ hA σ a b m j, magnusAction_wordOfPair_wordOfPair hμ hA σ b a m j,
      magnusAction_wordOfPair_wordOfPair hμ hA σ a b j m, hz]
    simp only [map_mul, map_zero, ite_self, add_zero]
    ring

end Grp


variable (p)

theorem derivative_symmetric_part_eq {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {R : ℕ}
    {b : Fin R → (⊤ : Subgroup V)} {ρ : H0 →* MulAut V} {μ : V → List (Fin R) → ℤ_[p]}
    {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe R 2) (nonemptyWordLe R 2) ℤ_[p]}
    {Θ : nonemptyWordLe R 2 → nonemptyWordLe R 2 → ℂ_[p]} (hPicZeroTorsionFree : IsFreeProPBasis p (⊤ : Subgroup V) R b)
    (hμ : IsMagnusSeries₂ p b μ) (hA : isMagnusCoordAction p ρ μ 2 A)
    (hΘ : isSenDerivMatrix p H0 (repMatrixComplexPadic p A) Θ) (i l j : Fin R) :
    Θ (wordOfPair i l) (wordOfLetter j) + Θ (wordOfPair l i) (wordOfLetter j) =
        (if j = l then lengthOneBlock p Θ i j else 0) + (if j = i then lengthOneBlock p Θ l j else 0) -
          (if i = l then lengthOneBlock p Θ i j else 0) := by
  have hc : (stuffleMatrix (p := p) (h := R)) * Matrix.of Θ =
      Matrix.of Θ * stuffleMatrix (p := p) (h := R) :=
    commute_senDerivMatrix_of_commute_action H0 (repMatrixComplexPadic p A) Θ stuffleMatrix (fun σ w w' => stuffleMatrix_fix σ w w')
      (fun σ hσ => stuffleMatrix_magnusAction_relation hPicZeroTorsionFree hμ hA ⟨σ, hσ⟩) hΘ
  have h1 := congrFun (congrFun hc (wordOfPair i l)) (wordOfLetter j)
  rw [stuffleMatrix_mul_apply, g5_mulQ1] at h1
  simp only [Matrix.of_apply] at h1
  have h2 := (derivative_wordOfPair_eq_tensor_sum p hμ hA hΘ).2 i l j j
  rw [h2] at h1
  simp only [lengthOneBlock] at h1 ⊢
  split_ifs at h1 ⊢ <;> (try subst_vars) <;>
    first | linear_combination h1 | (exfalso; simp_all)

theorem derivSymmetricPart_holds : DerivSymmetricPart p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e μ A Θ hG
  obtain ⟨hP, hμ, hA, hΘ⟩ := hG
  exact derivative_symmetric_part_eq p (AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.surface_generators_free_basis p H0 V ρ g m α β x e hP) hμ hA hΘ

end

end AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
