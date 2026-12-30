import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.FreeBasisStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.TruncatedTensorDerivation

namespace AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Magnus

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {R : ℕ}
  {b : Fin R → (⊤ : Subgroup V)} {ρ : H0 →* MulAut V} {μ : V → List (Fin R) → ℤ_[p]}
  {A3 : padicInertiaSubgroup p → Matrix (nonemptyWordLe R 3) (nonemptyWordLe R 3) ℤ_[p]}

variable (p) in
def magnusCoordLengthThree (μ : V → List (Fin R) → ℤ_[p]) (v : V) : nonemptyWordLe R 3 → ℂ_[p] :=
  fun w => padicIntToComplexPadic p (μ v w.1)

theorem padicIntToComplexPadic_wordSeriesMul₂ (x y : List (Fin R) → ℤ_[p]) (w : List (Fin R)) :
    padicIntToComplexPadic p (wordSeriesMul x y w) = wordSeriesMul (fun u => padicIntToComplexPadic p (x u)) (fun u => padicIntToComplexPadic p (y u)) w := by
  simp only [wordSeriesMul, map_sum, map_mul]

theorem magnusCoordLengthThree_mul (hμ : IsMagnusSeries₂ p b μ) (u v : V) :
    magnusCoordLengthThree p μ (u * v) = magnusCoordLengthThree p μ u + magnusCoordLengthThree p μ v +
      intStructureBilinear p (concatStructureConst R 3) (magnusCoordLengthThree p μ u) (magnusCoordLengthThree p μ v) := by
  funext w
  simp only [magnusCoordLengthThree, Pi.add_apply]
  rw [hμ.2.2.1, padicIntToComplexPadic_wordSeriesMul₂]
  exact wordSeriesMul_eq_add_concatStructureConst _ _ (by simp [hμ.2.1]) (by simp [hμ.2.1]) w

theorem repMatrix_mulVec_magnusCoordLengthThree (hA : isMagnusCoordAction p ρ μ 3 A3) (σ : H0) (v : V) :
    infiniteMatrixMulVec p (repMatrixComplexPadic p A3 σ) (magnusCoordLengthThree p μ v) = magnusCoordLengthThree p μ (ρ σ v) := by
  rw [infiniteMatrixMulVec_eq_sum]
  funext w
  simp only [magnusCoordLengthThree, repMatrixComplexPadic]
  rw [hA.1 σ v w]
  simp only [padicIntToComplexPadic, map_sum, map_mul]

theorem magnusCoordLengthThree_basis (hμ : IsMagnusSeries₂ p b μ) (j : Fin R) :
    magnusCoordLengthThree p μ (b j : V) = Pi.single (letterWordLeThree j) 1 := by
  funext w
  simp only [magnusCoordLengthThree, hμ.2.2.2, wordSeriesOnePlusX, Pi.single_apply]
  have hne : w.1 ≠ [] := fun e => by have := w.2.1; rw [e] at this; simp at this
  by_cases hw : w = letterWordLeThree j
  · subst hw
    simp [letterWordLeThree]
  · rw [if_neg hw, if_neg]
    · simp
    · rintro (e | e)
      · exact hne e
      · exact hw (Subtype.ext e)

theorem span_magnusCoordLengthThree_eq_top (hμ : IsMagnusSeries₂ p b μ) :
    Submodule.span ℂ_[p] (Set.range (magnusCoordLengthThree p μ)) = ⊤ := by
  set S := Submodule.span ℂ_[p] (Set.range (magnusCoordLengthThree p μ)) with hS
  have hmu : ∀ v, magnusCoordLengthThree p μ v ∈ S := fun v => Submodule.subset_span ⟨v, rfl⟩
  have hcat : ∀ u v, intStructureBilinear p (concatStructureConst R 3) (magnusCoordLengthThree p μ u) (magnusCoordLengthThree p μ v) ∈ S := by
    intro u v
    have e := magnusCoordLengthThree_mul hμ u v
    have : intStructureBilinear p (concatStructureConst R 3) (magnusCoordLengthThree p μ u) (magnusCoordLengthThree p μ v) =
        magnusCoordLengthThree p μ (u * v) - magnusCoordLengthThree p μ u - magnusCoordLengthThree p μ v := by
      rw [e]; abel
    rw [this]
    exact S.sub_mem (S.sub_mem (hmu _) (hmu _)) (hmu _)
  set bb := fun j : Fin R => (b j : V) with hbb
  have h1 : ∀ j, (Pi.single (letterWordLeThree j) 1 : nonemptyWordLe R 3 → ℂ_[p]) ∈ S := fun j => by
    rw [← magnusCoordLengthThree_basis hμ j]; exact hmu _
  have h2e : ∀ j k, (Pi.single (pairWordLeThree j k) 1 : nonemptyWordLe R 3 → ℂ_[p]) =
      intStructureBilinear p (concatStructureConst R 3) (magnusCoordLengthThree p μ (bb j)) (magnusCoordLengthThree p μ (bb k)) := by
    intro j k
    rw [magnusCoordLengthThree_basis hμ, magnusCoordLengthThree_basis hμ,
      cat_single (letterWordLeThree j) (letterWordLeThree k) (pairWordLeThree j k) rfl]
  have h3 : ∀ j k q, (Pi.single (wordThreeLengthThree j k q) 1 : nonemptyWordLe R 3 → ℂ_[p]) ∈ S := by
    intro j k q
    have e1 : (Pi.single (wordThreeLengthThree j k q) 1 : nonemptyWordLe R 3 → ℂ_[p]) =
        intStructureBilinear p (concatStructureConst R 3) (Pi.single (pairWordLeThree j k) 1) (magnusCoordLengthThree p μ (bb q)) := by
      rw [magnusCoordLengthThree_basis hμ, cat_single (pairWordLeThree j k) (letterWordLeThree q) (wordThreeLengthThree j k q) rfl]
    have e2 : intStructureBilinear p (concatStructureConst R 3) (magnusCoordLengthThree p μ (bb j)) (magnusCoordLengthThree p μ (bb k)) =
        magnusCoordLengthThree p μ (bb j * bb k) - magnusCoordLengthThree p μ (bb j) - magnusCoordLengthThree p μ (bb k) := by
      rw [magnusCoordLengthThree_mul hμ]; abel
    rw [e1, h2e, e2, bil_sub_left, bil_sub_left]
    exact S.sub_mem (S.sub_mem (hcat _ _) (hcat _ _)) (hcat _ _)
  have hall : ∀ w, (Pi.single w 1 : nonemptyWordLe R 3 → ℂ_[p]) ∈ S := by
    intro w
    obtain ⟨t, rfl⟩ := wordLeThreeEnum_bij.2 w
    rcases t with j | ⟨j, k⟩ | ⟨j, k, q⟩
    · exact h1 j
    · show (Pi.single (pairWordLeThree j k) 1 : nonemptyWordLe R 3 → ℂ_[p]) ∈ S
      rw [h2e]; exact hcat _ _
    · exact h3 j k q
  refine Submodule.eq_top_iff'.2 fun x => ?_
  rw [← Finset.univ_sum_single x]
  refine S.sum_mem fun w _ => ?_
  have : (Pi.single w (x w) : nonemptyWordLe R 3 → ℂ_[p]) = x w • Pi.single w 1 := by
    funext u
    simp [Pi.single_apply]
  rw [this]
  exact S.smul_mem _ (hall w)

theorem magnusAction_map_concat_length_three (hμ : IsMagnusSeries₂ p b μ) (hA : isMagnusCoordAction p ρ μ 3 A3) :
    ∀ σ ∈ H0, ∀ x y, infiniteMatrixMulVec p (repMatrixComplexPadic p A3 σ) (intStructureBilinear p (concatStructureConst R 3) x y) =
      intStructureBilinear p (concatStructureConst R 3) (infiniteMatrixMulVec p (repMatrixComplexPadic p A3 σ) x)
        (infiniteMatrixMulVec p (repMatrixComplexPadic p A3 σ) y) := by
  intro σ hσ
  set σ' : H0 := ⟨σ, hσ⟩
  set M := repMatrixComplexPadic p A3 σ with hMdef
  set c := concatStructureConst R 3 with hc
  have hM : M = repMatrixComplexPadic p A3 (σ' : padicInertiaSubgroup p) := rfl
  have h0 : ∀ u v, infiniteMatrixMulVec p M (intStructureBilinear p c (magnusCoordLengthThree p μ u) (magnusCoordLengthThree p μ v)) =
      intStructureBilinear p c (infiniteMatrixMulVec p M (magnusCoordLengthThree p μ u)) (infiniteMatrixMulVec p M (magnusCoordLengthThree p μ v)) := by
    intro u v
    have e : intStructureBilinear p c (magnusCoordLengthThree p μ u) (magnusCoordLengthThree p μ v) =
        magnusCoordLengthThree p μ (u * v) - magnusCoordLengthThree p μ u - magnusCoordLengthThree p μ v := by
      rw [magnusCoordLengthThree_mul hμ]; abel
    rw [e, infiniteMatrixMulVec_sub, infiniteMatrixMulVec_sub, hM]
    simp only [repMatrix_mulVec_magnusCoordLengthThree hA]
    rw [map_mul, magnusCoordLengthThree_mul hμ]
    abel
  let F : (nonemptyWordLe R 3 → ℂ_[p]) → (nonemptyWordLe R 3 → ℂ_[p]) → nonemptyWordLe R 3 → ℂ_[p] :=
    fun x y => infiniteMatrixMulVec p M (intStructureBilinear p c x y) -
      intStructureBilinear p c (infiniteMatrixMulVec p M x) (infiniteMatrixMulVec p M y)
  let Lx : (nonemptyWordLe R 3 → ℂ_[p]) → (nonemptyWordLe R 3 → ℂ_[p]) →ₗ[ℂ_[p]]
      (nonemptyWordLe R 3 → ℂ_[p]) := fun y =>
    { toFun := fun x => F x y
      map_add' := fun x x' => by
        simp only [F, intStructureBilinear_add_left, infiniteMatrixMulVec_add]
        abel
      map_smul' := fun a x => by
        simp only [F, intStructureBilinear_smul_left, infiniteMatrixMulVec_smul, RingHom.id_apply, smul_sub] }
  let Ly : (nonemptyWordLe R 3 → ℂ_[p]) → (nonemptyWordLe R 3 → ℂ_[p]) →ₗ[ℂ_[p]]
      (nonemptyWordLe R 3 → ℂ_[p]) := fun x =>
    { toFun := fun y => F x y
      map_add' := fun y y' => by
        simp only [F, intStructureBilinear_add_right, infiniteMatrixMulVec_add]
        abel
      map_smul' := fun a y => by
        simp only [F, intStructureBilinear_smul_right, infiniteMatrixMulVec_smul, RingHom.id_apply, smul_sub] }
  have hsp := span_magnusCoordLengthThree_eq_top hμ
  have hA' : ∀ v, ∀ x, F x (magnusCoordLengthThree p μ v) = 0 := by
    intro v x
    have := LinearMap.ext_on_range hsp (f := Lx (magnusCoordLengthThree p μ v)) (g := 0)
      (fun u => by simp only [Lx, F, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]; rw [h0, sub_self])
    exact LinearMap.congr_fun this x
  intro x y
  have := LinearMap.ext_on_range hsp (f := Ly x) (g := 0)
    (fun v => by simp only [Ly, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]; exact hA' v x)
  exact sub_eq_zero.1 (LinearMap.congr_fun this y)

end Magnus


variable (p)

theorem derivativeIsDerivationLengthThree_holds : DerivativeIsDerivationLengthThree p := by
  intro H0 V _ _ _ _ _ _ ρ R b μ A3 Θ3 hG
  obtain ⟨-, hμ, hA3, hD3⟩ := hG
  have hL := senDeriv_leibniz_concatStructureConst p H0 (repMatrixComplexPadic p A3) Θ3 hD3 (magnusAction_map_concat_length_three hμ hA3)
  intro w u v z hz
  have h := congrFun (hL (Pi.single u 1) (Pi.single v 1)) w
  rw [cat_single u v z hz] at h
  simp only [infiniteMatrixMulVec_eq_sum, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  rw [h, Pi.add_apply]
  congr 1
  · unfold intStructureBilinear
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
    simp only [concatStructureConst, Pi.single_eq_same, mul_one]
    split_ifs <;> simp
  · unfold intStructureBilinear
    rw [Finset.sum_eq_single u (fun a _ ha => Finset.sum_eq_zero fun b _ => by
      simp [Pi.single_apply, ha]) (by simp)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [concatStructureConst, Pi.single_eq_same, one_mul]
    split_ifs <;> simp

end

end AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities
