import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthThreeStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeEquations

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Alg

variable {h : ℕ}

theorem wordSeriesMul_eq_add_concatStructureConst (x y : List (Fin h) → ℂ_[p]) (hx : x [] = 1) (hy : y [] = 1)
    (w : nonemptyWordLe h 3) :
    wordSeriesMul x y w.1 = x w.1 + y w.1 +
      intStructureBilinear p (concatStructureConst h 3) (fun a => x a.1) (fun b => y b.1) w := by
  obtain ⟨t, rfl⟩ := wordLeThreeEnum_bij.2 w
  rcases t with j | ⟨j, k⟩ | ⟨j, k, q⟩ <;>
  · simp only [wordLeThreeEnum, Sum.elim_inl, Sum.elim_inr, intStructureBilinear, sum_nonemptyWordLe_three, concatStructureConst,
      letterWordLeThree, pairWordLeThree, wordThreeLengthThree]
    simp [wordSeriesMul, Finset.sum_range_succ, hx, hy, ite_and, Finset.sum_add_distrib]
    try ring

theorem bil_sub_left (c : nonemptyWordLe h 3 → nonemptyWordLe h 3 → nonemptyWordLe h 3 → ℤ)
    (x x' y : nonemptyWordLe h 3 → ℂ_[p]) :
    intStructureBilinear p c (x - x') y = intStructureBilinear p c x y - intStructureBilinear p c x' y := by
  funext k
  simp only [intStructureBilinear, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]

theorem infiniteMatrixMulVec_sub (A : nonemptyWordLe h 3 → nonemptyWordLe h 3 → ℂ_[p]) (v v' : nonemptyWordLe h 3 → ℂ_[p]) :
    infiniteMatrixMulVec p A (v - v') = infiniteMatrixMulVec p A v - infiniteMatrixMulVec p A v' := by
  rw [infiniteMatrixMulVec_eq_sum, infiniteMatrixMulVec_eq_sum, infiniteMatrixMulVec_eq_sum]
  funext i
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem cat_single (a b c : nonemptyWordLe h 3) (hc : c.1 = a.1 ++ b.1) :
    intStructureBilinear p (concatStructureConst h 3) (Pi.single a 1) (Pi.single b 1) = Pi.single c 1 := by
  funext w
  unfold intStructureBilinear
  rw [Finset.sum_eq_single a (fun u _ hu => Finset.sum_eq_zero fun v _ => by
    simp [Pi.single_apply, hu]) (by simp)]
  rw [Finset.sum_eq_single b (fun v _ hv => by simp [Pi.single_apply, hv]) (by simp)]
  simp only [Pi.single_eq_same, mul_one, concatStructureConst, Pi.single_apply]
  by_cases hw : w = c
  · subst hw
    simp [hc]
  · rw [if_neg hw, if_neg, Int.cast_zero]
    intro e
    exact hw (Subtype.ext (e.symm.trans hc.symm))

end Alg

section Magnus

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {g : ℕ}
  {gen : Fin g × Fin 2 → V} {ρ : H0 →* MulAut V} {μ : V → List (Fin (g * 2)) → ℤ_[p]}
  {A3 : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 3) (nonemptyWordLe (g * 2) 3) ℤ_[p]}

variable (p) in
def magnusCoordsLengthThree (μ : V → List (Fin (g * 2)) → ℤ_[p]) (v : V) : nonemptyWordLe (g * 2) 3 → ℂ_[p] :=
  fun w => padicIntToComplexPadic p (μ v w.1)

theorem padicIntToComplexPadic_wordSeriesMul (x y : List (Fin (g * 2)) → ℤ_[p]) (w : List (Fin (g * 2))) :
    padicIntToComplexPadic p (wordSeriesMul x y w) = wordSeriesMul (fun u => padicIntToComplexPadic p (x u)) (fun u => padicIntToComplexPadic p (y u)) w := by
  simp only [wordSeriesMul, map_sum, map_mul]

theorem magnusCoordsLengthThree_mul (hμ : isMagnusSeries p gen μ) (u v : V) :
    magnusCoordsLengthThree p μ (u * v) = magnusCoordsLengthThree p μ u + magnusCoordsLengthThree p μ v +
      intStructureBilinear p (concatStructureConst (g * 2) 3) (magnusCoordsLengthThree p μ u) (magnusCoordsLengthThree p μ v) := by
  funext w
  simp only [magnusCoordsLengthThree, Pi.add_apply]
  rw [hμ.2.2.1, padicIntToComplexPadic_wordSeriesMul]
  exact wordSeriesMul_eq_add_concatStructureConst _ _ (by simp [hμ.2.1]) (by simp [hμ.2.1]) w

theorem app_mu (hA : isMagnusCoordAction p ρ μ 3 A3) (σ : H0) (v : V) :
    infiniteMatrixMulVec p (repMatrixComplexPadic p A3 σ) (magnusCoordsLengthThree p μ v) = magnusCoordsLengthThree p μ (ρ σ v) := by
  rw [infiniteMatrixMulVec_eq_sum]
  funext w
  simp only [magnusCoordsLengthThree, repMatrixComplexPadic]
  rw [hA.1 σ v w]
  simp only [padicIntToComplexPadic, map_sum, map_mul]

theorem magnusCoordsLengthThree_gen (hμ : isMagnusSeries p gen μ) (j : Fin (g * 2)) :
    magnusCoordsLengthThree p μ (surfaceBasisTop gen j : V) = Pi.single (letterWordLeThree j) 1 := by
  funext w
  simp only [magnusCoordsLengthThree, hμ.2.2.2, wordSeriesOnePlusX, Pi.single_apply]
  have hne : w.1 ≠ [] := fun e => by have := w.2.1; rw [e] at this; simp at this
  by_cases hw : w = letterWordLeThree j
  · subst hw
    simp [letterWordLeThree]
  · rw [if_neg hw, if_neg]
    · simp
    · rintro (e | e)
      · exact hne e
      · exact hw (Subtype.ext e)

theorem span_magnusCoordsLengthThree_eq_top (hμ : isMagnusSeries p gen μ) :
    Submodule.span ℂ_[p] (Set.range (magnusCoordsLengthThree p μ)) = ⊤ := by
  set S := Submodule.span ℂ_[p] (Set.range (magnusCoordsLengthThree p μ)) with hS
  have hmu : ∀ v, magnusCoordsLengthThree p μ v ∈ S := fun v => Submodule.subset_span ⟨v, rfl⟩
  have hcat : ∀ u v, intStructureBilinear p (concatStructureConst (g * 2) 3) (magnusCoordsLengthThree p μ u) (magnusCoordsLengthThree p μ v) ∈ S := by
    intro u v
    have e := magnusCoordsLengthThree_mul hμ u v
    have : intStructureBilinear p (concatStructureConst (g * 2) 3) (magnusCoordsLengthThree p μ u) (magnusCoordsLengthThree p μ v) =
        magnusCoordsLengthThree p μ (u * v) - magnusCoordsLengthThree p μ u - magnusCoordsLengthThree p μ v := by
      rw [e]; abel
    rw [this]
    exact S.sub_mem (S.sub_mem (hmu _) (hmu _)) (hmu _)
  set b := fun j : Fin (g * 2) => (surfaceBasisTop gen j : V) with hb
  have h1 : ∀ j, (Pi.single (letterWordLeThree j) 1 : nonemptyWordLe (g * 2) 3 → ℂ_[p]) ∈ S := fun j => by
    rw [← magnusCoordsLengthThree_gen hμ j]; exact hmu _
  have h2e : ∀ j k, (Pi.single (pairWordLeThree j k) 1 : nonemptyWordLe (g * 2) 3 → ℂ_[p]) =
      intStructureBilinear p (concatStructureConst (g * 2) 3) (magnusCoordsLengthThree p μ (b j)) (magnusCoordsLengthThree p μ (b k)) := by
    intro j k
    rw [magnusCoordsLengthThree_gen hμ, magnusCoordsLengthThree_gen hμ,
      cat_single (letterWordLeThree j) (letterWordLeThree k) (pairWordLeThree j k) rfl]
  have h3 : ∀ j k q, (Pi.single (wordThreeLengthThree j k q) 1 : nonemptyWordLe (g * 2) 3 → ℂ_[p]) ∈ S := by
    intro j k q
    have e1 : (Pi.single (wordThreeLengthThree j k q) 1 : nonemptyWordLe (g * 2) 3 → ℂ_[p]) =
        intStructureBilinear p (concatStructureConst (g * 2) 3) (Pi.single (pairWordLeThree j k) 1) (magnusCoordsLengthThree p μ (b q)) := by
      rw [magnusCoordsLengthThree_gen hμ, cat_single (pairWordLeThree j k) (letterWordLeThree q) (wordThreeLengthThree j k q) rfl]
    have e2 : intStructureBilinear p (concatStructureConst (g * 2) 3) (magnusCoordsLengthThree p μ (b j)) (magnusCoordsLengthThree p μ (b k)) =
        magnusCoordsLengthThree p μ (b j * b k) - magnusCoordsLengthThree p μ (b j) - magnusCoordsLengthThree p μ (b k) := by
      rw [magnusCoordsLengthThree_mul hμ]; abel
    rw [e1, h2e, e2, bil_sub_left, bil_sub_left]
    exact S.sub_mem (S.sub_mem (hcat _ _) (hcat _ _)) (hcat _ _)
  have hall : ∀ w, (Pi.single w 1 : nonemptyWordLe (g * 2) 3 → ℂ_[p]) ∈ S := by
    intro w
    obtain ⟨t, rfl⟩ := wordLeThreeEnum_bij.2 w
    rcases t with j | ⟨j, k⟩ | ⟨j, k, q⟩
    · exact h1 j
    · show (Pi.single (pairWordLeThree j k) 1 : nonemptyWordLe (g * 2) 3 → ℂ_[p]) ∈ S
      rw [h2e]; exact hcat _ _
    · exact h3 j k q
  refine Submodule.eq_top_iff'.2 fun x => ?_
  rw [← Finset.univ_sum_single x]
  refine S.sum_mem fun w _ => ?_
  have : (Pi.single w (x w) : nonemptyWordLe (g * 2) 3 → ℂ_[p]) = x w • Pi.single w 1 := by
    funext u
    simp [Pi.single_apply]
  rw [this]
  exact S.smul_mem _ (hall w)

theorem magnus_action_multiplicative_length_three (hμ : isMagnusSeries p gen μ) (hA : isMagnusCoordAction p ρ μ 3 A3) :
    ∀ σ ∈ H0, ∀ x y, infiniteMatrixMulVec p (repMatrixComplexPadic p A3 σ) (intStructureBilinear p (concatStructureConst (g * 2) 3) x y) =
      intStructureBilinear p (concatStructureConst (g * 2) 3) (infiniteMatrixMulVec p (repMatrixComplexPadic p A3 σ) x)
        (infiniteMatrixMulVec p (repMatrixComplexPadic p A3 σ) y) := by
  intro σ hσ
  set σ' : H0 := ⟨σ, hσ⟩
  set M := repMatrixComplexPadic p A3 σ with hMdef
  set c := concatStructureConst (g * 2) 3 with hc
  have hM : M = repMatrixComplexPadic p A3 (σ' : padicInertiaSubgroup p) := rfl
  have h0 : ∀ u v, infiniteMatrixMulVec p M (intStructureBilinear p c (magnusCoordsLengthThree p μ u) (magnusCoordsLengthThree p μ v)) =
      intStructureBilinear p c (infiniteMatrixMulVec p M (magnusCoordsLengthThree p μ u)) (infiniteMatrixMulVec p M (magnusCoordsLengthThree p μ v)) := by
    intro u v
    have e : intStructureBilinear p c (magnusCoordsLengthThree p μ u) (magnusCoordsLengthThree p μ v) =
        magnusCoordsLengthThree p μ (u * v) - magnusCoordsLengthThree p μ u - magnusCoordsLengthThree p μ v := by
      rw [magnusCoordsLengthThree_mul hμ]; abel
    rw [e, infiniteMatrixMulVec_sub, infiniteMatrixMulVec_sub, hM]
    simp only [app_mu hA]
    rw [map_mul, magnusCoordsLengthThree_mul hμ]
    abel
  let F : (nonemptyWordLe (g * 2) 3 → ℂ_[p]) → (nonemptyWordLe (g * 2) 3 → ℂ_[p]) → nonemptyWordLe (g * 2) 3 → ℂ_[p] :=
    fun x y => infiniteMatrixMulVec p M (intStructureBilinear p c x y) -
      intStructureBilinear p c (infiniteMatrixMulVec p M x) (infiniteMatrixMulVec p M y)
  let Lx : (nonemptyWordLe (g * 2) 3 → ℂ_[p]) → (nonemptyWordLe (g * 2) 3 → ℂ_[p]) →ₗ[ℂ_[p]]
      (nonemptyWordLe (g * 2) 3 → ℂ_[p]) := fun y =>
    { toFun := fun x => F x y
      map_add' := fun x x' => by
        simp only [F, intStructureBilinear_add_left, infiniteMatrixMulVec_add]
        abel
      map_smul' := fun a x => by
        simp only [F, intStructureBilinear_smul_left, infiniteMatrixMulVec_smul, RingHom.id_apply, smul_sub] }
  let Ly : (nonemptyWordLe (g * 2) 3 → ℂ_[p]) → (nonemptyWordLe (g * 2) 3 → ℂ_[p]) →ₗ[ℂ_[p]]
      (nonemptyWordLe (g * 2) 3 → ℂ_[p]) := fun x =>
    { toFun := fun y => F x y
      map_add' := fun y y' => by
        simp only [F, intStructureBilinear_add_right, infiniteMatrixMulVec_add]
        abel
      map_smul' := fun a y => by
        simp only [F, intStructureBilinear_smul_right, infiniteMatrixMulVec_smul, RingHom.id_apply, smul_sub] }
  have hsp := span_magnusCoordsLengthThree_eq_top hμ
  have hA' : ∀ v, ∀ x, F x (magnusCoordsLengthThree p μ v) = 0 := by
    intro v x
    have := LinearMap.ext_on_range hsp (f := Lx (magnusCoordsLengthThree p μ v)) (g := 0)
      (fun u => by simp only [Lx, F, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]; rw [h0, sub_self])
    exact LinearMap.congr_fun this x
  intro x y
  have := LinearMap.ext_on_range hsp (f := Ly x) (g := 0)
    (fun v => by simp only [Ly, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]; exact hA' v x)
  exact sub_eq_zero.1 (LinearMap.congr_fun this y)

end Magnus

variable (p)

theorem deriv_lengthThree_leibniz : derivLengthThreeLeibniz p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e μ A Θ hG A3 hA3 Θ3 hD3
  obtain ⟨-, -, hμ, -, -⟩ := hG
  have hL := senDeriv_leibniz_concatStructureConst p H0 (repMatrixComplexPadic p A3) Θ3 hD3 (magnus_action_multiplicative_length_three hμ hA3)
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

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
