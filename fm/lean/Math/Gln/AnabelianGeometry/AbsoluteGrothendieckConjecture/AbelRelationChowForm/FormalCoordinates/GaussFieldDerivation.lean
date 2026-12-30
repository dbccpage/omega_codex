import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.DecompositionDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.CoordinateGaloisAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DeterminantReduction.Main

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

theorem coeff_lineEval {CC : Type} [Field CC] {h : ℕ} (io : ℂ_[p] →+* CC) (t : Fin h → CC) (F : padicComplexPowerSeries p h) (n : ℕ) :
    PowerSeries.coeff n (lineEval io t F) =
      ∑ I ∈ Finset.univ.finsuppAntidiag n, io (coeff I F) * ∏ k, t k ^ I k := by
  classical
  have hs : HasSubst (fun k : Fin h => (PowerSeries.C (t k) * PowerSeries.X : PowerSeries CC)) :=
    hasSubst_of_constantCoeff_zero fun k => by
      rw [map_mul]; exact mul_eq_zero_of_right _ PowerSeries.constantCoeff_X
  have h1 : ∀ I : Fin h →₀ ℕ, coeff (Finsupp.single () n) (I.prod fun k m =>
      (PowerSeries.C (t k) * PowerSeries.X : PowerSeries CC) ^ m) =
      if ∑ k, I k = n then ∏ k, t k ^ I k else 0 := fun I => by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    change PowerSeries.coeff n _ = _
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, eq_comm (a := n)]
    split_ifs <;> simp
  rw [lineEval, PowerSeries.coeff_def (s := Finsupp.single () n) (by simp), coeff_subst hs,
    finsum_eq_sum_of_support_subset _ (s := Finset.univ.finsuppAntidiag n)]
  · refine Finset.sum_congr rfl fun I hI => ?_
    rw [h1, if_pos (Finset.mem_finsuppAntidiag.1 hI).1, coeff_map, smul_eq_mul]
  · intro I hI
    rw [Function.mem_support, h1] at hI
    exact Finset.mem_coe.2 (Finset.mem_finsuppAntidiag.2
      ⟨by_contra fun h => hI (by rw [if_neg h, smul_zero]), Finset.subset_univ _⟩)

theorem isEulerPrimitiveFamily_lineEval (G : GaussField₂ p (d + 1)) (t : Fin (d + 1 + e) → G.CC) (ht : ∀ j, t (Fin.castAdd e j) = G.θ j)
    (hu : ∀ l, t (Fin.natAdd (d + 1) l) = 0) (F : padicComplexPowerSeries p (d + 1 + e)) :
    IsEulerPrimitiveFamily G (lineEval G.io t F)
      (fun k => eulerInverse (lineEval G.io t (X (Fin.castAdd e k) * pderiv (R := ℂ_[p]) (Fin.castAdd e k) F))) := by
  classical
  have h0 : ∀ y ∈ (G.C' : Set G.CC) ∪ Set.range G.θ, y ∈ G.FF := fun y hy => by
    change y ∈ (G.FF : Set G.CC)
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure hy)
  have hio : ∀ a, G.io a ∈ G.FF := fun a => h0 _ (Or.inl ((G.memIffMemRangeEmbedding _).2 ⟨a, rfl⟩))
  have htF : ∀ m, t m ∈ G.FF := fun m => by
    induction m using Fin.addCases with
    | left j => rw [ht]; exact h0 _ (Or.inr ⟨j, rfl⟩)
    | right l => rw [hu]; exact G.FF.zero_mem
  have hm : ∀ (s : Finset (Fin (d + 1 + e))) (I : Fin (d + 1 + e) →₀ ℕ), ∏ k ∈ s, t k ^ I k ∈ G.FF := fun s I =>
    G.FF.prod_mem fun k _ => G.FF.pow_mem (htF k) _
  refine ⟨fun n => ?_, fun k => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp only [eulerInverse, PowerSeries.coeff_mk]; simp,
    fun L x0 F0 hL D hD k n => ?_⟩
  · rw [coeff_lineEval]; exact G.FF.sum_mem fun I _ => G.FF.mul_mem (hio _) (hm _ I)
  have hle : G.FF ≤ L := fun a ha => hL.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)
  obtain ⟨-, hadd, hmul, hC, hy, -⟩ := hD k
  have hz : D k 0 = 0 := hC 0 (Subfield.zero_mem _)
  have hv : ∀ m, D k (t m) = (if m = Fin.castAdd e k then 1 else 0) * t m := fun m => by
    induction m using Fin.addCases with
    | left j =>
      rw [ht]
      refine (hy j).trans ?_
      by_cases h : k = j
      · subst h; exact (if_pos rfl).trans (by rw [if_pos rfl, one_mul]; rfl)
      · exact (if_neg h).trans (by rw [if_neg fun h' => h (Fin.castAdd_injective _ _ h').symm, zero_mul])
    | right l => rw [hu, hz, mul_zero]
  have hp : ∀ (I : Fin (d + 1 + e) →₀ ℕ) (s : Finset (Fin (d + 1 + e))), D k (∏ m ∈ s, t m ^ I m) =
      (∑ m ∈ s, (I m : G.CC) * if m = Fin.castAdd e k then 1 else 0) * ∏ m ∈ s, t m ^ I m := fun I s => by
    induction s using Finset.induction_on with
    | empty => simpa using hC 1 (Subfield.one_mem _)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, hmul _ (hle (G.FF.pow_mem (htF a) _)) _ (hle (hm s I)), ih,
        Dx.derivation_pow_of_eq_mul hmul (hle (htF a)) (hv a)]
      ring
  have hs : ∀ s : Finset (Fin (d + 1 + e) →₀ ℕ), D k (∑ I ∈ s, G.io (coeff I F) * ∏ m, t m ^ I m) =
      ∑ I ∈ s, (I (Fin.castAdd e k) : G.CC) * G.io (coeff I F) * ∏ m, t m ^ I m := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd _ (hle (G.FF.mul_mem (hio _) (hm _ _))) _
        (hle (G.FF.sum_mem fun I _ => G.FF.mul_mem (hio _) (hm _ I))), ih, hmul _ (hle (hio _)) _ (hle (hm _ _)), hp,
        hC _ ((G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
  simp only [eulerInverse]
  rw [coeff_lineEval, hs, PowerSeries.coeff_mk, coeff_lineEval]
  simp only [coeff_X_mul_pderiv₄, map_mul, map_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.FormalCoordinates₂
