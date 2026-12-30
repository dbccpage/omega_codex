import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.NormalFormWeight

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration

section
variable (p : ℕ) [Fact p.Prime] (g : ℕ) (hg : 1 ≤ g)
  (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) (w n N r : ℕ)

noncomputable def OffHyperbolicCoeff (a b : SL g) : ℤ :=
  if a.1 = ⟨0, hg⟩ ∨ b.1 = ⟨0, hg⟩ then 0 else
    padicIntRepresentative p r (∑ i : Fin g, (κ (Pi.single (i, true) 1) a * κ (Pi.single (i, false) 1) b -
      κ (Pi.single (i, false) 1) a * κ (Pi.single (i, true) 1) b))

theorem freeAlgebraWord_rewriting_identity (u v : List (SL g)) :
    freeAlgebraWord (u ++ (⟨0, hg⟩, false) :: (⟨0, hg⟩, true) :: v) =
      freeAlgebraWord (u ++ (⟨0, hg⟩, true) :: (⟨0, hg⟩, false) :: v) +
      ∑ a : SL g, ∑ b : SL g, OffHyperbolicCoeff p g hg κ r a b • freeAlgebraWord (u ++ a :: b :: v) -
      freeAlgebraWord u * adaptedSymplecticElement p r g hg κ * freeAlgebraWord v := by
  have hm : ∀ a b : SL g, (freeAlgebraWord (u ++ a :: b :: v) : FreeAlgebra ℤ (SL g)) =
      freeAlgebraWord u * (FreeAlgebra.ι ℤ a * FreeAlgebra.ι ℤ b) * freeAlgebraWord v := fun a b => by
    rw [freeAlgebraWord_append, freeAlgebraWord_cons, freeAlgebraWord_cons]; simp only [mul_assoc]
  simp only [hm]
  unfold adaptedSymplecticElement OffHyperbolicCoeff
  simp only [mul_add, add_mul, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]
  abel

theorem mk_freeAlgebraWord_mem_J_length (e : List (SL g)) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (freeAlgebraWord e)) ∈ J p g w n (w * e.length) := by
  have h := PadicSections.MagnusFiltration.LetterRaisingWeights.list_mem (fun a => SurfaceWordRing.mk p g w n (s3back p N g κ (FreeAlgebra.ι ℤ a)))
    (fun a => backι_mem p N g w n κ a) e
  rw [freeAlgebraWord, map_list_prod, map_list_prod, List.map_map, List.map_map]; exact h

theorem isCloseToNormalForm_mul_symplecticElement (hg3 : 3 ≤ g) (hκ : S2Adapted p g (by omega) κ) (hw : r + 1 ≤ w)
    (hnN : n ≤ N) (hrN : r ≤ N) (u v : List (SL g)) :
    IsCloseToNormalForm p g hg κ w n N r (u.length + 2 + v.length) (freeAlgebraWord u * adaptedSymplecticElement p r g hg κ * freeAlgebraWord v) := by
  refine ⟨0, by simp, by simp [M3Homog], ?_, ?_⟩
  · rw [map_mul, map_mul, symplecticQuotientMap_adaptedSymplecticElement, mul_zero, zero_mul]; simp [wordCombToFreeAlgebra]
  · rw [show wordCombToFreeAlgebra (0 : IntWordComb (SL g)) = 0 by simp [wordCombToFreeAlgebra], map_zero, map_zero, zero_sub]
    refine neg_mem ?_
    rw [map_mul, map_mul, map_mul, map_mul]
    have h := mul_mem (mul_mem (mk_freeAlgebraWord_mem_J_length p g κ w n N u)
      (mk_adaptedSymplecticElement_mem_J p g hg3 κ hκ w n N r hw hnN hrN)) (mk_freeAlgebraWord_mem_J_length p g κ w n N v)
    refine anti (le_of_eq ?_) h
    ring

theorem isCloseToNormalForm_of_letterInversions_lt (hg3 : 3 ≤ g) (hκ : S2Adapted p g (by omega) κ) (hw : r + 1 ≤ w)
    (hnN : n ≤ N) (hrN : r ≤ N) : ∀ (m : ℕ) (e : List (SL g)), letterInversions hg e < m →
    IsCloseToNormalForm p g hg κ w n N r e.length (freeAlgebraWord e) := by
  intro m
  induction m with
  | zero => intro e he; omega
  | succ m ih =>
    intro e he
    by_cases hn : SNormal hg e
    · exact isCloseToNormalForm_word p g hg κ w n N r e hn
    · obtain ⟨u, v, rfl⟩ := exists_append_of_not_normal hg e hn
      have hl : ∀ a b : SL g, (u ++ a :: b :: v).length =
          (u ++ (⟨0, hg⟩, false) :: (⟨0, hg⟩, true) :: v).length := by intro a b; simp
      rw [freeAlgebraWord_rewriting_identity p g hg κ r u v]
      refine isCloseToNormalForm_sub p g hg κ w n N r _ (isCloseToNormalForm_add p g hg κ w n N r _ ?_ ?_) ?_
      · have := ih (u ++ (⟨0, hg⟩, true) :: (⟨0, hg⟩, false) :: v)
          (by have := letterInversions_swap_lt hg u v; omega)
        rwa [hl] at this
      · apply isCloseToNormalForm_sum; intro a _
        apply isCloseToNormalForm_sum; intro b _
        by_cases hab : a.1 = ⟨0, hg⟩ ∨ b.1 = ⟨0, hg⟩
        · rw [show OffHyperbolicCoeff p g hg κ r a b = 0 from if_pos hab, zero_smul]
          exact isCloseToNormalForm_zero p g hg κ w n N r _
        · rw [not_or] at hab
          apply isCloseToNormalForm_smul
          have := ih (u ++ a :: b :: v) (by have := letterInversions_pair_lt hg a b hab.1 hab.2 u v; omega)
          rwa [hl a b] at this
      · have := isCloseToNormalForm_mul_symplecticElement p g hg κ w n N r hg3 hκ hw hnN hrN u v
        rwa [show u.length + 2 + v.length =
          (u ++ (⟨0, hg⟩, false) :: (⟨0, hg⟩, true) :: v).length by simp; omega] at this

theorem mk_normalForm_sub_word_mem_weightIdeal (hg3 : 3 ≤ g) (hκ : S2Adapted p g (by omega) κ) (hw : r + 1 ≤ w)
    (hnN : n ≤ N) (hrN : r ≤ N)
    (hU : ∀ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal hg l) →
      SymplecticQuotientMap p r g hg κ (wordCombToFreeAlgebra s) = 0 → s = 0) (e : List (SL g)) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra (PadicSections.MagnusFiltration.rankThreeNormalForm p r g hg κ e))) -
      SurfaceWordRing.mk p g w n (s3back p N g κ (freeAlgebraWord e)) ∈ J p g w n (w * e.length + r) := by
  obtain ⟨s, hs1, _, hs3, hs4⟩ :=
    isCloseToNormalForm_of_letterInversions_lt p g hg κ w n N r hg3 hκ hw hnN hrN _ e (Nat.lt_succ_self _)
  rw [normalForm_eq_of_symplecticQuotientMap_eq p r g hg κ hU e s hs1 hs3]; exact hs4

noncomputable def AdaptedWordAddHom : IntWordComb (SL g) →+ SurfaceWordRing p g w n :=
  (SurfaceWordRing.mk p g w n).toAddMonoidHom.comp ((s3back p N g κ).toRingHom.toAddMonoidHom.comp
    (Finsupp.linearCombination ℤ (fun l => (freeAlgebraWord l : FreeAlgebra ℤ (SL g)))).toAddMonoidHom)

theorem adaptedWordAddHom_apply (s : IntWordComb (SL g)) :
    AdaptedWordAddHom p g κ w n N s = SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra s)) := by
  rw [wordCombToFreeAlgebra_eq_linearCombination]; rfl

theorem mk_wordNormalFormHom_sub_mem_weightIdeal (hg3 : 3 ≤ g) (hκ : S2Adapted p g (by omega) κ) (hw : r + 1 ≤ w)
    (hnN : n ≤ N) (hrN : r ≤ N)
    (hU : ∀ s : IntWordComb (SL g), (∀ l ∈ s.support, SNormal hg l) →
      SymplecticQuotientMap p r g hg κ (wordCombToFreeAlgebra s) = 0 → s = 0) {k : ℕ} {z : IntWordComb (SL g)}
    (hz : z ∈ WordWeightFiltration p (fun _ => w) k) :
    SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra (wordNormalFormHom p r g hg κ z))) -
      SurfaceWordRing.mk p g w n (s3back p N g κ (wordCombToFreeAlgebra z)) ∈ J p g w n (k + r) := by
  rw [← adaptedWordAddHom_apply, ← adaptedWordAddHom_apply]
  have e1 : wordNormalFormHom p r g hg κ z = ∑ e ∈ z.support, z e • PadicSections.MagnusFiltration.rankThreeNormalForm p r g hg κ e := by
    simp only [wordNormalFormHom, Finsupp.liftAddHom_apply, Finsupp.sum, zmultiplesHom_apply]
  have e2 : z = ∑ e ∈ z.support, z e • Finsupp.single e (1 : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single z]
    simp only [Finsupp.sum, Finsupp.smul_single, smul_eq_mul, mul_one]
  have e3 : AdaptedWordAddHom p g κ w n N z = ∑ e ∈ z.support, z e • AdaptedWordAddHom p g κ w n N (Finsupp.single e 1) := by
    conv_lhs => rw [e2]
    rw [map_sum]; simp only [map_zsmul]
  rw [e1, e3, map_sum, ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun e _ => ?_
  rw [map_zsmul, ← zsmul_sub, adaptedWordAddHom_apply, adaptedWordAddHom_apply, wordCombToFreeAlgebra_single, one_smul]
  have h := smul_mem_weightIdeal_add (hz e) (mk_normalForm_sub_word_mem_weightIdeal p g hg κ w n N r hg3 hκ hw hnN hrN hU e)
  rw [listWeight_const] at h
  refine anti ?_ h
  rw [Nat.mul_comm w]; generalize e.length * w = W; omega

end

end MagnusRankThree
end PadicSections
