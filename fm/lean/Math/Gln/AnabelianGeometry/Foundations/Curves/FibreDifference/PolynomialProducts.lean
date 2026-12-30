import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.IndexPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.NetLinearForms
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DefiningPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Bihomogeneous
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.PolynomialCondition
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.NetLinearForms
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.MovingLemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem indexBihomogeneousPolynomials_holds : IndexBihomogeneousPolynomials := by
  intro p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI K₁ _ _ hK N₁ m y₀ Y z W₁ ph cr bad hV
    hRl K₁' _ _ hK' N₁' m' Y' z' W₁' ph' cr' bad' hV' c₀' hc0 X₀ hX₀ ι _ Dr hDr T
  classical
  have hI0 := hI
  obtain ⟨hp, -, -, -, -, -, hF, -, -, -, -, -, -, -, -, -, hφ, -⟩ := hI0
  have : IsAlgClosed k := hF.1
  have : CharP k p := hF.2.1
  have hFF : IsFunField k F := hF.2.2.2
  obtain ⟨-, -, -, hVP⟩ := hV
  obtain ⟨zPt, hzPt⟩ : ∃ f : Fin (N₁ + 1) → HPlace k K₁ → HPlace k F,
      f = fun j P => VBelowMap.placeBelowAlongEmbedding hFF hK ((Fin.cons Y z : Fin (N₁ + 1) → F →ₐ[k] K₁) j) P :=
    ⟨_, rfl⟩
  have hU := OOpPar_charP p k F hp hFF y (dd_ne_zero_of_netTransferHypotheses hI)
  obtain ⟨S, hSdef⟩ : ∃ S : Set (HPlace k F), S = ↑(Dr T).support ∪ ↑W₁.support ∪
      ↑(B₀ + W).support ∪ {Q : HPlace k F | ¬ ∃ c : k, IsUnif Q (y - algebraMap k F c)} :=
    ⟨_, rfl⟩
  have hS : S.Finite := by
    rw [hSdef]
    exact ((((Dr T).support.finite_toSet.union W₁.support.finite_toSet).union
      (B₀ + W).support.finite_toSet).union hU)
  refine ⟨↑bad ∪ ⋃ j, zPt j ⁻¹' S, bad.finite_toSet.union (Set.finite_iUnion fun j =>
    hS.preimage' fun V _ => by rw [hzPt]; exact VBelowMap.placeBelow_fiber_finite hFF hK _ V), ?_⟩
  intro Zi hZi
  have hJ := jFull (k := k) (F := F) p K₁ ‹IsAlgClosed k› ‹CharP k p› hp hFF
  have hJi := fun i : Fin n => hJ
    (FloorTwistedDivisor p n (i : ℕ) Zi.2.2 (Dr T) W₁ (B₀ + W) Zi.1 Zi.2.1) (p * (i : ℕ) / n)
    (mul_div_lt_of_pos_of_lt hp.pos i.2) 3 3 ![1, y, g] ![1, y, g] (N₁ + 1)
    (Fin.cons Y z : Fin (N₁ + 1) → F →ₐ[k] K₁) zPt (by intro j P; rw [hzPt]; rfl)
    (Fin.cons (p * (i : ℕ) / n) (fun _ => p * (i : ℕ)) : Fin (N₁ + 1) → ℕ) y
  choose HH hHHb hHH using hJi
  obtain ⟨T', hT'⟩ : ∃ T' : Fin n → Finset (MvPolynomial (Fin 3 ⊕ Fin 3) K₁),
      T' = fun i : Fin n => if 0 < (i : ℕ) ∧ ¬ l ∣ (i : ℕ) then HH i else {1} := ⟨_, rfl⟩
  have hT'b : ∀ i, ∀ h ∈ T' i, JBiHom h := by
    intro i h hh
    simp only [hT'] at hh
    split_ifs at hh
    · exact hHHb i h hh
    · rw [Finset.mem_singleton] at hh
      subst hh
      exact ⟨0, 0, MvPolynomial.isWeightedHomogeneous_one _ _,
        MvPolynomial.isWeightedHomogeneous_one _ _⟩
  choose xv hxv using hφ
  obtain ⟨L, hL⟩ : ∃ L : MvPolynomial (Fin 3 ⊕ Fin 3) K₁, L = MvPolynomial.map (algebraMap k K₁)
      (PairedLinearFormProduct (Zi.1 + Zi.2.1).support (fun V => N.l (xv V))) := ⟨_, rfl⟩
  have hLb : JBiHom L := by rw [hL]; exact bihomogeneous_map_algebraMap _ (bihomogeneous_linearFormProduct _ _)
  obtain ⟨HZ, hHZ⟩ : ∃ HZ : Finset (MvPolynomial (Fin 3 ⊕ Fin 3) K₁),
      HZ = (@Fintype.piFinset (Fin n) (fun a b => Classical.propDecidable (a = b)) _ _ T').image
        (fun f => L * ∏ i, f i) := ⟨_, rfl⟩
  refine ⟨HZ, hHZ ▸ bihomogeneous_mul_prod_image L hLb T' hT'b, ?_⟩
  intro P hP hoff
  have hPb : P ∉ bad := fun h => hP (Or.inl h)
  have hPS : ∀ j, zPt j P ∉ S := fun j h => hP (Or.inr (Set.mem_iUnion.2 ⟨j, h⟩))
  obtain ⟨h1, h2, -, -, -⟩ := hVP P hPb
  have hpt : ∀ j, zPt j P ∈ PlacesBelowPoint Y z P := by
    intro j; rw [hzPt]; exact placeBelow_mem_placesBelowPoint hFF hK Y z P j
  have hZpt : ∀ j, Zi.1 (zPt j P) = 0 ∧ Zi.2.1 (zPt j P) = 0 ∧ Zi.2.2 (zPt j P) = 0 := by
    intro j
    by_contra hc
    exact hoff (zPt j P) (by tauto) (hpt j)
  have hSpt : ∀ j, (Dr T) (zPt j P) = 0 ∧ W₁ (zPt j P) = 0 ∧ (B₀ + W) (zPt j P) = 0 ∧
      ∃ c : k, IsUnif (zPt j P) (y - algebraMap k F c) := by
    intro j
    have h0 := hPS j
    rw [hSdef] at h0
    simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_ofPred_eq, not_or,
      not_not] at h0
    exact ⟨h0.1.1.1, h0.1.1.2, h0.1.2, h0.2⟩
  have hadm : ∀ i : Fin n,
      IsAdmissibleMovingPlace zPt (FloorTwistedDivisor p n (i : ℕ) Zi.2.2 (Dr T) W₁ (B₀ + W) Zi.1 Zi.2.1) y P := by
    intro i
    refine ⟨?_, fun j => ?_, fun j => (hSpt j).2.2.2⟩
    · rw [hzPt]; exact placeBelow_cons_injective hFF hK Y z P h1 h2
    · unfold FloorTwistedDivisor
      exact divisor_combination_apply_eq_zero₂ _ _ _ _ _ _ _ _ _ _ (hZpt j).2.2 (hSpt j).1 (hSpt j).2.1 (hSpt j).2.2.1
        (hZpt j).1 (hZpt j).2.1
  have hcoef : ∀ i, ∀ h ∈ T' i, ∀ d, h.coeff d ∈ P.1 := by
    intro i h hh
    simp only [hT'] at hh
    split_ifs at hh
    · exact coeff_mem_place_of_coeffs P ((hHH i P (hadm i)).1 h hh)
    · rw [Finset.mem_singleton] at hh; subst hh; exact coeff_one_mem_place P
  have hLc : ∀ d, L.coeff d ∈ P.1 := by rw [hL]; exact coeff_map_algebraMap_mem_place P _
  have hall : ∀ q ∈ HZ, ∀ d, q.coeff d ∈ P.1 := by
    intro q hq
    rw [hHZ] at hq
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hq
    have hf' : ∀ i, f i ∈ T' i := Fintype.mem_piFinset.1 (by convert hf)
    exact coeff_mul_mem_place P hLc (coeff_prod_mem_place P _ f fun i _ => hcoef i _ (hf' i))
  refine ⟨fun h hh => redAt_reductionAtPlace hK P h (hall h hh), ?_⟩
  intro s s' hs hs'
  have eR : (∀ h ∈ HZ, MvPolynomial.eval (Sum.elim s s') (ReductionAtPlace P h) = 0) ↔
      ∀ h ∈ HZ, JRedZero P h s s' :=
    forall₂_congr fun h hh => eval_reductionAtPlace_eq_zero_iff hK P h (hall h hh) s s'
  rw [eR, hHZ, forall_jRedZero_mul_prod_piFinset_iff P L hLc T' hcoef s s', hL, jRedZero_map_iff, eval_linearFormProduct_eq_zero_iff]
  obtain ⟨hMs, -, hMsl⟩ := netMemberAt_spec hI hs
  obtain ⟨hMs', -, hMsl'⟩ := netMemberAt_spec hI hs'
  have hZV : ∀ V, (Zi.1 + Zi.2.1) V ≠ 0 → V.1 ≠ VBs Y P := by
    intro V hV he
    apply hoff V _ (Or.inl he)
    by_contra hc
    push Not at hc
    apply hV
    rw [Finsupp.add_apply, hc.1, hc.2.1, add_zero]
  unfold IndexConditionAt
  apply or_congr
  · constructor
    · rintro ⟨V, hV0, hV1⟩
      refine ⟨V, Finsupp.mem_support_iff.2 hV0, ?_⟩
      rw [Finsupp.add_apply, pointDivisor_eq_zero_of_ne Y P V (hZV V hV0), add_zero] at hV1
      rw [← hMsl (xv V), ← hMsl' (xv V), hxv V]
      exact hV1
    · rintro ⟨V, hV0, hV1⟩
      have hV0' := Finsupp.mem_support_iff.1 hV0
      refine ⟨V, hV0', ?_⟩
      rw [Finsupp.add_apply, pointDivisor_eq_zero_of_ne Y P V (hZV V hV0'), add_zero]
      rw [← hMsl (xv V), ← hMsl' (xv V), hxv V] at hV1
      exact hV1
  · have hA : IsDivOf k F (LinearSystemMember ![(1 : F), y, g] s) (NetMemberAt y g (B₀ + W) s - (B₀ + W)) := by
      rw [JLin_one_y_g_eq₂]; exact hMs
    have hB : IsDivOf k F (LinearSystemMember ![(1 : F), y, g] s') (NetMemberAt y g (B₀ + W) s' - (B₀ + W)) := by
      rw [JLin_one_y_g_eq₂]; exact hMs'
    have key : ∀ i : Fin n, (∀ h ∈ T' i, JRedZero P h s s') ↔ (0 < (i : ℕ) ∧ ¬ l ∣ (i : ℕ)) ∧
        HasExactFormDivisorGe (((p * (i : ℕ) : ℕ) : ℤ) • (Zi.2.2 + Dr T + (∑ j, VPt (z j) P - W₁)) +
          ((p * (i : ℕ) / n : ℕ) : ℤ) • (NetMemberAt y g (B₀ + W) s + VPt Y P + Zi.1) -
          ((p * (i : ℕ) / n + 1 : ℕ) : ℤ) • (NetMemberAt y g (B₀ + W) s' + Zi.2.1)) := by
      intro i
      simp only [hT']
      split_ifs with hg
      · rw [← (hHH i P (hadm i)).2 s s' _ _ (linearForm_ne_zero_of_reduced hI hs) (linearForm_ne_zero_of_reduced hI hs') hA hB]
        rw [and_iff_right hg]
        rw [hzPt, movingDivisor_cons hFF hK Y z _ _ P]
        refine iff_of_eq (congrArg _ ?_)
        unfold FloorTwistedDivisor
        simp only [smul_add, smul_sub]
        abel
      · simp only [Finset.mem_singleton, forall_eq, hg, false_and, iff_false]
        exact not_reducesToZero_one P s s'
    simp only [key]
    unfold NoExactFormTriple
    constructor
    · intro h
      push Not at h
      obtain ⟨i, hi0, hin, hl, hE⟩ := h
      exact ⟨⟨i, hin⟩, ⟨hi0, hl⟩, hE⟩
    · rintro ⟨i, ⟨hi0, hl⟩, hE⟩ h
      exact h i hi0 i.2 hl hE

end G
end PadicSections

end
