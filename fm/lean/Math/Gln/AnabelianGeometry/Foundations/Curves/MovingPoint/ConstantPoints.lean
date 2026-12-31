import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.ConstantPoints02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.PointwiseAndGeneric
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Splitting
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.SubspaceCoordinates
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem SaVSplAbs_pt_nonneg (u : F →ₐ[k] K₁) (P : HPlace k K₁) (V : HPlace k F) :
    0 ≤ VPt u P V := by
  classical
  unfold VPt
  split_ifs
  · exact Finsupp.single_nonneg.2 zero_le_one V
  · simp

theorem generalizedPointDivisor_eq_moving_add_constant (z : (F →ₐ[k] K₁) ⊕ HPlace k F) (P : HPlace k K₁) :
    GeneralizedPointDivisor z P = VSplAbs_mp z P + ConstantPointDivisor z := by
  rcases z with u | Q <;> simp [GeneralizedPointDivisor, VSplAbs_mp, ConstantPointDivisor]

theorem sa_vSplAbs : MovingPointAbsorption := by
  intro k F _ _ _ p l n hs K₁ _ _ hK N m y₀ y z W₁ ph c bad hG
  classical
  obtain ⟨hdeg, hli, hph, hP⟩ := hG
  have : IsAlgClosed k := hs.1
  have h1 : ∀ V : HPlace k F, V.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hs.2.2.2.2.2.1
  let S : Finset (Fin N) := Finset.univ.filter fun j => (z j).isLeft
  let e : Fin S.card ≃ {x // x ∈ S} := S.equivFin.symm
  let lft : (F →ₐ[k] K₁) ⊕ HPlace k F → (F →ₐ[k] K₁) := Sum.elim id fun _ => y
  let z' : Fin S.card → F →ₐ[k] K₁ := fun i => lft (z (e i).1)
  let W₁' : HDiv k F := W₁ - ∑ j, ConstantPointDivisor (z j)
  have hinS : ∀ j ∈ S, z j = Sum.inl (lft (z j)) := by
    intro j hj
    rcases hz : z j with u | Q
    · rfl
    · simp [S, hz] at hj
  have hbs : ∀ i P, VBs (z' i) P = GeneralizedPointSubring (z (e i).1) P := by
    intro i P
    rw [hinS _ (e i).2]; rfl
  have hmp : ∀ P, ∑ j, VSplAbs_mp (z j) P = ∑ i, VPt (z' i) P := by
    intro P
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by
      rcases hz : z j with u | Q
      · simp [S, hz] at hj
      · simp [VSplAbs_mp])]
    rw [← Finset.sum_coe_sort S, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    show VSplAbs_mp (z (e i).1) P = VPt (lft (z (e i).1)) P
    rw [hinS _ (e i).2]; rfl
  have hcp : ∀ j, (ConstantPointDivisor (z j)).deg = if (z j).isLeft then 0 else 1 := by
    intro j
    rcases hz : z j with u | Q
    · simp [ConstantPointDivisor, HDiv.deg]
    · simp only [ConstantPointDivisor, Sum.elim_inr, Sum.isLeft_inr]
      unfold HDiv.deg
      rw [Finsupp.sum_single_index (by simp)]
      simp [h1]
  have hdegW : W₁'.deg = (S.card : ℤ) := by
    have e1 : W₁'.deg = W₁.deg - ∑ j, (ConstantPointDivisor (z j)).deg := by
      show degHom k F _ = degHom k F W₁ - ∑ j, degHom k F _
      rw [map_sub, map_sum]
    rw [e1, hdeg]
    simp only [hcp]
    rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, zero_add, nsmul_eq_mul, mul_one]
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N))) (fun j => (z j).isLeft)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    have hS : S.card = (Finset.univ.filter fun j => (z j).isLeft).card := rfl
    omega
  obtain ⟨m', ph', c', hli', hL', hcomb⟩ :=
    VAbsLin_main ph (LSp (((n : ℤ) • W₁' + Finsupp.single y₀ 1))) c
  refine ⟨S.card, m', z', W₁', ph', c', bad, hdegW, hli', hL', fun P hPb => ?_⟩
  obtain ⟨hzy, hzz, hzt, hyt, a, hva, hdiv⟩ := hP P hPb
  have hD : (n : ℤ) • ∑ j, GeneralizedPointDivisor (z j) P + VPt y P - (n : ℤ) • W₁ - Finsupp.single y₀ 1 =
      (n : ℤ) • ∑ i, VPt (z' i) P + VPt y P - (n : ℤ) • W₁' - Finsupp.single y₀ 1 := by
    simp only [generalizedPointDivisor_eq_moving_add_constant, Finset.sum_add_distrib, hmp, W₁', smul_add, smul_sub]
    abel
  rw [hD] at hdiv
  have hfL : (∑ r, a r • ph r) ∈ LSp ((n : ℤ) • W₁' + Finsupp.single y₀ 1) := by
    refine Submodule.subset_span (fun V t ht => ?_)
    rw [hdiv V t ht]
    refine zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le ?_
    have h0 : 0 ≤ (∑ i, VPt (z' i) P) V := by
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_nonneg fun i _ => SaVSplAbs_pt_nonneg _ _ _
    have h0' := SaVSplAbs_pt_nonneg y P V
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, neg_add]
    nlinarith [Int.natCast_nonneg n]
  obtain ⟨a', hva', hsum⟩ := hcomb P a hva hfL
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_, hyt, a', hva', ?_⟩
  · rw [hbs]; exact hzy _
  · rw [hbs, hbs]; exact hzz _ _ (fun h => hij (e.injective (Subtype.ext h)))
  · rw [hbs]; exact hzt _
  · rw [hsum]; exact hdiv

end G
end PadicSections

end
