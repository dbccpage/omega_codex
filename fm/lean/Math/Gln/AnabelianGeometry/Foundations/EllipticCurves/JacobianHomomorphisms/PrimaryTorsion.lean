import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Negation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.PrimaryTorsionStatement
noncomputable section
open Classical
namespace PadicSections.G.JacobianPrimaryTorsionProof
open PadicSections.B PadicSections.G.LocalCurveModels

theorem eq_main (hKE : H.GenericPointStatement₄) (hE2 : E2) (hE3 : E3) (hTB : PadicSections.G.ArtinSchreierPicard.PicardTorsionBasisExists) (hCnt : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite)
    (hBase : PadicSections.V.CurveBasicProperties.{0}) (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) : PadicSections.G.JacobianPrimaryTorsionStatement.PrimaryTorsionContainsPrufer := by
  intro p _ κ _ _ a hFb hp0 hOk
  have hp : p.Prime := Fact.out
  obtain ⟨⟨L, _, _, u0, hGn⟩, hKE2⟩ := hKE κ a hOk
  obtain ⟨hNc, hbij, hPb, -⟩ := hKE2 L u0 hGn
  have hFL : IsFunField κ L := hGn.1
  obtain ⟨hPu, -, -⟩ := hE2 κ L a hFL hOk u0
  obtain ⟨-, hPl, -, -⟩ := hE3 κ L a hFL hOk u0 hNc
  let eV := Equiv.ofBijective _ hbij
  have hvQ : ∀ P, vp a u0 (eV.symm P) = P := fun P => eV.apply_symm_apply P
  have hQv : ∀ Q, eV.symm (vp a u0 Q) = Q := fun Q => eV.symm_apply_apply Q
  let Q0 := eV.symm 0
  have hPb' : ∀ P, IsPointPullback a u0 P (Finsupp.single (eV.symm P) 1) := fun P => by
    have h := hPb (eV.symm P); rwa [hvQ] at h
  have hpl : ∀ P, pl a u0 P = QuotientAddGroup.mk (Finsupp.single (eV.symm P) 1 - Finsupp.single Q0 1) :=
    fun P => hPl P _ _ (hPb' P) (hPb' 0)
  have hpupl : ∀ P, pu a u0 (pl a u0 P) = P := by
    intro P
    rw [hpl, QuotientAddGroup.mk_sub, map_sub, hPu, hPu, hvQ, hvQ, sub_zero]
  have hdeg1 : ∀ V : HPlace κ L, V.deg = 1 := (hBase κ L hFL).2.2.2.2.2.1
  have hdegs : ∀ (Q : HPlace κ L) (n : ℤ), degHom κ L (Finsupp.single Q n) = n := by
    intro Q n
    change HDiv.deg (Finsupp.single Q n) = n
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hdeg1]; simp
  have hdec : ∀ D : HDiv κ L, (QuotientAddGroup.mk D : Pic κ L) =
      pl a u0 (D.sum fun Q n => n • vp a u0 Q) + degHom κ L D • (QuotientAddGroup.mk (Finsupp.single Q0 1) : Pic κ L) := by
    intro D
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D E hD hE =>
      rw [QuotientAddGroup.mk_add, hD, hE, Finsupp.sum_add_index' (h := fun Q (n : ℤ) => n • vp a u0 Q) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _),
        map_add, map_add, add_smul]
      abel
    | single Q n =>
      rw [Finsupp.sum_single_index (h := fun Q (n : ℤ) => n • vp a u0 Q) (zero_smul _ _), map_zsmul, hpl, hQv, hdegs, QuotientAddGroup.mk_sub, smul_sub,
        sub_add_cancel, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hinj : ∀ D : HDiv κ L, degHom κ L D = 0 → pu a u0 (QuotientAddGroup.mk D) = 0 →
      (QuotientAddGroup.mk D : Pic κ L) = 0 := by
    intro D hD h
    rw [hdec, hD, zero_smul, add_zero] at h ⊢
    rw [hpupl] at h
    rw [h, map_zero]
  have htor : ∀ (D : HDiv κ L) (k : ℕ), k ≠ 0 → k • (QuotientAddGroup.mk D : Pic κ L) = 0 → degHom κ L D = 0 := by
    intro D k hk h
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
    have h1 := hDeg κ L hFL _ h
    change degHom κ L (k • D) = 0 at h1
    rw [map_nsmul, nsmul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd (by exact_mod_cast h2) hk
    · exact h2
  obtain ⟨g, hg⟩ := (hBase κ L hFL).1
  have hSc : PadicSections.V.IsCharZeroOrAlgOverFinite κ := Or.inr hFb
  have hns : (LegendreAffineCurve a).Nonsingular 0 0 := by
    rw [PadicSections.G.LegendreNegation.legendre_nonsingular_iff]; refine ⟨by ring, Or.inl ?_⟩; simpa using hOk.2.1
  let P2 : Pt a := WeierstrassCurve.Affine.Point.some 0 0 hns
  have hP2 : P2 ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hns
  have hP2n : -P2 = P2 := by
    show -(WeierstrassCurve.Affine.Point.some 0 0 hns) = _
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    simp [WeierstrassCurve.Affine.negY, LegendreAffineCurve]
  have hP22 : 2 • P2 = 0 := by
    rw [two_nsmul]; nth_rewrite 2 [← hP2n]; exact add_neg_cancel P2
  let D2 : HDiv κ L := Finsupp.single (eV.symm P2) 1 - Finsupp.single Q0 1
  have hD2 : D2 ∈ DegreeZeroDivisors κ L := by
    change degHom κ L D2 = 0
    simp only [D2, map_sub, hdegs, sub_self]
  have hdivisorClassEq : (QuotientAddGroup.mk D2 : Pic κ L) = pl a u0 P2 := (hpl P2).symm
  let z2 : PicardZero κ L := QuotientAddGroup.mk ⟨D2, hD2⟩
  have hz2 : z2 ∈ Pic0Tors κ L 2 := by
    change 2 • z2 = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    rw [← QuotientAddGroup.eq_zero_iff]
    change (QuotientAddGroup.mk (2 • D2) : Pic κ L) = 0
    rw [QuotientAddGroup.mk_nsmul, hdivisorClassEq, ← map_nsmul, hP22, map_zero]
  have hz20 : z2 ≠ 0 := by
    intro h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, ← QuotientAddGroup.eq_zero_iff] at h
    change (QuotientAddGroup.mk D2 : Pic κ L) = 0 at h
    apply hP2
    rw [← hpupl P2, ← hdivisorClassEq, h, map_zero]
  have h2 : (2 : κ) ≠ 0 := hOk.1
  obtain ⟨hfin2, hc2⟩ := hCnt κ L hSc hFL g hg 2 (by norm_num) (by exact_mod_cast h2)
  have hnt2 : Nontrivial (Pic0Tors κ L 2) := ⟨⟨⟨z2, hz2⟩, 0, fun h => hz20 (congrArg Subtype.val h)⟩⟩
  have hg1 : g ≠ 0 := by
    intro h0
    have := Finite.one_lt_card (α := Pic0Tors κ L 2)
    rw [hc2, h0] at this; simp at this
  obtain ⟨hfinp, hcp⟩ := hCnt κ L hSc hFL g hg p hp.one_lt.le hp0
  have hntp : Nontrivial (Pic0Tors κ L p) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcp]
    exact Nat.one_lt_pow (by omega) hp.one_lt
  obtain ⟨zt, hzt⟩ := exists_ne (0 : Pic0Tors κ L p)
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective zt.1
  have hxp : p • (QuotientAddGroup.mk d.1 : Pic κ L) = 0 := by
    have h := zt.2
    change p • zt.1 = 0 at h
    rw [← hd, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h
  have hx0 : (QuotientAddGroup.mk d.1 : Pic κ L) ≠ 0 := by
    intro h
    apply hzt
    apply Subtype.ext
    rw [← hd, AddSubgroup.coe_zero, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      ← QuotientAddGroup.eq_zero_iff]
    exact h
  obtain ⟨T⟩ := hTB p κ L hSc hFL hp0
  have hw : T.w ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := T.rng _ 1 (by simpa using hxp)
    have : IsEmpty (Fin T.w) := by rw [h0]; infer_instance
    have hv0 : v = 0 := funext fun i => isEmptyElim i
    rw [hv0, map_zero] at hv
    exact hx0 hv.symm
  let i0 : Fin T.w := ⟨0, Nat.pos_of_ne_zero hw⟩
  refine ⟨(pu a u0).comp (T.b.comp (AddMonoidHom.single (fun _ => ℚ_[p]) i0)), fun t => ?_⟩
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.single_apply]
  constructor
  · intro ht
    obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (T.b (Pi.single i0 t))
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖t‖ (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)
    have hint : ∀ j, ‖((p ^ k : ℕ) • Pi.single i0 t : Fin T.w → ℚ_[p]) j‖ ≤ 1 := by
      intro j
      rw [Pi.smul_apply, nsmul_eq_mul]
      by_cases hj : j = i0
      · subst hj
        rw [Pi.single_eq_same, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow,
          inv_mul_le_iff₀ (pow_pos (by exact_mod_cast hp.pos) k), mul_one]
        exact hk.le
      · rw [Pi.single_eq_of_ne hj]; simp
    have hk0 : (p ^ k) • T.b (Pi.single i0 t) = 0 := by rw [← map_nsmul]; exact (T.ker _).2 hint
    have hdeg : degHom κ L D = 0 := htor D (p ^ k) (pow_ne_zero _ hp.ne_zero) (by rw [hD]; exact hk0)
    have hy := hinj D hdeg (by rw [hD]; exact ht)
    rw [hD] at hy
    have h3 := (T.ker _).1 hy i0
    simpa using h3
  · intro ht
    have h0 : T.b (Pi.single i0 t) = 0 := (T.ker _).2 (fun j => by
      by_cases hj : j = i0
      · subst hj; simpa using ht
      · rw [Pi.single_eq_of_ne hj]; simp)
    rw [h0, map_zero]

end PadicSections.G.JacobianPrimaryTorsionProof
namespace PadicSections.G.LocalCurveModels
theorem EQ_of (hKE : H.GenericPointStatement₄) (hE2 : E2) (hE3 : E3) (hTB : PadicSections.G.ArtinSchreierPicard.PicardTorsionBasisExists) (hCnt : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite)
    (hBase : PadicSections.V.CurveBasicProperties.{0}) (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) : PadicSections.G.JacobianPrimaryTorsionStatement.PrimaryTorsionContainsPrufer :=
  PadicSections.G.JacobianPrimaryTorsionProof.eq_main hKE hE2 hE3 hTB hCnt hBase hDeg
end PadicSections.G.LocalCurveModels
