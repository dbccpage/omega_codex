import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.PrimaryTorsion
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Part01

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open scoped Classical

theorem exists_finset_two_torsion_card_le_four {K : Type} [Field K] (a : K) (hOk : IsLegendreParameter a) : ∃ S : Finset (Pt a), S.card ≤ 4 ∧ ∀ P : Pt a, 2 • P = 0 → P ∈ S := by
  have n0 : (LegendreAffineCurve a).Nonsingular 0 0 := legendre_nonsingular_of_equation₂ hOk.1 hOk.2.1 hOk.2.2 (by ring)
  have n1 : (LegendreAffineCurve a).Nonsingular 1 0 := legendre_nonsingular_of_equation₂ hOk.1 hOk.2.1 hOk.2.2 (by ring)
  have na : (LegendreAffineCurve a).Nonsingular a 0 := legendre_nonsingular_of_equation₂ hOk.1 hOk.2.1 hOk.2.2 (by ring)
  refine ⟨{0, .some 0 0 n0, .some 1 0 n1, .some a 0 na}, Finset.card_le_four, fun P hP => ?_⟩
  by_cases hP0 : P = 0
  · simp [hP0]
  obtain ⟨x, y, h, rfl⟩ : ∃ x y h, P = WeierstrassCurve.Affine.Point.some x y h := by
    cases P with
    | zero => exact absurd rfl hP0
    | some x y h => exact ⟨x, y, h, rfl⟩
  have h2 : WeierstrassCurve.Affine.Point.some x y h = -WeierstrassCurve.Affine.Point.some x y h :=
    eq_neg_of_add_eq_zero_left (by rwa [two_nsmul] at hP)
  rw [WeierstrassCurve.Affine.Point.neg_some] at h2
  simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and] at h2
  have h3 : y = -y := by
    have h4 : (LegendreAffineCurve a).negY x y = -y := by simp [WeierstrassCurve.Affine.negY, LegendreAffineCurve]
    rw [h4] at h2
    exact h2
  have hy0 : y = 0 := by
    have h5 : (2 : K) * y = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h5).resolve_left hOk.1
  subst hy0
  have he := legendre_equation_of_coords₂ (p := WeierstrassCurve.Affine.Point.some x 0 h) ⟨h, rfl⟩
  have hx : x = 0 ∨ x = 1 ∨ x = a := by
    have h6 : x * (x - 1) * (x - a) = 0 := by rw [← he]; ring
    rcases mul_eq_zero.1 h6 with h7 | h7
    · rcases mul_eq_zero.1 h7 with h8 | h8
      · exact Or.inl h8
      · exact Or.inr (Or.inl (sub_eq_zero.1 h8))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h7))
  rcases hx with rfl | rfl | rfl <;> simp

theorem finite_and_card_torsion_le_sq {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (a : K) (hOk : IsLegendreParameter a) (N : ℕ) (hN : 1 ≤ N) :
    Finite {P : Pt a // N • P = 0} ∧ Nat.card {P : Pt a // N • P = 0} ≤ N ^ 2 := by
  obtain ⟨⟨L, _, _, u0, hGn⟩, hKE2⟩ := Pf.auxiliaryLemma_KE K a hOk
  obtain ⟨hNc, hbij, hPb, -⟩ := hKE2 L u0 hGn
  have hFL : IsFunField K L := hGn.1
  obtain ⟨hPu, -, -⟩ := Pf.hE2 K L a hFL hOk u0
  obtain ⟨-, hPl, -, -⟩ := Pf.hE3 K L a hFL hOk u0 hNc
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
  have hdeg1 : ∀ V : HPlace K L, V.deg = 1 := (Pf.curveLemma_CI1_Base K L hFL).2.2.2.2.2.1
  have hdegs : ∀ (Q : HPlace K L) (n : ℤ), degHom K L (Finsupp.single Q n) = n := by
    intro Q n
    change HDiv.deg (Finsupp.single Q n) = n
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hdeg1]; simp
  have hdec : ∀ D : HDiv K L, (QuotientAddGroup.mk D : Pic K L) =
      pl a u0 (D.sum fun Q n => n • vp a u0 Q) + degHom K L D • (QuotientAddGroup.mk (Finsupp.single Q0 1) : Pic K L) := by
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
  have hinj : ∀ D : HDiv K L, degHom K L D = 0 → pu a u0 (QuotientAddGroup.mk D) = 0 →
      (QuotientAddGroup.mk D : Pic K L) = 0 := by
    intro D hD h
    rw [hdec, hD, zero_smul, add_zero] at h ⊢
    rw [hpupl] at h
    rw [h, map_zero]
  let ι : PicardZero K L →+ Pic K L := QuotientAddGroup.map _ _ (DegreeZeroDivisors K L).subtype le_rfl
  have hι : ∀ d : DegreeZeroDivisors K L, ι (QuotientAddGroup.mk d) = QuotientAddGroup.mk d.1 := fun d => rfl
  let Ψ : PicardZero K L →+ Pt a := (pu a u0).comp ι
  have hΨ : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun x hx => ?_
    obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h1 := hinj d.1 d.2 hx
    rw [QuotientAddGroup.eq_zero_iff] at h1 ⊢
    exact h1
  have hDP : ∀ P, (Finsupp.single (eV.symm P) 1 - Finsupp.single Q0 1 : HDiv K L) ∈ DegreeZeroDivisors K L := fun P => by
    change degHom K L _ = 0
    rw [map_sub, hdegs, hdegs, sub_self]
  have hφ : ∀ P, Ψ (QuotientAddGroup.mk ⟨_, hDP P⟩) = P := fun P => by
    show pu a u0 (ι (QuotientAddGroup.mk ⟨_, hDP P⟩)) = P
    rw [hι, ← hpl, hpupl]
  obtain ⟨g, hg⟩ := (Pf.curveLemma_CI1_Base K L hFL).1
  have hSc : PadicSections.V.IsCharZeroOrAlgOverFinite K := Or.inl inferInstance
  obtain ⟨hfin2, hc2⟩ := Pf.picTorsionCardCharZeroOrFinite_holds K L hSc hFL g hg 2 (by norm_num) (by exact_mod_cast hOk.1)
  obtain ⟨S, hS4, hS⟩ := exists_finset_two_torsion_card_le_four a hOk
  have hg1 : g ≤ 1 := by
    have h1 : Nat.card (Pic0Tors K L 2) ≤ Nat.card S := by
      refine Nat.card_le_card_of_injective (fun z => (⟨Ψ z.1, hS _ (by rw [← map_nsmul]; exact (congrArg Ψ z.2).trans (map_zero Ψ))⟩ : S)) ?_
      intro z z' h
      exact Subtype.ext (hΨ (congrArg Subtype.val h))
    rw [hc2, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
    by_contra hc
    have h2 : 2 ^ 4 ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨hfin, hc⟩ := Pf.picTorsionCardCharZeroOrFinite_holds K L hSc hFL g hg N hN (Nat.cast_ne_zero.2 (by omega))
  have hmap : Function.Injective (fun P : {P : Pt a // N • P = 0} =>
      (⟨QuotientAddGroup.mk ⟨_, hDP P.1⟩, hΨ (by rw [map_nsmul, hφ, P.2, map_zero])⟩ : Pic0Tors K L N)) := by
    intro P P' h
    have h1 := congrArg (fun z : Pic0Tors K L N => Ψ z.1) h
    simp only [hφ] at h1
    exact Subtype.ext h1
  refine ⟨Finite.of_injective _ hmap, (Nat.card_le_card_of_injective _ hmap).trans ?_⟩
  rw [hc]
  exact Nat.pow_le_pow_right hN (by omega)
end ProPGrothendieck.ProPGrothendieckLemmas
