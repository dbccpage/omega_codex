import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.DegreeTwoFunctions
import Gln.AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.NoCuspsDescent

noncomputable section

namespace PadicSections
namespace G

open B Classical

namespace HighGenusFunctionPairsProof

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mem_riemannRochSpace_of_isDivOf {h : F} {D E : HDiv k F} (hh : IsDivOf k F h D) (hDE : 0 ≤ D + E) : h ∈ LSp E := by
  refine mem_riemannRochSpace_iff_inL₃.2 fun V t ht => ?_
  rw [hh V t ht]
  have h1 := hDE V
  simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le (by omega)

theorem one_lt_of (V : HPlace k F) {t h : F} (ht : IsUnif V t) {D : HDiv k F} (hh : IsDivOf k F h D)
    (hD : D V = -1) : 1 < V.1.valuation h := by
  rw [hh V t ht, hD, zpow_neg, zpow_one]
  exact one_lt_inv₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) |>.2 ht.1

def cls (hk : IsAlgClosed k) (hF : IsFunField k F) (P Q : HPlace k F) : PicardZero k F :=
  QuotientAddGroup.mk ⟨_, AddMonoidHom.mem_ker.2 (SimplePoleDegree.deg_simple hk hF P Q)⟩

theorem rel (hk : IsAlgClosed k) (hF : IsFunField k F) {P Q P' Q' : HPlace k F}
    (h : cls hk hF P Q = cls hk hF P' Q') : ∃ f : F, f ≠ 0 ∧
      IsDivOf k F f (Finsupp.single P' 1 - Finsupp.single Q' 1 - Finsupp.single P 1 + Finsupp.single Q 1) := by
  unfold cls at h
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  have h2 : (-(Finsupp.single P (1:ℤ) - Finsupp.single Q 1) + (Finsupp.single P' 1 - Finsupp.single Q' 1) :
      HDiv k F) ∈ Prin k F := h
  have e : (-(Finsupp.single P (1:ℤ) - Finsupp.single Q 1) + (Finsupp.single P' 1 - Finsupp.single Q' 1) :
      HDiv k F) = Finsupp.single P' 1 - Finsupp.single Q' 1 - Finsupp.single P 1 + Finsupp.single Q 1 := by
    abel
  rw [e] at h2
  exact h2

theorem fst_inj (hk : IsAlgClosed k) (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (hg1 : 1 ≤ g)
    {P P' Q : HPlace k F} (h : cls hk hF P Q = cls hk hF P' Q) : P = P' := by
  obtain ⟨f, -, hd⟩ := rel hk hF h
  have e : (Finsupp.single P' (1:ℤ) - Finsupp.single Q 1 - Finsupp.single P 1 + Finsupp.single Q 1 : HDiv k F) =
      Finsupp.single P' 1 - Finsupp.single P 1 := by abel
  rw [e] at hd
  by_contra hne
  exact FiniteFunctionPairsProof.no_simple hk hF hg hg1 (Ne.symm hne) hd

theorem snd_inj (hk : IsAlgClosed k) (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (hg1 : 1 ≤ g)
    {P Q Q' : HPlace k F} (h : cls hk hF P Q = cls hk hF P Q') : Q = Q' := by
  obtain ⟨f, -, hd⟩ := rel hk hF h
  have e : (Finsupp.single P (1:ℤ) - Finsupp.single Q' 1 - Finsupp.single P 1 + Finsupp.single Q 1 : HDiv k F) =
      Finsupp.single Q 1 - Finsupp.single Q' 1 := by abel
  rw [e] at hd
  by_contra hne
  exact FiniteFunctionPairsProof.no_simple hk hF hg hg1 hne hd

theorem W_sub (hk : IsAlgClosed k) (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (hg2 : 2 ≤ g)
    (A : HPlace k F) : {B : HPlace k F | A ≠ B ∧ ∃ h : F, h ∈ LSp (Finsupp.single A (1:ℤ) + Finsupp.single B 1) ∧
      1 < A.1.valuation h ∧ 1 < B.1.valuation h}.Subsingleton := by
  rintro B ⟨hAB, h, hh, hA, hB⟩ B' ⟨-, h', hh', hA', -⟩
  by_contra hne
  exact DegreeTwoDivisor.no_two hk hF hg hg2 hAB hne hh hh' hA hB hA'

theorem fiber (hk : IsAlgClosed k) (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (hg2 : 2 ≤ g)
    (hu : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) (c : PicardZero k F) :
    {PQ : HPlace k F × HPlace k F | PQ.1 ≠ PQ.2 ∧ cls hk hF PQ.1 PQ.2 = c}.Finite := by
  by_cases hne : {PQ : HPlace k F × HPlace k F | PQ.1 ≠ PQ.2 ∧ cls hk hF PQ.1 PQ.2 = c}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact Set.finite_empty
  obtain ⟨⟨P₁, Q₁⟩, h₁ne, h₁c⟩ := hne
  have h₁ne : P₁ ≠ Q₁ := h₁ne
  have h₁c : cls hk hF P₁ Q₁ = c := h₁c
  have hg1 : 1 ≤ g := by omega
  have hW := (W_sub hk hF hg hg2 P₁).finite
  refine Set.Finite.of_finite_image (f := Prod.snd) ?_ ?_
  · refine ((Set.finite_singleton Q₁).insert P₁ |>.union hW).subset ?_
    rintro _ ⟨⟨P, Q⟩, ⟨hPQ, hc⟩, rfl⟩
    have hPQ : P ≠ Q := hPQ
    have hc : cls hk hF P Q = c := hc
    show Q ∈ insert P₁ {Q₁} ∪ _
    by_cases hQ1 : Q = Q₁
    · exact Or.inl (Or.inr hQ1)
    by_cases hQP : Q = P₁
    · exact Or.inl (Or.inl hQP)
    right
    have hcl : cls hk hF P₁ Q₁ = cls hk hF P Q := h₁c.trans hc.symm
    have hPP : P ≠ P₁ := by
      rintro rfl
      exact hQ1 (snd_inj hk hF hg hg1 hcl).symm
    obtain ⟨h, -, hd⟩ := rel hk hF hcl
    obtain ⟨t1, ht1⟩ := hu P₁
    obtain ⟨t2, ht2⟩ := hu Q
    refine ⟨Ne.symm hQP, h, mem_riemannRochSpace_of_isDivOf hd ?_, one_lt_of P₁ ht1 hd ?_, one_lt_of Q ht2 hd ?_⟩
    · have e : (Finsupp.single P (1:ℤ) - Finsupp.single Q 1 - Finsupp.single P₁ 1 + Finsupp.single Q₁ 1 +
          (Finsupp.single P₁ 1 + Finsupp.single Q 1) : HDiv k F) = Finsupp.single P 1 + Finsupp.single Q₁ 1 := by
        abel
      rw [e]; exact DegreeTwoDivisor.eff_two P Q₁
    · simp [Finsupp.single_apply, hPP, hQP, Ne.symm h₁ne]
    · simp [Finsupp.single_apply, hPQ, Ne.symm hQP, Ne.symm hQ1]
  · rintro ⟨P, Q⟩ ⟨-, hc⟩ ⟨P', Q'⟩ ⟨-, hc'⟩ he
    have he : Q = Q' := he
    have hc : cls hk hF P Q = c := hc
    have hc' : cls hk hF P' Q' = c := hc'
    subst he
    rw [fst_inj hk hF hg hg1 (hc.trans hc'.symm)]

theorem main (hk : IsAlgClosed k) (hch : (ringChar k).Prime) (hF : IsFunField k F) (g : ℕ)
    (hg : IsGenus k F (g : ℤ)) (hg2 : 2 ≤ g) (N : ℕ) :
    {PQ : HPlace k F × HPlace k F | ∃ f, MultiplicityOne₂.HasOnlyZeroAndOnlyPole PQ.1 PQ.2 f ∧ UltralimitFunctionField.functionDegree₂ k F f ≤ N}.Finite := by
  have := hk
  have : CharP k (ringChar k) := ringChar.charP k
  have hPic := picHyp_of_isFunField (ringChar k) hch hF
  obtain ⟨-, hu, -, -, -, -, -⟩ := V.CBaseT_base k F hF
  have hfinT : Finite (Pic0Tors k F N.factorial) := hPic.fin _ (Nat.factorial_pos N)
  have hT : (Pic0Tors k F N.factorial : Set (PicardZero k F)).Finite := Set.toFinite _
  have himg : ∀ P Q : HPlace k F, (∃ f, MultiplicityOne₂.HasOnlyZeroAndOnlyPole P Q f ∧ UltralimitFunctionField.functionDegree₂ k F f ≤ N) →
      cls hk hF P Q ∈ (Pic0Tors k F N.factorial : Set (PicardZero k F)) := by
    rintro P Q ⟨f, hZ, hN⟩
    obtain ⟨a, ha0, hab, hmem⟩ := ZeroPoleDistinct.key1 hk hF hZ
    have hdvd : a ∣ (N.factorial : ℤ) := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      refine Nat.dvd_factorial (Int.natAbs_pos.2 ha0) ?_
      have : (a.natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; omega
      omega
    obtain ⟨c, hc⟩ := hdvd
    show N.factorial • cls hk hF P Q = 0
    unfold cls
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    have e : ((N.factorial • (⟨_, AddMonoidHom.mem_ker.2 (SimplePoleDegree.deg_simple hk hF P Q)⟩ : DegreeZeroDivisors k F) :
        DegreeZeroDivisors k F) : HDiv k F) = c • (a • (Finsupp.single P (1:ℤ) - Finsupp.single Q 1 : HDiv k F)) := by
      rw [AddSubgroup.coe_nsmul, ← natCast_zsmul, hc, smul_smul, mul_comm]
    rw [e]
    exact AddSubgroup.zsmul_mem _ hmem c
  refine (hT.biUnion fun c _ => fiber hk hF hg hg2 hu c).subset ?_
  rintro ⟨P, Q⟩ hPQ
  obtain ⟨f, hZ, hN⟩ := hPQ
  exact Set.mem_biUnion (himg P Q ⟨f, hZ, hN⟩) ⟨ZeroPoleDistinct.ne_of_zero_pole hZ, rfl⟩

end HighGenusFunctionPairsProof

theorem highGenusFunctionPairs_holds : HighGenusFunctionPairs := by
  intro k L _ _ _ hk hch _ hF g hg hg2 N
  exact HighGenusFunctionPairsProof.main hk hch hF g hg hg2 N

end G
end PadicSections
