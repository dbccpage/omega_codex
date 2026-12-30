import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.GluingStatements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ValueComparison
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.MovingLemma

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

theorem weilPairingKummerIdentity_of_constantPlacesFixed (hC : ConstantPlacesFixed) : WeilPairingKummerIdentity := by
  intro k K _ _ _ _ hK hd Q s hTF l c hl hc1 hlk Om _ _ _ _ _ F _ _ _ act eta xP cP ev P0 P1 g E
    Tl tl hSet hE F' _ _ _ _ hU ζ kp j rs hT0 e hPairStatement M _ _ eM φ hφ T v hTadd hv x σ
  classical
  have : IsAlgClosed Om := IsAlgClosure.isAlgClosed K
  obtain ⟨hFF, hinj, hcfix, hpfix, -, hoff, hdivc, hevc, -, -⟩ :=
    hC k K hK Q s hTF Om F act eta xP cP hSet
  obtain ⟨-, hactK, hactOm, -, -, hxP, -⟩ := hSet
  obtain ⟨-, -, -, -, -, hg0, hgdiv, -, -, hTl, -, -⟩ := hE
  obtain ⟨-, hkum, -⟩ := hT0
  obtain ⟨-, hunifK, -, -, -, hdegK, -⟩ := CBaseT_base k K hK
  obtain ⟨hyp122, -, ht0, htdiv⟩ := hTl (T σ)
  obtain ⟨hv0, hvdiv⟩ := hv σ
  let S : Finset (HPlace k K) :=
    (Tl (T σ) : HDiv k K).support ∪ {P1} ∪ E.support.preimage cP hinj.injOn
  obtain ⟨D, hDx, hDS, f, hf0, hfdiv⟩ := MovingDivisorSupport.move hK (l ^ c) (x : PicardZero k K) x.2 S
  have hDoff : ∀ P, (D : HDiv k K) P ≠ 0 →
      P ≠ P1 ∧ E (cP P) = 0 ∧ (Tl (T σ) : HDiv k K) P = 0 := by
    intro P hP
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact hP (hDS _ (by simp [S]))
    · by_contra h; exact hP (hDS _ (by simp [S, Finset.mem_preimage, Finsupp.mem_support_iff, h]))
    · by_contra h; exact hP (hDS _ (by simp [S, Finsupp.mem_support_iff, h]))
  have hD0 : HDiv.deg (D : HDiv k K) = 0 := D.2
  have hDP1 : (D : HDiv k K) P1 = 0 := by
    by_contra h; exact (hDoff P1 h).1 rfl
  have hevalSinglePlace : IsValueOnDivisor f (Finsupp.single P1 1) (ValueProdOnDivisor f (Finsupp.single P1 1)) :=
    evalOnDivisor_valueProdOnDivisor hdegK fun P hP => valuation_eq_one_of_isDivOf_apply_zero hunifK hfdiv (by
      have hP1 : P = P1 := by simpa [Finsupp.mem_support_iff, Finsupp.single_apply] using hP
      rw [hP1, Finsupp.smul_apply, hDP1, smul_zero])
  have hz := hevc f _ _ hevalSinglePlace
  rw [ConstantDivisorValues.conDiv_single] at hz
  have hfF := hdivc f _ hf0 hfdiv
  have hw0 : algebraMap K Om (s.σ.symm f ^ Q) ≠ 0 := by
    rw [map_ne_zero]; exact pow_ne_zero _ (by simpa using hf0)
  have h1 := ConormValuePower.claim1 hFF hinj (fun P => (hoff P).2) hf0 hfF hg0 hgdiv
    (fun P hP => ⟨(hDoff P hP).1, (hDoff P hP).2.1⟩) (hxP f) hw0 hz
  have h2 := TorsionValueComparison.claim2 hK hFF hinj (fun P => (hoff P).2) σ (act σ) (hactOm σ) (hactK σ)
    (hcfix σ) (hpfix σ).2 hdivc hevc hf0 hD0 hfdiv ht0 htdiv hg0 hgdiv hv0 hvdiv hDoff
  set ρ := ValueProdOnDivisor (algebraMap K F f) E * ValueProdOnDivisor g (conDiv cP (D : HDiv k K)) with hρ
  have hρ0 : ρ ≠ 0 := mul_ne_zero (valueProdOnDivisor_ne_zero _ _) (valueProdOnDivisor_ne_zero _ _)
  set y' := Pic0Tors.push hd s.inv (l ^ c) x with hy'
  have hφx : φ (eM.symm x) = Q • eM.symm y' := by
    have := hφ (eM.symm y')
    rw [AddEquiv.apply_symm_apply, hy', PicTorsionPushInverse.tors_push_inv] at this
    exact this
  have hcls : (QuotientAddGroup.mk (Q • DegreeZeroDivisors.push hd s.inv D) : PicardZero k K) =
      ((eM (φ (eM.symm x)) : Pic0Tors k K (l ^ c)) : PicardZero k K) := by
    rw [hφx, map_nsmul, AddSubgroup.coe_nsmul, QuotientAddGroup.mk_nsmul]
    congr 1
    rw [AddEquiv.apply_symm_apply]
    change _ = PicardZero.push hd s.inv (x : PicardZero k K)
    rw [← hDx, PicTorsionPushInverse.pic0_push_mk]
  have hz10 : ValueProdOnDivisor f (Finsupp.single P1 1) ≠ 0 := valueProdOnDivisor_ne_zero _ _
  have hf'0 : s.σ.symm f ^ Q / algebraMap k K (ValueProdOnDivisor f (Finsupp.single P1 1)) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by simpa using hf0)) ((map_ne_zero _).2 hz10)
  have hf'div : IsDivOf k K (s.σ.symm f ^ Q / algebraMap k K (ValueProdOnDivisor f (Finsupp.single P1 1)))
      ((l ^ c) • ((Q • DegreeZeroDivisors.push hd s.inv D : DegreeZeroDivisors k K) : HDiv k K)) := by
    have e1 := isDivOf_push₆ s.inv hfdiv
    have e2 := isDivOf_div_sub₄ (isDivOf_pow_nsmul₁₂ e1 Q) (PicTorsionPushInverse.div_const (F := K) hz10)
    have e3 : Q • HDiv.push s.inv ((l ^ c) • (D : HDiv k K)) - 0 =
        (l ^ c) • ((Q • DegreeZeroDivisors.push hd s.inv D : DegreeZeroDivisors k K) : HDiv k K) := by
      rw [sub_zero, map_nsmul, AddSubgroup.coe_nsmul, smul_comm]
      rfl
    rw [e3] at e2
    exact e2
  have hrn : ρ ^ (l ^ c) = algebraMap K Om
      (s.σ.symm f ^ Q / algebraMap k K (ValueProdOnDivisor f (Finsupp.single P1 1))) := by
    rw [h1, map_div₀]
  have hK3 := hkum σ (eM (φ (eM.symm x))) _ hcls _ hf'0 hf'div ρ hrn
  rw [h2] at hK3
  have hK4 := mul_right_cancel₀ hρ0 hK3
  rw [← map_pow, ← map_pow] at hK4
  have hval := (algebraMap k K).injective ((algebraMap K Om).injective hK4)
  have haEv : IsValueOnDivisor f (Tl (T σ) : HDiv k K) (ValueProdOnDivisor f (Tl (T σ) : HDiv k K)) :=
    evalOnDivisor_valueProdOnDivisor hdegK fun P hP => valuation_eq_one_of_isDivOf_apply_zero hunifK hfdiv (by
      by_contra h
      have h' : (D : HDiv k K) P ≠ 0 := fun h0 => h (by rw [Finsupp.smul_apply, h0, smul_zero])
      exact Finsupp.mem_support_iff.1 hP (hDoff P h').2.2)
  have hbEv : IsValueOnDivisor (tl (T σ)) (D : HDiv k K) (ValueProdOnDivisor (tl (T σ)) (D : HDiv k K)) :=
    evalOnDivisor_valueProdOnDivisor hdegK fun P hP => valuation_eq_one_of_isDivOf_apply_zero hunifK htdiv (by
      rw [Finsupp.smul_apply, (hDoff P (Finsupp.mem_support_iff.1 hP)).2.2, smul_zero])
  have hdisj : Disjoint (D : HDiv k K).support (Tl (T σ) : HDiv k K).support := by
    rw [Finset.disjoint_left]
    intro P h1' h2'
    exact Finsupp.mem_support_iff.1 h2' (hDoff P (Finsupp.mem_support_iff.1 h1')).2.2
  have hP := hPairStatement D (Tl (T σ)) f (tl (T σ)) _ _ hf0 ht0 hfdiv htdiv hdisj haEv hbEv
  rw [← hDx, ← hyp122]
  exact hP.trans hval

end FrobeniusTraceConstantExtension
end G
end PadicSections
