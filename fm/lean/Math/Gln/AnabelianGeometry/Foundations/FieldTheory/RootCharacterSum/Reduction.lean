import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.FromFactorization
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.ConstantRootsStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.MapsOnConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.BivariateLift
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.PolynomialValues
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.SumAtPair
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.SeparableFactorization
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceEvaluation.CorrespondenceStatement
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.FrobeniusPowers

noncomputable section

namespace PadicSections
namespace G

theorem rc2Red_of (hF : Rc2Fac) (hA : Rc2RedA2) (hA1 : RootsFieldMapsOntoRootsOfUnity) (hC1a : RootsFieldUnitsOrderDvdAtFrobenius) : Rc2Red := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp hP₀
    hco hsep hBne om i hti hki
  classical
  have hcK : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have hcO : CharP D.Om p := HE.charP_of_evaluation (Fact.out) hR.1 hR.2.2.1
  have hcA : CharP (HE.RatFuncZModClosure p) p := HE.charP_algClosure_of_algebra (ka := ZMod p) (K := RatFunc (ZMod p)) p
  have hEv := hR.2.2.1
  have hkOm0 : (0 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_rfl, by simp [(Fact.out : p.Prime).pos.ne']⟩
  have he0 : e1 0 = 0 := by
    have := (he1.2.2.2 0 hkOm0 0 hkOm0).1
    simp only [add_zero] at this
    exact left_eq_add.mp this
  obtain ⟨hsep0, kf, Pf, hgood, hprod, hcop, -⟩ :=
    hF p l hl hpl ka K hK D hR io ch hKo m t ht htc e1 he1 m' b hm hb P₀ Bp hP₀ hco hsep hBne
  have hcopB : IsCoprime (specializeCoeffsAt t P₀) (specializeCoeffsAt t Bp) := by
    rw [← hprod]
    refine IsCoprime.prod_left fun j _ => ?_
    obtain ⟨B', hB', hP'⟩ := hcop j
    obtain ⟨P', -, -, -, hPj⟩ := hgood j
    have := (hP' P' hPj).map (Polynomial.mapRingHom (HE.LevelCompositumField l D m' b).subtype)
    simpa [Polynomial.coe_mapRingHom, ← hPj, ← hB'] using this
  obtain ⟨a1, b1, hab1⟩ := hsep0
  obtain ⟨a2, b2, hab2⟩ := hcopB
  have eq_zero_of_refineMap_eq_zero_of_cocycle : ∃ i0, t ∈ D.R i0 ∧ ∀ z ∈ HE.LevelConstants p l D m' b, z ∈ D.R i0 := ⟨i, hti, hki⟩
  have hi0 := Nat.find_spec eq_zero_of_refineMap_eq_zero_of_cocycle
  have hfindLeLevel : ∀ i', t ∈ D.R i' → (∀ z ∈ HE.LevelConstants p l D m' b, z ∈ D.R i') → Nat.find eq_zero_of_refineMap_eq_zero_of_cocycle ≤ i' :=
    fun i' h1 h2 => Nat.find_min' eq_zero_of_refineMap_eq_zero_of_cocycle ⟨h1, h2⟩
  set i0 := Nat.find eq_zero_of_refineMap_eq_zero_of_cocycle with hyp419
  obtain ⟨i1, hii1, hs⟩ := exists_index_ge_forall_mem D hEv.1 hEv.2.1
    (a1.support.image a1.coeff ∪ b1.support.image b1.coeff ∪ a2.support.image a2.coeff ∪
      b2.support.image b2.coeff) i
  have hcf : ∀ (Q : Polynomial D.Om), (∀ x ∈ Q.support.image Q.coeff, x ∈ D.R i1) →
      ∀ n, Q.coeff n ∈ D.R i1 := by
    intro Q hQ n
    by_cases hn : n ∈ Q.support
    · exact hQ _ (Finset.mem_image_of_mem _ hn)
    · rw [Polynomial.notMem_support_iff.mp hn]; exact (D.R i1).zero_mem
  have ha1 := hcf a1 fun x hx => hs x (by simp only [Finset.mem_union]; tauto)
  have hb1 := hcf b1 fun x hx => hs x (by simp only [Finset.mem_union]; tauto)
  have ha2 := hcf a2 fun x hx => hs x (by simp only [Finset.mem_union]; tauto)
  have hb2 := hcf b2 fun x hx => hs x (by simp only [Finset.mem_union]; tauto)
  have hi0i := hfindLeLevel i hti hki
  obtain ⟨S0, hS0f, hS0⟩ := hEv.2.2.2.2 i0
  obtain ⟨S1, hS1f, hS1⟩ := hEv.2.2.2.2 i1
  refine ⟨S0 ∪ S1, hS0f.union hS1f, ?_⟩
  intro g x hg hx u hu huS n hpt e he
  obtain ⟨h1₀, hadd₀, -, hcomp₀, -⟩ := hS0 u hu (fun h => huS (Or.inl h))
  obtain ⟨h1₁, hadd₁, -, -, -⟩ := hS1 u hu (fun h => huS (Or.inr h))
  obtain ⟨hFr, i', hti', hki', W, hFrx, c, hc, hcW, jj, hjbij, hjhom, hje1, hjc⟩ := hpt
  have hi0i' := hfindLeLevel i' hti' hki'
  have hj : IsConstantsIsomorphism (RatFunc (ZMod p)) K p jj := ⟨hjbij, hjhom⟩
  have hti0 : t ∈ D.R i0 := hi0.1
  have hk0i0 : ∀ z ∈ HE.LevelConstants p l D m' b, z ∈ D.R i0 := hi0.2
  have hevi : ∀ z ∈ D.R i0, D.ev i u z = D.ev i0 u z := fun z hz => hcomp₀ i hi0i z hz
  have hevi1 : ∀ z ∈ D.R i0, D.ev i1 u z = D.ev i0 u z :=
    fun z hz => hcomp₀ i1 (hi0i.trans hii1) z hz
  have hje : ∀ z ∈ HE.LevelConstants p l D m' b, jj (e1 z) = D.ev i0 u z := fun z hz => by
    rw [hje1 z hz, hcomp₀ i' hi0i' z (hk0i0 z hz)]
  have hjc0 : jj c = D.ev i0 u t := by rw [hjc, hcomp₀ i' hi0i' t hti0]
  have hev00 : D.ev i0 u 0 = 0 := by
    have := (hadd₀ 0 (D.R i0).zero_mem 0 (D.R i0).zero_mem).1
    simp only [add_zero] at this
    exact left_eq_add.mp this
  have hstar : ∀ Q : Polynomial D.Om, (∀ k, Q.coeff k ∈ HE.LevelConstants p l D m' b) →
      D.ev i0 u (Q.eval t) = jj ((HE.cMapE1 p D e1 Q).eval c) := by
    intro Q hQ
    have hQR : ∀ k, Q.coeff k ∈ D.R i0 := fun k => hk0i0 _ (hQ k)
    have hdeg : (HE.cMapE1 p D e1 Q).natDegree < Q.natDegree + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
      rw [coeff_cMapE1₂ e1 he0, Polynomial.coeff_eq_zero_of_natDegree_lt hk, he0]
    have hkS : ∀ k, (HE.cMapE1 p D e1 Q).coeff k ∈ HE.kSet (K := RatFunc (ZMod p)) p := fun k => by
      rw [coeff_cMapE1₂ e1 he0]; exact he1.2.1 (hQ k).2
    rw [map_eval_eq_sum_of_subring _ (D.R i0) hev00 h1₀ hadd₀ Q hQR hti0 _ (Nat.lt_succ_self _),
      Polynomial.eval_eq_sum_range' hdeg]
    have hmem : ∀ k ∈ Finset.range (Q.natDegree + 1),
        (HE.cMapE1 p D e1 Q).coeff k * c ^ k ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
      fun k _ => mul_mem_kSet₄ (hkS k) (pow_mem_kSet₃ hc k)
    rw [(isConstantsIsomorphism_map_sum hj _ _ hmem).2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hj.2 _ (hkS k) _ (pow_mem_kSet₃ hc k)).2, constantsIsomorphism_map_pow hj hc, hjc0, coeff_cMapE1₂ e1 he0,
      hje _ (hQ k)]
  set A := rc2Lift e1 P₀ with hAdef
  set Bb := rc2Lift e1 Bp with hBbdef
  set F0 := A.map (Polynomial.evalRingHom c) with hyp153
  set B0 := Bb.map (Polynomial.evalRingHom c) with hyp87
  have hidj : IsConstantsIsomorphism (RatFunc (ZMod p)) (RatFunc (ZMod p)) p id :=
    ⟨Set.bijOn_id _, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hcoefK : ∀ (Q : Polynomial (Polynomial D.Om)), (∀ n k, (Q.coeff n).coeff k ∈ HE.LevelConstants p l D m' b) →
      ∀ n k, ((rc2Lift e1 Q).coeff n).coeff k ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
    intro Q hQ n k
    rw [coeff_bivariateLift, coeff_cMapE1₂ e1 he0]
    exact he1.2.1 (hQ n k).2
  have hc0K : ∀ (Q : Polynomial (Polynomial D.Om)), (∀ n k, (Q.coeff n).coeff k ∈ HE.LevelConstants p l D m' b) →
      ∀ n, ((rc2Lift e1 Q).map (Polynomial.evalRingHom c)).coeff n ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
    intro Q hQ n
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact (isConstantsIsomorphism_map_eval hidj _ _ (hcoefK Q hQ n) (fun _ => rfl) hc).1
  have hP₀c : ∀ n k, (P₀.coeff n).coeff k ∈ HE.LevelConstants p l D m' b := fun n k => (hco n k).1
  have hBpc : ∀ n k, (Bp.coeff n).coeff k ∈ HE.LevelConstants p l D m' b := fun n k => (hco n k).2
  have hevc : ∀ (Q : Polynomial (Polynomial D.Om)), (∀ n k, (Q.coeff n).coeff k ∈ HE.LevelConstants p l D m' b) →
      ∀ n, (HE.evPoly D i u (specializeCoeffsAt t Q)).coeff n =
        jj (((rc2Lift e1 Q).map (Polynomial.evalRingHom c)).coeff n) := by
    intro Q hQ n
    have hmemR : (Q.coeff n).eval t ∈ D.R i0 := eval_mem_subring_of_coeff_mem₃ _ _ t (fun k => hk0i0 _ (hQ n k)) hti0
    simp only [HE.evPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by
      simp only [if_true]
      rw [Polynomial.notMem_support_iff.mp hn, hevi 0 (D.R i0).zero_mem, hev00])]
    simp only [if_true, specializeCoeffsAt, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    rw [hevi _ hmemR, hstar _ (hQ n), coeff_bivariateLift]
  have hev10 : D.ev i1 u 0 = 0 := by
    have := (hadd₁ 0 (D.R i1).zero_mem 0 (D.R i1).zero_mem).1
    simp only [add_zero] at this
    exact left_eq_add.mp this
  let φ : D.R i1 →+* HE.Cl K :=
    { toFun := fun x => D.ev i1 u x
      map_one' := h1₁
      map_mul' := fun x y => (hadd₁ x x.2 y y.2).2
      map_zero' := hev10
      map_add' := fun x y => (hadd₁ x x.2 y y.2).1 }
  let lift : ∀ Q : Polynomial D.Om, (∀ n, Q.coeff n ∈ D.R i1) → Polynomial (D.R i1) :=
    fun Q hQ => Q.toSubring (D.R i1) (coeffs_subset_subring_of_coeff_mem _ Q hQ)
  have hlift : ∀ Q hQ, (lift Q hQ).map (D.R i1).subtype = Q := fun Q hQ =>
    Polynomial.map_toSubring _ _ _
  have hev : ∀ Q hQ, HE.evPoly D i1 u Q = (lift Q hQ).map φ := by
    intro Q hQ
    ext n
    simp only [HE.evPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_map]
    rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by
      simp [Polynomial.notMem_support_iff.mp hn, hev10])]
    simp only [if_true]
    show D.ev i1 u (Q.coeff n) = D.ev i1 u ((Q.toSubring (D.R i1) _).coeff n : D.Om)
    rw [Polynomial.coeff_toSubring]
  have hQi0 : ∀ (Q : Polynomial (Polynomial D.Om)), (∀ n k, (Q.coeff n).coeff k ∈ HE.LevelConstants p l D m' b) →
      ∀ n, (specializeCoeffsAt t Q).coeff n ∈ D.R i0 := by
    intro Q hQ n
    simp only [specializeCoeffsAt, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact eval_mem_subring_of_coeff_mem₃ _ _ t (fun k => hk0i0 _ (hQ n k)) hti0
  have hevi01 : ∀ Q : Polynomial D.Om, (∀ n, Q.coeff n ∈ D.R i0) →
      HE.evPoly D i u Q = HE.evPoly D i1 u Q := by
    intro Q hQ
    simp only [HE.evPoly]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hevi _ (hQ n), hevi1 _ (hQ n)]
  have hR1 : ∀ Q : Polynomial D.Om, (∀ n, Q.coeff n ∈ D.R i0) → ∀ n, Q.coeff n ∈ D.R i1 :=
    fun Q hQ n => hEv.1 (hi0i.trans hii1) (hQ n)
  set P0t := specializeCoeffsAt t P₀ with hP0t
  set Bt := specializeCoeffsAt t Bp with hBt
  have hP0i0 := hQi0 P₀ hP₀c
  have hBi0 := hQi0 Bp hBpc
  set evP := HE.evPoly D i u P0t with hevP
  set evB := HE.evPoly D i u Bt with hevB
  have hevP1 : evP = (lift P0t (hR1 _ hP0i0)).map φ := by rw [hevP, hevi01 _ hP0i0, hev _ (hR1 _ hP0i0)]
  have hevB1 : evB = (lift Bt (hR1 _ hBi0)).map φ := by rw [hevB, hevi01 _ hBi0, hev _ (hR1 _ hBi0)]
  have hsepE : ∀ y, evP.eval y = 0 → (Polynomial.derivative evP).eval y ≠ 0 := by
    intro y hy hy'
    have hab' : lift a1 ha1 * lift P0t (hR1 _ hP0i0) +
        lift b1 hb1 * Polynomial.derivative (lift P0t (hR1 _ hP0i0)) = 1 := by
      apply Polynomial.map_injective _ (D.R i1).subtype_injective
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
        hlift a1 ha1, hlift P0t (hR1 _ hP0i0), hlift b1 hb1, Polynomial.map_one]
      exact hab1
    have := congrArg (fun q => (Polynomial.map φ q).eval y) hab'
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, ← Polynomial.derivative_map] at this
    rw [← hevP1, hy, hy'] at this
    simp at this
  have hcopE : ∀ y, evP.eval y = 0 → evB.eval y ≠ 0 := by
    intro y hy hy'
    have hab' : lift a2 ha2 * lift P0t (hR1 _ hP0i0) + lift b2 hb2 * lift Bt (hR1 _ hBi0) = 1 := by
      apply Polynomial.map_injective _ (D.R i1).subtype_injective
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hlift a2 ha2,
        hlift P0t (hR1 _ hP0i0), hlift b2 hb2, hlift Bt (hR1 _ hBi0), Polynomial.map_one]
      exact hab2
    have := congrArg (fun q => (Polynomial.map φ q).eval y) hab'
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one] at this
    rw [← hevP1, ← hevB1, hy, hy'] at this
    simp at this
  have hGP : ∀ k, evP.coeff k = jj (F0.coeff k) := hevc P₀ hP₀c
  have hGB : ∀ k, evB.coeff k = jj (B0.coeff k) := hevc Bp hBpc
  have hF0k := hc0K P₀ hP₀c
  have hB0k := hc0K Bp hBpc
  obtain ⟨hF0'k, hGP'⟩ := isConstantsIsomorphism_map_derivative hj F0 evP hF0k hGP
  have hxe : x ^ e ∈ HE.ConstantsFixingSubgroup₂ p D e1 (HE.LevelConstants p l D m' b) := pow_mem hx e
  have hfixA : ∀ k, (x ^ e) ((A.map (Polynomial.evalRingHom (HE.cX p))).coeff k) =
      (A.map (Polynomial.evalRingHom (HE.cX p))).coeff k := by
    intro k
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, hAdef, coeff_bivariateLift]
    exact galois_fixes_eval_X_of_constants e1 he0 _ _ (fun i => Or.inl (hP₀c k i)) _ hxe
  have hfixB : ∀ k, (x ^ e) ((Bb.map (Polynomial.evalRingHom (HE.cX p))).coeff k) =
      (Bb.map (Polynomial.evalRingHom (HE.cX p))).coeff k := by
    intro k
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, hBbdef, coeff_bivariateLift]
    exact galois_fixes_eval_X_of_constants e1 he0 _ _ (fun i => Or.inl (hBpc k i)) _ hxe
  have hFrN : HE.Fr p (x ^ e) W (n * e) := HE.frobenius_pow_degree_mul p hFrx e he
  have hAsep : (A.map (Polynomial.evalRingHom (HE.cX p))).Separable := by
    rw [hAdef, bivariateLift_map_eval_eq_bivariateTransport]; exact hsep
  have hAmon : A.Monic := bivariateLift_monic e1 he0 he1.2.2.1 P₀ hP₀
  have hno2 : ∀ r ∈ HE.kSet (K := RatFunc (ZMod p)) p, F0.eval r = 0 →
      (Polynomial.derivative F0).eval r ≠ 0 := by
    intro r hr h0 hd
    apply hsepE (jj r)
    · rw [(isConstantsIsomorphism_map_eval hj F0 evP hF0k hGP hr).2, h0, isConstantsIsomorphism_map_zero hj]
    · rw [(isConstantsIsomorphism_map_eval hj _ _ hF0'k hGP' hr).2, hd, isConstantsIsomorphism_map_zero hj]
  have hnoB : ∀ r ∈ HE.kSet (K := RatFunc (ZMod p)) p, F0.eval r = 0 → B0.eval r ≠ 0 := by
    intro r hr h0 hd
    apply hcopE (jj r)
    · rw [(isConstantsIsomorphism_map_eval hj F0 evP hF0k hGP hr).2, h0, isConstantsIsomorphism_map_zero hj]
    · rw [(isConstantsIsomorphism_map_eval hj B0 evB hB0k hGB hr).2, hd, isConstantsIsomorphism_map_zero hj]
  obtain ⟨res, hbij, hkum⟩ := hA p (x ^ e) W (n * e) hFrN c hc hcW A Bb (hcoefK P₀ hP₀c)
    (hcoefK Bp hBpc) hAmon hAsep hno2 hnoB hfixA
  exact rc2Red_fin p l hl hpl K D e1 he1 he0 m' b P₀ Bp om i i0 u n e x W t he jj hj res A Bb c hbij
    hkum hGP hGB hF0k hB0k hAdef hBbdef hBne hfixB hx hFrx hA1 hC1a hk0i0 hevi hje

end G
end PadicSections

end
