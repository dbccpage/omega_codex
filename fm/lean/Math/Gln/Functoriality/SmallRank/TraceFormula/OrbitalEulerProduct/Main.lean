import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.GoodReduction
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace OrbitalEulerProduct
open UnitaryTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
structure Dat (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (A P : E[X]) where
  S : Finset (Pl E)
  InertOrChosenSplit : ∀ w ∈ S, IsInertOrChosenSplit W w
  R : ∀ w : Pl E, Finset (GLv (Fin N) w)
  R1 : ∀ w ∈ S, ∀ r ∈ R w, LocalClassCondition W τ P w r
  R2 : ∀ w ∈ S, ∀ x, LocalClassCondition W τ P w x → ∃ r ∈ R w, IsLocallyConjugate w x r
  R3 : ∀ w ∈ S, ∀ r ∈ R w, ∀ r' ∈ R w, IsLocallyConjugate w r r' → r = r'
  r0 : ∀ w : Pl E, GLv (Fin N) w
  r1 : ∀ w, w ∉ S → IsInertOrChosenSplit W w → LocalClassCondition W τ P w (r0 w)
  r2 : ∀ w, w ∉ S → IsInertOrChosenSplit W w → ∀ x, LocalClassCondition W τ P w x → IsLocallyConjugate w x (r0 w)
  r3 : ∀ w, w ∉ S → IsInertOrChosenSplit W w → ix w (r0 w) = 1 ∧ kp A w (r0 w) = 1 ∧ fv W τ w (r0 w) = 1
  r4 : ∀ w, w ∉ S → r0 w ∈ Kw w N
variable {W : UnitaryTraceComparison.Half E} {τ : ProductTestFunction₅ E N} {A P : E[X]}
def zf (D : Dat W τ A P) (y : ∀ i : D.S, GLv (Fin N) i.1) (w : Pl E) : GLv (Fin N) w :=
  if hw : w ∈ D.S then y ⟨w, hw⟩ else D.r0 w
def Dat.LocalRepresentativeTuples (D : Dat W τ A P) : Finset (∀ i : D.S, GLv (Fin N) i.1) := Fintype.piFinset fun i : D.S => D.R i.1
theorem Lc_zf_of_mem_Pi (D : Dat W τ A P) {y} (hy : y ∈ D.LocalRepresentativeTuples) {w : Pl E} (hw : IsInertOrChosenSplit W w) : LocalClassCondition W τ P w (zf D y w) := by
  by_cases h : w ∈ D.S
  · rw [zf, dif_pos h]
    exact D.R1 w h _ (Fintype.mem_piFinset.1 hy ⟨w, h⟩)
  · rw [zf, dif_neg h]
    exact D.r1 w h hw
section
variable (hS : SimpleTraceFormula.Soft E N) (hF : UnitOrbitalIntegralBasics) (hL : ∀ (w : Pl E) (h : cP w = w), ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ) (hO : LocalOrbitalIntegralBasics)
include hS hF hL hO
theorem ex_g (D : Dat W τ A P) {y} (hy : y ∈ D.LocalRepresentativeTuples) : ∃ g : FiniteAdelicUnitaryGroup₂ E N, ∀ w, IsInertOrChosenSplit W w → cp w g.1 = zf D y w := by
  have hz : ∀ w (h : cP w = w), ConjugateTransposeInverse h (zf D y w) = zf D y w := fun w h => by
    have := (Lc_zf_of_mem_Pi D hy (Or.inl h : IsInertOrChosenSplit W w)).2
    rw [if_pos h] at this
    exact ((mem_localGroup_iff_of_inert hF hL hO h).1 this).1
  have hK : ∀ᶠ w in cofinite, zf D y w ∈ Kw w N := by
    filter_upwards [D.S.finite_toSet.compl_mem_cofinite] with w hw
    have h : w ∉ D.S := hw
    rw [zf, dif_neg h]
    exact D.r4 w h
  obtain ⟨g, hg, e⟩ := exists_unitary_localComponent_eq hS W _ hz hK
  exact ⟨⟨g, hg⟩, e⟩
theorem term_eq (D : Dat W τ A P) (hP : IsUnitCircleSeparable N P) (γ : FiniteAdelicUnitaryGroup₂ E N) (hγ : ∀ w, IsInertOrChosenSplit W w → LocalClassCondition W τ P w (cp w γ.1)) :
    adelicKappa A γ * adelicTorusIndex γ * fG W τ γ.1 = ∏ w ∈ D.S, ph A W τ w (cp w γ.1) := by
  have out : ∀ w, w ∉ D.S → IsInertOrChosenSplit W w → IsLocallyConjugate w (cp w γ.1) (D.r0 w) := fun w a b => D.r2 w a b _ (hγ w b)
  have k1 : ∀ w ∉ D.S, kp A w (cp w γ.1) = 1 := fun w a => by
    by_cases b : IsInertOrChosenSplit W w
    · exact (kp_eq_of_Rl hF hL hO A (out w a b)).symm.trans (D.r3 w a b).2.1
    · exact dif_neg fun e => b (Or.inl e)
  have f1 : ∀ w ∉ D.S, fv W τ w (cp w γ.1) = 1 := fun w a => by
    by_cases b : IsInertOrChosenSplit W w
    · exact (fv_eq_of_Rl hF hL hO W τ (out w a b)).symm.trans (D.r3 w a b).2.2
    · exact if_neg fun e => b (Or.inr e)
  have i1 : ∀ w, IsInertOrChosenSplit W w → w ∉ D.S → CentraliserMaximalCompact w (cp w γ.1) ≤ InertSplitLocalSubgroup w N := fun w b a =>
    Subgroup.relIndex_eq_one.1 ((ix_eq_of_Rl hF hL hO (out w a b)).symm.trans (D.r3 w a b).1)
  have hs : ∀ w, IsInertOrChosenSplit W w → (cp w γ.1).val.charpoly.Separable := fun w b => by
    rw [(hγ w b).1]; exact hP.2.2.1.map
  have hI : ∀ w, cP w = w → cp w γ.1 ∈ Kw w N := fun w e => by
    have := (hγ w (Or.inl e)).2
    rw [if_pos e] at this
    exact Lg_le_Kw hF hL hO w this
  rw [adelicKappa_eq_prod_local A γ D.S k1, idx_eq hS hF hL hO W hs D.S D.InertOrChosenSplit i1, productTestFunction_eq_prod_local W τ hI D.S f1, Nat.cast_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rfl
theorem main_sum (D : Dat W τ A P) (hP : IsUnitCircleSeparable N P) :
    {c : Quotient (cjA E N) | HasRationalCharpoly P c.out ∧ fG W τ c.out.1 ≠ 0}.Finite ∧
    WeightedCompactClassCount W {γ | HasRationalCharpoly P γ} (adelicKappa A) τ = ∏ i : D.S, ∑ r ∈ D.R i.1, ph A W τ i.1 r := by
  have ex : ∀ y, ∃ g : FiniteAdelicUnitaryGroup₂ E N, y ∈ D.LocalRepresentativeTuples → ∀ w, IsInertOrChosenSplit W w → cp w g.1 = zf D y w := fun y => by
    by_cases hy : y ∈ D.LocalRepresentativeTuples
    · obtain ⟨g, hg⟩ := ex_g hS hF hL hO D hy
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose gl hgl using ex
  let I : (∀ i : D.S, GLv (Fin N) i.1) → Quotient (cjA E N) := fun y => Quotient.mk (cjA E N) (gl y)
  have rel : ∀ y ∈ D.LocalRepresentativeTuples, ∀ w, IsInertOrChosenSplit W w → IsLocallyConjugate w (cp w (I y).out.1) (zf D y w) := fun y hy w hw => by
    rw [← hgl y hy w hw]
    exact isLocallyConjugate_of_adelic_conj hF hL hO (Quotient.exact (Quotient.out_eq (I y)))
  have lc : ∀ y ∈ D.LocalRepresentativeTuples, ∀ w, IsInertOrChosenSplit W w → LocalClassCondition W τ P w (cp w (I y).out.1) := fun y hy w hw =>
    localClassCondition_of_isLocallyConjugate hF hL hO W τ P hw (rel y hy w hw).symm (Lc_zf_of_mem_Pi D hy hw)
  have S1 : ∀ y ∈ D.LocalRepresentativeTuples, HasRationalCharpoly P (I y).out ∧ fG W τ (I y).out.1 ≠ 0 := fun y hy =>
    (good_iff hS hF hL hO W τ hP _).2 (lc y hy)
  have surj : ∀ c : Quotient (cjA E N), (HasRationalCharpoly P c.out ∧ fG W τ c.out.1 ≠ 0) → ∃ y ∈ D.LocalRepresentativeTuples, I y = c := fun c hc => by
    have L := (good_iff hS hF hL hO W τ hP _).1 hc
    have e : ∀ i : D.S, ∃ r ∈ D.R i.1, IsLocallyConjugate i.1 (cp i.1 c.out.1) r := fun i => D.R2 i.1 i.2 _ (L _ (D.InertOrChosenSplit _ i.2))
    choose y hy hy' using e
    have hP' : y ∈ D.LocalRepresentativeTuples := Fintype.mem_piFinset.2 hy
    refine ⟨y, hP', ?_⟩
    rw [← Quotient.out_eq c]
    refine Quotient.sound (adelic_conj_of_isLocallyConjugate hS hF hL hO W fun w hw => ?_)
    rw [hgl y hP' w hw]
    by_cases h : w ∈ D.S
    · rw [zf, dif_pos h]
      exact (hy' ⟨w, h⟩).symm
    · rw [zf, dif_neg h]
      exact (D.r2 w h hw _ (L w hw)).symm
  have fin : {c : Quotient (cjA E N) | HasRationalCharpoly P c.out ∧ fG W τ c.out.1 ≠ 0}.Finite :=
    (D.LocalRepresentativeTuples.finite_toSet.image I).subset fun c hc => by
      obtain ⟨y, hy, e⟩ := surj c hc
      exact ⟨y, hy, e⟩
  refine ⟨fin, ?_⟩
  rw [WeightedCompactClassCount, finsum_mem_eq_sum_of_inter_support_eq _ (t := fin.toFinset), Finset.prod_univ_sum]
  · symm
    refine Finset.sum_bij (fun y _ => I y) (fun y hy => fin.mem_toFinset.2 (S1 y hy)) (fun y hy y' hy' e => ?_)
      (fun c hc => ?_) (fun y hy => ?_)
    · refine funext fun i => ?_
      have hw := D.InertOrChosenSplit _ i.2
      have r1 := rel y hy _ hw
      have r2 := rel y' hy' _ hw
      have e' : I y = I y' := e
      rw [e'] at r1
      have r3 := r1.symm.trans r2
      rw [zf, zf, dif_pos i.2, dif_pos i.2] at r3
      exact D.R3 _ i.2 _ (Fintype.mem_piFinset.1 hy i) _ (Fintype.mem_piFinset.1 hy' i) r3
    · obtain ⟨y, hy, e⟩ := surj c (fin.mem_toFinset.1 hc)
      exact ⟨y, hy, e⟩
    · rw [term_eq hS hF hL hO D hP _ (lc y hy), ← Finset.prod_coe_sort D.S (fun w => ph A W τ w (cp w (I y).out.1))]
      refine Finset.prod_congr rfl fun i _ => ?_
      have r := rel y hy _ (D.InertOrChosenSplit _ i.2)
      rw [zf, dif_pos i.2] at r
      exact ph_eq_of_Rl hF hL hO A W τ r
  · ext c
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.mem_coe, fin.mem_toFinset]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨⟨a, right_ne_zero_of_mul b⟩, b⟩
    · rintro ⟨a, b⟩
      exact ⟨a.1, b⟩
end
end OrbitalEulerProduct
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open OrbitalEulerProduct
theorem euler : OrbitalEulerProduct₂ := by
  rintro ⟨hF, hLO, hO, hSo, -, -⟩ E _ _ _ hU N W τ a A B hA hB hP
  have hS := hSo E N
  have hL : ∀ (w : Pl E) (h : cP w = w), ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ := fun w h => by
    obtain ⟨q, ϖ, hq, -⟩ := hLO E hU w h
    exact ⟨q, ϖ, hq⟩
  have hR : ∀ (w : Pl E) (h : cP w = w) (n : ℕ) (Q : E[X]), IsUnitCircleSeparable n Q → SR (Q.map (toInertCompletion w h)) := fun w h n Q hQ => by
    obtain ⟨q, ϖ, -, -, -, s, -⟩ := hLO E hU w h
    exact s n Q hQ
  have hBe := unitCircleSeparable_right_of_mul hA hB hP
  have G3 : ∀ᶠ w in cofinite, SplitOrbitalIntegral (Pw w (A * B)) (τ.f w) = 1 ∧ ∀ h : cP w = w, KappaOrbitalIntegral N (A.map (toInertCompletion w h)) (B.map (toInertCompletion w h)) = 1 := by
    filter_upwards [eventually_goodReduction hP, τ.ae] with w g t
    exact ⟨by rw [t]; exact OS_Pw_one_eq_one_of_Gd hO hP g, fun h => OK_map_toInertCompletion_eq_one hF hL hO hP hR h g (hR w h _ _ hA) (hR w h _ _ hBe)⟩
  have good : ∀ᶠ w in cofinite, Gd N (A * B) w ∧ τ.f w = UnitaryTraceFormula.one w N := (eventually_goodReduction hP).and τ.ae
  have fin := Filter.eventually_cofinite.1 (good.and G3)
  let S : Finset (Pl E) := fin.toFinset.filter (IsInertOrChosenSplit W)
  have notS : ∀ w, w ∉ S → IsInertOrChosenSplit W w → (Gd N (A * B) w ∧ τ.f w = UnitaryTraceFormula.one w N) ∧ SplitOrbitalIntegral (Pw w (A * B)) (τ.f w) = 1 ∧
      ∀ h : cP w = w, KappaOrbitalIntegral N (A.map (toInertCompletion w h)) (B.map (toInertCompletion w h)) = 1 := fun w a b =>
    by_contra fun hc => a (Finset.mem_filter.2 ⟨fin.mem_toFinset.2 hc, b⟩)
  let LK : Pl E → ℂ := fun w => if h : cP w = w then ((KappaOrbitalIntegral N (A.map (toInertCompletion w h)) (B.map (toInertCompletion w h)) : ℤ) : ℂ) else 1
  let LO : Pl E → ℂ := fun w => if w ∈ W.W then SplitOrbitalIntegral (Pw w (A * B)) (τ.f w) else 1
  have e1 : ∀ w : Pl E, ∃ R : Finset (GLv (Fin N) w), IsInertOrChosenSplit W w → (∀ r ∈ R, LocalClassCondition W τ (A * B) w r) ∧
      (∀ x, LocalClassCondition W τ (A * B) w x → ∃ r ∈ R, IsLocallyConjugate w x r) ∧ (∀ r ∈ R, ∀ r' ∈ R, IsLocallyConjugate w r r' → r = r') ∧
      ∑ r ∈ R, ph A W τ w r = LK w * LO w := fun w => by
    by_cases h : cP w = w
    · obtain ⟨R, p1, p2, p3, p4⟩ := R_in hF hL W τ h A B hP.2.2.1
      have hW : w ∉ W.W := fun e => W_ne W e h
      refine ⟨R, fun _ => ⟨p1, p2, p3, ?_⟩⟩
      simp only [LK, LO, dif_pos h, if_neg hW, mul_one]
      exact p4
    · by_cases hw : w ∈ W.W
      · obtain ⟨R, p1, p2, p3, p4⟩ := R_W hO W τ hw A (A * B) hP.2.2.1
        refine ⟨R, fun _ => ⟨p1, p2, p3, ?_⟩⟩
        simp only [LK, LO, dif_neg h, if_pos hw, one_mul]
        exact p4
      · exact ⟨∅, fun e => (e.elim h hw).elim⟩
  choose R hRp using e1
  have e2 : ∀ w : Pl E, ∃ r : GLv (Fin N) w, (w ∉ S → r ∈ Kw w N) ∧ (w ∉ S → IsInertOrChosenSplit W w → LocalClassCondition W τ (A * B) w r ∧
      (∀ x, LocalClassCondition W τ (A * B) w x → IsLocallyConjugate w x r) ∧ ix w r = 1 ∧ kp A w r = 1 ∧ fv W τ w r = 1) := fun w => by
    by_cases m : w ∈ S
    · exact ⟨1, fun h => absurd m h, fun h => absurd m h⟩
    by_cases y : IsInertOrChosenSplit W w
    · obtain ⟨⟨g, t⟩, -, -⟩ := notS w m y
      by_cases h : cP w = w
      · obtain ⟨r, p1, p2, p3, p4⟩ := good_in hF hL hO W τ hP hR h g
        have hW : w ∉ W.W := fun e => W_ne W e h
        refine ⟨r, fun _ => ?_, fun _ _ => ⟨p1, p2, p3, p4 A B (hR w h _ _ hA) (hR w h _ _ hBe) rfl, if_neg hW⟩⟩
        have := p1.2
        rw [if_pos h] at this
        exact Lg_le_Kw hF hL hO w this
      · have hw : w ∈ W.W := y.resolve_left h
        obtain ⟨r, p1, p2, p3, p4⟩ := good_W hO W τ hw hP g t
        refine ⟨r, fun _ => ?_, fun _ _ => ⟨p1, p2, p3, dif_neg h, p4⟩⟩
        have := p1.2
        rw [if_neg h, t] at this
        by_contra hc
        exact this (if_neg hc)
    · exact ⟨1, fun _ => one_mem _, fun _ h => absurd h y⟩
  choose r0 hr1 hr2 using e2
  let D : Dat W τ A (A * B) :=
    { S := S
      InertOrChosenSplit := fun w h => (Finset.mem_filter.1 h).2
      R := R
      R1 := fun w h => (hRp w (Finset.mem_filter.1 h).2).1
      R2 := fun w h => (hRp w (Finset.mem_filter.1 h).2).2.1
      R3 := fun w h => (hRp w (Finset.mem_filter.1 h).2).2.2.1
      r0 := r0
      r1 := fun w a b => (hr2 w a b).1
      r2 := fun w a b => (hr2 w a b).2.1
      r3 := fun w a b => (hr2 w a b).2.2
      r4 := hr1 }
  obtain ⟨m1, m2⟩ := main_sum hS hF hL hO D hP
  refine ⟨m1, ?_, G3, fun w h => ⟨OK_one_left_eq_SO _ _, OK_one_right_eq_SO _ _⟩, finite_charpoly_of_testFunction_ne_zero hS hF hL hO W τ⟩
  have eK : KappaOrbitalProduct N A B = ∏ w ∈ S, LK w := by
    have e : ∀ w, (∏ᶠ (h : cP w = w), ((KappaOrbitalIntegral N (A.map (toInertCompletion w h)) (B.map (toInertCompletion w h)) : ℤ) : ℂ)) = LK w := fun w => finprod_eq_dif _
    simp only [KappaOrbitalProduct, e]
    refine finprod_eq_prod_of_mulSupport_subset _ fun w hw => ?_
    by_contra hc
    refine hw ?_
    by_cases h : cP w = w
    · simp only [LK, dif_pos h]
      rw [(notS w hc (Or.inl h)).2.2 h]
      simp
    · simp only [LK, dif_neg h]
  have eO : (∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w (A * B)) (τ.f w)) = ∏ w ∈ S, LO w := by
    rw [finprod_mem_def]
    have e : (fun w => Set.mulIndicator W.W (fun w => SplitOrbitalIntegral (Pw w (A * B)) (τ.f w)) w) = LO := funext fun w => by
      by_cases h : w ∈ W.W <;> simp [Set.mulIndicator, LO, h]
    rw [e]
    refine finprod_eq_prod_of_mulSupport_subset _ fun w hw => ?_
    by_contra hc
    refine hw ?_
    by_cases h : w ∈ W.W
    · simp only [LO, if_pos h]
      exact (notS w hc (Or.inr h)).2.1
    · simp only [LO, if_neg h]
  rw [m2, eK, eO, ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort S (fun w => LK w * LO w)]
  exact Finset.prod_congr rfl fun i _ => (hRp i.1 (D.InertOrChosenSplit _ i.2)).2.2.2
end UnitaryTraceFormula
end
end
