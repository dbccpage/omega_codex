import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.InertAndSplitPlaces
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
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
theorem kap_one {K : Type} [NormedField K] [StarRing K] {N : ℕ} (γ : GL (Fin N) K) : kap (1 : K[X]) γ = 1 := by
  have : IsEmpty (Fin (natDegree (1 : K[X]))) := by rw [natDegree_one]; infer_instance
  rw [kap, if_pos]
  exact ⟨0, Matrix.ext fun i => isEmptyElim i, by simp⟩
theorem ex_B {K : Type} [NormedField K] [StarRing K] {N m : ℕ} (e : m = N) :
    ∃ B : Matrix (Fin N) (Fin m) K, Bᴴ * B = 1 ∧ ∀ C : Matrix (Fin N) (Fin N) K, C = 0 → C * B = 0 := by
  subst e
  exact ⟨1, by simp, fun C h => by simp [h]⟩
theorem kap_full {K : Type} [NormedField K] [StarRing K] {N : ℕ} (γ : GL (Fin N) K) : kap γ.val.charpoly γ = 1 := by
  obtain ⟨B, h1, h2⟩ := ex_B (K := K) (N := N) (m := γ.val.charpoly.natDegree) (by simp [Matrix.charpoly_natDegree_eq_dim])
  rw [kap, if_pos]
  exact ⟨B, h1, h2 _ (Matrix.aeval_self_charpoly _)⟩
theorem OK_one_left_eq_SO {K : Type} [NormedField K] [StarRing K] (N : ℕ) (P : K[X]) : KappaOrbitalIntegral N 1 P = SO N P := by
  rw [KappaOrbitalIntegral, SO, one_mul]
  exact finsum_mem_congr rfl fun c _ => by rw [kap_one, one_mul]
theorem OK_one_right_eq_SO {K : Type} [NormedField K] [StarRing K] (N : ℕ) (P : K[X]) : KappaOrbitalIntegral N P 1 = SO N P := by
  rw [KappaOrbitalIntegral, SO, mul_one]
  refine finsum_mem_congr rfl fun c hc => ?_
  have e : c.out.1.val.charpoly = P := hc
  rw [← e, kap_full, one_mul]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
theorem unitCircleSeparable_right_of_mul {a : ℕ} {A B : E[X]} (hA : IsUnitCircleSeparable a A) (hB : B.Monic) (h : IsUnitCircleSeparable N (A * B)) : IsUnitCircleSeparable (N - a) B := by
  have d : a + B.natDegree = N := by rw [← h.2.1, hA.1.natDegree_mul hB, hA.2.1]
  refine ⟨hB, by omega, h.2.2.1.of_mul_right, fun φ z hz => h.2.2.2 φ z ?_⟩
  rw [Polynomial.map_mul]
  simp only [IsRoot.def, eval_mul] at hz ⊢
  rw [hz, mul_zero]
theorem coeff0_ne {P : E[X]} (hP : IsUnitCircleSeparable N P) : P.coeff 0 ≠ 0 := by
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  intro h0
  have := hP.2.2.2 φ 0 (by simp [IsRoot.def, ← coeff_zero_eq_eval_zero, h0])
  simp at this
theorem res_ne {P : E[X]} (hP : IsUnitCircleSeparable N P) : P.resultant P.derivative N (N - 1) ≠ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have d : P.derivative.natDegree = N - 1 := by rw [natDegree_derivative, hP.2.1]
    have := resultant_ne_zero P P.derivative hP.2.2.1
    rwa [hP.2.1, d] at this
def Gd (N : ℕ) (P : E[X]) (w : Pl E) : Prop := (∀ n, ‖(Pw w P).coeff n‖ ≤ 1) ∧ ‖(Pw w P).coeff 0‖ = 1 ∧
  ‖(Pw w P).resultant (Pw w P).derivative N (N - 1)‖ = 1
theorem eventually_norm_algebraMap_eq_one {c : E} (hc : c ≠ 0) : ∀ᶠ w : Pl E in cofinite, ‖algebraMap E (Fv E w) c‖ = 1 := by
  filter_upwards [SimpleTraceFormula.AdelicGroupAwayFromS.int_ae c, SimpleTraceFormula.AdelicGroupAwayFromS.int_ae c⁻¹] with w h1 h2
  have p : 0 < ‖algebraMap E (Fv E w) c‖ := norm_pos_iff.2 (by simpa using hc)
  rw [map_inv₀, norm_inv] at h2
  exact le_antisymm h1 ((inv_le_one₀ p).1 h2)
theorem eventually_goodReduction {P : E[X]} (hP : IsUnitCircleSeparable N P) : ∀ᶠ w in cofinite, Gd N P w := by
  have a : ∀ᶠ w : Pl E in cofinite, ∀ i ∈ P.support, ‖algebraMap E (Fv E w) (P.coeff i)‖ ≤ 1 :=
    (P.support.eventually_all).2 fun i _ => SimpleTraceFormula.AdelicGroupAwayFromS.int_ae _
  filter_upwards [a, eventually_norm_algebraMap_eq_one (coeff0_ne hP), eventually_norm_algebraMap_eq_one (res_ne hP)] with w h1 h2 h3
  refine ⟨fun n => ?_, by rwa [coeff_map], ?_⟩
  · rw [coeff_map]
    by_cases h : n ∈ P.support
    · exact h1 n h
    · rw [Polynomial.notMem_support_iff.1 h]; simp
  · rw [Pw, derivative_map, resultant_map_map]
    exact h3
theorem mk_out {G : Type} [Group G] (c : ConjClasses G) : ConjClasses.mk c.out = c :=
  (ConjClasses.quotient_mk_eq_mk _).symm.trans (Quotient.out_eq c)
theorem Lg_eq_KUw_of_cP_eq {w : Pl E} (h : cP w = w) : InertSplitLocalSubgroup w N = KUw w h N := dif_pos h
theorem Rl_of_isConj_KU {w : Pl E} {h : cP w = w} {a b : IntegralUnitaryGroup₂ (InertCompletion w h) N} (e : IsConj a b) : IsLocallyConjugate (N := N) w a.1 b.1 := by
  obtain ⟨k, hk⟩ := isConj_iff.1 e
  exact ⟨k.1, by rw [Lg_eq_KUw_of_cP_eq h]; exact k.2, (congrArg Subtype.val hk).symm⟩
theorem isConj_of_isLocallyConjugate {w : Pl E} {h : cP w = w} {a b : IntegralUnitaryGroup₂ (InertCompletion w h) N} (e : IsLocallyConjugate (N := N) w a.1 b.1) : IsConj a b := by
  obtain ⟨k, hk, e⟩ := e
  rw [Lg_eq_KUw_of_cP_eq h] at hk
  exact isConj_iff.2 ⟨⟨k, hk⟩, Subtype.ext e.symm⟩
theorem charpoly_eq_of_Rl {w : Pl E} {x y : GLv (Fin N) w} (r : IsLocallyConjugate w x y) : y.val.charpoly = x.val.charpoly := by
  obtain ⟨k, hk, rfl⟩ := r
  simp
theorem ix_eq_idx_of_cP_eq {w : Pl E} (h : cP w = w) (x : GLv (Fin N) w) : ix w x = idx (K := InertCompletion w h) (tk h x) := by
  rw [ix, InertSplitLocalSubgroup, CentraliserMaximalCompact, dif_pos h, dif_pos h]; rfl
theorem ix_eq_relIndex_of_cP_ne {w : Pl E} (h : cP w ≠ w) (x : GLv (Fin N) w) : ix w x = (Kw w N).relIndex (T0s x) := by
  rw [ix, InertSplitLocalSubgroup, CentraliserMaximalCompact, dif_neg h, dif_neg h]
section
variable (hF : UnitOrbitalIntegralBasics) (hL : ∀ (w : Pl E) (h : cP w = w), ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ) (hO : LocalOrbitalIntegralBasics)
  (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N)
include hF hL
theorem R_in {w : Pl E} (h : cP w = w) (A B : E[X]) (hs : (A * B).Separable) :
    ∃ R : Finset (GLv (Fin N) w), (∀ r ∈ R, LocalClassCondition W τ (A * B) w r) ∧ (∀ x, LocalClassCondition W τ (A * B) w x → ∃ r ∈ R, IsLocallyConjugate w x r) ∧
      (∀ r ∈ R, ∀ r' ∈ R, IsLocallyConjugate w r r' → r = r') ∧
      ∑ r ∈ R, ph A W τ w r = ((KappaOrbitalIntegral N (A.map (toInertCompletion w h)) (B.map (toInertCompletion w h)) : ℤ) : ℂ) := by
  obtain ⟨q, ϖ, hq⟩ := hL w h
  have F := hF (InertCompletion w h) q ϖ hq N
  have hP' : (A * B).map (toInertCompletion w h) = A.map (toInertCompletion w h) * B.map (toInertCompletion w h) := Polynomial.map_mul _
  have sep : (A.map (toInertCompletion w h) * B.map (toInertCompletion w h)).Separable := by rw [← hP']; exact hs.map
  have fin := F.2.2.1 _ sep
  have hW : w ∉ W.W := fun e => W_ne W e h
  let o : ConjClasses (IntegralUnitaryGroup₂ (InertCompletion w h) N) → GLv (Fin N) w := fun c => c.out.1
  have oinj : ∀ c c' : ConjClasses (IntegralUnitaryGroup₂ (InertCompletion w h) N), IsLocallyConjugate w (o c) (o c') → c = c' := fun c c' r => by
    rw [← mk_out c, ← mk_out c']
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_of_isLocallyConjugate r)
  refine ⟨fin.toFinset.image o, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
    have e : c.out.1.val.charpoly = A.map (toInertCompletion w h) * B.map (toInertCompletion w h) := fin.mem_toFinset.1 hc
    refine ⟨e.trans hP'.symm, ?_⟩
    rw [if_pos h, Lg_eq_KUw_of_cP_eq h]
    exact c.out.2
  · rintro x ⟨e1, e2⟩
    rw [if_pos h, Lg_eq_KUw_of_cP_eq h] at e2
    let a : IntegralUnitaryGroup₂ (InertCompletion w h) N := ⟨x, e2⟩
    have r : IsConj a (ConjClasses.mk a).out := ConjClasses.mk_eq_mk_iff_isConj.1 (mk_out _).symm
    have r2 : IsLocallyConjugate (N := N) w a.1 (ConjClasses.mk a).out.1 := Rl_of_isConj_KU r
    refine ⟨o (ConjClasses.mk a), Finset.mem_image_of_mem _ (fin.mem_toFinset.2 ?_), r2⟩
    have := (charpoly_eq_of_Rl r2).trans e1
    exact this.trans hP'
  · intro r hr r' hr' e
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hr'
    rw [oinj _ _ e]
  · rw [Finset.sum_image fun c _ c' _ e => oinj c c' (by
      have e' : o c = o c' := e
      rw [e']; exact IsLocallyConjugate.refl _), KappaOrbitalIntegral, finsum_mem_eq_finite_toFinset_sum _ fin, Int.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ph, kp, dif_pos h, fv, if_neg hW, mul_one, ix_eq_idx_of_cP_eq h]
    push_cast
    rfl
include hO
theorem good_in {P : E[X]} (hP : IsUnitCircleSeparable N P) (hR : ∀ (w : Pl E) (h : cP w = w) (n : ℕ) (Q : E[X]), IsUnitCircleSeparable n Q → SR (Q.map (toInertCompletion w h)))
    {w : Pl E} (h : cP w = w) (gd : Gd N P w) : ∃ r : GLv (Fin N) w, LocalClassCondition W τ P w r ∧ (∀ x, LocalClassCondition W τ P w x → IsLocallyConjugate w x r) ∧ ix w r = 1 ∧
      ∀ A B : E[X], SR (A.map (toInertCompletion w h)) → SR (B.map (toInertCompletion w h)) → P = A * B → kp A w r = 1 := by
  obtain ⟨q, ϖ, hq⟩ := hL w h
  have F := hF (InertCompletion w h) q ϖ hq N
  obtain ⟨c, h1, h2, h3⟩ := F.2.2.2 (P.map (toInertCompletion w h)) (hR w h N P hP)
    (by rw [natDegree_map, hP.2.1]) gd.1 gd.2.2
  have hc : c ∈ Cls N (P.map (toInertCompletion w h)) := by rw [h1]; rfl
  have e : c.out.1.val.charpoly = P.map (toInertCompletion w h) := hc
  refine ⟨c.out.1, ⟨e, ?_⟩, ?_, ?_, ?_⟩
  · rw [if_pos h, Lg_eq_KUw_of_cP_eq h]; exact c.out.2
  · rintro x ⟨e1, e2⟩
    rw [if_pos h, Lg_eq_KUw_of_cP_eq h] at e2
    let a : IntegralUnitaryGroup₂ (InertCompletion w h) N := ⟨x, e2⟩
    have r : IsConj a (ConjClasses.mk a).out := ConjClasses.mk_eq_mk_iff_isConj.1 (mk_out _).symm
    have r2 : IsLocallyConjugate (N := N) w a.1 (ConjClasses.mk a).out.1 := Rl_of_isConj_KU r
    have m : ConjClasses.mk a ∈ Cls N (P.map (toInertCompletion w h)) := (charpoly_eq_of_Rl r2).trans e1
    rw [h1] at m
    have m' : ConjClasses.mk a = c := m
    rw [m'] at r2
    exact r2
  · exact (ix_eq_idx_of_cP_eq h _).trans h2
  · intro A B hA hB hAB
    have := h3 _ _ hA hB (by rw [hAB, Polynomial.map_mul])
    have e2 : kp A w c.out.1 = ((kap (K := InertCompletion w h) (A.map (toInertCompletion w h)) c.out.1 : ℤ) : ℂ) := dif_pos h
    exact e2.trans (by rw [this]; simp)
theorem OK_map_toInertCompletion_eq_one {A B : E[X]} (hP : IsUnitCircleSeparable N (A * B)) (hR : ∀ (w : Pl E) (h : cP w = w) (n : ℕ) (Q : E[X]), IsUnitCircleSeparable n Q → SR (Q.map (toInertCompletion w h)))
    {w : Pl E} (h : cP w = w) (gd : Gd N (A * B) w) (hA : SR (A.map (toInertCompletion w h))) (hB : SR (B.map (toInertCompletion w h))) :
    KappaOrbitalIntegral N (A.map (toInertCompletion w h)) (B.map (toInertCompletion w h)) = 1 := by
  obtain ⟨q, ϖ, hq⟩ := hL w h
  have F := hF (InertCompletion w h) q ϖ hq N
  obtain ⟨c, h1, h2, h3⟩ := F.2.2.2 ((A * B).map (toInertCompletion w h)) (hR w h N _ hP)
    (by rw [natDegree_map, hP.2.1]) gd.1 gd.2.2
  have e := Polynomial.map_mul (p := A) (q := B) (toInertCompletion w h)
  rw [KappaOrbitalIntegral, ← e, h1, finsum_mem_singleton, h3 _ _ hA hB e, h2]
  simp
end
section
variable (hO : LocalOrbitalIntegralBasics) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N)
theorem Rl_iff_cjK_of_cP_ne {w : Pl E} (h : cP w ≠ w) {x y : GLv (Fin N) w} : IsLocallyConjugate w x y ↔ (cjK w N).r x y := by
  rw [IsLocallyConjugate, Lg_eq_Kw_of_cP_ne h]; rfl
include hO
theorem R_W {w : Pl E} (hw : w ∈ W.W) (A P : E[X]) (hs : P.Separable) :
    ∃ R : Finset (GLv (Fin N) w), (∀ r ∈ R, LocalClassCondition W τ P w r) ∧ (∀ x, LocalClassCondition W τ P w x → ∃ r ∈ R, IsLocallyConjugate w x r) ∧
      (∀ r ∈ R, ∀ r' ∈ R, IsLocallyConjugate w r r' → r = r') ∧ ∑ r ∈ R, ph A W τ w r = SplitOrbitalIntegral (Pw w P) (τ.f w) := by
  have h := W_ne W hw
  have c9 := (hO E w N).2.2.2.2.2.2.2.2.1
  let C : Set (Quotient (cjK w N)) := {c | c.out.val.charpoly = Pw w P ∧ τ.f w c.out ≠ 0}
  have fin : C.Finite := (c9 (Pw w P) (tsupport (τ.f w)) hs.map (τ.cj w).1.2).subset fun c hc =>
    ⟨hc.1, c.out, subset_tsupport _ hc.2, Quotient.out_eq c⟩
  let o : Quotient (cjK w N) → GLv (Fin N) w := fun c => c.out
  have oinj : ∀ c c' : Quotient (cjK w N), IsLocallyConjugate w (o c) (o c') → c = c' := fun c c' r => by
    rw [← Quotient.out_eq c, ← Quotient.out_eq c']
    exact Quotient.sound ((Rl_iff_cjK_of_cP_ne h).1 r)
  have cl : ∀ x, IsLocallyConjugate w x (o (Quotient.mk (cjK w N) x)) := fun x =>
    ((Rl_iff_cjK_of_cP_ne h).2 (Quotient.exact (Quotient.out_eq (Quotient.mk (cjK w N) x)))).symm
  have fc : ∀ {x y : GLv (Fin N) w}, IsLocallyConjugate w x y → τ.f w y = τ.f w x := fun {x y} r => by
    obtain ⟨k, hk, rfl⟩ := r
    rw [Lg_eq_Kw_of_cP_ne h] at hk
    exact (τ.cj w).2 k hk x
  refine ⟨fin.toFinset.image o, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
    have := fin.mem_toFinset.1 hc
    exact ⟨this.1, by rw [if_neg h]; exact this.2⟩
  · rintro x ⟨e1, e2⟩
    rw [if_neg h] at e2
    refine ⟨_, Finset.mem_image_of_mem _ (fin.mem_toFinset.2 ?_), cl x⟩
    exact ⟨(charpoly_eq_of_Rl (cl x)).trans e1, by rw [show τ.f w _ = _ from fc (cl x)]; exact e2⟩
  · intro r hr r' hr' e
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hr'
    rw [oinj _ _ e]
  · rw [Finset.sum_image fun c _ c' _ e => oinj c c' (by
      have e' : o c = o c' := e
      rw [e']; exact IsLocallyConjugate.refl _), SplitOrbitalIntegral, finsum_mem_eq_sum_of_inter_support_eq _ (t := fin.toFinset)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      have e2 : kp A w (o c) = 1 := dif_neg h
      rw [ph, e2, one_mul, ix_eq_relIndex_of_cP_ne h, fv, if_pos hw]
    · ext c
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.mem_coe, fin.mem_toFinset]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨⟨a, right_ne_zero_of_mul b⟩, b⟩
      · rintro ⟨a, b⟩
        exact ⟨a.1, b⟩
theorem good_W {w : Pl E} (hw : w ∈ W.W) {P : E[X]} (hP : IsUnitCircleSeparable N P) (gd : Gd N P w) (hτ : τ.f w = UnitaryTraceFormula.one w N) :
    ∃ r : GLv (Fin N) w, LocalClassCondition W τ P w r ∧ (∀ x, LocalClassCondition W τ P w x → IsLocallyConjugate w x r) ∧ ix w r = 1 ∧ fv W τ w r = 1 := by
  have h := W_ne W hw
  obtain ⟨c, h1, h2, h3, h4⟩ := (hO E w N).2.2.2.2.2.2.2.2.2 (Pw w P) (hP.1.map _) (by rw [natDegree_map, hP.2.1]) gd.1 gd.2.1 gd.2.2
  have f1 : τ.f w c.out = 1 := by rw [hτ, UnitaryTraceFormula.one, if_pos h1]
  refine ⟨c.out, ⟨h2, by rw [if_neg h, f1]; simp⟩, ?_, by rw [ix_eq_relIndex_of_cP_ne h]; exact h3, by rw [fv, if_pos hw, f1]⟩
  rintro x ⟨e1, e2⟩
  rw [if_neg h, hτ, UnitaryTraceFormula.one] at e2
  have hx : x ∈ Kw w N := by
    by_contra hc
    exact e2 (if_neg hc)
  have := h4 x hx e1
  exact ((Rl_iff_cjK_of_cP_ne h).2 (Quotient.exact ((Quotient.out_eq c).trans this.symm))).symm
theorem OS_Pw_one_eq_one_of_Gd {w : Pl E} {P : E[X]} (hP : IsUnitCircleSeparable N P) (gd : Gd N P w) : SplitOrbitalIntegral (Pw w P) (UnitaryTraceFormula.one w N) = 1 := by
  obtain ⟨c, h1, h2, h3, h4⟩ := (hO E w N).2.2.2.2.2.2.2.2.2 (Pw w P) (hP.1.map _) (by rw [natDegree_map, hP.2.1]) gd.1 gd.2.1 gd.2.2
  rw [SplitOrbitalIntegral, finsum_mem_eq_sum_of_inter_support_eq _ (t := {c}), Finset.sum_singleton, h3, UnitaryTraceFormula.one, if_pos h1]
  · simp
  · ext d
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_singleton, Set.mem_singleton_iff]
    refine and_congr_left fun b => ⟨fun a => ?_, fun a => by rw [a]; exact h2⟩
    have hx : d.out ∈ Kw w N := by
      by_contra hc
      exact b (by rw [UnitaryTraceFormula.one, if_neg hc, mul_zero])
    rw [← Quotient.out_eq d]
    exact h4 _ hx a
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
namespace OrbitalEulerProduct
open UnitaryTraceFormula
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
theorem cL_cont {w u : Pl E} (h : cP w = u) : Continuous (UnitaryLift.cL h) :=
  (AddMonoidHomClass.isometry_of_norm (UnitaryLift.cL h) (UnitaryConverseTheorem.norm_cL h)).continuous
theorem continuous_conjugateTransposeInverse {w u : Pl E} (h : cP w = u) : Continuous (ConjugateTransposeInverse (N := N) h) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun x : GLv (Fin N) w => (x⁻¹).val := Units.continuous_val.comp continuous_inv
    exact (this.matrix_map (cL_cont h)).matrix_transpose
  · exact (Units.continuous_val.matrix_map (cL_cont h)).matrix_transpose
def Q0 (τ : ProductTestFunction₅ E N) (w : Pl E) : Set (GLv (Fin N) w) := if cP w = w then (Kw w N : Set (GLv (Fin N) w)) else tsupport (τ.f w)
def LocalCompactSet (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (w : Pl E) : Set (GLv (Fin N) w) :=
  if IsInertOrChosenSplit W w then Q0 τ w else ConjugateTransposeInverse (AutomorphyLiftingStatement.cPl_cPl w) '' Q0 τ (cP w)
theorem Q0_cpt (hO : LocalOrbitalIntegralBasics) (τ : ProductTestFunction₅ E N) (w : Pl E) : IsCompact (Q0 τ w) := by
  rw [Q0]; split_ifs
  · exact (hO E w N).2.2.1
  · exact (τ.cj w).1.2
theorem isCompact_Qf (hO : LocalOrbitalIntegralBasics) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (w : Pl E) : IsCompact (LocalCompactSet W τ w) := by
  rw [LocalCompactSet]; split_ifs
  · exact Q0_cpt hO τ w
  · exact (Q0_cpt hO τ _).image (continuous_conjugateTransposeInverse _)
theorem Q0_K (hO : LocalOrbitalIntegralBasics) (τ : ProductTestFunction₅ E N) {w : Pl E} (h : τ.f w = UnitaryTraceFormula.one w N) : Q0 τ w ⊆ Kw w N := by
  rw [Q0]; split_ifs
  · exact subset_rfl
  · rw [h]
    refine closure_minimal (fun x hx => ?_) ((hO E w N).2.2.1.isClosed)
    by_contra hc
    exact hx (if_neg hc)
theorem Qf_subset_Kw (hO : LocalOrbitalIntegralBasics) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) {w : Pl E} (h : τ.f w = UnitaryTraceFormula.one w N) (h' : τ.f (cP w) = UnitaryTraceFormula.one (cP w) N) :
    LocalCompactSet W τ w ⊆ Kw w N := by
  rw [LocalCompactSet]; split_ifs
  · exact Q0_K hO τ h
  · rintro _ ⟨x, hx, rfl⟩
    exact conjugateTransposeInverse_mem_maximalCompact _ (Q0_K hO τ h' hx)
theorem isCompact_setOf_mem_localCompactSet (hS : SimpleTraceFormula.Soft E N) (hO : LocalOrbitalIntegralBasics) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) : IsCompact {g : SimpleTraceFormula.GF E N | ∀ v, cp v g ∈ LocalCompactSet W τ v} := by
  have a : ∀ᶠ w in cofinite, τ.f w = UnitaryTraceFormula.one w N ∧ τ.f (cP w) = UnitaryTraceFormula.one (cP w) N :=
    τ.ae.and ((Function.Injective.tendsto_cofinite DefiniteUnitaryGroup.cPl_inj).eventually τ.ae)
  have fin := Filter.eventually_cofinite.1 a
  refine hS.cptS fin.toFinset _ (isCompact_Qf hO W τ) fun v hv => ?_
  have : τ.f v = UnitaryTraceFormula.one v N ∧ τ.f (cP v) = UnitaryTraceFormula.one (cP v) N := by_contra fun hc => hv (fin.mem_toFinset.2 hc)
  exact Qf_subset_Kw hO W τ this.1 this.2
theorem finite_charpoly_of_testFunction_ne_zero (hS : SimpleTraceFormula.Soft E N) (hF : UnitOrbitalIntegralBasics) (hL : ∀ (w : Pl E) (h : cP w = w), ∃ (q : ℕ) (ϖ : InertCompletion w h), IsUnramifiedQuadratic₂ (InertCompletion w h) q ϖ) (hO : LocalOrbitalIntegralBasics)
    (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) : {P : E[X] | IsUnitCircleSeparable N P ∧ ∃ γ : FiniteAdelicUnitaryGroup₂ E N, HasRationalCharpoly P γ ∧ fG W τ γ.1 ≠ 0}.Finite := by
  have hC := isCompact_setOf_mem_localCompactSet hS hO W τ
  have cg := hS.lgF
  let s : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⋃ n : Fin (N + 1), (fun g : SimpleTraceFormula.GF E N => g.val.charpoly.coeff n) '' {g | ∀ v, cp v g ∈ LocalCompactSet W τ v}
  have hs : IsCompact s := isCompact_iUnion fun n => hC.image (SimpleTraceFormula.AdelicGroupAwayFromS.cont_coeffG _)
  obtain ⟨M, hM, hM'⟩ := DefiniteUnitaryGroup.den_cpt (DefiniteUnitaryGroup.finiteIntegralAdeles E).toAddSubgroup DefiniteUnitaryGroup.isOpen_finiteIntegralAdeles DefiniteUnitaryGroup.den_ad hs
  let r : ℝ := M * 2 ^ N
  have T := Set.Finite.pi (ι := Fin (N + 1)) (t := fun _ => {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ r})
    fun _ => Embeddings.finite_of_norm_le E ℂ r
  let F : E[X] → Fin (N + 1) → E := fun P n => M • P.coeff n
  refine Set.Finite.of_injOn (f := F) (fun P hP => ?_) (fun P hP P' hP' e => ?_) T
  · obtain ⟨hE, γ, h1, h2⟩ := hP
    have L := (good_iff hS hF hL hO W τ hE γ).1 ⟨h1, h2⟩
    have LQ : ∀ w, IsInertOrChosenSplit W w → cp w γ.1 ∈ Q0 τ w := fun w hw => by
      have l := (L w hw).2
      rw [Q0]; split_ifs with h
      · rw [if_pos h] at l
        exact Lg_le_Kw hF hL hO w l
      · rw [if_neg h] at l
        exact subset_tsupport _ l
    have mem : ∀ v, cp v γ.1 ∈ LocalCompactSet W τ v := fun v => by
      by_cases hv : IsInertOrChosenSplit W v
      · rw [LocalCompactSet, if_pos hv]; exact LQ v hv
      · rw [LocalCompactSet, if_neg hv, mem_finiteAdelicUnitary_iff_localComponent.1 γ.2 _ _ (AutomorphyLiftingStatement.cPl_cPl v)]
        exact ⟨_, LQ _ (Or.inr (conjPlace_mem_of_not_isInertOrChosenSplit W hv)), rfl⟩
    refine Set.mem_univ_pi.2 fun n => ⟨?_, fun φ => ?_⟩
    · have := hM' (γ.1.val.charpoly.coeff n) (Set.mem_iUnion.2 ⟨n, _, mem, rfl⟩)
      rw [h1, coeff_map, ← map_nsmul] at this
      exact (DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff _).1 this
    · show ‖φ (M • P.coeff n)‖ ≤ r
      rw [nsmul_eq_mul, map_mul, norm_mul, map_natCast, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := coeff_le_of_roots_le (p := P) (f := φ) (B := 1) n hE.1 (IsAlgClosed.splits _)
        fun z hz => (hE.2.2.2 φ z (isRoot_of_mem_roots hz)).le
      rw [coeff_map, hE.2.1, one_pow, one_mul] at this
      exact this.trans (by exact_mod_cast Nat.choose_le_two_pow _ _)
  · refine Polynomial.ext fun n => ?_
    have h0 : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    by_cases hn : n < N + 1
    · have := congrFun e ⟨n, hn⟩
      simp only [F, nsmul_eq_mul] at this
      exact mul_left_cancel₀ h0 this
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hP.1.2.1]; omega), coeff_eq_zero_of_natDegree_lt (by rw [hP'.1.2.1]; omega)]
end OrbitalEulerProduct
end
end
