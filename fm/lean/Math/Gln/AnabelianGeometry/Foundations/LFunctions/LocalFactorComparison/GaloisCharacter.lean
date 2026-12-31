import Gln.AnabelianGeometry.Foundations.LFunctions.LocalFactorComparison.Supercuspidality
import Gln.AnabelianGeometry.Foundations.LFunctions.LocalFactorComparison.DeterminantHeckeCharacter
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Assembly
noncomputable section
open Classical Polynomial Filter
namespace PadicSections.G.FunctionFieldLanglands.Supercuspidality
open ConverseTheoremTwists _root_.PadicSections.G.FunctionFieldLanglands.Cv TwoCharacters Cv.GodementJacquetCoefficient B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {l : ℕ} [Fact l.Prime] {C : CoordinateChart K} {S : ValuationSubringSet K} {k : ℕ}
def TwistedLFunctionRelation {Om : Type} [Field Om] (T R : Finset (P ka K)) (A w Y Y' : Sat ka K Om) (q : Om) (B₀ : Multiset Om) (r : ℕ) (δ : Om) : Prop := ∃ Bw Bd, (A.mul w).IsPartialLFunction₄ (pl T) Bw 0 ∧ (A.mul w).inv.IsPartialLFunction₄ (pl T) Bd 0 ∧
  Bw.card = r * B₀.card ∧ Bw.prod = B₀.prod ^ r * δ ∧ (∀ x ∈ R, ∃ Q : Om[X], ∀ t, InverseLocalEulerFactorValue Bw t = Q.eval t * ((w x).map fun y => InverseLocalEulerFactorValue (Y x) (y * t ^ x.deg)).prod) ∧
  ∀ R' ⊆ R, (∀ x ∈ R, x ∉ R' → Y x = Y' x) → ∀ t, t ≠ 0 → InverseLocalEulerFactorValue Bw t * ∏ x ∈ R', ((w x).map fun y => InverseRootProduct (Y' x) (y * t ^ x.deg)).prod =
    Bw.prod * (-t) ^ Bw.card * (∏ x ∈ R', ((w x).map fun y => InverseRootProduct (Y x) (y * t ^ x.deg)).prod) * InverseLocalEulerFactorValue Bd (q * t)⁻¹
theorem eval_prod_one_sub_C_mul_X_pow {Om : Type} [Field Om] (d : ℕ) (A : Multiset Om) (T : Om) : (A.map fun y => 1 - Polynomial.C y * X ^ d).prod.eval T = InverseLocalEulerFactorValue A (T ^ d) := by simp [InverseLocalEulerFactorValue, eval_multiset_prod]
def LocalFactorClauses (m₀ : Sys C l S → ℕ) (M R : Finset (P ka K)) (A Y Y' : Sat ka K (PadicAlgCl l)) (a : P ka K → ℤ) (q : PadicAlgCl l) (n : ℕ) : Prop :=
  ∀ W : Sys C l S, W.c = 1 → ∀ m, m₀ W ≤ m → ∀ ch D, IsArtinSchreierCharacter l ka C S m ch D → ∀ (T : Finset (P ka K)) (w c : Sat ka K (PadicAlgCl l)), (∀ V, V ∈ T ↔ V ∈ M ∨ V ∈ R) →
    (∀ V ∉ M, ch.sat ka V = c V) → (∀ V ∉ M, (ch.sat ka).mul (W.sat ka) V = w V) → (∀ x, 0 ∉ Y x ∧ 0 ∉ Y' x) ∧ ∃ B₀, (A.mul c).IsPartialLFunction₄ (pl T) B₀ 0 ∧
      TwistedLFunctionRelation T R A w Y Y' q B₀ W.d ((D.prod fun x i => (W.sat ka x).prod ^ (n * i)) * ∏ x ∈ R, (W.sat ka x).prod ^ a x)
theorem exists_localFactorClauses {sq : PadicAlgCl l} (s0 : sq ≠ 0) (dg : ∀ V : P ka K, V.deg ≠ 0) (pf : UniformProductFormula l ka C S sq) {M : Finset (P ka K)} (hM : ∀ V, V ∈ M ↔ V.1 ∈ S) (M0 : M.Nonempty) : ∃ m₀ : Sys C l S → ℕ,
    ∀ (R : Finset (P ka K)) (σ : Sys C l (pl R)) (A : Sat ka K (PadicAlgCl l)), R.Nonempty → (∀ x ∈ R, x ∉ M) → σ.c = 1 → (∀ V ∉ R, σ.sat ka V = A V) →
      ∃ a Y Y', LocalFactorClauses m₀ M R A Y Y' a (sq ^ 2) σ.d := by
  obtain ⟨m₀, pf⟩ := pf
  refine ⟨m₀, fun R σ A R0 RM c1 hA => ?_⟩
  obtain ⟨a, Y, Y', -, h⟩ := pf R σ R0 (M0.imp fun V a => (hM V).1 a) (fun x a => (hM x).not.1 (RM x a)) c1
  refine ⟨a, Y, Y', fun W cW m hm ch D as T w c hT hc hw => ?_⟩
  obtain ⟨B₀, Bw, Bd, L0, L1, L2, cd, dv, Y0, pr, fe⟩ := h W cW m hm ch D as
  have z : ∀ V : P ka K, V.1 ∈ S ∪ {V | ∃ x ∈ R, x.1 = V} ↔ V.1 ∈ pl T := fun V => by
    rw [Set.mem_union, ← hM, val_mem_sS_iff_mem]; exact ((val_mem_sS_iff_mem (S := T)).trans (hT V)).symm
  have z' : ∀ V : P ka K, V.1 ∉ pl T → V ∉ M ∧ V ∉ R := fun V a => not_or.1 (((val_mem_sS_iff_mem (S := T)).trans (hT V)).not.1 a)
  have e1 : ∀ V : P ka K, V.1 ∉ pl T → (σ.sat ka).mul ((ch.sat ka).mul (W.sat ka)) V = A.mul w V := fun V a => by
    rw [Sat.mul, hA V (z' V a).2, hw V (z' V a).1]; rfl
  have n0 := fun x : P ka K => mul_ne (zero_not_mem_sat ch x) (zero_not_mem_sat W x)
  refine ⟨Y0, B₀, isLFunction_congr L0 z fun V a => by rw [Sat.mul, Sat.mul, ← hA V (z' V a).2, hc V (z' V a).1]; rfl, Bw, Bd, isLFunction_congr L1 z e1,
    isLFunction_congr L2 z fun V a => congrArg _ (e1 V a), cd, pr.trans (mul_assoc _ _ _), fun x hx => ?_, fun R' sub e t ht => ?_⟩
  · obtain ⟨Q, hQ⟩ := (Finset.dvd_prod_of_mem _ hx).trans dv
    refine ⟨Q, fun t => ?_⟩
    have := congrArg (eval t) hQ
    rw [eval_mul, eval_prod_one_sub_C_mul_X_pow, localFactor_satake_mul, hw x (RM x hx), mul_comm] at this
    rw [← this]; simp [InverseLocalEulerFactorValue, eval_multiset_prod]
  · rw [loc, loc, ← Finset.prod_sdiff sub, ← Finset.prod_sdiff sub, mul_left_comm, mul_left_comm (Multiset.prod _), Finset.prod_congr rfl
      (g := fun x => ((Y.mul ((ch.sat ka).mul (W.sat ka)) x).map fun y => 1 - Polynomial.C y * X ^ x.deg).prod) fun x a => by
        rw [Finset.mem_sdiff] at a; rw [Sat.mul, ← e x a.1 a.2]; rfl] at fe
    have := product_formula_eval_normalised_at_infinity R' (fun x => x.deg) dg (fun x => ⟨mul_ne (Y0 x).1 (n0 x), mul_ne (Y0 x).2 (n0 x)⟩) L1.1 L2.1 (pow_ne_zero 2 s0)
      (mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun x _ a => by
        have := congrArg (eval 0) a
        rw [eval_prod_one_sub_C_mul_X_pow] at this; simp [dg x, InverseLocalEulerFactorValue] at this) fe) ht
    have e2 : ∀ Y : Sat ka K (PadicAlgCl l), ∏ x ∈ R', InverseRootProduct (Y.mul ((ch.sat ka).mul (W.sat ka)) x) (t ^ x.deg) = ∏ x ∈ R', ((w x).map fun y => InverseRootProduct (Y x) (y * t ^ x.deg)).prod := fun Y =>
      Finset.prod_congr rfl fun x a => by rw [inverseRootProduct_satake_mul, hw x (RM x (sub a))]
    rwa [e2, e2] at this
def IsFrameWithGaloisCharacter (m₁ : Sys C l S → ℕ) (F : AdditiveCharacterFrame ka K (PadicAlgCl l)) (ch : Sys C l S) : Prop := F.IsAdmissibleAdditiveCharacterFrame ∧ IsArtinSchreierCharacter l ka C S F.m ch F.D ∧ (∀ V ∉ F.S, ch.sat ka V = chS F.pi F.ch V) ∧
  ∀ mu : Sys C l S, mu.c = 1 → mu.d = 1 → (Set.range mu.ρ).Finite → m₁ mu ≤ F.m → ∃ ch', IsSplitPlaceCharacterData (K0F F) F.om F.ψ F.pi F.S F.m ch' ∧ ∀ V ∉ F.S, (ch.sat ka).mul (mu.sat ka) V = chS F.pi ch' V
theorem mul_of {Om : Type} [Field Om] (A : Sat ka K Om) {X : Sat ka K Om} {V c} (h : X V = {c}) : A.mul X V = (A V).map (c * ·) := by
  simp [Sat.mul, h, Multiset.bind_singleton, mul_comm]
theorem aux (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (hι : Nonempty (PadicAlgCl l ≃+* ℂ)) (ok : IsAdmissibleCurveCoordinates C ka S) {m₀ m₁ : Sys C l S → ℕ} {F : AdditiveCharacterFrame ka K (PadicAlgCl l)} {ch mu : Sys C l S} (fr : IsFrameWithGaloisCharacter m₁ F ch)
    {R : Finset (P ka K)} (vR : F.v ∈ R) (RS : ∀ x ∈ R, x ∉ F.S) {A Y Y' a} (pa : LocalFactorClauses m₀ F.S R A Y Y' a (F.sq ^ 2) (k + 1)) {φ : Fam ka K (k + 1) → PadicAlgCl l} (hφ : Eig F.sq (pl R) φ A)
    (tl : ∀ c, Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) c → ∀ g, IsAdelicFamily g → φ (g * Pi.mulSingle F.v c) * ps F.om F.ψ F.v ((c.val - 1) * bt (F.pi F.v) k).trace = φ g)
    (c1 : mu.c = 1) (d1 : mu.d = 1) (f1 : (Set.range mu.ρ).Finite) (h0 : m₀ (tr0 l C S) ≤ F.m) (h1 : m₀ mu ≤ F.m) (h2 : m₁ mu ≤ F.m) {ζ n} (hζ : IsPrimitiveRoot ζ n)
    (hn : (Y F.v).card + (Y' F.v).card + (a F.v).natAbs + k + 2 < n) (hmu : ∀ x ∈ R, mu.sat ka x = {if x = F.v then ζ else 1}) : Y F.v = Y' F.v ∧ a F.v = k + 2 := by
  obtain ⟨fo, as, hc, hF⟩ := fr
  have E : IsTwistedFormulaFrame F := ⟨kf, kl, fo.1, fo.2.1⟩
  have hs := fo.2.2.2.2.2.2.2.1
  obtain ⟨c₂, W₂, v2⟩ := hF mu c1 d1 f1 h2
  have W₁ := wl_of_ok fo
  have r : ∀ V ∉ F.S, (c₂ (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single V 1)) : PadicAlgCl l) = (mu.sat ka V).prod * F.ch (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single V 1)) := fun V a => by
    have := v2 V a
    rw [mul_of _ (sat_one ok mu c1 d1 V), hc V a, chS, chS, Multiset.map_singleton, Multiset.singleton_inj] at this
    exact this.symm
  have r1 : ∀ x ∈ R, x ≠ F.v → (c₂ (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single x 1)) : PadicAlgCl l) = F.ch (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single x 1)) := fun x a b => by simp [r x (RS x a), hmu x a, b]
  have r2 : (c₂ (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single F.v 1)) : PadicAlgCl l) = ζ * F.ch (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single F.v 1)) := by simp [r _ (RS _ vR), hmu _ vR]
  have hT : ∀ V, V ∈ F.T ∪ R.erase F.v ↔ V ∈ F.S ∨ V ∈ R := fun V => by
    by_cases e : V = F.v <;> simp [AdditiveCharacterFrame.T, e, vR]
  have SR : ∀ z ∈ F.S, z ∉ R := fun z a b => RS z b a
  obtain ⟨a', Γ, G⟩ := E.comp hι hs (T₀ := F.T) (T₁ := R.erase F.v) (Finset.subset_insert _ _) (Finset.disjoint_right.2 fun V a =>
      not_T.2 ⟨Finset.ne_of_mem_erase a, RS V (Finset.mem_of_mem_erase a)⟩) (fun V a => (hT V).2 (.inr a)) SR hφ (D₀ := dF F) (U := TwistedFormulaMatrix F k) (b := frameMatrixFamily F k) (J := TwistedFormulaLocalSubgroup E _)
    (fun V a _ _ => by simp [dF, fD_apply, not_T.1 a]) (fun V a => by simp [TwistedFormulaMatrix, not_T.1 a]) (fun V a => by
      have := not_T.1 (Finset.notMem_union.1 a).1
      simp [frameMatrixFamily, this, pD, fD_apply]) isAdelicFamily_bF (twistedFormulaLocalSubgroup_le_Kx E) (fun V c a => by
      unfold TwistedFormulaLocalSubgroup; split_ifs
      · exact (E.mem_cg (by omega)).2 (HeckeRootBoundMain.cong_mono (E.hp V) (by omega) a)
      · exact fun i j => uniformizerPowDvd_mono (E.un V) ((E.cong_iff.1 a).2 i j) (by split_ifs <;> omega)
      · exact a.1) (fun ch W V a => types E fo W (.inr hφ) ⟨forall_dv_sub_one_iff_mem_IwG _, tl⟩ SR a) W₁ W₂ fun x a => Units.ext (r1 x (Finset.mem_of_mem_erase a) (Finset.ne_of_mem_erase a))
  obtain ⟨Y0, B₀, L0, B₁, D₁, L1, L1', k1, p1, -, e1⟩ := pa _ rfl _ h0 ch _ as _ (chS F.pi F.ch) _ hT hc fun V a => by simp [mul_of _ (satake_trivial_system_eq_singleton_one ok V), hc V a]
  obtain ⟨-, B₀', L0', B₂, D₂, L2, L2', k2, p2, -, e2⟩ := pa _ c1 _ h1 ch _ as _ (chS F.pi c₂) _ hT hc v2
  obtain rfl := isLFunction_unique E L0 L0'
  obtain rfl := isLFunction_unique E L0 L1
  have q0 := pow_ne_zero 2 (E.sq_ne hs)
  obtain ⟨t1, t2⟩ := two vR (fun x => x.deg) E.deg_ne Y0 (χ₁ := fun V => F.ch (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single V 1))) (χ₂ := fun V => c₂ (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single V 1))) hζ
    (Units.ne_zero _) r2 r1 (A := 0) (B₂ := B₂) (D₁ := D₁) (D₂ := D₂) (by simp) L0.1 (by rw [k2, d1, one_mul]) q0 (w₁ := CharacterOfDet F.ch (frameMatrixFamily F k)) (w_ne (ch := c₂) (isAdelicFamily_bF (F := F) (k := k))) (by simp; omega)
    (by simpa [chS] using e1 R subset_rfl fun x a b => (b a).elim) (by simpa [chS] using e2 R subset_rfl fun x a b => (b a).elim) fun T hT => by
      simpa [Lp_eval, InverseRootProduct, mul_comm T⁻¹, show ∀ t : PadicAlgCl l, InverseLocalEulerFactorValue 0 t = 1 from fun _ => rfl] using
        cross (G _ (.inl rfl)) (G _ (.inr rfl)) (mk_LS_mul_one_eq_Lp E L1) (mk_LS_mul_one_eq_Lp E L2) (mk_LS_mul_one_eq_Lp E L1') (mk_LS_mul_one_eq_Lp E L2') hT
  refine ⟨by simpa using t2, ?_⟩
  have ζ0 := hζ.ne_zero (by omega)
  have e3 : ∏ x ∈ R, (mu.sat ka x).prod ^ a x = ζ ^ a F.v := by
    rw [Finset.prod_eq_single_of_mem _ vR fun x a b => by simp [hmu x a, b]]; simp [hmu _ vR]
  have e4 : CharacterOfDet c₂ (frameMatrixFamily F k) = (F.D.prod fun x i => (mu.sat ka x).prod ^ ((k + 1 : ℕ) * i)) * ζ ^ (k + 2 : ℤ) * CharacterOfDet F.ch (frameMatrixFamily F k) := by
    simp only [heckeCharacter_frameMatrixFamily fo W₂.2.2.2.1, heckeCharacter_frameMatrixFamily fo W₁.2.2.2.1, aD, piE_add, map_mul, Units.val_mul, character_smul_divisor_eq_prod, piE_single F.v (k + 2), map_zpow, Units.val_zpow_eq_zpow_val, r2, mul_zpow]
    rw [mul_mul_mul_comm _ (ζ ^ _), ← Finsupp.prod_mul]
    refine congrArg (· * _) (Finset.prod_congr rfl fun V a => ?_)
    dsimp only
    rw [r V fun b => Finsupp.mem_support_iff.1 a (fo.2.2.2.2.2.2.1 V b), mul_zpow]
  have w2 := w_ne (ch := c₂) (isAdelicFamily_bF (F := F) (k := k))
  rw [e4] at w2
  rw [e4, p2, e3, d1, pow_one, Multiset.card_zero, pow_zero, mul_one, ← mul_assoc] at t1
  have t3 := mul_left_cancel₀ (left_ne_zero_of_mul (left_ne_zero_of_mul w2)) (mul_left_cancel₀ (Multiset.prod_ne_zero L0.1) (mul_right_cancel₀ (w_ne isAdelicFamily_bF) t1))
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((hζ.zpow_eq_one_iff_dvd (k + 2 - a F.v)).1 (by rw [zpow_sub₀ ζ0, t3, div_self (zpow_ne_zero _ ζ0)])) (by omega)
  omega
end PadicSections.G.FunctionFieldLanglands.Supercuspidality
