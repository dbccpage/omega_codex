import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.Existence
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.EigenspaceScalars
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_blocks
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open LocalCorrespondence (WD)
variable {B : Base} {D : Datum B}

def blockRoot (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (Φ : (LocalCorrespondence.lf w).W) (U : Fin D.N → WD (LocalCorrespondence.lf w) 1) (j : Fin D.N) : Ql B.p :=
  if PlaceLiesAbove w (D.qt i n) then B.iC.symm (weilCharacterValue (U j) Φ) else (B.iC.symm (weilCharacterValue (U j) Φ))⁻¹
def qw (w : RamanujanSelberg.Pl D.K) : Ql B.p := (Ideal.absNorm w.asIdeal : ℕ)
def cf (w : RamanujanSelberg.Pl D.K) (pl : Bool) (j : ℕ) : Ql B.p :=
  (-1) ^ j * (if pl then qw w ^ (((j * (j - 1) / 2 : ℕ) : ℤ) - (j * B.b : ℕ)) else qw w ^ (j * (j + 1) / 2))
def PP {R : Type} [CommRing R] {N : ℕ} (b : ℕ) (pl : Bool) (a : Fin N → R) : Polynomial R :=
  if pl then ∏ j with j.val < b + 1, (1 - Polynomial.C (a j) * Polynomial.X)
  else ∏ j with b + 1 ≤ j.val, (1 - Polynomial.C (a j) * Polynomial.X)
def zv (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (Φ : (LocalCorrespondence.lf w).W) (U : Fin D.N → WD (LocalCorrespondence.lf w) 1) (pl : Bool) (j : ℕ) : Ql B.p :=
  let s1 : ℕ → Ql B.p := fun k => (PP B.b true (blockRoot i n w Φ U)).coeff k / cf w true k
  if pl then s1 j else (PP B.b false (blockRoot i n w Φ U)).coeff j / cf w false j * s1 (B.b + 1)
def top (b : ℕ) (pl : Bool) : ℕ := if pl then b + 1 else b

theorem residueCard_cast_ne_zero₉ (w : RamanujanSelberg.Pl D.K) : (qw w : Ql B.p) ≠ 0 := by
  rw [qw, Nat.cast_ne_zero]
  exact fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem blockNormalizingCoeff_ne_zero (w : RamanujanSelberg.Pl D.K) (pl : Bool) (j : ℕ) : cf w pl j ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  cases pl
  · exact pow_ne_zero _ (residueCard_cast_ne_zero₉ w)
  · exact zpow_ne_zero _ (residueCard_cast_ne_zero₉ w)

theorem prod_top {R ι : Type} [CommRing R] (s : Finset ι) (a : ι → R) :
    (∏ j ∈ s, (1 - Polynomial.C (a j) * Polynomial.X)).coeff s.card = ∏ j ∈ s, -a j := by
  have h := Polynomial.coeff_prod_of_natDegree_le s (fun j => 1 - Polynomial.C (a j) * Polynomial.X) 1 (fun j _ => by compute_degree)
  rw [mul_one] at h
  rw [h]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Polynomial.coeff_one]

theorem card_lo : (Finset.univ.filter fun j : Fin D.N => j.val < B.b + 1).card = B.b + 1 := by
  rw [Fin.card_filter_val_lt]
  have := B.hp
  show min B.p _ = _
  omega

theorem coeff_sum (k : ℕ) (a : ℕ → Ql B.p) (j : ℕ) (hj : j < k) :
    (∑ i ∈ Finset.range k, Polynomial.monomial i (a i)).coeff j = a j := by
  rw [Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial, hj]

section
variable {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {i : Fin D.r} {n : ℕ} {w : RamanujanSelberg.Pl D.K}
variable {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

def IsPi (ar : LocalCorrespondence.ArtinMapFamily) (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (Φ : (LocalCorrespondence.lf w).W) : Prop :=
  LocalCorrespondence.LF.deg Φ = -1 ∧ ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w), e.Over →
    ((ar (LocalCorrespondence.lf w) Φ : (LocalCorrespondence.lf w).Kˣ) : (LocalCorrespondence.lf w).K) = e.f (D.unif i n)

theorem pi_ex (hC : LocalCorrespondence.LLC) (hA : LocalCorrespondence.IsArt ar) (h : PlaceLiesAbove w (D.q i n)) : ∃ Φ, IsPi ar i n w Φ := by
  obtain ⟨Φ, h1, h2⟩ := ex_unif hC hA h
  exact ⟨Φ, h1, h2⟩

theorem norm_blockRoot_sub_sign_lt_one (hC : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (h : At χ φ i n w) {Φ : (LocalCorrespondence.lf w).W}
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) {U : Fin D.N → WD (LocalCorrespondence.lf w) 1} (hU : Blocks r Φ φ U) (j : Fin D.N) :
    ‖blockRoot i n w Φ U j - (if j.val < B.b + 1 then 1 else -1)‖ < 1 := by
  have := (blocks_good hC hS hL h hΦ hU j).2.2 Φ hΦ
  unfold blockRoot
  split_ifs with h1 h2 h2
  · rw [if_pos h2] at this; exact this
  · rw [if_neg h2] at this; exact this
  · rw [if_pos h2] at this; exact inv_near (Or.inl rfl) this
  · rw [if_neg h2] at this; exact inv_near (Or.inr rfl) this

theorem alph_ne_zero (hC : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (h : At χ φ i n w) {Φ : (LocalCorrespondence.lf w).W}
    (hΦ : LocalCorrespondence.LF.deg Φ = -1) {U : Fin D.N → WD (LocalCorrespondence.lf w) 1} (hU : Blocks r Φ φ U) (j : Fin D.N) :
    blockRoot i n w Φ U j ≠ 0 := fun e => by
  have := norm_blockRoot_sub_sign_lt_one hC hS hL h hΦ hU j
  rw [e, zero_sub, norm_neg] at this
  split_ifs at this <;> simp at this

end

variable (c : Coef B) [CanP] {H : Type}

theorem localOperator_sub_smul_mem_boundaries (hC : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) {C : Cx D c H} (h9 : C.OperatorEigenvalueHypotheses) {m : ℕ} (hm : D.β = m + 1)
    {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {i : Fin D.r} {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : At χ φ i n w) (hμ : IsOfFinOrder χ.μ)
    {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {Φ : (LocalCorrespondence.lf w).W} (hΦ : IsPi ar i n w Φ)
    {U : Fin D.N → WD (LocalCorrespondence.lf w) 1} (hU : Blocks r Φ φ U) (pl : Bool) (j : ℕ) (hj : j ≤ top B.b pl)
    (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hf : EvF n χ φ f) :
    ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) (m + 1), Matrix.mulVec (matrixFamilyAtPoint (f.comp (prT D c n)) (fun k => C.opL k w pl j (m + 1))) x -
      zv i n w Φ U pl j • x ∈ C.Bc (f.comp (prT D c n)) (m + 1) := by
  obtain ⟨e, he, -, -, -⟩ := ext_data hC h.ov
  obtain ⟨s, hs, ht, hb⟩ := h9.opL n χ φ f h.ne hμ h.form hf i w h.ov ar ε r hL e Φ U he (hΦ.2 e he) hU
  have ht' : ∀ k, k ≤ B.b + 1 → s true k = (PP B.b true (blockRoot i n w Φ U)).coeff k / cf w true k := fun k hk => by
    rw [eq_div_iff (blockNormalizingCoeff_ne_zero w true k), PP, if_pos rfl]
    have e1 := congrArg (fun P => Polynomial.coeff P k) ht
    simp only [coeff_sum _ _ _ (show k < B.b + 2 by omega)] at e1
    refine Eq.trans ?_ e1
    simp only [cf, qw, if_true]
    ring
  have hne : s true (B.b + 1) ≠ 0 := by
    rw [ht' _ le_rfl]
    refine div_ne_zero ?_ (blockNormalizingCoeff_ne_zero w true _)
    rw [PP, if_pos rfl]
    have e1 := prod_top (Finset.univ.filter fun j : Fin D.N => j.val < B.b + 1) (blockRoot i n w Φ U)
    rw [card_lo] at e1
    rw [e1]
    exact Finset.prod_ne_zero_iff.2 fun j _ => neg_ne_zero.2 (alph_ne_zero hC hS hL h hΦ.1 hU j)
  have key : s pl j = zv i n w Φ U pl j := by
    cases pl
    · simp only [zv, Bool.false_eq_true, if_false, ← ht' _ le_rfl]
      rw [← div_eq_iff hne, eq_div_iff (blockNormalizingCoeff_ne_zero w false j), PP, if_neg Bool.false_ne_true]
      have e1 := congrArg (fun P => Polynomial.coeff P j) hb
      have hj' : j < B.b + 1 := by simp [top] at hj; omega
      simp only [coeff_sum _ _ _ hj'] at e1
      refine Eq.trans ?_ e1
      simp only [cf, qw, Bool.false_eq_true, if_false]
      ring
    · simp only [zv, if_true]
      exact ht' j (by simpa [top] using hj)
  intro x hx
  have := hs pl j (by simpa [top] using hj)
  rw [hm] at this
  rw [← key]
  exact this x hx

def limitPlaceOperator (C : Cx D c H) (w : ℕ → RamanujanSelberg.Pl D.K) (pl : Bool) (j m n : ℕ) :
    Matrix (Fin (C.loci.rk n (m + 1))) (Fin (C.loci.rk n (m + 1))) (Sbr D c n) :=
  (C.opL n (w n) pl j (m + 1)).map (toBreveLevelRing D c n)

theorem actsBy_limitPlaceOperator (hC : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) (hA : WeightRingProperties) {C : Cx D c H} (h9 : C.OperatorEigenvalueHypotheses) {m : ℕ} (hm : D.β = m + 1)
    {w : ℕ → RamanujanSelberg.Pl D.K} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {i : Fin D.r} {n : ℕ} (h : At χ φ i n (w n))
    (hμ : IsOfFinOrder χ.μ) {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) {Φ : (LocalCorrespondence.lf (w n)).W}
    (hΦ : IsPi ar i n (w n) Φ) {U : Fin D.N → WD (LocalCorrespondence.lf (w n)) 1} (hU : Blocks r Φ φ U) (pl : Bool) (j : ℕ)
    (hj : j ≤ top B.b pl) :
    ActsBy C.loci m n (limitPlaceOperator c C w pl j m n) χ φ (algebraMap (Ql B.p) ℂ_[B.p] (zv i n (w n) Φ U pl j)) :=
  acts c hA C h.form.2.1 (fun k => C.opL k (w n) pl j (m + 1)) _
    fun f hf => localOperator_sub_smul_mem_boundaries c hC hS h9 hm h hμ hL hΦ hU pl j hj f hf

theorem scalar (hC : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) (hA : WeightRingProperties) {C : Cx D c H} (h9 : C.OperatorEigenvalueHypotheses) {m : ℕ} (hm : D.β = m + 1)
    (i : Fin D.r) (w : ℕ → RamanujanSelberg.Pl D.K) (hw : OvR D i w) (pl : Bool) (j : ℕ) (hj : j ≤ top B.b pl) :
    Scalar C.loci m (limitPlaceOperator c C w pl j m) := by
  obtain ⟨ar, ε, r, hL⟩ := hC.2.2.1
  filter_upwards [hw, hyperfilter_le_cofinite (Filter.eventually_cofinite_ne 0)] with n hn hn0
  refine ⟨⟨⟨(C.opL n (w n) pl j m).map (toBreveLevelRing D c n), ?_⟩, ⟨(C.opL n (w n) pl j (m + 2)).map (toBreveLevelRing D c n), ?_⟩⟩, ?_⟩
  · exact ((matrix_map_toBr_mul c n _ _).symm.trans ((congrArg (fun M => Matrix.map M (toBreveLevelRing D c n)) (C.opLc n (w n) pl j m).symm).trans (matrix_map_toBr_mul c n _ _)))
  · exact ((matrix_map_toBr_mul c n _ _).symm.trans ((congrArg (fun M => Matrix.map M (toBreveLevelRing D c n)) (C.opLc n (w n) pl j (m + 1))).trans (matrix_map_toBr_mul c n _ _)))
  intro χ φ hf hμ _
  have hμ' : IsOfFinOrder χ.μ := isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos B.fp.out.pos n, hμ⟩
  have h : At χ φ i n (w n) := ⟨hf, hn0, hn⟩
  obtain ⟨Φ, hΦ⟩ := pi_ex hC hL.1 hn
  obtain ⟨U, hU⟩ := blocks_ex hC hS hL h Φ hΦ.1
  exact ⟨_, actsBy_limitPlaceOperator c hC hS hA h9 hm h hμ' hL hΦ hU pl j hj⟩

end ArtinGaloisProofs.F8_blocks
