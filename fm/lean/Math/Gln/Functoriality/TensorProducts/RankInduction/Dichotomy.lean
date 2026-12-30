import Gln.Functoriality.TensorProducts.RankInduction.NormalisingProducts
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.T
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
variable {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜}
theorem matrixFourierTransform_neg {n m : ℕ} (b : Bool) (Φ : (Fin n → Fin m → 𝕜) → ℂ) (ξ : Fin n → Fin m → 𝕜) : matrixFourierTransform b Φ (-ξ) = matrixFourierTransform (!b) Φ ξ := by
  unfold matrixFourierTransform; congr 1; congr 1; funext x
  have e : (∑ i, x i ⬝ᵥ (-ξ) i) = -(∑ i, x i ⬝ᵥ ξ i) := by simp
  rw [e, SchwartzFourierTransform.ps_neg]
theorem God_smul_right {n : ℕ} (b : Bool) (χ : 𝕜 → ℂ) (W : Fn 𝕜 n) (c : ℂ) (Ψ : SchwartzMatrixSpace 𝕜 n (n + 1)) :
    God b χ W ⇑(c • Ψ) = fun g => c * God b χ W Ψ g := by
  funext g; unfold God
  simp only [_root_.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  ring
theorem tilde_godement (L : LF C) {b : Bool} {n : ℕ} {W : Fn 𝕜 n} {α : ℝ} (hW : WhittakerWithSharpGauge b α W) (p : PP C) (hp : |p.2.re| ≤ α)
    (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) : ∃ Φ' : SchwartzMatrixSpace 𝕜 n (n + 1), contragredientWhittaker (God b (C.ch p.1 p.2) W Φ) = God (!b) (C.ch (L.du p).1 (L.du p).2) (contragredientWhittaker W) Φ' := by
  refine ⟨C.ch p.1 0 ((-1) ^ n) • SchwartzFourierTransform.matrixFourierSchwartz (!b) Φ, ?_⟩
  rw [ArchimedeanWhittakerTheory.dual 𝕜 C n b α p.1 p.2 W Φ hp hW, God_smul_right]
  have e2 : (fun ξ => matrixFourierTransform b (⇑Φ) (-ξ)) = ⇑(SchwartzFourierTransform.matrixFourierSchwartz (!b) Φ) := funext fun ξ => by rw [SchwartzFourierTransform.matrixFourierSchwartz_coe, matrixFourierTransform_neg]
  rw [L.inv, e2]; rfl
def abd (M : Multiset (PP C)) : ℝ := (M.map fun p => |p.2.re|).sum
theorem absBound_nonneg (M : Multiset (PP C)) : 0 ≤ abd M :=
  Multiset.sum_nonneg fun x hx => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg _
theorem abs_re_le_absBound {M : Multiset (PP C)} {p : PP C} (h : p ∈ M) : |p.2.re| ≤ abd M :=
  Multiset.single_le_sum (fun x hx => by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx; exact abs_nonneg _) _ (Multiset.mem_map_of_mem _ h)
theorem exists_til_padG_eq_padG_til (L : LF C) (hT : TowerClosure₂) {b : Bool} {m : ℕ} {M : Multiset (PP C)} {w : Fn 𝕜 m} (hw : Tow C b m M w)
    (q : ℕ → PP C) (Φ : Tw 𝕜) : ∀ d, ∃ Φ' : Tw 𝕜,
      contragredientWhittaker (godementPadding C b q w (fun j => Φ j) d) = godementPadding C (!b) (fun j => L.du (q j)) (contragredientWhittaker w) (fun j => Φ' j) d
  | 0 => ⟨Φ, rfl⟩
  | d + 1 => by
    obtain ⟨Φ', h'⟩ := exists_til_padG_eq_padG_til L hT hw q Φ d
    have tw := tower_godementPadding (q := q) hw Φ d
    have hW := (hT 𝕜 C L b _ _ _ tw).1 (abd (paddingCharacters q d + M) + |(q d).2.re|) (add_nonneg (absBound_nonneg _) (abs_nonneg _))
      (fun p hp => (abs_re_le_absBound hp).trans (le_add_of_nonneg_right (abs_nonneg _)))
    obtain ⟨Ψ, hΨ⟩ := tilde_godement L hW (q d) (le_add_of_nonneg_left (absBound_nonneg _)) (Φ (m + d))
    refine ⟨Function.update Φ' (m + d) Ψ, ?_⟩
    have hc : godementPadding C (!b) (fun j => L.du (q j)) (contragredientWhittaker w) (fun j => ⇑(Function.update Φ' (m + d) Ψ j)) d =
        godementPadding C (!b) (fun j => L.du (q j)) (contragredientWhittaker w) (fun j => ⇑(Φ' j)) d :=
      godementPadding_congr _ _ _ d fun j hj => by rw [Function.update_of_ne (show j ≠ m + d by omega)]
    show contragredientWhittaker (God b (C.ch (q d).1 (q d).2) (godementPadding C b q w (fun j => ⇑(Φ j)) d) ⇑(Φ (m + d))) =
      God (!b) (C.ch (L.du (q d)).1 (L.du (q d)).2) (godementPadding C (!b) (fun j => L.du (q j)) (contragredientWhittaker w)
        (fun j => ⇑(Function.update Φ' (m + d) Ψ j)) d) ⇑(Function.update Φ' (m + d) Ψ (m + d))
    rw [hΨ, h', hc, Function.update_self]
theorem exists_pairHasPoleOrder_succ_left (L : LF C) (hP : PairFamilyClosureProperties) (hPe : Peel) {b : Bool} {n m : ℕ} {ℓ : List (PP C)} {M' : Multiset (PP C)} {W : Fn 𝕜 n} {w : Fn 𝕜 m}
    {s₀ : ℂ} {t : ℤ} (hW : IsTowerPairFamilyValue C b n ℓ W) (hw : Tow C (!b) m M' w) (hnm : n ≤ m) (hG : PairHasPoleOrder s₀ t W w) (p : PP C) :
    ∃ W' : Fn 𝕜 (n + 1), IsTowerPairFamilyValue C b (n + 1) (p :: ℓ) W' ∧ PairHasPoleOrder s₀ t W' w := by
  obtain ⟨Φ, hΦ, hG'⟩ := hPe 𝕜 C L b n m _ M' W w s₀ t hW.1 hw hnm hG p
  exact ⟨_, cl_cons L hP hW p hΦ, hG'⟩
theorem exists_pairHasPoleOrder_succ_right (L : LF C) (hP : PairFamilyClosureProperties) (hPe : Peel) {b : Bool} {n m : ℕ} {ℓ : List (PP C)} {M : Multiset (PP C)} {W : Fn 𝕜 n} {w : Fn 𝕜 m}
    {s₀ : ℂ} {t : ℤ} (hW : Tow C b n M W) (hw : IsTowerPairFamilyValue C (!b) m ℓ w) (hmn : m ≤ n) (hG : PairHasPoleOrder s₀ t W w) (p : PP C) :
    ∃ w' : Fn 𝕜 (m + 1), IsTowerPairFamilyValue C (!b) (m + 1) (p :: ℓ) w' ∧ PairHasPoleOrder s₀ t W w' := by
  have hW' : Tow C (!(!b)) n M W := by rw [Bool.not_not]; exact hW
  obtain ⟨Φ, hΦ, hG'⟩ := hPe 𝕜 C L (!b) m n _ M w W s₀ t hw.1 hW' hmn (pairHasPoleOrder_symm hG) p
  exact ⟨_, cl_cons L hP hw p hΦ, pairHasPoleOrder_symm hG'⟩
theorem exists_pairHasPoleOrder_padding_succ (L : LF C) (hPe : Peel) {b : Bool} {n m d : ℕ} {M M' : Multiset (PP C)} {W : Fn 𝕜 n} {w : Fn 𝕜 m} {q : ℕ → PP C}
    {Φ : Tw 𝕜} {s₀ : ℂ} {t : ℤ} (hW : Tow C b n M W) (hw : Tow C (!b) m M' w) (hle : m + d ≤ n)
    (hG : PairHasPoleOrder s₀ t W (godementPadding C (!b) q w (fun j => Φ j) d)) : ∃ Φ' : Tw 𝕜, PairHasPoleOrder s₀ t W (godementPadding C (!b) q w (fun j => Φ' j) (d + 1)) := by
  have hW' : Tow C (!(!b)) n M W := by rw [Bool.not_not]; exact hW
  obtain ⟨Φ₀, -, hG'⟩ := hPe 𝕜 C L (!b) (m + d) n _ M _ W s₀ t (tower_godementPadding hw Φ d) hW' hle (pairHasPoleOrder_symm hG) (q d)
  refine ⟨Function.update Φ (m + d) Φ₀, pairHasPoleOrder_symm ?_⟩
  have hc : godementPadding C (!b) q w (fun j => ⇑(Function.update Φ (m + d) Φ₀ j)) d = godementPadding C (!b) q w (fun j => ⇑(Φ j)) d :=
    godementPadding_congr _ _ _ d fun j hj => by rw [Function.update_of_ne (show j ≠ m + d by omega)]
  show PairHasPoleOrder s₀ t (God (!b) (C.ch (q d).1 (q d).2) (godementPadding C (!b) q w (fun j => ⇑(Function.update Φ (m + d) Φ₀ j)) d)
    ⇑(Function.update Φ (m + d) Φ₀ (m + d))) W
  rw [hc, Function.update_self]; exact hG'
variable {L : LF C}
def Clm (S : BlockSystem L) (b : Bool) (s₀ : ℂ) (A B : List S.β) (q : ℕ → PP C) (d : ℕ) : Prop :=
  ∃ (n m : ℕ) (W : Fn 𝕜 n) (w : Fn 𝕜 m) (Φ : Tw 𝕜), IsTowerPairFamilyValue C b n (blockLayers S A) W ∧ IsTowerPairFamilyValue C (!b) m (blockLayers S B) w ∧
    PairHasPoleOrder s₀ (S.tot A B s₀ : ℤ) W (godementPadding C (!b) q w (fun j => Φ j) d)
theorem dualBack (S : BlockSystem L) (hT : TowerClosure₂) (hP : PairFamilyClosureProperties) (hD : DualTowerPoleOrders) {b : Bool} {s₀ : ℂ} {A B : List S.β} {q : ℕ → PP C} {d : ℕ}
    (hq : ∀ j, ∀ p ∈ blockLayers S A, (s₀ + p.2 + (q j).2).im ≠ 0)
    (h : Clm S (!b) (1 - s₀) (dl S A) (dl S B) (fun j => L.du (q j)) d) : Clm S b s₀ A B q d := by
  obtain ⟨n, m, W', w', Φ, hW', hw', hG⟩ := h
  have tp := tower_godementPadding (q := fun j => L.du (q j)) hw'.1 Φ d
  obtain ⟨za, hza⟩ := exists_aa_ne_zero L ((blockLayers S (dl S A) : List (PP C)) : Multiset (PP C)) (paddingCharacters (fun j => L.du (q j)) d + (blockLayers S (dl S B) : List (PP C)))
  obtain ⟨zb, hzb⟩ := exists_bb_ne_zero L ((blockLayers S (dl S A) : List (PP C)) : Multiset (PP C)) (paddingCharacters (fun j => L.du (q j)) d + (blockLayers S (dl S B) : List (PP C)))
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.1 (ord_fin (normalisingProduct_differentiable L _ _) hza (1 - s₀))
  obtain ⟨p', hp'⟩ := ENat.ne_top_iff_exists.1 (ord_fin (dualNormalisingProduct_differentiable L _ _) hzb (1 - s₀))
  have hG2 := hD 𝕜 C L (!b) n (m + d) _ _ W' _ (1 - s₀) _ p p' hW'.1 tp hp.symm hp'.symm hG
  have hq2 : ∀ j, ∀ x ∈ blockLayers S (dl S A), (1 - s₀ + x.2 + (L.du (q j)).2).im ≠ 0 := by
    intro j x hx
    rw [layers_dl] at hx
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    have := hq j x0 (List.mem_reverse.1 hx0)
    simp only [LF.du, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im] at this ⊢
    intro h; apply this; linarith
  have oi := ordId S (dl S A) (dl S B) (fun j => L.du (q j)) d (1 - s₀) hq2
  rw [dualList_dualList, dualList_dualList, sub_sub_cancel, ← hp, ← hp'] at oi
  have oi' : S.tot A B s₀ + p = S.tot (dl S A) (dl S B) (1 - s₀) + p' := by exact_mod_cast oi
  obtain ⟨Φ'', hΦ''⟩ := exists_til_padG_eq_padG_til L hT hw'.1 (fun j => L.du (q j)) Φ d
  refine ⟨n, m, contragredientWhittaker W', contragredientWhittaker w', Φ'', ?_, ?_, ?_⟩
  · have := Cl_not_til L hT hP hW'; rwa [reverse_map_layers_dl, Bool.not_not] at this
  · have := Cl_not_til L hT hP hw'; rwa [reverse_map_layers_dl, Bool.not_not] at this
  · rw [hΦ'', sub_sub_cancel] at hG2
    have eq : (fun j => L.du (L.du (q j))) = q := funext fun j => dual_dual_parameter (q j)
    rw [eq, Bool.not_not] at hG2
    have et : ((S.tot (dl S A) (dl S B) (1 - s₀) : ℕ) : ℤ) + p' - p = S.tot A B s₀ := by omega
    rwa [et] at hG2
def sz (S : BlockSystem L) (A : List S.β) : ℕ := (blockLayers S A).length
def LeftTopBlockHasNoPole (S : BlockSystem L) (s₀ : ℂ) (A B : List S.β) : Prop := ∃ X A', A = X :: A' ∧ ∀ Y ∈ B, S.po X Y s₀ = 0
def RightTopBlockHasNoPole (S : BlockSystem L) (s₀ : ℂ) (A B : List S.β) : Prop := ∃ Y B', B = Y :: B' ∧ ∀ X ∈ A, S.po X Y s₀ = 0
def Top (S : BlockSystem L) (s₀ : ℂ) (A B : List S.β) (d : ℕ) : Prop :=
  (0 < d ∧ sz S A ≤ sz S B + d) ∨ (sz S A = sz S B + d + 1 ∧ LeftTopBlockHasNoPole S s₀ A B) ∨ (d = 0 ∧ sz S B = sz S A + 1 ∧ RightTopBlockHasNoPole S s₀ A B) ∨
    (d = 0 ∧ sz S A = sz S B ∧ ((A = [] ∧ B = []) ∨ (LeftTopBlockHasNoPole S s₀ A B ∧ RightTopBlockHasNoPole S s₀ A B)))
theorem size_dualList (S : BlockSystem L) (A : List S.β) : sz S (dl S A) = sz S A := length_layers_dualList S A
theorem sz_cons (S : BlockSystem L) (X : S.β) (A : List S.β) : sz S (X :: A) = (S.lay X).length + sz S A := by
  simp [sz, blockLayers, List.flatMap_cons]
theorem one_le_length_lay (S : BlockSystem L) (X : S.β) : 1 ≤ (S.lay X).length := by rcases S.len X with h | h <;> omega
theorem sz_zero (S : BlockSystem L) {A : List S.β} (h : sz S A = 0) : A = [] := by
  cases A with
  | nil => rfl
  | cons X A => have := one_le_length_lay S X; rw [sz_cons] at h; omega
theorem center_le_center_first (S : BlockSystem L) {X : S.β} {A : List S.β} (h : S.IsLanglandsOrdered (X :: A)) : ∀ Z ∈ X :: A, S.cen Z ≤ S.cen X := by
  intro Z hZ
  rcases List.mem_cons.1 hZ with rfl | hZ
  · exact le_rfl
  · exact (List.pairwise_cons.1 h.1).1 Z hZ
theorem cen_last_le_of_ok (S : BlockSystem L) {A : List S.β} (h : S.IsLanglandsOrdered A) {Z : S.β} {R : List S.β} (e : A.reverse = Z :: R) : ∀ W ∈ A, S.cen Z ≤ S.cen W := by
  have hr : (Z :: R).Pairwise (fun X Y => S.cen X ≤ S.cen Y) := by rw [← e]; exact List.pairwise_reverse.2 h.1
  intro W hW
  have hW' : W ∈ Z :: R := by rw [← e]; exact List.mem_reverse.2 hW
  rcases List.mem_cons.1 hW' with rfl | hW'
  · exact le_rfl
  · exact (List.pairwise_cons.1 hr).1 W hW'
theorem abs_cen_lt_half_of_ok (S : BlockSystem L) {A : List S.β} (h : S.IsLanglandsOrdered A) {X : S.β} (hX : X ∈ A) : |S.cen X| < 1 / 2 := h.2 X hX
theorem rev_ne {α : Type} {A : List α} (h : A ≠ []) : ∃ Z R, A.reverse = Z :: R := by
  cases hr : A.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.1 hr) h
  | cons Z R => exact ⟨Z, R, rfl⟩
theorem nf (S : BlockSystem L) {s : ℂ} {X : S.β} {B : List S.β} (h : ¬ ∀ Y ∈ B, S.po X Y s = 0) : ∃ Y ∈ B, s.re + S.cen X + S.cen Y ≤ 0 := by
  push_neg at h; obtain ⟨Y, hY, h⟩ := h; exact ⟨Y, hY, S.p1 X Y s h⟩
theorem nf' (S : BlockSystem L) {s : ℂ} {Y : S.β} {A : List S.β} (h : ¬ ∀ X ∈ A, S.po X Y s = 0) : ∃ X ∈ A, s.re + S.cen X + S.cen Y ≤ 0 := by
  push_neg at h; obtain ⟨X, hX, h⟩ := h; exact ⟨X, hX, S.p1 X Y s h⟩
theorem dualList_eq_cons (S : BlockSystem L) {A : List S.β} {Z : S.β} {R : List S.β} (e : A.reverse = Z :: R) : dl S A = S.du Z :: R.map S.du := by
  simp [dl, e]
theorem exists_of_mem_dualList (S : BlockSystem L) {B : List S.β} {Y : S.β} (h : Y ∈ dl S B) : ∃ Y₀ ∈ B, Y = S.du Y₀ := by
  obtain ⟨Y₀, h0, rfl⟩ := List.mem_map.1 h; exact ⟨Y₀, List.mem_reverse.1 h0, rfl⟩
theorem firstAuxCondition (S : BlockSystem L) {s : ℂ} {A B : List S.β} {Z : S.β} {R : List S.β} (e : A.reverse = Z :: R) (h : ¬ LeftTopBlockHasNoPole S (1 - s) (dl S A) (dl S B)) :
    ∃ Y ∈ B, 1 - s.re - S.cen Z - S.cen Y ≤ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  refine ⟨S.du Z, R.map S.du, dualList_eq_cons S e, fun Y hY => ?_⟩
  obtain ⟨Y₀, h0, rfl⟩ := exists_of_mem_dualList S hY
  by_contra hne
  have := S.p1 _ _ _ hne
  rw [S.centre_dual_eq_neg, S.centre_dual_eq_neg, Complex.sub_re, Complex.one_re] at this
  have := hc Y₀ h0; linarith
theorem exists_dual_center_nonpos (S : BlockSystem L) {s : ℂ} {A B : List S.β} {Z : S.β} {R : List S.β} (e : B.reverse = Z :: R) (h : ¬ RightTopBlockHasNoPole S (1 - s) (dl S A) (dl S B)) :
    ∃ X ∈ A, 1 - s.re - S.cen X - S.cen Z ≤ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  refine ⟨S.du Z, R.map S.du, dualList_eq_cons S e, fun X hX => ?_⟩
  obtain ⟨X₀, h0, rfl⟩ := exists_of_mem_dualList S hX
  by_contra hne
  have := S.p1 _ _ _ hne
  rw [S.centre_dual_eq_neg, S.centre_dual_eq_neg, Complex.sub_re, Complex.one_re] at this
  have := hc X₀ h0; linarith
theorem ne_of_sz (S : BlockSystem L) {A : List S.β} (h : 0 < sz S A) : A ≠ [] := by rintro rfl; simp [sz, blockLayers] at h
theorem top_or_top_dual (S : BlockSystem L) {s₀ : ℂ} {A B : List S.β} {d : ℕ} (hA : S.IsLanglandsOrdered A) (hB : S.IsLanglandsOrdered B)
    (h1 : sz S A ≤ sz S B + d + 1) (h2 : sz S B + d ≤ sz S A + 1) :
    Top S s₀ A B d ∨ Top S (1 - s₀) (dl S A) (dl S B) d := by
  rw [Top, Top, size_dualList, size_dualList]
  by_cases c1 : 0 < d ∧ sz S A ≤ sz S B + d
  · exact Or.inl (Or.inl c1)
  by_cases c2 : sz S A = sz S B + d + 1
  · obtain ⟨X, A', rfl⟩ : ∃ X A', A = X :: A' := by
      cases A with
      | nil => simp [sz, blockLayers] at c2
      | cons X A' => exact ⟨X, A', rfl⟩
    obtain ⟨Z, R, e⟩ := rev_ne (List.cons_ne_nil X A')
    by_cases f : ∀ Y ∈ B, S.po X Y s₀ = 0
    · exact Or.inl (Or.inr (Or.inl ⟨c2, X, A', rfl, f⟩))
    by_cases f' : LeftTopBlockHasNoPole S (1 - s₀) (dl S (X :: A')) (dl S B)
    · exact Or.inr (Or.inr (Or.inl ⟨c2, f'⟩))
    exfalso
    obtain ⟨Y₁, hY₁, i1⟩ := nf S f
    obtain ⟨Y₂, hY₂, i2⟩ := firstAuxCondition S e f'
    have a1 := cen_last_le_of_ok S hA e X (List.mem_cons_self)
    have a2 := center_le_center_first S hA Z (by rw [← List.mem_reverse, e]; exact List.mem_cons_self)
    have b1 := abs_lt.1 (abs_cen_lt_half_of_ok S hB hY₁)
    have b2 := abs_lt.1 (abs_cen_lt_half_of_ok S hB hY₂)
    linarith
  have hd : d = 0 := by omega
  subst hd
  by_cases c3 : sz S B = sz S A + 1
  · obtain ⟨Y, B', rfl⟩ : ∃ Y B', B = Y :: B' := by
      cases B with
      | nil => simp [sz, blockLayers] at c3
      | cons Y B' => exact ⟨Y, B', rfl⟩
    obtain ⟨Z, R, e⟩ := rev_ne (List.cons_ne_nil Y B')
    by_cases f : ∀ X ∈ A, S.po X Y s₀ = 0
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, c3, Y, B', rfl, f⟩)))
    by_cases f' : RightTopBlockHasNoPole S (1 - s₀) (dl S A) (dl S (Y :: B'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, c3, f'⟩)))
    exfalso
    obtain ⟨X₁, hX₁, i1⟩ := nf' S f
    obtain ⟨X₂, hX₂, i2⟩ := exists_dual_center_nonpos S e f'
    have a1 := cen_last_le_of_ok S hB e Y (List.mem_cons_self)
    have b1 := abs_lt.1 (abs_cen_lt_half_of_ok S hA hX₁)
    have b2 := abs_lt.1 (abs_cen_lt_half_of_ok S hA hX₂)
    linarith
  have c4 : sz S A = sz S B := by omega
  by_cases c5 : sz S A = 0
  · have hA0 := sz_zero S c5
    have hB0 := sz_zero S (by omega : sz S B = 0)
    exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, c4, Or.inl ⟨hA0, hB0⟩⟩)))
  obtain ⟨X, A', rfl⟩ : ∃ X A', A = X :: A' := by
    cases A with
    | nil => simp [sz, blockLayers] at c5
    | cons X A' => exact ⟨X, A', rfl⟩
  obtain ⟨Y, B', rfl⟩ : ∃ Y B', B = Y :: B' := by
    cases B with
    | nil => exfalso; apply c5; rw [c4]; rfl
    | cons Y B' => exact ⟨Y, B', rfl⟩
  obtain ⟨Z, R, e⟩ := rev_ne (List.cons_ne_nil X A')
  obtain ⟨Z', R', e'⟩ := rev_ne (List.cons_ne_nil Y B')
  by_cases fa : (∀ Y' ∈ Y :: B', S.po X Y' s₀ = 0) ∧ (∀ X' ∈ X :: A', S.po X' Y s₀ = 0)
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, c4, Or.inr ⟨⟨X, A', rfl, fa.1⟩, ⟨Y, B', rfl, fa.2⟩⟩⟩)))
  by_cases fb : LeftTopBlockHasNoPole S (1 - s₀) (dl S (X :: A')) (dl S (Y :: B')) ∧ RightTopBlockHasNoPole S (1 - s₀) (dl S (X :: A')) (dl S (Y :: B'))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, c4, Or.inr fb⟩)))
  exfalso
  have tA := center_le_center_first S hA
  have tB := center_le_center_first S hB
  have bA := cen_last_le_of_ok S hA e
  have bB := cen_last_le_of_ok S hB e'
  have zA : Z ∈ X :: A' := by rw [← List.mem_reverse, e]; exact List.mem_cons_self
  have zB : Z' ∈ Y :: B' := by rw [← List.mem_reverse, e']; exact List.mem_cons_self
  rcases not_and_or.1 fa with f | f <;> rcases not_and_or.1 fb with g | g
  · obtain ⟨Y₁, h1, i1⟩ := nf S f
    obtain ⟨Y₂, h2, i2⟩ := firstAuxCondition S e g
    have := tA Z zA; have := abs_lt.1 (abs_cen_lt_half_of_ok S hB h1); have := abs_lt.1 (abs_cen_lt_half_of_ok S hB h2); linarith
  · obtain ⟨Y₁, h1, i1⟩ := nf S f
    obtain ⟨X₂, h2, i2⟩ := exists_dual_center_nonpos S e' g
    have := tA X₂ h2; have := bB Y₁ h1; linarith
  · obtain ⟨X₁, h1, i1⟩ := nf' S f
    obtain ⟨Y₂, h2, i2⟩ := firstAuxCondition S e g
    have := bA X₁ h1; have := tB Y₂ h2; linarith
  · obtain ⟨X₁, h1, i1⟩ := nf' S f
    obtain ⟨X₂, h2, i2⟩ := exists_dual_center_nonpos S e' g
    have := tB Z' zB; have := abs_lt.1 (abs_cen_lt_half_of_ok S hA h1); have := abs_lt.1 (abs_cen_lt_half_of_ok S hA h2); linarith
end FontaineMazurTheory.Z.T
