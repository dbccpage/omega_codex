import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Statement
section

open MvPolynomial Filter

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q
namespace ExtremalDimensionExponent
open LarsenPinkRootElements.LarsenPinkInequality₂

variable {k : ℕ → Type} [∀ n, Field (k n)] {K : Type} [Field K] {σ : Type} [Fintype σ]
  {U : Ultrafilter ℕ} {π : (∀ n, k n) →+* K} {N : ℕ → ℝ} {C : ∀ n, Set (σ → k n)}

theorem bd_mono {d : ℕ} {x y : ℝ} (hN : Tendsto N U atTop) (h : Bd U π N C d x) (hxy : x ≤ y) :
    Bd U π N C d y :=
  fun S hS hd => (h S hS hd).mono hN hxy

theorem bd_closed {d : ℕ} {x : ℝ} (h : ∀ y, x < y → Bd U π N C d y) : Bd U π N C d x :=
  fun S hS hd => UltrafilterExponentLe.closed fun y hy => h y hy S hS hd

theorem bd_unit (hN : Tendsto N U atTop) (hf : ∀ n, (C n).Finite)
    (hc : ∀ n, ((C n).ncard : ℝ) = N n) (d : ℕ) : Bd U π N C d 1 := fun S hS _ =>
  UltrafilterExponentLe.one hN fun n => by
    rw [← hc n]
    exact_mod_cast Set.ncard_le_ncard (hS n) (hf n)

theorem bd_base (hG : LarsenPinkRootElements.Geo K) (h : LarsenPinkRootElements.IsUltraproduct U π) (hN : Tendsto N U atTop) : Bd U π N C 1 0 :=
  fun S _ hd => le_of_finite h hN S (hG.one.1 hd)

theorem bd_nonneg (hG : LarsenPinkRootElements.Geo K) (h : LarsenPinkRootElements.IsUltraproduct U π) (hN : Tendsto N U atTop)
    (hne : ∀ n, (C n).Nonempty) {d : ℕ} {x : ℝ} (hb : Bd U π N C (d + 1) x) : 0 ≤ x := by
  by_contra hx
  push Not at hx
  choose pt hpt using hne
  have h1 : LarsenPinkRootElements.DimLt (st U π fun n => ({pt n} : Set (σ → k n))) (d + 1) := by
    refine hG.mono (T := {lv π pt}) ?_ (by omega) (hG.one.2 (Set.finite_singleton _))
    rintro y ⟨a, ha, rfl⟩
    exact (ultralimitVec_eq_iff h a pt).2 (ha.mono fun n e => e)
  have h2 := hb _ (fun n => Set.singleton_subset_iff.2 (hpt n)) h1 (-x / 2) (by linarith)
  obtain ⟨n, e1, e2⟩ := (h2.and (hN.eventually_gt_atTop 1)).exists
  simp only [Set.ncard_singleton, Nat.cast_one] at e1
  have := Real.rpow_lt_one_of_one_lt_of_neg e2 (show x + -x / 2 < 0 by linarith)
  linarith

theorem one_le_of_le (hN : Tendsto N U atTop) (hc : ∀ n, ((C n).ncard : ℝ) = N n) {x : ℝ}
    (hl : UltrafilterExponentLe U N (fun n => (C n).ncard) x) : 1 ≤ x := by
  by_contra hx
  push Not at hx
  obtain ⟨n, e1, e2⟩ := ((hl ((1 - x) / 2) (by linarith)).and (hN.eventually_gt_atTop 1)).exists
  rw [hc n] at e1
  have := Real.rpow_lt_rpow_of_exponent_lt e2 (show x + (1 - x) / 2 < 1 by linarith)
  rw [Real.rpow_one] at this
  linarith

def dimExp (U : Ultrafilter ℕ) (π : (∀ n, k n) →+* K) (N : ℕ → ℝ) (C : ∀ n, Set (σ → k n))
    (d : ℕ) : ℝ := sInf {x | Bd U π N C (d + 1) x}

theorem dimExp_le (hG : LarsenPinkRootElements.Geo K) (h : LarsenPinkRootElements.IsUltraproduct U π) (hN : Tendsto N U atTop)
    (hne : ∀ n, (C n).Nonempty) {d : ℕ} {x : ℝ} (hb : Bd U π N C (d + 1) x) :
    dimExp U π N C d ≤ x :=
  csInf_le ⟨0, fun _ hy => bd_nonneg hG h hN hne hy⟩ hb

theorem bd_dimExp (hN : Tendsto N U atTop) (hf : ∀ n, (C n).Finite)
    (hc : ∀ n, ((C n).ncard : ℝ) = N n) (d : ℕ) :
    Bd U π N C (d + 1) (dimExp U π N C d) := by
  refine bd_closed fun y hy => ?_
  obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt ⟨1, bd_unit hN hf hc (d + 1)⟩ hy
  exact bd_mono hN hx hxy.le

theorem exists_gap (S : Finset ℕ) (f : ℕ → ℝ) {r : ℝ} (hr : 0 < r) (hf : ∀ c ∈ S, 0 < f c) :
    ∃ e : ℝ, 0 < e ∧ e ≤ r ∧ ∀ c ∈ S, e ≤ f c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨r, hr, le_rfl, by simp⟩
  | insert i s _ ih =>
    obtain ⟨e, e0, e1, e2⟩ := ih fun c hc => hf c (by simp [hc])
    refine ⟨min e (f i), lt_min e0 (hf i (by simp)), (min_le_left _ _).trans e1, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (e2 c hc)

theorem exists_extremal (hG : LarsenPinkRootElements.Geo K) (h : LarsenPinkRootElements.IsUltraproduct U π) (hN : Tendsto N U atTop)
    (hf : ∀ n, (C n).Finite) (hc : ∀ n, ((C n).ncard : ℝ) = N n) (hne : ∀ n, (C n).Nonempty) :
    ∃ (r e : ℝ) (a : ℕ), 0 < r ∧ 0 < e ∧ 1 ≤ a ∧ (∀ d : ℕ, Bd U π N C (d + 1) (r * d)) ∧
      (∀ c : ℕ, a < c → Bd U π N C (c + 1) (r * c - e)) ∧
      ∀ t : ℝ, 0 < t → ¬ Bd U π N C (a + 1) (r * a - t) := by
  classical
  set F := dimExp U π N C with hF
  have hB := bd_dimExp (π := π) hN hf hc
  have hu : ∀ d, F d ≤ 1 := fun d => dimExp_le hG h hN hne (bd_unit hN hf hc _)
  have h0 : F 0 = 0 := le_antisymm (dimExp_le hG h hN hne (bd_base hG h hN))
    (bd_nonneg hG h hN hne (hB 0))
  set D := Fintype.card σ with hD
  have hdim : LarsenPinkRootElements.DimLt (st U π C) (D + 1) := hG.mono (Set.subset_univ _) le_rfl (hG.univ σ).1
  have hD1 : F D = 1 :=
    le_antisymm (hu D) (one_le_of_le hN hc (hB D C (fun _ => subset_rfl) hdim))
  have hDp : 1 ≤ D := by
    by_contra hc0
    have e : D = 0 := by omega
    rw [e] at hD1
    rw [h0] at hD1
    exact zero_ne_one hD1
  obtain ⟨d0, hd0, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 D) (fun d => F d / (d : ℝ))
    ⟨D, Finset.mem_Icc.2 ⟨hDp, le_rfl⟩⟩
  have hd01 := (Finset.mem_Icc.1 hd0).1
  set r := F d0 / (d0 : ℝ) with hr
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDp
  have hdr : (0 : ℝ) < d0 := by exact_mod_cast hd01
  have hle1 : 1 / (D : ℝ) ≤ r := by
    have := hmax D (Finset.mem_Icc.2 ⟨hDp, le_rfl⟩)
    rwa [hD1] at this
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hle1
  have hrD : 1 ≤ r * D := by
    have := mul_le_mul_of_nonneg_right hle1 hDr.le
    rwa [div_mul_cancel₀ _ hDr.ne'] at this
  have hlarge : ∀ c : ℕ, D < c → F c ≤ r * c - r := by
    intro c hc'
    have e1 : (D : ℝ) + 1 ≤ c := by exact_mod_cast hc'
    nlinarith [hu c]
  have hle : ∀ d : ℕ, F d ≤ r * d := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [h0]
    by_cases hdD : d ≤ D
    · have := hmax d (Finset.mem_Icc.2 ⟨hd, hdD⟩)
      have hdp : (0 : ℝ) < d := by exact_mod_cast hd
      exact (div_le_iff₀ hdp).1 this
    · have := hlarge d (by omega)
      linarith
  set S := (Finset.Icc 1 D).filter fun d => F d = r * d with hS
  have hSne : S.Nonempty :=
    ⟨d0, Finset.mem_filter.2 ⟨hd0, by rw [hr]; field_simp⟩⟩
  set a := S.max' hSne with ha
  have haS := Finset.max'_mem S hSne
  rw [← ha] at haS
  obtain ⟨ha1, haF⟩ := Finset.mem_filter.1 haS
  have ha2 := Finset.mem_Icc.1 ha1
  have hgap : ∀ c ∈ Finset.Ioc a D, 0 < r * c - F c := by
    intro c hc'
    obtain ⟨c1, c2⟩ := Finset.mem_Ioc.1 hc'
    have : F c ≠ r * c := fun e => by
      have := Finset.le_max' S c (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, c2⟩, e⟩)
      omega
    have := lt_of_le_of_ne (hle c) this
    linarith
  obtain ⟨e, e0, e1, e2⟩ := exists_gap (Finset.Ioc a D) (fun c => r * c - F c) hr0 hgap
  refine ⟨r, e, a, hr0, e0, ha2.1, fun d => bd_mono hN (hB d) (hle d), fun c hc' => ?_,
    fun t ht hb => ?_⟩
  · refine bd_mono hN (hB c) ?_
    by_cases hcD : c ≤ D
    · have := e2 c (Finset.mem_Ioc.2 ⟨hc', hcD⟩)
      linarith
    · have := hlarge c (by omega)
      linarith
  · have := dimExp_le hG h hN hne hb
    rw [← hF] at this
    linarith

theorem pick_irr (hG : LarsenPinkRootElements.Geo K) (h : LarsenPinkRootElements.IsUltraproduct U π) (hN : Tendsto N U atTop)
    (hf : ∀ n, (C n).Finite) {r t : ℝ} {a : ℕ} (ha : 1 ≤ a) (ht : t < r)
    (hall : ∀ d : ℕ, Bd U π N C (d + 1) (r * d)) (hno : ¬ Bd U π N C (a + 1) (r * a - t)) :
    ∃ X : ∀ n, Set (σ → k n), (∀ n, X n ⊆ C n) ∧ LarsenPinkRootElements.Irr (st U π X) ∧
      LarsenPinkRootElements.DimLt (st U π X) (a + 1) ∧ ¬ LarsenPinkRootElements.DimLt (st U π X) a ∧
      ¬ UltrafilterExponentLe U N (fun n => (X n).ncard) (r * a - t) := by
  unfold Bd at hno
  push Not at hno
  obtain ⟨S, hS, hd, hl⟩ := hno
  have : ∃ X : ∀ n, Set (σ → k n), (∀ n, X n ⊆ S n) ∧ LarsenPinkRootElements.Irr (st U π X) ∧
      ¬ UltrafilterExponentLe U N (fun n => (X n).ncard) (r * a - t) := by
    by_contra hcon
    push Not at hcon
    exact hl (le_of_irr hG h hN S (fun n => (hf n).subset (hS n)) hcon)
  obtain ⟨X, hX, hI, hL⟩ := this
  have hXC : ∀ n, X n ⊆ C n := fun n => (hX n).trans (hS n)
  refine ⟨X, hXC, hI, hG.mono (st_mono hX) le_rfl hd, fun hlt => hL ?_, hL⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  refine (hall b X hXC hlt).mono hN ?_
  push_cast
  linarith

end ExtremalDimensionExponent
end AutomorphyLifting.Q
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q
namespace ExtremalDimensionExponent
open LarsenPinkRootElements.LarsenPinkInequality₂

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type}
  [Field K] {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}

def matCo {F : Type} (g : Matrix ι ι F) : ι × ι → F := fun ij => g ij.1 ij.2
def coMat {F : Type} (w : ι × ι → F) : Matrix ι ι F := Matrix.of fun i j => w (i, j)

theorem matCo_coMat {F : Type} (w : ι × ι → F) : matCo (coMat w) = w := rfl
theorem coMat_matCo {F : Type} (g : Matrix ι ι F) : coMat (matCo g) = g := rfl

def seqLimitMatrix (π : (∀ j, k j) →+* K) (a : ∀ j, Matrix ι ι (k j)) : Matrix ι ι K :=
  Matrix.of fun i i' => π fun j => a j i i'

theorem seqLimitMatrix_mul (a b : ∀ j, Matrix ι ι (k j)) :
    seqLimitMatrix π (fun n => a n * b n) = seqLimitMatrix π a * seqLimitMatrix π b := by
  ext i j
  simp only [seqLimitMatrix, Matrix.of_apply, Matrix.mul_apply, ← map_mul, ← map_sum]
  congr 1
  funext n
  simp

theorem seqLimitMatrix_one : seqLimitMatrix π (fun _ => (1 : Matrix ι ι _)) = 1 := by
  ext i j
  by_cases e : i = j
  · subst e
    simp only [seqLimitMatrix, Matrix.of_apply, Matrix.one_apply_eq]
    exact map_one π
  · simp only [seqLimitMatrix, Matrix.of_apply, Matrix.one_apply_ne e]
    exact map_zero π

theorem lv_matCo_eq_matCo_limA (a : ∀ j, Matrix ι ι (k j)) : lv π (fun n => matCo (a n)) = matCo (seqLimitMatrix π a) := rfl

theorem lv_eq_matCo_limA_coMat (a : ∀ j, ι × ι → k j) : lv π a = matCo (seqLimitMatrix π fun n => coMat (a n)) := rfl

theorem det_seqLimitMatrix (a : ∀ j, Matrix ι ι (k j)) : (seqLimitMatrix π a).det = π fun n => (a n).det := by
  have e : seqLimitMatrix π a = π.mapMatrix (Matrix.of fun i i' => fun j => a j i i') := by
    ext i i'
    rfl
  rw [e, ← RingHom.map_det]
  congr 1
  funext n
  have e2 := RingHom.map_det (Pi.evalRingHom k n) (Matrix.of fun i i' => fun j => a j i i')
  exact e2.trans (congrArg Matrix.det (by ext i i'; rfl))

def leftPoly (M : Matrix ι ι K) : ι × ι → MvPolynomial (ι × ι) K :=
  fun ij => ∑ p, C (M ij.1 p) * X (p, ij.2)

theorem pmap_left (M : Matrix ι ι K) (s : ι × ι → K) :
    LarsenPinkRootElements.pmap (leftPoly M) s = matCo (M * coMat s) := by
  funext ij
  simp [LarsenPinkRootElements.pmap, leftPoly, matCo, coMat, Matrix.mul_apply]

def glCo {F : Type} [Field F] (g : GL ι F) : ι × ι → F := fun ij => g.val ij.1 ij.2

theorem glCo_inj {F : Type} [Field F] : Function.Injective (glCo : GL ι F → _) := by
  intro g h e
  refine Units.ext ?_
  ext i j
  exact congrFun e (i, j)

theorem coordS_eq {F : Type} [Field F] (S : Set (GL ι F)) : coordS S = glCo '' S := rfl

theorem ncard_coordS {F : Type} [Field F] (S : Set (GL ι F)) : (coordS S).ncard = S.ncard :=
  Set.ncard_image_of_injective _ glCo_inj

theorem coMat_glCo {F : Type} [Field F] (g : GL ι F) : coMat (glCo g) = g.val := rfl

theorem st_translate (h : LarsenPinkRootElements.IsUltraproduct U π) (b : ∀ j, GL ι (k j)) (S : ∀ j, Set (GL ι (k j))) :
    stGrp U π (fun n => (fun x => b n * x) '' S n) =
      LarsenPinkRootElements.pmap (leftPoly (seqLimitMatrix π fun n => (b n).val)) '' stGrp U π S := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨lv π fun n => matCo ((b n)⁻¹.val * coMat (a n)), ⟨_, ?_, rfl⟩, ?_⟩
    · filter_upwards [ha] with n hn
      obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hn
      refine ⟨x, hx, ?_⟩
      rw [← e]
      change glCo x = matCo ((b n)⁻¹.val * coMat (glCo (b n * x)))
      rw [coMat_glCo, Units.val_mul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mul]
      rfl
    · rw [pmap_left, lv_matCo_eq_matCo_limA, coMat_matCo, ← seqLimitMatrix_mul]
      have e : (fun n => (b n).val * ((b n)⁻¹.val * coMat (a n))) = fun n => coMat (a n) :=
        funext fun n => by
          rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
      rw [e]
      rfl
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨fun n => matCo ((b n).val * coMat (a n)), ?_, ?_⟩
    · filter_upwards [ha] with n hn
      obtain ⟨x, hx, e⟩ := hn
      rw [← e]
      exact ⟨b n * x, ⟨x, hx, rfl⟩, rfl⟩
    · rw [pmap_left, lv_eq_matCo_limA_coMat, lv_eq_matCo_limA_coMat]
      change _ = matCo (seqLimitMatrix π fun n => (b n).val * coMat (a n))
      rw [seqLimitMatrix_mul]
      rfl

theorem exists_translate (hG : LarsenPinkRootElements.Geo K) (h : LarsenPinkRootElements.IsUltraproduct U π) (G : ∀ j, Subgroup (GL ι (k j)))
    {X : ∀ n, Set (ι × ι → k n)} (hX : ∀ n, X n ⊆ coordsG G n) {a : ℕ} {N : ℕ → ℝ} {α : ℝ}
    (hI : LarsenPinkRootElements.Irr (st U π X)) (h1 : LarsenPinkRootElements.DimLt (st U π X) (a + 1)) (h2 : ¬ LarsenPinkRootElements.DimLt (st U π X) a)
    (h3 : ¬ UltrafilterExponentLe U N (fun n => (X n).ncard) α) :
    ∃ Y : ∀ n, Set (GL ι (k n)), (∀ n, Y n ⊆ G n) ∧ (∀ᶠ n in (U : Filter ℕ), (1 : GL ι (k n)) ∈ Y n) ∧
      LarsenPinkRootElements.Irr (stGrp U π Y) ∧ LarsenPinkRootElements.DimLt (stGrp U π Y) (a + 1) ∧ ¬ LarsenPinkRootElements.DimLt (stGrp U π Y) a ∧
      ¬ UltrafilterExponentLe U N (fun n => (coordS (Y n)).ncard) α := by
  set Z : ∀ n, Set (GL ι (k n)) := fun n => {g | g ∈ G n ∧ glCo g ∈ X n} with hZdef
  have hZ : ∀ n, coordS (Z n) = X n := by
    intro n
    ext w
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg.2
    · intro hw
      obtain ⟨g, hg, e⟩ := hX n hw
      refine ⟨g, ⟨hg, ?_⟩, e⟩
      change (fun g : GL ι (k n) => fun ij => g.val ij.1 ij.2) g ∈ X n
      rw [e]
      exact hw
  have hst : stGrp U π Z = st U π X := by
    unfold stGrp
    simp only [hZ]
  obtain ⟨_, a0, ha0, rfl⟩ := hI.1
  have hex : ∀ n, ∃ t : GL ι (k n), t ∈ G n ∧ (a0 n ∈ X n → t ∈ Z n) := by
    intro n
    by_cases hc : a0 n ∈ X n
    · rw [← hZ n] at hc
      obtain ⟨g, hg, _⟩ := hc
      exact ⟨g, hg.1, fun _ => hg⟩
    · exact ⟨1, one_mem _, fun x => (hc x).elim⟩
  choose t ht1 ht2 using hex
  set Y : ∀ n, Set (GL ι (k n)) := fun n => (fun x => (t n)⁻¹ * x) '' Z n with hYdef
  have hYZ : ∀ n, (fun x => t n * x) '' Y n = Z n := by
    intro n
    rw [hYdef]
    simp only [Set.image_image, mul_inv_cancel_left, Set.image_id']
  have e1 : stGrp U π Y = LarsenPinkRootElements.pmap (leftPoly (seqLimitMatrix π fun n => ((t n)⁻¹).val)) '' st U π X := by
    rw [← hst]
    exact st_translate h _ Z
  have e2 : st U π X = LarsenPinkRootElements.pmap (leftPoly (seqLimitMatrix π fun n => (t n).val)) '' stGrp U π Y := by
    rw [← hst, ← st_translate h t Y]
    simp only [hYZ]
  refine ⟨Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro n _ ⟨x, hx, rfl⟩
    exact mul_mem (inv_mem (ht1 n)) hx.1
  · filter_upwards [ha0] with n hn
    exact ⟨t n, ht2 n hn, inv_mul_cancel _⟩
  · rw [e1]
    exact (hG.image _).2 hI
  · rw [e1]
    exact (hG.image _).1 _ h1
  · intro hd
    apply h2
    rw [e2]
    exact (hG.image _).1 _ hd
  · intro hl
    apply h3
    have e3 : (fun n => (coordS (Y n)).ncard) = fun n => (X n).ncard := by
      funext n
      rw [ncard_coordS, Set.ncard_image_of_injective _ (mul_right_injective _), ← ncard_coordS,
        hZ]
    rwa [e3] at hl

end ExtremalDimensionExponent
end AutomorphyLifting.Q
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q
namespace ExtremalDimensionExponent
open LarsenPinkRootElements.LarsenPinkInequality₂

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type}
  [Field K] {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}

theorem one_mem_upGrp {Y : ∀ j, Set (GL ι (k j))} (hb : ∀ᶠ n in (U : Filter ℕ), (1 : GL ι (k n)) ∈ Y n) :
    (1 : GL ι K) ∈ upGrp U π Y := by
  refine ⟨fun n => glCo (1 : GL ι (k n)), hb.mono fun n hn => ⟨1, hn, rfl⟩, ?_⟩
  have := lv_matCo_eq_matCo_limA (π := π) (fun n => (1 : Matrix ι ι (k n)))
  rw [seqLimitMatrix_one] at this
  exact this.symm

theorem det_eq_one_of_mem_upGrp (h : LarsenPinkRootElements.IsUltraproduct U π) {G : ∀ j, Set (GL ι (k j))} (hd : ∀ j, ∀ g ∈ G j, g.val.det = 1)
    {g : GL ι K} (hg : g ∈ upGrp U π G) : g.val.det = 1 := by
  obtain ⟨a, ha, e⟩ := hg
  have e1 : g.val = seqLimitMatrix π fun n => coMat (a n) := by
    ext i j
    exact congrFun e (i, j)
  rw [e1, det_seqLimitMatrix, ← map_one π]
  refine (pi_eq h _ _).2 (ha.mono fun n hn => ?_)
  obtain ⟨x, hx, e2⟩ := hn
  have e3 : coMat (a n) = x.val := by
    rw [← e2]
    rfl
  rw [e3, hd n x hx]
  rfl

theorem upGrp_subset_of_forall_subset {S T : ∀ j, Set (GL ι (k j))} (hs : ∀ j, S j ⊆ T j) : upGrp U π S ⊆ upGrp U π T :=
  fun _ hx => st_mono (fun n => Set.image_mono (hs n)) hx

theorem subset_zClosure (S : Set (GL ι K)) : S ⊆ zClosure S := fun _ hs _ hP => hP _ hs

theorem zClosure_idem (S : Set (GL ι K)) : zClosure (zClosure S) = zClosure S :=
  Set.Subset.antisymm (fun _ hg P hP => hg P fun _ hs => hs P hP) (subset_zClosure _)

theorem irr_of_closure {S T : Set (GL ι K)} (h1 : S ⊆ T) (h2 : T ⊆ zClosure S)
    (hI : LarsenPinkRootElements.Irr (coordS S)) : LarsenPinkRootElements.Irr (coordS T) := by
  refine ⟨hI.1.mono (Set.image_mono h1), fun P Q hPQ => ?_⟩
  rcases hI.2 P Q (fun s hs => hPQ s (Set.image_mono h1 hs)) with hP | hP
  · left
    rintro _ ⟨g, hg, rfl⟩
    exact h2 hg P fun s hs => hP _ ⟨s, hs, rfl⟩
  · right
    rintro _ ⟨g, hg, rfl⟩
    exact h2 hg Q fun s hs => hP _ ⟨s, hs, rfl⟩

theorem eval_bindPoly {σ τ : Type} (f : τ → MvPolynomial σ K) (s : σ → K) (P : MvPolynomial τ K) :
    eval s (bind₁ f P) = eval (fun i => eval s (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem dim_of_closure {S T : Set (GL ι K)} {d : ℕ} (h2 : T ⊆ zClosure S)
    (hd : LarsenPinkRootElements.DimLt (coordS S) d) : LarsenPinkRootElements.DimLt (coordS T) d := by
  intro f
  obtain ⟨Q, hQ, e⟩ := hd f
  refine ⟨Q, hQ, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  rw [← eval_bindPoly]
  refine h2 hg (bind₁ f Q) fun s hs => ?_
  change eval _ (bind₁ f Q) = 0
  rw [eval_bindPoly]
  exact e _ ⟨s, hs, rfl⟩

end ExtremalDimensionExponent

theorem propExt_of (hX1 : PropX1) (hX2 : PropX2) (hX3 : PropX3) (hU1 : PropU1) (hCl : PropCl) :
    PropExt := by
  intro ι _ _ k _ K _ _ U π G hup
  have hG : LarsenPinkRootElements.Geo K := LarsenPinkRootElements.geoT K
  have h := hup.up
  have hN := hup.big
  have hfin : ∀ n, (coordsG G n).Finite := fun n => by
    have := hup.fin n
    exact (Set.toFinite (G n : Set (GL ι (k n)))).image _
  have hcard : ∀ n, ((coordsG G n).ncard : ℝ) = subgroupCardSeq G n := by
    intro n
    change (((coordS (G n : Set (GL ι (k n)))).ncard : ℕ) : ℝ) = (Nat.card (G n) : ℝ)
    rw [ExtremalDimensionExponent.ncard_coordS, ← Nat.card_coe_set_eq]
    rfl
  have hne : ∀ n, (coordsG G n).Nonempty := fun n => ⟨_, 1, one_mem (G n), rfl⟩
  obtain ⟨r, e, a, hr, he, ha, hall, hgap, hno⟩ := ExtremalDimensionExponent.exists_extremal hG h hN hfin hcard hne
  refine ⟨r, a, hr, ha, hall, fun t ht => ?_⟩
  have hm : 0 < min e r := lt_min he hr
  set s := min t (min e r / 3) with hs
  have s0 : 0 < s := lt_min ht (by positivity)
  have s3 : s ≤ min e r / 3 := min_le_right _ _
  have s4 := min_le_left e r
  have s5 := min_le_right e r
  have s1 : 2 * s < e := by linarith
  have s2 : 2 * s < r := by linarith
  obtain ⟨X, hX, hI, hd1, hd2, hL⟩ :=
    ExtremalDimensionExponent.pick_irr hG h hN hfin ha (by linarith : s < r) hall (hno s s0)
  obtain ⟨Y, hYG, hY1, hYI, hYd1, hYd2, hYL⟩ := ExtremalDimensionExponent.exists_translate hG h G hX hI hd1 hd2 hL
  obtain ⟨u1, u2, -, -, -⟩ := hU1 ι k K U π h
  have hx1 := hX1 ι k K U π G hup r e s a Y hr he s0 s1 s2 hall hgap hYG hYI hYd1 hYd2 hYL
  obtain ⟨Gs, hGs⟩ := u2 G
  have hsub : upGrp U π Y ⊆ upGrp U π fun j => (G j : Set (GL ι (k j))) := ExtremalDimensionExponent.upGrp_subset_of_forall_subset hYG
  have hcS : coordS (upGrp U π Y) = stGrp U π Y := u1 Y
  obtain ⟨Nn, hNn, hNr⟩ := hX2 ι K Gs (upGrp U π Y) a
    (fun g hg => ExtremalDimensionExponent.det_eq_one_of_mem_upGrp h hup.det (by rw [← hGs]; exact hg))
    (by rw [hGs]; exact hsub) (ExtremalDimensionExponent.one_mem_upGrp hY1) (by rw [hcS]; exact hYI)
    (by rw [hcS]; exact hYd1) (by rw [hcS]; exact hYd2)
    (fun g hg => hx1 g (by rw [← hGs]; exact hg))
  rw [hGs] at hNr
  obtain ⟨D, hD, hDe⟩ := hX3 ι k K U π G Nn hup (by rw [hNn]; exact ExtremalDimensionExponent.zClosure_idem _) hNr
  have hS1 : upGrp U π Y ⊆ upGrp U π fun j => (D j : Set (GL ι (k j))) := by
    rw [hDe]
    exact fun x hx => ⟨hsub hx, by rw [hNn]; exact ExtremalDimensionExponent.subset_zClosure _ hx⟩
  have hS2 : (upGrp U π fun j => (D j : Set (GL ι (k j)))) ⊆ zClosure (upGrp U π Y) := by
    rw [hDe, ← hNn]
    exact Set.inter_subset_right
  have hcD := u1 fun j => (D j : Set (GL ι (k j)))
  refine ⟨D, hD, ?_, ?_, ?_, ?_⟩
  · rw [← hcD]
    exact ExtremalDimensionExponent.irr_of_closure hS1 hS2 (by rw [hcS]; exact hYI)
  · rw [← hcD]
    exact ExtremalDimensionExponent.dim_of_closure hS2 (by rw [hcS]; exact hYd1)
  · rw [← hcD]
    intro hd
    apply hYd2
    rw [← hcS]
    exact hG.mono (Set.image_mono hS1) le_rfl hd
  · intro hl
    apply hYL
    have hl' := hl.mono hN (show r * a - t ≤ r * a - s by
      have : s ≤ t := min_le_left _ _
      linarith)
    have hst : stGrp U π Y ⊆ stGrp U π fun j => (D j : Set (GL ι (k j))) := by
      rw [← hcS, ← hcD]
      exact Set.image_mono hS1
    have ev := LarsenPinkRootElements.LarsenPinkInequality₂.ev_subset h hst
    exact hl'.of_le (ev.mono fun n hn => Set.ncard_le_ncard hn
      ((hfin n).subset (Set.image_mono (hD n).1)))

end AutomorphyLifting.Q

end
end
