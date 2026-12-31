import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootDualNorms.LongestWord
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PowerOfP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part09

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.SO.U ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {V : Subgroup Y.Q} {k : ℕ} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
theorem log_pow_mul_conj {t : MulAut Y.Q} (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (o : IsOpen (V : Set Y.Q)) (n : ℕ) (q : Y.Q) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom V l) : lg (t ^ n * conj q) l = (n : ℂ_[p]) • lg t l := by
  obtain ⟨N₀, le, cr⟩ := exists_cr_le_of_isOpen o
  have nN := normal_of_Cr cr
  obtain ⟨b, hb⟩ := (eventually_pow_prime_pow_apply_mul_inv_mem sm cr).exists
  obtain ⟨e, he⟩ := Y.pro ⟨N₀, cr.1⟩
  have tr : ∀ (j : ℕ) y, ((t ^ p ^ b) ^ j) y * y⁻¹ ∈ N₀ := fun j => by
    induction j with
    | zero => intro y; simp
    | succ j ih =>
      intro y
      have := mul_mem (ih ((t ^ p ^ b) y)) (hb y)
      rw [pow_succ, MulAut.mul_apply]
      simpa [mul_assoc] using this
  have tr' : ∀ y, y⁻¹ * ((t ^ n) ^ p ^ b) y ∈ N₀ := fun y => by
    have a := tr n y
    rw [← pow_mul, mul_comm, pow_mul] at a
    simpa [mul_assoc] using nN.conj_mem _ a y⁻¹
  have eu : t ^ n * conj q = conj ((t ^ n) q) * t ^ n := MulEquiv.ext fun y => by simp [MulAut.mul_apply, MulAut.conj_apply]
  obtain ⟨r₀, e1, -⟩ := exists_conj_mul_pow_eq_conj_mul N₀ (t ^ n) ((t ^ n) q) (p ^ b)
  have ev : ∀ i ≥ b + e, ∃ r ∈ N₀, (t ^ n * conj q) ^ p ^ i = conj r * (t ^ n) ^ p ^ i := fun i hi => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨r, e2, e3⟩ := exists_conj_mul_pow_eq_conj_mul N₀ ((t ^ n) ^ p ^ b) r₀ (p ^ (e + c))
    refine ⟨r, (QuotientGroup.eq_one_iff r).1 ((e3 tr').trans ?_), ?_⟩
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul, ← he]
      exact pow_mem (N₀.pow_index_mem r₀) _
    · rw [add_assoc, pow_add, pow_mul, pow_mul, eu, e1, e2]
  funext y
  obtain ⟨_, d⟩ := tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero sm cr 2
  have v := (d l (VirtuallySolubleAction.logarithmCondition_mono (VirtuallySolubleAction.matrixLog_ho h) le le_rfl)).2.1 n y
  refine Tendsto.limUnder_eq (v.congr' ?_)
  filter_upwards [eventually_ge_atTop (b + e)] with i hi
  obtain ⟨r, m, e2⟩ := ev i hi
  rw [e2, MulAut.mul_apply]
  exact congrArg (fun a => ((p : ℂ_[p]) ^ i)⁻¹ * (a - l y)) (congrFun (form_comp_conj h (le m)) _).symm
theorem cast_comp_foldr_comp_sub (u : D → MulAut Y.Q) (w : List D) (f : Y.Q → ℤ_[p]) : zC p ∘ w.foldr (fun t f => f ∘ u t - f) f = w.foldr (fun t f => f ∘ u t - f) (zC p ∘ f) := by
  induction w with
  | nil => rfl
  | cons t w q =>
    rw [List.foldr_cons, List.foldr_cons, ← q]
    funext y
    simp
section
variable (hI : IsIntersectionPairingFamily I) (o : IsOpen (V : Set Y.Q))
include hI o
theorem l2_ad {a b : Y.Q} (ha : a ∈ V) (hb : b ∈ V) : I V (a * b) = I V a + I V b := funext fun x => by
  by_cases m : x ∈ V
  · rw [(hI V o).2.1, (u_ho hI o m).2.2 _ ha _ hb, Pi.add_apply, (hI V o).2.1 a, (hI V o).2.1 b, neg_add]
  · rw [(hI V o).2.1, u_off hI o m, Pi.add_apply, (hI V o).2.1 a, u_off hI o m, (hI V o).2.1 b, u_off hI o m]; simp
theorem pairing_inv_left {a : Y.Q} (ha : a ∈ V) : I V a⁻¹ = -I V a := by
  have := l2_ad hI o ha (inv_mem ha)
  have z : I V 1 = 0 := by simpa using l2_ad hI o V.one_mem V.one_mem
  rw [mul_inv_cancel, z] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm
theorem pairing_pow_left {a : Y.Q} (ha : a ∈ V) (M : ℕ) : I V (a ^ M) = (M : ℤ_[p]) • I V a := by
  induction M with
  | zero => simpa using l2_ad hI o V.one_mem V.one_mem
  | succ M q => rw [pow_succ, l2_ad hI o (pow_mem ha M) ha, q, Nat.cast_succ, add_smul, one_smul]
theorem foldr_comp_sub_pairing_eq_pairing (u : D → MulAut Y.Q) (hu : ∀ t, HasMultiplier₂ (u t) 1 ∧ IsOpenInvariant (u t) V) (w : List D) {y : Y.Q} (m : y ∈ V) :
    w.foldr (fun t y => (u t)⁻¹ y * y⁻¹) y ∈ V ∧ w.foldr (fun t f => f ∘ u t - f) (I V y) = I V (w.foldr (fun t y => (u t)⁻¹ y * y⁻¹) y) := by
  induction w with
  | nil => exact ⟨m, rfl⟩
  | cons t w q =>
    rw [List.foldr_cons, List.foldr_cons, q.2]
    generalize w.foldr (fun t y => (u t)⁻¹ y * y⁻¹) y = z at q
    have mz : (u t)⁻¹ z ∈ V := ((hu t).2.2 _).1 (by simpa using q.1)
    refine ⟨mul_mem mz (inv_mem q.1), ?_⟩
    rw [l2_ad hI o mz (inv_mem q.1), pairing_inv_left hI o q.1, ← sub_eq_add_neg]
    congr 1
    funext x
    have := (hI V o).2.2.1 _ _ (hu t).1 (hu t).2 ((u t)⁻¹ z) x
    simpa using this
end
theorem exists_corestriction_foldr_comp_sub_pairing (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (mx : Mx D k) (rz : LogWordsPairRootsToZero D k) (hI : IsIntersectionPairingFamily I) {O : Subgroup Y.Q} (oO : IsOpen (O : Set Y.Q)) (oV : IsOpen (V : Set Y.Q)) (le : V ≤ O) (u : D → MulAut Y.Q) (n : D → ℕ)
    (hO : ∀ t, HasMultiplier₂ (u t) 1 ∧ IsOpenInvariant (u t) O ∧ ∃ N, IsUnipotentLogarithm O (u t) N ∧ ∀ l, IsZeroExtendedHom O l → N l = (n t : ℂ_[p]) • lg t.1 l) (hV : ∀ t, HasMultiplier₂ (u t) 1 ∧ IsOpenInvariant (u t) V ∧ ∃ N, IsUnipotentLogarithm V (u t) N ∧ ∀ l, IsZeroExtendedHom V l → N l = (n t : ℂ_[p]) • lg t.1 l)
    (w : List D) (len : w.length = k) {y₀ y' y₁ : Y.Q} {M : ℕ} (M0 : M ≠ 0) (m0 : y₀ ∈ O) (m' : y' ∈ V) (rd : IsRootDifference D V y₁) (b1 : y' ^ M * y₁⁻¹ ∈ SaturatedLogarithmImage D V) (b2 : y' * y₀⁻¹ ∈ SaturatedLogarithmImage D O) :
    ∃ l', C.IsNormOfForm O V (w.foldr (fun t f => f ∘ u t - f) (I O y₀)) l' ∧ ∀ h ∈ SaturatedRootWordKernelSum D k V, l' h = 0 := by
  obtain ⟨dV, eV⟩ := foldr_comp_sub_pairing_eq_pairing hI oV u (fun t => ⟨(hV t).1, (hV t).2.1⟩) w m'
  obtain ⟨-, eO⟩ := foldr_comp_sub_pairing_eq_pairing hI oO u (fun t => ⟨(hO t).1, (hO t).2.1⟩) w (le m')
  have sp : ∀ {W : Subgroup Y.Q} (oW : IsOpen (W : Set Y.Q)) {a b : Y.Q}, a * b⁻¹ ∈ SaturatedLogarithmImage D W → b ∈ W → w.foldr (lg ·.1) (zC p ∘ I W a) = w.foldr (lg ·.1) (zC p ∘ I W b) := fun {W} oW {a b} h mb => by
    have s : zC p ∘ I W a = zC p ∘ I W (a * b⁻¹) + (1 : ℂ_[p]) • (zC p ∘ I W b) := by
      have := l2_ad hI oW (mem_saturatedLogarithmImage_iff.1 h).1 mb
      rw [inv_mul_cancel_right] at this
      rw [one_smul, this]
      funext x
      simp
    rw [s, word_lg_add_smul hD oW (isForm_padicComplex_comp (u_ho hI oW (mem_saturatedLogarithmImage_iff.1 h).1)) (isForm_padicComplex_comp (u_ho hI oW mb)), rk_b0 hD oW hI mx h len, zero_add, one_smul]
  have e0 : w.foldr (fun t f => f ∘ u t - f) (I O y₀) = w.foldr (fun t f => f ∘ u t - f) (I O y') := by
    have : zC p ∘ w.foldr (fun t f => f ∘ u t - f) (I O y₀) = zC p ∘ w.foldr (fun t f => f ∘ u t - f) (I O y') := by
      rw [cast_comp_foldr_comp_sub, cast_comp_foldr_comp_sub, l2_st hD oO (fun w h l a => logWord_eq_zero_of_lt_length hD oO mx a h) u n (fun t => (hO t).2.2) w len (isForm_padicComplex_comp (u_ho hI oO m0)),
        l2_st hD oO (fun w h l a => logWord_eq_zero_of_lt_length hD oO mx a h) u n (fun t => (hO t).2.2) w len (isForm_padicComplex_comp (u_ho hI oO (le m'))), sp oO b2 m0]
    exact funext fun x => zC_injective (congrFun this x)
  refine ⟨w.foldr (fun t f => f ∘ u t - f) (I V y'), by rw [e0, eO, eV]; exact (hI O oO).2.2.2.1 V le oV _ dV, ?_⟩
  have my₁ : y₁ ∈ V := by
    obtain ⟨_, _, _, c, i, j, _, _, _, rfl⟩ := rd
    exact mul_mem (c i).2 (inv_mem (c j).2)
  have eF := l2_st hD oV (fun w h l a => logWord_eq_zero_of_lt_length hD oV mx a h) u n (fun t => (hV t).2.2) w len (isForm_padicComplex_comp (u_ho hI oV m'))
  rw [← cast_comp_foldr_comp_sub] at eF
  generalize w.foldr (fun t f => f ∘ u t - f) (I V y') = l' at eF
  have fa : zC p ∘ l' ∈ LongestWordImages D k V := eF ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, _, len, isForm_padicComplex_comp (u_ho hI oV m'), rfl⟩)
  have rd0 : ∀ z, IsRootDifference D V z → (zC p ∘ l') z = 0 := fun z rz' => by
    obtain ⟨μ, e⟩ := exists_monoidHom_eq_form (u_ho hI oV my₁)
    have a := rz V oV w (zC p ∘ I V y₁) y₁ z len rd rz' ⟨isForm_padicComplex_comp (u_ho hI oV my₁), μ, (isPairingDual_iff hI oV my₁ μ).2 ⟨1, fun z => by simp [← e z]⟩, fun z => congrArg (zC p) (e z)⟩
    rw [← sp oV b1 my₁, pairing_pow_left hI oV m' M, show zC p ∘ ((M : ℤ_[p]) • I V y') = (M : ℂ_[p]) • (zC p ∘ I V y') from funext fun x => by simp, word_lg_smul hD oV (isForm_padicComplex_comp (u_ho hI oV m')), Pi.smul_apply] at a
    have a' := (smul_eq_zero.1 a).resolve_left (Nat.cast_ne_zero.2 M0)
    rw [eF, Pi.smul_apply, a', smul_zero]
  have hoF := (form_and_eq_zero_of_mem_longestWordImages hD oV mx fa).1
  intro h mh
  have := Subgroup.closure_induction (p := fun h _ => h ∈ V ∧ (zC p ∘ l') h = 0) (fun x a => ⟨a.1, a.2 _ fa rd0⟩) ⟨V.one_mem, form_apply_one_eq_zero hoF⟩
    (fun a b _ _ x y => ⟨mul_mem x.1 y.1, by rw [hoF.2.2 _ x.1 _ y.1, x.2, y.2, add_zero]⟩) (fun a _ x => ⟨inv_mem x.1, by rw [form_apply_inv hoF x.1, x.2, neg_zero]⟩) mh
  exact zC_injective (this.2.trans (map_zero _).symm)
end ProPGrothendieck.SO.A
