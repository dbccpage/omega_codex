import Gln.GaussianModel.FiniteCovers.Converse.Tubes.Rectangles
import Gln.GaussianModel.FiniteCovers.Converse.Tubes.Defs
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Strips

noncomputable section
namespace FiniteCoverTheory.Converse.Tubes
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Crossings MeasureTheory Set Filter Topology
open GaussianFoundations.Rules (IsOpenProfile mass)
open scoped Pointwise

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Scene L Z} {v : L.Place} {a h h' d t : ℝ} {U U' : Set Z} {φ ψ : Z → ℝ}

structure IsPiece (U : Set Z) : Prop where
  isOpen : IsOpen U
  subset : U ⊆ Z.pos ⁻¹' Ioo 0 1

namespace IsPiece
variable (u : IsPiece U)
include u

theorem profile (p : 0 ≤ h) : IsOpenProfile (constIndicatorProfile h U) := Marks.isOpenProfile_constIndicatorProfile_Ioo p u.isOpen u.subset

theorem inter (o : IsOpen U') : IsPiece (U' ∩ U) := ⟨o.inter u.isOpen, inter_subset_right.trans u.subset⟩

theorem finite : volume U ≠ ⊤ := measure_ne_top_of_subset u.subset (by simp [Z.volume_preimage_pos measurableSet_Ioo])

theorem mass_le (p : 0 ≤ h) (o : IsOpen U') : mass (constIndicatorProfile h (U' ∩ U)) ≤ mass (constIndicatorProfile h U) := by
  rw [Marks.mass_constIndicatorProfile u.isOpen, Marks.mass_constIndicatorProfile (o.inter u.isOpen)]
  exact mul_le_mul_of_nonneg_right (measureReal_mono inter_subset_right u.finite) p

end IsPiece

theorem vanishes (l : S.c.IsLocal v (S.c.κ v)) (u : IsPiece U) (u' : IsPiece U') {E : Set Z} (o : IsOpen E)
    (mul : ∀ x ∈ U, ∀ y ∈ E, y ∈ S.c.stab v → x * y ∈ U') (p : 0 ≤ h) (q : 0 ≤ d) (le : h + d ≤ h') (n : 0 ≤ t) (big : .ofReal t < S.c.κ v E) :
    S.c.Vanishes (constIndicatorProfile h' U') (constIndicatorProfile h U) v (d * t) := by
  rw [← measure_sdiff_null (t := {1}) (by simpa using l.radon.null)] at big
  obtain ⟨K, sub, k, big⟩ := ((Measure.InnerRegularWRT.isCompact_isClosed (S.c.κ v)).trans (.of_pseudoMetrizableSpace _))
    (o.sdiff isClosed_singleton) _ big
  have k' := k.inter_right (S.c.κ v).isClosed_support
  have o' := u'.profile (show 0 ≤ h' by linarith)
  obtain ⟨f, approx, inner⟩ := exists_inner S.c.square (u.profile p)
  refine .of_approx approx (g := fun _ => constIndicatorProfile h' U') ⟨fun _ => o'.profile, o'.profile, by simp [Flow.dist₁]⟩ fun i => ?_
  have w := (inner i).2
  have mem {x} (m : x ∈ tsupport (f i)) : x ∈ U := Marks.mem_of_constIndicatorProfile_pos ((w.profile.nonneg x).trans_lt (w.lt x m))
  obtain ⟨A, W, -, oW, a, b, c⟩ := generalized_tube_lemma w.profile.compact k' (u'.isOpen.preimage continuous_mul)
    fun x m => mul _ (mem m.1) _ (sub m.2.1).1 ((l.support (sub m.2.1).2).1 m.2.2)
  obtain ⟨P, one, compact, inside, range⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k' (oW.sdiff (isClosed_singleton (x := 1)))
    fun y m => ⟨b m, (sub m.1).2⟩
  have inside : tsupport (fun y => d * P y) ⊆ W \ {1} := tsupport_mul_subset_right.trans inside
  have wP : Zeros.Within {1}ᶜ fun y => d * P y :=
    ⟨by fun_prop, HasCompactSupport.mul_left compact, fun y => mul_nonneg q (range y).1, fun y m => (inside m).2⟩
  refine (l.vanishes ⟨w.continuous, w.profile.compact, w.profile.nonneg, subset_univ _⟩ wP o' fun x m y m' => ?_).of_le ?_
  · have e : 1 ≤ Z.exp x := Real.one_le_exp (u.subset (mem m)).1.le
    refine (binomial S.c).below (w.profile.nonneg x) (div_nonneg (wP.nonneg y) (by linarith)) ?_
    rw [Marks.slab_apply_of_mem (show x * y ∈ U' from c (mk_mem_prod (a m) (inside m').1))]
    linarith [(w.lt x m).trans_le (Marks.constIndicatorProfile_le p x), div_le_self (wP.nonneg y) e, mul_le_of_le_one_right q (range y).2]
  have fin := (l.radon.finite k fun y m => (sub m).2).ne
  calc d * t ≤ ∫ y, K.indicator (fun _ => d) y ∂S.c.κ v := by
        rw [integral_indicator_const _ k.measurableSet, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((ENNReal.ofReal_lt_iff_lt_toReal n fin).1 big).le q
    _ ≤ _ := integral_mono_of_nonneg (.of_forall (indicator_nonneg fun _ _ => q))
      (Zeros.integrable_of_finite wP.continuous wP.compact (l.radon.finite wP.compact wP.sub))
      (Eventually.mono (S.c.κ v).support_mem_ae fun y m => by
        by_cases c : y ∈ K
        · simp [c, one ⟨c, m⟩]
        · simpa [c] using wP.nonneg y)

variable (S) in
def kernelReduction (v : L.Place) (a : ℝ) (φ : Z → ℝ) : (Loc v a).Sub Unit := redAt v a (S.c.kernel 1 φ)

theorem width_one : (S.c.factor 1).width = 1 := by simpa using S.c.width_factor Nat.one_pos

theorem mass_sup_le (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass φ ≤ 1 / 2) (m' : mass ψ ≤ 1 / 2) : mass (φ ⊔ ψ) ≤ (S.c.factor 1).width := by
  have := integral_mono (o.profile.integrable.sup o'.profile.integrable) (o.profile.integrable.add o'.profile.integrable)
    fun z => max_le_add_of_nonneg (o.nonneg z) (o'.nonneg z)
  rw [integral_add' o.profile.integrable o'.profile.integrable] at this
  rw [width_one]; unfold mass at *; linarith

theorem rk_kernel (o : IsOpenProfile φ) (m : mass φ ≤ 1 / 2) : rk (S.c.kernel 1 φ) = 1 - mass φ := by
  simpa [width_one, show mass φ ≤ 1 by linarith] using (S.c.factor 1).rk_K o.profile

variable (r : RegularPlace v) (p : 0 < a)
include r p

theorem kernelReduction_le_of_vanishes (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass φ ≤ 1 / 2) (m' : mass ψ ≤ 1 / 2) (h : S.c.Vanishes φ ψ v a) :
    kernelReduction S v a φ ≤ kernelReduction S v a ψ :=
  (redLE_of_excTo p ((vanishes_iff (S.c.factor 1) o'.profile o.profile (mass_sup_le o' o m' m)).1 h)).le r p

theorem kernelReduction_sup_eq_top (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (m : mass φ ≤ 1 / 2) (m' : mass ψ ≤ 1 / 2)
    (h : ∀ x y, 0 < ψ x → 0 < φ y → x⁻¹ * y ∉ S.c.stab v) : kernelReduction S v a φ ⊔ kernelReduction S v a ψ = ⊤ := by
  have e := crossTo_eq (S.c.factor 1) o'.profile o.profile (mass_sup_le o' o m' m) p.le v
  rw [crossTo, setIntegral_eq_zero_of_forall_eq_zero fun b l => crossTail_of_le o'.profile o.profile (crossTail_of_apart o' o h) l.1.le,
    width_one, SlidingFunctions.Curves.excTo_eq_locDist _ _ v p.le, r.locDist_eq p, dist_eq_rk] at e
  have s := rk_sup_add_inf (kernelReduction S v a φ) (kernelReduction S v a ψ)
  simp only [kernelReduction, Spec.rk_eq, rk_kernel o m, rk_kernel o' m'] at e s
  refine eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left ?_ p)
  rw [show rk (⊤ : (Loc v a).Sub Unit) = 1 by simp, kernelReduction, kernelReduction]; nlinarith

theorem sum_jetCorank_le {J : Leaf S.gauss} (per : ∀ z ∈ S.c.stab v, z ∈ S.gauss.H → ∃ s, z = J.j s) {T : ℕ → Set Z} (t : ∀ i, J.IsTube (T i))
    (dis : Pairwise fun i k => Disjoint (T i) (T k)) (u : IsPiece U) (even : U ⊆ S.gauss.H) (q : 0 ≤ h) (m : mass (constIndicatorProfile h U) ≤ 1 / 2) (X n) :
    ∑ i ∈ .range n, FiniteCoverTheory.cork (X ⊔ kernelReduction S v a (constIndicatorProfile h (T i ∩ U))) ≤ FiniteCoverTheory.cork X := by
  refine le_trans (b := FiniteCoverTheory.cork (X ⊔ kernelReduction S v a (constIndicatorProfile h ((⋃ i < n, T i) ∩ U)))) ?_ (jetCorank_anti le_sup_left)
  induction n with
  | zero => simpa using FiniteCoverTheory.jetCorank_nonneg _
  | succ n ih =>
    have o (n) : IsOpen (⋃ i < n, T i) := isOpen_biUnion fun i _ => (t i).isOpen
    have anti {A} (c : IsOpen A) (s : A ⊆ ⋃ i < n + 1, T i) : X ⊔ kernelReduction S v a (constIndicatorProfile h ((⋃ i < n + 1, T i) ∩ U)) ≤ X ⊔ kernelReduction S v a (constIndicatorProfile h (A ∩ U)) :=
      sup_le_sup_left ((redAt v a).mono ((S.c.factor 1).K_anti ((u.inter c).profile q).profile ((u.inter (o _)).profile q).profile
        (indicator_le_indicator_of_subset (inter_subset_inter_left _ s) fun _ => q))) X
    have top := kernelReduction_sup_eq_top (S := S) r p ((u.inter (t n).isOpen).profile q) ((u.inter (o n)).profile q) ((u.mass_le q (t n).isOpen).trans m)
      ((u.mass_le q (o n)).trans m) fun x y b c k => by
        have b := Marks.mem_of_constIndicatorProfile_pos b
        have c := Marks.mem_of_constIndicatorProfile_pos c
        obtain ⟨s, e⟩ := per _ k (mul_mem (inv_mem (even b.2)) (even c.2))
        obtain ⟨i, l, b⟩ := mem_iUnion₂.1 b.1
        exact disjoint_left.1 (dis l.ne) (by simpa [← e] using (t i).mul s b) c.1
    have e := corank_inf_add_sup (X ⊔ kernelReduction S v a (constIndicatorProfile h (T n ∩ U))) (X ⊔ kernelReduction S v a (constIndicatorProfile h ((⋃ i < n, T i) ∩ U)))
    rw [sup_sup_sup_comm, top, sup_top_eq, jetCorank_top] at e
    rw [Finset.sum_range_succ]
    linarith [jetCorank_anti (le_inf (anti (t n).isOpen (subset_iUnion₂ (s := fun i _ => T i) n n.lt_succ_self))
      (anti (o n) (iUnion₂_mono' fun i l => ⟨i, by lia, le_rfl⟩)))]

end FiniteCoverTheory.Converse.Tubes
