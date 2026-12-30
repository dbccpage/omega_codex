import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.SinglePoleFunctions
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic

noncomputable section

namespace PadicSections.G.FunctionFieldLanglands

open PadicSections.B PadicSections.V PadicSections.K PadicSections.G.ReductionWithoutDefect IsLocalRing

variable {E L Fb : Type} [Field E] [Field L] [Algebra E L] {O : ValuationSubring E} [Field Fb]
  [Algebra (ResidueField O) Fb]

theorem valuation_inv_smul_lt_one (G : GoodRed E O L Fb) {c : E} (hc : c ∉ O) {f : L} (hf : f ∈ G.A) :
    G.A.valuation (c⁻¹ • f) < 1 := by
  have h1 : 1 < G.A.valuation (algebraMap E L c) := by
    rw [← not_le, G.A.valuation_le_one_iff, G.int_iff]; exact hc
  rw [Algebra.smul_def, map_mul, map_inv₀, map_inv₀]
  exact (mul_le_of_le_one_right' ((G.A.valuation_le_one_iff _).2 hf)).trans_lt (inv_lt_one_of_one_lt₀ h1)

theorem mem_of_mem_span_of_linearIndependent_reduction (G : GoodRed E O L Fb) (Λ : Subring L) (hO : ∀ c ∈ O, algebraMap E L c ∈ Λ)
    {r : ℕ} (b : Fin r → L) (hb : ∀ i, b i ∈ Λ) (hA : ∀ i, b i ∈ G.A)
    (hI : LinearIndependent (ResidueField O) (fun i => G.red (b i))) {f : L}
    (hf : f ∈ Submodule.span E (Set.range b)) (hfA : f ∈ G.A) : f ∈ Λ := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hf
  refine Λ.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  refine mul_mem (hO _ ?_) (hb i)
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => O.valuation (c i)) ⟨i, Finset.mem_univ i⟩
  by_contra hi
  have hcj : c j ∉ O := fun h => hi ((O.valuation_le_one_iff _).1
    ((hj i (Finset.mem_univ i)).trans ((O.valuation_le_one_iff _).2 h)))
  have hj0 : c j ≠ 0 := fun h => hcj (h ▸ zero_mem _)
  have hq : ∀ i, (c j)⁻¹ * c i ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hj i (Finset.mem_univ i)) zero_le
  have hs := valuation_inv_smul_lt_one G hcj hfA
  let a : G.A := ∑ i, ⟨algebraMap E L ((c j)⁻¹ * c i), (G.int_iff _).2 (hq i)⟩ * ⟨b i, hA i⟩
  have ha : (a : L) = (c j)⁻¹ • ∑ i, c i • b i := by
    simp only [a, Finset.smul_sum, smul_smul]
    simp [Algebra.smul_def]
  rw [← ha, ← G.res_eq_zero] at hs
  have h0 := Fintype.linearIndependent_iff.1 hI (fun i => residue O ⟨_, hq i⟩) (by
    rw [← hs, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, G.res_const _ (hq i), Algebra.smul_def, Defs_red_mem G (hA i)]) j
  have e : (⟨_, hq j⟩ : O) = 1 := Subtype.ext (inv_mul_cancel₀ hj0)
  simp only [e, map_one] at h0
  exact one_ne_zero h0

def HasSinglePoleKeptByReduction (G : GoodRed E O L Fb) (Λ : Subring L) (P : HPlace E L)
    (W : HPlace (ResidueField O) Fb) (a : ℕ) : Prop :=
  ∃ y ∈ Λ, y ∈ G.A ∧ y ∈ LSp (Finsupp.single P (a : ℤ)) ∧
    ∀ t, IsUnif W t → W.1.valuation (G.red y) = W.1.valuation t ^ (-(a : ℤ))

theorem hasSinglePoleKeptByReduction_of_le {G : GoodRed E O L Fb} {Λ : Subring L} {P : HPlace E L}
    {W : HPlace (ResidueField O) Fb} {N : ℕ} (hN : 0 < N)
    (h : ∀ a, N ≤ a → a < 2 * N → HasSinglePoleKeptByReduction G Λ P W a) (a : ℕ) (ha : N ≤ a) :
    HasSinglePoleKeptByReduction G Λ P W a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
  by_cases h2 : a < 2 * N
  · exact h a ha h2
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, y1, y2, y3, y4⟩ := h N le_rfl (by omega)
  obtain ⟨z, z1, z2, z3, z4⟩ := ih b (by omega) (by omega)
  refine ⟨z * y, mul_mem z1 y1, mul_mem z2 y2, ?_, fun t ht => ?_⟩
  · rw [Nat.cast_add, Finsupp.single_add]
    exact mem_riemannRochSpace_iff_inL₃.2 (CPMove_mul_mem (mem_riemannRochSpace_iff_inL₃.1 z3) (mem_riemannRochSpace_iff_inL₃.1 y3))
  · rw [red_mul G z2 y2, map_mul, y4 t ht, z4 t ht, ← zpow_add₀ (unif_ne W ht)]
    congr 1; push_cast; ring

theorem exists_mem_riemannRochSpace_of_regular₂ {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunField k F)
    (S : Set (HPlace k F)) {f : F} (hf : ∀ V ∉ S, f ∈ V.1) :
    ∃ n : ℕ, ∀ D : HDiv k F, (∀ V, 0 ≤ D V) → (∀ V ∈ S, (n : ℤ) ≤ D V) → f ∈ LSp D := by
  by_cases h0 : f = 0
  · exact ⟨0, fun _ _ _ => h0 ▸ zero_mem _⟩
  obtain ⟨Df, hDf⟩ := (exists_isUnif_and_exists_isDivOf₂ hF).2 f h0
  refine ⟨Df.support.sup fun V => (Df V).natAbs, fun D h1 h2 =>
    mem_riemannRochSpace_iff_inL₃.2 (inL_of_isDivOf₂ hDf fun V => ?_)⟩
  have := h1 V
  by_cases hV : V ∈ S
  · have := h2 V hV
    by_cases hs : V ∈ Df.support
    · have := Finset.le_sup (f := fun V => (Df V).natAbs) hs
      omega
    · rw [Finsupp.notMem_support_iff.1 hs]; omega
  · obtain ⟨t, ht⟩ := (exists_isUnif_and_exists_isDivOf₂ hF).1 V
    have := nonneg_of_isDivOf_of_mem hDf ht (hf V hV)
    omega

theorem mem_subring_of_mem_riemannRochSpace_add_single [IsAlgClosed E] (hC : ClosedRk1G E O) (G : GoodRed E O L Fb) (hND : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (hdeg : ∀ V : HPlace E L, V.deg = 1) (Λ : Subring L)
    (hO : ∀ c ∈ O, algebraMap E L c ∈ Λ) (D : HDiv E L) (hD0 : ∀ V, 0 ≤ D V) (P : HPlace E L)
    (W : HPlace (ResidueField O) Fb) (hW : G.redDiv2 h D W = D P) (hg : 2 * G.genus ≤ D P)
    (a : ℕ) (ha : (a : ℤ) = D P + 1) (hy : HasSinglePoleKeptByReduction G Λ P W a)
    (hD : ∀ f ∈ LSp D, f ∈ G.A → f ∈ Λ) :
    ∀ f ∈ LSp (D + Finsupp.single P 1), f ∈ G.A → f ∈ Λ := by
  classical
  have : IsAlgClosed (ResidueField O) := hC.2.2.2.1
  intro f hf hfA
  obtain ⟨y, y1, y2, y3, y4⟩ := hy
  have hL := (F0_holds.2.2.2.1 E O L Fb hC inferInstance G hND h D fun P _ => hdeg P).1
  have hno : G.red y ∉ LSp (G.redDiv2 h D) := fun hm => by
    obtain ⟨t, ht⟩ := (exists_isUnif_and_exists_isDivOf₂ G.isFunField_reduction).1 W
    have := mem_riemannRochSpace_iff_inL₃.1 hm W t ht
    rw [y4 t ht, hW, zpow_le_zpow_iff_of_ne_zero_of_lt_one₂ (unif_ne W ht) ht.1] at this
    omega
  have hyD : y ∈ LSp (D + Finsupp.single P 1) := riemannRochSpace_mono₆ (fun V => by
    have := hD0 V
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with e
    · subst e; omega
    · omega) y3
  have := divisor_apply_le_deg_of_nonneg G.fun_F hD0 P
  obtain ⟨c, hc⟩ := exists_sub_smul_mem_riemannRochSpace G.fun_F G.genus_F D (by omega) P hyD (fun hm => hno (hL y hm y2)) hf
  have hcO : c ∈ O := by
    by_contra hn
    have hc0 : c ≠ 0 := fun e => hn (e ▸ zero_mem _)
    have hs := valuation_inv_smul_lt_one G hn hfA
    have hsA := (G.A.valuation_le_one_iff _).1 hs.le
    have hm : y - c⁻¹ • f ∈ LSp D := by
      have := (LSp D).smul_mem (-c⁻¹) hc
      rwa [neg_smul, smul_sub, smul_smul, inv_mul_cancel₀ hc0, one_smul, neg_sub] at this
    have h2 := hL _ hm (sub_mem y2 hsA)
    have e : G.red (y - c⁻¹ • f) = G.red y := by
      rw [Defs_red_mem G (sub_mem y2 hsA), Defs_red_mem G y2, ← sub_zero (G.res ⟨y, y2⟩),
        ← (G.res_eq_zero ⟨_, hsA⟩).2 hs, ← map_sub]
      rfl
    exact hno (e ▸ h2)
  rw [Algebra.smul_def] at hc
  have := add_mem (hD _ hc (sub_mem hfA (mul_mem ((G.int_iff c).2 hcO) y2))) (mul_mem (hO c hcO) y1)
  rwa [sub_add_cancel] at this

def ReducedDivisorOfFinset₂ (S : Finset (HPlace E L)) : HDiv E L := ∑ P ∈ S, Finsupp.single P 1

open Classical in
theorem reducedDivisorOfFinset₂_apply (S : Finset (HPlace E L)) (V : HPlace E L) :
    ReducedDivisorOfFinset₂ S V = if V ∈ S then 1 else 0 := by
  simp [ReducedDivisorOfFinset₂, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem mem_of_regular_of_riemannRochSpace [IsAlgClosed E] (hC : ClosedRk1G E O) (G : GoodRed E O L Fb) (hND : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (hdeg : ∀ V : HPlace E L, V.deg = 1) (Λ : Subring L)
    (hO : ∀ c ∈ O, algebraMap E L c ∈ Λ) (S : Finset (HPlace E L))
    (hinj : Set.InjOn (fun V => G.redPt2 h V (hdeg V)) S) (N : ℕ) (hN : 0 < N) (hg : 2 * G.genus ≤ N)
    (hy : ∀ P ∈ S, ∀ a, N ≤ a → a < 2 * N → HasSinglePoleKeptByReduction G Λ P (G.redPt2 h P (hdeg P)) a)
    (hD : ∀ f ∈ LSp (N • ReducedDivisorOfFinset₂ S), f ∈ G.A → f ∈ Λ) {f : L} (hf : ∀ V ∉ S, f ∈ V.1)
    (hfA : f ∈ G.A) : f ∈ Λ := by
  classical
  let Q : HDiv E L → Prop := fun D => (∀ V ∉ S, D V = 0) ∧ (∀ V ∈ S, (N : ℤ) ≤ D V) ∧
    ∀ f ∈ LSp D, f ∈ G.A → f ∈ Λ
  have h1 : ∀ D, Q D → ∀ P ∈ S, Q (D + Finsupp.single P 1) := by
    rintro D ⟨q1, q2, q3⟩ P hP
    have := q2 P hP
    refine ⟨fun V hV => ?_, fun V hV => ?_, mem_subring_of_mem_riemannRochSpace_add_single hC G hND h hdeg Λ hO D (fun V => ?_) P
      (G.redPt2 h P (hdeg P)) ?_ (by omega) (D P + 1).toNat (by omega)
      (hasSinglePoleKeptByReduction_of_le hN (hy P hP) _ (by omega)) q3⟩
    · rw [Finsupp.add_apply, q1 V hV, Finsupp.single_eq_of_ne (fun e : V = P => hV (e ▸ hP)), add_zero]
    · have := q2 V hV
      simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
    · by_cases hV : V ∈ S
      · have := q2 V hV; omega
      · exact (q1 V hV).ge
    · rw [redDiv2_eq G h hdeg]
      exact Finsupp.mapDomain_apply' (S : Set _) D (fun V hV => by
        by_contra hn; exact Finsupp.mem_support_iff.1 hV (q1 V hn)) hinj hP
  have h2 : ∀ D, Q D → ∀ s ⊆ S, Q (D + ReducedDivisorOfFinset₂ s) := by
    intro D hQ s
    induction s using Finset.induction_on with
    | empty => intro _; simpa only [ReducedDivisorOfFinset₂, Finset.sum_empty, add_zero] using hQ
    | insert P s hP ih =>
      intro hs
      rw [ReducedDivisorOfFinset₂, Finset.sum_insert hP, add_comm (Finsupp.single P 1), ← add_assoc]
      exact h1 _ (ih fun V hV => hs (Finset.mem_insert_of_mem hV)) P (hs (Finset.mem_insert_self _ _))
  have h3 : ∀ n : ℕ, Q ((N + n) • ReducedDivisorOfFinset₂ S) := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun V hV => by simp [reducedDivisorOfFinset₂_apply, hV], fun V hV => by simp [reducedDivisorOfFinset₂_apply, hV], hD⟩
    | succ n ih => rw [← add_assoc, succ_nsmul]; exact h2 _ ih S subset_rfl
  obtain ⟨n, hn⟩ := exists_mem_riemannRochSpace_of_regular₂ G.fun_F (S : Set _) hf
  refine (h3 n).2.2 f (hn _ (fun V => ?_) fun V hV => ?_) hfA
  · simp only [Finsupp.smul_apply, reducedDivisorOfFinset₂_apply, nsmul_eq_mul]; split_ifs <;> omega
  · simp only [Finsupp.smul_apply, reducedDivisorOfFinset₂_apply, nsmul_eq_mul, if_pos (Finset.mem_coe.1 hV)]
    omega

end PadicSections.G.FunctionFieldLanglands
