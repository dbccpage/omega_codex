import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.NoDefect
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.SinglePoleFunctions
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.RankOne
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.RootsAndDivisors
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.LiftingForms.ReductionOfPlacesSurjective
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.TorsionReduction.LoweringAtManyPlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise.Torsion
open PadicSections.B PadicSections.V PadicSections.K PadicSections.Z IsLocalRing Module

section valuation
variable {F : Type} [Field F] (A : ValuationSubring F) {n : ℕ}

theorem valuation_binomial_le {a : F} (ha : A.valuation a ≤ 1) (n : ℕ) :
    A.valuation ((1 + a) ^ n - 1 - n * a) ≤ A.valuation a ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (1 + a) ^ (n + 1) - 1 - (n + 1 : ℕ) * a =
      ((1 + a) ^ n - 1 - n * a) * (1 + a) + a ^ 2 * n by push_cast; ring]
    refine A.valuation.map_add_le ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_right' (A.valuation.map_add_le (by simp) ha)).trans ih
    · exact (mul_le_of_le_one_right' ((A.valuation_le_one_iff _).2 (natCast_mem A n))).trans
        (map_pow _ _ _).le

theorem valuation_newton_le (hn : A.valuation n = 1) {e : F} (he : A.valuation e ≤ 1) :
    A.valuation ((1 - e / n) ^ n * (1 + e) - 1) ≤ A.valuation e ^ 2 := by
  have h0 : (n : F) ≠ 0 := fun h => by simp [h] at hn
  have hv : A.valuation (-(e / n)) = A.valuation e := by simp [hn]
  have h := valuation_binomial_le A (hv.trans_le he) n
  rw [hv, mul_neg, mul_div_cancel₀ _ h0, ← sub_eq_add_neg] at h
  rw [show (1 - e / n) ^ n * (1 + e) - 1 = ((1 - e / n) ^ n - 1 - -e) * (1 + e) - e ^ 2 by ring]
  refine A.valuation.map_sub_le ?_ (map_pow _ _ _).le
  rw [map_mul]
  exact (mul_le_of_le_one_right' (A.valuation.map_add_le (by simp) he)).trans h

theorem valuation_root_lt (hn : A.valuation n = 1) {t f : F} (ht : A.valuation (t - 1) < 1)
    (hf : A.valuation (t ^ n - f) < A.valuation (f - 1)) :
    A.valuation (n * (t - 1) - (f - 1)) < A.valuation (f - 1) := by
  have h0 : A.valuation (t - 1) ≠ 0 := fun h => by
    rw [sub_eq_zero.1 (A.valuation.zero_iff.1 h), one_pow, Valuation.map_sub_swap] at hf
    exact hf.false
  have h : A.valuation (t ^ n - 1 - n * (t - 1)) < A.valuation (n * (t - 1)) := by
    have := valuation_binomial_le A ht.le n
    rw [add_sub_cancel, sq] at this
    rw [map_mul, hn, one_mul]
    exact this.trans_lt (mul_lt_of_lt_one_right (zero_lt_iff.2 h0) ht)
  rw [← sub_sub_sub_cancel_right _ _ 1] at hf
  rw [← sub_sub_sub_cancel_left _ _ (t ^ n - 1)]
  exact A.valuation.map_sub_lt hf
    (h.trans_eq ((A.valuation.map_eq_of_sub_lt h).symm.trans (A.valuation.map_eq_of_sub_lt hf)))

end valuation

section divisors
variable {k F : Type} [Field k] [Field F] [Algebra k F] {D D' : HDiv k F} {f g : F}

theorem mem_of_le (hf : f ∈ LSp D) (h : D ≤ D') : f ∈ LSp D' := LSp_mono_of_forall_le h hf

theorem one_mem_space (h : 0 ≤ D) : 1 ∈ LSp D :=
  mem_of_le (Submodule.subset_span fun _ _ _ => by simp) h

theorem mul_mem_space (hf : f ∈ LSp D) (hg : g ∈ LSp D') : f * g ∈ LSp (D + D') := by
  rw [RTorsInjNS_A_mem] at *
  intro V t ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ (Voc_unif_ne_zero V ht)]
  exact mul_le_mul' (hf V t ht) (hg V t ht)

theorem pow_mem_space (hf : f ∈ LSp D) (n : ℕ) : f ^ n ∈ LSp (n • D) := by
  induction n with
  | zero => simpa using one_mem_space (le_refl (0 : HDiv k F))
  | succ n ih => rw [pow_succ, succ_nsmul]; exact mul_mem_space ih hf

theorem inv_mem_space (hf : IsDivOf k F f D) : f⁻¹ ∈ LSp D :=
  Submodule.subset_span fun V t ht => by rw [map_inv₀, hf V t ht, zpow_neg]

theorem isDivOf_mul (hf : IsDivOf k F f D) (hg : IsDivOf k F g D') :
    IsDivOf k F (f * g) (D + D') := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_pow (hf : IsDivOf k F f D) (n : ℕ) : IsDivOf k F (f ^ n) (n • D) := fun V t ht => by
  rw [map_pow, hf V t ht, Finsupp.smul_apply, nsmul_eq_mul, zpow_mul', zpow_natCast]

theorem isDivOf_smul (hf : IsDivOf k F f D) {c : k} (hc : c ≠ 0) : IsDivOf k F (c • f) D :=
  fun V t ht => by rw [Algebra.smul_def, map_mul, valuation_const_eq_one₆ V hc, one_mul, hf V t ht]

variable [IsAlgClosed k] (hF : IsFunField k F)
include hF

theorem mem_space_iff (hf : IsDivOf k F f D) : f ∈ LSp D' ↔ 0 ≤ D + D' := by
  rw [RTorsInjNS_A_mem, Finsupp.le_def]
  refine forall_congr' fun V => ?_
  have key (t) (ht : IsUnif V t) :
      V.1.valuation f ≤ V.1.valuation t ^ (-D' V) ↔ 0 ≤ D V + D' V := by
    rw [hf V t ht, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1]
    omega
  obtain ⟨t, ht⟩ := (exists_isUnif_and_exists_isDivOf₂ hF).1 V
  exact ⟨fun h => (key t ht).1 (h t ht), fun h t ht => (key t ht).2 h⟩

theorem eq_zero_of_isDivOf_const {c : k} (hc : IsDivOf k F (c • 1) D) : D = 0 := by
  ext V
  obtain ⟨t, ht⟩ := (exists_isUnif_and_exists_isDivOf₂ hF).1 V
  have h := (hc V t ht).symm
  have h0 := Voc_unif_ne_zero V ht
  have : c ≠ 0 := by rintro rfl; exact zpow_ne_zero _ h0 (by simpa using h)
  rw [Algebra.smul_def, mul_one, valuation_const_eq_one₆ V this] at h
  exact (zpow_eq_one_iff_right₀ zero_le ht.1.ne).1 h

theorem deg_eq_sum (D : HDiv k F) : HDiv.deg D = D.sum fun _ n => n := by
  simp [HDiv.deg, CPDeg1_all k F hF]

theorem exists_nonspecial {g : ℤ} (hg : IsGenus k F g) :
    ∃ Q : HDiv k F, 0 ≤ Q ∧ HDiv.deg Q = g ∧ finrank k (LSp Q) = 1 := by
  obtain ⟨⟨g', hg'⟩, hunif, hdiv, h1, hinf, hdeg, -⟩ := CBaseT_base k F hF
  obtain rfl := RTorsInjNS_A_genus_uniq hg hg'
  obtain ⟨K, hK⟩ := riemannRoch_algClosed k F hF g' hg
  have h0 := hK 0
  rw [sub_zero, h1, show HDiv.deg (0 : HDiv k F) = 0 from map_zero (degHom k F)] at h0
  obtain ⟨s, -, hs, hl⟩ := RTorsInjNS_E_greedy (fun D => (hg.1 D).1) hdiv hunif hdeg Set.univ
    Set.infinite_univ K g' (by omega)
  have hd : HDiv.deg (∑ W ∈ s, Finsupp.single W (1 : ℤ)) = g' :=
    (map_sum (degHom k F) _ s).trans (by
      change ∑ W ∈ s, HDiv.deg (Finsupp.single W 1) = _
      simp [deg_eq_sum hF, hs])
  have := hK (∑ W ∈ s, Finsupp.single W 1)
  exact ⟨_, Finset.sum_nonneg fun _ _ => by simp, hd, by omega⟩

end divisors

variable {E F Fb : Type} [Field E] [Field F] [Algebra E F] {O : ValuationSubring E} [Field Fb]
  [Algebra (ResidueField O) Fb] (G : GoodRed E O F Fb)

theorem red_eq_iff {f g : F} (hf : f ∈ G.A) (hg : g ∈ G.A) :
    G.red f = G.red g ↔ G.A.valuation (f - g) < 1 := by
  rw [Defs_red_mem G hf, Defs_red_mem G hg, ← sub_eq_zero, ← map_sub, G.res_eq_zero]
  rfl

theorem exists_smul_unit {f : F} (hf : f ≠ 0) : ∃ c : E, c ≠ 0 ∧ G.A.valuation (c • f) = 1 := by
  obtain ⟨c, hc⟩ := G.val_surj f⁻¹
  refine ⟨c, ?_, by rw [Algebra.smul_def, map_mul, ← hc, ← map_mul, inv_mul_cancel₀ hf, map_one]⟩
  rintro rfl
  simp [hf] at hc

theorem exists_pow_le (hO : ClosedRk1 E O) {e z : F} (he : G.A.valuation e < 1) (h0 : z ≠ 0)
    (hz : G.A.valuation z ≤ 1) : ∃ j : ℕ, G.A.valuation e ^ j ≤ G.A.valuation z := by
  obtain ⟨c, hc⟩ := G.val_surj e
  obtain ⟨d, hd⟩ := G.val_surj z
  have mem (c : E) : G.A.valuation (algebraMap E F c) ≤ 1 ↔ c ∈ O := by
    rw [G.A.valuation_le_one_iff, G.int_iff]
  have hcO := (mem c).1 (hc ▸ he.le)
  obtain ⟨j, hj⟩ := hO.2.2.2.2 ⟨d, (mem d).1 (hd ▸ hz)⟩
    (fun h => by simp [show d = 0 from congrArg Subtype.val h, h0] at hd) ⟨c, hcO⟩ (by
      rw [← residue_eq_zero_iff, ← map_eq_zero (algebraMap _ Fb), ← G.res_const, G.res_eq_zero]
      exact hc ▸ he)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 hj
  refine ⟨j, ?_⟩
  rw [hc, hd, ← map_pow, ← map_pow, show c ^ j = d * b from congrArg Subtype.val hb, map_mul,
    map_mul]
  exact mul_le_of_le_one_right' ((mem b).2 b.2)

structure IsDivisorReduction (r : HDiv E F →+ HDiv (ResidueField O) Fb) : Prop where
  exists_lift : ∀ X, 0 ≤ X → ∃ D, 0 ≤ D ∧ r D = X
  deg_eq : ∀ D, HDiv.deg (r D) = HDiv.deg D
  isDivOf : ∀ {f D}, G.A.valuation f = 1 → IsDivOf E F f D → IsDivOf _ Fb (G.red f) (r D)
  red_mem : ∀ {f D}, f ∈ LSp D → f ∈ G.A → G.red f ∈ LSp (r D)
  exists_red_eq : ∀ D, 2 * G.genus - 1 ≤ HDiv.deg (r D) →
    ∀ b ∈ LSp (r D), ∃ f ∈ LSp D, f ∈ G.A ∧ G.red f = b

theorem exists_isDivisorReduction (hO : ClosedRk1 E O) (hG : G.NoDefect) :
    ∃ r, IsDivisorReduction G r := by
  have := hO.1
  have := hO.2.2.2.1
  have h := rankOne_placeReduction E O F Fb hO inferInstance G hG
  have hdeg := CPDeg1_all E F G.fun_F
  have hr := PadicSections.G.ReductionWithoutDefect.redDiv2_eq G h hdeg
  have hd (D) : HDiv.deg (G.redDiv2 h D) = HDiv.deg D := by
    rw [hr, deg_eq_sum G.fun_F, deg_eq_sum G.isFunField_reduction,
      Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
  have hL (D) := rankOne_riemannRochSpaceLift E O F Fb hO inferInstance G hG h D fun V _ => hdeg V
  refine ⟨G.redDiv2 h, fun X hX => ?_, hd, fun {f D} hf hD => ?_, (hL _).1 _,
    fun D hD => (hL D).2 ?_⟩
  · choose s _ hs using place_reduction_surjective rankOne_unitReduction E O F Fb hO inferInstance G hG h
    refine ⟨X.mapDomain s, Finsupp.mapDomain_nonneg hX, ?_⟩
    rw [hr, ← Finsupp.mapDomain_comp]
    exact (Finsupp.mapDomain_congr fun W _ => hs W).trans Finsupp.mapDomain_id
  · exact rankOne_unitReduction E O F Fb hO inferInstance G hG h f D ((G.A.valuation_le_one_iff _).1 hf.le)
      hf hD fun V _ => hdeg V
  · have h1 := PadicSections.G.FunctionFieldLanglands.finrank_riemannRochSpace_eq G.isFunField_reduction G.isGenus_reduction _ hD
    have h2 := PadicSections.G.FunctionFieldLanglands.finrank_riemannRochSpace_eq G.fun_F G.genus_F D (hd D ▸ hD)
    have := hd D
    omega

variable {G} {n : ℕ} {f : F} {D H Q : HDiv E F} {r : HDiv E F →+ HDiv (ResidueField O) Fb}

theorem exists_newton (A : ValuationSubring F) (hn : A.valuation n = 1) (hf : IsDivOf E F f (n • D))
    (hH : 0 ≤ H) {s : F} (hs : s ∈ LSp (H - D)) (h1 : A.valuation (s - 1) < 1)
    (he : A.valuation (s ^ n / f - 1) < 1) (j : ℕ) :
    ∃ m : ℕ, ∃ t ∈ LSp (m • H - D), A.valuation (t - 1) < 1 ∧
      A.valuation (t ^ n / f - 1) ≤ A.valuation (s ^ n / f - 1) ^ (j + 1) := by
  induction j with
  | zero => exact ⟨1, s, by simpa using hs, h1, by simp⟩
  | succ j ih =>
    obtain ⟨m, t, ht, ht1, hte⟩ := ih
    have hle := hte.trans (pow_le_of_le_one zero_le he.le j.succ_ne_zero)
    have hone : 1 ∈ LSp ((n * m) • H) := one_mem_space (nsmul_nonneg hH _)
    have hw : t ^ n / f ∈ LSp ((n * m) • H) := by
      rw [div_eq_mul_inv]
      exact mem_of_le (mul_mem_space (pow_mem_space ht n) (inv_mem_space hf)) (le_of_eq (by module))
    refine ⟨m + n * m, t * (1 - (t ^ n / f - 1) / n), ?_, ?_, ?_⟩
    · refine mem_of_le (mul_mem_space ht (sub_mem hone ?_)) (le_of_eq (by module))
      have := Submodule.smul_mem _ (n : E)⁻¹ (sub_mem hw hone)
      rwa [Algebra.smul_def, map_inv₀, map_natCast, ← div_eq_inv_mul] at this
    · rw [mul_one_sub, sub_right_comm]
      refine A.valuation.map_sub_lt ht1 ?_
      rw [map_mul, map_div₀, hn, div_one, A.valuation.map_eq_of_sub_lt (x := 1) (y := t) (by simpa),
        map_one, one_mul]
      exact hle.trans_lt he
    · have := valuation_newton_le A hn (hle.trans he.le)
      rw [add_sub_cancel, sq] at this
      rw [mul_comm t, mul_pow, mul_div_assoc, pow_succ]
      exact this.trans (mul_le_mul' hte hle)

variable (hO : ClosedRk1 E O) (hr : IsDivisorReduction G r) (hn : G.A.valuation n = 1)
include hO hr hn

theorem red_smul_sub_one_mem (hf : IsDivOf E F f (n • D)) (hD : r D = 0) (hQ : 0 ≤ Q)
    (hDQ : 0 ≤ D + Q) (h1 : G.A.valuation (f - 1) < 1) {c : E} (hc : c • (f - 1) ∈ G.A) :
    G.red (c • (f - 1)) ∈ LSp (r Q) := by
  by_cases h0 : c • (f - 1) = 0
  · exact hr.red_mem (h0 ▸ zero_mem _) hc
  have := hO.2.2.2.1
  have := (CBaseT_base _ Fb G.isFunField_reduction).2.2.2.2.1
  refine Submodule.subset_span fun W π hπ => ?_
  obtain ⟨W', hW⟩ := exists_ne W
  obtain ⟨H, hH, hrH⟩ := hr.exists_lift (.single W' |2 * G.genus - 1|) (by simp)
  have hHD : r (H - D) = .single W' |2 * G.genus - 1| := by rw [map_sub, hD, sub_zero, hrH]
  obtain ⟨s, hs, hsA, hs1⟩ := hr.exists_red_eq (H - D)
    (by simp [hHD, deg_eq_sum G.isFunField_reduction, -tsub_le_iff_right, le_abs_self]) 1
    (one_mem_space (by simp [hHD]))
  rw [Defs_red_mem G hsA] at hs1
  have hpow (m : ℕ) : G.A.valuation (s ^ m - 1) < 1 :=
    (G.res_eq_zero (⟨s, hsA⟩ ^ m - 1)).1 (by rw [map_sub, map_pow, hs1]; simp)
  have hv : G.A.valuation f = 1 := by simpa using G.A.valuation.map_one_add_of_lt h1
  have error (t : F) : G.A.valuation (t / f - 1) = G.A.valuation (t - f) := by
    rw [div_sub_one (fun h => by simp [h] at hv), map_div₀, hv, div_one]
  have he : G.A.valuation (s ^ n / f - 1) < 1 := by
    rw [error, ← sub_sub_sub_cancel_right _ _ 1]
    exact G.A.valuation.map_sub_lt (hpow n) h1
  obtain ⟨hc0, hf0⟩ := smul_ne_zero_iff.1 h0
  obtain ⟨j, hj⟩ := exists_pow_le G hO he hf0 h1.le
  obtain ⟨m, t, ht, ht1, hte⟩ := exists_newton G.A hn hf hH hs (by simpa using hpow 1) he j
  rw [error, pow_succ] at hte
  have hnear := valuation_root_lt G.A hn ht1 ((hte.trans (mul_le_mul' hj le_rfl)).trans_lt
    (mul_lt_of_lt_one_right (G.A.valuation.pos_iff.2 hf0) he))
  have hlt : G.A.valuation (c • n • (t - 1) - c • (f - 1)) < 1 := by
    refine lt_of_lt_of_le ?_ ((G.A.valuation_le_one_iff _).2 hc)
    rw [← smul_sub, nsmul_eq_mul, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hnear (G.A.valuation.pos_iff.2 ((map_ne_zero _).2 hc0))
  have hA := add_mem ((G.A.valuation_le_one_iff _).1 hlt.le) hc
  rw [sub_add_cancel] at hA
  have hmem : t - 1 ∈ LSp (m • H + Q) := sub_mem
    (mem_of_le ht (sub_nonneg.1 (hDQ.trans_eq (by abel))))
    (one_mem_space (add_nonneg (nsmul_nonneg hH m) hQ))
  have := hr.red_mem (Submodule.smul_mem _ c (nsmul_mem hmem n)) hA
  rw [(red_eq_iff G hA hc).2 hlt, RTorsInjNS_A_mem] at this
  have := this W π hπ
  rwa [map_add, map_nsmul, hrH, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne hW.symm, smul_zero, zero_add] at this

theorem exists_eq_const (hG : G.NoDefect) (hf : IsDivOf E F f (n • D)) (hD : r D = 0) (hQ : 0 ≤ Q)
    (hDQ : 0 ≤ D + Q) (h1 : finrank (ResidueField O) (LSp (r Q)) = 1) : ∃ c : E, c • 1 = f := by
  have := hO.1
  by_contra! hne
  have hspan : ReductionSpan G (.span E (Set.range ![1, f])) ≤ LSp (r Q) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, ⟨hg, hA⟩, rfl⟩
    obtain ⟨a, b, rfl⟩ : ∃ a b : E, a • 1 + b • f = g := by
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hg
      exact ⟨c 0, c 1, by simpa using hc⟩
    by_cases ha : a • (1 : F) ∈ G.A
    · have hb : b • f ∈ G.A := (add_mem_cancel_left ha).1 hA
      have h := hr.red_mem (D := Q - n • D)
        (Submodule.smul_mem _ b ((mem_space_iff G.fun_F hf).2 (by simpa))) hb
      rw [map_sub, map_nsmul, hD, smul_zero, sub_zero] at h
      have := add_mem (hr.red_mem (Submodule.smul_mem _ a (one_mem_space hQ)) ha) h
      rw [Defs_red_mem G ha, Defs_red_mem G hb, ← map_add] at this
      rwa [Defs_red_mem G hA]
    · have ha0 : -a ≠ 0 := fun h => ha (by simp [neg_eq_zero.1 h])
      have hb0 : b ≠ 0 := fun h => ha (by simpa [h] using hA)
      rw [show a • 1 + b • f = -a • ((b / -a) • f - 1) by
        rw [smul_sub, smul_smul, mul_div_cancel₀ _ ha0]; module] at hA ⊢
      refine red_smul_sub_one_mem hO hr hn (isDivOf_smul hf (div_ne_zero hb0 ha0)) hD hQ hDQ ?_ hA
      rw [← G.A.valuation_le_one_iff, Algebra.smul_def] at ha hA
      rw [map_mul, map_neg, Valuation.map_neg] at hA
      rw [mul_one] at ha
      exact not_le.1 fun h => ha ((le_mul_of_one_le_right' h).trans hA)
  have := (G.isGenus_reduction.1 (r Q)).1
  have h := Submodule.finrank_mono hspan
  rw [finrank_reductionSpan_eq E O F Fb hO.1 G hG _ (.span_of_finite E (Set.finite_range _)), h1,
    finrank_span_eq_card ((LinearIndependent.pair_iff' one_ne_zero).2 hne)] at h
  simp at h

theorem exists_pow_eq (hG : G.NoDefect) (hf : IsDivOf E F f (n • D)) (hv : G.A.valuation f = 1)
    {b : Fb} (hb : b ^ n = G.red f) : ∃ g : F, g ^ n = f := by
  have := hO.1
  have := hO.2.2.2.1
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨X, hX, hdeg, h1⟩ := exists_nonspecial G.isFunField_reduction G.isGenus_reduction
  obtain ⟨Q, hQ, rfl⟩ := hr.exists_lift X hX
  have hD : HDiv.deg D = 0 := by
    have : degHom E F (n • D) = 0 := principal_degree_zero_of_riemannRoch CBaseT_base riemannRoch_algClosed E F G.fun_F _
      ⟨f, fun h => by simp [h] at hv, hf⟩
    rw [map_nsmul] at this
    exact (smul_eq_zero_iff_right hn0).1 this
  obtain ⟨s, hs, hs1⟩ : ∃ s ∈ LSp (Q + D), G.A.valuation s = 1 := by
    obtain ⟨s, hs, h0⟩ := (Submodule.ne_bot_iff (LSp (Q + D))).1 fun h => by
      have hRR := (G.genus_F.1 (Q + D)).2
      rw [h, show HDiv.deg (Q + D) = HDiv.deg Q + HDiv.deg D from map_add (degHom E F) _ _, hD,
        ← hr.deg_eq, hdeg] at hRR
      simp at hRR
    obtain ⟨c, -, hc⟩ := exists_smul_unit G h0
    exact ⟨_, Submodule.smul_mem _ c hs, hc⟩
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
  obtain ⟨S, hS⟩ := (exists_isUnif_and_exists_isDivOf₂ G.fun_F).2 s hs0
  have hbD : IsDivOf _ Fb b (r D) := isDivOf_root_of_isDivOf_nsmul hn0 hb (map_nsmul r n D ▸ hr.isDivOf hv hf)
  have hmem : b * G.red s ∈ LSp (r Q) := mem_of_le
    (mul_mem_space ((mem_space_iff G.isFunField_reduction hbD (D' := -r D)).2 (by simp))
      (hr.red_mem hs ((G.A.valuation_le_one_iff _).1 hs1.le))) (le_of_eq (by simp))
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, one_mem_space hX⟩ : LSp (r Q))
    (by simp)).1 h1 ⟨_, hmem⟩
  have hzero : r (D + S) = 0 := eq_zero_of_isDivOf_const G.isFunField_reduction (c := a) (by
    rw [show a • (1 : Fb) = b * G.red s from congrArg Subtype.val ha, map_add]
    exact isDivOf_mul hbD (hr.isDivOf hs1 hS))
  obtain ⟨c, hc⟩ := exists_eq_const hO hr hn hG (f := f * s ^ n)
    (smul_add n D S ▸ isDivOf_mul hf (isDivOf_pow hS n)) hzero hQ
    (((mem_space_iff G.fun_F hS).1 hs).trans_eq (by abel)) h1
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hn0.bot_lt
  exact ⟨c • 1 / s, by rw [div_pow, smul_pow, one_pow, hc, mul_div_cancel_right₀ _ (by simp [hs0])]⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise.Torsion
