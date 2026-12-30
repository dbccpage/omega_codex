import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.ExponentApproximation

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Finset AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem gauss_exp_le {t : padicRationalSpace p S.h} (ht : t ∈ aedeca_small S) :
    S.gauss (S.expLin (S.lin t)) ≤ 1 :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le zero_le_one fun J => aedeca_exp_term_le S ht J

theorem mem_closure_smallExponents_iff {t : padicRationalSpace p S.h} :
    t ∈ AddSubgroup.closure S.T ↔ t ∈ aedeca_small S := by
  constructor
  · intro h; exact aedeca_closure_le S h
  · intro h; exact AddSubgroup.subset_closure ((mem_smallExponents_iff S).mpr h)

open Classical in
theorem expSumComponentAt_eq (w : Finset (padicRationalSpace p S.h)) (aw : padicRationalSpace p S.h → Cp)
    {b : padicRationalSpace p S.h} (hb : b ∈ w) :
    expSumComponentAt S w aw b =
      S.expLin (S.lin (classRepresentative S w b - b)) * expSumClassComponent S w aw (classRepresentative S w b) := by
  set β := classRepresentative S w b with hβ
  have hbβ : b - β ∈ aedeca_small S := (classRepresentative_spec S hb).2
  unfold expSumComponentAt expSumClassComponent
  rw [Finset.mul_sum]
  apply Finset.sum_congr
  · ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, hvb⟩
      refine ⟨hv, ?_⟩
      rw [hβ]
      apply classRepresentative_eq
      exact (mem_closure_smallExponents_iff S).mp hvb
    · rintro ⟨hv, hvβ⟩
      refine ⟨hv, (mem_closure_smallExponents_iff S).mpr ?_⟩
      have h1 := (classRepresentative_spec S hv).2
      rw [hvβ] at h1
      have : v - b = (v - β) - (b - β) := by abel
      rw [this]; exact sub_mem h1 hbβ
  · intro v _
    have : S.lin (v - b) = S.lin (β - b) + S.lin (v - β) := by
      rw [← aedeca_lin_add]; congr 1; abel
    rw [this, aedeca_expLin_add]
    ring

theorem gauss_expSumComponentAt_le_mul_snorm {m : ℕ} {K : ℝ}
    (hK3 : ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS) (a : padicRationalSpace p S.h),
      (∀ b ∈ s, b - a ∈ S.lat m) →
      (∀ b ∈ s, ∀ b' ∈ s, b - b' ∈ AddSubgroup.closure S.T → b = b') →
      (∀ b ∈ s, f b ∈ S.PolydiscTateAlgebra ⊤) → ∀ b ∈ s, S.gauss (f b) ≤ K * S.snorm (∑ b' ∈ s, S.mono b' (f b')))
    (hnn : ∀ x, 0 ≤ S.snorm x)
    (w : Finset (padicRationalSpace p S.h)) (aw : padicRationalSpace p S.h → Cp) {b : padicRationalSpace p S.h} (hb : b ∈ w)
    (hw : ∀ v ∈ w, v - b ∈ S.lat m) :
    S.gauss (expSumComponentAt S w aw b) ≤
      |K| * S.snorm (∑ v ∈ w, S.mono v (MvPowerSeries.C (aw v))) := by
  classical
  rw [expSumComponentAt_eq S w aw hb, sum_monomial_eq_sum_expSumClassComponent S w aw]
  set β0 := classRepresentative S w b with hβ0
  have hβ0mem : β0 ∈ w.image (classRepresentative S w) := Finset.mem_image_of_mem _ hb
  have h := hK3 (w.image (classRepresentative S w)) (expSumClassComponent S w aw) b
    (by
      intro β hβ
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hβ
      exact hw _ (classRepresentative_spec S hv).1)
    (classRepresentative_dist S w) (fun β hβ => expSumClassComponent_mem S w aw β hβ) β0 hβ0mem
  have hcompOP := expSumClassComponent_mem S w aw β0 hβ0mem
  have hsmall : classRepresentative S w b - b ∈ aedeca_small S := by
    have := (classRepresentative_spec S hb).2
    have e : classRepresentative S w b - b = -(b - classRepresentative S w b) := by abel
    rw [e]; exact neg_mem this
  have hexpOP : S.expLin (S.lin (classRepresentative S w b - b)) ∈ S.PolydiscTateAlgebra ⊤ :=
    ⟨isRestricted_expLin_of_small S hsmall, fun _ => Subfield.mem_top _⟩
  calc S.gauss (S.expLin (S.lin (classRepresentative S w b - b)) * expSumClassComponent S w aw β0)
      ≤ S.gauss (S.expLin (S.lin (classRepresentative S w b - b))) * S.gauss (expSumClassComponent S w aw β0) :=
        AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_mul_le₂ S hexpOP hcompOP
    _ ≤ 1 * S.gauss (expSumClassComponent S w aw β0) :=
        mul_le_mul_of_nonneg_right (gauss_exp_le S hsmall)
          (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _)
    _ ≤ K * S.snorm (∑ β ∈ w.image (classRepresentative S w), S.mono β (expSumClassComponent S w aw β)) := by
        rw [one_mul]; exact h
    _ ≤ |K| * _ := mul_le_mul_of_nonneg_right (le_abs_self K) (hnn _)

theorem scaledLatticeVector_lat_dvd {n m : ℕ} (hmn : m ≤ n) (d : Fin S.h → ℤ)
    (hd : scaledLatticeVector S n d ∈ S.lat m) : ∀ i, ((p ^ (n - m) : ℕ) : ℤ) ∣ d i := by
  intro i
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h := hd i
  simp only [scaledLatticeVector, norm_mul, norm_zpow, Padic.norm_p, inv_zpow', neg_neg, zpow_natCast] at h
  have h2 : ‖((d i : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((n - m : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    have e : (p : ℝ) ^ n = (p : ℝ) ^ m * (p : ℝ) ^ (n - m) := by
      rw [← pow_add]; congr 1; omega
    rw [e, mul_assoc] at h
    have hq : 0 < (p : ℝ) ^ (n - m) := pow_pos hp0 _
    have h3 : (p : ℝ) ^ (n - m) * ‖((d i : ℤ) : ℚ_[p])‖ ≤ 1 :=
      le_of_mul_le_mul_left (by rw [mul_one]; exact h) (pow_pos hp0 m)
    calc ‖((d i : ℤ) : ℚ_[p])‖ = ((p : ℝ) ^ (n - m))⁻¹ * ((p : ℝ) ^ (n - m) * ‖((d i : ℤ) : ℚ_[p])‖) := by
          field_simp
      _ ≤ ((p : ℝ) ^ (n - m))⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hq.le)
      _ = _ := mul_one _
  have := (Padic.norm_int_le_pow_iff_dvd (p := p) (d i) (n - m)).mp h2
  exact_mod_cast this

theorem prime_rpow_neg_div_pow_mono {j k : ℕ} (hjk : j ≤ k) :
    (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ j) ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  apply Real.rpow_le_rpow_of_exponent_le hp1
  have h1 : (0 : ℝ) < (p : ℝ) ^ j := by positivity
  have h2 : (p : ℝ) ^ j ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hjk
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact one_div_le_one_div_of_le h1 h2

open Classical in
theorem groupRing_componentBound_integerExponents (h0 : spectralNormBasicProps S) (h2 : smallTranslationIsometry S) (h3 : fixedLevelComponentBound S)
    (h4a : charactersNearOneAreExp S) (hW : W4Norm S) (hmono : S.taAreMonomialVariables) : ∃ K : ℝ,
    ∀ C1 : Subfield Cp, IsClosed (C1 : Set Cp) → S.C ≤ C1 → C1 ≤ S.F' →
    TaMonomialOverSubfield S C1 → ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (Fin S.h → ℤ)) (cf : (Fin S.h → ℤ) → Cp), (∀ m ∈ s, cf m ∈ C1) →
      ∀ m ∈ s, S.gauss (expSumComponentAt S (s.image (scaledLatticeVector S n))
          (fun v => cf (Function.invFun (scaledLatticeVector S n) v)) (scaledLatticeVector S n m)) ≤
        K * S.snorm (∑ m1 ∈ s, S.mono (scaledLatticeVector S n m1) (MvPowerSeries.C (cf m1))) := by
  classical
  obtain ⟨hnn, hadd, hsmul, _⟩ := h0 hW
  obtain ⟨m', hm'⟩ := h4a hW hmono
  obtain ⟨n0, hn0⟩ := hW.T_sub
  set m'' := max m' n0 with hm''
  obtain ⟨K3, hK3⟩ := h3 hW m''
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ S.h := one_le_pow₀ (by exact_mod_cast hp.one_le)
  have hTm : S.T ⊆ (S.lat m'' : Set (padicRationalSpace p S.h)) :=
    hn0.trans (fun t ht => S.lat_mono (le_max_right _ _) ht)
  refine ⟨|K3| * (p : ℝ) ^ S.h, ?_⟩
  intro C1 hC1 hCC1 hC1F hmo n hTn s cf hcf m hm
  set x0 := ∑ m1 ∈ s, S.mono (scaledLatticeVector S n m1) (MvPowerSeries.C (cf m1)) with hx0
  have hx0n : 0 ≤ S.snorm x0 := hnn x0
  have hinj := scaledLatticeVector_injective S n
  have hinv : ∀ m1, Function.invFun (scaledLatticeVector S n) (scaledLatticeVector S n m1) = m1 :=
    fun m1 => Function.leftInverse_invFun hinj m1
  set aw : padicRationalSpace p S.h → Cp := fun v => cf (Function.invFun (scaledLatticeVector S n) v) with haw
  have hL : ∀ (s' : Finset (Fin S.h → ℤ)), m ∈ s' →
      (∀ m1 ∈ s', scaledLatticeVector S n m1 - scaledLatticeVector S n m ∈ S.lat m'') →
      S.gauss (expSumComponentAt S (s'.image (scaledLatticeVector S n)) aw (scaledLatticeVector S n m)) ≤
        |K3| * S.snorm (∑ m1 ∈ s', S.mono (scaledLatticeVector S n m1) (MvPowerSeries.C (cf m1))) := by
    intro s' hms' hcl
    have h := gauss_expSumComponentAt_le_mul_snorm S hK3 hnn (s'.image (scaledLatticeVector S n)) aw
      (Finset.mem_image_of_mem _ hms') (by
        intro v hv
        obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hv
        exact hcl m1 hm1)
    rw [Finset.sum_image (fun a _ b _ h => hinj h)] at h
    simp only [haw, hinv] at h
    exact h
  by_cases hn : m'' ≤ n
  swap
  · have h := hL s hm (fun m1 _ =>
      S.lat_mono (by omega) (sub_mem (scaledLatticeVector_mem S n m1) (scaledLatticeVector_mem S n m)))
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx0n hp1) (abs_nonneg _)
  · have hn' : m' ≤ n := (le_max_left _ _).trans hn
    set k := n - m'' with hk
    obtain ⟨c0, hc00, hcn0⟩ := C_root S k
    set c : C1 := ⟨(c0 : Cp), hCC1 c0.2⟩ with hcdef
    have hc0 : c ≠ 0 := by
      intro h; apply hc00; apply Subtype.ext
      have := congrArg (fun z : C1 => (z : Cp)) h
      simpa [hcdef] using this
    have hcn : ‖c‖ ^ (p ^ k) = (p : ℝ)⁻¹ := hcn0
    letI := subfieldNontriviallyNormed S C1 hCC1
    letI : Module C1 (S.A n ⊤) := Module.compHom _ (levelScalarHom S C1 n)
    have hsm : ∀ (a : C1) (x : S.A n ⊤),
        ((a • x : S.A n ⊤) : S.Ainf) = S.mono 0 (MvPowerSeries.C (a : Cp)) * x := fun a x => rfl
    have hcnorm : ‖(c : Cp)‖ = (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ k) :=
      eq_rpow_neg_div_of_pow_eq_inv (norm_nonneg _) hcn
    have hc1 : ‖c‖ < 1 := by
      by_contra hge
      push Not at hge
      have : (1 : ℝ) ≤ ‖c‖ ^ (p ^ k) := one_le_pow₀ hge
      rw [hcn] at this
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
      linarith
    have hpnC : ‖((p : ℕ) : C1)‖ = (p : ℝ)⁻¹ := by
      show ‖(((p : ℕ) : C1) : Cp)‖ = _
      push_cast; exact S.norm_p
    set φ : (Fin S.h → ℤ) → S.A n ⊤ := fun m1 =>
      ⟨S.mono (scaledLatticeVector S n m1) (MvPowerSeries.C (cf m1)),
        mono_mem_levelAlgebra_top S (scaledLatticeVector_mem S n m1) (C_mem_OP S _)⟩ with hφ
    have hY : ∀ Y : Fin S.h → C1, (∀ i, ‖Y i - 1‖ ≤ ‖c‖) →
        S.snorm ((∑ m1 ∈ s, (∏ i, Y i ^ m1 i) • φ m1 : S.A n ⊤) : S.Ainf) ≤ S.snorm x0 := by
      intro Y hYc
      have hy : ∀ i, ‖((Y i : Cp)) - 1‖ ≤ (p : ℝ) ^ (-(1 : ℝ) / (p : ℝ) ^ (n - m')) := by
        intro i
        have := hYc i
        refine le_trans ?_ (prime_rpow_neg_div_pow_mono (p := p) (j := k) (k := n - m') (by omega))
        rw [← hcnorm]
        exact_mod_cast this
      obtain ⟨δ, δ', hδC, hδ'C, hδr, hδ'r, Yc, hYmul, hYT, hYvec⟩ :=
        hm' C1 hC1 hCC1 hC1F n hn' hTn (fun i => (Y i : Cp)) (fun i => (Y i).2) hy
      have hF2 := h2 hW C1 hC1 hCC1 hC1F hmo n hTn δ δ' hδC hδ'C hδr hδ'r Yc hYmul hYT
        (s.image (scaledLatticeVector S n)) (fun b => cf (Function.invFun (scaledLatticeVector S n) b))
        (by
          intro b hb
          obtain ⟨m1, _, rfl⟩ := Finset.mem_image.mp hb
          exact scaledLatticeVector_mem S n m1)
        (by
          intro b hb
          obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hb
          rw [hinv]; exact hcf m1 hm1)
      rw [Finset.sum_image (fun a _ b _ h => hinj h), Finset.sum_image (fun a _ b _ h => hinj h)]
        at hF2
      simp only [hinv, hYvec] at hF2
      apply le_of_eq
      rw [hx0, ← hF2]
      congr 1
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      rw [hsm, hφ]
      simp only
      rw [mono_mul_mono, zero_add, ← map_mul]
      congr 2
      push_cast
      rfl
    have key := classProjectorBoundModule_thm C1 (S.A n ⊤) (fun x => S.snorm (x : S.Ainf))
      (fun x => hnn _) (fun x y => hadd n x x.2 y y.2)
      (fun a x => by
        show S.snorm ((a • x : S.A n ⊤) : S.Ainf) ≤ ‖a‖ * S.snorm x
        rw [hsm, hsmul n x x.2 (a : Cp)]; rfl)
      (exists_residue_avoiding_finset_of_le S C1 hCC1) p hp hpnC k S.h c hc0 hc1 (le_of_eq hcn.symm) s φ (S.snorm x0) hY m
    set sf := s.filter (fun m1 => ∀ i, ((p ^ k : ℕ) : ℤ) ∣ m1 i - m i) with hsf
    have hsub : ∀ m1 ∈ sf, scaledLatticeVector S n m1 - scaledLatticeVector S n m ∈ S.lat m'' := by
      intro m1 hm1
      rw [hsf, Finset.mem_filter] at hm1
      choose z hz using hm1.2
      have : m1 - m = fun i => (p : ℤ) ^ k * z i := by
        funext i; rw [Pi.sub_apply, hz i]; push_cast; ring
      rw [scaledLatticeVector_sub₄, this, scaledLatticeVector_scale S n k (by omega)]
      have : n - k = m'' := by omega
      rw [this]; exact scaledLatticeVector_mem S m'' z
    have hmsf : m ∈ sf := Finset.mem_filter.mpr ⟨hm, fun i => by simp⟩
    have hcompEq : expSumComponentAt S (s.image (scaledLatticeVector S n)) aw (scaledLatticeVector S n m) =
        expSumComponentAt S (sf.image (scaledLatticeVector S n)) aw (scaledLatticeVector S n m) := by
      unfold expSumComponentAt
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨m1, hm1, rfl⟩, hvT⟩
        refine ⟨⟨m1, Finset.mem_filter.mpr ⟨hm1, ?_⟩, rfl⟩, hvT⟩
        have hlat : scaledLatticeVector S n (m1 - m) ∈ S.lat m'' := by
          rw [← scaledLatticeVector_sub₄]
          have := (mem_closure_smallExponents_iff S).mp hvT
          exact hTm ((mem_smallExponents_iff S).mpr this)
        have := scaledLatticeVector_lat_dvd S hn (m1 - m) hlat
        intro i; simpa [hk] using this i
      · rintro ⟨⟨m1, hm1, rfl⟩, hvT⟩
        exact ⟨⟨m1, Finset.filter_subset _ _ hm1, rfl⟩, hvT⟩
    rw [hcompEq]
    have h := hL sf hmsf hsub
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have e : (∑ m1 ∈ sf, S.mono (scaledLatticeVector S n m1) (MvPowerSeries.C (cf m1))) =
        ((∑ m1 ∈ sf, φ m1 : S.A n ⊤) : S.Ainf) := by
      rw [AddSubmonoidClass.coe_finsetSum]
    rw [e]
    exact key

theorem le_mul_of_forall_pos_le_max {g K X A : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) (hA : 0 ≤ A)
    (h : ∀ ε : ℝ, 0 < ε → g ≤ max (K * max X (A * ε)) (A * ε)) : g ≤ K * X := by
  by_contra hlt
  push Not at hlt
  set d := g - K * X with hd
  have hd0 : 0 < d := by linarith
  set ε := d / (2 * (K + 1) * (A + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hAε : A * ε ≤ d / 2 := by
    rw [hε]
    have : A * (d / (2 * (K + 1) * (A + 1))) = d / 2 * (A / ((K + 1) * (A + 1))) := by
      field_simp
    rw [this]
    have : A / ((K + 1) * (A + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    nlinarith
  have hKAε : K * (A * ε) ≤ d / 2 := by
    rw [hε]
    have : K * (A * (d / (2 * (K + 1) * (A + 1)))) = d / 2 * (K * A / ((K + 1) * (A + 1))) := by
      field_simp
    rw [this]
    have : K * A / ((K + 1) * (A + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    nlinarith
  have h1 := h ε hε0
  have h2 : K * max X (A * ε) ≤ K * X + d / 2 := by
    rcases le_total X (A * ε) with hle | hle
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hle]; linarith
  have h3 : max (K * max X (A * ε)) (A * ε) ≤ K * X + d / 2 :=
    max_le h2 (by nlinarith)
  linarith

theorem normedFieldExpSeries_diff_le {u w : padicRationalSpace p S.h} (hu : u ∈ aedeca_small S) (hw : w ∈ aedeca_small S)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hu1 : S.gauss (S.expLin (S.lin u) - 1) ≤ ε) (hw1 : S.gauss (S.expLin (S.lin w) - 1) ≤ ε) :
    S.gauss (S.expLin (S.lin (u - w)) - 1) ≤ ε := by
  have hnw : -w ∈ aedeca_small S := neg_mem hw
  have hOP : ∀ t ∈ aedeca_small S, S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra ⊤ := fun t ht =>
    ⟨isRestricted_expLin_of_small S ht, fun _ => Subfield.mem_top _⟩
  have h1OP : (1 : S.PS) ∈ S.PolydiscTateAlgebra ⊤ := Subring.one_mem _
  have e : S.expLin (S.lin (u - w)) - 1 =
      (S.expLin (S.lin u) - 1) * S.expLin (S.lin (-w)) -
        S.expLin (S.lin (-w)) * (S.expLin (S.lin w) - 1) := by
    have h1 : S.lin (u - w) = S.lin u + S.lin (-w) := by rw [← aedeca_lin_add, sub_eq_add_neg]
    have h2 : S.expLin (S.lin (-w)) * S.expLin (S.lin w) = 1 := by
      rw [← aedeca_expLin_add, ← aedeca_lin_add, neg_add_cancel, aedeca_lin_zero,
        aedeca_expLin_zero]
    rw [h1, aedeca_expLin_add]
    linear_combination h2
  rw [e, sub_eq_add_neg]
  have hA : (S.expLin (S.lin u) - 1) * S.expLin (S.lin (-w)) ∈ S.PolydiscTateAlgebra ⊤ :=
    Subring.mul_mem _ (Subring.sub_mem _ (hOP u hu) h1OP) (hOP _ hnw)
  have hB : -(S.expLin (S.lin (-w)) * (S.expLin (S.lin w) - 1)) ∈ S.PolydiscTateAlgebra ⊤ :=
    Subring.neg_mem _ (Subring.mul_mem _ (hOP _ hnw) (Subring.sub_mem _ (hOP w hw) h1OP))
  refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_add_le_max S hA hB).trans (max_le ?_ ?_)
  · refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_mul_le₂ S (Subring.sub_mem _ (hOP u hu) h1OP)
      (hOP _ hnw)).trans ?_
    calc S.gauss (S.expLin (S.lin u) - 1) * S.gauss (S.expLin (S.lin (-w)))
        ≤ ε * 1 := mul_le_mul hu1 (gauss_exp_le S hnw)
          (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) hε
      _ = ε := mul_one _
  · rw [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_neg]
    refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_mul_le₂ S (hOP _ hnw)
      (Subring.sub_mem _ (hOP w hw) h1OP)).trans ?_
    calc S.gauss (S.expLin (S.lin (-w))) * S.gauss (S.expLin (S.lin w) - 1)
        ≤ 1 * ε := mul_le_mul (gauss_exp_le S hnw) hw1
          (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) zero_le_one
      _ = ε := one_mul _

theorem subfieldGroupRingComponentBound_of (h0 : spectralNormBasicProps S) (h2 : smallTranslationIsometry S) (h3 : fixedLevelComponentBound S)
    (h4a : charactersNearOneAreExp S) (happ : exponentIntegerApprox S) : SubfieldGroupRingComponentBound S := by
  classical
  intro hW hmono
  obtain ⟨hnn, hadd, hsmul, hmonoG⟩ := h0 hW
  obtain ⟨K, hK⟩ := groupRing_componentBound_integerExponents S h0 h2 h3 h4a hW hmono
  refine ⟨|K|, ?_⟩
  intro C1 hC1 hCC1 hC1F hmo n hTn s a hs ha b hb
  set x := ∑ v ∈ s, S.mono v (MvPowerSeries.C (a v)) with hx
  set A := ∑ v ∈ s, ‖a v‖ with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun v _ => norm_nonneg _
  have hAv : ∀ v ∈ s, ‖a v‖ ≤ A := fun v hv =>
    Finset.single_le_sum (f := fun v => ‖a v‖) (fun _ _ => norm_nonneg _) hv
  apply le_mul_of_forall_pos_le_max (abs_nonneg K) (hnn x) hA0
  intro ε hε
  have happ' : ∀ v : padicRationalSpace p S.h, ∃ m : Fin S.h → ℤ, v ∈ S.lat n →
      v - scaledLatticeVector S n m ∈ S.T ∧ S.gauss (S.expLin (S.lin (v - scaledLatticeVector S n m)) - 1) ≤ ε := by
    intro v
    by_cases hv : v ∈ S.lat n
    · obtain ⟨m, hm⟩ := happ n v hv ε hε
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose mm hmm using happ'
  set t : padicRationalSpace p S.h → padicRationalSpace p S.h := fun v => v - scaledLatticeVector S n (mm v) with ht
  have htT : ∀ v ∈ s, t v ∈ S.T := fun v hv => (hmm v (hs v hv)).1
  have hts : ∀ v ∈ s, t v ∈ aedeca_small S := fun v hv => (mem_smallExponents_iff S).mp (htT v hv)
  have hte : ∀ v ∈ s, S.gauss (S.expLin (S.lin (t v)) - 1) ≤ ε := fun v hv => (hmm v (hs v hv)).2
  have hOP : ∀ u ∈ aedeca_small S, S.expLin (S.lin u) ∈ S.PolydiscTateAlgebra ⊤ := fun u hu =>
    ⟨isRestricted_expLin_of_small S hu, fun _ => Subfield.mem_top _⟩
  have hinj := scaledLatticeVector_injective S n
  have hinv : ∀ m1, Function.invFun (scaledLatticeVector S n) (scaledLatticeVector S n m1) = m1 :=
    fun m1 => Function.leftInverse_invFun hinj m1
  set sI := s.image mm with hsI
  set cfI : (Fin S.h → ℤ) → Cp := fun m => ∑ v ∈ s with mm v = m, a v with hcfI
  have hcfI1 : ∀ m ∈ sI, cfI m ∈ C1 := fun m _ => Subfield.sum_mem _ fun v hv =>
    ha v (Finset.mem_filter.mp hv).1
  set x' := ∑ m ∈ sI, S.mono (scaledLatticeVector S n m) (MvPowerSeries.C (cfI m)) with hx'
  have hx'eq : x' = ∑ v ∈ s, S.mono (scaledLatticeVector S n (mm v)) (MvPowerSeries.C (a v)) := by
    rw [hx', ← Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem mm hv)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hcfI, map_sum, groupRingMonomial_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(Finset.mem_filter.mp hv).2]
  have hxe : x = ∑ v ∈ s, S.mono (scaledLatticeVector S n (mm v))
      (MvPowerSeries.C (a v) * S.expLin (S.lin (t v))) := by
    rw [hx]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← groupRingMonomial_add_eq_mul_expLin S (htT v hv) (scaledLatticeVector S n (mm v)) (MvPowerSeries.C (a v))]
    congr 1
    simp [ht]
  have hdiff : x - x' = ∑ v ∈ s, S.mono (scaledLatticeVector S n (mm v))
      (MvPowerSeries.C (a v) * (S.expLin (S.lin (t v)) - 1)) := by
    rw [hxe, hx'eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mono_sub_mono, mul_sub, mul_one]
  have hmemOP : ∀ v ∈ s, MvPowerSeries.C (a v) * (S.expLin (S.lin (t v)) - 1) ∈ S.PolydiscTateAlgebra ⊤ :=
    fun v hv => Subring.mul_mem _ (C_mem_OP S _)
      (Subring.sub_mem _ (hOP _ (hts v hv)) (Subring.one_mem _))
  have hsumle : ∀ (u : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ v ∈ u, f v ∈ S.PolydiscTateAlgebra ⊤) → ∀ B : ℝ, 0 ≤ B → (∀ v ∈ u, S.gauss (f v) ≤ B) →
      (∑ v ∈ u, S.mono (scaledLatticeVector S n (mm v)) (f v)) ∈ S.A n ⊤ ∧
        S.snorm (∑ v ∈ u, S.mono (scaledLatticeVector S n (mm v)) (f v)) ≤ B := by
    intro u f hf B hB hfB
    induction u using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨Subring.zero_mem _, ?_⟩
      have h := hsmul n 0 (Subring.zero_mem _) 0
      simp only [mul_zero, norm_zero, zero_mul] at h
      rw [h]; exact hB
    | insert w u hw ih =>
      rw [Finset.sum_insert hw]
      have ih' := ih (fun v hv => hf v (Finset.mem_insert_of_mem hv))
        (fun v hv => hfB v (Finset.mem_insert_of_mem hv))
      have hm := mono_mem_levelAlgebra_top S (scaledLatticeVector_mem S n (mm w)) (hf w (Finset.mem_insert_self w u))
      refine ⟨Subring.add_mem _ hm ih'.1, (hadd n _ hm _ ih'.1).trans (max_le ?_ ih'.2)⟩
      rw [hmonoG _ _ (hf w (Finset.mem_insert_self w u))]
      exact hfB w (Finset.mem_insert_self w u)
  have hsd := hsumle s _ hmemOP (A * ε) (by positivity) (by
    intro v hv
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_C_mul₂]
    exact mul_le_mul (hAv v hv) (hte v hv) (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) hA0)
  rw [← hdiff] at hsd
  have hx'A : x' ∈ S.A n ⊤ := by
    rw [hx'eq]
    exact Subring.sum_mem _ fun v _ => mono_mem_levelAlgebra_top S (scaledLatticeVector_mem S n _) (C_mem_OP S _)
  have hdA : x - x' ∈ S.A n ⊤ := hsd.1
  have hxA : x ∈ S.A n ⊤ := by
    have : x = (x - x') + x' := by abel
    rw [this]; exact Subring.add_mem _ hdA hx'A
  have hx'le : S.snorm x' ≤ max (S.snorm x) (A * ε) := by
    have e : x' = x + (-(x - x')) := by abel
    have hnegA : -(x - x') ∈ S.A n ⊤ := Subring.neg_mem _ hdA
    rw [e]
    refine (hadd n x hxA _ hnegA).trans (max_le_max le_rfl ?_)
    rw [neg_eq_mono_C_neg_one_mul S, hsmul n _ hdA, norm_neg, norm_one, one_mul]
    exact hsd.2
  have hKi := hK C1 hC1 hCC1 hC1F hmo n hTn sI cfI hcfI1 (mm b) (Finset.mem_image_of_mem _ hb)
  have hTcl : ∀ v ∈ s, t v ∈ AddSubgroup.closure S.T := fun v hv =>
    AddSubgroup.subset_closure (htT v hv)
  have hcond : ∀ v ∈ s, (v - b ∈ AddSubgroup.closure S.T ↔
      scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b) ∈ AddSubgroup.closure S.T) := by
    intro v hv
    have e : v - b = (scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b)) + (t v - t b) := by
      simp only [ht]; abel
    rw [e]
    constructor
    · intro h
      have := sub_mem h (sub_mem (hTcl v hv) (hTcl b hb))
      simpa using this
    · intro h
      exact add_mem h (sub_mem (hTcl v hv) (hTcl b hb))
  set I := ∑ v ∈ s with v - b ∈ AddSubgroup.closure S.T,
    MvPowerSeries.C (a v) * S.expLin (S.lin (scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b))) with hI
  have hId : expSumComponentAt S (sI.image (scaledLatticeVector S n))
      (fun w => cfI (Function.invFun (scaledLatticeVector S n) w)) (scaledLatticeVector S n (mm b)) = I := by
    unfold expSumComponentAt
    rw [hI, Finset.sum_filter, Finset.sum_filter, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    simp only [hinv]
    rw [← Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem mm hv)
      (f := fun v => if v - b ∈ AddSubgroup.closure S.T then MvPowerSeries.C (a v) *
        S.expLin (S.lin (scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b))) else 0)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have exists_place_above₆ : ∀ v ∈ s.filter (fun v => mm v = m),
        (if v - b ∈ AddSubgroup.closure S.T then MvPowerSeries.C (a v) *
          S.expLin (S.lin (scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b))) else 0) =
        (if scaledLatticeVector S n m - scaledLatticeVector S n (mm b) ∈ AddSubgroup.closure S.T then
          MvPowerSeries.C (a v) * S.expLin (S.lin (scaledLatticeVector S n m - scaledLatticeVector S n (mm b)))
          else 0) := by
      intro v hv
      obtain ⟨hvs, hvm⟩ := Finset.mem_filter.mp hv
      rw [← hvm]
      exact if_congr (hcond v hvs) rfl rfl
    rw [Finset.sum_congr rfl exists_place_above₆]
    split_ifs with hP
    · rw [hcfI, map_sum, Finset.sum_mul]
    · simp
  set D := ∑ v ∈ s with v - b ∈ AddSubgroup.closure S.T,
    MvPowerSeries.C (a v) * (S.expLin (S.lin (v - b)) -
      S.expLin (S.lin (scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b)))) with hD
  have hsplit : expSumComponentAt S s a b = I + D := by
    unfold expSumComponentAt
    rw [hI, hD, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have hsm' : ∀ v ∈ s, v - b ∈ AddSubgroup.closure S.T →
      scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b) ∈ aedeca_small S := fun v hv h =>
    aedeca_closure_le S ((hcond v hv).mp h)
  have hIOP : I ∈ S.PolydiscTateAlgebra ⊤ := Subring.sum_mem _ fun v hv => by
    obtain ⟨hvs, hvb⟩ := Finset.mem_filter.mp hv
    exact Subring.mul_mem _ (C_mem_OP S _) (hOP _ (hsm' v hvs hvb))
  have hDb := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.sum_mem_restricted_and_gauss_le S
    (s.filter fun v => v - b ∈ AddSubgroup.closure S.T)
    (fun v => MvPowerSeries.C (a v) * (S.expLin (S.lin (v - b)) -
      S.expLin (S.lin (scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b))))) (M := A * ε)
    (by positivity) (by
      intro v hv
      obtain ⟨hvs, hvb⟩ := Finset.mem_filter.mp hv
      have hs1 := hsm' v hvs hvb
      have hvbs : v - b ∈ aedeca_small S := aedeca_closure_le S hvb
      have htd := normedFieldExpSeries_diff_le S (hts v hvs) (hts b hb) hε.le (hte v hvs) (hte b hb)
      have he : S.expLin (S.lin (v - b)) -
          S.expLin (S.lin (scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b))) =
          S.expLin (S.lin (scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b))) *
            (S.expLin (S.lin (t v - t b)) - 1) := by
        have e : S.lin (v - b) = S.lin (scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b)) +
            S.lin (t v - t b) := by
          rw [← aedeca_lin_add]; congr 1; simp only [ht]; abel
        rw [e, aedeca_expLin_add]; ring
      have hEOP : S.expLin (S.lin (t v - t b)) - 1 ∈ S.PolydiscTateAlgebra ⊤ :=
        Subring.sub_mem _ (hOP _ (sub_mem (hts v hvs) (hts b hb))) (Subring.one_mem _)
      refine ⟨Subring.mul_mem _ (C_mem_OP S _)
        (Subring.sub_mem _ (hOP _ hvbs) (hOP _ hs1)), ?_⟩
      rw [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_C_mul₂, he]
      refine mul_le_mul (hAv v hvs) ?_ (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) hA0
      refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_mul_le₂ S (hOP _ hs1) hEOP).trans ?_
      calc S.gauss (S.expLin (S.lin (scaledLatticeVector S n (mm v) - scaledLatticeVector S n (mm b)))) *
            S.gauss (S.expLin (S.lin (t v - t b)) - 1) ≤ 1 * ε :=
            mul_le_mul (gauss_exp_le S hs1) htd
              (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) zero_le_one
        _ = ε := one_mul _)
  have hgI : S.gauss I ≤ |K| * S.snorm x' := by
    rw [← hId]
    exact hKi.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (hnn _))
  rw [hsplit]
  refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_add_le_max S hIOP hDb.1).trans (max_le_max ?_ hDb.2)
  exact hgI.trans (mul_le_mul_of_nonneg_left hx'le (abs_nonneg _))

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
