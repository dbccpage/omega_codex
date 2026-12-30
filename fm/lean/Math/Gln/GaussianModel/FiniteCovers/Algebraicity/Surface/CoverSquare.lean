import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.CoverPrimes
import Gln.GaussianModel.FiniteCovers.Algebraicity.Chebotarev.StripIntersection

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Surf
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Places MeasureTheory Set Filter Topology Real
open Rules (IsOpenProfile mass comass mass_add mass_nonneg mass_mono mass_smul)
open Integers (placesOver log_prime_pos)
open Av (Strip)

variable {Z : Flow} [Fintype Z.ker] {L : Lin} [World L] [Sheaves L] [Places L] {p : Nat.Primes} {a t ξ : ℝ} {B : Strip Z.ker} {ι : Type}
  {s : Finset ι} {F : ι → Strip Z.ker}

abbrev profile (B : Strip Z.ker) : Z → ℝ := bar B.h B.lo B.hi {B.σ}

theorem mass_profile (ok : B.Ok) : mass (profile B) = B.mass := by rw [mass_strip ok.nonneg ok.le, Nat.card_eq_fintype_card, Strip.mass]

theorem strip_nonneg (ok : B.Ok) : 0 ≤ B.mass := mass_profile ok ▸ mass_nonneg (isOpen_bar ok.nonneg).profile

theorem strip_lt (ok : B.Ok) (l : B.h < 2) : B.mass < 1 :=
  mass_profile ok ▸ (mass_bar_le ok.nonneg ok.le).trans_lt (by nlinarith [ok.short, ok.nonneg])

theorem lt_two {h : ℝ} (l : h * log p ≤ 1) : h < 2 := by nlinarith [half_lt_log p]

omit [Fintype Z.ker] in
theorem disjoint_profile (f : Strip.Family s F) (t : ℝ) : ∀ i ∈ s, ∀ j ∈ s, ∀ z, (t • profile (F i)) z ≠ 0 → (t • profile (F j)) z ≠ 0 → i = j :=
  fun i m j n z x y => by_contra fun ne => by
    have x := mem_bar (right_ne_zero_of_mul x); have y := mem_bar (right_ne_zero_of_mul y)
    obtain l | l := f.apart i m j n ne (Eq.trans (Eq.symm x.2) y.2) <;> linarith [x.1.1, x.1.2, y.1.1, y.1.2]

theorem le_of_forall_lt_one {x y : ℝ} (h : ∀ t ∈ Ioo (0 : ℝ) 1, t * x ≤ y) : x ≤ y :=
  le_of_tendsto (x := 𝓝[<] 1) (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_mul_const x).tendsto' _ _ (one_mul x)))
    (mem_of_superset (Ioo_mem_nhdsLT one_pos) h)

section
variable {D : PrimeDivisors L Nat.Primes} (C : FullCurve D Z)

def kernel (B : Strip Z.ker) : L.Sub Unit := if B.mass < 1 then C.K 1 (profile B) else ⊥

theorem kernel_eq (ok : B.Ok) (l : B.h < 2) : kernel C B = C.K 1 (profile B) := ite_eq_left (strip_lt ok l)

theorem kernel_le (ok : B.Ok) {α} (o : IsOpenProfile α) (l : α ≤ profile B) : kernel C B ≤ C.K 1 α := by
  unfold kernel; split
  exacts [C.K_anti o (isOpen_bar ok.nonneg) (by rwa [mass_profile ok, Nat.cast_one]) l, bot_le]

theorem thinner (ok : B.Ok) (m : t ∈ Ioo 0 1) (l : B.mass ≤ 1) :
    (IsOpenProfile (t • profile B) ∧ Bdl (C.K 1 (t • profile B))) ∧ kernel C B ≤ C.K 1 (t • profile B) := by
  have o := (isOpen_bar (a := B.lo) (b := B.hi) (U := {B.σ}) ok.nonneg)
  refine ⟨⟨o.smul m.1.le, ?_⟩, kernel_le C ok (o.smul m.1.le) fun z => mul_le_of_le_one_left (o.nonneg z) m.2.le⟩
  rw [smul_bar]
  exact bdl_K_bar_of_mass_lt_one C (mul_nonneg m.1.le ok.nonneg) (by rw [← smul_bar, mass_smul, mass_profile ok]; nlinarith [m.1, m.2])

theorem sum_thinner (f : Strip.Family s F) (t : ℝ) : ∑ i ∈ s, mass (t • profile (F i)) = t * ∑ i ∈ s, (F i).mass := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i m => by rw [mass_smul, mass_profile (f.ok i m)]

theorem rk_kernel [Gentle C] (good : p ∈ C.good) (f : Strip.Family s F) (a0 : 0 ≤ a) (l : a + ∑ i ∈ s, (F i).mass ≤ 1) :
    rk ((s.inf fun i => kernel C (F i)) ⊓ power C p a) = 1 - a - ∑ i ∈ s, (F i).mass := by
  classical
  have n i m := strip_nonneg (f.ok i m)
  have n' := Finset.sum_nonneg n
  apply le_antisymm
  · refine le_sub_comm.1 (le_of_forall_lt_one fun t m => ?_)
    have thin (i : s) := thinner C (f.ok i i.2) m (by linarith [Finset.single_le_sum n i.2])
    have e : ∑ i : s, mass (t • profile (F i)) = _ := (Finset.sum_coe_sort s fun i => mass (t • profile (F i))).trans (sum_thinner f t)
    have lt : t * ∑ i ∈ s, (F i).mass < 1 := by nlinarith [m.1, m.2]
    have P : C.Profiles fun i : s => t • profile (F i) := ⟨fun i => (thin i).1.1, fun i => (C.bdl_K (thin i).1.1 (by
      rw [mass_smul, mass_profile (f.ok i i.2), Nat.cast_one]; nlinarith [Finset.single_le_sum n i.2, m.1])).1 (thin i).1.2,
      fun {i j z} x y => Subtype.ext (disjoint_profile f t i i.2 j j.2 z x.ne' y.ne')⟩
    have K := P.K_sum (w := 1) (s := .univ) (by rwa [e, Nat.cast_one])
    rw [← P.mass_sum] at e
    have r := rk_inf_power good (P.isOpen_sum .univ) (e ▸ lt) (K ▸ Class.finsetInf _ fun i _ => (thin i).1.2) a0 (by rw [e]; nlinarith [m.2])
    rw [le_sub_comm, ← e, ← r, K]
    exact rk_mono (inf_le_inf_right _ (Finset.le_inf fun i _ => (Finset.inf_le i.2).trans (thin i).2))
  · have r := rk_power good a0 (by linarith)
    have ok := f.ok
    clear l n n' f
    induction s using Finset.induction with
    | empty => simp [r]
    | insert i s out ih =>
      have k := ok i (by simp)
      have : 1 - (F i).mass ≤ rk (kernel C (F i)) := by
        unfold kernel; split
        · rw [rk_K (isOpen_bar k.nonneg) (by rwa [mass_profile k]), mass_profile k]
        · rw [rk_bot]; linarith
      rw [Finset.sum_insert out, Finset.inf_insert, inf_assoc]
      specialize ih fun j m => ok j (by simp [m])
      generalize (s.inf fun i => kernel C (F i)) ⊓ power C p a = X at ih
      linarith [rk_sup_add_inf (kernel C (F i)) X, rk_le_one (kernel C (F i) ⊔ X)]

theorem cost_exists_eht_kernel_le [Gentle C] : ∃ c ≥ (1 : ℝ), ∀ {B : Strip Z.ker}, B.Ok → B.lo < B.hi → B.h ≤ 1 →
    Flag.extendedHeight (kernel C B) ≤ .ofReal (B.mass * exp B.lo * (1 + c * (B.hi - B.lo + B.h * log (2 / (B.hi - B.lo))))) := by
  obtain ⟨c, k⟩ := Gentle.out (C := C)
  refine ⟨max c 2, le_max_of_le_right one_le_two, fun {B} ok lt h1 => ?_⟩
  rw [kernel_eq C ok (by linarith)]
  obtain z | h0 := ok.nonneg.eq_or_lt
  · simp [profile, ← z, C.K_zero, Flag.extendedHeight, Class.top, Degrees.ht_top]
  have m := mass_profile ok ▸ strip_lt ok (by linarith)
  have o : IsOpenProfile (profile B) := isOpen_bar ok.nonneg
  have i := sub_pos.2 lt
  rw [Flag.extendedHeight, ite_eq_left (bdl_K_bar_of_mass_lt_one C ok.nonneg m)]
  refine ENNReal.ofReal_le_ofReal ((C.ht_K_le o (by simpa) (C.energy_clopen _ _ h0 (isClopen_colour _))).trans ?_)
  have e := k B.σ B.lo B.h h0 _ ⟨i, ok.short⟩
  have up : comass (profile B) ≤ exp B.lo * exp (B.hi - B.lo) * mass (profile B) := by
    rw [mass, ← integral_const_mul, ← exp_add, add_sub_cancel]
    refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (exp_pos _).le (o.nonneg z)) (o.profile.integrable.const_mul _) (.of_forall fun z => ?_)
    by_cases e : profile B z = 0
    · simp only [e, mul_zero, le_rfl]
    · exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (mem_bar e).1.2.le) (o.nonneg z)
  have x := (le_abs_self _).trans (abs_exp_sub_one_le (x := B.hi - B.lo) (by rw [abs_of_pos i]; linarith [ok.short]))
  have y := mul_nonneg ok.nonneg (log_nonneg ((one_le_div i).2 (show B.hi - B.lo ≤ 2 by linarith [ok.short])))
  rw [abs_of_pos i] at x; rw [add_sub_cancel] at e; rw [mass_profile ok] at e up; rw [Nat.cast_one, div_one]
  have := mul_le_mul_of_nonneg_left (add_le_add (x.trans (mul_le_mul_of_nonneg_right (le_max_right c 2) i.le))
    (mul_le_mul_of_nonneg_right (le_max_left c 2) y)) (mul_nonneg (strip_nonneg ok) (exp_pos B.lo).le)
  linarith

variable {C} in
theorem At.onto_kernel [Gentle C] {v} (k : At C p v) (f : Strip.Family s F) (m : a ∈ Icc 0 1)
    (w : ∀ i ∈ s, ξ ≤ (F i).lo ∧ (F i).hi ≤ ξ + log p ∧ a + (F i).h * log p ≤ 1) :
    ∑ i ∈ s, (F i).mass ≤ exc (val v (power C p a)) (s.inf fun i => val v (kernel C (F i) ⊓ power C p a)) := by
  obtain z | pos := le_or_gt (∑ i ∈ s, (F i).mass) 0
  · exact z.trans (exc_nonneg ..)
  have a1 := sub_nonneg.2 m.2
  have le : ∑ i ∈ s, (F i).mass ≤ 1 - a := by
    have int i (m : i ∈ s) : Integrable (profile (F i)) := (isOpen_bar (f.ok i m).nonneg).profile.integrable
    rw [← mass_whole (Z := Z) (p := p) (ξ := ξ) a1, ← Finset.sum_congr rfl fun i m => mass_profile (f.ok i m)]
    refine (integral_finsetSum s int).ge.trans (integral_mono (integrable_finsetSum s int) (isOpenProfile_band₂ a1).profile.integrable fun z => ?_)
    by_cases e : ∑ i ∈ s, profile (F i) z = 0
    · exact e.trans_le ((isOpenProfile_band₂ a1).nonneg z)
    obtain ⟨i, mi, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
    refine (Finset.sum_eq_single_of_mem i mi fun j mj => not_imp_comm.1 fun n => disjoint_profile f 1 j mj i mi z (by simpa) (by simpa)).trans_le ?_
    exact bar_mono (div_nonneg a1 (log_prime_pos p).le) ((le_div_iff₀ (log_prime_pos p)).2 (by linarith [(w i mi).2.2])) (w i mi).1 (w i mi).2.1 (subset_univ _) z
  refine le_of_forall_lt_one fun t n => ?_
  have thin i mi := thinner C (f.ok i mi) n (strip_lt (f.ok i mi) (lt_two (p := p) (by linarith [(w i mi).2.2, m.1]))).le
  rw [← sum_thinner f, ← k.onto (ξ := ξ) s m.1 (fun i m => (thin i m).1) (fun i m z ne => ?_) (disjoint_profile f t) (by rw [sum_thinner f]; nlinarith [n.2])]
  · exact excess_mono₃ le_rfl (Finset.inf_mono_fun fun i m => (val v).mono (inf_le_inf_right _ (thin i m).2))
  · have := (mem_bar (right_ne_zero_of_mul ne)).1
    exact ⟨(w i m).1.trans_lt this.1, this.2.trans_le (w i m).2.1⟩

end

theorem exists_square [Integers.Large L] [GaloisCurveConstruction.Saturated L] {Θ : Integers.Theta L} {N : Integers.Cover Θ Z} {C : FullCurve Θ.primes Z} [C.Sharp]
    [Gentle C] (b : C.BelongsTo N) (spread : GaloisCurveConstruction.Spread Θ Θ.primes) :
    ∃ K : Av.Cells Θ.primes Z.ker, K.Split = ChebotarevSplittingField.Splits C ∧ Nonempty (Av.Square K) := by
  have one {p : Nat.Primes} (s : ChebotarevSplittingField.Splits C p) : ∀ᵐ v ∂placesOver Θ.primes p, colour (C.frob (p, v)) = 1 := s.2.2.mono fun _ e => Subtype.ext e
  choose! cell c h using fun (p : Nat.Primes) (s : ChebotarevSplittingField.Splits C p) => exists_isSplitting (p := p) b s.2.1 (one s) spread
  obtain ⟨cost, le, ht⟩ := cost_exists_eht_kernel_le C
  refine ⟨⟨ChebotarevSplittingField.Splits C, fun s => s.1, cell, fun γ s => (h _ s).isPart γ, fun γ s => (h _ s).law γ⟩, rfl, ⟨{
    Good p := ∃ h : p.Prime, ⟨p, h⟩ ∈ C.good, prime g := g.1, eventually_good := ?_, good_of_split s := ⟨s.1, s.2.1⟩, share := ChebotarevSplittingField.share C
    ord := power C, anti_ord g := (antitone_power g.2).antitoneOn _, neutral_ord g a _ := neutral_power g.2 a, rk_ord g _ m := rk_power g.2 m.1 m.2
    curve := c, anti_curve γ s := ((h _ s).anti γ).mono Ioo_subset_Ico_self, neutral_curve γ s a _ := (h _ s).neutral γ a
    rk_curve γ s a m := ((h _ s).rk_eq γ a (Ioo_subset_Ico_self m)).ge
    ker := kernel C, ker_anti {B B'} ok ok' e lo hi l := ?_, rk_ker g := rk_kernel C g.2, cost, cost_one_le_constant := le, ht_ker := ht
    far S B ε ok l ε0 := ?_, frob p v := .mulRight (colour (C.frob (p, v))), frob_split s := (one s).mono fun v e => by simp [e]
    generate S f c k ξ σ := ?_, vanish {p B a a' Δ} g ok a0 _ a1 d0 l := ?_, curve_vanish {p} γ B a Δ s ok m d0 l := ?_
    onto g f m w := (ae_at g.2).mono fun _ k => k.onto_kernel f m w, cross {p B a} σ g ok a0 l := ?_, measurableSet_frob φ _ := ?_ }⟩⟩
  · obtain ⟨n, l⟩ := (C.eventually_good.image Subtype.val).bddAbove
    exact (eventually_gt_atTop n).mono fun p lt q => ⟨q, by_contra fun m => lt.not_ge (l ⟨⟨p, q⟩, m, rfl⟩)⟩
  · have l : profile B' ≤ profile B := bar_mono ok.nonneg l lo hi (by rw [e])
    by_cases m : B'.mass < 1
    · exact (kernel_le C ok (isOpen_bar ok'.nonneg) l).trans (ite_eq_left m).ge
    · have := mass_mono (isOpen_bar ok'.nonneg).profile (isOpen_bar ok.nonneg).profile l
      rw [mass_profile ok, mass_profile ok'] at this
      exact (ite_eq_right (mt this.trans_lt m)).trans_le bot_le
  · obtain ⟨δ, δ0, k⟩ := ChebotarevSplittingField.far_strip C S ok l ε0
    refine ⟨min δ 1, by positivity, fun B' ok' i j x y => ?_⟩
    rw [le_min_iff] at i j y
    simpa only [kernel_eq C ok (by linarith), kernel_eq C ok' (by linarith), stripOf_eq, add_sub_cancel] using
      k B' ok' i.1 j.1 ((inv_anti₀ (by positivity) (min_le_left ..)).trans x) y.1
  · simpa [Z.mem_ker.1 σ.2] using ChebotarevSplittingField.generate C S (f := fun z => f (Z.pos z) (colour z)) (fun p g => k p ⟨p.2, g⟩)
      ((continuous_prod_of_discrete_right (f := fun x : ℝ × Z.ker => f x.1 x.2) |>.2 c).comp (Z.continuous_pos.prodMk (Z.continuous_phase.subtype_mk _)))
      (fun p _ _ v e z => by simpa [C.pos_frob] using e (Z.pos z) (colour z)) (Z.real ξ * σ)
  · have lt := pos_of_mul_pos_left (d0.trans l) (exp_pos _).le
    filter_upwards [ae_at (p := p) g.2] with v k
    have q := mul_pos d0 k.lies.pos
    rw [k.lies.regular.reductionLE_iff_redAt_le q, ← excess_eq_zero₂, ← ex_pos q, kernel_eq C ok (lt_two (p := p) (by linarith))]
    exact k.vanish a0 ok.nonneg ok.le (by linarith [ok.short, half_lt_log p]) (by linarith) a1 (mul_le_mul_of_nonneg_right l.le k.lies.pos.le)
  · have lt := pos_of_mul_pos_left (d0.trans l) (exp_pos _).le
    rw [kernel_eq C ok (lt_two (p := p) (by linarith [m.2]))]
    exact (h p s).vanish γ B.σ ok.nonneg ok.le (by linarith [ok.short, half_lt_log p]) m.2 d0 l.le
  · have lt := lt_two (p := p) (h := B.h) (by linarith)
    filter_upwards [ae_at (p := p) g.2] with v k e
    rw [kernel_eq C ok lt, kernel_eq C (B := ⟨B.lo + log p, B.hi + log p, B.h, σ⟩) ⟨by simpa using ok.le, by simpa using ok.short, ok.nonneg⟩ lt, ← e]
    exact k.cross a0 ok.nonneg ok.le (by linarith [ok.short, half_lt_log p]) l B.σ
  · exact C.measurable_frob.comp measurable_prodMk_left (isClopen_colour {σ | Equiv.mulRight σ = φ}).2.measurableSet

end FiniteCoverTheory.DivisibilityMarkings.Surf
