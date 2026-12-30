import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CutoffMomentBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

section places
variable {B : Places}

def Sup (Y : ℝ) (a : B.P → ℂ) : Prop := ∀ p, Y < nm p → a p = 0
def GaussianExponential (l a : B.P → ℂ) : ℂ := exp (∑' p, a p * l p - pr a a / 2)

variable (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.HasBoundedNormMultiplicity)
include hM hB

theorem two_le_placeNorm₂ (p : B.P) : 2 ≤ nm p := ((hM B hB).1 p).2.2.2
theorem bar_bar (p : B.P) : bar (bar p) = p := ((hM B hB).1 p).1
theorem placeNorm_bar₃ (p : B.P) : nm (bar p) = nm p := ((hM B hB).1 p).2.1
theorem place_bar₇ (p : B.P) : pl (bar p) = pl p := ((hM B hB).1 p).2.2.1
theorem len_add (μ μ' : B.P →₀ ℕ) : len (μ + μ') = len μ * len μ' := ((hM B hB).2.2.2.1 μ μ').1
theorem one_le_len (μ : B.P →₀ ℕ) : (1 : ℝ) ≤ len μ := by
  exact_mod_cast ((hM B hB).2.2.2.1 μ μ).2.1
theorem mono_add (μ μ' : B.P →₀ ℕ) (a : B.P → ℂ) : mono a (μ + μ') = mono a μ * mono a μ' :=
  ((hM B hB).2.2.2.1 μ μ').2.2 a
theorem pr_comm₂ (a a' : B.P → ℂ) : pr a a' = pr a' a := (hM B hB).2.2.2.2.2.1 a a'

omit hM in
theorem countable_P : Countable B.P := by
  obtain ⟨M, hM'⟩ := hB.2
  have : (Set.univ : Set B.P) = ⋃ m : ℕ, {p | nm p = m} := by ext p; simp
  exact Set.countable_univ_iff.1 (this ▸ Set.countable_iUnion fun m => (hM' m).1.countable)

theorem finite_setOf_nm_le (Y : ℝ) : {p : B.P | (nm p : ℝ) ≤ Y}.Finite := ((hM B hB).2.1 Y).1

def below (Y : ℝ) : Finset B.P := (finite_setOf_nm_le hM hB Y).toFinset

theorem not_below {Y : ℝ} {p : B.P} (h : p ∉ below hM hB Y) : Y < nm p := by
  simpa [below, Set.Finite.mem_toFinset] using h

theorem sh_sh (a : B.P → ℂ) (u v : ℂ) : sh (sh a u) v = sh a (u + v) := by
  funext p
  have : (nm p : ℂ) ≠ 0 := by
    have := two_le_placeNorm₂ hM hB p
    exact_mod_cast (by omega : nm p ≠ 0)
  simp only [sh, mul_assoc, ← cpow_add _ _ this, neg_add]

theorem st_sh (a : B.P → ℂ) (u : ℂ) : st (sh a u) = sh (st a) (conj u) := by
  funext p
  simp only [st, sh, map_mul, placeNorm_bar₃ hM hB p]
  congr 1
  rw [← map_neg, Complex.cpow_conj _ _ (by simp [Complex.natCast_arg, Real.pi_ne_zero.symm])]
  simp

omit hM hB in
theorem sh_add (a b : B.P → ℂ) (u : ℂ) : sh (a + b) u = sh a u + sh b u := by
  funext p; simp [sh, add_mul]
omit hM hB in
theorem sh_neg (a : B.P → ℂ) (u : ℂ) : sh (-a) u = -sh a u := by funext p; simp [sh]
omit hM hB in
theorem sh_smul (s : ℂ) (a : B.P → ℂ) (u : ℂ) : sh (s • a) u = s • sh a u := by
  funext p; simp [sh, mul_assoc]
omit hM hB in
theorem sh_zero (u : ℂ) : sh (0 : B.P → ℂ) u = 0 := by funext p; simp [sh]

def barEquiv₂ : B.P ≃ B.P := ⟨bar, bar, bar_bar hM hB, bar_bar hM hB⟩

theorem conj_dataPairing (a a' : B.P → ℂ) : conj (pr a a') = pr (st a) (st a') := by
  simp only [pr, Complex.conj_tsum]
  rw [← (barEquiv₂ hM hB).tsum_eq fun p => conj (a p * a' (bar p))]
  exact tsum_congr fun p => by simp [st, barEquiv₂, map_mul]

theorem conj_gaussianExponential (l a : B.P → ℂ) (hl : ∀ p, conj (l p) = l (bar p)) :
    conj (GaussianExponential l a) = GaussianExponential l (st a) := by
  unfold GaussianExponential
  rw [← Complex.exp_conj, map_sub, map_div₀, conj_dataPairing hM hB, Complex.conj_tsum,
    ← (barEquiv₂ hM hB).tsum_eq fun p => conj (a p * l p)]
  congr 2
  · exact tsum_congr fun p => by simp [st, barEquiv₂, map_mul, hl, bar_bar hM hB]
  · simp [map_ofNat]

theorem dataPairing_eq_sum {Y : ℝ} {a : B.P → ℂ} (ha : Sup Y a) (a' : B.P → ℂ) :
    pr a a' = ∑ p ∈ below hM hB Y, a p * a' (bar p) :=
  tsum_eq_sum fun p hp => by rw [ha p (not_below hM hB hp), zero_mul]

theorem dot_eq_sum {Y : ℝ} {a : B.P → ℂ} (ha : Sup Y a) (l : B.P → ℂ) :
    ∑' p, a p * l p = ∑ p ∈ below hM hB Y, a p * l p :=
  tsum_eq_sum fun p hp => by rw [ha p (not_below hM hB hp), zero_mul]

theorem Vv_mul_Vv_eq_exp_mul_Vv_add {Y : ℝ} {a a' : B.P → ℂ} (ha : Sup Y a) (ha' : Sup Y a') (l : B.P → ℂ) :
    GaussianExponential l a * GaussianExponential l a' = exp (pr a a') * GaussianExponential l (a + a') := by
  have hs : Sup Y (a + a') := fun p hp => by simp [ha p hp, ha' p hp]
  unfold GaussianExponential
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have e := pr_comm₂ hM hB a a'
  rw [dataPairing_eq_sum hM hB ha, dataPairing_eq_sum hM hB ha'] at e
  rw [dot_eq_sum hM hB hs]
  simp only [dataPairing_eq_sum hM hB hs, dataPairing_eq_sum hM hB ha, dataPairing_eq_sum hM hB ha',
    dot_eq_sum hM hB ha, dot_eq_sum hM hB ha', Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]
  linear_combination -e / 2

omit hM hB in
theorem exp_neg_tsum_add_half_pairing (l a : B.P → ℂ) :
    exp (-(∑' p, a p * l p) + pr a a / 2) = exp (pr a a) * GaussianExponential l (-a) := by
  unfold GaussianExponential
  rw [← Complex.exp_add]
  congr 1
  have : pr (-a) (-a) = pr a a := by simp [pr]
  rw [this]
  simp only [Pi.neg_apply, neg_mul, tsum_neg]
  ring

theorem mono_part (Y : ℝ) (a : B.P → ℂ) (μ : B.P →₀ ℕ) :
    mono (part 0 Y a) μ = if ∀ p ∈ μ.support, (nm p : ℝ) ≤ Y then mono a μ else 0 := by
  split_ifs with h
  · refine Finset.prod_congr rfl fun p hp => ?_
    have := two_le_placeNorm₂ hM hB p
    simp only [part]
    rw [if_pos ⟨by exact_mod_cast (by omega : 0 < nm p), h p hp⟩]
  · simp only [not_forall, not_le] at h
    obtain ⟨p, hp, hY⟩ := h
    refine Finset.prod_eq_zero hp ?_
    simp only [part]
    rw [if_neg fun hh => not_le.2 hY hh.2, zero_pow (Finsupp.mem_support_iff.1 hp)]

theorem mono_part_of_le {Y : ℝ} (a : B.P → ℂ) {μ : B.P →₀ ℕ} (h : (len μ : ℝ) ≤ Y) :
    mono (part 0 Y a) μ = mono a μ := by
  rw [mono_part hM hB, if_pos]
  intro p hp
  refine le_trans ?_ h
  have h1 : nm p ≤ nm p ^ μ p :=
    Nat.le_self_pow (Finsupp.mem_support_iff.1 hp) _
  have h2 : nm p ^ μ p ≤ len μ :=
    Finset.single_le_prod' (f := fun q => nm q ^ μ q) (fun q _ => Nat.one_le_pow _ _
      (by have := two_le_placeNorm₂ hM hB q; omega)) hp
  exact_mod_cast h1.trans h2

omit hM hB in
theorem sup_part (Y : ℝ) (a : B.P → ℂ) : Sup Y (part 0 Y a) := fun p hp => by
  simp [part, not_le.2 hp]

end places

section tame
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def T1 (d : B.P → ℂ) : Prop := d = W.φ ∨ d = st W.φ ∨ ∃ π, W.Pool c i π ∧ d = W.dat π
def IsShiftedTame (nB : ℕ) (a : B.P → ℂ) : Prop := ∃ a₀, ArtinGalois.A6.Tame W c i nB a₀ ∧ a = sh a₀ (W.ι i : ℂ)
def lz (e₂ : ℝ) (z : W.Pt i) : B.P → ℂ := fun p => W.x i p z.2 - ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z

variable {W c i}

theorem tame_mono {n n' : ℕ} {a : B.P → ℂ} (h : ArtinGalois.A6.Tame W c i n a) (hn : n ≤ n') :
    ArtinGalois.A6.Tame W c i n' a := by
  obtain ⟨m, s, d, u, J, hm, rest⟩ := h
  exact ⟨m, s, d, u, J, hm.trans hn, rest⟩

theorem tame_zero (n : ℕ) : ArtinGalois.A6.Tame W c i n 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun k => k.elim0, by funext p; simp⟩

theorem tame_single {d : B.P → ℂ} (hd : T1 W c i d) {u : ℂ} (hu : 0 ≤ u.re) :
    ArtinGalois.A6.Tame W c i 1 (sh d u) :=
  ⟨1, fun _ => 1, fun _ => d, fun _ => u, fun _ => Set.univ, le_rfl,
    fun _ => ⟨Or.inl rfl, hu, Set.ordConnected_univ, hd⟩, by funext p; simp⟩

theorem tame_add {n n' : ℕ} {a a' : B.P → ℂ} (h : ArtinGalois.A6.Tame W c i n a)
    (h' : ArtinGalois.A6.Tame W c i n' a') : ArtinGalois.A6.Tame W c i (n + n') (a + a') := by
  obtain ⟨m, s, d, u, J, hm, hk, rfl⟩ := h
  obtain ⟨m', s', d', u', J', hm', hk', rfl⟩ := h'
  refine ⟨m + m', Fin.append s s', Fin.append d d', Fin.append u u', Fin.append J J',
    Nat.add_le_add hm hm', fun k => ?_, ?_⟩
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [Fin.append_left] using hk k
    · simpa only [Fin.append_right] using hk' k
  · funext p
    simp only [Pi.add_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem tame_neg {n : ℕ} {a : B.P → ℂ} (h : ArtinGalois.A6.Tame W c i n a) : ArtinGalois.A6.Tame W c i n (-a) := by
  obtain ⟨m, s, d, u, J, hm, hk, rfl⟩ := h
  refine ⟨m, fun k => -s k, d, u, J, hm, fun k => ⟨?_, (hk k).2⟩, ?_⟩
  · rcases (hk k).1 with h | h <;> simp [h]
  · funext p
    simp only [Pi.neg_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

theorem tame_part (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {n : ℕ} {a : B.P → ℂ}
    (h : ArtinGalois.A6.Tame W c i n a) (Y : ℝ) : ArtinGalois.A6.Tame W c i n (part 0 Y a) := by
  obtain ⟨m, s, d, u, J, hm, hk, rfl⟩ := h
  refine ⟨m, s, d, u, fun k => J k ∩ Set.Iic Y, hm,
    fun k => ⟨(hk k).1, (hk k).2.1, (hk k).2.2.1.inter Set.ordConnected_Iic, (hk k).2.2.2⟩, ?_⟩
  funext p
  have := two_le_placeNorm₂ hM hB p
  simp only [part, show (0 : ℝ) < nm p by exact_mod_cast (by omega : 0 < nm p), true_and,
    Set.mem_inter_iff, Set.mem_Iic]
  split_ifs with hY <;> simp [hY]

theorem tame_sh (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) {n : ℕ} {a : B.P → ℂ}
    (h : ArtinGalois.A6.Tame W c i n a) {v : ℂ} (hv : 0 ≤ v.re) : ArtinGalois.A6.Tame W c i n (sh a v) := by
  obtain ⟨m, s, d, u, J, hm, hk, rfl⟩ := h
  refine ⟨m, s, d, fun k => u k + v, J, hm,
    fun k => ⟨(hk k).1, by have := (hk k).2.1; simp only [Complex.add_re]; linarith, (hk k).2.2⟩, ?_⟩
  funext p
  show (∑ k, _) * _ = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [mul_assoc]; exact congrArg (s k * ·) (congrFun (sh_sh hM hB (d k) (u k) v) p)
  · simp

theorem T1_st (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c) {d : B.P → ℂ} (hd : T1 W c i d) :
    T1 W c i (st d) := by
  have hss : ∀ a : B.P → ℂ, st (st a) = a := fun a => funext fun p => by simp [st, bar_bar hM hW.pl]
  rcases hd with rfl | rfl | ⟨π, hπ, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (hss _)
  · obtain ⟨-, hr, hc, hd⟩ := hW.a4.star π
    refine Or.inr (Or.inr ⟨B.star π, ⟨by rw [hr]; exact hπ.1, by rw [hc]; exact hπ.2⟩, ?_⟩)
    funext p
    simp only [TowerWithFamilies.dat, hd, st, off, place_bar₇ hM hW.pl]
    split_ifs <;> simp

theorem tame_st (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c) {n : ℕ} {a : B.P → ℂ}
    (h : ArtinGalois.A6.Tame W c i n a) : ArtinGalois.A6.Tame W c i n (st a) := by
  obtain ⟨m, s, d, u, J, hm, hk, rfl⟩ := h
  refine ⟨m, s, fun k => st (d k), fun k => conj (u k), J, hm,
    fun k => ⟨(hk k).1, by simpa using (hk k).2.1, (hk k).2.2.1, T1_st hM hW (hk k).2.2.2⟩, ?_⟩
  funext p
  show conj (∑ k, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [placeNorm_bar₃ hM hW.pl p]
  split_ifs
  · rw [map_mul, ← congrFun (st_sh hM hW.pl (d k) (u k)) p]
    rcases (hk k).1 with h | h <;> simp [h, st]
  · simp

theorem isShiftedTame_zero (n : ℕ) : IsShiftedTame W c i n 0 := ⟨0, tame_zero n, (sh_zero _).symm⟩
theorem isShiftedTame_mono {n n' : ℕ} {a : B.P → ℂ} (h : IsShiftedTame W c i n a) (hn : n ≤ n') : IsShiftedTame W c i n' a :=
  h.imp fun _ h => ⟨tame_mono h.1 hn, h.2⟩
theorem isShiftedTame_add {n n' : ℕ} {a a' : B.P → ℂ} (h : IsShiftedTame W c i n a) (h' : IsShiftedTame W c i n' a') :
    IsShiftedTame W c i (n + n') (a + a') := by
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨b', hb', rfl⟩ := h'
  exact ⟨b + b', tame_add hb hb', (sh_add _ _ _).symm⟩
theorem isShiftedTame_neg {n : ℕ} {a : B.P → ℂ} (h : IsShiftedTame W c i n a) : IsShiftedTame W c i n (-a) := by
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨-b, tame_neg hb, (sh_neg _ _).symm⟩
theorem isShiftedTame_sum {h n : ℕ} (f : Fin h → B.P → ℂ) (hf : ∀ k, IsShiftedTame W c i n (f k)) :
    IsShiftedTame W c i (h * n) (∑ k, f k) := by
  induction h with
  | zero => simpa using isShiftedTame_zero (W := W) (c := c) (i := i) 0
  | succ h ih =>
    rw [Fin.sum_univ_castSucc, Nat.succ_mul]
    exact isShiftedTame_add (ih _ fun k => hf _) (hf _)

variable (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c)
include hM hW

theorem isShiftedTame_one_shift {d : B.P → ℂ} (hd : T1 W c i d) {u : ℂ} (hu : W.ι i ≤ u.re) :
    IsShiftedTame W c i 1 (sh d u) :=
  ⟨sh d (u - W.ι i), tame_single hd (by simp; linarith), by rw [sh_sh hM hW.pl]; simp⟩

theorem isShiftedTame_st {n : ℕ} {a : B.P → ℂ} (h : IsShiftedTame W c i n a) : IsShiftedTame W c i n (st a) := by
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨st b, tame_st hM hW hb, by rw [st_sh hM hW.pl, Complex.conj_ofReal]⟩

theorem isShiftedTame_part {n : ℕ} {a : B.P → ℂ} (h : IsShiftedTame W c i n a) (Y : ℝ) : IsShiftedTame W c i n (part 0 Y a) := by
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨part 0 Y b, tame_part hM hW.pl hb Y, funext fun p => by simp only [part, sh]; split_ifs <;> simp⟩

theorem tame_of_isShiftedTame {n : ℕ} {a : B.P → ℂ} (h : IsShiftedTame W c i n a) (hi : 0 ≤ W.ι i) :
    ArtinGalois.A6.Tame W c i n a := by
  obtain ⟨b, hb, rfl⟩ := h
  exact tame_sh hM hW.pl hb (by simpa using hi)

omit hM hW in
theorem norm_exp_pr_le_of_isShiftedTame {n : ℕ} {K : ℝ}
    (hK : ∀ a a', ArtinGalois.A6.Tame W c i n a → ArtinGalois.A6.Tame W c i n a' → ∀ z : ℂ, W.ι i ≤ z.re →
      ‖D (sh a z) a'‖ ≤ K)
    {a a' : B.P → ℂ} (h : IsShiftedTame W c i n a) (h' : ArtinGalois.A6.Tame W c i n a') : ‖exp (pr a a')‖ ≤ K := by
  obtain ⟨b, hb, rfl⟩ := h
  exact hK b a' hb h' _ (by simp)

end tame
end ArtinGaloisProofs.CutoffMomentBound
