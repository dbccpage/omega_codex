import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.BoundedHeightRelations

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers.Room

open GaussianFoundations GaussianFoundations.Laurent Filter Topology Set
open QuaternionForms hiding len
open Grand.Variety (ev od tens tens_subset mul_mem_tens finite_tens tens_one image_tens)
open Submodule (subset_span span_le)
open scoped ENNReal Pointwise

variable {R : Type} [OpField R] {M : Room R} {B X Y Z g : Set R} {H θ ε D K s t v : ℝ}

theorem size_le_len (z : Z ⊆ M.sec D) (p : 0 < D + t) : M.size Z t ≤ M.len (D + t) :=
  ENNReal.toReal_le_of_le_ofReal (by have := M.vol_pos; positivity) ((M.G.mono_left (M.mul_le z t)).trans (M.len_eq p).le)

theorem size_tens_one (f : Z.Finite) : M.size (tens Z 1) t = M.size Z t := tens_one (S := Z) ▸ M.size_move _ f

theorem HasVolume.long (h : M.HasVolume K D s X v) (f : X.Finite) : Tendsto (fun m => M.size (M.long m X) s) atTop (𝓝 v) := by
  simpa [pow, size_tens_one (long_finite f _)] using h.tendsto one_ne_zero

theorem gap_tens (f : B.Finite) : M.G (M.mul (tens B Y) s) (M.mul (tens B Z) t) ≤ B.ncard * M.G (M.mul (od '' Y) s) (M.mul (od '' Z) t) := by
  have := f.fintype
  refine (M.G.mono_left (X' := ⨆ b : B, (M.mul (od '' Y) s).map (M.act (ev b))) ?_).trans ((M.G.iSup_le_sum ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun b _ => (M.G.anti_right ?_).trans (M.G.map_le _ _ (M.mul (od '' Z) t))).trans (by simp)))
  · refine M.mul_le_iff.2 fun z m ξ x => ?_
    obtain ⟨b, i, y, j, rfl⟩ := Grand.Variety.mem_tens.1 m
    exact Submodule.mem_iSup_of_mem ⟨b, i⟩ ⟨_, M.mem_mul (mem_image_of_mem od j) x, (mul_smul ..).symm⟩
  · exact M.map_mul.trans_le (M.mul_mono (by rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact mul_mem_tens b.2 m) le_rfl)

theorem exists_small {f : ℝ → ℝ} (p : 0 < ε) (c : Continuous f := by fun_prop) (z : f 0 = 0 := by simp) : ∃ η > 0, f η < ε :=
  ((c.tendsto 0).eventually_lt_const (z.trans_lt p)).exists_gt

namespace Contacts

variable {C : M.Contacts}

theorem exists_best (pK : 0 < K) (pt : 0 < t) (ps : 0 < s) (vols : ∀ X : Set R, X.Finite → X ⊆ M.sec t → (∃ u ∈ X, IsUnit u) → ∃ v, M.HasVolume K t s X v)
    (unit : ∀ ε > 0, ∃ u ∈ M.sec t, IsUnit u ∧ C.Near H θ ε {u}) : ∃ Φ, ∀ η > 0,
      (∃ ε > 0, ∀ Z : Set R, Z ⊆ M.sec t → C.Near H (θ - ε) ε Z → M.size Z s ≤ Φ + η) ∧
      ∀ ε > 0, ∃ (X : Set R) (v : ℝ), X.Finite ∧ X ⊆ M.sec t ∧ C.Near H (θ - ε) ε X ∧ M.HasVolume K t s X v ∧ Φ - η < v := by
  have pv := M.vol_pos
  let V := {x | ∀ ε > 0, ∃ (X : Set R) (v : ℝ), X.Finite ∧ X ⊆ M.sec t ∧ (∃ u ∈ X, IsUnit u) ∧ C.Near H (θ - ε) ε X ∧ M.HasVolume K t s X v ∧ x ≤ v}
  have mem {X : Set R} {v} (f : X.Finite) (x : X ⊆ M.sec t) (u : ∃ u ∈ X, IsUnit u) (h : M.HasVolume K t s X v) : v ∈ Icc (M.len s) (M.len (t + s)) :=
    isClosed_Icc.mem_of_tendsto (h.long f) <| (eventually_ne_atTop 0).mono fun m ne =>
      ⟨M.len_le_size (long_subset _ x ne) ps (long_unit u m), size_le_len (long_subset _ x ne) (add_pos pt ps)⟩
  have ne : V.Nonempty := ⟨M.len s, fun ε p => by
    obtain ⟨u, m, i, n⟩ := unit ε p
    obtain ⟨v, h⟩ := vols {u} (by simp) (by simpa) (by simpa)
    exact ⟨{u}, v, by simp, by simpa, by simpa, n.mono le_rfl (by linarith) le_rfl, h, (mem (by simp) (by simpa) (by simpa) h).1⟩⟩
  have bdd : BddAbove V := ⟨_, fun _ m => let ⟨_, _, f, x, u, _, h, l⟩ := m 1 one_pos; l.trans (mem f x u h).2⟩
  refine ⟨sSup V, fun η p => ⟨?_, fun ε q => ?_⟩⟩
  · obtain ⟨e, q, small⟩ := exists_small (f := fun e => e + K * (M.len (t + s) / M.len s) * (2 * e)) p
    have no := notMem_of_csSup_lt (lt_add_of_pos_right _ q) bdd
    obtain ⟨x, m, big⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ q)
    generalize sSup V = Φ at no big
    simp only [V, mem_ofPred] at no
    push Not at no
    obtain ⟨ε, pos, top⟩ := no
    obtain ⟨δ, long, z, l⟩ := ((C.eventually_long (sub_lt_self θ pos)).and (Ioo_mem_nhdsGT pos)).exists
    obtain ⟨X, v, f, sub, u, near, h, le⟩ := m δ z
    have lt := top X v f sub u (near.mono le_rfl (by linarith) l.le) h
    refine ⟨ε / 2, half_pos pos, fun Z z k => M.size_le z fun Y y fin => ?_⟩
    have := h.layer 0 fin (y.trans z) lt <| by
      filter_upwards [long near _ (half_pos pos), eventually_ne_atTop 0] with m near ne
      have a := (long_finite (M := M) f m).union fin
      have b := union_subset (long_subset _ sub ne) (y.trans z)
      have c : ∃ u ∈ M.long m X ∪ Y, IsUnit u := (long_unit u m).imp fun _ => And.imp_left .inl
      obtain ⟨w, h⟩ := vols _ a b c
      exact (h.long a).eventually_le_const (top _ w a b c ((near.union ((k.subset y).mono le_rfl (by linarith) le_rfl)).mono le_rfl le_rfl (by simp)) h)
    obtain ⟨m, bound, ne⟩ := (this.and (eventually_ne_atTop 0)).exists
    simp only [pow, size_tens_one ((long_finite f m).union fin), Nat.cast_zero, zero_add, one_mul, one_pow, div_one] at bound
    refine (M.size_mono (union_subset (long_subset _ sub ne) (y.trans z)) subset_union_right).trans (bound.trans ?_)
    have : K * (M.len (t + s) / v) * (Φ + e - v) ≤ K * (M.len (t + s) / M.len s) * (2 * e) := by
      gcongr ?_ * ?_
      · gcongr; exact (mem f sub u h).1
      · linarith
    linarith
  · obtain ⟨x, m, big⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ p)
    obtain ⟨X, v, f, sub, -, near, h, le⟩ := m ε q
    exact ⟨X, v, f, sub, near, h, big.trans_le le⟩

theorem eventually_size_le (H) (p : 0 < ε) : ∀ᶠ t in atTop, ∃ δ > 0, ∀ s > 0, ∀ Z : Set R, Z ⊆ M.sec t → C.Near H θ δ Z →
    M.size Z s ≤ M.len (t + s) - ((C.mult θ).toReal - ε) := by
  obtain l | l := lt_or_ge ((C.mult θ).toReal - ε) 0
  · exact (eventually_gt_atTop 0).mono fun t q => ⟨1, one_pos, fun s r Z z _ => by linarith [size_le_len z (add_pos q r)]⟩
  have := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg l).2 (sub_lt_self _ p)).trans_le (ENNReal.ofReal_toReal_le.trans (iInf_le _ H))
  simp only [least, lt_iSup_iff] at this
  obtain ⟨u, δ, q, big⟩ := this
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop u] with t pos le
  refine ⟨δ, q, fun s r Z z ⟨g, rel, sub⟩ => ?_⟩
  have := big.trans_le ((iInf₂_le g (rel.mono le_rfl (by linarith) le_rfl)).trans
    ((M.G.mono (M.Γ_mono (by linarith)) (M.le_ideal z sub)).trans (M.colength_eq z (add_pos pos r)).le))
  linarith [(ENNReal.ofReal_lt_ofReal_iff_of_nonneg l).1 this]

theorem exists_depths (fin : C.mult 1 ≠ ∞) (p : 0 < ε) : ∃ θ₀ θ, 1 / 2 < θ₀ ∧ θ₀ < θ ∧ θ < 1 ∧ C.mult θ < .ofReal ((C.mult θ₀).toReal + ε) := by
  have top {θ} (l : θ < 1) := ne_top_of_le_ne_top fin (C.mult_mono l.le)
  obtain ⟨_, ⟨θ₀, m, rfl⟩, big⟩ := exists_lt_of_lt_csSup ((nonempty_Ioo.2 one_half_lt_one).image fun θ => (C.mult θ).toReal) (sub_lt_self _ p)
  obtain ⟨θ, a, b⟩ := exists_between m.2
  refine ⟨θ₀, θ, m.1, a, b, (ENNReal.lt_ofReal_iff_toReal_lt (top b)).2 (lt_of_le_of_lt ?_ (sub_lt_iff_lt_add.1 big))⟩
  exact le_csSup ⟨_, forall_mem_image.2 fun _ m => ENNReal.toReal_mono fin (C.mult_mono m.2.le)⟩ ⟨θ, ⟨m.1.trans a, b⟩, rfl⟩

set_option maxHeartbeats 400000 in
theorem exists_step (h : M.Rules) (fin : C.mult 1 ≠ ∞) (pos : 0 < ε) : ∃ H, ∃ θ > 1 / 2, ⨆ t, C.least H θ t ≠ ∞ ∧ ∃ ε' > 0, ∀ ⦃H' B⦄, C.Rel H' 1 ε' B →
    ∀ (a : ℕ) (t₀ : ℝ), a ≠ 0 → ∀ᶠ δ in 𝓝[>] 0, ∃ g', C.Rel (↑(a + 1) * H) (↑(a + 1) * (θ - δ)) δ g' ∧ ∀ g, C.Rel (a * H) (a * (θ - δ)) δ g →
      M.G (M.mul (Grand.Variety.tens B g) t₀) (M.ideal (od '' g')) < .ofReal (ε * ((a + 1) ^ M.d / (a + 1))) := by
  obtain ⟨K, pK, vols⟩ := h.volumes
  obtain ⟨e, pe, small⟩ := exists_pos_mul_lt pos (8 * K + 1)
  obtain ⟨θ₀, θ, half, lt, one, up⟩ := exists_depths fin pe
  obtain ⟨H₁, up⟩ := iInf_lt_iff.1 up
  obtain ⟨H₂, D, unit⟩ := eventually_unit h fin one
  obtain ⟨H, l₁, l₂⟩ := exists_ge_ge H₁ H₂
  replace up : ⨆ t, C.least H θ t < _ := up.trans_le' (iSup_mono fun _ => iSup₂_mono fun _ _ => biInf_mono fun _ h => h.mono l₁ le_rfl le_rfl)
  obtain ⟨ε', long', (p' : 0 < ε')⟩ := ((C.eventually_long lt).and eventually_mem_nhdsWithin).exists
  refine ⟨H, θ, half.trans lt, up.ne_top, _, half_pos p', fun H' B rel a t₀ ne => ?_⟩
  obtain ⟨⟨D₁, b⟩, D₂, deg⟩ := And.intro (C.tot_le H') (C.tot_le (a * H))
  have low := C.eventually_size_le (θ := θ₀) (max H H') pe
  have pμ := ENNReal.toReal_nonneg (a := C.mult θ₀)
  generalize (C.mult θ₀).toReal = μ at up low pμ
  obtain ⟨t, ⟨ζ, pζ, low⟩, pt, lD, lB, lg, big⟩ := (low.and <| (eventually_gt_atTop 0).and <| (eventually_ge_atTop D).and <| (eventually_ge_atTop D₁).and <|
    ((tendsto_id.const_mul_atTop (r := (a : ℝ)) (by positivity)).eventually_ge_atTop (D₂ + |t₀|)).and <|
    ((tendsto_pow_atTop M.dim).const_mul_atTop M.vol_pos).eventually_ge_atTop (2 * μ + 6 * e)).exists
  obtain ⟨u, (pu : 0 < u), thin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 <| nhdsWithin_le_nhds <|
    (Continuous.tendsto (f := fun s => M.len (t + s)) (by fun_prop) 0).eventually_le_const (u := M.len t + e) (by simpa)
  obtain ⟨s, ps⟩ := exists_rat_btwn pu
  replace thin : M.len (t + s) ≤ M.len t + e := thin ps
  replace ps := ps.1
  replace b : B ⊆ M.sec t := rel.2.trans fun _ m => M.sec.mono lB (b m)
  obtain ⟨Φ, best⟩ := C.exists_best (H := H) (θ := θ) pK pt ps (fun X f x u => vols f x u pt.le (mod_cast ps)) fun ε p =>
    (unit ε p).imp fun _ k => ⟨M.sec.mono lD k.1, k.2.1, k.2.2.mono l₂ le_rfl le_rfl⟩
  obtain ⟨η, pη, tiny⟩ := exists_small (f := fun η => max (2 * η) (B.ncard * (a ^ M.d * (2 * η)) + (a + 1) ^ M.d * (3 * η)))
    (lt_min pe (show 0 < e * ((a + 1) ^ M.d / (a + 1)) by positivity))
  simp only [max_lt_iff, lt_min_iff] at tiny
  obtain ⟨⟨ξ, pξ, top⟩, rows⟩ := best η pη
  have large : M.len t - (μ + e) ≤ Φ + η := by
    obtain ⟨g, rel, l⟩ := exists_rel up t pξ
    exact (h.len_sub_le (M.sec.one le_rfl) pt ps (M.mul_one ▸ l)).trans (top _ (fun _ => And.left) ⟨g, rel, fun _ m => by simpa using m.2⟩)
  filter_upwards [Ioo_mem_nhdsGT (half_pos pξ)] with δ ⟨pδ, lδ⟩
  obtain ⟨δ₁, pow₀, pow₁, p₁, l₁⟩ := ((C.eventually_pow ne θ pδ).and ((C.eventually_pow a.succ_ne_zero θ pδ).and (Ioo_mem_nhdsGT (half_pos p')))).exists
  obtain ⟨δ₂, long, p₂⟩ := ((C.eventually_long (sub_lt_self θ p₁)).and eventually_mem_nhdsWithin).exists
  obtain ⟨X, v, f, sub, near, vol, lv⟩ := rows δ₂ p₂
  replace long := (long near _ p₁).and (eventually_ne_atTop 0)
  have layer := vol.layer (w := v + 4 * e) a rel.1 b (by linarith) <| long.mono fun m ⟨near, ne⟩ => by
    filter_upwards [long' (((near.mono le_sup_left (by linarith) le_rfl).union (rel.near.mono le_sup_right (θ' := θ - ε') (by linarith) le_rfl)).mono le_rfl le_rfl
      (by linarith)) ζ pζ, eventually_ne_atTop 0] with k near z
    linarith [low s ps _ (long_subset _ (union_subset (long_subset _ sub ne) b) z) near, tiny.1.1]
  have full {a : ℕ} (ne : a ≠ 0) {x} (l : x < v) := (vol.tendsto ne).eventually_const_le (mul_lt_mul_of_pos_left l (by positivity))
  obtain ⟨m, ⟨near, z⟩, layer, f₀, f₁, f₂⟩ := (long.and <| layer.and <| (full ne lv).and <| (full a.succ_ne_zero lv).and (full a.succ_ne_zero (sub_lt_self v pη))).exists
  replace sub := long_subset _ sub z
  replace f := long_finite (M := M) f m
  generalize M.long m X = Y at sub f near layer f₀ f₁ f₂
  have absorb {a : ℕ} (ne : a ≠ 0) {Z : Set R} (z : Z ⊆ M.sec (a * t)) (x : C.Near (a * H) (a * (θ - δ)) δ Z) (y : C.Near (a * H) (a * (θ - δ)) δ (pow Y a))
      (l : a ^ M.d * (Φ - η) ≤ M.size (pow Y a) (a * s)) : M.G (M.mul Z (a * s)) (M.mul (od '' pow Y a) (a * s)) ≤ .ofReal (a ^ M.d * (2 * η)) := by
    have k : od '' pow Y a ⊆ M.sec (a * t) := image_subset_iff.2 fun _ m => M.sec.moved _ (M.sec.pow sub a m)
    rw [M.gap_eq z k, h.scale _ ne (union_subset z k), show M.size (od '' pow Y a) _ = _ from M.size_move _ (pow_finite f a)]
    grw [← l, top _ ((M.sec.image ne).2 (union_subset z k)) (((x.union (y.moved _)).root ne).mono le_rfl (by linarith) (by linarith))]
    exact le_of_eq (by ring_nf)
  obtain ⟨g', rel', span⟩ := pow₁ near
  refine ⟨g', rel', fun g k => ?_⟩
  have first := absorb ne (Z := od '' g * M.sec |t₀|) (mul_subset_iff.2 (forall_mem_image.2 fun _ m _ n => M.sec.mono lg (M.mul_sec (M.sec.moved _ (deg (k.2 m))) n)))
    ((k.near.moved _).span (mul_subset_iff.2 fun _ m _ n => M.mul_mem (subset_span m) (M.poly_mem n))) (pow₀ near) f₀
  replace first := (M.G.anti_right (M.mul_mono le_rfl (show (a : ℝ) * s ≤ (a + 1) * s by linarith))).trans <| (M.G.triangle ..).trans <|
    add_le_add (h.absorb (t := t₀) (by positivity) (le_add_of_le_of_nonneg (le_abs_self _) (by positivity)) (abs_nonneg _) _).le first
  have last := (M.G.anti_right (M.le_ideal (image_subset_iff.2 fun _ m => M.sec.moved _ (M.sec.pow sub _ m)) (M.hom_span od (fun _ => M.copy_poly _) span))).trans
    (absorb a.succ_ne_zero (M.sec.pow sub _) (pow₁ near) (pow₁ near) f₁)
  push_cast at last f₂
  have pv : M.len (t + s) ≤ 2 * v ∧ 0 < v := by constructor <;> linarith [tiny.1.1]
  have middle : M.G (M.mul (Grand.Variety.tens B (pow Y a)) ((a + 1) * s)) (M.mul (pow Y (a + 1)) ((a + 1) * s)) ≤ .ofReal ((a + 1) ^ M.d * (η + K * 2 * (4 * e) / (a + 1))) := by
    rw [add_sub_cancel_left, Grand.Variety.tens, image_union, union_mul, union_comm] at layer
    rw [pow, M.gap_eq (M.sec.tens b (M.sec.pow sub a)) (M.sec.tens sub (M.sec.pow sub a))]
    refine ENNReal.ofReal_le_ofReal ((sub_le_sub layer f₂).trans ?_)
    grw [(div_le_iff₀ pv.2).2 pv.1]; exact le_of_eq (by ring)
  refine ((M.G.triangle ..).trans (add_le_add ((gap_tens rel.1).trans (mul_le_mul_right first _)) ((M.G.triangle ..).trans (add_le_add middle last)))).trans_lt ?_
  rw [zero_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  grw [← small]; linear_combination tiny.2.2

theorem exists_chain (h : M.Rules) (fin : C.mult 1 ≠ ∞) (pos : 0 < ε) : ∃ H, ∃ ε' > 0, ∀ θ > 0, ∃ n, ∀ ⦃H' t δ B⦄, C.Rel H' θ ε' B → 0 < t → 0 < δ →
    ∃ g : ℕ → Set R, g 0 = 1 ∧ C.Faint 1 δ (g n) ∧ (∀ a ≤ n, (g a).Finite ∧ g a ⊆ C.tot H) ∧
      ∑ a ∈ .range n, M.G (M.mul (Grand.Variety.tens B (g a)) t) (M.ideal (od '' g (a + 1))) ≤ .ofReal ε := by
  obtain ⟨e, pe, small⟩ := exists_pos_mul_lt pos (4 ^ M.d + 1)
  obtain ⟨H, θ, half, top, ε', p', step⟩ := exists_step h fin pe
  obtain ⟨μ, pμ, top, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 top.lt_top
  refine ⟨4 * |H|, ε', p', fun θ' pθ => ?_⟩
  obtain ⟨q, ne, deep, first⟩ := ((eventually_ne_atTop 0).and (((tendsto_natCast_atTop_atTop.atTop_mul_const pθ).eventually_ge_atTop 1).and
    ((((tendsto_pow_atTop M.dim).comp tendsto_natCast_atTop_atTop).const_div_atTop μ).eventually_le_const pe))).exists
  obtain ⟨n, four⟩ := Nat.exists_eq_add_one_of_ne_zero (show 4 * q ≠ 0 by omega)
  refine ⟨n + 1, fun H' t δ B rel pt pδ => ?_⟩
  obtain ⟨B, rfl⟩ := (M.onto ne).image_surjective B
  replace rel : C.Rel _ 1 ε' B := ⟨rel.1.of_finite_image (OpHom.injective _).injOn, (C.tot.image ne).1 rel.2, C.mono ((C.flow ne).1 rel.3) deep le_rfl le_rfl⟩
  obtain ⟨η, step, pη, lη⟩ := (((Finset.range n).eventually_all.2 fun a _ => step rel (a + 1) (q * t) a.succ_ne_zero).and
    (Ioo_mem_nhdsGT (lt_min pδ (show (0 : ℝ) < 1 / 4 by simp)))).exists
  rw [lt_min_iff] at lη
  choose! next k step using step
  obtain ⟨D, deg⟩ := C.tot_le (q * H' + 0)
  obtain ⟨g₁, r₁, l₁⟩ := exists_rel top (D + q * t) pη
  let g : ℕ → Set R | 0 => 1 | 1 => g₁ | a + 2 => next a
  have all : ∀ a ≤ n + 1, C.Rel (a * H) (a * (θ - η)) η (g a)
    | 0, _ => Rel.one.mono (by simp) (by simp) pη.le
    | 1, _ => r₁.mono (by simp) (by simp) le_rfl
    | a + 2, l => k a (Finset.mem_range.2 (by omega))
  rify at four
  have low (a) (l : a ≤ n + 1) {r} (k) := ((all a l).mono (H' := q * (4 * |H|)) (θ' := q * r) (by grw [le_abs_self H, l]; push_cast; rw [← four]; linarith) k lη.1.le).root ne
  have flow {r} (a) (l : a ≤ n + 1) (k : M.G (M.mul (Grand.Variety.tens B (g a)) (q * t)) (M.ideal (od '' g (a + 1))) < .ofReal r) :
      M.G (M.mul (Grand.Variety.tens (M.root q '' B) (M.root q '' g a)) t) (M.ideal (od '' (M.root q '' g (a + 1)))) ≤ .ofReal (r / q ^ M.d) := by
    simpa only [image_tens, image_image, Grand.Variety.map_oddEmbedding] using h.flow_le ne ((C.tot.tens rel.2 (all a l).2).trans (C.tot_le _).choose_spec) pt k
  refine ⟨(M.root q '' g ·), by simp [g, singleton_one], (low _ le_rfl (by push_cast; rw [← four]; nlinarith [lη.2, q.cast_nonneg (α := ℝ)])).3,
    fun a l => have k := low a l (r := 0) (by nlinarith [lη.2, a.cast_nonneg (α := ℝ)]); ⟨k.1, k.2⟩, ?_⟩
  obtain ⟨γ, odd⟩ := Grand.Variety.exists_move_on TestsBoundedBy.odd r₁.1.countable
  rw [Finset.sum_range_succ']
  refine (add_le_add (Finset.sum_le_card_nsmul _ _ (.ofReal (e * 4 ^ M.d / (n + 1))) fun a m => ?_) (flow 0 (by simp) <| l₁.trans_le' <|
    (M.G.mono (M.mul_le ((C.tot.tens rel.2 Rel.one.2).trans deg) _) (M.ideal_mono (image_congr odd).ge)).trans (M.colength_copy γ r₁.1))).trans ?_
  · have l := Finset.mem_range.1 m
    refine (flow (a + 1) (by omega) (step a m (g (a + 1)) (all (a + 1) (by omega)))).trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨d, dim⟩ := Nat.exists_eq_add_one_of_ne_zero M.dim
    rw [dim, pow_succ, mul_div_cancel_right₀ _ (by positivity)]
    grw [show a + 1 ≤ n from l, ← four, mul_pow]; exact le_of_eq (by field_simp; ring)
  · rw [← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add (by positivity) (by positivity), Finset.card_range, nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal ((add_le_add (mul_le_mul_of_nonneg_right (lt_add_one _).le (by positivity)) first).trans ?_)
    rw [mul_div_cancel₀ _ (by positivity)]; linarith

end Contacts

end FormsAsCovers.Summit.Diagonal.Layers.Room
