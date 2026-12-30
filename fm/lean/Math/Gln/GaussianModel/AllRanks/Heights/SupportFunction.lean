import Gln.GaussianModel.AllRanks.Heights.Defs

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

theorem Height.exists_mem_forall {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] {C : ℕ → Set α} (c : ∀ j, IsClosed (C j))
    (a : Antitone C) (h : ∀ j, ∃ z ∈ C j, ∀ y ∈ C j, z ⊔ y ∈ C j) : ∃ y, ∀ j, y ∈ C j := by
  choose z m h using h
  let u (n : ℕ) : ℕ → α := n.rec z fun _ u j => z j ⊔ u (j + 1)
  have mem n : ∀ j, u n j ∈ C j := n.rec m fun _ ih j => h j _ (a j.le_succ (ih _))
  have mono n : ∀ j, u n j ≤ u (n + 1) j := n.rec (fun _ => le_sup_left) fun _ ih _ => sup_le_sup_left (ih _) _
  choose Y t using fun j => Super.exists_tendsto (.inl (monotone_nat_of_le_succ (mono · j)))
  obtain ⟨y, l⟩ := Super.exists_tendsto (f := Y) <| .inr <| antitone_nat_of_succ_le fun j =>
    le_of_tendsto_of_tendsto' (t _) ((t j).comp (tendsto_add_atTop_nat 1)) fun _ => le_sup_right
  exact ⟨y, fun j => (c j).mem_of_tendsto l ((eventually_ge_atTop j).mono fun i le => a le ((c i).mem_of_tendsto (t i) (.of_forall (mem · i))))⟩

variable {L : Lin} [World L] {ι : Type} [Finite ι] {s t δ ε Λ u v q : ℝ} {X : L.Sub ι}

theorem Height.dist_submodular (B C X : L.Sub ι) : dist (B ⊔ C) X + dist (B ⊓ C) X ≤ dist B X + dist C X := by
  simp only [dist_eq_two_mul_excess]; linarith [Super.excess_submodular₃ B C X, rk_sup_add_inf B C]

theorem Height.dist_le_card (B X : L.Sub ι) : dist B X ≤ Nat.card ι := by linarith [dist_eq_rk B X, rk_le_card (B ⊔ X), rk_nonneg (B ⊓ X)]

theorem Height.isClosed_tiltHt_minimizer_bound_for_price (X : L.Sub ι) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (q : ℝ) :
    IsClosed {Λ | 0 ≤ Λ ∧ ∃ B, Bdl B ∧ ht B + Λ * dist B X ≤ tiltHt Λ X ∧ u * ht B + v * dist B X ≤ q} := by
  refine isClosed_iff_frequently.2 fun Λ h => ?_
  have l : 0 ≤ Λ := isClosed_Ici.mem_of_frequently_of_tendsto (h.mono fun _ h => h.1) tendsto_id
  let F (j : ℕ) (B : L.Sub ι) := (j + 1) * (ht B + Λ * dist B X - tiltHt Λ X) + (u * ht B + v * dist B X)
  have P {B} (b : Bdl B) := sub_nonneg.2 (tiltHt_le l b X)
  obtain ⟨B, m⟩ : ∃ B, ∀ j, B ∈ {B | Bdl B ∧ F j B ≤ q} := by
    refine exists_mem_forall (fun j => ?_) (fun i j le B ⟨b, h⟩ => ⟨b, le_trans (by have := P b; simp only [F]; gcongr) h⟩) fun j => ?_
    all_goals have p : 0 < j + 1 + u := by positivity
    · have e B : F j B ≤ q ↔ ht B ≤ (q - (j + 1) * (Λ * dist B X - tiltHt Λ X) - v * dist B X) / (j + 1 + u) := by
        rw [le_div_iff₀ p]; constructor <;> intro <;> simp only [F] at * <;> linarith
      simp only [e]
      exact isClosed_iff_frequently.2 fun B h => bdl_and_height_le_of_tendsto tendsto_id (Continuous.tendsto (by fun_prop) B) h
    have r : 0 ≤ ((j + 1) * Λ + v) / (j + 1 + u) := by positivity
    obtain ⟨Z, z, -, e⟩ := exists_tiltHt' r X
    have least {B} (b : Bdl B) : F j Z ≤ F j B := by
      have := mul_le_mul_of_nonneg_left (e.trans_le (tiltHt_le r b X)) p.le
      simp only [mul_add (j + 1 + u), ← mul_assoc, mul_div_cancel₀ _ p.ne'] at this
      simp only [F]; linarith
    refine ⟨Z, ⟨z, le_of_forall_pos_le_add fun ε e => ?_⟩, fun B ⟨b, h⟩ => ⟨Bdl.sup z b, ?_⟩⟩
    · have : ∀ᶠ M in 𝓝 Λ, (j + 1) * (2 * (|M - Λ| * Nat.card ι)) < ε := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
      obtain ⟨M, ⟨m, B, b, h, k⟩, near⟩ := (h.and_eventually this).exists
      obtain ⟨C, c, -, e⟩ := exists_tiltHt' l X
      have d B : |(M - Λ) * dist B X| ≤ |M - Λ| * Nat.card ι := by rw [abs_mul, abs_dist]; gcongr; exact dist_le_card ..
      have : ht B + Λ * dist B X - tiltHt Λ X ≤ 2 * (|M - Λ| * Nat.card ι) := by linarith [tiltHt_le m c X, abs_le.1 (d B), abs_le.1 (d C)]
      grw [least b, add_comm q, ← near, ← this, ← k]
    · have := least (Bdl.inf z b)
      simp only [F] at h this ⊢
      linarith [mul_le_mul_of_nonneg_left (ht_sup_add_inf z b) p.le,
        mul_le_mul_of_nonneg_left (dist_submodular Z B X) (show 0 ≤ (j + 1) * Λ + v by positivity)]
  have b := (m 0).1
  refine ⟨l, B, b, not_lt.1 fun h => ?_, le_trans (by simpa [F] using P b) (m 0).2⟩
  obtain ⟨j, lt⟩ := exists_lt_nsmul (sub_pos.2 h) q
  have := (m j).2
  simp only [F, nsmul_eq_mul] at this lt
  linarith [mul_nonneg u0 (ht_nonneg b), mul_nonneg v0 (dist_nonneg (x := B) (y := X))]

theorem HasSize.convex (h : HasSize X s δ) (k : HasSize X t ε) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (e : u + v = 1) : HasSize X (u * s + v * t) (u * δ + v * ε) := by
  obtain ⟨B, b, h, d⟩ := h
  obtain ⟨C, c, k, d'⟩ := k
  obtain ⟨S, n, ox, ob, oc⟩ := Site.exists_large ((eventually_on X).and ((eventually_on B).and (eventually_on C)))
  obtain ⟨Q, r, z, o⟩ := exists_neutral_partition (L := L) (p := ![u, v]) (by simp [*]) (by simpa) n
  have f : ∀ a, Bdl (![B, C] a) := by simp [*]
  have off : ∀ a, Q.Off (![B, C] a) := Fin.forall_fin_two.2 ⟨o.off_compl ob, o.off_compl oc⟩
  refine ⟨Q.mix ![B, C], z.bdl_mixture f, ?_, ?_⟩
  · simp [z.ht_mix f off, r]; gcongr
  · rw [← Q.mix_const (o.off_compl ox), Q.dist_mix off fun _ => o.off_compl ox]; simp [r]; gcongr

theorem hasSize_iff_tiltHt : HasSize X s δ ↔ ∀ Λ ≥ 0, tiltHt Λ X ≤ s + Λ * δ := by
  refine ⟨fun h _ => h.tiltHt_le, fun h => ?_⟩
  have s0 : 0 ≤ s := by simpa using h 0 le_rfl
  by_cases far : ∃ Λ, 0 ≤ Λ ∧ ∃ B, Bdl B ∧ ht B + Λ * dist B X ≤ tiltHt Λ X ∧ dist B X ≤ δ
  · obtain ⟨M, m⟩ := far
    have a := Height.isClosed_tiltHt_minimizer_bound_for_price X zero_le_one le_rfl s
    have a' := Height.isClosed_tiltHt_minimizer_bound_for_price X le_rfl zero_le_one δ
    simp only [one_mul, zero_mul, add_zero, zero_add] at a a'
    obtain ⟨Λ, l, ⟨-, B, b, e, low⟩, -, C, c, f, near⟩ := isPreconnected_closed_iff.1 (isPreconnected_Ici (a := (0 : ℝ))) _ _ a a'
      (fun Λ l => by
        obtain ⟨B, b, -, e⟩ := exists_tiltHt' l X
        exact (le_total δ (dist B X)).imp (fun d => ⟨l, B, b, e.le, by linarith [h Λ l, mul_le_mul_of_nonneg_left d l]⟩) fun d => ⟨l, B, b, e.le, d⟩)
      ⟨0, le_refl (0 : ℝ), le_rfl, ⊥, by simpa⟩ ⟨M, m.1, m⟩
    obtain d | d := le_total (dist B X) δ
    · exact ⟨B, b, low, d⟩
    obtain ⟨u, v, u0, v0, one, rfl⟩ := Icc_subset_segment (𝕜 := ℝ) ⟨near, d⟩
    refine (HasSize.convex ⟨C, c, le_rfl, le_rfl⟩ ⟨B, b, le_rfl, le_rfl⟩ u0 v0 one).mono ?_ le_rfl
    simp only [smul_eq_mul] at h
    linarith [h Λ l, mul_le_mul_of_nonneg_left e v0, mul_le_mul_of_nonneg_left f u0, congrArg (· * tiltHt Λ X) one]
  push Not at far
  have best {ε} (p : 0 < ε) : ∃ B, Bdl B ∧ ht B ≤ s ∧ dist B X ≤ ε ∧ -ε ≤ δ := by
    obtain ⟨t, x⟩ := exists_hasSize X (half_pos p)
    obtain ⟨Λ, l, big⟩ := exists_pos_lt_mul (half_pos p) (s + t)
    obtain ⟨B, b, -, e⟩ := exists_tiltHt' l.le X
    exact ⟨B, b, by linarith [h Λ l.le, mul_lt_mul_of_pos_left (far Λ l.le B b e.le) l],
      le_of_mul_le_mul_left (by linarith [x.tiltHt_le l.le, ht_nonneg b]) l,
      le_of_mul_le_mul_left (by linarith [h Λ l.le, tiltHt_nonneg l.le X, x.size_nonneg]) l⟩
  exact (hasSize_zero.2 (bdl_and_height_le_of_approximation fun ε p => (best p).imp fun B h => ⟨h.1, h.2.2.1, by linarith⟩)).mono le_rfl
    (le_of_forall_pos_le_add fun ε p => by linarith [(best p).choose_spec])

theorem HasSize.of_tendsto {β : Type*} {l : Filter β} {Y : β → L.Sub ι} {a b : β → ℝ} (y : Tendsto Y l (𝓝 X)) (ta : Tendsto a l (𝓝 s))
    (tb : Tendsto b l (𝓝 δ)) (h : ∃ᶠ i in l, HasSize (Y i) (a i) (b i)) : HasSize X s δ := hasSize_iff_tiltHt.2 fun Λ p =>
  ge_of_tendsto_of_frequently (by simpa using ta.add ((tb.add (tendsto_iff_dist_tendsto_zero.1 y)).const_mul Λ))
    (h.mono fun _ h => (h.move (Y := X) le_rfl).tiltHt_le p)

theorem HasSize.of_forall_pos (h : ∀ ε > 0, HasSize X (s + ε) (δ + ε)) : HasSize X s δ :=
  .of_tendsto (l := 𝓝 0) tendsto_const_nhds (Continuous.tendsto' (by fun_prop) _ _ (add_zero s)) (Continuous.tendsto' (by fun_prop) _ _ (add_zero δ))
    ((frequently_gt_nhds 0).mono h)

theorem HasSize.mix {α : Type*} [Fintype α] {Q : Partition L α} {X : α → L.Sub ι} {s δ : α → ℝ} (q : Q.In Neutral) (o : ∀ a, Q.Off (X a))
    (h : ∀ a, HasSize (X a) (s a) (δ a)) : HasSize (Q.mix X) (∑ a, rk (Q a) * s a) (∑ a, rk (Q a) * δ a) := hasSize_iff_tiltHt.2 fun Λ p => by
  rw [tiltHt_mix p q o, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by linarith [mul_le_mul_of_nonneg_left ((h a).tiltHt_le p) (rk_nonneg (Q a))]

theorem InvertibleMatrixClass.size_iff_tilt {X : InvertibleMatrixClass L} : X.Size s δ ↔ ∀ Λ ≥ 0, X.tilt Λ ≤ s + Λ * δ := hasSize_iff_tiltHt

theorem _root_.Maass.Height.size_iff_tilt {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {h : Height k F} {X : Sys Ω} (x : X.Over k F) :
    h.Size X s δ ↔ ∀ Λ ≥ 0, h.tilt X Λ ≤ s + Λ * δ :=
  ⟨fun h _ => h.tilt_le, fun h => ⟨x, hasSize_iff_tiltHt.2 fun Λ p => by linarith [(div_le_iff₀ x.pos).1 (h Λ p)]⟩⟩

end Grand
