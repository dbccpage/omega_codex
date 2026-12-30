import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.DiagonalHorizontal
import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.Splitting
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags NeutralBundleDegrees Surface Real

theorem exists_strips {S : Finset ℕ} {r c : ℝ} (prime : ∀ q ∈ S, q.Prime) (r0 : 0 ≤ r) (le : 1 + ∑ q ∈ S, log q + log (2 + r) ≤ c) :
    1 ≤ c ∧ ∃ N : ℕ, 2 ≤ (N : ℝ) ∧ 4 * S.card * r ≤ N ∧ log (4 * N) ≤ 31 * c := by
  have card := S.card_nsmul_le_sum (fun q => log q) (1 / 2) fun q m =>
    le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast (prime q m).two_le))
  rw [nsmul_eq_mul] at card
  have n : (0 : ℝ) ≤ S.card := by positivity
  have l := log_nonneg (x := 2 + r) (by linarith)
  have a := Nat.le_ceil (4 * (S.card + 1) * (2 + r))
  have b := Nat.ceil_lt_add_one (a := 4 * (S.card + 1) * (2 + r)) (by positivity)
  have := mul_nonneg n r0
  refine ⟨by linarith, ⌈4 * (S.card + 1) * (2 + r)⌉₊, by linarith, by linarith,
    (log_le_log (y := 32 * (S.card + 1) * (2 + r)) (by linarith) (by linarith)).trans ?_⟩
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  linarith [log_le_sub_one_of_pos (x := 32) (by positivity), log_le_sub_one_of_pos (x := S.card + 1) (by positivity)]

theorem isClosed_range {L M : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] {f : GaussianFoundations.Flag.Map L M} (h : GaussianFoundations.Flag.Map.IsEmb f) : IsClosed (Set.range f) :=
  (Isometry.of_dist_eq fun a b => by simp only [GaussianFoundations.dist_eq_excess_add_excess, h.excess_map₃]).isClosedEmbedding.isClosed_range

private theorem conclusion {ε D e e' I l k : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (k0 : 0 ≤ k) (he : e ≤ ((2 * D) ^ 2 + (D / ε) ^ 2) / 2)
    (hI : e - (2 * ε * D) ^ 2 / 2 ≤ I) (hl : l ≤ 2 * ε * D ^ 2)
    (h : I - l - k * ε * D ^ 2 ≤ (1 + ε ^ 3) * (e' + 2 * l + 9 * ε ^ 3 * e)) : e - e' ≤ (k + 38) * ε * D ^ 2 := by
  have p : 0 ≤ ε * D ^ 2 := by positivity
  have a : ε ^ 3 * e ≤ 3 * (ε * D ^ 2) := by
    have : ε ^ 3 * (D / ε) ^ 2 = ε * D ^ 2 := by field_simp
    linarith [mul_le_mul_of_nonneg_left he (pow_pos ε0 3).le, mul_le_of_le_one_left p (pow_le_one₀ (n := 2) ε0.le ε1)]
  by_contra! lt
  have k1 := mul_nonneg k0 p
  linarith [mul_le_of_le_one_left p ε1, mul_le_mul_of_nonneg_left (by linarith : e' + 2 * l + 9 * ε ^ 3 * e ≤ e) (pow_pos ε0 3).le]

variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} {K : Cells 𝒟 G} [Terms W K] [Group G] [Fintype G] {Q : Surface K}

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Av.Surface.HasSpans.seesaw (spans : Q.HasSpans) : Q.Seesaw := fun p good => by
  obtain ⟨k₁, k1, frame⟩ := Q.exists_frame
  have cost := Q.cost_one_le_constant
  have lp := log_natCast_nonneg p
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 12 + 12 * Fintype.card G * (32 * Q.cost + k₁ * (1 + log p)) := ⟨_, rfl⟩
  refine ⟨2 * (2 * k + 38), 8, ?_⟩
  intro φ ψ φ₁ ψ₂ C C' C₁ L M E c₀ c₁ z z' S ε D c η R marked out nC nC' same gated gated₁ ⟨c', n', opp, cen⟩ ε0 ε1 η0 small
    tails tails' cond lifts agree fin lenz near near' lo hi price
  have mC : MarkedAt K.Split Q.Good S C := marked.map (·.1)
  have mC' : MarkedAt K.Split Q.Good S C' := marked.map (·.2.1)
  have mL : IsMarking K.Split L := marked.isMarking.map (·.2.2.1)
  have mM : IsMarking K.Split M := marked.isMarking.map (·.2.2.2.1)
  have mE : IsMarking K.Split E := marked.isMarking.map (·.2.2.2.2)
  replace cen (v) : Central c₀ c' (C v) := ⟨opp, (cen v).ge⟩
  have R0 := tails.1
  obtain ⟨c1, N, two, many, few⟩ := exists_strips (fun q m => Q.prime (mC.good q m)) (by positivity) cond
  have D0 : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) small) (by positivity)
  obtain ⟨p', frame⟩ := frame (c := (1 + log p) * c) mC.good good out <| by
    linarith [le_mul_of_one_le_right lp c1, log_nonneg (x := 2 + R / η) (le_add_of_le_of_nonneg one_le_two (by positivity))]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (2 * Fintype.card G * N : ℝ)⁻¹ := ⟨_, rfl⟩
  have N0 : (0 : ℝ) < N := two_pos.trans_le two
  have m0 : 0 < m := by rw [hm]; positivity
  have mN : m ≤ (2 * 1 * N : ℝ)⁻¹ := by rw [hm]; gcongr; exact Nat.one_le_cast.2 Fintype.card_pos
  have m1 : m ≤ 1 / 4 := mN.trans (by rw [one_div]; gcongr; linarith)
  have εn (n : ℕ) : ε ^ n * m ≤ m := mul_le_of_le_one_left m0.le (pow_le_one₀ ε0.le ε1)
  have τ0 : 0 < ε ^ 3 * m := by positivity
  have β0 : 0 < ε ^ 6 * m / η := by positivity
  have range : S.card * (ε ^ 6 * m / η * (2 * R)) ≤ 1 / 4 := by
    have := mul_le_mul many ((εn 6).trans mN) (by positivity) N0.le
    rw [show N * (2 * 1 * N : ℝ)⁻¹ = 1 / 2 by field_simp] at this
    linear_combination this / 2
  obtain ⟨n, big⟩ := exists_nat_ge (1 / (ε ^ 3 * m))
  rw [div_le_iff₀ τ0] at big
  obtain ⟨y, simple, fin, lenz, near, tail, price⟩ := exists_simple (a := 2 * D) (b := 2 * ε * D) (d := 2 * ε * D ^ 2) gated.prod.right mE fin
    lenz (div_pos D0 ε0).le lo hi (near.trans_lt (by linarith)) (by linarith [mul_pos ε0 D0]) (by linarith [mul_pos ε0 (pow_pos D0 2)])
  obtain ⟨g, rfl, rfl, rfl, rfl, rfl, rfl, hs, fixed⟩ := gated.exists_lift mL mE simple fin lenz (div_pos D0 ε0).le
  rw [← hs] at tail
  obtain ⟨Φ₁, graded, left₁, right₁⟩ := gated₁.exists_graded mM mE
  obtain ⟨U, hU⟩ := spans.exists_spans frame (small_squash mC nC R0 β0.le range)
  obtain ⟨U', hU'⟩ := spans.exists_spans frame (small_squash mC' nC' R0 β0.le range)
  have fits : g.Fits Q _ _ _ _ _ U := ⟨frame, small_squash mC nC R0 β0.le range, hU, squash_mem β0 fun v => fixed _ (.inl ⟨v, rfl⟩)⟩
  have fits' : g.Fits Q _ _ _ _ _ U' := ⟨frame, small_squash mC' nC' R0 β0.le range, hU', squash_mem β0 fun v => fixed _ (.inr ⟨v, rfl⟩)⟩
  have e₁ := graded.isProd.left.embed
  let Λ : CompleteSublattice (W.Sub Unit) := ofClosed (g.Φ ⁻¹' .range Φ₁) ⟨⊥, Φ₁.bot.trans g.Φ.bot.symm⟩ ⟨⊤, Φ₁.top.trans g.Φ.top.symm⟩
    (fun _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a ⊔ b, by rw [e₁.sup, g.emb.sup, p, q]⟩) (fun _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a ⊓ b, by rw [e₁.inf, g.emb.inf, p, q]⟩)
    ((isClosed_range e₁).preimage (GaussianFoundations.Flag.Map.continuous _))
  obtain ⟨t, mem, up⟩ := fits.exists_sum_le (b := m + ε ^ 3 * m) spans fits' (by positivity) (fun σ => agree_squash (agree σ) mC mC' tails tails' β0)
    graded.mean_av_eq_zero_of_graded Λ (fun Y => ⟨_, (left₁ Y).trans (g.Φ_left Y).symm⟩) (squash_mem β0 fun v t => ⟨right ((C₁ v) t), by
      rw [right₁, g.Φ_right, ← map_apply_of_isSpec gated₁.prod.left.embed.toIsSpec, same, map_apply_of_isSpec g.prod₀.left.embed.toIsSpec]⟩)
    (fun _ ⟨a, p⟩ _ ⟨b, q⟩ => p ▸ q ▸ g.E_eq ▸ graded.within a b) (by positivity) (by linarith [εn 3]) τ0 (by linarith [εn 3]) big
  have down := fits.le_sum_diagonal (e := 6 * η) (n := n) ⟨gated.len_c, n', fun v => (((cen v).clip _ _).shift _).dil β0.le⟩ two (inv_pos.2 β0)
    (fun s mem z t => by
      obtain ⟨_, h, a, b⟩ := lifts s mem
      have s0 := zero_le_one.trans mem.1
      have := (splitting_of_iso gated mC.isMarking mL mE (fun v => .inl ⟨v, rfl⟩) nC n' cen s0 h a b).squash gated.prod mC mE tails s0 β0 z t
      linear_combination this + 2 * η * mem.2) hm τ0 mem.1 mem.2 (by linarith [mem.1])
  have error : 6 * η + (ε ^ 6 * m / η)⁻¹ * 2 * (m + 2 * (ε ^ 3 * m) + 3 * ((Q.cost * (1 / 2 + log (4 * N)) + k₁ * ((1 + log p) * c)) / N)) ≤
      k * (ε ^ 2 * D) := calc
    _ ≤ 6 * (c * η / ε ^ 6) + (ε ^ 6 * m / η)⁻¹ * 2 * (c * m + 2 * (c * m) + 3 * ((Q.cost * (c + 31 * c) + k₁ * ((1 + log p) * c)) / N)) := by
      have : η ≤ c * η / ε ^ 6 := (le_mul_of_one_le_left η0.le c1).trans (le_div_self (by positivity) (by positivity) (pow_le_one₀ ε0.le ε1))
      have := le_mul_of_one_le_left m0.le c1
      have := (pow_le_one₀ (n := 3) ε0.le ε1).trans c1
      have : 1 / 2 ≤ c := by linarith
      gcongr
    _ = k * (c * η / ε ^ 6) := by rw [hk, hm]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 (small.trans_eq (by ring))) (by rw [hk]; positivity)
  have := conclusion (D := D) (k := 2 * k) (e := g.ceiling (av g.L)) (e' := g.ceiling (av M)) (l := g.loss)
    (I := ∫ u in -g.s..g.s, GaussianFoundations.Flag.excess g.z (av g.L) u) ε0 ε1 (by rw [hk]; positivity) (by rw [Gates.ceiling_eq, hs]; gcongr)
    (by rw [integral_call total_eq (g.is.mean_av_eq_zero_of_graded.trans lenz.symm) g.nonneg, Gates.ceiling_eq]; linear_combination pow_le_pow_left₀ dist_nonneg tail 2 / 2)
    price <| le_of_mul_le_mul_left (by
      rw [show 3 * (ε ^ 6 * m / η * (η + η + η)) / (ε ^ 3 * m) = 9 * ε ^ 3 by field_simp; ring] at up
      have s0 := g.nonneg
      have e : g.s * ε = D := by rw [hs]; field_simp
      linear_combination down + up + 2 * g.s * m * error + 2 * m * k * ε * D * e) m0
  simp only [Gates.ceiling] at this
  linear_combination 2 * this

end FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
