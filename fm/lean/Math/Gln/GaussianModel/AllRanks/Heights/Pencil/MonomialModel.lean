import Gln.GaussianModel.AllRanks.Heights.Pencil.Defs
import Gln.GaussianModel.AllRanks.Heights.Pencil.LargeRational
import Gln.GaussianModel.Foundations.Limit.Main

noncomputable section
namespace Grand.Pencil
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

theorem exists_constant {𝒰 : Ultrafilter ℕ} {u : ℕ → ℝ} {Ω : Lin} [World Ω] (Λ : ModelUltralimit 𝒰 (fun _ => L) u Ω) (t : Tendsto u 𝒰 atTop) :
    ∃ e : SitedFieldEmbedding L Ω, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Λ.To (fun _ => X) (e X) ∧ Neutral (e X) := by
  have key {ι : Type} [Finite ι] (X : L.Sub ι) (ε : ℝ) (p : 0 < ε) : ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z X ≤ ε ∧ ht Z / u n ≤ 0 + ε := by
    obtain ⟨Z, b, d⟩ := Degrees.dense.exists_dist_lt X p
    exact ((t.const_div_atTop (ht Z)).eventually_le_const p).mono fun _ l => ⟨Z, b, dist_comm X Z ▸ d.le, by simpa⟩
  have T {ι : Type} [Finite ι] (X : L.Sub ι) := Λ.to_lim (X := fun _ => X) fun ε p => ⟨_, key X ε p⟩
  refine ⟨⟨⟨⟨⟨fun X => Λ.lim fun _ => X, Λ.to_top.lim_eq, Λ.to_bot.lim_eq, fun l => (T _).le ((T _).comap _) fun _ => l⟩,
    fun f X => ((T X).map f).lim_eq, fun f X => ((T X).comap f).lim_eq⟩, fun X => tendsto_nhds_unique (T X).tendsto_rk tendsto_const_nhds⟩,
    fun g X => (Λ.to_perm g (T X)).lim_eq⟩, fun X => ⟨T X, ?_⟩⟩
  have ⟨b, l⟩ := (Λ.ht_le_iff (T X)).2 (key X)
  exact ⟨b, l.antisymm (Degrees.ht_nonneg b)⟩

theorem exists_line : ∃ Λ : Line L Qbar, ∀ {Q : Width τ} [Q.Linear] (F : Frame W Q), 0 < Q.scale → ∀ {α : Type} (w) (S : Finset α) (a b : α → Qbar) (ψ),
    ∃ Y, Λ.Member F.sites (Q.scale * ∑ t ∈ S, max (ψ t) 0) (2 * #S / Q.scale) (fun c => F.model w S (fun t => a t + c * b t) ψ) Y := by
  obtain ⟨s, -, full⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Qbar)
  choose u ξ V big h using fun n : ℕ => exists_huge W (s n) (n.one_div_pos_of_nat (α := ℝ)) (n + 1)
  have pos (n) := (Nat.cast_add_one_pos n).trans_le (big n)
  obtain ⟨Ω, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) u Nat.hyperfilter_le_atTop pos
  have mem (c) : ∀ᶠ n in hyperfilter ℕ, c ∈ s n := by simpa using (full.mono_left Λ.le_atTop).eventually_ge_atTop {c}
  have small := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Λ.le_atTop
  obtain ⟨e, E⟩ := exists_constant Λ ((tendsto_atTop_mono (fun n => by linarith [big n]) tendsto_natCast_atTop_atTop).mono_left Λ.le_atTop)
  have one (c) : Tendsto (fun n => ddeg (V n c) / u n) (hyperfilter ℕ) (𝓝 1) := tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm' ((mem c).mono fun n m => by
    rw [div_sub_one (pos n).ne', norm_div, Real.norm_of_nonneg (pos n).le, div_le_iff₀ (pos n)]; exact (h n).degree c m) small
  choose D term z d using fun c => Λ.exists_div_of_tendsto (fun n => (h n).nonneg c) (one c)
  refine ⟨⟨Ω, e, fun X => (E X).2, D, z, d, fun c c' ne => Λ.div_ext fun n => by simpa [term] using (h n).disjoint ne⟩, fun {Q _} F p α w S a b ψ => ?_⟩
  have all := (eventually_all_finset S).2 fun t _ => (mem (a t)).and (mem (b t))
  let X (n) := F.model w S (fun t => a t + ξ n * b t) ψ
  have bound : ∀ᶠ n in hyperfilter ℕ, Bdl (X n) ∧ ht (X n) / u n ≤ (Q.scale * ∑ t ∈ S, max (ψ t) 0) * (1 + 1 / (n + 1)) := all.mono fun n m =>
    (F.bdl_model_and_ht_le_scale_mul ..).imp_right fun l => (div_le_iff₀ (pos n)).2 <| l.trans <| by
      rw [mul_assoc, mul_assoc, sum_mul]; gcongr with t k; exact (h n).height _ (m t k).1 _ (m t k).2
  have lim := (small.const_add 1).const_mul (Q.scale * ∑ t ∈ S, max (ψ t) 0)
  obtain ⟨Y, T⟩ := Λ.exists_lim (.of_ht_le ((bound.and (lim.eventually_le_const (lt_add_one _))).mono fun _ h => ⟨h.1.1, h.1.2.trans h.2⟩))
  have ⟨bdl, l⟩ := T.ht_le_of_tendsto bound lim
  refine ⟨Y, ⟨_, le_rfl, F.chart.sites.countable_toSet, fun g f => (Λ.to_perm g T).unique (T.congr (.of_forall fun _ => (On.fixed F.on_model f).symm))⟩,
    fun _ => F.on_model, bdl, by simpa using l, by positivity, fun c θ q => le_of_tendsto (T.tendsto_distAt (E _).1 (by simp [d, q.ne'])) ?_⟩
  filter_upwards [all, mem c, (one c).eventually_const_lt one_pos] with n m k o
  simpa only [map_smul, term] using (h n).distAt_le F p w ψ m k ((div_pos_iff_of_pos_right (pos n)).1 o) q

def line : Line L Qbar := (exists_line W).choose

variable {W}

theorem exists_member {Q : Width τ} [Q.Linear] (F : Frame W Q) (p : 0 < Q.scale) {α : Type} (w) (S : Finset α) (a b : α → Qbar) (ψ : α → ℝ) :
    ∃ Y, (line W).Member F.sites (Q.scale * ∑ t ∈ S, max (ψ t) 0) (2 * #S / Q.scale) (fun c => F.model w S (fun t => a t + c * b t) ψ) Y :=
  (exists_line W).choose_spec F p w S a b ψ

variable {σ A : Type} [Fintype σ] [Countable A] {α : σ → Type} {Q : σ → Width τ} [∀ s, (Q s).Linear] (F : ∀ s, Frame W (Q s)) (p : ∀ s, 0 < (Q s).scale)
  (f : σ → A) (C : L.Sub σ) (w : σ → ℝ) (S : ∀ s, Finset (α s)) (a b : ∀ s, α s → Qbar) (ψ : ∀ s, α s → ℝ) {ε D h : ℝ}

abbrev countAt (c : Qbar) : ℝ := solCount f C fun s => (F s).model (w s) (S s) (fun t => a s t + c * b s t) (ψ s)

include p

theorem card_countAt_le (e : 0 < ε) (d : ∀ s, (Q s).scale * ∑ t ∈ S s, max (ψ s t) 0 ≤ D) (t : ∀ s, 2 * #(S s) / (Q s).scale ≤ h) {s : Finset Qbar}
    (l : ∀ c ∈ s, ∃ c₀, countAt F f C w S a b ψ c₀ + ε ≤ countAt F f C w S a b ψ c) : #s * ε ^ 2 ≤ 4 * D * h * weightOf C ^ 2 :=
  (line W).card_solCount_le f C (K := fun s c => (F s).model (w s) (S s) (fun t => a s t + c * b s t) (ψ s)) (T := ⋃ s, (F s).sites)
    (Set.countable_iUnion fun s => (F s).chart.sites.countable_toSet)
    (fun s => (exists_member (F s) (p s) ..).imp fun _ m => m.mono (Set.subset_iUnion (fun s => (F s).sites) s) (d s) (t s)) e l

theorem eventually_countAt_lt (e : 0 < ε) : ∀ᶠ c in cofinite, ∀ c₀, countAt F f C w S a b ψ c < countAt F f C w S a b ψ c₀ + ε := by
  obtain ⟨D, d⟩ := Finite.exists_le fun s => (Q s).scale * ∑ t ∈ S s, max (ψ s t) 0
  obtain ⟨h, t⟩ := Finite.exists_le fun s => 2 * #(S s) / (Q s).scale
  obtain ⟨n, l⟩ := exists_nat_gt (4 * D * h * weightOf C ^ 2 / ε ^ 2)
  refine eventually_cofinite.2 (Set.not_infinite.1 fun i => ?_)
  obtain ⟨s, m, rfl⟩ := i.exists_subset_card_eq n
  exact l.not_ge ((le_div_iff₀ (by positivity)).2 (card_countAt_le F p f C w S a b ψ e d t fun c n => by simpa using m n))

end Grand.Pencil
