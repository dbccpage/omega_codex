import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.SolutionLifting

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing
open Subquotient₃ (ScaledKernel)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr Faithful)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {b D F H : P → ℝ} {l : Filter I} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} {f : ScaledKernel κ t} (t0 : 0 < t) (cv : IsConvex H) (large : IsLarge H) (room : HasRoom D H)

omit [NeZero d] in
include t0 room in
theorem HasRoom.smul : HasRoom (t • D) H := let ⟨c, p, k⟩ := room; ⟨t * c, mul_pos t0 p, isConvex_congr (isConvex_smul k t)⟩

variable (f H D) in
def HasSlopes (Z : P → ℝ) : Prop := ∀ ε > (0 : ℝ≥0), ∃ n : ℕ, ∀ ⦃U⦄, IsLarge U → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ {A : Native X} (M : A.Limit) (V b),
  𝔤 (cover f M.host (D + θ • H) (M.hull V b)) ⊥ ≤ (Rk (κ.S.gen (D + θ • H)) ⊥ + ε) * 𝔤 (M.hull V (b + n • Z + U)) ⊥

include t0 cv large room

theorem IsFinite.le_wide {A : MatrixSequenceModule X} {Z} (fin : IsFinite f Z) (L : (native f A).Limit) (more : IsConvex F) :
    𝔤 (L.lim (cover f A (t • D + t • F) Z)) (L.hull (cover f A (t • D) Z) F) = 0 := nonpos_iff_eq_zero.1 <| le_of_forall_gt_imp_ge_of_dense fun ε ε0 => by
  obtain ⟨c, c0, less⟩ := room.add more; have span := spanned_cover f Z t0.le
  obtain ⟨θ, gap, p, low⟩ := ((span.eventually_gap 𝔤 cv large.nonneg c0 less (fin (isConvex_smul ((room.add more).convex cv) t)) ε0).and (room.eventually cv)).exists
  obtain ⟨s, mem, le⟩ := span.exists_scalars low more (large_smul p large)
  rw [sub_add_cancel, ← add_sub_right_comm] at le; rw [← smul_add]
  refine (Gauge.mono _ (L.mono (span.mono (le_add_of_nonneg_right (smul_nonneg p.le large.nonneg)))) ((L.mono le).trans ?_)).trans ((L.gauge ..).trans gap)
  rw [Finset.apply_sup_eq_sup_comp L.lim L.sup L.bot]
  refine Finset.sup_le fun z m => (L.map ..).ge.trans (Submodule.map_le_iff_le_comap.2 fun _ => LatticeTranslates.mem_spanned ?_)
  obtain ⟨z, i, rfl⟩ := mem m
  exact Free.seq_mem (Y := X.self) (g := (convex P).polar ⟨F, more⟩) (s := fun _ => z) (fun _ => i) more

theorem IsFinite.le_hull {A : MatrixSequenceModule X} {Z} (fin : IsFinite f Z) (L : (native f A).Limit) (more : IsConvex F) (_ : 0 ≤ F) :
    𝔤 (L.lim (cover f A (t • D + t • F) Z)) (L.hull (cover f A (t • D) Z) F) = 0 := fin.le_wide t0 cv large room L more

variable {D₀ e g : P → ℝ} {B' : Diagonal.Base X} (slow : IsConvex g) (eq : D₀ + t • e = t • (D + g)) (old : IsConvex D₀) (lines : e ∈ B'.cone) (shares : Shares B' κ.S)
include slow eq old lines shares

theorem IsHull.le_size {A : MatrixSequenceModule X} {W} (k : IsHull A W) (fin : IsFinite f (W b)) (L : (native f A).Limit) [Faithful L] (low : HasRoom b H) (m : F ∈ B'.cone)
    (top : 𝔤 (W (b + (e + F))) ⊥ ≠ ∞) : Rk (κ.S.gen D₀) ⊥ * 𝔤 (W (b + (e + F))) ⊥ ≤ 𝔤 (L.hull (cover f A (t • D) (W b)) (g + F)) ⊥ := by
  have more := isConvex_add₂ slow (B'.convex m)
  grw [k.le_twist f shares t0 cv large low (add_mem lines m) top (fin old) old, show D₀ + t • (e + F) = t • D + t • (g + F) by linear_combination (norm := module) eq,
    ← Faithful.size (L := L) le_rfl (full_cover f) (fin (isConvex_add₂ ((room.smul t0).convex cv) (isConvex_smul more t))), Gauge.triangle,
    fin.le_wide t0 cv large room L more, zero_add]

theorem HasSlopes.exists_offset {Z} (slopes : HasSlopes D₀ H f Z) (convex : IsConvex Z) (nonneg : 0 ≤ e) {ε : ℝ≥0} (pos : 0 < ε) : ∃ n : ℕ, ∀ {A : Native X} (M : A.Limit) (V b) (L : (native f M.host).Limit),
    HasRoom b H → IsFinite (A := M.host) f (M.hull V b) → ∀ F ∈ B'.cone,
      𝔤 (L.hull (cover f M.host (t • D) (M.hull V b)) (g + F)) ⊥ ≤ (Rk (κ.S.gen (t • (D + g))) ⊥ + ε) * 𝔤 (M.hull V (b + (e + F) + n • Z)) ⊥ := by
  refine (slopes _ (half_pos pos)).imp fun n slopes A M V b L low fin F m => ?_
  obtain top | top := eq_or_ne (𝔤 (M.hull V (b + (e + F) + n • Z)) ⊥) ∞
  · rw [top, ENNReal.mul_top (by simp [pos.ne'])]; exact le_top
  have k := isHull M V 0 Wild.Base.convex_zero; simp only [zero_add] at k
  refine ENNReal.le_of_forall_pos_le_add fun η η0 _ => ?_
  obtain ⟨δ, δ0, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.add_ne_top.2 ⟨κ.free.finite (((room.add slow).smul t0).convex cv), ENNReal.coe_ne_top (r := ε)⟩) (ENNReal.coe_ne_zero.2 η0.ne')
  obtain ⟨c, c0, less⟩ := (low.add (B'.convex (add_mem lines m))).add (isConvex_nsmul convex n)
  obtain ⟨u, gap, u0 : 0 < u⟩ := ((k.eventually_gap 𝔤 cv large.nonneg c0 less top (ENNReal.coe_pos.2 δ0)).and eventually_mem_nhdsWithin).exists
  obtain ⟨θ, rank, slopes, p : 0 < θ⟩ := ((eventually_rank κ.free cv large ((room.add slow).smul t0) (ENNReal.coe_pos.2 (half_pos pos))).and
    ((slopes (large_smul u0 large)).and eventually_mem_nhdsWithin)).exists
  have mid := isConvex_add₂ old (isConvex_smul cv (θ / 2))
  have trade := trade_le f shares mid (B'.cone.smul_mem t0.le (add_mem lines m)) (large_smul (half_pos p) large) (k.full b) (k.full (b + (e + F))) (fun s m => k.keeps m le_rfl)
    (fin (isConvex_add₂ (isConvex_smul cv _) mid))
  grw [Gauge.triangle, fin.wide_le L t0.le ((room.smul t0).convex cv) (isConvex_add₂ slow (B'.convex m)) (isConvex_smul cv (θ / 2 / t)) (large_smul (by positivity) large), zero_add, L.gauge_bot]
  refine (Gauge.mono_left _ (le_sup_of_le_left (cover_mono f (le_of_eq ?_) le_rfl))).trans (trade.trans ((Gauge.mono_left _ (cover_mono f (le_of_eq (by module)) le_rfl)).trans
    ((slopes M V (b + (e + F))).trans ?_)))
  · rw [smul_add, smul_smul, mul_div_cancel₀ _ t0.ne']; linear_combination (norm := module) -eq
  grw [rank_mono (add_le_add_left ((le_add_of_nonneg_right (smul_nonneg t0.le nonneg)).trans_eq eq) (θ • H)), rank,
    rank_mono (sub_le_self (t • (D + g)) (smul_nonneg p.le large.nonneg)), add_assoc (Rk _ _), ← ENNReal.coe_add, add_halves, ← small, mul_comm (δ : ℝ≥0∞), ← mul_add, add_comm _ (δ : ℝ≥0∞)]
  exact mul_le_mul_right ((Gauge.triangle ..).trans (add_le_add gap (Gauge.mono_left _ (k.mono (sub_le_self _ (smul_nonneg u0.le large.nonneg)))))) _

end FormsAsCovers.Summit.Far.Second
