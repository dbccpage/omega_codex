import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.HullVolumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.BoundedHulls

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Double

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing _root_.FormsAsCovers.Summit.Far.Second
open Submodule (map_le_iff_le_comap)
open Subquotient₃ (ScaledKernel)
open Boxes (isConvex_add₂ isConvex_smul isConvex_congr)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {D E H : P → ℝ} {l : Filter I} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β β' : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {κ' : Diagonal.Kernel B wide β' F₀} {t t' c : ℝ} {f : ScaledKernel κ t}

local instance module_ambient_space {A : Native X} (L : A.Limit) : Module L.R (ScaledKernel.Space L.host f) := L.module

theorem cover_le {A : MatrixSequenceModule X} {U V : A.Sub} {ε} (a : Wide.IsNearlyExactOn D ε (f.scene A) U) (b : A.Full V) : 𝔤 (cover f A D U) (cover f A D V) ≤ Rk (κ.S.gen D) ⊥ * 𝔤 U V + ε :=
  a.row_le (f.full b)

theorem fades_trans {R V : I → Type} [∀ i, Ring (R i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (R i) (V i)] {G : ∀ i, Gauge (R i)} {U Y Z : ∀ i, Submodule (R i) (V i)}
    (a : TendsToZero l fun i => G i (U i) (Y i)) (b : TendsToZero l fun i => G i (Y i) (Z i)) : TendsToZero l fun i => G i (U i) (Z i) := (a.add b).mono fun _ => Gauge.triangle ..

section

variable {A : I → Native X} {L : ∀ i, (A i).Limit} {U : ∀ i, (L i).host.Sub}

variable (B l L U) in
structure Settled : Prop where
  full (i : I) : (L i).host.Full (U i)
  bounded : ∃ m : ℝ≥0, ∀ᶠ i in l, 𝔤 (U i) ⊥ ≤ m
  base {E : P → ℝ} : E ∈ B.cone → ∃ W : ∀ i, (L i).host.Sub, (TendsToZero l fun i => 𝔤 (W i) (U i)) ∧ ∀ i, ∀ s ∈ X.self.wideSec E, U i ≤ (W i).comap ((L i).w s)

theorem Settled.block_isDeepInProduct [B.deep.NeBot] {𝔅} (k : Settled B l L U) (spans : B.Spans 𝔅 wide) (f' : ScaledKernel κ' t') : IsDeepInProduct (A := (L · |>.host)) l f' U := by
  refine ⟨fun i => f'.full (k.full i), k.bounded, fun E => ?_⟩
  obtain ⟨n, maps⟩ := f'.flows.wide E
  obtain ⟨G, each⟩ := (spans.wide n 1 one_pos).exists
  obtain ⟨W, near, le⟩ := k.base (B.cone.smul_mem zero_le_one G.2)
  exact near.mono fun i => Gauge.mono_left _ (iSup₂_le fun s m => map_le_iff_le_comap.2 (le i _ ((each _ (maps m)).mem (fun _ => spans.exact) (B.convex G.2) zero_le_one)))

variable {P₀ ι α K Ψ : Type} [Divisors P₀] [Nonempty P₀] [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {d₀ n : ℕ} {X₀ : Summit.Model P₀ d₀} {H₀ : (Summit.convex P₀).Convex}
  [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {Λ : Degrees K Ψ} {π : Lined ι X₀ X} {δ : π.link.Lowering κ'.S Λ} {list : Option α → Subquotient₃.Terms X₀ X} {g : Deg H₀} in
theorem Settled.word (k : Settled B l L U) (s : Subquotient₃.Script list δ n g H) {f' : ScaledKernel κ' t'} (based : Subquotient₃.IsWide δ f') :
    TendsToZero l fun i => 𝔤 (show (L i).host.Sub from s.span (f'.scene (L i).host) (U i)) (U i) := by
  refine Degrees.IsDeep.tendsto (B := Λ) (G := fun _ => 𝔤) (φ := fun i => s.b.base (f'.scene (L i).host)) ⟨fun i c _ v m => ?_, k.bounded, fun c => ?_⟩ s.b.frame.isRing.tame
  · exact f'.full (k.full i) _ ((map_smul (emb K Ψ) s.b.g⁻¹ c ▸ δ.consts (s.b.g⁻¹ • c) :)) v m
  obtain ⟨G, mem⟩ := based c
  obtain ⟨W, near, le⟩ := k.base G.2
  exact near.mono fun i => Gauge.mono_left _ (iSup₂_le fun x m => map_le_iff_le_comap.2 (le i _ (mem _ (Λ.copy s.b.g⁻¹ m))))

end

variable {A : I → MatrixSequenceModule X} {Z Z' N : ∀ i, (A i).Sub} (L : ∀ i, (native f (A i)).Limit)

variable (D Z E) in
abbrev block (i) : (L i).host.Sub := (L i).hull (cover f (A i) D (Z i)) E

variable (D Z) in
abbrev limitRow (i) : (L i).host.Sub := (L i).lim (cover f (A i) D (Z i))

variable (k : IsBaseLattice H l f Z) (room : HasRoom D H)

include k

theorem inf_of_full_of_inside_cone (full : ∀ i, (A i).Full (N i)) (base : ∀ E : B.cone, Inside (𝓢 := (f.scene <| A ·)) l (fun i => κ.S.spread (N := (f.scene (A i)).N) E (N i)) N) :
    IsBaseLattice H l f fun i => Z i ⊓ N i :=
  have both i : (A i).Full (Z i ⊓ N i) := fun c _ m => ⟨k.full i c m.1, full i c m.2⟩
  { k with
    full := both
    deep := ⟨fun i => f.full (both i), k.deep.bounded.imp fun _ h => h.mono fun _ => (Gauge.mono_left _ inf_le_left).trans,
      fun E => (TendsToZero.add (k.deep.base E) (base E)).mono fun _ => le_trans (Gauge.mono_left _ (le_inf (iSup₂_mono fun _ _ => Submodule.map_mono inf_le_left)
        (iSup₂_mono fun _ _ => Submodule.map_mono inf_le_right))) (Gauge.inf_inf ..)⟩ }

theorem eventually_isFinite_of_hasGenericLengths (snug : Wide.HasGenericLengths l (f.scene <| A ·) N) : ∀ᶠ i in l, IsFinite f (N i) := (snug (isConvex_smul k.convex t k.pos.le) one_pos).mono fun i fin D cv => by
  obtain ⟨c, le, p⟩ := (((large_smul k.pos k.large).eventually_le cv).and (eventually_ge_atTop 0)).exists
  exact ne_top_of_le_ne_top ((spanned_cover f (N i) k.pos.le).finite k.large fin.finite (isConvex_smul k.convex c) (smul_nonneg p k.large.nonneg))
    (Gauge.mono_left _ (cover_mono f (le.trans (smul_comm ..).le) le_rfl))

include room

theorem hasRoom_add_smul (z : 0 ≤ c) : HasRoom (D + t • c • H) H := room.add (isConvex_smul (isConvex_smul k.convex c) t k.pos.le)

theorem row_le_block (z : 0 ≤ c) : TendsToZero l fun i => 𝔤 (limitRow (D + t • c • H) Z L i) (block D (c • H) Z L i) := by
  have less : HasRoom (t⁻¹ • D) H := room.elim fun x ⟨p, cv⟩ => ⟨t⁻¹ * x, mul_pos (inv_pos.2 k.pos) p, isConvex_congr (isConvex_smul cv t⁻¹ (inv_pos.2 k.pos).le)⟩
  refine tendsto_const_nhds.congr' (k.finite.mono fun i fin => .symm ?_)
  simpa only [smul_inv_smul₀ k.pos.ne'] using
    fin.le_hull (t0 := k.pos) (cv := k.convex) (large := k.large) (room := less) (L i) (isConvex_smul k.convex c) (smul_nonneg z k.large.nonneg)

theorem block_le_row {i} (fin : IsFinite f (N i)) (z : 0 ≤ c) (m : E ∈ B.cone) {θ : ℝ} (p : 0 < θ) :
    𝔤 (block D (c • H + E) N L i) (limitRow (D + t • c • H + θ • H + t • E) N L i) = 0 := by
  convert fin.hull_le (L i) k.pos.le (room.convex k.convex) (isConvex_add₂ (isConvex_smul k.convex c) (B.convex m)) (isConvex_smul k.convex _ (div_pos p k.pos).le)
    (add_nonneg (smul_nonneg z k.large.nonneg) (k.nonneg m)) (large_smul (div_pos p k.pos) k.large) using 0
  rw [smul_add, smul_smul t (θ / t), mul_div_cancel₀ _ k.pos.ne', show D + (t • (c • H + E) + θ • H) = D + t • c • H + θ • H + t • E by module]

theorem fades_limitRow_of_higher_rows {U : ∀ i, (L i).host.Sub} (m : E ∈ B.cone) (h : ∀ θ > (0 : ℝ), TendsToZero l fun i => 𝔤 (U i) (limitRow (D + θ • H + t • E) Z L i)) :
    TendsToZero l fun i => 𝔤 (U i) (limitRow D Z L i) := ENNReal.tendsto_nhds_zero.2 fun ε pos => by
  have half := ENNReal.half_pos pos.ne'
  obtain ⟨θ, small, p, -⟩ := ((k.deep.eventually_gap k.convex k.large room k.shares k.full half).and (room.eventually k.convex)).exists
  filter_upwards [small _ (B.cone.smul_mem k.pos.le m) (smul_nonneg k.pos.le (k.nonneg m)), Tendsto.eventually_le_const half (h θ p)] with i a b
  exact (Gauge.triangle ..).trans ((add_le_add b (((L i).gauge ..).trans ((Gauge.anti_right _ (cover_mono f (sub_le_self _ (smul_nonneg p.le k.large.nonneg)) le_rfl)).trans a))).trans
    (ENNReal.add_halves _).le)

theorem fades_rows (k' : IsBaseLattice H l f Z') (near : TendsToZero l fun i => 𝔤 (Z' i) (Z i)) : TendsToZero l fun i => 𝔤 (limitRow D Z' L i) (limitRow D Z L i) :=
  ENNReal.tendsto_nhds_zero.2 fun ε pos => by
    have half := ENNReal.half_pos pos.ne'; have cv := room.convex k.convex
    filter_upwards [Wide.HasGenericLengths.of κ.free k'.deep cv half, Tendsto.eventually_le_const half (near.mul _ (κ.free.finite cv))] with i a b
    exact ((L i).gauge ..).trans ((cover_le (A := A i) (U := Z' i) a (k.full i)).trans ((add_le_add b le_rfl).trans (ENNReal.add_halves _).le))

theorem fades_block_limitRow (z : 0 ≤ c) (m : E ∈ B.cone) {θ : I → ℝ} (lim : Tendsto θ l (𝓝 0)) : TendsToZero l fun i => 𝔤 (block D ((c + θ i) • H + E) Z L i) (limitRow (D + t • c • H) Z L i) := by
  refine fades_limitRow_of_higher_rows L k (hasRoom_add_smul k room z) m fun x p => tendsto_const_nhds.congr' ?_
  obtain ⟨y, q, small⟩ := exists_pos_mul_lt p t
  filter_upwards [k.finite, lim.eventually_le_const q] with i fin le
  have null := block_le_row L k room fin (add_nonneg z q.le) m (sub_pos.2 small)
  rw [show D + t • (c + y) • H + (x - t * y) • H = D + t • c • H + x • H by module] at null
  have sub : block D ((c + θ i) • H + E) Z L i ≤ block D ((c + y) • H + E) Z L i :=
    LatticeTranslates.spanned_mono (add_le_add (smul_le_smul_of_nonneg_right (add_le_add le_rfl le) k.large.nonneg) le_rfl)
  exact (nonpos_iff_eq_zero.1 ((Gauge.mono_left 𝔤 sub).trans null.le)).symm

theorem fades_block (k' : IsBaseLattice H l f Z') (near : TendsToZero l fun i => 𝔤 (Z' i) (Z i)) (z : 0 ≤ c) (m : E ∈ B.cone) {θ : I → ℝ} (lim : Tendsto θ l (𝓝 0)) :
    TendsToZero l fun i => 𝔤 (block D ((c + θ i) • H + E) Z' L i) (block D (c • H) Z L i) :=
  fades_trans (fades_block_limitRow L k' room z m lim) (fades_trans (fades_rows L k (hasRoom_add_smul k room z) k' near) (row_le_block L k room z))

theorem fades_base (z : 0 ≤ c) (m : E ∈ B.cone) : TendsToZero l fun i => 𝔤 (block D (c • H + E) Z L i) (limitRow (D + t • c • H) Z L i) :=
  fades_limitRow_of_higher_rows L k (hasRoom_add_smul k room z) m fun _ p => tendsto_const_nhds.congr' (k.finite.mono fun _ fin => (block_le_row L k room fin z m p).symm)

theorem settled_row : Settled B l L (limitRow D Z L) :=
  ⟨fun i => (L i).full (full_cover f), (k.bounded (room.convex k.convex)).imp fun _ h => h.mono fun i => ((L i).gauge_bot _).trans,
    fun m => ⟨_, k.tendsToZero_hull L room m, fun _ _ m _ => LatticeTranslates.mem_spanned m⟩⟩

theorem settled_block (z : 0 ≤ c) : Settled B l L (block D (c • H) Z L) := by
  obtain ⟨m, size⟩ := (settled_row L k (hasRoom_add_smul k room z)).bounded
  refine ⟨fun i c => LatticeTranslates.spanned_keeps (by rw [sub_self]; exact wild_const c), ⟨1 + m, ?_⟩,
    fun m => ⟨_, fades_trans (fades_base L k room z m) (row_le_block L k room z), fun _ _ m => LatticeTranslates.spanned_keeps (by rwa [add_sub_cancel_left])⟩⟩
  filter_upwards [size, Tendsto.eventually_le_const one_pos (fades_base L k room z B.cone.zero_mem)] with i a b
  rw [add_zero] at b; rw [ENNReal.coe_add]; exact (Gauge.triangle ..).trans (add_le_add b a)

theorem isRows_block [B.deep.NeBot] {𝔅} (spans : B.Spans 𝔅 wide) (f' : ScaledKernel κ' t') (t0 : 0 < t') :
    IsRows (𝓢 := fun i => f'.scene (L i).host) (H := H) (l := l) fun a => block D ((a / t') • H) Z L :=
  ⟨κ'.free, k.convex, k.large, fun z => (settled_block L k room (div_nonneg z t0.le)).block_isDeepInProduct spans f', fun {a e _} i _ _ le =>
    f'.times_le (A := (L i).host) fun z m => (L i).y_raise z ▸ LatticeTranslates.spanned_keeps (show z ∈ secs X _ from f'.flows.secs.1 (sections_mono₂
      (le.trans_eq (by rw [smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ t0.ne', mul_div_cancel₀ _ t0.ne', sub_smul])) m))⟩

variable [∀ i, Boxes.Faithful (L i)] (snug : Wide.HasGenericLengths l (f.scene <| A ·) N) (both : IsBaseLattice H l f fun i => Z i ⊓ N i)

include snug both

theorem fades_meet (z : 0 ≤ c) (m : E ∈ B.cone) :
    TendsToZero l fun i => 𝔤 (block D (c • H + E) Z L i ⊓ block D (c • H + E) N L i) (limitRow (D + t • c • H) (fun i => Z i ⊓ N i) L i) := by
  have later := hasRoom_add_smul k room z
  refine fades_limitRow_of_higher_rows L both later m fun θ p => ENNReal.tendsto_nhds_zero.2 fun ε pos => ?_
  have cv := isConvex_add₂ (isConvex_add₂ (later.convex k.convex) (isConvex_smul k.convex θ)) (isConvex_smul (B.convex m) t k.pos.le); have half := ENNReal.half_pos pos.ne'
  filter_upwards [k.finite, eventually_isFinite_of_hasGenericLengths k snug, Wide.HasGenericLengths.of κ.free k.deep cv half, snug cv half] with i x y a b
  have null := (Gauge.inf_inf ..).trans (add_le_add (block_le_row L k room x z m p).le (block_le_row L k room y z m p).le)
  generalize D + t • c • H + θ • H + t • E = D at *
  have meet := (lim_square (L i) (fun _ a b => (Boxes.Faithful.size le_rfl a b).ge) (π := .id) (π' := .id) (fun _ _ => rfl) (by simp only [Submodule.map_id, implies_true])
    (full_cover f) (full_cover f) (x cv) (y cv)).2
  have near := (a.square b (σ := .id) (τ := .id) ⟨fun _ _ => rfl, fun _ _ => rfl⟩).2.2
  exact ((Gauge.triangle ..).trans (add_le_add null ((Gauge.triangle ..).trans (add_le_add meet.le (((L i).gauge ..).trans near))))).trans_eq (by simp only [zero_add, ENNReal.add_halves])

theorem settled_meet (z : 0 ≤ c) : Settled B l L fun i => block D (c • H) Z L i ⊓ block D (c • H) N L i := by
  have keeps i {E s} (m : s ∈ X.self.wideSec (E - c • H)) : block D (c • H) Z L i ⊓ block D (c • H) N L i ≤ (block D E Z L i ⊓ block D E N L i).comap ((L i).w s) :=
    fun _ o => ⟨LatticeTranslates.spanned_keeps m o.1, LatticeTranslates.spanned_keeps m o.2⟩
  exact ⟨fun i c => keeps i (by rw [sub_self]; exact wild_const c), (settled_block L k room z).bounded.imp fun _ h => h.mono fun _ => (Gauge.mono_left _ inf_le_left).trans,
    fun m => ⟨_, (fades_trans (fades_meet L k room snug both z m) (row_le_block L both room z)).mono fun i =>
      Gauge.anti_right _ (le_inf ((L i).hull_mono (cover_mono f le_rfl inf_le_left)) ((L i).hull_mono (cover_mono f le_rfl inf_le_right))),
      fun i _ m => keeps i (by rwa [add_sub_cancel_left])⟩⟩

variable [∀ i, LosProperty (L i)] {P₀ ι α K Ψ : Type} [Divisors P₀] [Nonempty P₀] [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {d₀ n : ℕ} {X₀ : Summit.Model P₀ d₀}
  {H₀ : (Summit.convex P₀).Convex} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {Λ : Degrees K Ψ} {π : Lined ι X₀ X} {δ : π.link.Lowering κ'.S Λ}
  {list : Option α → Subquotient₃.Terms X₀ X} {g : Deg H₀}

set_option maxHeartbeats 800000 in
theorem fades_unlifted (s : Subquotient₃.Script list δ n g H) {f' : ScaledKernel κ' t'} (based : Subquotient₃.IsWide δ f') (t0 : 0 < t') (a0 : 0 ≤ s.a) {Y' V : ∀ i, (L i).host.Sub}
    (high : ∀ᶠ i in l, Y' i ≤ block D ((2 * s.a / t') • H) Z L i ⊓ block D ((2 * s.a / t' + 1) • H) N L i) (low : ∀ᶠ i in l, block D 0 Z L i ⊓ block D 0 N L i ≤ V i) (r) :
    TendsToZero l fun i => s.unlifted (f'.scene (L i).host) (fun b => block D ((b.level * s.a / t') • H) Z L i) (Y' i) (V i) r := by
  have z (b : Subquotient₃.Block α) : 0 ≤ b.level * s.a / t' := by positivity
  have top : 0 ≤ 2 * s.a / t' + 1 := by positivity
  have left {E i} : block D E (fun i => Z i ⊓ N i) L i ≤ block D E Z L i := (L i).hull_mono (cover_mono f le_rfl inf_le_left)
  refine both.fades_unlifted L s based t0 a0 one_pos (E := fun o => D + t • ((Subquotient₃.Block.level (α := α) (o.elim .main .rel) : ℕ) * s.a / t') • H) (hasRoom_add_smul k room top)
    (fun o => ⟨hasRoom_add_smul k room (z _), ?_⟩) r (fun o => ?_) (fun o => (row_le_block L both room (z (o.elim .main .rel))).of_le (low.mono fun i le => Gauge.anti_right _ ?_)) ?_
  · rw [add_assoc, ← smul_add, ← add_smul]
    refine add_le_add le_rfl (smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_right ?_ k.large.nonneg) k.pos.le)
    have := div_nonneg a0 t0.le
    cases o <;> simp only [Option.elim, Subquotient₃.Block.level, mul_div_assoc, Nat.cast_zero, Nat.cast_one] <;> linarith only [this]
  · have a := fades_base L k room (z (o.elim .main .rel)) B.cone.zero_mem
    rw [add_zero] at a
    exact (fades_trans ((settled_block L k room (z (o.elim .main .rel))).word s based) a).mono fun i => Gauge.anti_right _ ((L i).mono (cover_mono f le_rfl le_top))
  · cases o; swap; exact left
    simp only [Option.elim, Subquotient₃.Block.level, Nat.cast_zero, zero_mul, zero_div, zero_smul]
    exact (le_inf left ((L i).hull_mono (cover_mono f le_rfl inf_le_right))).trans le
  have a := fades_meet L k room snug both top B.cone.zero_mem
  rw [add_zero] at a
  exact (fades_trans ((settled_meet L k room snug both top).word s based) a).of_le (high.mono fun i le => Gauge.mono_left _ (word_mono le_rfl
    (le.trans (inf_le_inf_right _ (LatticeTranslates.spanned_mono (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) k.large.nonneg))))))

end FormsAsCovers.Summit.Far.Double
