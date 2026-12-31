import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.CodesFromLengthsReveal
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.BlockHulls
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.SecondAveragingBlocks

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open Filter Topology QuaternionForms Subquotient₃ _root_.FormsAsCovers.Summit.Diagonal _root_.FormsAsCovers.Summit.Diagonal.LatticeTranslates
open Submodule (comap_mono)
open Second (TendsToZero)
open Double (Settled fades_trans)
open Grand.Limit (Divisors IsConvex)
open Grand.Variety (Consts Serves)
open GaussianFoundations.Laurent (OpField)
open Words (length)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I ι : Type} [Divisors P] {d n k : ℕ} [NeZero d] {X : Summit.Model P d} {D E H Z : P → ℝ} {l : Filter I} {B : Diagonal.Base X}

section
variable {A : Native X} (L : A.Limit) {U V : A.Sub} {S : Set X.self.Ring} {F N : ℕ → A.Sub}

theorem hull_sup : L.hull (U ⊔ V) D ≤ L.hull U D ⊔ L.hull V D := spanned_le fun _ m _ i => by
  obtain ⟨_, a, _, b, rfl⟩ := Submodule.mem_sup.1 ((L.tends.sup U V).le i)
  rw [map_add]; exact Submodule.add_mem_sup (mem_spanned m a) (mem_spanned m b)

variable (split : ∀ V, L.hull V (D + E) ≤ L.hull (⨆ s ∈ S, V.map (acting A s)) D)
include split

theorem IsLadder.twist (h : IsLadder (acting A) S n F N) (lt : k < n) : L.hull (F k) (D + E) ≤ L.hull (F (k + 1)) D ⊔ L.hull (N (k + 1)) D :=
  (split _).trans ((L.hull_mono (iSup₂_le fun _ => h.step lt)).trans (hull_sup L))

theorem Raises.twist (h : Raises (acting A) S N) (k) : L.hull (N k) (D + E) ≤ L.hull (N (k + 1)) D := (split _).trans (L.hull_mono (iSup₂_le (h k)))

end

variable {A : I → Native X} {L : ∀ i, (A i).Limit} {U V : ∀ i, (L i).host.Sub}

theorem settled_inf (a : Settled B l L U) (b : Settled B l L V) : Settled B l L fun i => U i ⊓ V i := by
  refine ⟨fun i c => inf_le_inf (a.full i c) (b.full i c), a.bounded.imp fun _ h => h.mono fun _ => (Gauge.mono_left _ inf_le_left).trans, fun m => ?_⟩
  obtain ⟨⟨x, p, u⟩, y, q, v⟩ := And.intro (a.base m) (b.base m)
  exact ⟨fun i => x i ⊓ y i, tendsto_nhds_bot_mono' (p.add q) fun i => (𝔤).inf_inf (x i) (y i) (U i) (V i), fun i s k => inf_le_inf (u i s k) (v i s k)⟩

theorem settled_null (a : Settled B l L U) (full : ∀ i, (L i).host.Full (V i)) (same : ∀ i, 𝔤 (V i) (U i) = 0 ∧ 𝔤 (U i) (V i) = 0) : Settled B l L V :=
  ⟨full, a.bounded.imp fun _ h => h.mono fun i k => (Gauge.triangle ..).trans (add_le_of_nonpos_of_le (same i).1.le k), fun m => let ⟨W, p, u⟩ := a.base m
    ⟨((𝔤).closure <| W ·), tendsto_nhds_bot_mono' p fun i => (Gauge.closure_left ..).trans_le ((Gauge.triangle ..).trans (add_le_of_nonpos_right (same i).2.le)),
      fun i s k => (((Gauge.le_closure_iff _).2 (same i).1).trans (Gauge.closure_mono _ (u i s k))).trans (Gauge.closure_comap ..).le⟩⟩

theorem IsPlateau.fades {F N D k m} (h : IsPlateau (ι := ι) l L F N Z D k m 1) (β) : TendsToZero l fun i => 𝔤 ((L i).hull (F β i (k i + m i)) (D β i)) ((L i).hull (F β i (k i)) (D β i)) :=
  (h.step β).congr fun _ => by simp

theorem IsPlateau.hullStep_settled_of_isPlateau {F N D k m} (h : IsPlateau (ι := ι) l L F N Z D k m 1) (big : ∀ E ∈ B.cone, ∃ a : ℕ, E ≤ a • Z) (β) {V : ∀ i, (A i).Sub}
    (mem : ∀ i, V i ∈ Set.Icc (F β i (k i)) (F β i (k i + m i))) (bounded : ∃ x : ℝ≥0, ∀ᶠ i in l, 𝔤 ((L i).hull (V i) (D β i)) ⊥ ≤ x) : Settled B l L fun i => (L i).hull (V i) (D β i) :=
  ⟨fun i c => spanned_keeps (by rw [sub_self]; exact wild_const c), bounded, fun m => let ⟨a, le⟩ := big _ m
    ⟨_, tendsto_nhds_bot_mono' (fades_trans (h.deep β a) (h.fades β)) fun i => Gauge.anti_right _ ((L i).hull_mono (mem i).1),
      fun i _ k => ((L i).hull_mono (mem i).2).trans (spanned_keeps (Model.Over.wideSec_mono (le.trans_eq (add_sub_cancel_left ..).symm) k))⟩⟩

variable {P₀ α K Ψ : Type} [Divisors P₀] [Nonempty P₀] [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {d₀ : ℕ} {X₀ : Summit.Model P₀ d₀} {H₀ : (Summit.convex P₀).Convex} [OpField K]
  [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {Λ : Degrees K Ψ} {wide β F₀} {κ : Diagonal.Kernel B wide β F₀} {π : Lined ι X₀ X} {δ : π.link.Lowering κ.S Λ} {list : Option α → Terms X₀ X}
  {g : Deg H₀} {t : ℝ} (s : Script list δ n (t • g) H) {f : ScaledKernel κ t} {ε : ℝ≥0}

theorem settled_finite (based : Subquotient₃.IsWide δ f) (h : Settled B l L V) : ∀ᶠ i in l, 𝔤 (show (L i).host.Sub from s.span (f.scene (L i).host) (V i)) ⊥ ≠ ∞ := h.bounded.elim fun _ b =>
  ((Tendsto.eventually_le_const one_pos (h.word s based)).and b).mono fun _ k => ne_top_of_le_ne_top (by simp) ((Gauge.triangle ..).trans (add_le_add k.1 k.2))

theorem eventually_plain {c O} {𝓢 : I → κ.S.Scene (B := B) c} (fits : s.Fits O) (contracts : ∀ i, Contracts (𝓢 i)) {Y : ∀ i, Block α → Submodule (𝓢 i).R (𝓢 i).N} {Y' Z' : ∀ i, Submodule (𝓢 i).R (𝓢 i).N}
    (deep : ∀ k, Pairing.IsDeep (𝓢 := 𝓢) l (Y · k)) (finite : ∀ k, ∀ᶠ i in l, (𝓢 i).G (s.plain (𝓢 i) (Y i k)) ⊥ ≠ ∞)
    (last : ∀ᶠ i in l, (κ.S.IsFull (Z' i) ∧ (𝓢 i).G (s.plain (𝓢 i) (Z' i)) ⊥ ≠ ∞) ∧ Y i .sub ≤ Y i .main ⊓ Z' i) (top : ∀ i, ∀ k ≠ .top, κ.S.times (secs X (s.a • H)) (Y i k) ≤ Y i .top)
    (lifts : ∀ r, TendsToZero l fun i => s.unlifted (𝓢 i) (Y i) (Y' i) (Z' i) r) (pos : 0 < ε) : ∀ᶠ i in l, ArePlain ε (𝓢 i) s (Y i) (Y' i) (Z' i) := by
  filter_upwards [last, eventually_all.2 finite, eventually_all.2 fun r => Tendsto.eventually_le_const (ENNReal.coe_pos.2 pos) (lifts r),
    eventually_all.2 fun k => (s.b.tendsto_corners κ.free contracts (deep k) fun v => π.up_zero ▸ fits.full v 0 le_rfl).eventually_le_const (ENNReal.coe_pos.2 pos)] with i last small lifts filled
  exact ⟨fun k => ⟨(deep k).full i, small k⟩, last.1, last.2, top i, filled, lifts⟩

section
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {G : Gauge R} {Y hi lo : ι → Submodule R M} {U V Z r : Submodule R M} {j : ι}

theorem gauge_inf_le_add (a : G V U ≤ ε) (b : G (U ⊓ lo j) r ≤ ε) (le : U ⊓ r ≤ Z) : G (V ⊓ lo j) Z ≤ ↑(ε + ε) :=
  (G.anti_right le).trans (worse (via (via_inf a (via_le le_rfl)) (via (via_le (le_inf inf_le_left le_rfl)) (via_inf (via_le le_rfl) b))))

theorem comap_single : (Submodule.pi .univ lo).comap (.single R (fun _ => M) j) = lo j := le_antisymm (fun _ m => by simpa using m j trivial) (Submodule.le_comap_single_pi lo)

theorem gauge_block : G (hi j) (Y j ⊔ lo j) ≤ G (.pi .univ hi) (.pi .univ Y ⊔ .pi .univ lo) := by
  rw [← comap_single (lo := hi)]
  refine le_trans (G.anti_right fun v m => ?_) ((G.map_left ..).ge.trans (G.mono_left (Submodule.map_comap_le (.single R (fun _ => M) j) _)))
  obtain ⟨_, a, _, b, e⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 m)
  exact Submodule.mem_sup.2 ⟨_, a j trivial, _, b j trivial, by simpa using congrFun e j⟩

theorem gauge_proj : G (.pi .univ Y ⊓ .pi .univ lo) (Z.comap (.proj (φ := fun _ => M) j)) ≤ G (Y j ⊓ lo j) Z :=
  (G.map_left ..).ge.trans (G.mono_left (Submodule.map_le_iff_le_comap.2 fun _ m => ⟨m.1 j trivial, m.2 j trivial⟩))

end

end FormsAsCovers.Summit.Far.Wide
