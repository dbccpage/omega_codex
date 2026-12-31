import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.FamilyLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Set Seeds PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem gauge_map_sup {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) (f : Module.End R V) (U U' W W' : Submodule R V) :
    G ((U ⊔ U').map f) (W ⊔ W') ≤ G (U.map f) W + G (U'.map f) W' := by
  rw [Submodule.map_sup]; exact (G.sup_le_add ..).trans (add_le_add (G.anti_right le_sup_left) (G.anti_right le_sup_right))

variable {P I : Type} [Divisors P] {d : ℕ} {X : Model P d} {𝔅 : (P → ℝ) → Set X.self.Fn} {B : Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {H : P → ℝ} {l : Filter I} {τ m m' : ℝ}

theorem MatrixSequenceModule.Moves.sup {A : MatrixSequenceModule X} {Z Z' e s} (h : A.Moves τ Z e s) (k : A.Moves τ Z' e s) : A.Moves τ (Z ⊔ Z') e s := fun _ _ _ a b c e =>
  le_zero_iff.1 ((gauge_map_sup ..).trans (by rw [h a b c e, k a b c e, add_zero]))

theorem Deep.Loose.sup {S : Deep B H l} {Z Z'} (h : S.Loose wide τ m Z) (k : S.Loose wide τ m' Z') (x : 0 ≤ m) (y : 0 ≤ m') : S.Loose wide τ (m + m') (Z ⊔ Z') where
  mono i := (h.mono i).sup (k.mono i)
  full i a c := sup_le ((h.full i a c).trans (Submodule.comap_mono le_sup_left)) ((k.full i a c).trans (Submodule.comap_mono le_sup_right))
  bounded := (h.bounded.and k.bounded).mono fun _ e => (Gauge.sup_le_add ..).trans ((add_le_add e.1 e.2).trans (ENNReal.ofReal_add x y).ge)
  base := (h.base.and k.base).mono fun _ o e p s m => (o.1 e p s m).sup (o.2 e p s m)
  spread n e p := ((h.spread n e p).and (k.spread n e p)).mono fun _ o s m => (o.1 s m).sup (o.2 s m)
  takes a b c e ε p := ((h.takes a b c e _ (ENNReal.half_pos p.ne')).and (k.takes a b c e _ (ENNReal.half_pos p.ne'))).mono fun _ o s m =>
    ((o.1 s m).and (o.2 s m)).mono fun _ o => (gauge_map_sup ..).trans ((add_le_add o.1 o.2).trans (ENNReal.add_halves ε).le)

theorem wild_const : ∀ c : UltraPower X.k tripleUltrafilter, wild X (emb _ _ c) ∈ X.self.wideSec 0 := (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun c => by
  rw [show emb _ _ (UltraPower.mk tripleUltrafilter c) = UltraPower.mk tripleUltrafilter (emb X.k X.F ∘ c) from UltraPower.map_mk .., wild_mk]
  convert (Model.Over.NearSection₂.of_mem X.isBig_first fun q => X.self.const_mem_sec fun _ => .diag late (c q)).mem X.isBig_first convex_zero using 1
  exact congrArg mk₃ (funext fun _ => congrArg (UltraPower.mk late) (funext fun _ => (UltraPower.map_mk _ _).symm))

variable [NeZero d]

namespace Native.Limit
variable {A : Native X} (L : A.Limit) {E : P → ℝ} {W W' : ℝ × ℝ → L.host.Sub}

variable (H E W) in
def Wide : Prop := ∀ ⦃a b : ℝ × ℝ⦄ ⦃s⦄, s ∈ X.self.wideSec ((b.1 - a.1) • H + (b.2 - a.2) • E) → W a ≤ (W b).comap (L.w s)

namespace Wide
variable {L}

theorem iSup {ι : Type} {W : ι → _} (h : ∀ k, L.Wide H E (W k)) : L.Wide H E (⨆ k, W k ·) := fun _ b _ m =>
  iSup_le fun k => (h k m).trans (Submodule.comap_mono (le_iSup (W · b) k))

variable (h : L.Wide H E W)
include h

theorem sup (k : L.Wide H E W') : L.Wide H E (W ⊔ W') := fun _ _ _ m => sup_le ((h m).trans (Submodule.comap_mono le_sup_left)) ((k m).trans (Submodule.comap_mono le_sup_right))

theorem closure (c : ℝ × ℝ) : L.Wide H E fun a => (𝔤).closure (W (a + c)) := fun _ _ _ m => (Gauge.closure_mono _ (h (by simpa using m))).trans (Gauge.closure_comap ..).le

theorem mono (x : 0 ≤ H) (y : 0 ≤ E) : Monotone W := fun a b l => by
  simpa [Module.End.one_eq_id] using h (X.self.wide.one (add_nonneg (smul_nonneg (sub_nonneg.2 l.1) x) (smul_nonneg (sub_nonneg.2 l.2) y)))

theorem full (a) : L.host.Full (W a) := fun c => h (by simpa using wild_const c)

theorem null (up : 0 ≤ E) {a b e c : ℝ} {s : _ → X.self.Fn} (cv : IsConvex (e • E)) (l : b + e ≤ c) (mem : ∀ᶠ q in tripleUltrafilter, s q ∈ X.self.secs (e • E)) :
    𝔤 ((W (a, b)).map (L.w (mk₃ s))) (W (a, c)) = 0 := by
  have m : mk₃ s ∈ X.self.wideSec (e • E) := (Model.Over.mem_wideSec cv).2 ⟨s, rfl, fun V v => mem.mono fun q ⟨x, m, e⟩ =>
    Set.mem_of_eq_of_mem e.symm (Model.Over.nearby_sec (l := pure x) (s := id) m v)⟩
  exact Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (h (Model.Over.wideSec_mono (by simpa using smul_le_smul_of_nonneg_right (le_sub_iff_add_le'.2 l) up) m)))

theorem takes (x : 0 ≤ H) (y : 0 ≤ E) {ν t : ℝ} {σ s} {a b : ℝ × ℝ} {n : ℕ} (pos : 0 ≤ ν) (unit : IsUnit σ) (den : σ ∈ X.self.wideSec (ν • H))
    (num : σ * s ∈ X.self.wideSec ((t + ν) • H)) (room : a + (t + n * ν, 0) ≤ b) : n * 𝔤 ((W a).map (L.w s)) (W b) ≤ 𝔤 (W b) ⊥ := by
  obtain e | fin := eq_or_ne (𝔤 (W b) ⊥) ∞; · exact e ▸ le_top
  have mono : Monotone fun k : ℕ => W (a + (t + k * ν, 0)) := fun _ _ _ => h.mono x y (by gcongr)
  have top {k} (l : k ≤ n) := (mono l).trans (h.mono x y room)
  refine le_trans (b := ∑ _ ∈ Finset.range n, 𝔤 ((W a).map (L.w s)) (W b)) (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_rfl])
    ((Finset.sum_le_sum fun k m => ?_).trans ((Gauge.sum_chain' 𝔤 mono n).trans_le (by grw [Gauge.anti_right _ bot_le]; exact Gauge.mono_left _ (top le_rfl))))
  refine (Gauge.anti_right _ (top (Finset.mem_range_le m))).trans (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin (Gauge.mono_left _ (top (Finset.mem_range_le m)))) ?_)
  rw [Gauge.add_of_le _ (mono k.le_succ) bot_le, ← Gauge.sup_self _ ((W a).map _), Gauge.add_of_le _ le_sup_right bot_le,
    ← Gauge.map_eq _ ((Module.End.isUnit_iff _).1 (unit.map L.w)).1, Submodule.map_bot, Submodule.map_sup, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul]
  exact Gauge.mono_left _ (sup_le ((Submodule.map_le_iff_le_comap.2 (h (by simpa using num))).trans (mono (Nat.le_add_left 1 k)))
    (Submodule.map_le_iff_le_comap.2 (h (by simpa [add_mul] using den))))

end Wide

end Native.Limit

variable {E : I → B.cone} {A : I → Native X}

theorem Base.Spans.loose (spans : B.Spans 𝔅 wide) (large : IsLarge H) {h : I → (Summit.convex P).Convex} (eq : ∀ i, (h i).1 = H + E i)
    (deep : Tendsto E l B.deep) (up : ∀ i, 0 ≤ (E i).1) {L : ∀ i, (A i).Limit}
    {W : ∀ i, ℝ × ℝ → (L i).host.Sub} (k : ∀ i, (L i).Wide H (E i) (W i)) (bound : ∀ᶠ i in l, 𝔤 (W i (τ, τ)) ⊥ ≤ .ofReal m) :
    Deep.Loose wide ⟨E, h, eq, deep, fun i => (L i).host⟩ τ m W := by
  have nonneg := large.nonneg
  have moves : ∀ᶠ i in l, ∀ e ≥ 0, ∀ s, IsBased 𝔅 (E i) e s → (L i).host.Moves τ (W i) e s := bound.mono fun i size e p s o =>
    o.moves_of (L i) p ((k i).mono nonneg (up i)) (ne_top_of_le_ne_top (by simp) size) fun a b e c _ _ z lt _ s mem =>
      (k i).null (up i) (B.convex (B.cone.smul_mem z.le (E i).2)) lt.le (mem.mono fun _ o => spans.exact o)
  refine ⟨fun i => (k i).mono nonneg (up i), fun i => (k i).full, bound, ?_, fun n e p => ?_, fun {a t θ} _ _ z top ε p => ?_⟩
  · filter_upwards [moves, deep.eventually spans.secs] with i x y e p s m using x e p _ (y e p s m)
  · filter_upwards [moves, deep.eventually (spans.wide n e p)] with i x y s m using x e p.le _ (y s m)
  obtain ⟨⟨n, pn, many⟩, κ, big⟩ := And.intro (ENNReal.exists_nat_pos_mul_gt p.ne' (ENNReal.ofReal_ne_top (r := m))) (large.eventually_le X.isConvex_first).exists
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_mul_const κ).tendsto' 0 0 (zero_mul _)).eventually_le_const (show 0 < θ / n by positivity))]
    with ν (pν : 0 < ν) (narrow : ν * κ ≤ _) s ⟨_, σ, den, unit, num⟩
  have deg : ν • X.first ≤ (θ / n) • H := by grw [big, smul_smul, narrow]
  refine bound.mono fun i size => (ENNReal.mul_le_mul_iff_right (a := n) (by positivity) (by simp)).1 (le_trans ?_ many.le)
  rw [(L i).y_raise]
  exact ((k i).takes nonneg (up i) (t := t) (ν := θ / n) (s := termwise X s) (by positivity) (unit.map (termwise X)) (mem_sections_iff_termwise.1 (Diagonal.sections_mono₂ deg den)) (by rw [← map_mul]; exact mem_sections_iff_termwise.1 (Diagonal.sections_mono₂ (by grw [deg, add_smul]) num))
    (by rw [mul_div_cancel₀ _ (by positivity)]; gcongr)).trans ((Gauge.mono_left _ ((k i).mono nonneg (up i) top)).trans size)

end FormsAsCovers.Summit.Diagonal
