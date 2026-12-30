import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Uniformisation.ExpansionProperties
noncomputable section
open NumberField Filter Topology
open scoped Matrix
open ArtinSoluble.C.Zeta.EisensteinKronecker (chr tower tower_basis)
namespace ArtinSoluble.Z.K.ResidueDiscCover.FT
open ResidueDiscFormalGroup (At)
open CMTypeData.TowerAvatar (fl mat)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  [DecidableEq n] [DecidableEq n'] {L : Submodule ℤ (n × X.Φ → ℂ)} {G G' : (n × X.Φ → ℂ) → ℂ} {𝔾 : Grp k p} (Y : CoverType 𝔾 X.ι X.Φ X.conn)
  {F F' : (n → Af k) → ℂ_[p]} {U : Set (n → Af k)} {r ε : ℝ}

theorem zero_tube (t : tors L = X.M n) {c : Chart X.ι L} : 0 ∈ X.tube c ↔ 0 ∈ c.tube := by simpa only [map_zero] using CMTypeData.co_mem_tube t c 0

variable (X n) in
def W : Filter ((n → Af k) × (n → k)) where
  sets := {s | ∃ U, X.IsTube U ∧ 0 ∈ U ∧ ∀ u ∈ U ∩ zeroAt X.conn, ∀ᶠ y in fl X u, (u, y) ∈ s}
  univ_sets := let ⟨c, h⟩ := ResidueDiscFormalGroup.exists_tube X.ι (L := stdLat X.Φ n) ResidueDiscFormalGroup.zero_tors
    ⟨_, ⟨_, X.isLevel_std.tors, c, rfl⟩, (zero_tube X.isLevel_std.tors).2 h, fun _ _ => univ_mem⟩
  sets_of_superset := fun ⟨U, a, b, h⟩ le => ⟨U, a, b, fun u m => (h u m).mono fun _ k => le k⟩
  inter_sets := fun ⟨_, a, b, h⟩ ⟨_, a', b', h'⟩ => ⟨_, a.inter a', ⟨b, b'⟩, fun u m => (h u ⟨m.1.1, m.2⟩).and (h' u ⟨m.1.2, m.2⟩)⟩

theorem tendsto_W (M : Matrix n n' k) : Tendsto (fun t => (M.map (algebraMap k (Af k)) *ᵥ t.1, M *ᵥ t.2)) (W X n') (W X n) := by
  rintro s ⟨_, ⟨L, t, c, rfl⟩, c0, h⟩
  obtain ⟨L', l, t', le⟩ := CMTypeData.TowerAvatar.exists_into M t
  have := ResidueDiscFormalGroup.gd X l t'
  obtain ⟨c', z⟩ := ResidueDiscFormalGroup.exists_tube X.ι (L := L') ResidueDiscFormalGroup.zero_tors
  obtain ⟨d, e1, e2, d0, -⟩ := WeilPairingLegendre.exists_pull c' c (mat X M).mulVecLin le
  refine ⟨_, ⟨_, t', d, rfl⟩, (zero_tube t').2 (d0 0 z (by rwa [map_zero, ← zero_tube t])), fun u m => (CMTypeData.TowerAvatar.tendsto_mulVec_fl M u).eventually
    (h _ ⟨CMTypeData.TowerAvatar.mem_tube_iff_frequently.2 ((CMTypeData.TowerAvatar.tendsto_mulVec_fl M u).frequently ((CMTypeData.TowerAvatar.mem_tube_iff_frequently.1 m.1).mono fun y ⟨a, b⟩ => ?_)), CMTypeData.TowerAvatar.mulVec_zeroAt m.2 _⟩)⟩
  have m := t.ge ⟨M *ᵥ y, rfl⟩
  refine ⟨m, (c.int.2 _ m).antisymm (b.ge.trans (le_of_eq_of_le (congrArg (‖X.ι ·‖) ?_) (ResidueDiscFormalGroup.mul_le (c'.int.2 _ a))))⟩
  simp only [normalisedValue, e1, e2, Pi.mul_apply, Function.comp_apply, Matrix.mulVecLin_apply, CMTypeData.TowerAvatar.mat_emb, mul_add, add_div, neg_add, Complex.exp_add]; ring

theorem exists_max (t : tors L = X.M n) {c : Chart X.ι L} (c0 : 0 ∈ c.tube) (h : IsReg L c.gen G) :
    ∃ᶠ w in W X n, ∀ z ∈ c.tube, ‖X.ι (G z)‖ ≤ ‖X.ι (G (emb X.Φ w.2))‖ := fun ⟨U, hU, U0, no⟩ => by
  obtain ⟨u, m, max⟩ := CMTypeData.TowerAvatar.exists_max t h (hU.inter ⟨L, t, c, rfl⟩) ⟨0, U0, (zero_tube t).2 c0⟩ Set.inter_subset_right
  obtain ⟨y, no, -, e⟩ := ((no u ⟨m.1.1, m.2⟩).and (CMTypeData.TowerAvatar.Reg.ev ⟨L, t, h⟩ t m.1.2)).exists
  refine no fun z hz => ?_
  obtain ⟨z, rfl⟩ := t.le hz.1
  rw [← CMTypeData.co_mem_tube t] at hz
  rw [← (CMTypeData.TowerAvatar.at_co (CMTypeData.TowerAvatar.Reg.ev ⟨L, t, h⟩ t hz)).2]
  exact (max _ hz).trans_eq (congrArg _ e)

theorem exists_btwn {δ : ℂ} (h : ‖X.ι δ‖ < r) : ∃ a ≠ 0, ‖X.ι δ‖ ≤ ‖X.ι a‖ ∧ ‖X.ι a‖ < r := by
  obtain n | rfl := ne_or_eq δ 0
  · exact ⟨δ, n, le_rfl, h⟩
  obtain ⟨m, h⟩ := exists_pow_lt_of_lt_one ((norm_nonneg _).trans_lt h) (ResidueDiscFormalGroup.norm_p (ι := X.ι))
  exact ⟨p ^ m, pow_ne_zero _ ResidueDiscFormalGroup.p_ne, by simpa using h⟩

theorem val_bound (m : G ∈ A X n) (h : ∀ᶠ w in W X n, ‖X.ι (G (emb X.Φ w.2))‖ ≤ r) (x) : ‖val Y x G‖ ≤ r := not_lt.1 fun l => by
  obtain ⟨L, t, s, F, ⟨per, c, c0, den⟩, rfl⟩ := exists_at m
  have reg := den.isFn.isReg.smul s
  obtain ⟨w, max, le⟩ := ((exists_max t c0 reg).and_eventually h).exists
  obtain ⟨a, a0, a1, a2⟩ := exists_btwn (le.trans_lt l)
  have := val_le (Y := Y) (x := x) t (ResidueDiscFormalGroup.at_of_fn (Depth.fn_div t reg fun z m => (max z m).trans a1) c0 fun z l m => by simp [per z l m])
  rw [val_smul m, norm_mul, map_inv₀, norm_inv, inv_mul_le_one₀ (by simpa)] at this
  exact a2.not_ge this

theorem exists_eqOn (t : tors L = X.M n) {c : Chart X.ι L} (c0 : 0 ∈ c.tube) (h : IsReg L c.gen G) : ∃ G' ∈ A X n, G' =ᶠ[𝓝 0] G ∧
    ∀ u ∈ X.tube c, ∀ᶠ y in fl X u, X.ι (G' (emb X.Φ y)) = CMTypeData.TowerAvatar.ex X G u := by
  obtain ⟨w, max⟩ := (exists_max t c0 h).exists
  obtain ⟨a, a0, a1, -⟩ := exists_btwn (lt_add_one ‖X.ι (G (emb X.Φ w.2))‖)
  exact ⟨_, (A X n).smul_mem (mem_A t (ResidueDiscFormalGroup.at_ind (Depth.fn_div t h fun z m => (max z m).trans a1) c0)) a,
    (c.isAff.isOpen.eventually_mem (c.tube_subset_gen c0)).mono fun z m => by simp [m, a0],
    fun u m => (CMTypeData.TowerAvatar.Reg.ev ⟨L, t, h⟩ t m).mono fun y m => by simp [m.2, c.tube_subset_gen m.1, a0]⟩

theorem approx (h : X.IsLimit U F) (U0 : 0 ∈ U) (e : 0 < ε) : ∃ G ∈ A X n, ∀ u ∈ U, ∀ᶠ y in fl X u, ‖F u - X.ι (G (emb X.Φ y))‖ ≤ ε := by
  obtain ⟨L, t, c, G, reg, le, h⟩ := h ε e
  obtain ⟨G', m, -, e⟩ := exists_eqOn t ((zero_tube t).1 (le U0)) reg
  exact ⟨G', m, fun u m => (e u (le m)).mono fun y e => by rw [e]; exact h u m⟩

variable (X) in
def App (F : (n → Af k) → ℂ_[p]) (ε : ℝ) (G : (n × X.Φ → ℂ) → ℂ) : Prop := G ∈ A X n ∧ ∀ᶠ w in W X n, ‖F w.1 - X.ι (G (emb X.Φ w.2))‖ ≤ ε

theorem exists_app : ResidueDiscCover.Germ X F → 0 < ε → ∃ G, App X F ε G := fun ⟨U, a, b, h⟩ e =>
  let ⟨G, m, h⟩ := approx h ⟨b, fun _ _ _ => rfl⟩ e; ⟨G, m, U, a, b, h⟩

def ev (F : (n → Af k) → ℂ_[p]) (x : n → 𝔾.G) : ℂ_[p] := Classical.epsilon fun v => ∀ ε > 0, ∀ G, App X F ε G → ‖v - val Y x G‖ ≤ ε

theorem ev_spec (h : ∀ ε > 0, ∃ G, App X F ε G) (x) : ∀ ε > 0, ∀ G, App X F ε G → ‖ev Y F x - val Y x G‖ ≤ ε := by
  refine Classical.epsilon_spec (p := fun v => ∀ ε > 0, ∀ G, App X F ε G → ‖v - val Y x G‖ ≤ ε) ?_
  choose! g hg using h
  have key {ε : ℝ} {G} (e : 0 < ε) (h : App X F ε G) : ∀ᶠ d in 𝓝[>] 0, ‖val Y x (g d) - val Y x G‖ ≤ ε := by
    filter_upwards [Ioc_mem_nhdsGT e] with d ⟨d0, le⟩
    rw [← map_sub]
    exact val_bound Y (sub_mem (hg d d0).1 h.1) ((h.2.and (hg d d0).2).mono fun w h =>
      CMTypeData.TowerAvatar.add_le h.1 (CMTypeData.TowerAvatar.rev (h.2.trans le)) _ (by simp)) x
  have t := CMTypeData.TowerAvatar.converges fun ε e => ⟨_, key e (hg ε e)⟩
  exact ⟨_, fun ε e G h => le_of_tendsto (t.sub_const _).norm (key e h)⟩

theorem ev_eq {x v} (h : ∀ ε > 0, ∃ G, App X F ε G ∧ ‖v - val Y x G‖ ≤ ε) : ev Y F x = v := eq_of_forall_dist_le fun ε e =>
  let ⟨G, a, l⟩ := h ε e
  (dist_eq_norm _ _).trans_le (CMTypeData.TowerAvatar.add_le (ev_spec Y (fun ε e => (h ε e).imp fun _ => And.left) x ε e G a) (CMTypeData.TowerAvatar.rev l) _)

theorem ev_near (h : ResidueDiscCover.Germ X F) (x) (e : 0 < ε) : ∃ G, App X F ε G ∧ ‖ev Y F x - val Y x G‖ ≤ ε :=
  (exists_app h e).imp fun G a => ⟨a, ev_spec Y (fun _ => exists_app h) x ε e G a⟩

theorem ev_mem (h : ResidueDiscCover.Germ X F) : ev Y F ∈ (𝔾.ProductDisc n).hol := C.Rec.Disc.Approx.mem fun _ _ ε e =>
  let ⟨G, a⟩ := exists_app h e; ⟨_, val_hol (Y := Y) a.1, fun x _ => ev_spec Y (fun _ => exists_app h) x ε e G a⟩

theorem ev_const (c) : ev Y (fun _ : n → Af k => c) = fun _ => c := funext fun _ => ev_eq Y fun _ e =>
  let ⟨a, h⟩ := exists_near X c e
  ⟨fun _ => a, ⟨(A X n).algebraMap_mem a, .of_forall fun _ => CMTypeData.TowerAvatar.rev h.le⟩, by rw [val_C]; exact CMTypeData.TowerAvatar.rev h.le⟩

theorem ev_add (h : ResidueDiscCover.Germ X F) (h' : ResidueDiscCover.Germ X F') : ev Y (F + F') = ev Y F + ev Y F' := funext fun x => ev_eq Y fun _ e =>
  let ⟨G, a, l⟩ := ev_near Y h x e; let ⟨G', a', l'⟩ := ev_near Y h' x e
  ⟨G + G', ⟨add_mem a.1 a'.1, (a.2.and a'.2).mono fun _ h => CMTypeData.TowerAvatar.add_le h.1 h.2 _ (by simp; ring)⟩, CMTypeData.TowerAvatar.add_le l l' _ (by simp; ring)⟩

theorem ev_le (h : ResidueDiscCover.Germ X F) (r0 : 0 ≤ r) (b : ∀ᶠ w in W X n, ‖F w.1‖ ≤ r) (x) : ‖ev Y F x‖ ≤ r := le_of_forall_gt_imp_ge_of_dense fun _ e =>
  let ⟨_, a, l⟩ := ev_near Y h x (r0.trans_lt e)
  CMTypeData.TowerAvatar.add_le l (val_bound Y a.1 ((a.2.and b).mono fun _ h => CMTypeData.TowerAvatar.add_le (CMTypeData.TowerAvatar.rev h.1) (h.2.trans e.le) _) x) _

theorem ev_mul (h : ResidueDiscCover.Germ X F) (h' : ResidueDiscCover.Germ X F') : ev Y (F * F') = ev Y F * ev Y F' := funext fun x => ev_eq Y fun ε e => by
  have bd {F} : ResidueDiscCover.Germ X F → ∀ᶠ B in atTop, ∀ᶠ w in W X n, ‖F w.1‖ ≤ B := fun ⟨U, a, b, h⟩ =>
    let ⟨r, h⟩ := h.bounded; (eventually_ge_atTop r).mono fun _ l => ⟨U, a, b, fun u m => .of_forall fun _ => (h u m).trans l⟩
  obtain ⟨B, B0, b, b'⟩ := ((eventually_gt_atTop 0).and ((bd h).and (bd h'))).exists
  obtain ⟨d, d0, d1, d2⟩ : ∃ d > 0, d ≤ B ∧ d * B ≤ ε := ⟨min B (ε / B), by positivity, min_le_left .., (le_div_iff₀ B0).1 (min_le_right ..)⟩
  have key {f f' g g' : ℂ_[p]} (b : ‖f‖ ≤ B) (b' : ‖f'‖ ≤ B) (l : ‖f - g‖ ≤ d) (l' : ‖f' - g'‖ ≤ d) : ‖f * f' - g * g'‖ ≤ ε :=
    CMTypeData.TowerAvatar.add_le ((norm_mul_le_of_le l b').trans d2) ((norm_mul_le_of_le l' (CMTypeData.TowerAvatar.add_le b (CMTypeData.TowerAvatar.rev (l.trans d1)) g)).trans d2) _
  obtain ⟨G, a, l⟩ := ev_near Y h x d0
  obtain ⟨G', a', l'⟩ := ev_near Y h' x d0
  refine ⟨G * G', ⟨mul_mem a.1 a'.1, ?_⟩, by rw [val_mul a.1 a'.1]; exact key (ev_le Y h B0.le b x) (ev_le Y h' B0.le b' x) l l'⟩
  simp only [Pi.mul_apply, map_mul]
  filter_upwards [b, b', a.2, a'.2] with w using key

theorem ev_comap (h : ResidueDiscCover.Germ X F) (M : Matrix n n' k) (x) :
    ev Y (fun y => F (M.map (algebraMap k _) *ᵥ y)) x = ev Y F fun i => ∑ j, algebraMap k (Af k) (M i j) • x j := ev_eq Y fun ε e => by
  obtain ⟨G, a, l⟩ := ev_near Y h (fun i => ∑ j, algebraMap k (Af k) (M i j) • x j) e
  exact ⟨_, ⟨comp_mem M a.1, by simpa only [CMTypeData.TowerAvatar.mat_emb] using (tendsto_W M).eventually a.2⟩, by rwa [val_comp Y a.1]⟩

theorem ev_shift (hU : X.IsTube U) (U0 : 0 ∈ U) (h : X.IsLimit U F) (a : zeroAt X.connᶜ) (x) :
    ev Y (fun y => F (a.1 + y)) x = ev Y F (pts X Y a + x) := ev_eq Y fun ε e => by
  obtain ⟨G, m, near⟩ := approx h U0 e
  obtain ⟨L, t, per⟩ : ∃ L, tors L = X.M n ∧ ResidueDiscFormalGroup.Per L G :=
    let ⟨L, t, s, g, h, e⟩ := exists_at m; ⟨L, t, fun z l m => by simp [← e, h.per z l m]⟩
  obtain ⟨l, ⟨m', v⟩, c⟩ := ((val_shift Y m a x).and (CMTypeData.TowerAvatar.cauchy t a.1)).exists
  refine ⟨_, ⟨m', U, hU, U0, fun u hu => ?_⟩, ?_⟩
  · have t : Tendsto (fun y => y.1 + y.2) (fl X u ×ˢ fl X a.1) (fl X (u + a.1)) :=
      tendsto_comap_iff.2 (((tendsto_comap.comp tendsto_fst).add (tendsto_comap.comp tendsto_snd)).congr fun y => (X.co.map_add y.1 y.2).symm)
    filter_upwards [(t.eventually (near _ (hU.add_mem hu.1 a.2))).curry] with y h
    obtain ⟨l', h, c⟩ := (h.and c).exists
    rwa [add_comm u, per.eq (y := emb X.Φ y + emb X.Φ l) (by simpa using c)] at h
  · rw [v]
    exact ev_spec Y (fun _ => exists_app ⟨U, hU, U0, CMTypeData.TowerAvatar.limit_mono h Set.inter_subset_left fun _ _ => rfl⟩) _ ε e G
      ⟨m, U, hU, U0, fun u m => near u m.1⟩

theorem ev_taylor (t : tors L = X.M n) (c : Chart X.ι L) (c0 : 0 ∈ c.tube) (h : IsReg L c.gen G) (r : ℕ) (P : MvPolynomial (n × X.Φ) ℂ)
    (o : (fun z => G z - P.eval z) =O[𝓝 0] (‖·‖ ^ r)) :
    (fun x => ev Y (X.padicAvatar₂ G) x - P.eval₂ X.ι (zco X Y x)) =O[𝔾.nhd n] fun x => ‖(logs X Y · x)‖ ^ r := by
  obtain ⟨G', m, e1, e2⟩ := exists_eqOn t c0 h
  have e (x) : ev Y (X.padicAvatar₂ G) x = val Y x G' := ev_eq Y fun ε e => ⟨G', ⟨m, _, ⟨L, t, c, rfl⟩, (zero_tube t).2 c0, fun u m =>
    (e2 u m.1).mono fun y k => by simp [k, CMTypeData.TowerAvatar.Reg.avatar_eq_of_mem_tube ⟨L, t, h⟩ t m.1, e.le]⟩, by simp [e.le]⟩
  exact (((tay_val Y m).add (tay_poly Y (-P))).isBigO (o.congr' (e1.mono fun z e => by simp [e, sub_eq_add_neg]) .rfl)).congr_left
    fun x => by simp [e, sub_eq_add_neg]

end ArtinSoluble.Z.K.ResidueDiscCover.FT
