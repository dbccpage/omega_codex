import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Lengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Lattices

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule Topology
open Filter (atTop Tendsto)
open Tiles (Space gauge_sup_le map_comm)
open Bound.Flat (Values)
open Words (Lat length)
open scoped ENNReal

variable {K F P I : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {f D E G : P → ℝ} {b m n : ℕ} {ε : ℝ}

namespace Cross
variable (X : Cross S f) (B : Bundle S r D₀)

theorem keeps_hi {a} (s : a ∈ X.degrees.sec n) : (X.hi B G).map (B.φ a) ≤ X.hi B G := (B.map_loc _ (nsmul_mem X.mem n) s G).trans (B.loc_le _ n le_rfl)

theorem keeps_lo {a} (s : a ∈ X.degrees.sec n) : (X.lo B b m G).map (B.φ a) ≤ X.lo B b m G := (Submodule.map_sup ..).trans_le (sup_le_sup (X.keeps_hi B s) (X.keeps_hi B s))

variable (G) in
structure Thin where
  x : Fin (r + 1) → Module.End B.R B.N
  central (i a) : Commute (x i) (B.φ a)
  le (i D) : (X.hi B D).map (x i) ≤ X.hi B (G + D)
  onto : X.hi B G ≤ ⨆ i, (X.hi B 0).map (x i)

def thin (flat : G ∈ X.flat) : X.Thin G B := Nonempty.some <| by
  obtain ⟨t, dom⟩ := flat
  obtain ⟨x, -, central, keeps, onto⟩ := B.axes dom.1
  exact ⟨x, central, fun i D => (B.natural_loc _ (central i) (keeps i) D).trans (B.loc_le _ t), iSup_le fun n => (B.mono (X.more t)).trans
    ((onto _ (nsmul_mem dom.2 (r + 1)) (X.more (2 * t * (r + 1))) _ (add_mem dom.1 (nsmul_mem X.mem n))).trans
      (iSup_mono fun _ => map_mono (B.row_le_loc _ (n + 2 * t * (r + 1)))))⟩

namespace Thin
variable {X B} (T : X.Thin G B)

def row (b m n : ℕ) : B.Sub := ⨆ i, (B.row (X.poles r b + m • f + n • X.A)).map (T.x i)

theorem keeps {a c} (s : a ∈ X.degrees.sec c) : (T.row b m n).map (B.φ a) ≤ T.row b m (n + c) :=
  (Submodule.map_iSup ..).trans_le (iSup_mono fun i => (map_comm (T.central i a).symm).trans_le (map_mono ((B.keeps _ (nsmul_mem X.mem c) s).trans B.congr)))

theorem iSup_row : ⨆ n, T.row b m n = X.hi B G := le_antisymm
  (iSup₂_le fun n i => (map_mono (B.row_le_loc _ ((r + 1) ^ 2 * (b + 1 + 1) + m + n) (by grw [nsmul_le_nsmul_right X.fast.2.2.2 m, poles]; exact le_of_eq (by module)))).trans
    ((T.le i 0).trans (B.loc_le _ 0)))
  (T.onto.trans (iSup_le fun i => (Submodule.map_iSup ..).trans_le (iSup_mono fun _ => le_iSup_of_le i
    (map_mono (B.mono (add_le_add (add_nonneg (nsmul_nonneg X.nonneg _) (nsmul_nonneg X.fast.2.2.1 m)) le_rfl))))))

theorem spans : X.hi B G ≤ T.row b m 0 ⊔ X.lo B b m G := T.onto.trans <| iSup_le fun i => (map_mono (layer_spans B b m)).trans <| (Submodule.map_sup ..).trans_le <|
  sup_le_sup (le_iSup_of_le i (map_mono B.congr)) ((Submodule.map_sup ..).trans_le (sup_le_sup ((T.le ..).trans (B.loc_le _ 0)) ((T.le ..).trans (B.loc_le _ 0))))

theorem gauge_le (Z Y : B.Sub) : B.G (⨆ i, Z.map (T.x i)) (⨆ i, Y.map (T.x i)) ≤ .ofReal (r + 1) * B.G Z Y := by
  have := (B.G.finsetSup_le .univ (Z.map <| T.x ·) (⨆ i, Y.map (T.x i))).trans (Finset.sum_le_card_nsmul _ _ (B.G Z Y) fun i _ => (B.G.anti_right (le_iSup _ i)).trans (B.G.map_le ..))
  simpa [Finset.sup_univ_eq_iSup, ENNReal.ofReal_add] using this

omit T in
theorem mem : X.poles r b + m • f + n • X.A ∈ S.cone := add_mem (add_mem poles_mem (nsmul_mem X.fast.1 m)) (nsmul_mem X.mem n)

theorem size_le : B.G (T.row b m n) ⊥ ≤ .ofReal (r + 1) * B.G (B.row (X.poles r b + m • f + n • X.A)) ⊥ := (B.G.anti_right (by simp)).trans (T.gauge_le ..)

end Thin

variable (r D₀) in
theorem exists_square (n : ℕ) (pos : 0 < ε) : ∃ c ≥ 0, ∀ ⦃b m : ℕ⦄, 1 ≤ b → b ≤ m →
    D₀.square (X.poles r b + m • f + n • X.A) ≤ S.dot (X.poles r b + m • f) (X.poles r b + m • f) + (ε * b + c) * m := by
  have a0 := S.nonneg X.mem X.mem; have f0 := S.nonneg X.mem X.fast.1
  obtain ⟨N, eq⟩ : ∃ N : ℕ, 3 * (r + 1) ^ 2 + n = N := ⟨_, rfl⟩
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (2 * N * (N * S.dot X.A X.A + 2 * S.dot X.A f))
  obtain ⟨D, near⟩ := D₀.near δ0; have := D.nonneg X.mem; have := D.nonneg X.fast.1
  refine ⟨2 * (n * (N * S.dot X.A X.A + S.dot X.A f) + N * D.lin X.A + D.lin f + D.c), by positivity, fun b m p q => ?_⟩
  grw [D₀.le, near _ Thin.mem, add_right_comm (X.poles r b), X.dot_long, X.dot_long, poles]
  have x : (r + 1) ^ 2 * (b + 1 + 1) + n ≤ N * b := by rw [← eq]; nlinarith only [p]
  generalize (r + 1) ^ 2 * (b + 1 + 1) = k at x
  simp only [← Nat.cast_smul_eq_nsmul ℝ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rify at x p q
  have y : (k + n : ℝ) ≤ N * m := by grw [x, q]
  linear_combination b * m * small.le + 2 * δ * S.dot X.A X.A * mul_le_mul x y (by positivity) (by positivity) + 4 * δ * m * S.dot X.A f * x +
    2 * (n * S.dot X.A X.A + D.lin X.A) * y + 2 * D.c * p.trans q + n ^ 2 * a0

variable (r D₀) in
theorem exists_thin : ∃ c ≥ 0, ∀ ⦃B : Bundle S r D₀⦄ ⦃G⦄ (T : X.Thin G B) ⦃b m : ℕ⦄, 1 ≤ b → b ≤ m → B.G (T.row b m 0) ⊥ ≤ .ofReal (c * (b * (m * B.u))) := by
  obtain ⟨c, c0, le⟩ := X.exists_square r D₀ 0 one_pos; have a0 := S.nonneg X.mem X.mem; have f0 := S.nonneg X.mem X.fast.1
  refine ⟨(r + 1) * (9 * (r + 1) ^ 4 * S.dot X.A X.A + 6 * (r + 1) ^ 2 * S.dot X.A f + 1 + c) / 2, by positivity, fun B G T b m p q => ?_⟩
  have u0 := B.pos
  grw [T.size_le, B.small Thin.mem, ← ENNReal.ofReal_mul (by positivity), le p q, X.dot_long]
  simp only [poles, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, LinearMap.smul_apply, smul_eq_mul]; push_cast
  rify at p q
  have x : (b + 2 : ℝ) ≤ 3 * b := by linarith
  exact ENNReal.ofReal_le_ofReal (by linear_combination (r + 1) * B.u / 2 * ((r + 1) ^ 4 * S.dot X.A X.A *
    mul_le_mul x (show (b + 2 : ℝ) ≤ 3 * m by linarith) (by positivity) (by positivity) + 2 * m * (r + 1) ^ 2 * S.dot X.A f * x + c * m * p))

variable (r D₀) in
theorem eventually_edge (n : ℕ) (pos : 0 < ε) : ∀ᶠ b : ℕ in atTop, ∀ ⦃B : Bundle S r D₀⦄ ⦃G⦄ (T : X.Thin G B) ⦃m⦄, b ≤ m →
    B.G (T.row b m n) (T.row b m 0) ≤ .ofReal (ε * (b * (m * B.u))) := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos ((r + 1) / 2)
  obtain ⟨c, -, le⟩ := X.exists_square r D₀ n δ0
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_linear small ((r + 1) / 2 * c)] with b p big B G T m q
  have u0 := B.pos
  refine (T.gauge_le ..).trans ?_
  grw [B.gauge_rows Thin.mem Thin.mem (X.more n), ← ENNReal.ofReal_mul (by positivity), le p q, zero_smul, add_zero]
  exact ENNReal.ofReal_le_ofReal (by linear_combination m * B.u * big)

theorem eventually_box (pos : 0 < ε) : ∀ᶠ b : ℕ in atTop, ∀ m ≥ b, ∀ B : Bundle S r D₀, ∀ G ∈ X.flat,
    B.G (X.hi B G) (X.lo B b m G) ≤ .ofReal ((X.width + ε) * (b * (m * B.u))) := by
  obtain ⟨k, k0, c, big, layer⟩ := X.exists_layer r D₀ pos
  filter_upwards [Filter.eventually_forall_ge_atTop.2 layer,
    eventually_linear (add_lt_add_right big X.width) |k * X.width + c|] with b layer many m long B G flat
  have u0 := B.pos
  refine (B.G.anti_right (sup_le_sup_right (X.hi_mono B ?_) _)).trans ((tile B.G (X.hi_mono B) (nsmul_nonneg X.U_nonneg k) (n := ⌈(b / k : ℝ)⌉₊) fun i _ =>
    layer m long B _ (sub_mem flat (nsmul_mem (show k • X.U ∈ X.flat from ⟨_, X.band.smul k⟩) i))).trans ?_)
  · rw [← mul_smul]; exact sub_le_sub_left (nsmul_le_nsmul_left X.U_nonneg (by exact_mod_cast (div_le_iff₀ (by positivity)).1 (Nat.le_ceil (b / k : ℝ)))) _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc (_ + ε)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_trans ?_ many) (by positivity))
  have := (mul_le_mul_of_nonneg_left (le_abs_self (k * X.width + c)) (sub_nonneg.2 (Nat.le_ceil (b / k : ℝ)))).trans
    (mul_le_of_le_one_left (abs_nonneg _) (sub_le_iff_le_add'.2 (Nat.ceil_lt_add_one (by positivity)).le))
  grw [← this]; exact le_of_eq (by field_simp; ring)

end Cross

variable {V : Values} {N : Type} [AddCommGroup N] [Module V.R N] {φ : F →+* Module.End V.R N}

variable (V φ) in
abbrev space : Space F := { R := V.R, N, G := length V, φ }

abbrev Rows.bundle {𝔸 : Space F} (B : Rows S r D₀ 𝔸) : Bundle S r D₀ := ⟨𝔸, B⟩

variable {X : Cross S f}

abbrev Cross.Thin.lat {B : Rows S r D₀ (space V φ)} (T : X.Thin G B.bundle) (b m : ℕ) : Lat X.degrees where
  V
  N
  φ
  row := T.row b m
  finite _ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (B.bundle.ne_top Cross.Thin.mem le_rfl _)) T.size_le
  keeps s i := T.keeps s ⟨_, i, rfl⟩
  lo := X.lo B.bundle b m G
  stable s _ i := X.keeps_lo B.bundle s ⟨_, i, rfl⟩
  le := (X.lo_le _).trans T.iSup_row.ge
  onto n := Gauge.eq_zero _ (((le_iSup _ n).trans T.iSup_row.le).trans T.spans)

theorem Cross.Thin.hi_lat {B : Rows S r D₀ (space V φ)} (T : X.Thin G B.bundle) : (T.lat b m).hi = X.hi B.bundle G := T.iSup_row

theorem isDeep [Serves K F] {I : Type*} {l : Filter I} {V : I → Values} {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (V i).R (N i)] {φ : ∀ i, F →+* Module.End (V i).R (N i)}
    {B : ∀ i, Rows S r D₀ (space (V i) (φ i))} {G : I → P → ℝ} (flat : ∀ i, G i ∈ X.flat) (T : ∀ i, X.Thin (G i) (B i).bundle) {b m : I → ℕ} {a : ℝ} (deep : Tendsto b l atTop)
    (bounded : ∀ᶠ i in l, b i ≤ m i ∧ b i * (m i * (B i).u) ≤ a) : Lat.IsDeep l (fun i => (T i).lat (b i) (m i)) {𝓐 | X.degrees.IsTame 𝓐} := by
  have weak : Lat.IsDeep l (fun i => (T i).lat (b i) (m i)) ∅ := by
    refine ⟨?_, fun n => ?_, nofun, nofun⟩
    · obtain ⟨c, c0, h⟩ := X.exists_thin r D₀
      exact ⟨(c * a).toNNReal, (bounded.and (deep.eventually_ge_atTop 1)).mono fun i k => (h (T i) k.2 k.1.1).trans (ENNReal.ofReal_le_ofReal (by grw [k.1.2]))⟩
    refine ENNReal.tendsto_nhds_zero.2 fun ε pos => ?_
    obtain ⟨δ, -, δ0, less⟩ := ENNReal.lt_iff_exists_real_btwn.1 pos
    obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (ENNReal.ofReal_pos.1 δ0) a
    filter_upwards [bounded, deep.eventually (X.eventually_edge r D₀ n η0)] with i k h using (h (T i) k.1).trans (by grw [k.2, mul_comm, small, less])
  refine ⟨weak.1, weak.2, fun _ => id, fun 𝓐 tame => ENNReal.tendsto_nhds_zero.2 fun ε pos => ?_⟩
  obtain ⟨δ, -, δ0, less⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos pos.ne')
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (ENNReal.ofReal_pos.1 δ0) a
  filter_upwards [bounded, deep.eventually (X.eventually_box (r := r) (D₀ := D₀) η0),
    (weak.tendsto (fun _ => Lat.between_hi _) tame).eventually_le_const (ENNReal.half_pos pos.ne')] with i ⟨long, area⟩ box fills
  have u0 := (B i).pos
  have key (Q : Lat X.degrees) {x y z} (fin : x ≠ ∞) (a : x ≤ length Q.V (times Q.φ 𝓐 Q.hi) (times Q.φ 𝓐 Q.lo)) (b : length _ Q.hi Q.lo ≤ x + y)
      (c : length _ (Q.span 𝓐 Q.hi) (Q.hi ⊔ Q.span 𝓐 Q.lo) ≤ z) : length _ (Q.hi ⊓ Q.span 𝓐 Q.lo) Q.lo ≤ y + z := by
    replace a : x ≤ length Q.V (Q.span 𝓐 Q.hi) (Q.span 𝓐 Q.lo) := by simpa [word] using a
    refine ENNReal.le_of_add_le_add_left fin ?_
    grw [← add_assoc, ← b, a, gauge_split _ (le_word (Z := Q.hi)), c, add_right_comm, ← Gauge.inf_right, inf_of_le_right le_word]
  refine (key _ (x := .ofReal (b i * X.width * (m i * (B i).u))) ENNReal.ofReal_ne_top ?_ ?_ fills).trans (ENNReal.add_halves ε).le <;> rw [(T i).hi_lat]
  · exact Cross.area_le (B i).bundle tame 𝓐.one_mem (flat i)
  refine (box _ long (B i).bundle _ (flat i)).trans ?_
  grw [← less, ← ENNReal.ofReal_add_le, ← small, ← area]; exact le_of_eq (by congr 1; ring)

def Rows.pi {J : Type} [Fintype J] [Nonempty J] (B : J → Rows S r D₀ (space V φ)) {ψ : F →+* Module.End V.R (J → N)} (diag : ∀ a, ψ a = (φ a).compLeft J) :
    Rows S r D₀ (space V ψ) :=
  have size D : length V (Submodule.pi .univ fun j => (B j).row D) ⊥ = ∑ j, length V ((B j).row D) ⊥ := by rw [← Submodule.pi_univ_bot, Gauge.pi]
  have sum (x : ℝ) : ENNReal.ofReal ((∑ j, (B j).u) * x / 2) = ∑ j, .ofReal ((B j).u * x / 2) := by
    simp only [mul_div_assoc, ENNReal.ofReal_mul (B _).pos.le]
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ => (B j).pos.le), ENNReal.ofReal_sum_of_nonneg fun j _ => (B j).pos.le, Finset.sum_mul]
  have each {Z : J → Submodule V.R N} {Y} (h : ∀ j, open Classical in Z j ≤ Submodule.comap (.single V.R (fun _ => N) j) Y) : Submodule.pi .univ Z ≤ Y := by
    classical exact Submodule.iSup_map_single.ge.trans (iSup_le fun j => map_le_iff_le_comap.2 (h j))
  have one {Z : J → Submodule V.R N} (j) : open Classical in Z j ≤ (Submodule.pi .univ Z).comap (.single V.R (fun _ => N) j) := by classical exact Submodule.le_comap_single_pi Z
  { row D := .pi .univ fun j => (B j).row D
    u := ∑ j, (B j).u
    pos := Finset.sum_pos (fun j _ => (B j).pos) Finset.univ_nonempty
    mono _ _ l := Submodule.pi_mono fun j _ => (B j).mono l
    keeps D m s := map_le_iff_le_comap.2 fun v k j i => by rw [diag]; exact (B j).keeps D m s ⟨_, k j i, rfl⟩
    large m := (sum _).trans_le ((Finset.sum_le_sum fun j _ => (B j).large m).trans (size _).ge)
    small m := (size _).trans_le ((Finset.sum_le_sum fun j _ => (B j).small m).trans (sum _).ge)
    skoda a b c := each fun j => ((B j).skoda a b c).trans ((sup_le_sup (one (Z := (B · |>.row _)) j) (one (Z := (B · |>.row _)) j)).trans (Monotone.le_map_sup (fun _ _ => comap_mono) ..))
    axes m := by
      classical
      choose x comm central keeps onto using fun j => (B j).axes m
      refine ⟨fun i => .piMap (x · i), fun i k => LinearMap.ext fun v => funext fun j => LinearMap.congr_fun (comm j i k) _, fun i a => ?_,
        fun i D => map_le_iff_le_comap.2 fun v k j o => keeps j i D ⟨_, k j o, rfl⟩, fun E a b D c => each fun j => ?_⟩
      · rw [diag]; exact LinearMap.ext fun v => funext fun j => LinearMap.congr_fun (central j i a) _
      refine (onto j E a b D c).trans (iSup_le fun i => map_le_iff_le_comap.2 fun v k => ?_)
      exact mem_iSup_of_mem i ⟨_, one (Z := (B · |>.row _)) j k, funext (Pi.apply_single (x · i ·) (fun _ => map_zero _) j v)⟩ }

end FormsAsCovers.Summit.Far.Boxes
