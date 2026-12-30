import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.SheafMultiples
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.SequencesToScales
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Frobenius.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LayerReduction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Transport Short
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H h : (convex P).Convex} {Z W z b : P → ℝ} {K o a : ℝ} {ω : ℝ → ℝ} {β : Scales.Band P}
  {k : List (Scales.LinePolynomialData d β)}

variable (W z b K) in
def Lasts (N : ℝ) (T : ℕ) (ε : ℝ) (E : Y.Cx h) : Prop := (∀ g : Deg h, g.1 = (T * N) • (z + b) → IsFine (insert (N • W) ∅) (K • ((convex P).polar h + g)) E) ∧
  ∀ g : Deg h, g.1 = (T * N) • z → along ((convex P).polar h) g E ≤ ε

variable (z b) in
def _root_.FormsAsCovers.Summit.Far.Short.Sequence.IsLong {H} (E : Sequence X H Z W ∅ K) : Prop := ∀ T, ∀ ε > 0, ∀ᶠ i in atTop, Lasts W z b K (4 ^ E.n i) T ε (E.E i)

theorem exists_modulus {Y : ℕ → X.Over} {h : ℕ → (convex P).Convex} {E : ∀ i, (Y i).Cx (h i)} (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (thick : ∀ i, IsThick (E i))
    (one : ∀ i, size ((convex P).polar (h i)) (E i) ≤ 1) (thin : ∀ i : ℕ, ∀ θ ∈ Ioc (i + 1 : ℝ)⁻¹ 1, thinAt ((convex P).polar (h i)) θ (E i) ≤ ω θ) :
    ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ i, HasModulus ((convex P).polar (h i)) ω 1 (E i) := by
  have := cost_twist_constant_pos d 1
  refine ⟨fun θ => ⨆ i, thinAt ((convex P).polar (h i)) θ (E i), Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_, fun i => ⟨one i, fun θ m => (one_mul _).ge.trans' <|
    le_ciSup (f := fun i => thinAt ((convex P).polar (h i)) θ (E i)) ⟨(1 + cost d 1) * 1, forall_mem_range.2 fun i => (Transport.thin_le_size (A := (Y i).all.rich (h i)) (K := 1) (h i).2
      (.of_abs (h i).2 ((abs_of_pos m.1).trans_le m.2)) _ _).trans (by grw [one i])⟩ i⟩⟩
  obtain ⟨t, small, m⟩ := (((lim.const_mul (1 + cost d 1)).eventually_le_const (by simpa)).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨n, late⟩ := exists_nat_gt t⁻¹
  filter_upwards [Ioc_mem_nhdsGT m.1, (Finset.range n).eventually_all.2 fun i _ => (thick i).eventually_le_const pos] with θ o first
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (Real.iSup_nonneg fun _ => thin_nonneg ..)]
  refine ciSup_le fun i => (lt_or_ge i n).elim (first i ∘ Finset.mem_range.2) fun l => (thinAt_mono (h i).2 o.2 (by linarith [m.2, o.1]) _).trans (le_trans ?_ small)
  gcongr; exact thin i t ⟨inv_lt_of_inv_lt₀ m.1 (late.trans (mod_cast Nat.lt_succ_of_le l)), m.2⟩

theorem exists_length (bound : ∀ E : Sequence X H.1 Z W ∅ K, E.IsLong z b → ∃ i, |E.value k o i| ≤ a) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ T : ℕ, ∀ n ≥ T, ∀ (h : (convex P).Convex) (Y : X.Over) (E : Y.Cx h), letI p := (convex P).polar h; h.1 = H.1 + (4 ^ n : ℝ) • Z → X.IsBig h.1 → size p E ≤ 1 →
      (∀ θ ∈ Ioc (T + 1 : ℝ)⁻¹ 1, thinAt p θ E ≤ ω θ) → (∀ t ≤ T, Lasts W z b K (4 ^ n) t (T + 1)⁻¹ E) → |(4 ^ n) ^ k.length * Scales.global k h fun g => E.obj.chi (g + o • p)| ≤ a := by
  by_contra! no
  choose n late h Y E eq big one thin lasts lt using no
  have fine (i) := (lasts i 0 i.zero_le).1 0 (by simp)
  simp only [add_zero] at fine
  obtain ⟨_, lim, mod⟩ := exists_modulus lim (fine · |>.thick) one thin
  refine (bound ⟨n, h, Y, E, _, late, eq, big, lim, fine, mod⟩ fun T ε pos => ?_).elim fun i => (lt i).not_ge
  filter_upwards [eventually_ge_atTop T, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos] with i l small
  exact (lasts i T l).imp_right fun h g e => (h g e).trans ((one_div _).ge.trans small)

theorem along_le_long {h Z G : Deg H} {E : Y.Cx H} (am : IsAmple (Y.all.rich H) h) (Z0 : 0 ≤ Z.1) (le : Z.1 ≤ G) (dom : Dom (Y.all.rich H) (K • h) (G - Z)) :
    loss h Z (Y.all.of Z 1) E ≤ (1 + cost d K) * loss h G (Y.all.of G 1) E := by
  have rest := Y.all.one (D := ↑(G - Z)) (sub_nonneg.2 le)
  have x := Y.all.of_mul (g'' := G) rest (Y.all.one Z0) (sub_add_cancel ..); have y := Y.all.of_mul (g'' := G) (Y.all.one Z0) rest (add_sub_cancel ..)
  rw [one_mul] at x y
  rw [one_add_mul]
  refine le_trans ?_ (add_le_add le_rfl (loss_tw (A := Y.all.rich H) am.nef dom.neg G (Y.all.of G 1) E))
  rw [loss_eq_sum, loss_eq_sum, loss_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  have mem {a b : Deg H} (e : a = b) : Y.all.of a 1 ∈ Y.all.deg H b := e ▸ Tests.Filtration.of_mem ..
  have := lossAt_factor (X := E) (a := n • h) (b := n • h + Z) (b' := n • h + G) (a' := n • h + -(G - Z)) (mem (a := Z) (by abel)) (mem (a := G - Z) (by abel))
  rw [← x, ← y] at this
  rwa [lossAt_tw, show n • h + G + -(G - Z) = n • h + Z by abel]

theorem exists_lower (dom : h.1 ∈ Deg H) (E : Y.Cx H) : letI π := (Model.Hom.refl X).isPull.deg (H := h) dom
    ∃ F : Y.Cx h, F.obj.chi = E.obj.chi ∘ π ∧ ∀ p, size p F = size (π p) E ∧ (∀ θ, thinAt p θ F = thinAt (π p) θ E) ∧ (∀ D, IsFine D (π p) E → IsFine D p F) ∧
      ∀ g, 0 ≤ g.1 → along p g F = along (π p) (π g) E := by
  have same (s : Y.Ring) : Y.again.ring s = s := funext fun n => by
    obtain ⟨t, rep⟩ := GaussianFoundations.Laurent.UltraPower.mk_surjective _ (s n)
    change GaussianFoundations.Laurent.UltraPower.map _ _ (s n) = _
    rw [← rep]; exact GaussianFoundations.Laurent.UltraPower.map_mk ..
  exact (Y.again.exists_isDirect (H := h) dom E).imp fun F k => ⟨k.chi_eq, fun p => ⟨k.size_eq p, fun θ => k.thin_eq (g := θ • p) p fun s m unit => ⟨s, m, unit, same s⟩,
    fun D fine => k.fine fine (IsConvex.zero.congr fun _ => (sub_self _).symm) fun _ => id, fun g pos => (k.loss_eq p (Tests.Filtration.of_mem ..)).trans
      (congrArg (loss _ _ · E) (((Y.again.map (H := h) dom).alg_of (Y.all.one pos)).trans (congrArg _ (same 1))))⟩⟩

variable (X K o) in
set_option maxHeartbeats 1600000 in
theorem exists_term : ∃ J ≥ (1 : ℝ), ∀ {Y : X.Over} {H h : (convex P).Convex} {q A : Deg H} {D m} {E : Y.Cx H}, X.IsBig H → IsAmple (Y.all.rich H) q → IsConvex A.1 → (∀ z ∈ D, 0 ≤ z) →
    IsConvex (q.1 - J • h.1) → 0 < m → IsFine D (q + A) E → size q E ≤ m → ∃ (dom : h.1 ∈ Deg H) (F : Y.Cx h), letI π := (Model.Hom.refl X).isPull.deg (H := h) dom; letI p := (convex P).polar h
      (E.obj.chi ∘ π = (cost d |o| * (cost d 1 * m)) • fun g => F.obj.chi (g + o • p)) ∧ size p F ≤ 1 ∧ (∀ θ ∈ Ioc 0 1, m * thinAt p θ F ≤ (1 + cost d 1) * thinAt q θ E) ∧
        ∀ g : Deg h, IsConvex g.1 → IsConvex (A.1 - J • g.1) → IsFine D (K • (p + g)) F ∧ (0 ≤ g.1 → m * along p g F ≤ along q (π g) E) := by
  obtain ⟨J, J1, scaled⟩ := Robustness.Covers.exists_scaled X
  obtain ⟨L, l₁, l₂⟩ := exists_ge_ge (K + |o|) (d + 1)
  have d0 := d.cast_nonneg (α := ℝ); have J0 : 0 < J := by linarith
  have c₀ := cost_twist_constant_pos d |o|; have c₁ := cost_twist_constant_pos d 1
  have one : 1 ≤ J * L := one_le_mul_of_one_le_of_one_le J1 (by linarith)
  refine ⟨_, one, fun {Y H h q A D m E} big am cA nonneg more m0 fine small => ?_⟩
  have ch : IsConvex h.1 := h.2
  have le : IsConvex (q.1 - h.1) := (more.add (ch.const_mul (sub_nonneg.2 one))).congr fun _ => by dsimp; ring
  have dom := mem_deg_of_le q h.2 le
  let p : Deg H := ⟨_, dom⟩
  have under : Dom (Y.all.rich H) ((1 : ℝ) • q) p := (Dom.refl ch).mono (by rw [one_smul]; exact le)
  have back : Dom (Y.all.rich H) (|o| • p) (-o • p) := .of_abs ch (abs_neg o).le
  obtain ⟨F, k⟩ := scaled (p := J⁻¹ • (q + A)) (s := cost d |o| * (cost d 1 * m)) big ((am.add cA).smul (inv_pos.2 J0)) nonneg (by positivity) (by rwa [smul_inv_smul₀ J0.ne'])
  have room {g} (cv : IsConvex g) (less : IsConvex (A.1 - (J * L) • g)) {x y : ℝ} (u : x ≤ L) (v : y ≤ L) : IsConvex fun t => J⁻¹ * (q.1 t + A.1 t) - x * h.1 t - y * g t :=
    ((((more.add less).const_mul (inv_pos.2 J0).le).add (ch.const_mul (sub_nonneg.2 u))).add (cv.const_mul (sub_nonneg.2 v))).congr fun _ => by dsimp; field_simp; ring
  have first {x : ℝ} (u : x ≤ L) : IsConvex fun t => J⁻¹ * (q.1 t + A.1 t) - x * h.1 t := by simpa using room (g := 0) .zero (by simpa) u le_rfl
  have chain {x y z t : ℝ} (a : x ≤ cost d |o| * y) (b : cost d |o| * (cost d 1 * m) * y ≤ z) (c : z ≤ cost d 1 * t) : m * x ≤ t :=
    le_of_mul_le_mul_left (by grw [a, ← c, ← b]; exact le_of_eq (by ring)) c₁
  obtain ⟨T, chi, same⟩ := exists_lower dom ((tw _ _ (-o • p)).obj F)
  refine ⟨dom, T, funext fun g => ?_, le_of_mul_le_mul_left ?_ m0, fun θ i => ?_, fun g cv less => ⟨(same _).2.2.1 _ (IsFine.twisted (k.fine.of_subset fun _ x => x.mono ?_) back), fun pos => ?_⟩⟩
  · rw [k.chi, chi]; exact congrArg (_ * ·) ((Frame.chi_shift F (-o • p) ((Model.Hom.refl X).isPull.deg dom g + o • p)).trans (congrArg _ (by module))).symm
  · rw [(same _).1, mul_one]; exact (chain (size_tw ch back F) (k.size_le (h := p) ch (first (by linarith))) (Transport.size_le am.nef under E)).trans small
  · rw [(same _).2.1]
    exact (chain (thin_tw ch back _ _ F) (k.thin_le (h := p) (g := θ • p) ch (ch.const_mul i.1.le) ((first (x := d + θ) (by linarith [i.2])).congr fun _ => by
      change _ = J⁻¹ * (_ + _) - d * h.1 _ - θ * h.1 _; ring) _) (Transport.thin_le am.nef under _ _ E)).trans
        (thin_le_thinAt am.nef (ch.const_mul i.1.le) ((le.const_mul i.1.le).congr fun _ => mul_sub ..) i.2)
  · exact (room cv less l₁ (y := K) (by linarith [abs_nonneg o])).congr fun t => by change _ = J⁻¹ * (q.1 t + A.1 t) - (K * (h.1 t + g.1 t) + |o| * h.1 t); ring
  rw [(same _).2.2.2 g pos]
  exact chain (loss_tw ch back _ _ F) (k.loss_le (h := p) ch (by exact cv) ((room cv less (x := d) (y := 1) (by linarith) (by linarith)).congr fun _ => congrArg _ (one_mul _)) _)
    (Transport.loss_le am.nef under _ _ E)

variable (X K o) in
set_option maxHeartbeats 800000 in
theorem exists_le : ∃ J ≥ (1 : ℝ), ∀ {β} {k : List (Scales.LinePolynomialData d β)} {H : (convex P).Convex} {Z W z b : P → ℝ} {a} {ω : ℝ → ℝ}, X.IsBig H.1 → IsConvex Z ∧ 0 ≤ Z → IsConvex z ∧ 0 ≤ z →
    IsConvex b → (∀ x ∈ k, ∀ j, ∀ u ∈ (x.θ j).vars, u ∈ Deg H) → (∀ E : Sequence X H.1 Z W ∅ K, E.IsLong z b → ∃ i, |E.value k o i| ≤ a) → Tendsto ω (𝓝[>] 0) (𝓝 0) →
    ∃ T : ℕ, ∀ n ≥ T, ∀ {Y : X.Over} {H'} {q A : Deg H'} {E : Y.Cx H'} {m N : ℝ}, X.IsBig H' → IsAmple (Y.all.rich H') q → IsConvex (q.1 - J • (H.1 + (4 ^ n : ℝ) • Z)) →
      J * (T * 4 ^ n) ≤ N → A.1 = N • (z + b) → 0 ≤ W → 0 < m → IsFine (insert ((4 ^ n : ℝ) • W) ∅) (q + A) E → size q E ≤ m → (∀ θ ∈ Ioc (T + 1 : ℝ)⁻¹ 1, thinAt q θ E ≤ ω θ * m) →
      (∀ t ∈ Icc 0 N, ∀ g : Deg H', g.1 = t • z → along q g E ≤ m * (T + 1 : ℝ)⁻¹) → (4 ^ n) ^ k.length * |Scales.global k H' E.obj.chi| ≤ cost d |o| * (cost d 1 * m) * a := by
  refine (exists_term X K o).imp fun J ⟨J1, term⟩ => ⟨J1, fun {β k H Z W z b a ω} big pZ pz cb vars bound lim => ?_⟩
  refine (exists_length (ω := fun θ => (1 + cost d 1) * ω θ) bound (by simpa using lim.const_mul (1 + cost d 1))).imp
    fun T late n deep Y H' q A E m N large am more far eA W0 m0 fine small thick steady => ?_
  have J0 := one_pos.trans_le J1; have := cost_twist_constant_pos d |o|; have := cost_twist_constant_pos d 1
  have n0 : (0 : ℝ) < 4 ^ n := by positivity
  have N0 : 0 ≤ N := le_trans (by positivity) far
  have less {j : ℕ} (l : j ≤ T) : J * (j * 4 ^ n) ≤ N := le_trans (by gcongr) far
  have cZ : IsConvex ((4 ^ n : ℝ) • Z) := Divisors.smul_mem n0.le pZ.1
  obtain ⟨h, eq⟩ : ∃ h : (convex P).Convex, h.1 = H.1 + (4 ^ n : ℝ) • Z := ⟨⟨_, Divisors.add_mem H.2 cZ⟩, rfl⟩
  have le : H.1 ≤ h.1 := (le_add_of_nonneg_right (smul_nonneg n0.le pZ.2)).trans eq.ge
  obtain ⟨mem, F, chi, one, modulus, each⟩ := term (h := h) large am (eA ▸ Divisors.smul_mem N0 (Divisors.add_mem pz.1 cb))
    (forall_mem_insert.2 ⟨smul_nonneg n0.le W0, fun _ => False.elim⟩) (eq ▸ more) m0 fine small
  replace late := late n deep h Y F eq ⟨h.2, big.nonneg.trans le, big.pos.trans_le (Free.vol_mono X H.2 h.2 le)⟩ one
    (fun θ o => le_of_mul_le_mul_left ((modulus θ ⟨lt_trans (by positivity) o.1, o.2⟩).trans (by grw [thick θ o]; exact le_of_eq (by ring))) m0) fun j l =>
      ⟨fun g e => (each g (e ▸ Divisors.smul_mem (by positivity) (Divisors.add_mem pz.1 cb)) (((pz.1.add cb).const_mul (sub_nonneg.2 (less l))).congr fun _ => by rw [e, eA]; dsimp; ring)).1,
      fun g e => le_of_mul_le_mul_left (((each g (e ▸ Divisors.smul_mem (by positivity) pz.1) (((pz.1.const_mul (sub_nonneg.2 (less l))).add (cb.const_mul N0)).congr fun _ => by
        rw [e, eA]; dsimp; ring)).2 (e ▸ smul_nonneg (by positivity) pz.2)).trans (steady _ ⟨by positivity, (le_mul_of_one_le_left (by positivity) J1).trans (less l)⟩ _ e)) m0⟩
  rw [← product_eq (d := d) (H := h) ((Model.Hom.refl X).isPull.deg mem) (fun _ => rfl) fun x m j u i =>
    Fibres.deg_le (mem_deg_of_le ((convex P).polar h) H.2 (show IsConvex (h.1 - H.1) by rwa [eq, add_sub_cancel_left])) (vars x m j u i), chi, map_smul]
  grw [← late]
  rw [smul_eq_mul, abs_mul, abs_mul (_ ^ _), abs_of_pos (a := cost d |o| * _) (by positivity), abs_of_pos (a := (_ ^ _ : ℝ)) (by positivity)]
  exact le_of_eq (by ring)

end FormsAsCovers.Summit.Far.Long
