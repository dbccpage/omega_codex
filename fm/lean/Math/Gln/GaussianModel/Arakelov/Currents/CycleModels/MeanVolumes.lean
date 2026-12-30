import Gln.GaussianModel.Arakelov.Currents.CycleModels.ClosureVolumes

set_option maxHeartbeats 1000000
noncomputable section
namespace Arakelov.Locus
open Filter Topology Function Finset MulOpposite Arakelov.Graded QuaternionForms Current
open GaussianVarieties (Qbar)
open Theta (TorsionFree)
open scoped ENNReal
variable {σ ι A B R E : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Ring B] [Ring R] [Algebra Qbar R] [VField E] {Y : Locus σ ι A}
  {τ : Maass.Scale} {ℬ : Graded (MetrisedLineBundle σ ι) B} {r w : ℕ} {x : ℬ.Axes r} {S T U : ℬ.Mod (𝒪 E)ᵐᵒᵖ} {a b : MetrisedLineBundle σ ι} {s ε : ℝ} {φ : Y.ScalarPowerAction R E τ x}

theorem torsionFree_of_regular {W} (h : T.Regular x W) : TorsionFree x T W := fun a i m z => by
  obtain ⟨m, rfl⟩ := (T.bijective_act_one (show x.from a ∅ = a by simp)).2 m
  obtain ⟨b, e⟩ := @h a i (Pi.single ∅ m) <| funext fun V => (T.koszul_apply ..).trans <| sum_eq_zero fun j i => by
    by_cases e : V.erase j = ∅
    · have k : a + x.unit = x.from a V := by rw [← Theta.from_erase x i, e]; simp
      rw [e, Pi.single_eq_same, ← T.act_act_one (b := a) (by simp), ← T.act_one_act k, z]; simp
    · simp [Pi.single_eq_of_ne e]
  rw [show m = 0 from Eq.trans (by rw [Pi.single_eq_same]) ((congrFun e.symm ∅).trans ((T.koszul_apply ..).trans sum_empty)), map_zero]

theorem torsionFree_sub {W} (h : TorsionFree x T W) (i : S.Hom T) (k : ∀ a, Injective (i a)) : TorsionFree x S W := fun a l m z =>
  (map_eq_zero_iff _ (k a)).1 (h a l _ fun j => by rw [← i.comm, z, map_zero])

variable (Y) in
structure Probe where
  {κ : Type}
  [fintype : Fintype κ]
  c : κ → ℝ
  u : κ → (σ → ℂ) → ℝ
  smooth (k) : Y.Smooth (u k)
  ball (k) : (0, u k) ∈ Y.ball 1
  cancels (v : Y.sphere) : Cancels v (c ·) (0, u ·)

attribute [instance] Probe.fintype

def Probe.sum (p : Y.Probe) (v : MetrisedLineBundle σ ι → ℝ) : ℝ := ∑ k, p.c k * v (0, p.u k)

theorem Probe.exists_bound (p : Y.Probe) : ∃ t, 0 ≤ t ∧ ∀ k (v : Y.sphere), -t ≤ p.u k v ∧ p.u k v ≤ t :=
  ((eventually_ge_atTop 0).and (eventually_all.2 fun k => (exists_abs_le ⟨_, p.ball k⟩).elim fun t h => (eventually_ge_atTop t).mono fun _ l v => abs_le.1 ((h v).trans l))).exists

theorem Probe.sum_le (p : Y.Probe) {v : MetrisedLineBundle σ ι → ℝ} (h : ∀ k, |v (0, p.u k)| ≤ ε) : |p.sum v| ≤ (∑ k, |p.c k|) * ε :=
  (norm_sum_le_of_le (E := ℝ) _ fun k _ => norm_mul_le_of_le le_rfl (h k)).trans (sum_mul ..).ge

theorem Probe.sum_sub (p : Y.Probe) (v w : MetrisedLineBundle σ ι → ℝ) : p.sum (v - w) = p.sum v - p.sum w := by simp [Probe.sum, mul_sub]

theorem below_of_abs {u t} (m : (0, u) ∈ Y.bounded) (l : ∀ v : Y.sphere, -t ≤ u v ∧ u v ≤ t) : Y.Below (.const (-t)) (0, u) ∧ Y.Below (0, u) (.const t) :=
  ⟨⟨const_mem, m, rfl, (l · |>.1)⟩, m, const_mem, rfl, (l · |>.2)⟩

def multiple (s : ℝ) (I : T.Sub) : T.Sub := ⟨(mulϖ s <| I ·), fun _ _ _ h => mulϖ_mono le_rfl (Submodule.map_le_iff_le_comap.2 I.le_comap) ((map_mulϖ _).le ⟨_, h, rfl⟩)⟩

namespace ScalarPowerAction

theorem IsLattice.volume_twist (h : φ.IsLattice T) (k : ℤ) (m : a ∈ Y.bounded) : volume (T.twist (k • x.unit)) a = volume T (a + k • x.unit) := by
  have e {a b c d} (p : k • x.unit + a = c) (q : k • x.unit + b = d) : gap (T.twist (k • x.unit)) a b = gap T c d ∧ (T.twist (k • x.unit)).len Rk a = T.len Rk c := by
    subst p q; exact ⟨rfl, rfl⟩
  have e t := @e (a.1, 0) (a + .const t) ((a + k • x.unit).1, 0) (a + k • x.unit + .const t) (by simp [φ.units, -zsmul_eq_mul, add_comm]) (by abel)
  simp only [volume, rank, (e _).1, (e 0).2]

theorem IsLattice.len_eq (h : φ.IsLattice T) (m : a ∈ Y.bounded) (z : a.1 = 0) (k : ℤ) : T.len Rk (a + k • x.unit) = T.len Rk (k • x.unit) :=
  congrArg ENNReal.toReal (h.rk_eq (φ.shift_mem m k) (φ.units k ▸ degree_mem _) (by simp [z]))

theorem IsLattice.volume_number (h : φ.IsLattice T) (t) : volume T (.const t) = t * T.len Rk 0 := by
  simpa only [zero_add, show volume T 0 = 0 from h.volume_degree 0] using! h.volume_const (zero_mem _) t

theorem IsLattice.homology_rank_eq_length_sub (t : φ.IsLattice T) (u : φ.IsLattice U) {i : S.Hom T} {g : T.Hom U} (inj : Injective (i a)) (z : ∀ m, g a (i a m) = 0) (m : a ∈ Y.bounded) :
    (Rk ⊤ (g a).range).toReal = U.len Rk a - g.range.mod.len Rk a ∧ (Rk (g a).ker (i a).range).toReal = T.len Rk a - S.len Rk a - g.range.mod.len Rk a := by
  have p := (t.embeds a m).rk_ne_top
  have q := (u.embeds a m).rk_ne_top
  simp only [Mod.len, Mod.Sub.length_mod]
  rw [Mod.length, Mod.length, Mod.length, ← Rk.add_of_le (le_top (a := (g a).range)) bot_le, ← Rk.range_add_ker (g a), ← Rk.map_eq inj, ← LinearMap.range_eq_map, Submodule.map_bot,
    ← Rk.add_of_le (X := (g a).ker) (Y := (i a).range) (by rintro _ ⟨m, rfl⟩; exact z m) bot_le]
  simp [ENNReal.toReal_add, p, q]; ring

theorem IsLattice.koszulHomologyGeneratorCount_le (t : φ.IsLattice T) (u : φ.IsLattice U) {i : S.Hom T} {g : T.Hom U} (inj : ∀ a, Injective (i a)) (z : ∀ a m, g a (i a m) = 0) (m : a ∈ Y.bounded)
    (p : S.KoszulExact x.form (x.from a)) (q : U.KoszulExact x.form (x.from a)) {ε : ℝ≥0∞} (l : ∑ V, Rk ⊤ (g (x.from a V)).range < ε)
    (k : ∑ V, Rk (g (x.from a V)).ker (i _).range < ε) : ∀ᶠ s in atTop, koszulHomologyGeneratorCount x (i.range ⊔ multiple s ((multiple s ⊤).comap g)).mod a ≤ ε + ε := by
  classical
  have mem := φ.from_mem m
  let I := LinearMap.piMap fun V => i (x.from a V)
  let G := LinearMap.piMap fun V => g (x.from a V)
  have hU := Embeds.pi fun V => u.embeds _ (mem V)
  filter_upwards [hU.share_le (X := ⊤) (Z := G.range) (by rwa [← Submodule.pi_top .univ, show G.range = .pi .univ fun V => (g _).range by
      ext; simp [G, funext_iff, Classical.skolem], Rk.pi]),
    (Embeds.pi fun V => t.embeds _ (mem V)).share_le (X := G.ker) (Z := I.range) (by rwa [show G.ker = .pi .univ fun V => (g _).ker by ext; simp [G, funext_iff],
      show I.range = .pi .univ fun V => (i _).range by ext; simp [I, funext_iff, Classical.skolem], Rk.pi]), eventually_ge_atTop 0] with s l k pos
  set N := i.range ⊔ multiple s ((multiple s ⊤).comap g)
  let J := LinearMap.piMap fun V => N.incl (x.from a V)
  have range : J.range = I.range ⊔ mulϖ s ((mulϖ s ⊤).comap G) := Submodule.ext fun y => by
    rw [show y ∈ J.range ↔ ∀ V, y V ∈ N _ from ⟨fun ⟨z, e⟩ => e ▸ (z · |>.2), fun h => ⟨(⟨_, h ·⟩), rfl⟩⟩]
    simp [N, multiple, Submodule.mem_sup, (φ.within pos).mem_mulϖ]; simp [I, G, funext_iff, Classical.skolem, forall_and]
  have comm {S T : ℬ.Mod (𝒪 E)ᵐᵒᵖ} (g : S.Hom T) z : LinearMap.piMap (fun V => g (x.from a V)) (S.koszul x.form _ z) = T.koszul x.form _ (LinearMap.piMap (fun _ => g _) z) :=
    funext (g.koszul z)
  set d := T.koszul x.form (x.from a) with hd
  have : koszulHomologyGeneratorCount x N.mod a ≤ share (J.range ⊓ d.ker) (J.range.map d ⊔ I.range) := by
    grw [← share_comap_le J, ← show (N.mod.koszul x.form (x.from a)).ker ≤ (J.range ⊓ d.ker).comap J from fun y (h : _ = _) => ⟨⟨y, rfl⟩, (comm N.incl y).symm.trans (by rw [h, map_zero])⟩]
    rw [← share_self_inf (Y := Submodule.comap ..)]
    refine share_mono le_rfl fun y ⟨(h : _ = _), k⟩ => ?_
    obtain ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, _, ⟨n, rfl⟩, e⟩ := Submodule.mem_sup.1 k
    obtain ⟨n, rfl⟩ := @p n (Injective.piMap (inj <| x.from a ·) (show I (S.koszul x.form _ n) = I 0 by
      rw [map_zero, comm i, ← hd, show _ = _ from eq_sub_of_add_eq' e, map_sub, T.koszul_sq, ← comm N.incl, h, map_zero, sub_self]))
    refine LinearMap.mem_range.2 ⟨v + fun V => ⟨_, Submodule.mem_sup_left ⟨n V, rfl⟩⟩, Injective.piMap (fun _ => Subtype.val_injective) ((comm N.incl _).trans (.trans ?_ e))⟩
    rw [comm i, ← map_add]; rfl
  grw [this, share_triangle _ (J.range.map d ⊔ I.range ⊔ mulϖ s G.ker)]
  refine add_le_add ?_ (share_sup_le.trans (by grw [share_eq_zero (Len.self _), zero_add, ← k]; exact share_mono le_rfl le_sup_right))
  have zero : I.range ≤ G.ker := by rintro _ ⟨_, rfl⟩; exact funext fun _ => z ..
  have ker : J.range ⊓ G.ker ≤ I.range ⊔ mulϖ s G.ker := by
    grw [range, sup_inf_assoc_of_le _ zero, inf_comm, Saturated.inf_mulϖ (Y := G.ker) (hU.saturated.comap G), inf_le_left]
  grw [← l, ← share_self_inf (X := mulϖ s ⊤), ← hU.saturated.share_mulϖ_eq s, ← share_map_le (U.koszul x.form (x.from a)), ← share_comap_le G]
  refine le_trans ?_ (share_mono (X := J.range ⊓ d.ker) (fun y ⟨m, (c : _ = _)⟩ => ?_) le_rfl)
  · rw [← share_self_inf (Y := Submodule.comap ..)]
    refine share_mono le_rfl fun y ⟨⟨m, _⟩, v, n, e⟩ => ?_
    rw [inf_comm, ← Submodule.map_comap_eq, ← map_mulϖ] at n
    obtain ⟨v, n, rfl⟩ := n
    obtain ⟨v, rfl⟩ := range.ge (Submodule.mem_sup_right n)
    rw [sup_assoc]
    exact Submodule.mem_sup.2 ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, y - d (J v), ker ⟨sub_mem m ⟨_, comm N.incl v⟩, (map_sub ..).trans (sub_eq_zero.2 ((comm g _).trans e).symm)⟩, by simp⟩
  have n : G y ∈ mulϖ s (mulϖ s ⊤) := sup_le (c := Submodule.comap G (mulϖ s (mulϖ s ⊤))) (zero.trans G.ker_le_comap)
    (Submodule.map_le_iff_le_comap.1 (by grw [map_mulϖ, Submodule.map_comap_le])) (range.le m)
  suffices (U.koszul x.form (x.from a)).ker ⊓ mulϖ s (mulϖ s ⊤) ≤ (mulϖ s (mulϖ s ⊤)).map (U.koszul x.form _) from this ⟨(comm g y).symm.trans (by rw [c, map_zero]), n⟩
  have sat : Saturated (U.koszul x.form (x.from a)).ker := hU.saturated.comap _
  grw [sat.inf_mulϖ, sat.inf_mulϖ, map_mulϖ, map_mulϖ, inf_top_eq, show LinearMap.ker _ ≤ _ from q, Submodule.map_top]

theorem IsLattice.gap_le (h : φ.IsLattice T) (u : φ.IsLattice U) {i : S.Hom T} {g : T.Hom U} (z : ∀ a m, g a (i a m) = 0) {t} (p : Y.Below a b) (q : Y.Below b (a + .const t)) (pos : 0 ≤ t)
    {ε : ℝ≥0∞} (l : Rk ⊤ (g a).range < ε) (k : Rk (g b).ker (i b).range < ε) :
    ∀ᶠ s in atTop, gap (i.range ⊔ multiple s ((multiple s ⊤).comap g)).mod a b ≤ gap U a b + (.ofReal t * (ε + ε) + gap S a b) := by
  filter_upwards [(u.embeds a p.1).share_le l, (h.embeds b p.2).share_le k] with s l k
  set N := i.range ⊔ multiple s ((multiple s ⊤).comap g)
  have eq a : N a = (i a).range ⊔ mulϖ s ((mulϖ s ⊤).comap (g a)) := rfl
  have zero : (i b).range ≤ (g b).ker := by rintro _ ⟨_, rfl⟩; exact z ..
  have sat := (u.embeds b p.2).saturated
  refine (Len.le_of_map (N b).subtype (X' := N b) (Y' := (N a).map (T.act a b 1)) (fun m _ => m.2) fun _ _ ⟨m, n, e⟩ => LinearMap.mem_range.2 (show ∃ y, N.mod.act a b 1 y = _ from ⟨⟨m, n⟩, Subtype.ext e⟩)).trans ?_
  grw [Len.le_inf_add _ (((mulϖ s (mulϖ s ⊤)).map (U.act a b 1)).comap (g b)), Len.triangle (_ ⊓ _) ((N a).map (T.act a b 1) ⊔ (i b).range), Len.self_sup]
  refine add_le_add ?_ (add_le_add ((Len_le_mul_share (s := t) (le_sup_of_le_left fun m n => ?_)).trans (mul_le_mul' le_rfl ?_))
    (Len.le_of_onto (i b) (by simp) fun _ ⟨m, e⟩ => ⟨_, Submodule.mem_sup_left ⟨m, rfl⟩, e ▸ (i.comm ..).symm⟩))
  · rw [← Len.map_left, map_mulϖ, map_mulϖ, Submodule.map_top, gap, ← sat.Len_mulϖ_eq (X := ⊤) s, ← sat.Len_mulϖ_eq (X := mulϖ s ⊤) s]
    exact Len.mono_left (by grw [eq, Submodule.map_sup, LinearMap.le_ker_iff_map.1 zero, bot_sup_eq, map_mulϖ, Submodule.map_comap_le])
  · obtain ⟨m, mem, rfl⟩ := (φ.within pos).mem_mulϖ.1 n
    exact ⟨_, N.mem a _ mem.1, (T.act_act (φ.varpi_mem q) (φ.one_mem p) m).trans (by simp [h.scalar _ pos])⟩
  grw [share_triangle _ ((N a).map (T.act a b 1) ⊔ (i b).range ⊔ mulϖ s (g b).ker)]
  refine add_le_add ?_ (share_sup_le.trans (by grw [share_eq_zero (Len.self _), zero_add, ← k]; exact share_mono le_rfl le_sup_right))
  have ker : N b ⊓ (g b).ker ≤ (i b).range ⊔ mulϖ s (g b).ker := by grw [eq, sup_inf_assoc_of_le _ zero, inf_comm, Saturated.inf_mulϖ (Y := (g b).ker) (sat.comap _), inf_le_left]
  grw [← l, ← share_self_inf (X := mulϖ s ⊤), ← (u.embeds a p.1).saturated.share_mulϖ_eq s, ← share_map_le (U.act a b 1), ← share_comap_le (g b)]
  refine le_trans ?_ (share_mono (inf_le_right (a := N b)) le_rfl)
  rw [← share_self_inf (Y := Submodule.comap ..)]
  refine share_mono le_rfl fun y ⟨⟨m, _⟩, v, n, e⟩ => ?_
  rw [inf_comm, ← Submodule.map_comap_eq, ← map_mulϖ] at n
  obtain ⟨v, n, rfl⟩ := n
  have n : v ∈ N a := Submodule.mem_sup_right n
  rw [sup_assoc]
  exact Submodule.mem_sup.2 ⟨_, ⟨v, n, rfl⟩, y - T.act a b 1 v, ker ⟨sub_mem m (N.mem _ _ n), by simp [g.comm, e]⟩, by simp⟩

theorem Round.exists_abs_mean_sub_volume_le (ρ : φ.Round w) (p : Y.Probe) : ∃ C, ∀ {T : ℝ → _} {δ}, (∀ s, φ.IsLattice (T s) ∧ TorsionFree x (T s) (x.ball ρ.N)) → 0 ≤ δ →
    (∀ e ∈ Y.ball 1, e.1 = 0 → ∀ k ∈ Icc (-(ρ.n + r) : ℤ) (ρ.n + r), ∀ᶠ s in atTop, koszulHomologyGeneratorCount x (T s) (e + k • x.unit) ≤ .ofReal δ) →
      ∀ᶠ s in atTop, |p.sum (ρ.mean (T s)) - p.sum (volume (T s))| ≤ C * δ := by
  obtain ⟨t, pos, le⟩ := p.exists_bound
  obtain ⟨C, H⟩ := ρ.exists_near (add_nonneg pos pos)
  refine ⟨∑ k, |p.c k| * (C + C), fun {T δ} h l small => ?_⟩
  have near {u} (m : (0, u) ∈ Y.ball 1) (le : ∀ v : Y.sphere, -t ≤ u v ∧ u v ≤ t) : ∀ᶠ s in atTop, |ρ.mean (T s) ((0, u) + MetrisedLineBundle.const t) - volume (T s) ((0, u) + MetrisedLineBundle.const t)| ≤ C * δ := by
    have m := ball_add m (const_mem_ball t)
    rw [add_zero, show (0, u) + MetrisedLineBundle.const t = (0, (u · + t)) by ext <;> simp] at *
    filter_upwards [(eventually_all_finite (Set.toFinite {0, (0, (u · + t)), MetrisedLineBundle.const (t + t)})).2 fun e i => (eventually_all_finset _).2 <| small e
      (by obtain rfl | rfl | rfl := i; exacts [ball_mono (const_mem_ball 0) zero_le_one, m, ball_mono (const_mem_ball _) zero_le_one]) (by obtain rfl | rfl | rfl := i <;> rfl)] with s
    exact H (h s).1 (h s).2 ⟨zero_mem _, ⟨_, m⟩, rfl, fun v => by simp; linarith [le v]⟩ ⟨⟨_, m⟩, const_mem, rfl, fun v => by simp [le v]⟩ l
  filter_upwards [eventually_all.2 fun k => near (p.ball k) (le k), near (u := 0) (ball_mono (const_mem_ball 0) zero_le_one) (by simp [pos])] with s a b
  simp only [Probe.sum, ← sum_sub_distrib, ← mul_sub, sum_mul, mul_assoc]
  refine norm_sum_le_of_le (E := ℝ) _ fun k _ => norm_mul_le_of_le le_rfl (le_of_eq_of_le ?_ ((norm_sub_le_of_le (E := ℝ) (a k) b).trans (add_mul ..).ge))
  have h := (h s).1
  simp only [Round.mean, add_right_comm _ (MetrisedLineBundle.const t), (ρ.isLattice h).volume_const (φ.shift_mem ⟨_, p.ball k⟩ _), (ρ.isLattice h).volume_const (φ.shift_mem (degree_mem 0) _),
    h.volume_const ⟨_, p.ball k⟩, h.volume_const (degree_mem 0)]
  simp only [φ.units, Prod.mk_add_mk, add_zero, (ρ.isLattice h).volume_degree, h.volume_degree, mul_add, sum_add_distrib]; simp; congr 1; ring

include φ in
theorem shift_ball {n m : ℕ} (i : a ∈ Y.ball n) {k : ℤ} (l : n + |k| ≤ m) : a + k • x.unit ∈ Y.ball m :=
  (φ.ball_eq m).le (Axes.move ((φ.ball_eq n).ge i) k rfl (by grind))

theorem Round.sum_mean (ρ : φ.Round w) (p : Y.Probe) (h : φ.IsLattice T) (reg : T.Regular x (Y.ball (ρ.N + ρ.n + r + 1 : ℕ))) : p.sum (ρ.mean T) = p.sum (volume T) := by
  obtain ⟨C, H⟩ := ρ.exists_abs_mean_sub_volume_le p
  simpa [sub_eq_zero, -eventually_atTop] using H (T := fun _ => T) (fun _ => ⟨h, torsionFree_of_regular (reg.mono fun _ m => ball_le ((φ.ball_eq _).le m) (by omega))⟩) le_rfl
    fun e m _ k i => .of_forall fun _ => (share_eq_zero (reg.koszulDefect_eq_zero_of_regular Len (φ.shift_ball (n := 1) m (by grind)))).trans_le bot_le

namespace Round
variable (ρ : φ.Round w)

abbrev model (T : ℬ.Mod (𝒪 E)ᵐᵒᵖ) (j : Fin (r + 1)) := (ρ.obj T).twist ((j : ℤ) • x.unit)

theorem model_lattice (h : φ.IsLattice T) (j) : φ.IsLattice (ρ.model T j) := (ρ.isLattice h).twist (φ.units _ ▸ degree_mem _)

theorem model_regular (h : TorsionFree x T (x.ball ρ.N)) {n : ℕ} (l : n + r ≤ w) (j) : (ρ.model T j).Regular x (Y.ball n) :=
  (ρ.closure.regular h).twist fun a m => (φ.ball_eq _).ge (add_comm a _ ▸ φ.shift_ball m (by grind))

theorem sum_eq (p : Y.Probe) (h : φ.IsLattice T) : p.sum (ρ.mean T) = ∑ j, ρ.κ j * p.sum (volume (ρ.model T j)) := by
  simp only [Probe.sum, mean, mul_sum, (ρ.isLattice h).volume_twist _ ⟨_, p.ball _⟩, mul_left_comm (p.c _)]; exact sum_comm

end Round

variable (φ) [Y.Manifold] [Theta.Multipliers R]

theorem eventually_isogeny : ∀ᶠ n : ℕ in atTop, ∀ (p : Y.Probe) {S T : ℬ.Mod (𝒪 E)ᵐᵒᵖ} (i : S.Hom T) (s), φ.IsLattice T → (∀ a, Injective (i a)) → (∀ a, mulϖ s ⊤ ≤ (i a).range) →
    S.Regular x (Y.ball n) → T.Regular x (Y.ball n) → p.sum (volume S) = p.sum (volume T) := by
  filter_upwards [eventually_sum_len (Y := Y) φ.dvd R r one_pos] with n H p S T i s h inj deep a b
  have k := h.sub i inj
  have fin {a} (m : a ∈ Y.bounded) : Len ⊤ (i a).range ≠ ∞ :=
    ne_top_of_le_ne_top (((h.embeds a m).level ⊤).trans_ne (ENNReal.mul_ne_top (by simp) ((h.embeds a m).rk_ne_top _ _))) (Len.anti_right (deep a))
  have H {D} sm m z := H (c := p.c) (D := D) sm m z φ.toActs Len i.range.quot φ.room φ.copy φ.regular
    (.right (ψ := i.range.proj) (fun _ _ _ => ⟨inj _, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩) a b) (fun _ m => (Mod.Sub.length_quot ..).trans_ne (fin ⟨_, m⟩))
    fun a _ => tendsto_nhds_of_eventually_eq <| (tendsto_natCast_atTop_atTop.eventually_ge_atTop s).mono fun k l => Len.eq_zero <| by
      rintro _ ⟨⟨m⟩, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 (deep a (h.scalar a k.cast_nonneg m ▸ mulϖ_mono l le_rfl (smul_mem_mulϖ (φ.within k.cast_nonneg).le trivial)))
  have eq {a b} (p : Y.Below a b) : volume T a - volume S a - i.range.quot.len Len a = volume T b - volume S b - i.range.quot.len Len b := by
    have := Len.top_map _ (inj b) (S.act a b 1).range
    rw [← LinearMap.range_comp, show i b ∘ₗ _ = T.act a b 1 ∘ₗ i a from LinearMap.ext (i.comm a b 1), LinearMap.range_comp, Len.top_map _ (h.injective p)] at this
    have := congr(($this).toReal)
    rw [ENNReal.toReal_add (h.gap_ne_top p) (fin p.1), ENNReal.toReal_add (fin p.2) (k.gap_ne_top p), ← h.volume_sub p, ← k.volume_sub p] at this
    simp only [Mod.len, Mod.Sub.length_quot, Mod.Hom.range_obj]; linarith
  have eq j : volume T (0, p.u j) = volume S (0, p.u j) + i.range.quot.len Len (0, p.u j) - i.range.quot.len Len (0, 0) := by
    obtain ⟨t, q, l⟩ := (eventually_below ⟨_, p.ball j⟩ (degree_mem 0) rfl).exists
    linarith [eq q, eq (below_const (degree_mem 0) l), h.volume_degree 0, k.volume_degree 0]
  simp only [Probe.sum, eq, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [H (D := (0, p.u ·)) p.smooth p.ball p.cancels, H (D := fun _ => (0, 0)) (fun _ => .const 0) (fun _ => ball_mono (const_mem_ball 0) (by simp)) fun v _ _ _ _ _ _ => ?_]
  · simp
  rw [← sum_mul, show ∑ k, (p.c k : ℂ) = 0 by simpa using p.cancels v 0 bot_le _ analyticAt_const rfl (.of_forall fun _ => v.2.1), zero_mul]

theorem eventually_complex : ∀ᶠ n : ℕ in atTop, ∀ p : Y.Probe, ∃ C, ∀ {S T U : ℬ.Mod (𝒪 E)ᵐᵒᵖ} (i : S.Hom T) (g : T.Hom U), ∀ ε > 0, φ.IsLattice T → φ.IsLattice U →
    (∀ a, Injective (i a)) → (∀ a m, g a (i a m) = 0) → S.Regular x (Y.ball n) → T.Regular x (Y.ball n) → U.Regular x (Y.ball n) → (∀ k : ℤ, |k| ≤ n → letI a := k • x.unit
      U.len Rk a - g.range.mod.len Rk a ≤ ε ∧ T.len Rk a - S.len Rk a - g.range.mod.len Rk a ≤ ε) → |p.sum (volume T) - p.sum (volume S) - p.sum (volume U)| ≤ C * ε := by
  obtain ⟨w, H⟩ := φ.eventually_isogeny.exists
  obtain ⟨ρ⟩ : Nonempty (φ.Round (w + r)) := inferInstance
  filter_upwards [eventually_ge_atTop (ρ.N + ρ.n + 2 * r + 1)] with n big p
  obtain ⟨C, near⟩ := ρ.exists_abs_mean_sub_volume_le p
  obtain ⟨c, c0, bound⟩ := p.exists_bound
  refine ⟨C * (2 * (2 ^ (r + 1) + 1)) + (∑ k, |p.c k|) * (9 * c), fun {S T U} i g ε pos t u inj z s' t' u' small => ?_⟩
  let N s := i.range ⊔ multiple s ((multiple s ⊤).comap g)
  have lat := t.sub i inj
  have deep {s} (l : 0 ≤ s) : ∃ j : T.Hom (N s).mod, ∀ a m, (j a m).1 = op (φ.π (s + s)) • m := by
    have k {a} : φ.ring (varpi A τ s) ∈ ℬ.deg (a - a) := Graded.cast (φ.varpi_mem_zero l)
    let j : T.Hom T := ⟨fun a => T.act a a (φ.ring (varpi A τ s)), by simp [t.scalar _ l]⟩
    have mem {a m X} (h : m ∈ X) : j a m ∈ mulϖ s X := (t.scalar a l m).symm ▸ smul_mem_mulϖ (φ.within l).le h
    exact ⟨(N s).lift (j.comp j) fun a m => Submodule.mem_sup_right (mem (mulϖ_mono le_rfl le_top ((map_mulϖ (g a)).le ⟨_, mem Submodule.mem_top, rfl⟩))),
      fun a m => (T.act_act k k m).trans (by rw [← map_mul, ← varpi_add, t.scalar _ (add_nonneg l l)])⟩
  have free : TorsionFree x T (x.ball ρ.N) := torsionFree_of_regular (t'.mono fun _ m => ball_le ((φ.ball_eq _).le m) (by omega))
  have rk {e} (m : e ∈ Y.bounded) (zero : e.1 = 0) (k : ℤ) (l : |k| ≤ n) {a} (eq : a = e + k • x.unit) : Rk ⊤ (g a).range ≤ .ofReal ε ∧ Rk (g a).ker (i a).range ≤ .ofReal ε := by
    have b := φ.shift_mem m k
    rw [eq, ENNReal.le_ofReal_iff_toReal_le ((u.embeds _ b).rk_ne_top _ _) pos.le, ENNReal.le_ofReal_iff_toReal_le ((t.embeds _ b).rk_ne_top _ _) pos.le]
    simpa only [t.homology_rank_eq_length_sub u (inj _) (z _) b, t.len_eq m zero, u.len_eq m zero, lat.len_eq m zero, (u.mod _).len_eq m zero] using small k l
  have sum {f : Finset (Fin (r + 1)) → ℝ≥0∞} (l : ∀ V, f V ≤ .ofReal ε) : ∑ V, f V < .ofReal ((2 ^ (r + 1) + 1) * ε) := by
    grw [l]; rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => pos.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)]; simp [pos]
  have half {a b} (p : Y.Below a b) (zero : a.1 = 0) (l : ∀ v : Y.sphere, b.2 v ≤ a.2 v + 2 * c) :
      ∀ᶠ s in atTop, volume (N s).mod b - volume (N s).mod a ≤ volume U b - volume U a + (2 * c * (2 * ε + 2 * ε) + (volume S b - volume S a)) := by
    have lt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_two_mul_self pos)
    filter_upwards [t.gap_le u z (t := 2 * c) p ⟨p.2, add_mem p.1 const_mem, by simp [p.3], l⟩ (by positivity) ((rk p.1 zero 0 (by simp) (by simp)).1.trans_lt lt)
      ((rk p.2 (p.3 ▸ zero) 0 (by simp) (by simp)).2.trans_lt lt)] with s l
    rw [(t.mod _).volume_sub p, u.volume_sub p, lat.volume_sub p]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (l.trans_eq ?_)
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_toReal (u.gap_ne_top p), ENNReal.ofReal_toReal (lat.gap_ne_top p)]
  refine (eventually_const (f := (atTop : Filter ℝ))).1 ?_
  filter_upwards [near (T := (N · |>.mod)) (δ := 2 * ((2 ^ (r + 1) + 1) * ε)) (fun s => ⟨t.mod _, torsionFree_sub free (N s).incl fun _ => Subtype.val_injective⟩) (by positivity) fun e m zero k l => by
      have b := φ.shift_ball (n := 1) (m := n) (k := k) m (by grind)
      have rk V := rk ⟨_, m⟩ zero (k + #V) (a := x.from (e + k • x.unit) V) (by grind [card_finset_fin_le V]) (by module)
      rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact t.koszulHomologyGeneratorCount_le u inj z ⟨_, b⟩ (s' _ b) (u' _ b) (sum (rk · |>.1)) (sum (rk · |>.2)),
    eventually_ge_atTop 0, eventually_all.2 fun k => (half (below_of_abs ⟨_, p.ball k⟩ (bound k)).1 rfl fun v => by simp; linarith [bound k v]).and
      (half (below_of_abs ⟨_, p.ball k⟩ (bound k)).2 rfl fun v => by simp; linarith [bound k v])] with s l s0 half
  obtain ⟨j, e⟩ := deep s0
  have s0 := add_nonneg s0 s0
  have rank : T.len Rk 0 ≤ (N s).mod.len Rk 0 := ENNReal.toReal_mono (((t.mod _).embeds _ (zero_mem _)).rk_ne_top _ _)
    (Rk.le_of_map (j 0) (by simp) fun m _ (z : _ = _) => t.smul_eq_zero (zero_mem _) s0 (by rw [← e, z]; rfl))
  have close := p.sum_le (v := volume (N s).mod - volume S - volume U) (ε := 9 * c * ε) fun k => by
    have h := half k
    have a := (small 0 (by simp)).1
    have b := ENNReal.toReal_nonneg.trans_eq (t.homology_rank_eq_length_sub u (inj 0) (z 0) (zero_mem _)).2
    simp only [(t.mod _).volume_number, u.volume_number, lat.volume_number, zero_smul, Pi.sub_apply] at h a ⊢
    have := mul_nonneg c0 (show 0 ≤ (N s).mod.len Rk 0 - S.len Rk 0 - U.len Rk 0 + ε by linarith)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have eq : p.sum (ρ.mean (N s).mod) = p.sum (volume T) := by
    rw [← ρ.sum_mean p t (t'.mono fun _ m => ball_le m (by omega)), ρ.sum_eq p t, ρ.sum_eq p (t.mod _)]
    congr! 2 with k
    refine H p ((ρ.map (N s).incl).twist _) (s + s) (ρ.model_lattice t k) (fun _ => ρ.map_injective (fun _ => Subtype.val_injective) _) (fun a m h => ?_)
      (ρ.model_regular (torsionFree_sub free (N s).incl fun _ => Subtype.val_injective) le_rfl k) (ρ.model_regular free le_rfl k)
    obtain ⟨m, -, rfl⟩ := (φ.within s0).mem_mulϖ.1 h
    exact ⟨ρ.map j _ m, Subtype.ext (funext fun _ => e ..)⟩
  simp only [eq, p.sum_sub, abs_le] at l close ⊢
  constructor <;> linarith

structure Test where
  {w : ℕ}
  round : φ.Round w
  wide : radius σ r + r ≤ w
  n : ℕ
  reach : round.N + round.n + r + 1 + (round.K.tw 1).natAbs ≤ n
  additive (p : Y.Probe) : ∃ C, ∀ {S T U : ℬ.Mod (𝒪 E)ᵐᵒᵖ} (i : S.Hom T) (g : T.Hom U), ∀ ε > 0, φ.IsLattice T → φ.IsLattice U → (∀ a, Injective (i a)) → (∀ a m, g a (i a m) = 0) →
    TorsionFree x T (x.ball round.N) → TorsionFree x U (x.ball round.N) → (∀ k : ℤ, |k| ≤ n → letI a := k • x.unit
      S.koszulDefect Rk x a ⊔ T.koszulDefect Rk x a ⊔ U.koszulDefect Rk x a ⊔ Rk ⊤ (g a).range ⊔ Rk (g a).ker (i a).range ≤ .ofReal ε) →
        |p.sum (round.mean T) - p.sum (round.mean S) - p.sum (round.mean U)| ≤ C * ε

theorem exists_test (n) : ∃ t : φ.Test, n + r ≤ t.w := by
  obtain ⟨w, big, H⟩ := ((eventually_ge_atTop (radius σ r + n)).and φ.eventually_complex).exists
  obtain ⟨ρ⟩ : Nonempty (φ.Round (w + r)) := inferInstance
  refine ⟨⟨ρ, by omega, ρ.N + ρ.n + r + 1 + (ρ.K.tw 1).natAbs + (w + r + 2 + ρ.low), by omega, fun p => ?_⟩, show _ ≤ w + r by omega⟩
  obtain ⟨C, H⟩ := H p
  let M : ℝ := ∑ q ∈ range (r + 2), (Fintype.card (ρ.K.cx.V (q + 2)) : ℝ)
  let c : ℝ := Fintype.card (Fin (r + 1) × ρ.K.cx.V 2)
  refine ⟨(∑ j, |ρ.κ j|) * (C * (5 * ρ.C + M + c + 1)), fun {S T U} i g ε pos t u inj z t' u' small => ?_⟩
  have s := t.sub i inj
  have s' := torsionFree_sub t' i inj
  have C0 := ρ.nonneg
  rw [ρ.sum_eq p t, ρ.sum_eq p s, ρ.sum_eq p u]
  simp only [← sum_sub_distrib, ← mul_sub, sum_mul, mul_assoc, sup_le_iff] at small ⊢
  refine norm_sum_le_of_le (E := ℝ) _ fun j _ => norm_mul_le_of_le le_rfl <| H ((ρ.map i).twist _) ((ρ.map g).twist _) _ (by positivity) (ρ.model_lattice t j) (ρ.model_lattice u j)
    (fun _ => ρ.map_injective inj _) (fun _ _ => Subtype.ext (funext fun _ => z ..)) (ρ.model_regular s' le_rfl j) (ρ.model_regular t' le_rfl j) (ρ.model_regular u' le_rfl j) fun k l => ?_
  suffices ∀ a, a = (j + k) • x.unit → (ρ.obj U).len Rk a - (ρ.map g).range.mod.len Rk a ≤ (5 * ρ.C + M + c + 1) * ε ∧
    (ρ.obj T).len Rk a - (ρ.obj S).len Rk a - (ρ.map g).range.mod.len Rk a ≤ (5 * ρ.C + M + c + 1) * ε from this _ (add_smul ..).symm
  intro a eq
  have m : a ∈ Y.bounded := by rw [eq, φ.units]; exact degree_mem _
  have small (q : ℤ) (le : |q| ≤ ρ.n + r + 2 + ρ.low) := (show (j + k + q) • x.unit = a + q • x.unit by rw [eq, add_smul]) ▸ small (j + k + q) (by rw [abs_le] at l le ⊢; omega)
  have B {T} (h : φ.IsLattice T) := ρ.rank_bounds h m pos.le
  have ball : a ∈ x.ball (w + r + r + 1) := eq ▸ x.zsmul_mem_window _ (by rw [abs_le] at l; omega)
  have bound := B u fun q l => (small q (by omega)).1.1.2
  have e₁ := abs_le.1 (ρ.rank_near s s' ball (B s fun q l => (small q (by omega)).1.1.1.1))
  have e₂ := abs_le.1 (ρ.rank_near t t' ball (B t fun q l => (small q (by omega)).1.1.1.2))
  have e₃ := abs_le.1 (ρ.rank_near u u' ball bound)
  have add : mix ρ.K x.unit (T.len Rk) a - mix ρ.K x.unit (S.len Rk) a - mix ρ.K x.unit (U.len Rk) a ≤ M * ε := by
    simp only [mix, ← sum_sub_distrib, ← mul_sub, M, sum_mul]
    refine sum_le_sum fun q lt => (le_abs_self _).trans (norm_mul_le_of_le (α := ℝ) (by simp) ?_)
    rw [mem_range] at lt
    have h := t.homology_rank_eq_length_sub u (inj _) (z _) (φ.shift_mem m (ρ.K.tw (q + 2)))
    have small := small (ρ.K.tw (q + 2)) (by rw [ρ.linear.tw, abs_le]; omega)
    refine le_of_eq_of_le ?_ (abs_sub_le_of_nonneg_of_le (by simp) (ENNReal.toReal_le_of_le_ofReal pos.le small.2) (by simp) (ENNReal.toReal_le_of_le_ofReal pos.le small.1.2))
    rw [h.1, h.2]; simp
  have onto : (Rk (covered ρ.K φ.room ρ.low U a) ⊥).toReal ≤ c * ε + (ρ.map g).range.mod.len Rk a := by
    rw [Mod.len, Mod.Sub.length_mod, ← ENNReal.toReal_ofReal (r := c * ε) (by positivity)]
    refine ENNReal.toReal_le_add ?_ (by simp) (((ρ.isLattice u).embeds a m).rk_ne_top _ _)
    refine (Rk.triangle _ ((ρ.map g a).range.map (Submodule.subtype _)) _).trans (add_le_add ?_ ((Rk.map_le (Submodule.subtype _) _ ⊥).trans' (by rw [Submodule.map_bot]; rfl)))
    refine (Rk.le_of_onto (Theta.mat U ((Theta.low ρ.K x ρ.low).twist a).src _ (Theta.Pres.val (Theta.cover ρ.K x ⟨_, φ.room.const_mem⟩ ρ.low) :))
      (X' := .pi .univ fun _ => ⊤) (Y' := .pi .univ fun _ => (g _).range) (fun _ h => (LinearMap.mem_range.1 h).imp fun _ e => ⟨by simp, e⟩) fun y h => ?_).trans ?_
    · choose v e using fun i => h i trivial
      obtain rfl := funext e
      exact ⟨_, ⟨⟨_, ρ.closure.cover_le T a ⟨v, rfl⟩⟩, rfl⟩, funext fun _ => Theta.hom_mat g ..⟩
    rw [Rk.pi]
    have := (small (ρ.K.tw 2 - ρ.low) (by rw [ρ.linear.tw, abs_le]; omega)).1.2
    refine (sum_le_card_nsmul _ _ (ENNReal.ofReal ε) fun _ _ => by exact this).trans (by rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]; rfl)
  have : 0 ≤ ρ.C * ε ∧ 0 ≤ M * ε := by constructor <;> positivity
  constructor <;> linarith [bound.lower]

end ScalarPowerAction
end Arakelov.Locus
