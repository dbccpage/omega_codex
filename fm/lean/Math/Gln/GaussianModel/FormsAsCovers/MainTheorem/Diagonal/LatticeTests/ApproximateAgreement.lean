import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.TermwiseAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.CommonDenominator
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.AmbientStages

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit RamanujanBound RamanujanBound.Axes Filter Topology Model.Over Tests.Filtration
open Tests.Limit (Lim)
open scoped ENNReal NNReal

local notation "I" => ℕ × ℕ × ℕ
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d b C : ℕ} {X : Model P d} {H : (convex P).Convex} {m : ℝ≥0} {δ : ℝ}

local notation "𝔽" => X.self.Fn
local notation "𝐡" => Tests.Space.polar H

structure HasPads (𝒪 : Subsemiring X.F) : Prop where
  const (c : X.k) : emb X.k X.F c ∈ 𝒪
  pad (n : ℕ) {ε : ℝ} : 0 < ε → ∀ᶠ i in late, ∃ y : X.F, ‖y‖ ≤ ε ∧ ∀ D, ∀ a ∈ (X.chart n).variety.pad D i, ∃ b ∈ 𝒪, y ∣ a - b

theorem HasPads.near {𝒪} (h : HasPads (X := X) 𝒪) (n) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in late, ∀ D, ∀ a ∈ Submodule.span X.kᵐᵒᵖ ((X.chart n).variety.pad D i ∪ {1} : Set X.F), ∃ b ∈ 𝒪, ‖a - b‖ ≤ ε := (h.pad n p).mono fun _ ⟨y, l, k⟩ D _ m => by
  refine (Submodule.span_induction (p := fun a _ => ∃ b ∈ 𝒪, y ∣ a - b) (fun a m => m.elim (k D a) fun e : a = 1 => ⟨1, by simp [e]⟩) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨_, m, x⟩ ⟨_, n, z⟩ => ⟨_, 𝒪.add_mem m n, by rw [add_sub_add_comm]; exact x.add z⟩)
    (fun c _ _ ⟨_, m, x⟩ => ⟨_, 𝒪.mul_mem m (h.const c.unop), x.trans ⟨_, (sub_mul ..).symm⟩⟩) m).imp fun _ => .imp_right fun ⟨_, e⟩ => ?_
  grw [e, rank_mul_le_left, l]

theorem HasPads.exists_left {𝒪} (h : HasPads (X := X) 𝒪) {a : Deg H} {s} (m : s ∈ X.self.all.sec a) : ∃ p q : ℕ × ℕ → 𝒪,
    IsUnit (mk₃ fun i => X.self.embed (q (i.1, i.2.1))) ∧ (mk₃ fun i => X.self.embed (q (i.1, i.2.1))) * (termMap X H).ring s = mk₃ fun i => X.self.embed (p (i.1, i.2.1)) := by
  obtain ⟨t, rfl⟩ := (UltraPower.mk_surjective (F := X.F) late).comp_left s
  obtain ⟨D, c, l⟩ := Model.exists_convex_ge a
  obtain ⟨⟨_, q⟩, _, n⟩ := And.intro (X.exists_near c) (X.exists_near X.isConvex_first)
  have : Nonempty {q : 𝒪 // IsUnit q.1} := ⟨1, isUnit_one⟩
  obtain ⟨f, k⟩ := Free.exists_tendsto (l := (iteratedPairUltrafilter : Filter (ℕ × ℕ))) (ℓ := 𝓝 0) (fun i (f : 𝒪 × {q : 𝒪 // IsUnit q.1}) => ‖f.2.1.1 * t i.1 i.2 - f.1.1‖) fun U u => by
    obtain ⟨ε, p, u⟩ := Metric.nhds_basis_closedBall.mem_iff.1 u
    replace p : 0 < ε / 4 := by positivity
    refine ((FormsAsCovers.Summit.Transport.eventually_left (Y := X.self) (s := fun _ : Unit => t) q n X.isBig_first.pos (fun _ => X.self.sec_le l m) p).and (.of_forall (h.near · p))).mono fun n ⟨e, pad⟩ =>
      (e 1 one_pos).mono fun k e => ?_
    obtain ⟨i, ⟨_, ⟨c, b, x, rfl⟩, unit, y⟩, pad⟩ := (e.and pad).exists
    obtain ⟨β, y, l⟩ := y ()
    have same D := (((X.chart n).pad_map (K := X.k) (K' := X.k) (.id _) D i).trans (Set.image_id _)).subset
    have key {σ σ' β β' z : X.F} (unit : IsUnit σ) (m : σ' ∈ 𝒪) (x : ‖σ - σ'‖ ≤ ε / 4) (y : ‖β - β'‖ ≤ ε / 4) (l : ‖σ * z - β‖ ≤ ε / 4) :
        ∃ q : {q : 𝒪 // IsUnit q.1}, ‖q.1.1 * z - β'‖ ≤ ε := by
      obtain ⟨c, n, v⟩ := exists_isUnit_add (K := X.k) σ'
      refine ⟨⟨⟨_, 𝒪.add_mem m (h.const c)⟩, v⟩, ?_⟩
      grw [show (σ' + emb X.k _ c) * z - β' = σ * z - β + (β - β') + (emb X.k _ c - (σ - σ')) * z by noncomm_ring, norm_add₃_le, l, y, rank_mul_le_left, norm_sub_le, OpHom.rank_map]
      linarith [norm_sub_norm_le σ σ', isUnit_iff_rank.1 unit]
    obtain ⟨⟨b', m, x⟩, β', k, y⟩ := And.intro (pad _ _ (Submodule.span_mono (Set.union_subset_union_left _ (same _)) x))
      (pad _ _ (Submodule.span_mono ((same _).trans Set.subset_union_left) y))
    obtain ⟨q, l⟩ := key unit (𝒪.mul_mem (h.const c) m) ((congrArg norm (mul_sub ..)).ge.trans ((rank_mul_le_right ..).trans x)) y l
    exact ⟨⟨⟨β', k⟩, q⟩, u (by simpa using l)⟩
  have e : (termMap X H).ring (UltraPower.mk late ∘ t) = mk₃ fun i => X.self.embed (t i.1 i.2.1) :=
    (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => UltraPower.map_mk ..))
  refine ⟨(f · |>.1), (f · |>.2), (Pi.isUnit_iff.2 fun _ => (f _).2.2.map X.self.embed).map _, ?_⟩
  rw [e, ← map_mul, mk₃_eq_iff]
  exact (k.comp (show Tendsto (fun i : I => (i.1, i.2.1)) tripleUltrafilter iteratedPairUltrafilter from fun U (m : ∀ᶠ n in late, ∀ᶠ k in late, (n, k) ∈ U) =>
    show ∀ᶠ n in late, ∀ᶠ k in late, ∀ᶠ _ : ℕ in late, (n, k) ∈ U by simpa only [eventually_const])).congr fun i => by rw [Function.comp, ← norm_op X.self.embed, map_sub, map_mul]; rfl

structure Side {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] (u : 𝔽 → Module.End R V) (ω : Submodule R V → ℝ≥0∞) (N : Deg H → Submodule R V) : Prop where
  action : IsAction X.self.all.sec (u ∘ X.self.fn)
  map {D s} (U : Submodule R V) : s ∈ X.self.all.sec D → ω (U.map (u (X.self.fn s))) ≤ ω U
  comap {D s} (U : Submodule R V) : s ∈ X.self.all.sec D → IsUnit s → ω (U.comap (u (X.self.fn s))) ≤ ω U
  keeps ⦃a b : Deg H⦄ : ∀ s ∈ X.self.all.sec ↑(b - a), ∀ v ∈ N a, u (X.self.fn s) v ∈ N b

theorem Side.exact {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] {u ω} {N : Deg H → Submodule R V} (h : Side (X := X) u ω N) :
    IsAction (fun g : Deg H => X.self.all.sec g) (u ∘ X.self.fn) := ⟨h.1.one, h.1.add, h.1.mul⟩

theorem Side.mono {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] {u ω} {N : Deg H → Submodule R V} (h : Side (X := X) u ω N) (big : X.IsBig H)
    {s t : ℝ} (l : s ≤ t) : N (s • 𝐡) ≤ N (t • 𝐡) := fun v m =>
  Set.mem_of_eq_of_mem congr($(h.1.one) v).symm (h.keeps 1 (sub_smul t s 𝐡 ▸ X.self.all.one (smul_nonneg (sub_nonneg.2 l) big.nonneg)) v m)

theorem Side.gauge_const {R V : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V] {u ω} {N : Deg H → Submodule R V} (h : Side (X := X) u ω N) {a} {k : ℝ≥0}
    (l : 𝔤 (N a) ⊥ ≤ k) (c) :
    𝔤 ((N a).map (u (X.self.fn (X.self.const c)))) ⊥ = .ofReal ‖UltraPower.mk late c‖ * 𝔤 (N a) ⊥ := by
  have s := UltraPower.mk_surjective (F := UltraPower X.k late) late
  have m := X.self.const_mem_sec
  rw [fn_const]
  exact Blur.Skoda.len_map (K := X.self.C) _ (.mk' ⟨⟨fun c => u (emb _ _ c), by simpa using h.1.one⟩, s.forall₂.2 fun a b => by simpa [fn_const] using h.1.mul (m a) (m b)⟩
    (s.forall₂.2 fun a b => by simpa [fn_const] using h.1.add (m a) (m b))) (s.forall.2 fun c => by simpa only [fn_const] using! h.keeps (a := a) (b := a) _ (X.self.sec_le (sub_self a.1).ge (m c)))
    (ne_top_of_le_ne_top ENNReal.coe_ne_top l) _

theorem inv_mul_le {η m : ℝ≥0} {x : ℝ≥0∞} (p : 0 < η) : (η⁻¹ : ℝ≥0) * x ≤ m ↔ x ≤ (m * η : ℝ≥0) := by
  rw [ENNReal.coe_inv p.ne', ENNReal.inv_mul_le_iff (mod_cast p.ne') ENNReal.coe_ne_top, mul_comm, ENNReal.coe_mul]

section

variable {ι : Type} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {𝒰 : Ultrafilter ι} {η : ι → ℝ≥0} (L : Lim R 𝒰 fun i => (η i)⁻¹) {V : Tests.Limit.Fam R}
  (ω : ∀ i, Submodule (R i) (V i) → ℝ≥0∞) {g : ∀ i, Module.End (R i) (V i)} {Z : ∀ i, Submodule (R i) (V i)}

def faint : Submodule L.S (L.Φ.obj V) := ⨆ Z : {Z // Tendsto (fun i => ω i (Z i)) 𝒰 (𝓝 0)}, lim L Z.1

variable {L ω}

theorem IsAction.commutes_lim {W : Type} [AddCommGroup W] [Module L.S W] {u : ∀ i, _ → Module.End (R i) (V i)} {v : _ → Module.End L.S W}
    (h : ∀ i, IsAction (fun g : Deg H => X.self.all.sec g) (u i)) (k : IsAction (fun g : Deg H => X.self.all.sec g) v) {φ}
    (e : ∀ g : Deg H, ∀ s ∈ X.self.all.sec g, φ ∘ₗ onEnd L V (u · s) = v s ∘ₗ φ) : Commutes (limAct L (h · |>.hom)) k.hom φ :=
  DirectSum.Decomposition.inductionOn (X.self.all.deg H) (by simp) (fun x w => by
    rw [k.hom_eq x.2]; exact congr(φ (onEnd L V $(funext fun i => (h i).hom_eq x.2) w)).trans congr($(e _ _ (value_mem x.2)) w)) (by simp +contextual)

theorem le_faint (h : Tendsto (fun i => ω i (Z i)) 𝒰 (𝓝 0)) : lim L Z ≤ faint L ω := le_iSup_of_le ⟨Z, h⟩ le_rfl

theorem faint_le (h : ∀ i U, ω i (.map (g i) U) ≤ ω i U) : faint L ω ≤ (faint L ω).comap (onEnd L V g) :=
  iSup_le fun Z => Submodule.map_le_iff_le_comap.1 ((map_onEnd g).trans_le (le_faint (tendsto_nhds_bot_mono' Z.2 fun i => h i _)))

theorem mk_onEnd (h : Tendsto (fun i => ω i (g i).range) 𝒰 (𝓝 0)) (v) : (faint L ω).mkQ (onEnd L V g v) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (le_faint h ((lim_range L (V := V) (W := V) fun i => ModuleCat.ofHom (g i)).ge ⟨v, rfl⟩))

variable (bot : ∀ i, ω i ⊥ = 0) (sup : ∀ i U U', ω i (U ⊔ U') ≤ ω i U + ω i U')
include bot sup

theorem exists_faint {U : Submodule L.S (L.Φ.obj V)} (f : U.FG) (l : U ≤ faint L ω) : ∃ Z, Tendsto (fun i => ω i (Z i)) 𝒰 (𝓝 0) ∧ U ≤ lim L Z := by
  obtain ⟨s, l⟩ := ((Submodule.fg_iff_compact _).1 f).exists_finset_of_le_iSup _ l
  rw [← Finset.sup_eq_iSup] at l
  refine (s.sup_induction (p := fun U => ∃ Z, Tendsto (fun i => ω i (Z i)) 𝒰 (𝓝 0) ∧ U ≤ lim L Z) ⟨⊥, by simp [bot]⟩ (fun _ ⟨Z, a, p⟩ _ ⟨Z', b, q⟩ =>
    ⟨_, tendsto_nhds_bot_mono' (by simpa using a.add b) fun i => sup i (Z i) (Z' i), (sup_le_sup p q).trans (lim_sup ..).ge⟩) fun Z _ => ?_).imp fun _ => .imp_right l.trans
  exact ⟨_, Z.2, le_rfl⟩

theorem gauge_faint (pos : ∀ i, 0 < η i) (sees : Sees L V) (h : ∀ i U, ω i U ≤ 1 → 𝔤 (Z i ⊓ U) ⊥ ≤ η i) : 𝔤 (lim L Z ⊓ faint L ω) ⊥ ≤ 1 := QuaternionForms.Gauge.le_of_fg _ fun U l f => by
  obtain ⟨Z', t, k⟩ := exists_faint bot sup f (l.trans inf_le_right)
  grw [le_inf (l.trans inf_le_left) k, ← lim_inf]
  exact sees.le_bot (x := 1) ((t.eventually_le_const one_pos).mono fun i l => (inv_mul_le (pos i)).2 ((one_mul (η i)).symm ▸ h i _ l))

theorem isLimit_of {u : ∀ i, 𝔽 → Module.End (R i) (V i)} {N : ∀ i, Deg H → Submodule (R i) (V i)} {k : Deg H → ℝ≥0} (h : ∀ i, Side (u i) (ω i) (N i))
    (size : ∀ i a, 𝔤 (N i a) ⊥ ≤ (k a * η i : ℝ≥0)) (pos : ∀ i, 0 < η i) (sees : Sees L V)
    {p : ι → I} (t : Tendsto p 𝒰 tripleUltrafilter) {op : _ → Module.End L.S (_ ⧸ faint L ω)}
    (e : ∀ s, AreSections s → ∀ v, op s ((faint L ω).mkQ v) = (faint L ω).mkQ (onEnd L V (fun i => u i (X.self.fn (s (p i)))) v)) :
    IsLimit op fun a => (lim L (N · a)).map (faint L ω).mkQ := by
  have ext {f g : Module.End L.S (_ ⧸ faint L ω)} (h : ∀ v, f ((faint L ω).mkQ v) = g ((faint L ω).mkQ v)) : f = g := LinearMap.ext ((faint L ω).mkQ_surjective.forall.2 h)
  have map {s} (m : AreSections s) (Z) : ((lim L Z).map (faint L ω).mkQ).map (op s) = (lim L fun i => (Z i).map (u i (X.self.fn (s (p i))))).map (faint L ω).mkQ := by
    rw [← map_onEnd, ← Submodule.map_comp, ← Submodule.map_comp]; exact congr(Submodule.map $(LinearMap.ext (e s m)) _)
  refine ⟨ext fun v => ?_, fun {s r} a b => ext fun v => ?_, fun {s r} a b => ext fun v => ?_, fun a k => le_zero_iff.1 ?_, fun n => ?_, fun {s} a k => ?_, fun {c} a _ z => le_zero_iff.1 ?_⟩
  · rw [e 1 fun _ => ⟨_, X.self.all.one le_rfl⟩, show (fun i => u i (X.self.fn ((1 : I → _) (p i)))) = 1 from funext fun i => (h i).1.one, map_one]; rfl
  · have k q : ∃ D, s q ∈ X.self.all.sec D ∧ r q ∈ X.self.all.sec D := ⟨_, X.self.sec_le le_sup_left (a q).choose_spec, X.self.sec_le le_sup_right (b q).choose_spec⟩
    choose _ x y using k
    rw [LinearMap.add_apply, e s a, e r b, e (s + r) fun q => ⟨_, add_mem (x q) (y q)⟩, ← map_add, ← LinearMap.add_apply, ← map_add]
    exact congr((faint L ω).mkQ (onEnd L V $(funext fun i => (h i).1.add (x (p i)) (y (p i))) v))
  · rw [Module.End.mul_apply, e r b, e s a, e (s * r) fun q => ⟨_, X.self.all.mul (a q).choose_spec (b q).choose_spec⟩, ← Module.End.mul_apply, ← map_mul]
    exact congr((faint L ω).mkQ (onEnd L V $(funext fun i => (h i).1.mul (a (p i)).choose_spec (b (p i)).choose_spec) v))
  · grw [map a, (𝔤).map_le]
    exact sees.le (x := 0) ((t.eventually k).mono fun i m => by rw [(𝔤).eq_zero (Submodule.map_le_iff_le_comap.2 ((h i).keeps _ m)), mul_zero]; rfl)
  · exact ne_top_of_le_ne_top ENNReal.coe_ne_top (((𝔤).map_bot ..).trans_le (((𝔤).anti_right bot_le).trans (sees.le_bot (x := k (n • 𝐡)) (.of_forall fun i =>
      (inv_mul_le (pos i)).2 (size i _)))))
  · refine (injective_iff_map_eq_zero _).2 ((faint L ω).mkQ_surjective.forall.2 fun v z => (Submodule.Quotient.mk_eq_zero _).2 ?_)
    obtain ⟨Z, t, l⟩ := exists_faint bot sup (Submodule.fg_span_singleton _) ((Submodule.span_singleton_le_iff_mem ..).2 ((Submodule.Quotient.mk_eq_zero _).1 ((e s a v).symm.trans z)))
    exact le_faint (tendsto_nhds_bot_mono' t fun i => (h i).comap _ (a (p i)).choose_spec (k _))
      ((lim_comap L Z (W := V) fun i => ModuleCat.ofHom (u i (X.self.fn (s (p i))))).ge (l (Submodule.mem_span_singleton_self _)))
  have le i : ((η i)⁻¹ : ℝ≥0) * 𝔤 ((N i a).map (u i (X.self.fn (X.self.const (c (p i)))))) ⊥ ≤ .ofReal ‖UltraPower.mk late (c (p i))‖ * k a := by
    grw [(h i).gauge_const (size i a), mul_left_comm, (inv_mul_le (pos i)).2 (size i a)]
  have small := tendsto_nhds_bot_mono' (by simpa using ENNReal.Tendsto.mul_const (b := k a) (ENNReal.tendsto_ofReal (z.comp t)) (by simp)) le
  grw [map fun _ => ⟨_, X.self.const_mem_sec _⟩, (𝔤).map_bot, (𝔤).anti_right bot_le, ← lim_bot L]
  exact (tendsto_nhds_unique (sees.tendsto (x := 1) (small.eventually_le_const one_pos)) small).le

end

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
