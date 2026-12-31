import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.Existence
import Gln.GaussianModel.AllRanks.AmbientModel.FrameIndependence

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {α ι κ : Type} [Finite ι] [Finite κ] {S : Finset α} {s : α → Qbar} {ψ : α → ℝ}
  {w l : ℝ}

structure Ordinary.Levels {R : (τ → Qbar) → Prop} {k : Lin} [Sited k] (𝓜 : Ordinary R k) where
  width : ℝ → Width τ
  frame (l : ℝ) : 𝓜.Frame (width l)
  sites : Set Site
  sites_frame (l : ℝ) : (frame l).sites = sites
  [linear (l : ℝ) : (width l).Linear]
  scale_width {l : ℝ} : 0 < l → (width l).scale = l
  coarser {l : ℝ} {n : ℕ} : 0 < l → 0 < n → (frame l).Coarser (frame (n * l)).toActs n

attribute [instance] Ordinary.Levels.linear

namespace Residue
variable (𝕜 : Residue W p) {Q Q' : Width (deepScale τ p)} {P P' : ℕ → Width τ}

@[simp] theorem lim_const (X : L.Sub ι) : (𝕜.lim fun _ => X) = 𝕜.emb X := 𝕜.point_udiag X

theorem lim_perm (g) (X : ℕ → L.Sub ι) : (𝕜.lim fun m => perm g (X m)) = perm g (𝕜.lim X) := by simp [lim]

theorem tendsto_rk_lim (X : ℕ → L.Sub ι) : Tendsto (fun m => rk (X m)) (hyperfilter ℕ) (𝓝 (rk (𝕜.lim X))) := by
  rw [lim, Spec.rk_eq]; exact tendsto_rk_ultralimit ..

theorem lim_le_comap {X : ℕ → L.Sub ι} {Y : ℕ → L.Sub κ} (f : Mat ι κ) (h : ∀ m, X m ≤ (Y m).comap f) : 𝕜.lim X ≤ (𝕜.lim Y).comap f :=
  𝕜.point.le_comap (by rw [← ultralimit_comap]; exact ultralimit_mono₄ (.of_forall h))

theorem le_rk_inf {X Y : ℕ → L.Sub ι} {b : ℝ} (h : ∀ᶠ m in atTop, b ≤ rk (X m ⊓ Y m)) : b ≤ rk (𝕜.lim X ⊓ 𝕜.lim Y) :=
  (ge_of_tendsto (𝕜.tendsto_rk_lim _) (h.filter_mono Nat.hyperfilter_le_atTop)).trans (rk_mono (by rw [lim, ultralimit_inf]; exact 𝕜.point.inf_le ..))

theorem act_congr_null (F : 𝕜.ordinary.Frame Q) {a b} (h : Entries (Moderate τ 𝕜.num) a) (n : Entries (Null τ 𝕜.num) fun i => b i - a i) : F.act b = F.act a := by
  have m := n.mono fun _ h => h.1
  simpa [F.act_eq m, 𝕜.act_null _ n] using F.act_add h m

structure IsLimit (F : 𝕜.ordinary.Frame Q) (G : ∀ m, Frame W (P m)) : Prop where
  width (m i) : Q (m, i) = P m i
  graph (a : deepScale τ p → ℕ → ℕ → Qbar) : (Entries (Moderate τ 𝕜.num) fun i => .of fun u v : Fin (Q i) => a i u v) →
    (Entries Adm fun i => .of fun u v : Fin (Q i) => a i u v) →
      (F.act fun i => .of fun u v => a i u v).graph = 𝕜.lim fun m => ((G m).act fun i => .of fun u v => a (m, i) u v).graph

theorem exists_isLimit [∀ m, (P m).Linear] (G : ∀ m, Frame W (P m)) {T} (o : ∀ m, (G m).sites = T) (e : ∀ m, (P m).scale = (p : ℕ) ^ m * l) :
    ∃ (Q : _) (F : 𝕜.ordinary.Frame Q), Q.Linear ∧ F.sites = T ∧ Q.scale = l ∧ 𝕜.IsLimit F G := by
  have r : (Width.N (deepScale τ p)).Ratio (fun i => P i.1 i.2) l := tendsto_deep fun m => by
    have := (P m).ratio_scale.div_const (((p : ℕ) : ℝ) ^ m)
    rw [e, mul_div_cancel_left₀ _ (by have := p.2.pos; positivity)] at this
    exact this.congr fun i => by rw [div_div, mul_comm, ← Nat.cast_pow, ← Nat.cast_mul]; rfl
  have short := Short.of_ratio r
  let Q : Width (deepScale τ p) := ⟨fun i => P i.1 i.2, fun _ => Width.pos .., short.elim fun C => ((Scale.Poly.const C).mul .N).mono, tendsto_deep fun m => (P m).tendsto⟩
  have same (m) : (G 0).chart.sites = (G m).chart.sites := Finset.coe_injective ((o 0).trans (o m).symm)
  let C : Chart fun i => Fin (Q i) := ⟨(G 0).chart.sites, fun i => (G i.1).chart.Copy i.2, fun i => (G i.1).chart.emb i.2, fun h => Chart.inj _ (same _ ▸ h)⟩
  have key {a} (h : Entries (Moderate τ 𝕜.num) a) (k : Entries Adm a) :
      (𝕜.ordinary.act (C.kernel a)).graph = 𝕜.lim fun m => ((G m).act fun i => a (m, i)).graph :=
    (𝕜.graph_act C h k).trans <| congrArg _ <| ultralimit_congr₄ <| (entries_level k).mono fun m k => by
      rw [show C.atLevel m = (G m).chart by simp only [Chart.atLevel, C, same m]; rfl]; exact congrArg _ ((G m).ordinary.act_eq k).symm
  refine ⟨Q, .ofChart _ C (Lin.Map.graph_injective ((key .one .one).trans ?_)), ⟨short⟩, o 0, r.limUnder_eq, fun _ _ => rfl, fun _ => key⟩
  exact (congrArg 𝕜.lim (funext fun m => congrArg _ (G m).act_one)).trans (by rw [lim_const, Hom.map_graph, Hom.onMap_one])

namespace IsLimit
variable {𝕜} {F : 𝕜.ordinary.Frame Q} {F' : 𝕜.ordinary.Frame Q'} {G : ∀ m, Frame W (P m)} {G' : ∀ m, Frame W (P' m)} (h : 𝕜.IsLimit F G)
include h

theorem coarser (h' : 𝕜.IsLimit F' G') {n} (c : ∀ m, (G m).Coarser (G' m).toActs n) : F.Coarser F'.toActs n := by
  have w : ∀ᶠ i in (deepScale τ p).𝒰, Q' i = n * Q i := Scale.eventually_stretch.2 (.of_forall fun m => by simpa only [h.width, h'.width] using (c m).width)
  let up (a : deepScale τ p → ℕ → ℕ → Qbar) (i) (u v : ℕ) := if u % n = v % n then a i (u / n) (v / n) else 0
  have en {R} [SumClosed R] (a : deepScale τ p → ℕ → ℕ → Qbar) (k : Entries R fun i => .of fun u v : Fin (Q i) => a i u v) :
      Entries R fun i => .of fun u v : Fin (Q' i) => up a i u v := k.of_entries (w.mono fun i w u v => by
    simp only [Matrix.of_apply, up]; split_ifs
    exacts [.inr ⟨⟨_, Nat.div_lt_of_lt_mul (u.2.trans_eq w)⟩, ⟨_, Nat.div_lt_of_lt_mul (v.2.trans_eq w)⟩, rfl⟩, .inl rfl])
  refine ⟨w, fun a m => ?_⟩
  obtain ⟨f, adm, null⟩ := exists_lift m
  let b (i u v) := f i (a i u v)
  have m' : Entries (Moderate τ 𝕜.num) fun i => .of fun u v : Fin (Q i) => b i u v := (m.add (null.mono fun _ h => h.1)).congr (.of_forall fun _ => add_sub_cancel ..)
  rw [← 𝕜.act_congr_null F m null, ← 𝕜.act_congr_null F' (b := fun i => .of fun u v => up b i u v) (en a m)
    ((en (b - a) null).congr (.of_forall fun i => Matrix.ext fun u v => by simp only [up, Matrix.sub_apply, Matrix.of_apply]; split_ifs <;> simp))]
  refine Lin.Map.graph_injective ((h.graph b m' adm).trans (.trans (congrArg (𝕜.point ·) (ultralimit_congr₄ ?_)) (h'.graph _ (en b m') (en b adm)).symm))
  exact (entries_level adm).mono fun m k => congrArg _ ((c m).act_eq (fun i => b (m, i))
    (k.of_subset (.of_forall fun i u v => ⟨u.cast (h.width m i).symm, v.cast (h.width m i).symm, rfl⟩)))

theorem model [q : Q.Linear] [∀ m, (P m).Linear] (int : ∀ t ∈ S, ‖𝕜.num (s t)‖ ≤ 1) : F.model w S s ψ = 𝕜.lim fun m => (G m).model w S s ψ := by
  have o (t m) := powers_of_norm (τ := τ) (int t m)
  have key {T} (a : IsOper (Moderate τ 𝕜.num) T) (b : IsOper Adm T) :
      (𝕜.lim fun m => ((G m).oper Unit Unit fun i => T (m, i)).graph) = (F.oper Unit Unit T).graph := by
    simp only [Acts.oper_eq_act]; exact (h.graph (fun i u v => (T i (.X ^ v)).coeff u) (a.entries q.short) (b.entries q.short)).symm
  refine (eq_of_le_of_rk_le (fun x mem => ?_) (ge_of_tendsto' (𝕜.tendsto_rk_lim _) fun m => by rw [F.rk_model_eq o, (G m).rk_model_eq (by simp)])).symm
  rw [Acts.model, Acts.mem_multiples_iff, F.mem_polys, ← Lin.Map.rel_graph, ← Lin.Map.rel_graph]
  refine ⟨(key (.jet .zero _) (.jet .zero _)).le ?_, (key (IsMonic.model (Q := Q) o ψ).rem (IsMonic.model (Q := Q) (by simp) ψ).rem).le ?_⟩
  · rw [show Sum.elim x x = (Mat.pair 1 1 : Mat Unit _).app x by simp]
    refine Lin.Sub.mem_comap.1 (𝕜.lim_le_comap _ (fun m y k => ?_) mem)
    simpa [Lin.Map.mem_graph, Acts.jet, Width.len, h.width] using (G m).mem_polys.1 ((G m).mem_multiples_iff.1 k).1
  · rw [show Sum.elim x 0 = (Mat.inl : Mat Unit (Unit ⊕ Unit)).app x by simp]
    refine Lin.Sub.mem_comap.1 (𝕜.lim_le_comap _ (fun m y k => ?_) mem)
    simpa [Lin.Map.mem_graph, Acts.rem, Width.equation, Width.root, Width.len, h.width, funext_iff] using ((G m).mem_multiples_iff.1 k).2

end IsLimit

theorem exists_levels_of (Λ : Levels W) : ∃ Λ' : 𝕜.ordinary.Levels, Λ'.sites = Λ.sites ∧
    ∀ l > 0, ∀ {α : Type} (w) (S : Finset α) (s ψ), (∀ t ∈ S, ‖𝕜.num (s t)‖ ≤ 1) →
      (Λ'.frame l).model w S s ψ = 𝕜.lim fun m => (Λ.frame ((p : ℕ) ^ m * l)).model w S s ψ := by
  have := p.2.pos
  have (l : ℝ) : ∃ (Q : _) (F : 𝕜.ordinary.Frame Q), Q.Linear ∧ F.sites = Λ.sites ∧ (0 < l → Q.scale = l ∧ 𝕜.IsLimit F fun m => Λ.frame ((p : ℕ) ^ m * l)) := by
    wlog z : 0 < l generalizing l
    · exact (this 1 one_pos).imp fun _ => .imp fun _ h => ⟨h.1, h.2.1, (absurd · z)⟩
    simpa only [z, true_imp_iff] using 𝕜.exists_isLimit _ (fun _ => Λ.sites_frame _) fun m => Λ.scale_width (l := (p : ℕ) ^ m * l) (by positivity)
  choose Q F lin sites scale lim using this
  exact ⟨⟨Q, F, _, sites, scale _, fun z o => (lim _ z).coarser (lim _ (by positivity)) fun m => by rw [mul_left_comm]; exact Λ.coarser (by positivity) o⟩, rfl,
    fun l z _ _ _ _ _ => (lim l z).model⟩

theorem exists_levels {T : Set Site} (c : T.Countable) : ∃ Λ : Levels W, Disjoint T Λ.sites ∧ ∀ (p) (𝕜 : Residue W p), ∃ Λ' : 𝕜.ordinary.Levels,
    Λ'.sites = Λ.sites ∧ ∀ l > 0, ∀ {α : Type} (w) (S : Finset α) (s ψ), (∀ t ∈ S, ‖𝕜.num (s t)‖ ≤ 1) →
      (Λ'.frame l).model w S s ψ = 𝕜.lim fun m => (Λ.frame ((p : ℕ) ^ m * l)).model w S s ψ :=
  (Levels.exists_fresh W c).imp fun Λ d => ⟨d, fun _ 𝕜 => 𝕜.exists_levels_of Λ⟩

end Residue
end Grand
