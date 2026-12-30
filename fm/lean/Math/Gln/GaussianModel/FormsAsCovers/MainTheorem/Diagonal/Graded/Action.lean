import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Graded.FiltrationStep
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.KernelUpperBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.Defs

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Seeds PartialClassEmbedding
open scoped ENNReal NNReal

namespace PartialClassEmbedding
variable {G A R V : Type} [AddCommGroup G] [Ring A] [Ring R] [AddCommGroup V] [Module R V] (U : Submodule R V) {f : Module.End R V}

open Classical in
def onQuot (f : Module.End R V) : Module.End R (V ⧸ U) := if h : U ≤ U.comap f then U.mapQ U f h else 0

open Classical in
def onSub (f : Module.End R V) : Module.End R U := if h : U ≤ U.comap f then f.restrict h else 0

variable {U} {sec : G → AddSubgroup A} {u : A → Module.End R V}

theorem onQuot_mk (h : U ≤ U.comap f) (v) : onQuot U f (U.mkQ v) = U.mkQ (f v) := by rw [onQuot, dite_eq_left h]; rfl

theorem val_onSub (h : U ≤ U.comap f) (v) : (onSub U f v).1 = f v := by rw [onSub, dite_eq_left h]; rfl

variable (h : IsAction sec u) (k : ∀ ⦃a s⦄, s ∈ sec a → U ≤ U.comap (u s))
include h k

omit [AddCommGroup G] in
theorem IsAction.quot : IsAction sec (onQuot U <| u ·) := by
  refine ⟨?_, fun a b => ?_, fun a b => ?_⟩ <;> refine LinearMap.ext (U.mkQ_surjective.forall.2 fun v => ?_)
  · rw [h.one]; exact onQuot_mk le_rfl v
  · rw [h.add a b, LinearMap.add_apply, onQuot_mk (k a), onQuot_mk (k b), onQuot_mk (f := u _ + u _) fun _ m => U.add_mem (k a m) (k b m)]; rfl
  · rw [h.mul a b, Module.End.mul_apply, onQuot_mk (k b), onQuot_mk (k a), onQuot_mk (f := u _ * u _) fun _ m => k a (k b m)]; rfl

omit [AddCommGroup G] in
theorem IsAction.sub : IsAction sec (onSub U <| u ·) := by
  refine ⟨?_, fun a b => ?_, fun a b => ?_⟩ <;> ext v
  · rw [h.one]; exact val_onSub le_rfl v
  · rw [h.add a b, LinearMap.add_apply, U.coe_add, val_onSub (k a), val_onSub (k b), val_onSub (f := u _ + u _) fun _ m => U.add_mem (k a m) (k b m)]; rfl
  · rw [h.mul a b, Module.End.mul_apply, val_onSub (k a), val_onSub (k b), val_onSub (f := u _ * u _) fun _ m => k a (k b m)]; rfl

omit h k in
theorem IsAction.list {α E : Type} [Ring E] {O : Subring A} {u : A → E} (h : IsAction (fun _ : ℤ => O.toAddSubgroup) u) (a b : α → A) :
    ∀ l : List α, (∀ p ∈ l, a p ∈ O ∧ b p ∈ O) → (l.map fun p => a p * b p).sum ∈ O ∧ u (l.map fun p => a p * b p).sum = (l.map fun p => u (a p) * u (b p)).sum
  | [], _ => ⟨zero_mem _, by simpa using h.add (a := 0) (zero_mem _) (zero_mem _)⟩
  | p :: l, m => let ⟨x, y⟩ := m p (.head _); let ⟨z, e⟩ := list h a b l fun q i => m q (.tail _ i)
    ⟨add_mem (mul_mem x y) z, (h.add (a := 0) (O.mul_mem x y) z).trans (congrArg₂ _ (h.mul (a := 0) (b := 0) x y) e)⟩

end PartialClassEmbedding

variable {P R N : Type} [Divisors P] {d : ℕ} {X : Model P d} {D : P → ℝ}

local notation "𝔽" => X.self.Fn

theorem mem_allDegreeSections {s} (m : s ∈ secs X D) : s ∈ allDegreeSections X := m.elim (fun e => ⟨0, convex_zero, .inl e⟩) fun ⟨V, c, _, h⟩ => ⟨V, c, .inr ⟨V, c, le_rfl, h⟩⟩

theorem smul_center {F : Type} [OpField F] {s : F} (m : s ∈ Subring.center F) (γ : 𝔖) : γ • s = s :=
  let ⟨θ, u, _, e⟩ := OpField.swaps γ ∅ (fun _ => s) Set.countable_empty nofun; u.mul_right_cancel ((e 0).symm.trans (Subring.mem_center_iff.1 m θ))

theorem exists_of_joint {A : Type} [Ring A] [Ring R] [AddCommGroup N] [Module R N] (ρ : A →+* Module.End R N) {x : 𝔽 → _} {y : 𝔽 →+* _} {g}
    (h : ∀ {D s}, s ∈ secs X D → ∃ f, ρ f = x s) (k : ∀ s, ∃ f, ρ f = y s) (m : g ∈ joint x y) : ∃ f, ρ f = g :=
  (sup_le (Subring.closure_le.2 (Set.image_subset_iff.2 (Set.iUnion_subset fun _ _ => h))) (Set.range_subset_iff.2 k) : joint x y ≤ ρ.range) m

variable (X) in
structure Zone (A : Set Site) where
  hom : 𝔽 →+* 𝔽
  lies (s) : Lies A (hom s)
  mem {D s} : s ∈ secs X D → hom s ∈ allDegreeSections X
  fixed {s} (γ : 𝔖) : s ∈ Subring.center 𝔽 → γ • hom s = hom s

namespace Pairing.Product
variable {S : Pairing X} [Ring R] [AddCommGroup N] [Module R N] [Module S.Φ N] [SMulCommClass S.Φ R N] (T : S.Product R N) {A : Set Site}
  {W W' U : Submodule S.Φᵐᵒᵖ S.U} {f : S.E}

@[gcongr] theorem whole_mono (l : W ≤ W') : T.whole W ≤ T.whole W' := T.prod_mono l le_rfl

theorem whole_keeps (l : W ≤ W'.comap (S.act f)) : T.whole W ≤ (T.whole W').comap (T.act f) :=
  Submodule.map_le_iff_le_comap.1 ((T.map_whole ..).trans_le (T.whole_mono (Submodule.map_le_iff_le_comap.2 l)))

theorem isAction_act {G : Type} (sec : G → AddSubgroup S.E) : IsAction sec T.act :=
  ⟨LinearMap.ext (one_smul _), fun _ _ => LinearMap.ext (add_smul _ _), fun _ _ => LinearMap.ext (smul_smul _ _ · |>.symm)⟩

variable (W) in
abbrev onX (j : Zone X A) (s : 𝔽) := onQuot (T.whole W) (T.act (S.x (j.hom s)))

theorem isAction_left (j : Zone X A) (o : S.Off A W) : IsAction (secs X) (T.onX W j) :=
  ((T.isAction_act fun _ : ℤ => ⊤).comp (S.x.toRingHom.comp j.hom) fun _ => ⟨0, by simp⟩).quot fun _ _ m =>
    T.whole_keeps (o.keeps (x_mem (j.mem m)) (S.x.lies_iff.2 (j.lies _)))

variable (W W')

abbrev Step := (T.whole W).map (T.whole W').mkQ

def onStep (f : S.E) : Module.End R (T.Step W W') := onSub _ (onQuot _ (T.act f))

def down (M : Submodule R T.A) : Submodule R (T.Step W W') := (M.map (T.whole W').mkQ).comap (Submodule.subtype _)

def rank (M : Submodule R (T.Step W W')) : ℝ≥0∞ := ⨅ U : {U // M ≤ T.down W W' (T.whole U)}, Rk U.1 W'

variable {W W'} {M M' : Submodule R (T.Step W W')}

theorem rank_le (l : M ≤ T.down W W' (T.whole U)) : T.rank W W' M ≤ Rk U W' := iInf_le_of_le ⟨U, l⟩ le_rfl

@[gcongr] theorem down_mono {M M'} (l : M ≤ M') : T.down W W' M ≤ T.down W W' M' := Submodule.comap_mono (Submodule.map_mono l)

theorem map_down {M} (l : M ≤ T.whole W) : (T.down W W' M).map (Submodule.subtype _) = M.map (T.whole W').mkQ :=
  (Submodule.map_comap_subtype ..).trans (inf_of_le_right (Submodule.map_mono l))

theorem gauge_down (G : Gauge R) {M} (l : M ≤ T.whole W) (M') : G (T.down W W' M) (T.down W W' M') = G M (M' ⊔ T.whole W') := by
  rw [down.eq_def _ _ _ M', ← G.map_left, T.map_down l, G.map_map, Submodule.ker_mkQ]

theorem gauge_down_bot (G : Gauge R) {M} (l : M ≤ T.whole W) : G (T.down W W' M) ⊥ = G M (T.whole W') := by simpa [down] using T.gauge_down (W' := W') G l ⊥

variable (h : S.IsStep A W W')
include h

theorem onStep_mk (m : f ∈ S.ring ⊓ lying S.E A) {v : T.Step W W'} {w} (e : (T.whole W').mkQ w = v) : (T.whole W').mkQ (f • w) = T.onStep W W' f v := by
  have k := onQuot_mk (T.whole_keeps (h.bot.keeps m.1 m.2))
  rw [onStep, val_onSub, ← e, k]; · rfl
  rintro _ ⟨v, x, rfl⟩; exact ⟨_, T.whole_keeps (h.top.keeps m.1 m.2) x, (k v).symm⟩

theorem isAction_step : IsAction (fun _ : ℤ => (S.ring ⊓ lying S.E A).toAddSubgroup) (T.onStep W W') :=
  ((T.isAction_act fun _ : ℤ => (S.ring ⊓ lying S.E A).toAddSubgroup).quot fun _ _ m => T.whole_keeps (h.bot.keeps m.1 m.2)).sub fun _ _ m _ ⟨v, x, e⟩ =>
    ⟨_, T.whole_keeps (h.top.keeps m.1 m.2) x, e ▸ (onQuot_mk (T.whole_keeps (h.bot.keeps m.1 m.2)) v).symm⟩

def stepHom : ↥(S.ring ⊓ lying S.E A) →+* Module.End R (T.Step W W') where
  toFun f := T.onStep W W' f
  map_one' := (T.isAction_step h).one
  map_mul' a b := (T.isAction_step h).mul (a := 0) (b := 0) a.2 b.2
  map_add' a b := (T.isAction_step h).add (a := 0) a.2 b.2
  map_zero' := LinearMap.ext fun v => left_eq_add.1 (LinearMap.congr_fun ((T.isAction_step h).add (a := 0) (zero_mem _) (zero_mem _)) v |>.symm.trans
    (by rw [add_zero]) |>.symm)

theorem map_le_down (m : f ∈ S.ring ⊓ lying S.E A) (l : M ≤ T.down W W' (T.whole U)) : M.map (T.onStep W W' f) ≤ T.down W W' (T.whole (U.map (S.act f))) :=
  Submodule.map_le_iff_le_comap.2 fun _ x => let ⟨w, x, e⟩ := l x; ⟨_, (T.map_whole ..).le ⟨w, x, rfl⟩, T.onStep_mk h m e⟩

theorem rank_range (m : f ∈ S.ring ⊓ lying S.E A) : T.rank W W' (T.onStep W W' f).range ≤ Rk (W.map (S.act f)) W' :=
  T.rank_le (Submodule.map_top (T.onStep W W' f) ▸ T.map_le_down h m fun v _ => v.2)

variable (free : S.IsFree)

def onY (j : Zone X A) : 𝔽 →+* Module.End R (T.Step W W') :=
  (T.stepHom h).comp ((S.y.toRingHom.comp j.hom).codRestrict _ fun s => ⟨free.y_ring _, S.y.lies_iff.2 (j.lies s)⟩)

omit h in
theorem _root_.FormsAsCovers.Summit.Diagonal.Zone.x_mem (j : Zone X A) {s} (m : s ∈ secs X D) : S.x (j.hom s) ∈ S.ring ⊓ lying S.E A :=
  ⟨Pairing.x_mem (j.mem m), S.x.lies_iff.2 (j.lies s)⟩

theorem rank_sum_onStep_le_Rk (j k : Zone X A) (l : List (X.F × 𝔽)) (mem : ∀ p ∈ l, ∃ D, p.2 ∈ secs X D) :
    T.rank W W' (l.map fun p => T.onY h free k (X.self.embed p.1) * T.onStep W W' (S.x (j.hom p.2))).sum.range ≤
      Rk (W.map (S.act (l.map fun p => S.y (k.hom (X.self.embed p.1)) * S.x (j.hom p.2)).sum)) W' := by
  obtain ⟨m, e⟩ := (T.isAction_step h).list (fun p => S.y (k.hom (X.self.embed p.1))) (fun p => S.x (j.hom p.2)) l fun p i =>
    ⟨⟨free.y_ring _, S.y.lies_iff.2 (k.lies _)⟩, (mem p i).elim fun _ => j.x_mem⟩
  have := T.rank_range h m
  rwa [e] at this

set_option maxHeartbeats 400000 in
theorem actionPair_onStep {G B c} (flat : T.IsFlat G B c) {j k : Zone X A} (m : ℝ≥0)
    (const : ∀ c, S.x (j.hom (X.self.embed (emb X.k X.F c))) = S.y (k.hom (X.self.embed (emb X.k X.F c)))) :
    ActionPair m (fun s => T.onStep W W' (S.x (j.hom s))) (T.onY h free k) (m * T.rank W W' · / Rk W W') where
  action := (T.isAction_step h).comp (S.x.toRingHom.comp j.hom) fun _ => ⟨0, fun _ => j.x_mem⟩
  const c := congrArg _ (const c)
  commute t m z := Commute.map (x := ⟨_, j.x_mem m⟩) (y := ⟨_, free.y_ring _, S.y.lies_iff.2 (k.lies t)⟩)
    (Subtype.ext (Apart.of_fixed (x := S.x (j.hom _)) fun γ => by rw [← map_smul, j.fixed γ z]).commute.eq) (T.stepHom h)
  mono _ _ l := by dsimp only; gcongr; exact le_iInf fun U => T.rank_le (l.trans U.2)
  sup _ _ := by
    rw [← ENNReal.add_div, ← mul_add]; gcongr
    exact ENNReal.le_iInf_add_iInf fun U V => (T.rank_le (sup_le (U.2.trans (by gcongr; exact le_sup_left)) (V.2.trans (by gcongr; exact le_sup_right)))).trans (Rk.sup_le_add ..)
  map M g mem := by
    obtain ⟨f, rfl⟩ := exists_of_joint (T.stepHom h) (fun m => ⟨⟨_, j.x_mem m⟩, rfl⟩) (fun s => ⟨⟨_, free.y_ring _, S.y.lies_iff.2 (k.lies s)⟩, rfl⟩) mem
    gcongr
    exact le_iInf fun U => (T.rank_le (T.map_le_down h f.2 U.2)).trans ((Rk.map_left ..).trans_le (Rk.anti_right (h.bot.keeps f.2.1 f.2.2)))
  unit {D s} M mem u := by
    gcongr
    refine le_iInf fun U => (T.rank_le (U := Rk.closure (W ⊓ (U.1 ⊔ W').comap (S.act (S.x (j.hom s))))) ?_).trans ?_
    · refine fun ⟨_, v, x, e⟩ l => ⟨v, ?_, e⟩
      obtain ⟨⟨σ, eq⟩, w, a, b⟩ := And.intro ((u.map j.hom).map S.x) (U.2 l)
      have into := add_mem (T.whole_mono (le_sup_right (a := U.1)) ((Submodule.Quotient.eq _).1 ((T.onStep_mk h (j.x_mem mem) e).trans b.symm))) (T.whole_mono le_sup_left a)
      rw [Rk.closure_inf]
      refine flat.inf_le _ _ ⟨x, ?_⟩
      simpa [← eq, smul_smul] using! T.whole_keeps (f := ↑σ⁻¹) (W' := (U.1 ⊔ W').comap (S.act σ)) (fun _ m => by simpa [smul_smul]) into
    · grw [Rk.closure_left, h.comap_le (j.mem mem) (u.map _) (j.lies s), Rk.sup_self]
  share s := by
    rw [mul_div_assoc]; gcongr
    exact ENNReal.div_le_of_le_mul ((T.rank_range h ⟨free.y_ring _, S.y.lies_iff.2 (k.lies s)⟩).trans (h.share free k.lies s))

end Pairing.Product

end FormsAsCovers.Summit.Diagonal
