import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.BezoutCones
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.TiledFamilyComparison

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety
open Words (Ops Pair length codim codim_eq codim_comp dim_map_le)
open Tiles (Grid Free pencil both clsOf clsOf_eq clsOf_add act_clsOf AreTied codim_eq' length_ne lift_mem like_scaled)
open scoped ENNReal

variable {K F G ι N : Type} [OpField K] [OpField F] [Consts K F] {Γ : Grid K F} {n T : ℕ} {δ u d ℓ η : ℝ} {x : G → F} {V : Values} {E : Free Γ} {𝓜 : Filter (E.N → F)}
  {D : AddSubgroup F}

set_option maxHeartbeats 800000

variable (𝓜 D) in
def modelled : E.Sub := ⨆ Z : {Z : E.Sub // ∀ v ∈ Z, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ D}, Z

theorem le_modelled {Z : E.Sub} (k : ∀ v ∈ Z, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ D) : Z ≤ modelled 𝓜 D := le_iSup_of_le ⟨Z, k⟩ le_rfl

theorem of_modelled (h : E.HasModels 𝓜) {v} (m : v ∈ modelled 𝓜 D) : ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ D :=
  Submodule.iSup_induction (motive := fun v => ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ D) _ m (·.2) ((h.add 0 0).mono (by simp +contextual)) fun v w p q => by
    filter_upwards [h.add v w, p, q] with σ e p q using e ▸ add_mem p q

theorem keeps_modelled (h : E.HasModels 𝓜) {a} (k : ∀ b ∈ D, a * b ∈ D) : modelled 𝓜 D ≤ (modelled 𝓜 D).comap (E.φ a) :=
  Submodule.map_le_iff_le_comap.1 <| le_modelled <| by rintro _ ⟨v, m, rfl⟩; filter_upwards [h.smul a v, of_modelled h m] with σ e q using e ▸ k _ q

variable (Γ n T δ u d x) in
structure Target (W : Ops G V) where
  {Z : Type}
  (dom ker : AddSubgroup F)
  ev : F → Z → W.M
  add {a b : F} : a ∈ dom → b ∈ dom → ev (a + b) = ev a + ev b
  keeps (e : FreeRing G) : (∀ a ∈ dom, FreeRing.lift x e * a ∈ dom) ∧ ∀ a ∈ ker, FreeRing.lift x e * a ∈ ker
  act (e : FreeRing G) (z : Z) {a : F} : a ∈ dom → W.act e (ev a z) = ev (FreeRing.lift x e * a) z
  kill {a : F} : a ∈ ker → ev a = 0
  const (c : K) {a : F} : a ∈ dom → a * emb K F c ∈ dom ∧ ∀ z, ∃ z', ev (a * emb K F c) z = ev a z'
  hall {c : F} {μ : ℝ} {Φ : Submodule V.R W.M} : c ∈ dom → HasBoundedFibreZeros Γ T n c μ → (∀ z, ev c z ∈ Φ) → W.space.len - W.space.dim Φ ≤ (1 + δ) * μ * u + d

namespace Target

variable {W : Ops G V}

def scaled (X : Target Γ n T δ u d x W) {r : ℝ} (p : 0 ≤ r) {u' d'} (a : r * u = u') (b : r * d = d') : Target Γ n T δ u' d' x (Tiles.scaled W r) :=
  ⟨X.dom, X.ker, X.ev, X.add, X.keeps, X.act, X.kill, X.const, fun {_ _ Φ} m c e => by
    rw [(like_scaled W p).len, show (Tiles.scaled W r).space.dim Φ = r * W.space.dim Φ from ENNReal.toReal_ofReal_mul _ _ p, ← a, ← b]
    linarith [mul_le_mul_of_nonneg_left (X.hall (Φ := Φ) m c e) p]⟩

variable [Algebra ℚ E.R] [RamanujanBound.BigLength E.R] (X : Target Γ (n + 1) (T + 1) δ (n * E.u) d x W) (h : E.HasModels 𝓜) {P Q : Pair E.N E.values}

variable (𝓜 P) in
def Reads : Prop := P.hi ≤ modelled 𝓜 X.dom ∧ P.lo ≤ modelled 𝓜 X.ker

def val (P : Pair E.N E.values) (σ : E.N → F) (v : P.space.M) : X.Z → W.M := X.ev (σ (P.cls_surjective v).choose)

include h

theorem val_cls (p : X.Reads 𝓜 P) (v) : ∀ᶠ σ in 𝓜, X.val P σ (P.cls v) = X.ev (σ v) := by
  have m := (P.cls_surjective (P.cls v)).choose_spec
  unfold val
  generalize (P.cls_surjective (P.cls v)).choose = w at m
  rw [← sub_eq_zero, ← map_sub, Pair.cls_eq_zero] at m
  filter_upwards [h.add (w - v).1 v, of_modelled h (p.2 m), of_modelled h (p.1 (w - v).2), of_modelled h (p.1 v.2)] with σ a z i j
  replace a := congrArg X.ev a
  rwa [X.add i j, X.kill z, zero_add, ← Submodule.coe_add, sub_add_cancel] at a

theorem val_add (p : X.Reads 𝓜 P) (v w) : ∀ᶠ σ in 𝓜, X.val P σ (v + w) = X.val P σ v + X.val P σ w := by
  obtain ⟨v, rfl⟩ := P.cls_surjective v; obtain ⟨w, rfl⟩ := P.cls_surjective w
  filter_upwards [X.val_cls h p v, X.val_cls h p w, X.val_cls h p (v + w), h.add v w, of_modelled h (p.1 v.2), of_modelled h (p.1 w.2)] with σ a b c e p q
  rw [← map_add, a, b, c, Submodule.coe_add, e, X.add p q]

variable [Serves K F] [Algebra ℚ F] (eq : length E.values = E.G) (pos : 0 < n) (δ0 : 0 ≤ δ) (small : δ * ℓ + ((1 + δ) * 4 * (n * E.u) + d) ≤ η)
include eq pos δ0 small

theorem le_dim (p : X.Reads 𝓜 P) (row : E.row T n ≤ P.hi) (len : P.space.len ≤ ℓ) {Φ : Submodule E.values.R P.space.M} {Ψ : Submodule V.R W.M}
    (m : ∀ v ∈ Φ, ∀ᶠ σ in 𝓜, ∀ z, X.val P σ v z ∈ Ψ) : W.space.len - W.space.dim Ψ ≤ P.space.len - P.space.dim Φ + η := by
  have u0 := E.pos
  let J : Submodule Kᵐᵒᵖ F := ⟨⟨⟨{c | c ∈ X.dom ∧ ∀ z, X.ev c z ∈ Ψ}, fun p q => ⟨add_mem p.1 q.1, fun z => X.add p.1 q.1 ▸ add_mem (p.2 z) (q.2 z)⟩⟩,
    zero_mem _, by simp [X.kill (zero_mem _)]⟩, fun c a p => (X.const c.unop p.1).imp_right fun k z => (k z).elim fun z e => Set.mem_of_eq_of_mem e (p.2 z)⟩
  obtain ⟨c, mem, cheap⟩ := exists_hasBoundedFibreZeros E (J := J) (V := P.preimage Φ) pos (fun t τ z => by
    rw [← Submodule.span_eq (_ ⊓ E.row t n), E.G.span_eq_zero]
    rintro _ ⟨⟨v, k, rfl⟩, r⟩
    rw [← E.G.map_bot, Submodule.map_span, Set.image_singleton]
    refine h.null r ?_
    filter_upwards [m _ k, X.val_cls h p v, of_modelled h (p.1 v.2), h.mem r] with σ a e i j using z _ ⟨⟨i, e ▸ a⟩, j⟩) T
  have a := X.hall mem.1 cheap mem.2
  have b : E.G.real (E.row T n) (P.preimage Φ) ≤ P.space.len - P.space.dim Φ := by
    rw [← codim_eq', ← eq]; exact ENNReal.toReal_mono (length_ne _ _) ((P.length_image row Φ).ge.trans (Gauge.mono_left _ le_top))
  rw [mul_assoc, add_mul (_ / _), div_mul_cancel₀ _ (by positivity)] at a
  linarith [mul_le_mul_of_nonneg_left (b.trans ((sub_le_self _ (P.space.dim_nonneg Φ)).trans len)) δ0]

theorem type_le (p : X.Reads 𝓜 P) (q : X.Reads 𝓜 Q) (row : E.row T n ≤ P.hi) (le : P.hi ≤ Q.hi) (lp : P.space.len ≤ ℓ) (lq : Q.space.len ≤ ℓ) {L : Set (FreeRing G)}
    (t : ∀ e : L, Pair.Takes P Q (E.φ (FreeRing.lift x e))) (s) :
    (pencil fun e => Pair.map (t e)).type s ≤ (pencil fun e : L => W.act e).type s + 2 * (ℓ - W.space.len + η) := by
  have key {v} (m : v ∈ (pencil fun e => Pair.map (t e)).solved s) : ∀ᶠ σ in 𝓜, ∀ z, (X.val P σ v.1 z, X.val Q σ v.2 z) ∈ (pencil fun e : L => W.act e).solved s := by
    refine (Filter.eventually_comap.1 <| Tiles.eventually_solved (X := pencil fun e => Pair.map (t e)) (Y := pencil fun e : L => W.act e) (l := 𝓜.comap (Prod.fst (β := X.Z)))
      (m := fun i v => (X.val P i.1 v.1 i.2, X.val Q i.1 v.2 i.2)) (fun v w => ?_) (fun e v => ?_) m).mono fun σ h z => h (σ, z) rfl
    · exact (((X.val_add h p v.1 w.1).and (X.val_add h q v.2 w.2)).comap _).mono fun i h => Prod.ext (congrFun h.1 _) (congrFun h.2 _)
    obtain _ | e := e
    · exact ((X.val_add h q 0 0).comap _).mono fun i h => Prod.ext rfl (by simpa using congrFun h i.2)
    obtain ⟨v, w⟩ := v; obtain ⟨v, rfl⟩ := P.cls_surjective v
    refine (((X.val_add h p 0 0).and <| (X.val_cls h p v).and <| (X.val_cls h q ⟨_, (t e).1 v v.2⟩).and <| (h.smul (FreeRing.lift x e) v).and
      (of_modelled h (p.1 v.2))).comap _).mono fun i ⟨z, a, b, c, m⟩ => Prod.ext (by simpa using congrFun z i.2) ((congrFun b _).trans ?_)
    change X.ev (i.1 (E.φ _ v)) i.2 = W.act e (X.val P i.1 (P.cls v) i.2); rw [a, c, X.act _ _ m]
  have first := X.le_dim h eq pos δ0 small p row lp (Φ := ((pencil fun e => Pair.map (t e)).solved s).map (.fst ..))
    (Ψ := ((pencil fun e : L => W.act e).solved s).map (.fst ..)) (by rintro _ ⟨v, m, rfl⟩; exact (key m).mono fun σ h z => ⟨_, h z, rfl⟩)
  have second := X.le_dim h eq pos δ0 small q (row.trans le) lq (Φ := ((pencil fun e => Pair.map (t e)).solved s).comap (.inr ..))
    (Ψ := ((pencil fun e : L => W.act e).solved s).comap (.inr ..)) fun v m => by
      filter_upwards [key m, X.val_add h p 0 0] with σ h e z; simpa [show X.val P σ 0 = 0 by simpa using e] using h z
  rw [Ops.type, Ops.type, Tiles.dim_both, Tiles.dim_both]; linarith

theorem areTied {R : Pair E.N E.values} {x₀ : G → F} (keeps : ∀ g, E.φ (x₀ g) ∈ R.ring) {L : Set (FreeRing G)} (one : 1 ∈ L)
    (agree : L.EqOn (FreeRing.lift x₀) (FreeRing.lift x)) {H Y : E.Sub}
    (sub : E.mul (FreeRing.lift x '' L) (E.row T n) ≤ H) (hi : H ≤ R.hi ⊓ modelled 𝓜 X.dom) (lo : Y ≤ R.lo ⊓ modelled 𝓜 X.ker) (onto : E.G R.hi (H ⊔ R.lo) = 0) (ℓ0 : 0 ≤ ℓ)
    (short : E.G H Y ≤ .ofReal ℓ) (long : ℓ ≤ R.space.len + η) (big : ℓ ≤ W.space.len + η) : AreTied L (8 * η) (R.ops (E.φ <| x₀ ·)) 1 W := by
  have le : E.row T n ≤ H := (le_times (L := FreeRing.lift x '' L) ⟨1, one, map_one _⟩).trans sub
  replace short : length E.values H (R.lo ⊓ modelled 𝓜 X.ker) ≤ .ofReal ℓ := by rw [eq]; exact (E.G.anti_right lo).trans short
  let Q : Pair E.N E.values := ⟨H, R.lo ⊓ modelled 𝓜 X.ker, ne_top_of_le_ne_top ENNReal.ofReal_ne_top short⟩
  let P : Pair E.N E.values := ⟨E.row T n, Q.lo, ne_top_of_le_ne_top Q.finite ((length E.values).mono_left le)⟩
  have q : X.Reads 𝓜 Q := ⟨hi.trans inf_le_right, inf_le_right⟩
  have p : X.Reads 𝓜 P := ⟨le.trans q.1, q.2⟩
  have PQ : P ≤ Q := ⟨le, le_rfl⟩
  have QR : Q ≤ R := ⟨hi.trans inf_le_left, inf_le_left⟩
  have takes (e : L) : Pair.Takes P Q (E.φ (FreeRing.lift x e)) := ⟨fun _ m => sub (mem_times (Set.mem_image_of_mem _ e.2) m),
    fun v m => ⟨(agree e.2 ▸ lift_mem (S := R.ring.comap E.φ) keeps e.1).2 v m.1, keeps_modelled h (X.keeps e).2 m.2⟩⟩
  have lq : Q.space.len ≤ ℓ := ENNReal.toReal_le_of_le_ofReal ℓ0 short
  have lp : P.space.len ≤ Q.space.len := ENNReal.toReal_mono Q.finite ((length E.values).mono_left le)
  have lw := X.le_dim h eq pos δ0 small p le_rfl (lp.trans lq) (Φ := ⊥) (Ψ := ⊥) fun v m => by
    filter_upwards [X.val_add h p 0 0] with σ e z; simpa [show v = 0 from m] using congrFun e z
  rw [W.space.dim_bot, P.space.dim_bot] at lw
  have full : codim (Pair.incl QR) = 0 := by rw [Pair.codim_incl, eq]; exact congrArg ENNReal.toReal onto
  have lr : R.space.len ≤ Q.space.len := by linarith [codim_eq (Pair.incl QR), Q.space.dim_nonneg (Pair.incl QR).ker]
  have inj : P.space.dim (Pair.incl PQ).ker = 0 := (Pair.dim_ker PQ).trans (congrArg ENNReal.toReal (Gauge.eq_zero _ inf_le_right))
  let g : (both P.space Q.space).M →ₗ[E.values.R] R.space.M := Pair.incl QR ∘ₗ .snd ..
  have on (e : L) (v w) : g ((pencil fun e => Pair.map (takes e)).op e (P.cls v, w)) = clsOf R (E.φ (FreeRing.lift x e) v) := (clsOf_eq _).symm
  have unit (v w) : g ((pencil fun e => Pair.map (takes e)).op (some ⟨1, one⟩) (P.cls v, w)) = clsOf R v := (on ⟨1, one⟩ v w).trans (by rw [map_one, map_one]; rfl)
  have dense : ℓ - 3 * η ≤ R.space.dim (g ∘ₗ (pencil fun e => Pair.map (takes e)).op (some ⟨1, one⟩)).range := by
    refine le_trans ?_ (R.space.dim_mono (show (Pair.incl QR ∘ₗ Pair.incl PQ).range ≤ _ from ?_))
    · linarith [(codim_comp (Pair.incl PQ) (Pair.incl QR)).2, codim_eq (Pair.incl PQ), codim.eq_1 (Pair.incl QR ∘ₗ Pair.incl PQ)]
    rintro _ ⟨v, rfl⟩
    obtain ⟨v, rfl⟩ := P.cls_surjective v
    exact ⟨(P.cls v, 0), (unit v 0).trans (clsOf_eq _)⟩
  have top : (both P.space Q.space).dim (1 - (pencil fun e => Pair.map (takes e)).op none).range ≤ Q.space.len :=
    ((both ..).dim_mono (by rintro _ ⟨v, rfl⟩; exact ⟨v.2, trivial, by ext <;> simp⟩)).trans ((dim_map_le (Q := both P.space Q.space) (.inr ..) ⊤).trans (Q.space.dim_le _))
  refine Tiles.areTied one (W := (cond · (both P.space Q.space) R.space)) (W' := (cond · (both W.space W.space) W.space)) (ω := (R.ops (E.φ <| x₀ ·)).op) (ω' := W.op)
    (o := (pencil fun e => Pair.map (takes e)).op) (o' := (pencil fun e : L => W.act e).op) (η := 4 * η) (γ := 8 * η) (by linarith)
    (fun s => (X.type_le h eq pos δ0 small p q le_rfl le (lp.trans lq) lq takes s).trans (add_le_add le_rfl (by linarith))) g (.snd _ W.M W.M) (.inr _ W.M W.M)
    (fun e => LinearMap.ext fun ⟨v, w⟩ => ?_) (fun e => LinearMap.ext fun v => congrArg (W.act e) (LinearMap.congr_fun (map_one W.act) v.1))
    (LinearMap.ext fun _ => map_zero (Pair.incl QR)) rfl rfl (le_trans (b := ℓ + η) (sup_le (sup_le (top.trans ?_) (show R.space.len ≤ _ from ?_)) (show W.space.len ≤ _ from ?_))
      (le_trans ?_ (sub_le_sub_right (add_le_add_left dense _) _)))
  · obtain ⟨v, rfl⟩ := P.cls_surjective v
    exact (congrArg _ (unit v w)).trans ((act_clsOf keeps e.1 (QR.1 (le v.2))).trans ((congrArg (fun a => clsOf R (E.φ a v)) (agree e.2)).trans (on e v w).symm))
  all_goals linarith

end Target

variable [AddCommGroup N] [Module V.R N] (φ : F →+* Module.End V.R N) (Z : ι → Submodule V.R N)

def into (Y : ι → Submodule V.R N) : AddSubgroup F :=
  ⟨⟨⟨{a | ∀ i, ∀ v ∈ Z i, φ a v ∈ Y i}, fun p q i v m => by simpa using add_mem (p i v m) (q i v m)⟩, by simp⟩, by simp⟩

variable {φ Z}

theorem mul_mem_into {Y : ι → Submodule V.R N} {a} (k : ∀ i, ∀ v ∈ Y i, φ a v ∈ Y i) (b) (m : b ∈ into φ Z Y) : a * b ∈ into φ Z Y := fun i v p => by
  simpa using k i _ (m i v p)

def target [Fintype ι] {P : ι → Pair N V} (keeps : ∀ i g, φ (x g) ∈ (P i).ring) (le : ∀ i, (P i).lo ≤ (P i).hi) (full : ∀ i c, ∀ v ∈ Z i, φ (emb K F c) v ∈ Z i)
    (δ0 : 0 ≤ δ) (u0 : 0 ≤ u) (d0 : 0 ≤ d) (hall : ∀ ⦃c μ⦄, HasBoundedFibreZeros Γ T n c μ → ∑ i, length V (P i).hi ((Z i).map (φ c) ⊔ (P i).lo) ≤ .ofReal ((1 + δ) * μ * u + d)) :
    Target Γ n T δ u d x (.pi fun i => (P i).ops (φ <| x ·)) where
  Z := ∀ i, Z i
  dom := into φ Z (P · |>.hi)
  ker := into φ Z (P · |>.lo)
  ev a z i := clsOf _ (φ a (z i))
  add p q := funext₂ fun z i => by rw [map_add]; exact clsOf_add (p i _ (z i).2) (q i _ (z i).2)
  keeps e := have k (i) := lift_mem (S := (P i).ring.comap φ) (keeps i) e; ⟨mul_mem_into (k · |>.1), mul_mem_into (k · |>.2)⟩
  act e z a m := funext fun i => (Ops.IsHom.act (X := .pi fun i => (P i).ops (φ <| x ·)) (Y := (P i).ops (φ <| x ·)) (f := .proj i) (fun _ _ _ => rfl) ..).trans <|
    (act_clsOf (keeps i) e (m i _ (z i).2)).trans (congrArg _ (LinearMap.congr_fun (map_mul φ _ a) _).symm)
  kill m := funext₂ fun z i => (clsOf_eq (le i (m i _ (z i).2))).trans ((Pair.cls_eq_zero _).2 (m i _ (z i).2))
  const c a m := ⟨fun i v k => by simpa using m i _ (full i c v k), fun z => ⟨fun i => ⟨_, full i c _ (z i).2⟩, by simp⟩⟩
  hall {c μ Φ} m cheap all := by
    classical
    have := cheap.mem.2
    rw [← codim_eq']
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (((length _).anti_right (Y' := .pi .univ fun i => Φ.comap (.single V.R (fun i => (P i).space.M) i))
      (Submodule.iSup_map_single.ge.trans (iSup_le fun _ => Submodule.map_comap_le ..))).trans ?_)
    refine (((length _).mono_left (Submodule.pi_top .univ).ge).trans ((length _).pi ..).le).trans ((Finset.sum_le_sum fun i _ => ?_).trans (hall cheap))
    refine ((length V).mono_left (X' := (P i).image (P i).hi) fun v _ => (Pair.cls_surjective _ v).imp fun v e => ⟨v.2, e⟩).trans <|
      (Pair.length_image _ le_rfl _).trans_le (Gauge.anti_right _ (sup_le ?_ (Pair.le_preimage _ (le i) _)))
    rintro _ ⟨v, k, rfl⟩
    have := all (Pi.single i ⟨v, k⟩)
    rw [funext (Pi.apply_single (fun j (z : Z j) => clsOf (P j) (φ c z)) (fun j => (congrArg _ (map_zero _)).trans ((clsOf_eq (zero_mem _)).trans (map_zero _))) i ⟨v, k⟩),
      clsOf_eq (m i v k)] at this
    exact ⟨⟨_, m i v k⟩, this, rfl⟩

end FormsAsCovers.Summit.Far.Boxes
