import Gln.GaussianModel.Arakelov.ThetaMultipliers.KanExtension.Limit

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta
open CategoryTheory Pres Filter
open scoped Classical

variable {G A B C D Λ : Type} [AddCommGroup G] [Ring A] [Ring B] [Ring C] [Ring D] [Ring Λ]
  {𝒜 : Graded G A} {𝒯 : Graded G B} {r : ℕ} {ξ : 𝒯.Axes r} {𝒞 : Graded G C} {𝒟 : Graded G D} {a b c d : G}

structure Into.IsLinear (φ : 𝒞 →ᵍ 𝒜) (V : 𝒞.Mod Λ) (a : G) (U : Set G) (F : ∀ b, A → V b) : Prop where
  add {b f g} : b - a ∈ U → f ∈ 𝒜.deg (b - a) → g ∈ 𝒜.deg (b - a) → F b (f + g) = F b f + F b g
  mul {b c f t} : b - a ∈ U → c - a ∈ U → f ∈ 𝒜.deg (b - a) → t ∈ 𝒞.deg (c - b) → F c (f * φ t) = V.act b c t (F b f)

structure Into.IsNarrow (φ : 𝒞 →ᵍ 𝒜) (𝓕 : Filter G) : Prop where
  central (t f) : Commute (φ t) f
  zero : pure 0 ≤ 𝓕
  add : Tendsto (fun p : G × G => p.1 + p.2) (𝓕 ×ˢ 𝓕) 𝓕
  generate {U} : U ∈ 𝓕 → ∀ e, 𝒜.deg e ≤ .closure {g | ∃ d ∈ U, ∃ f ∈ 𝒜.deg d, ∃ t ∈ 𝒞.deg (e - d), f * φ t = g}
  extend {U} : U ∈ 𝓕 → ∀ {Λ : Type} [Ring Λ] {V : 𝒞.Mod Λ} {a F}, φ.IsLinear V a U F →
    ∃ F', φ.IsLinear V a .univ F' ∧ ∀ᶠ d in 𝓕, ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), F' b f = F b f

namespace Into
variable {φ : 𝒞 →ᵍ 𝒜} {𝓕 : Filter G} {V : 𝒞.Mod Λ} {F F' : ∀ b, A → V b} {U : Set G}

theorem IsNarrow.induction (h : φ.IsNarrow 𝓕) {p : ∀ b, A → Prop} (base : ∀ᶠ d in 𝓕, ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), p b f)
    (add : ∀ b f g, f ∈ 𝒜.deg (b - a) → g ∈ 𝒜.deg (b - a) → p b f → p b g → p b (f + g))
    (mul : ∀ b c f t, f ∈ 𝒜.deg (b - a) → t ∈ 𝒞.deg (c - b) → p b f → p c (f * φ t)) (b) : ∀ f ∈ 𝒜.deg (b - a), p b f := by
  intro f m
  have := h.generate base _ m
  suffices f ∈ 𝒜.deg (b - a) ∧ p b f from this.2
  have key {d} (u : ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), p b f) {f t} (v : f ∈ 𝒜.deg d) (w : t ∈ 𝒞.deg (b - a - d)) :
      f * φ t ∈ 𝒜.deg (b - a) ∧ p b (f * φ t) :=
    ⟨Graded.mul_mem v (φ.mem w), mul (a + d) _ _ _ (Graded.cast v) (Graded.cast w) (u _ (by simp) _ (Graded.cast v))⟩
  clear m
  induction this using AddSubgroup.closure_induction'' with
  | mem _ m => obtain ⟨d, u, f, v, t, w, rfl⟩ := m; exact key u v w
  | neg_mem _ m => obtain ⟨d, u, f, v, t, w, rfl⟩ := m; simpa only [neg_mul] using key u (neg_mem v) w
  | zero => simpa only [zero_mul] using key (h.zero base) (zero_mem _) (zero_mem _)
  | add _ _ _ _ u v => exact ⟨add_mem u.1 v.1, add _ _ _ u.1 v.1 u.2 v.2⟩

theorem IsNarrow.ext (h : φ.IsNarrow 𝓕) (p : φ.IsLinear V a .univ F) (q : φ.IsLinear V a .univ F')
    (e : ∀ᶠ d in 𝓕, ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), F b f = F' b f) : ∀ b, ∀ f ∈ 𝒜.deg (b - a), F b f = F' b f :=
  h.induction e (fun _ _ _ u v e e' => by rw [p.add trivial u v, q.add trivial u v, e, e'])
    fun _ _ _ _ u v e => by rw [p.mul trivial trivial u v, q.mul trivial trivial u v, e]

end Into

variable (𝒞 𝒯) in
structure Monomials where
  ring : C →+* Subring.center B
  mem {a : G} {t : C} : t ∈ 𝒞.deg a → (ring t).1 ∈ 𝒯.deg a

namespace Steps
variable {θ : 𝒯 →ᵍ 𝒟} {E : 𝒟.Mod Λ} (Φ : Steps ξ θ E) (𝒢 : Probes ξ) (X : Pres ξ) (η : Monomials 𝒯 𝒞) {P Q : Pres ξ} {f g : A}

abbrev toric : 𝒞.Mod Λ := .of (Φ.Kan 𝒢 <| X.twist ·) (fun a b t h => Φ.push 𝒢 (X.scalar a b _ (η.mem h)))
  (fun _ _ m => (congrArg (Φ.push 𝒢 · m) (hom_ext (by simp))).trans (Φ.push_id m))
  (fun _ _ _ _ _ _ m => (congrArg (Φ.push 𝒢 · m) (hom_ext (by simp))).trans (Φ.push_add ..))
  fun _ _ _ _ _ _ _ _ m => (Φ.push_push ..).trans (congrArg (Φ.push 𝒢 · m) (hom_ext (by simp)))

variable (𝒜) in
structure Whole where
  {φ : 𝒞 →ᵍ 𝒜}
  ψ : 𝒜 →ᵍ 𝒟
  {𝓕 : Filter G}
  narrow : φ.IsNarrow 𝓕
  opens : ∀ {P}, 𝒢.good P → ∀ᶠ d in 𝓕, 𝒢.good (P.twist d)
  agree (t) : ψ (φ t) = θ (η.ring t)
  commute : ∀ {d e f t}, f ∈ 𝒜.deg d → t ∈ 𝒯.deg e → Commute (ψ f) (θ t)
  mem : ∀ {P : Pres ξ} {k d f}, f ∈ 𝒜.deg d → k ∈ Φ.obj P → (fun i => E.act _ _ (ψ f) (k i)) ∈ Φ.obj (P.twist d)

namespace Whole
variable {Φ 𝒢 X η} (W : Φ.Whole 𝒜 𝒢 η)

variable (P d f) in
def mul : Φ.obj P →ₗ[Λ] Φ.obj (P.twist d) :=
  if h : f ∈ 𝒜.deg d then (LinearMap.pi fun i => E.act _ _ (W.ψ f) ∘ₗ .proj i).restrict fun _ => W.mem h else 0

theorem mul_apply (h : f ∈ 𝒜.deg d) (k i) : (W.mul d P f k).1 i = E.act _ _ (W.ψ f) (k.1 i) := by rw [mul, dite_eq_left h]; rfl

theorem map_mul (h : f ∈ 𝒜.deg d) (u : P.twist d ⟶ Q) (k j) :
    (Φ.map u (W.mul d P f k)).1 j = ∑ i, E.act _ _ (W.ψ f * θ (val u i j)) (k.1 i) :=
  (mat_apply ..).trans (Finset.sum_congr rfl fun i _ => (congrArg _ (W.mul_apply h k i)).trans (E.act_act (Graded.cast (W.ψ.mem h)) (θ.mem (maps_val u i j)) _))

theorem mul_map (u : P ⟶ Q) (k) : W.mul d Q f (Φ.map u k) = Φ.map (twistMap u d) (W.mul d P f k) := by
  by_cases h : f ∈ 𝒜.deg d; swap; simp [mul, h]
  ext j
  rw [W.map_mul h, W.mul_apply h, coe_map, mat_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (E.act_act (θ.mem (maps_val u i j)) (Graded.cast (W.ψ.mem h)) _).trans
    (congrArg (E.act _ _ · _) (W.commute h (maps_val u i j)).symm)

def times (u : P ⟶ X.twist a) (b : G) (f : A) : Φ.obj P →ₗ[Λ] Φ.Kan 𝒢 (X.twist b) := Φ.cls 𝒢 (move u b) ∘ₗ W.mul _ P f

theorem times_comp (p : 𝒢.good (P.twist (b - a))) (q : 𝒢.good (Q.twist (b - a))) (v : P ⟶ Q) (u : Q ⟶ X.twist a) (k) :
    W.times (v ≫ u) b f k = W.times u b f (Φ.map v k) := by
  simp only [times, LinearMap.comp_apply]; rw [mul_map, ← Φ.cls_comp p q]; rfl

theorem times_congr (p : 𝒢.good P) (q : 𝒢.good Q) {u : P ⟶ X.twist a} {v : Q ⟶ X.twist a} {k l} (e : Φ.cls 𝒢 u k = Φ.cls 𝒢 v l) :
    ∀ᶠ d in W.𝓕, ∀ b, b - a = d → ∀ f, W.times u b f k = W.times v b f l := by
  have s := 𝒢.sum p q
  obtain ⟨T, t, w, z, h, n, m⟩ := (Φ.cls_eq_zero s (g := desc u v) (k := Φ.map (pair (𝟙 _) 0) k - Φ.map (pair 0 (𝟙 _)) l)).1
    (by rw [_root_.map_sub, ← Φ.cls_comp p s, ← Φ.cls_comp q s]; simp [e])
  filter_upwards [W.opens p, W.opens q, W.opens t]
  rintro _ p q t b rfl f
  rw [show u = (pair (𝟙 _) 0 ≫ w) ≫ z by simp [h], show v = (pair 0 (𝟙 _) ≫ w) ≫ z by simp [h], W.times_comp p t, W.times_comp q t,
    ← sub_eq_zero, ← _root_.map_sub, ← map_map, ← map_map, ← _root_.map_sub, ← m, times, LinearMap.comp_apply, mul_map]
  have := null_twist (d := b - a) (c := (X.twist b).src) (isNull_incl z) fun _ => by dsimp; abel
  exact Φ.cls_rel (Φ.map_mem_rel (f := twistMap (incl z) (b - a)) (g := move z b) this _)

theorem isLinear_times (u : P ⟶ X.twist a) (k) : W.φ.IsLinear (Φ.toric 𝒢 X η) a {d | 𝒢.good (P.twist d)} (W.times u · · k) where
  add {b f g} _ p q := .trans (congrArg (Φ.cls 𝒢 _) <| by
    ext i
    simp [W.mul_apply p, W.mul_apply q, W.mul_apply (add_mem p q), E.act_add (a := P.src i) (b := b - a + P.src i) (Graded.cast (W.ψ.mem p)) (Graded.cast (W.ψ.mem q))])
    (LinearMap.map_add _ (W.mul _ P f k) (W.mul _ P g k))
  mul {b c f t} p q h m := by
    have n : (η.ring t).1 ∈ 𝒯.deg (c - a - (b - a)) := η.mem (Graded.cast m)
    have e : move u b ≫ X.scalar b c _ (η.mem m) = P.scalar _ _ _ n ≫ move u c := hom_ext (by ext; simpa using Subring.mem_center_iff.1 (η.ring t).2 _)
    simp only [dite_eq_left m, times, LinearMap.comp_apply, push_cls]
    rw [e, Φ.cls_comp p q]
    congr 1; ext j
    rw [W.map_mul h, W.mul_apply (Graded.mul_mem h (W.φ.mem m)), Fintype.sum_eq_single j] <;> simp +contextual [W.agree]

theorem exists_act (m : Φ.Kan 𝒢 (X.twist a)) : ∃ F, W.φ.IsLinear (Φ.toric 𝒢 X η) a .univ F ∧ ∀ P, 𝒢.good P → ∀ (u : P ⟶ _) k, Φ.cls 𝒢 u k = m →
    ∀ᶠ d in W.𝓕, ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), F b f = W.times u b f k := by
  obtain ⟨P, p, u, k, rfl⟩ := Φ.exists_cls m
  obtain ⟨F, l, e⟩ := W.narrow.extend (W.opens p) (W.isLinear_times u k)
  exact ⟨F, l, fun Q q v n h => (e.and (W.times_congr p q h.symm)).mono fun _ h b e f m => (h.1 b e f m).trans (h.2 b e f)⟩

def act (m : Φ.Kan 𝒢 (X.twist a)) : ∀ b, A → Φ.Kan 𝒢 (X.twist b) := (W.exists_act m).choose

theorem isLinear_act (m : Φ.Kan 𝒢 (X.twist a)) : W.φ.IsLinear (Φ.toric 𝒢 X η) a .univ (W.act m) := (W.exists_act m).choose_spec.1

theorem act_cls (p : 𝒢.good P) (u : P ⟶ X.twist a) (k) :
    ∀ᶠ d in W.𝓕, ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a), W.act (Φ.cls 𝒢 u k) b f = W.times u b f k := (W.exists_act _).choose_spec.2 P p u k rfl

attribute [irreducible] act

theorem smul_add_act (s : Λ) (m n : Φ.Kan 𝒢 (X.twist a)) : ∀ b, ∀ f ∈ 𝒜.deg (b - a), W.act (s • m + n) b f = s • W.act m b f + W.act n b f := by
  refine W.narrow.ext (W.isLinear_act _) ⟨fun u p q => ?_, fun u v p q => ?_⟩ ?_
  · simp only [(W.isLinear_act _).add u p q, smul_add]; abel
  · rw [(W.isLinear_act _).mul u v p q, (W.isLinear_act _).mul u v p q, LinearMap.map_add, LinearMap.map_smul]
  obtain ⟨P, p, u, k, l, rfl, rfl⟩ := Φ.exists_cls₂ m n
  filter_upwards [W.act_cls p u k, W.act_cls p u l, W.act_cls p u (s • k + l)] with _ x y z b e f h
  simpa [x b e f h, y b e f h] using z b e f h

theorem act_one (m : Φ.Kan 𝒢 (X.twist a)) : W.act m a 1 = m := by
  obtain ⟨P, p, u, k, rfl⟩ := Φ.exists_cls m
  have o : 1 ∈ 𝒜.deg (a - a) := Graded.cast 𝒜.one_mem
  let v : P.twist (a - a) ⟶ P := homMk 1 (Maps.one (a := P.src)).cast (by simpa using null_twist (c := P.tgt) (d := a - a) P.rel_mem)
  rw [W.narrow.zero (W.act_cls p u k) a (sub_self a) 1 o, times, LinearMap.comp_apply, show move u a = v ≫ u from hom_ext (Matrix.one_mul _).symm,
    Φ.cls_comp (sub_self a ▸ W.narrow.zero (W.opens p)) p]
  congr 1; ext j
  rw [W.map_mul o, Fintype.sum_eq_single j] <;> simp +contextual [v]

theorem act_toric (m : Φ.Kan 𝒢 (X.twist a)) {t} (h : t ∈ 𝒞.deg (b - a)) : W.act m b (W.φ t) = Φ.push 𝒢 (X.scalar a b _ (η.mem h)) m := by
  simpa [h, act_one] using (W.isLinear_act m).mul (b := a) trivial trivial (Graded.cast 𝒜.one_mem) h

theorem isLinear_mul (m : Φ.Kan 𝒢 (X.twist a)) (h : f ∈ 𝒜.deg (b - a)) : W.φ.IsLinear (Φ.toric 𝒢 X η) b .univ fun c g => W.act m c (f * g) :=
  ⟨fun u p q => by rw [mul_add]; exact (W.isLinear_act m).add u (Graded.mul_mem h p) (Graded.mul_mem h q),
    fun u v p q => by rw [← mul_assoc]; exact (W.isLinear_act m).mul u v (Graded.mul_mem h p) q⟩

theorem toric_act (m : Φ.Kan 𝒢 (X.twist a)) {t} (h : t ∈ 𝒞.deg (b - a)) :
    ∀ c, ∀ f ∈ 𝒜.deg (c - b), W.act ((Φ.toric 𝒢 X η).act a b t m) c f = W.act m c (W.φ t * f) := by
  refine W.narrow.ext (W.isLinear_act _) (W.isLinear_mul m (W.φ.mem h)) ?_
  obtain ⟨P, p, u, k, rfl⟩ := Φ.exists_cls m
  filter_upwards [W.act_cls p u k, W.act_cls p (u ≫ X.scalar a b _ (η.mem h)) k]
  rintro _ x y c rfl f n
  have l : t ∈ 𝒞.deg (c - (c - b + a)) := Graded.cast h
  rw [W.narrow.central, (W.isLinear_act _).mul trivial trivial (Graded.cast n) l, x _ (by simp) _ (Graded.cast n)]
  simp only [dite_eq_left h, dite_eq_left l, push_cls, y c rfl f n, times, LinearMap.comp_apply]
  have key {d e} (w : d = e) (u : P.twist d ⟶ X.twist c) (v : P.twist e ⟶ X.twist c) (z : (val u :) = (val v :)) :
      Φ.cls 𝒢 u (W.mul d P f k) = Φ.cls 𝒢 v (W.mul e P f k) := by subst w; rw [hom_ext z]
  exact key (by simp) _ _ rfl

theorem act_act (m : Φ.Kan 𝒢 (X.twist a)) : ∀ b, ∀ f ∈ 𝒜.deg (b - a), ∀ c, ∀ g ∈ 𝒜.deg (c - b), W.act (W.act m b f) c g = W.act m c (f * g) := by
  refine W.narrow.induction ?_ (fun b f f' p q x y c g n => ?_) fun b b' f t p q x c g n => ?_
  · obtain ⟨P, p, u, k, rfl⟩ := Φ.exists_cls m
    filter_upwards [W.act_cls p u k, W.opens p, (W.narrow.add.eventually (W.act_cls p u k)).curry]
    rintro _ x q y b rfl f h
    refine W.narrow.ext (W.isLinear_act _) (W.isLinear_mul _ h) ?_
    filter_upwards [y, W.act_cls q (move u b) (W.mul _ P f k)]
    rintro _ y z c rfl g n
    rw [x b rfl f h, y c (by abel) _ (Graded.mul_mem h n)]
    simp only [times, LinearMap.comp_apply] at z ⊢
    rw [z c rfl g n]
    have key {s s' t t'} (hs : s = s') (ht : t = t') (p p') (u : Pres.mk s t P.rel p ⟶ X.twist c) (v : Pres.mk s' t' P.rel p' ⟶ X.twist c)
        (z : (val u :) = (val v :)) (l : Φ.obj (.mk s t P.rel p)) (l' : Φ.obj (.mk s' t' P.rel p'))
        (e : ∀ i, l.1 i = E.act _ _ (W.ψ (f * g)) (k.1 i)) (e' : ∀ i, l'.1 i = E.act _ _ (W.ψ (f * g)) (k.1 i)) :
        Φ.cls 𝒢 u l = Φ.cls 𝒢 v l' := by subst hs ht; rw [hom_ext z]; congr 1; ext; rw [e, e']
    refine key (s := (c - b + (b - a + P.src ·) ·)) (s' := (c - a + P.src ·)) (t := (c - b + (b - a + P.tgt ·) ·)) (t' := (c - a + P.tgt ·)) (by ext; dsimp; abel)
      (by ext; dsimp; abel) _ _ (move (move u b) c) (move u c) rfl (W.mul _ _ g (W.mul _ P f k)) (W.mul _ P (f * g) k) (fun i => ?_) (W.mul_apply (Graded.mul_mem h n) k)
    rw [W.mul_apply n, W.mul_apply h, E.act_act (Graded.cast (W.ψ.mem h)) (Graded.cast (W.ψ.mem n)), _root_.map_mul]
  · rw [(W.isLinear_act m).add trivial p q, add_mul, (W.isLinear_act m).add trivial (Graded.mul_mem p n) (Graded.mul_mem q n), ← x c g n, ← y c g n]
    simpa using W.smul_add_act 1 _ _ c g n
  · rw [(W.isLinear_act m).mul trivial trivial p q, W.toric_act _ q c g n, x _ _ (Graded.mul_mem (W.φ.mem q) n), mul_assoc]

theorem add_act (h : f ∈ 𝒜.deg (b - a)) (m n : Φ.Kan 𝒢 (X.twist a)) : W.act (m + n) b f = W.act m b f + W.act n b f := by
  simpa using W.smul_add_act 1 m n b f h

variable (X) in
abbrev mod : 𝒜.Mod Λ := .of (Φ.Kan 𝒢 <| X.twist ·)
  (fun _ b f h => ⟨⟨(W.act · b f), W.add_act h⟩, fun s m => add_right_cancel ((W.add_act h _ 0).symm.trans (W.smul_add_act s m 0 b f h))⟩)
  (fun _ _ => W.act_one) (fun _ _ _ _ p q m => (W.isLinear_act m).add trivial p q) fun _ _ _ _ _ p q _ m => W.act_act m _ _ p _ _ q

theorem mod_act (h : f ∈ 𝒜.deg (b - a)) (m) : (W.mod X).act a b f m = W.act m b f := by simp [h]

theorem comm {N : 𝒜.Mod Λ} (L : ∀ a, Φ.Kan 𝒢 (X.twist a) →ₗ[Λ] N a)
    (toric : ∀ a b t (h : t ∈ 𝒞.deg (b - a)) m, L b (Φ.push 𝒢 (X.scalar a b _ (η.mem h)) m) = N.act a b (W.φ t) (L a m))
    (narrow : ∀ a P, 𝒢.good P → ∀ (u : P ⟶ X.twist a) k, ∀ᶠ d in W.𝓕, ∀ b, b - a = d → ∀ f ∈ 𝒜.deg (b - a),
      L b (W.times u b f k) = N.act a b f (L a (Φ.cls 𝒢 u k))) (a b) : ∀ f ∈ 𝒜.deg (b - a), ∀ m, L b ((W.mod X).act a b f m) = N.act a b f (L a m) := by
  intro f h m
  rw [W.mod_act h]
  refine W.narrow.induction (p := fun b f => L b (W.act m b f) = N.act a b f (L a m)) ?_ (fun _ _ _ p q x y => ?_) (fun _ _ _ _ p q x => ?_) b f h
  · obtain ⟨P, p, u, k, rfl⟩ := Φ.exists_cls m
    filter_upwards [W.act_cls p u k, narrow a P p u k] with _ x y b e f h
    rw [x b e f h, y b e f h]
  · rw [(W.isLinear_act m).add trivial p q, _root_.map_add, x, y, N.act_add p q]
  · rw [(W.isLinear_act m).mul trivial trivial p q, ← N.act_act p (W.φ.mem q), ← x, ← toric _ _ _ q]; simp [q]

variable (X) in
abbrev self : 𝒜.Mod Λ := .of (Φ.obj <| X.twist ·)
  (fun a b f h => (LinearMap.pi fun i => E.act _ _ (W.ψ f) ∘ₗ .proj i).restrict fun k m => by
    have := Φ.mem (move (𝟙 (X.twist a)) b) (W.mem h m)
    convert this; ext j
    rw [mat_apply, Fintype.sum_eq_single j (by simp +contextual)]
    simp [E.act_one_act (show b - a + (a + X.src j) = b + X.src j by abel)])
  (by intros; ext; simp) (fun a b _ _ p q _ => by
    ext i; simp [E.act_add (a := a + X.src i) (b := b + X.src i) (Graded.cast (W.ψ.mem p)) (Graded.cast (W.ψ.mem q))])
  fun a b c _ _ p q _ _ => by
    ext i; simp [E.act_act (a := a + X.src i) (b := b + X.src i) (c := c + X.src i) (Graded.cast (W.ψ.mem p)) (Graded.cast (W.ψ.mem q))]

theorem self_act (h : f ∈ 𝒜.deg (b - a)) (m : Φ.obj (X.twist a)) (i) : Subtype.val ((W.self X).act a b f m) i = E.act _ _ (W.ψ f) (m.1 i) :=
  by simp only [self, dite_eq_left h]; rfl

variable (X) in
def value : (W.mod X).Hom (W.self X) := .of (Φ.value 𝒢 <| X.twist ·) <| W.comm (N := W.self X) _
  (fun a b t h m => Subtype.ext <| funext fun j => by
    obtain ⟨P, p, u, k, rfl⟩ := Φ.exists_cls m
    refine .trans ?_ (W.self_act (W.φ.mem h) _ j).symm
    rw [push_cls, Φ.value_cls p, Φ.value_cls p, ← map_map, coe_map, mat_apply, Fintype.sum_eq_single j] <;> simp +contextual [W.agree])
  fun a P p u k => (W.opens p).mono <| by
    rintro _ q b rfl f h
    refine (Φ.value_cls q ..).trans (Subtype.ext (funext fun j => .trans ?_ (W.self_act h _ j).symm))
    rw [Φ.value_cls p, W.map_mul h, coe_map, mat_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (congrArg (E.act _ _ · _) (W.commute h (maps_val u i j))).trans
      (E.act_act (θ.mem (maps_val u i j)) (Graded.cast (W.ψ.mem h)) _).symm

end Whole
end Steps
end Arakelov.Theta
