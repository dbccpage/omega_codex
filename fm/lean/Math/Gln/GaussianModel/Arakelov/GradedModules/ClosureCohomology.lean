import Gln.GaussianModel.Arakelov.GradedModules.Sieves

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes
open QuaternionForms (Gauge)
open scoped ENNReal
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r c k m : ℕ} {x : 𝒜.Axes r} {d p h t : ℤ} {a b : G}
  {T U V N : 𝒜.Mod Λ} {P X : 𝒜.Mod ℤ}

attribute [local instance 10] AddCommGroup.toIntModule

theorem exists_deep (u : P.Regular x (x.above p)) (d : ℤ) :
    ∃ (K : 𝒜.Mod ℤ) (κ : P.Hom K), K.Regular x (x.above d) ∧ ∀ a ∈ x.above p, Injective (κ a) := by
  obtain ⟨n, pos, l⟩ : ∃ n : ℕ, 0 < n ∧ p ≤ d + n := ⟨(p - d).toNat + 1, by omega⟩
  exact ⟨(x.term n P 1).mod, Sub.lift _ (x.raise n P) fun _ z => (raise_mem z).1, regular_term u fun _ j => climb j n (by module),
    fun _ j _ _ e => injective_raise u pos (fun q _ => climb j q) (congrArg Subtype.val e)⟩

theorem short_quot (φ : T.Hom U) (i : Injective (φ a)) : Short φ φ.range.proj a := ⟨i, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩

theorem short_ker (φ : T.Hom U) (i : Surjective (φ a)) : Short φ.ker.incl φ a := ⟨Subtype.val_injective, (φ a).exact_subtype_ker_map, i⟩

theorem exists_fibre (q : T.Hom V) (g : U.Hom V) (t : T.Regular x (x.above p)) (u : U.Regular x (x.above p)) (v : V.Regular x (x.above p))
    (onto : ∀ b ∈ x.above p, Surjective (q b)) : ∃ (X : 𝒜.Mod Λ) (π : X.Hom T), X.Regular x (x.above p) ∧ ∀ b w, (∃ y, π b y = w) ↔ ∃ f, q b w = g b f := by
  obtain ⟨σ, s⟩ : ∃ σ : (T.prod U).Hom V, ∀ b y, σ b y = q b y.1 - g b y.2 := ⟨q.comp .fst - g.comp .snd, fun _ _ => rfl⟩
  refine ⟨σ.ker.mod, .comp .fst σ.ker.incl, .left (fun _ j V => short_ker σ <| (onto _ (climb j #V)).forall.2 fun w => ⟨(w, 0), by simp [s]⟩) (t.prod u) v, fun b w => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨y, e⟩, rfl⟩; exact ⟨y.2, sub_eq_zero.1 ((s b y).symm.trans e)⟩
  · rintro ⟨f, e⟩; exact ⟨⟨(w, f), (s b _).trans (sub_eq_zero.2 e)⟩, rfl⟩

theorem raise_forget (z : T a) : x.raise m T a z = x.raise m T.forget a z := rfl

namespace Zone
variable (Z : Zone x c d p h t)
include Z

theorem regular_free {q} (i : a ∈ x.window q (p - c)) : (𝒜.self.twist (-a)).Regular x (x.above p) :=
  Z.out.choose_spec.1.regular.twist fun b j => by
    convert x.cone.add_mem j i.2 using 0; rw [above, Set.mem_ofPred_eq]; congr! 1; module

theorem onto (ι : P.Hom X) (u : P.Regular x (x.above p)) (v : X.Regular x (x.above p)) (o : ∀ a ∈ x.above h, Surjective (ι a)) (l : p - d < m)
    (i : a ∈ x.above d) {z} (cy : z ∈ x.cycles m X 2 a) : ∃ y ∈ x.cycles m P 2 a, ∃ w ∈ x.term m X 1 a, x.chainMap m ι a y + x.diff m X a w = z := by
  obtain ⟨_, n, H, _⟩ := Z
  obtain ⟨K, κ, k, inj⟩ := exists_deep u d
  let ℓ := ι.prod κ
  have s {b} (j) := short_quot ℓ fun _ _ e => inj b j (congrArg Prod.snd e)
  have R := Regular.right (fun _ j V => s (climb j #V)) u (v.prod (k.mono fun _ j => climb j 0))
  have := H.quot (m := n) (h := h) (ℓ.range.proj.comp (.prod 0 (.id K))) k (R.mono fun _ j => climb j 0) fun b j => by
    rintro ⟨z, w⟩
    obtain ⟨z, rfl⟩ := o b j z
    exact ⟨w - κ b z, ((Submodule.Quotient.eq (ℓ.range b) (x := (ι b z, w)) (y := (0, w - κ b z))).2 ⟨z, Prod.ext (sub_zero _).symm (sub_sub_cancel ..).symm⟩).symm⟩
  have van := (Vanishes.congr (k := 1) (m := m) (x.toCycles n _) fun q o _ => have := Nat.le_mul_of_pos_left m o
    bijective_toCycles R (by unfold slack at *; omega) (climb i (q * m : ℕ) (by module))).2 (vanishes (a := a) this (by omega) fun q _ => climb i q)
  obtain ⟨y, cy, w, t, e⟩ := van.middle (fun q o => have := Nat.le_mul_of_pos_left m o; s (climb i (q * m : ℕ) (by module))) (chainMap_cycles (.prod (.id X) 0) cy)
  refine ⟨y, cy, _, chainMap_mem .fst t, ?_⟩
  rw [diff_chainMap]; exact congrArg (x.chainMap m .fst a) (add_eq_of_eq_sub e)

theorem injective_raise {q} (pos : 0 < m) (i : a ∈ x.window q (t - c - (r + 1) * m)) : Injective (x.raise m (T.cofree (x.above t)) a) := by
  refine (injective_iff_map_eq_zero _).2 fun z e => ((T.cofree _).act_one a z).symm.trans ?_
  refine eq_zero_of_raise (p := t - (r + 1) * m) (span (T.cofree _).forget z) (Z.out.choose_spec.1.regular.twist fun b j => ?_) pos (by omega)
    (fun b f => ((x.raise m _).comm ..).trans (by rw [e, map_zero])) ⟨1, cast 𝒜.one_mem⟩
  convert x.cone.add_mem j i.2 using 0; rw [above, Set.mem_ofPred_eq]; congr! 1; module

end Zone

namespace Sieve

def closure (s : ∀ ⦃P : 𝒜.Mod ℤ⦄, P.Hom V.forget → Prop) : Sieve x p h V := inter {C | ∀ P (ψ : Hom P _), s ψ → C.has ψ}

theorem has_closure {s} {ψ : P.Hom V.forget} (u : P.Regular x (x.above p)) : s ψ → (closure s : Sieve x p h V).has ψ := fun k => ⟨u, fun _ m => m _ _ k⟩

instance : Min (Sieve x p h V) := ⟨fun C D => inter {C, D}⟩

theorem has_inf {C D : Sieve x p h V} {ψ : P.Hom _} : (C ⊓ D).has ψ ↔ C.has ψ ∧ D.has ψ :=
  ⟨fun k => by simpa using k.2, fun k => ⟨C.regular k.1, by simpa⟩⟩

theorem closure_onto (Z : Zone x c d p h t) {s} (C : Sieve x p h (T.cofree (x.above t))) (e : C = closure s) (f : N.Hom _)
    (thru : ∀ P (ψ : Hom P _), s ψ → P.Regular x (x.above p) ∧ ∃ g, f.forget.comp g = ψ) (l : p - d < m) (i : a ∈ x.window d (h - c - (r + 1) * m))
    {v} (cy : v ∈ x.cycles m C.image.mod 2 a) :
    ∃ y ∈ x.cycles m N 2 a, ∃ w ∈ x.term m C.image.mod 1 a, x.chainMap m f a y = x.chainMap m C.image.incl a (v - x.diff m _ a w) := by
  let ι := x.chainMap m C.image.incl a
  let S := (x.cycles m N 2 a).map (x.chainMap m f a) ⊔ (x.term m C.image.mod 1 a).map (ι ∘ₗ x.diff m _ a)
  let D : Sieve x p h (T.cofree (x.above t)) :=
    { has {P} ψ := C.has ψ ∧ ∀ z ∈ x.cycles m P 2 a, x.chainMap m ψ a z ∈ S
      regular k := C.regular k.1
      zero u := ⟨C.zero u, fun _ _ => S.zero_mem⟩
      add k j := ⟨C.add k.1 j.1, fun z c => S.add_mem (k.2 z c) (j.2 z c)⟩
      smul t k e := ⟨C.smul t k.1 e, fun z c => by convert S.smul_mem t (k.2 z c) using 1; exact funext fun V => e _ (z V)⟩
      comp ι u k := ⟨C.comp ι u k.1, fun _ c => k.2 _ (chainMap_cycles ι c)⟩
      quot {_ _ θ} j u o k := ⟨C.quot j u o k.1, fun z c => by
        obtain ⟨y, c', w, t, rfl⟩ := Z.onto j (C.regular k.1) u o l i.1 c
        have has := C.quot j u o k.1
        rw [map_add]
        exact S.add_mem (k.2 y c') (Submodule.mem_sup_right ⟨_, chainMap_mem (C.toImage has) t, congrArg ι (diff_chainMap (C.toImage has) w)⟩)⟩ }
  have le : C ≤ D := e.le.trans <| inter_le fun P ψ k => by
    obtain ⟨u, g, rfl⟩ := thru P ψ k
    exact ⟨e.ge (has_closure u k), fun z c => Submodule.mem_sup_left ⟨_, chainMap_cycles g c, rfl⟩⟩
  obtain ⟨X, θ, has, z, c, q⟩ := C.lift_cycles Z (by have := Z.le; omega) i cy
  obtain ⟨_, ⟨y, c, rfl⟩, _, ⟨w, t, rfl⟩, k⟩ := Submodule.mem_sup.1 ((le has).2 z c)
  exact ⟨y, c, w, t, by rw [map_sub, ← q]; exact eq_sub_of_add_eq k⟩

theorem exists_pullback (Z : Zone x c d p h t) (pos : 0 < m) (i : a ∈ x.window d (p - c)) {W Y : 𝒜.Mod ℤ} (u : W.Regular x (x.above p))
    (v : Y.Regular x (x.above p)) (q : W.Hom Y) (onto : ∀ b, Surjective (q b)) {z} (k : z ∈ x.cycles m Y 1 a) : ∃ (X : 𝒜.Mod ℤ) (π : X.Hom W),
    X.Regular x (x.above p) ∧ ∀ b w, (∃ y, π b y = w) ↔ ∃ f ∈ 𝒜.deg (-a + b), x.raise m Y b (q b w) = (x.chains m Y).act a b f z := by
  obtain ⟨X, π, reg, s⟩ := exists_fibre ((x.toCycles m Y).comp q) ((x.cycles m Y 1).mod.span (a := a) ⟨z, k⟩) u (Z.regular_free i)
    ((Regular.congr _ fun _ j V => bijective_toCycles v pos (climb j #V)).1 v) fun b j => (bijective_toCycles v pos j).2.comp (onto b)
  exact ⟨X, π, reg, fun b w => (s b w).trans ⟨fun ⟨f, e⟩ => ⟨f.1, f.2, congrArg Subtype.val e⟩, fun ⟨f, h, e⟩ => ⟨⟨f, h⟩, Subtype.ext e⟩⟩⟩

theorem exists_hull (Z : Zone x c d p h t) (pos : 0 < m) (l : p + (r + 1) * m ≤ h) (i : a ∈ x.window d (p - c)) {W Y : 𝒜.Mod ℤ} (u : W.Regular x (x.above p))
    (v : Y.Regular x (x.above p)) (q : W.Hom Y) (onto : ∀ b, Surjective (q b)) (δ : Y.Hom (U.cofree (x.above t)).forget) (w)
    (cy : x.diff m Y a (x.chainMap m q a w) = 0) (kill : ∀ V, δ _ (q _ (w V)) = 0) :
    ∃ (X : 𝒜.Mod ℤ) (π : X.Hom W), X.Regular x (x.above p) ∧ (∀ b y, δ b (q b (π b y)) = 0) ∧ ∀ j, ∃ y, π _ y = w {j} := by
  obtain ⟨z, k, e⟩ : ∃ z ∈ x.cycles m Y 1 a, ∀ j, z {j} = q (x.jump m a {j}) (w {j}) := ⟨_, keep_cycles cy, fun j => ite_eq_left (card_singleton j)⟩
  replace kill : x.chainMap m δ a z = 0 := term_ext (chainMap_mem δ k.1) (zero_mem _) fun j => by rw [chainMap_apply, e]; exact kill _
  obtain ⟨X, π, reg, s⟩ := exists_pullback Z pos i u v q onto k
  refine ⟨X, π, reg, fun b y => ?_, fun j => (s (x.jump m a {j}) _).2 ⟨_, x.pow_mem j m (by simp only [jump, card_singleton]; module), by rw [← e, raise_cycle k]⟩⟩
  refine eq_zero_of_raise (a := b) (δ.comp (q.comp π)) reg pos (by have := Z.le; omega) (fun b y => ?_) y
  obtain ⟨f, -, e⟩ := (s b _).1 ⟨y, rfl⟩
  have := raise_map (x := x) (m := m) δ (q b (π b y))
  rw [e, (x.chainMap m δ).comm, kill, map_zero] at this
  exact (raise_forget _).trans this

theorem link (Z : Zone x c d p h t) (C : Sieve x p h (T.cofree (x.above t))) (D : Sieve x p h (U.cofree (x.above t))) (f : Hom _ _) (pos : 0 < m)
    (l : p + (r + 1) * m ≤ h) (i : a ∈ x.window d (p - c)) {g : x.chains m _ a} (gc : ∀ V, g V ∈ C.image _) (gd : ∀ V, f _ (g V) ∈ D.image _)
    (gb : ∀ V, x.diff m _ a g V ∈ (C ⊓ D.comap f).image _) (j) : g {j} ∈ (C ⊓ D.comap f).image _ := by
  have i' : a ∈ x.window d (h - c - (r + 1) * m) := widen i
  obtain ⟨P, ψ, y, has, e, cy⟩ := lift_cocycle _ Z pos i' gb (diff_diff g)
  rw [has_inf] at has
  obtain ⟨P₁, ψ₁, ι₁, g₁, h₁, e₁, f₁, d₁⟩ := C.lift Z pos i' has.1 cy gc e.symm
  obtain ⟨P₂, ψ₂, ι₂, g₂, h₂, e₂, f₂, d₂⟩ := D.lift Z pos i' has.2 cy (v := x.chainMap m f a g) gd (by rw [diff_chainMap, ← e]; rfl)
  obtain ⟨K, κ, k, inj⟩ := exists_deep (C.regular has.1) d
  obtain ⟨g₃, d₃⟩ : ∃ w, x.diff m K a w = x.chainMap m κ a y := Gauge.strict_eq_zero.1 (le_bot_iff.1 ((homology_jump (.strict ℤ) pos fun q _ =>
    (k.koszulDefect_eq_zero_of_regular _ (climb (p := d) i.1 q)).le).trans (by simp))) ((diff_chainMap ..).trans (by rw [cy, map_zero]))
  obtain ⟨W, ℓ, p₁, p₂, w, u, inj, rfl, rfl, rfl, rfl, dw⟩ : ∃ (W : 𝒜.Mod ℤ) (ℓ : P.Hom W) (p₁ : W.Hom P₁) (p₂ : W.Hom P₂) (w : _), W.Regular x (x.above p) ∧
      (∀ b ∈ x.above p, Injective (ℓ b)) ∧ p₁.comp ℓ = ι₁ ∧ p₂.comp ℓ = ι₂ ∧ x.chainMap m p₁ a w = g₁ ∧ x.chainMap m p₂ a w = g₂ ∧ x.diff m W a w = x.chainMap m ℓ a y :=
    let w : x.chains m ((P₁.prod P₂).prod K) a := fun V => ((g₁ V, g₂ V), g₃ V)
    ⟨_, (ι₁.prod ι₂).prod κ, .comp .fst .fst, .comp .snd .fst, w, ((C.regular h₁).prod (D.regular h₂)).prod (k.mono fun _ j => have := Z.le; climb j 0),
      fun b j _ _ e => inj b j (congrArg Prod.snd e), rfl, rfl, rfl, rfl, funext fun V => Prod.ext (Prod.ext
        (congrFun ((diff_chainMap (.comp .fst .fst) w).symm.trans d₁) V) (congrFun ((diff_chainMap (.comp .snd .fst) w).symm.trans d₂) V))
        (congrFun ((diff_chainMap .snd w).symm.trans d₃) V)⟩
  have v := Regular.right (fun _ j V => short_quot ℓ (inj _ (climb j #V))) (C.regular has.1) u
  obtain ⟨δ, s⟩ : ∃ δ : W.Hom (U.cofree (x.above t)).forget, ∀ b y, δ b y = 0 ↔ f b (ψ₁ b (p₁ b y)) = ψ₂ b (p₂ b y) :=
    ⟨f.forget.comp (ψ₁.comp p₁) - ψ₂.comp p₂, fun _ _ => sub_eq_zero⟩
  subst e₁ f₁
  obtain ⟨X, π, reg, zero, all⟩ := exists_hull Z pos l i u v ℓ.range.proj (fun _ => Submodule.mkQ_surjective _)
    (ℓ.range.desc δ (by rintro b _ ⟨z, rfl⟩; exact (s ..).2 (congrArg (·.app b z) e₂).symm)) w
    (by rw [diff_chainMap, dw]; exact funext fun _ => (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩) fun V => (s _ (w V)).2 (congrFun f₂ V).symm
  obtain ⟨y, e⟩ := all j
  exact ⟨X, ψ₁.comp (p₁.comp π), y, has_inf.2 ⟨C.comp _ reg h₁, D.congr (D.comp (p₂.comp π) reg h₂) fun b y => ((s b (π b y)).1 (zero b y)).symm⟩,
    congrArg (ψ₁ _ <| p₁ _ ·) e⟩

end Sieve

variable (x p h t T) in
abbrev whole : Sieve x p h (T.cofree (x.above t)) := .within x p h (T.toCofree _).range

theorem has_span (Z : Zone x c d p h t) {q} (i : a ∈ x.window q (p - c)) (z : T a) : (whole x p h t T).has ((T.toCofree _).forget.comp (T.forget.span z)) :=
  ⟨Z.regular_free i, fun _ _ _ => ⟨_, rfl⟩⟩

variable (μ : Gauge Λ) {ε : ℝ≥0∞}

theorem ker_toCofree_le (i : a ∈ x.above (t - m)) : (T.toCofree (x.above t) a).ker ≤ (x.raise m T a).ker := fun z e =>
  term_ext (raise_mem z).1 (zero_mem _) fun j => (raise_single ..).trans (DFunLike.congr_fun (congrFun e ⟨_, climb i m⟩) ⟨_, x.pow_mem j m⟩)

theorem top_le_homology (I : T.Sub) (top : I (a + r • m • x.unit) = ⊤) (e : a + (r + 1) • m • x.unit = b) :
    μ ⊤ (I b) ≤ μ (x.diff m T a).ker (x.diff m T a).range := by
  obtain rfl : b = x.jump m a univ := by simp [← e]
  refine μ.le_of_map (.single Λ (T <| x.jump m a ·) univ) (fun z _ => eq_zero_of_mem (diff_mem (k := r + 1) fun V n =>
    Pi.single_eq_of_ne (by rintro rfl; simp at n) _).1 (by simp)) fun z _ ⟨y, k⟩ => ?_
  rw [← (congrFun k univ).trans (Pi.single_eq_same ..), diff_apply]
  exact sum_mem fun j _ => zsmul_mem (I.mem _ _ ((show I (x.jump m a (univ.erase j)) = ⊤ by rwa [jump, show #_ = r by simp]).ge trivial)) _

end Arakelov.Layers.Inner
