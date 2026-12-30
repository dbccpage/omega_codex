import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.Main
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.RingActions
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.Logic.Small.Set

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Bound.Flat
open CategoryTheory Limits RamanujanBound Filter Hall
open scoped ModuleCat.Algebra

variable {Λ : Type} [Ring Λ] {V V' : Values} {D E : Type*} [Category D] [Abelian D] [Category E] [Abelian E]

variable (Λ D) in
structure Act where
  X : D
  ρ : Λ →+* End X

namespace Act

abbrev map (A : Act Λ D) (F : D ⥤ E) [F.Additive] : Act Λ E := ⟨_, mapAction A.ρ F⟩

def Short (A B Q : Act Λ D) : Prop := ∃ (f : A.X ⟶ B.X) (g : B.X ⟶ Q.X) (w : _), (ShortComplex.mk f g w).ShortExact ∧
  (∀ a, act A.ρ a ≫ f = f ≫ act B.ρ a) ∧ ∀ a, act B.ρ a ≫ g = g ≫ act Q.ρ a

theorem Short.map {A B Q : Act Λ D} (h : A.Short B Q) (F : D ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (A.map F).Short (B.map F) (Q.map F) :=
  let ⟨f, g, _, e, p, q⟩ := h
  ⟨F.map f, F.map g, _, e.map_of_exact F, fun a => by simp only [act_mapAction, ← F.map_comp, p],
    fun a => by simp only [act_mapAction, ← F.map_comp, q]⟩

theorem Short.iso {A B Q Q' : Act Λ D} (h : A.Short B Q) (τ : Q.X ⟶ Q'.X) [IsIso τ] (c : ∀ a, act Q.ρ a ≫ τ = τ ≫ act Q'.ρ a) : A.Short B Q' :=
  let ⟨f, g, w, e, p, q⟩ := h
  ⟨f, g ≫ τ, by simp [reassoc_of% w], ShortComplex.shortExact_of_iso (S₁ := .mk f g w) (ShortComplex.isoMk (.refl A.X) (.refl B.X) (asIso τ)) e, p,
    by simp [reassoc_of% q, c]⟩

theorem exists_copies.{u, v} {D : Type u} [Category.{v} D] [Abelian D] [SemiLength D] [Linear ℚ D] {I J : Type} {X : I → D}
    (φ : J → Σ i j, X i ⟶ X j) :
    ∃ (C : LenCat ℚ) (Y : I → C) (R : ∀ {i j}, (X i ⟶ X j) → (Y i ⟶ Y j) → Prop), (∀ x, ∃ u, R (φ x).2.2 u) ∧ (∀ i, R (𝟙 (X i)) (𝟙 _)) ∧
      (∀ {i j k} {f : X i ⟶ X j} {g : X j ⟶ X k} {u v}, R f u → R g v → R (f ≫ g) (u ≫ v)) ∧
      (∀ {i j} {f g : X i ⟶ X j} {u v}, R f u → R g v → R (f - g) (u - v)) ∧ ∀ {i j} {f : X i ⟶ X j} {u}, R f u → rank u = rank f := by
  let s (i j) := {f : X i ⟶ X j // ⟨i, j, f⟩ ∈ Set.range φ}
  have small (i j) : Small.{0} (s i j) := small_of_injective (f := fun f => (⟨_, f.2⟩ : Set.range φ)) fun _ _ h => Subtype.ext (by simpa using h)
  let _ : Quiver.{0} I := ⟨fun i j => Shrink.{0} (s i j)⟩
  let P := ULiftHom.{v} (ULift.{u} (Paths I))
  let _ : Category (ULift.{u} (Paths I)) := uliftCategory _
  let F := Free.lift (C := P) ℚ (ULiftHom.down ⋙ ULift.downFunctor ⋙ Paths.lift (V := I) (C := D) ⟨X, fun f => ((equivShrink (s _ _)).symm f).1⟩)
  have : Small.{0} (Free ℚ P) := small_of_injective (α := ULift.{u} I) ULift.down_injective
  have : LocallySmall.{0} (Free ℚ P) := ⟨fun (a b : P) => small_of_injective (α := (a ⟶ b) →₀ ℚ) (f := fun f p => f ⟨p⟩)
    fun _ _ h => Finsupp.ext fun p => congrFun h p.down⟩
  obtain ⟨C, G, _, _, same⟩ := exists_shrink ℚ F
  let o (i : I) : Free ℚ P := ULift.up i
  refine ⟨C, fun i => G.obj (o i), fun {i j} f u => ∃ p : o i ⟶ o j, F.map p = f ∧ G.map p = u, fun x => ?_,
    fun i => ⟨_, F.map_id (o i), G.map_id _⟩, ?_, ?_, ?_⟩
  · refine ⟨_, Finsupp.single ⟨Quiver.Hom.toPath (V := I) (equivShrink (s _ _) ⟨(φ x).2.2, x, rfl⟩)⟩ 1, ?_, rfl⟩
    rw [Free.lift_map_single, one_smul]
    exact (Category.id_comp _).trans (congrArg Subtype.val (Equiv.symm_apply_apply ..))
  · rintro i j k _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩; exact ⟨_, F.map_comp p q, G.map_comp p q⟩
  · rintro i j _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩; exact ⟨_, F.map_sub, G.map_sub⟩
  · rintro i j _ _ ⟨p, rfl, rfl⟩; exact same p

theorem exists_modules_rank_act_and_short [SemiLength D] [Linear ℚ D] {I : Type} (A : I → Act Λ D) : ∃ (V : Values) (W : I → Mod Λ V),
    (∀ i a, (W i).dim ((W i).im a) = rank (act (A i).ρ a)) ∧ (∀ i a, rank (act (A i).ρ a) = 0 → (W i).act a = 0) ∧
      ∀ i j k, (A i).Short (A j) (A k) → (W i).Short (W j) (W k) := by
  choose f g w e p q using fun x : {x : I × I × I // (A x.1).Short (A x.2.1) (A x.2.2)} => x.2
  obtain ⟨C, Y, R, all, one, comp, sub, rk⟩ := exists_copies (X := fun i => (A i).X)
    (Sum.elim (fun x : I × Λ => ⟨_, _, act (A x.1).ρ x.2⟩) (Sum.elim (fun x => ⟨_, _, f x⟩) fun x => ⟨_, _, g x⟩))
  have eq {i j} {f g : (A i).X ⟶ (A j).X} {u v} (a : R f u) (b : R g v) (h : f = g) : u = v :=
    sub_eq_zero.1 (rank_eq_zero_iff.1 (by simpa [h] using rk (sub a b)))
  choose o ho using show ∀ i a, ∃ u : Y i ⟶ Y i, R (act (A i).ρ a) u from fun i a => all (.inl (i, a))
  let E := C.enlarge
  let σ (i) : Λ →+* End (Y i) := .mk' ⟨⟨o i, eq (ho ..) (one i) (act_one _)⟩, fun a b => eq (ho ..) (comp (ho i b) (ho i a)) (act_comp ..).symm⟩
    fun a b => sub_eq_iff_eq_add.1 (eq (sub (ho i (a + b)) (ho i b)) (ho i a) (by simp))
  refine ⟨⟨E.R⟩, fun i => ⟨E.F.obj (Y i), (E.elen_obj _).trans_ne ENNReal.ofReal_ne_top,
    (ModuleCat.endRingEquiv _).toRingHom.comp (mapAction (σ i) E.F)⟩, fun i a => ?_, fun i a z => ?_, fun i j k h => ?_⟩
  · change (erank (E.F.map (o i a))).toReal = _
    rw [E.erank_map, ENNReal.toReal_ofReal (rank_nonneg _), rk (ho i a)]
  · change (E.F.map (o i a)).hom = 0
    rw [rank_eq_zero_iff.1 ((rk (ho i a)).trans z), E.F.map_zero]; rfl
  obtain ⟨u : Y i ⟶ Y j, hu : R (f ⟨(i, j, k), h⟩) u⟩ := all (.inr (.inl ⟨(i, j, k), h⟩))
  obtain ⟨v : Y j ⟶ Y k, hv : R (g ⟨(i, j, k), h⟩) v⟩ := all (.inr (.inr ⟨(i, j, k), h⟩))
  replace e := e ⟨(i, j, k), h⟩
  have : Mono (f ⟨(i, j, k), h⟩) := e.mono_f
  have : Epi (g ⟨(i, j, k), h⟩) := e.epi_g
  have len (i) : RamanujanBound.len (Y i) = RamanujanBound.len (A i).X := by simpa using rk (one i)
  have t : (ShortComplex.mk u v (rank_eq_zero_iff.1 (by simpa [w] using rk (comp hu hv)))).ShortExact := .mk'
    (by simpa only [exact_iff_len, rk hu, rk hv, len] using len_of_exact e.exact) (by simpa only [mono_iff_rank, rk hu, len] using rank_of_mono (f ⟨(i, j, k), h⟩))
    (by simpa only [epi_iff_rank, rk hv, len] using rank_of_epi (g ⟨(i, j, k), h⟩))
  replace t := t.map_of_exact E.F
  have comm {i j} {f : (A i).X ⟶ (A j).X} {u} (r : R f u) {a} (h : act (A i).ρ a ≫ f = f ≫ act (A j).ρ a) :
      E.F.map (o i a) ≫ E.F.map u = E.F.map u ≫ E.F.map (o j a) := by
    rw [← Functor.map_comp, ← Functor.map_comp, eq (comp (ho i a) r) (comp r (ho j a)) h]
  exact ⟨_, _, t.moduleCat_injective_f, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 t.exact, t.moduleCat_surjective_g,
    fun a x => congr($(comm hu (p _ a)) x), fun a x => congr($(comm hv (q _ a)) x)⟩

end Act

namespace Mod
variable {W B : Mod Λ V} {K X Q : Mod Λ V'}

def toAct (W : Mod Λ V) : Act Λ (BigLength.finite V.R).FullSubcategory where
  X := ⟨.of _ W.M, W.finite.lt_top⟩
  ρ := { toFun a := ObjectProperty.homMk (ModuleCat.ofHom (W.act a)), map_one' := by rw [map_one]; rfl, map_mul' _ _ := by rw [map_mul]; rfl
         map_zero' := by rw [map_zero]; rfl, map_add' _ _ := by rw [map_add]; rfl }

theorem rank_toAct (a) : rank (Hall.act W.toAct.ρ a) = W.dim (W.im a) := BigLength.rank_eq _

theorem Short.toAct (h : K.Short X Q) : K.toAct.Short X.toAct Q.toAct := by
  obtain ⟨f, g, i, e, s, p, q⟩ := h
  refine ⟨ObjectProperty.homMk (ModuleCat.ofHom f), ObjectProperty.homMk (ModuleCat.ofHom g), ?_,
    ShortExact.reflects_shortExact_of_faithful (BigLength.finite V'.R).ι (ModuleCat.shortComplex_shortExact _ e i s), fun a => ?_, fun a => ?_⟩ <;> ext x
  exacts [e.apply_apply_eq_zero x, p a x, q a x]

structure Like (X : Mod Λ V') (W : Mod Λ V) : Prop where
  corank : X.corank = W.corank
  zero (a : Λ) : W.act a = 0 → X.act a = 0

theorem dim_congr (e : X.corank = W.corank) (a) : X.dim (X.im a) = W.dim (W.im a) := by
  have l : X.len = W.len := by simpa using congrFun e 0
  simpa [corank, l] using congrFun e a

theorem exists_top_eq (s : HasSpectators Λ) (t g : Λ) : ∃ z, ∀ {V} (W : Mod Λ V), W.top t g = W.dim (W.im 1) - 2 * W.dim (W.im z) := by
  obtain ⟨e, mul, sum, comm⟩ := s (Fin 2) ![t, g]
  have ct (k l) : Commute (e k l) t := (comm k l 0).symm
  have cg (k l) : Commute (e k l) g := (comm k l 1).symm
  have key {V} (W : Mod Λ V) : W.top t g = W.dim (W.im 1) - 2 * W.dim (W.im (t * e 0 0 + g * e 0 1)) := by
    let S := W.im t ⊔ W.im g
    let N (i : Fin 2) := S.map (W.act (e i i))
    have act (i j k l x) : W.act (e i j) (W.act (e k l) x) = if j = k then W.act (e i l) x else 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul]; split <;> simp
    have st (i j) : S.map (W.act (e i j)) ≤ S := (Submodule.map_sup ..).trans_le (sup_le_sup (map_im_le (ct i j)) (map_im_le (cg i j)))
    have le (i j) : W.dim (N i) ≤ W.dim (N j) := (W.dim_mono (K' := (N j).map (W.act (e i j))) (by
      rintro _ ⟨x, m, rfl⟩; exact ⟨_, ⟨_, st j i ⟨x, m, rfl⟩, rfl⟩, by simp [act]⟩)).trans ((dim_map ..).trans_le (sub_le_self _ (W.dim_nonneg _)))
    have p : N 0 ⊔ N 1 = S := (sup_le (st ..) (st ..)).antisymm fun x m =>
      Submodule.mem_sup.2 ⟨_, ⟨x, m, rfl⟩, _, ⟨x, m, rfl⟩, by simpa using congr(W.act $sum x)⟩
    have q : N 0 ⊓ N 1 = ⊥ := eq_bot_iff.2 (by rintro _ ⟨⟨x, -, rfl⟩, z, -, h⟩; simpa [act] using congrArg (W.act (e 0 0)) h.symm)
    have r : W.im (t * e 0 0 + g * e 0 1) = N 0 := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨_, Submodule.add_mem_sup ⟨x, rfl⟩ ⟨W.act (e 0 1) x, rfl⟩, by simp [act_comm (ct _ _), act_comm (cg _ _), act]⟩
      · simp only [N, S, Submodule.map_sup, ← W.im_mul]
        exact sup_le (W.im_le ⟨e 0 0, by simp [add_mul, mul_assoc, mul, (ct _ _).eq]⟩) (W.im_le ⟨e 1 0, by simp [add_mul, mul_assoc, mul, (cg _ _).eq]⟩)
    have := W.dim_sup (N 0) (N 1)
    rw [p, q, dim_bot] at this
    rw [r, im_one, dim_top, top]; linarith [le 0 1, le 1 0]
  exact ⟨_, key⟩

theorem top_congr (s : HasSpectators Λ) (same : X.corank = W.corank) : X.top = W.top := funext₂ fun t g => by
  obtain ⟨_, key⟩ := exists_top_eq s t g
  simp only [key, dim_congr same]

theorem Subquotient.exists_glued [Algebra ℚ Λ] (h : W.Subquotient B) (s : HasSpectators Λ) (same : X.corank = W.corank) (k : K.Short X Q) :
    ∃ (U : Values) (B' K' X' Q' : Mod Λ U), B'.Like B ∧ K'.Like K ∧ X'.Like X ∧ Q'.Like Q ∧ X'.Subquotient B' ∧ K'.Short X' Q' := by
  have lin {V} (W : Mod Λ V) (q : ℚ) : Hall.act W.toAct.ρ (algebraMap ℚ Λ q) = q • 𝟙 _ := by
    rw [Algebra.algebraMap_eq_smul_one, map_rat_smul, act_one]
  obtain ⟨g, τ, gen⟩ := exists_genericMap W.toAct.ρ X.toAct.ρ ℚ (lin W) (lin X)
  have := gen.isIso_of_spectators s fun a => by rw [rank_toAct, rank_toAct, dim_congr same]
  obtain ⟨L, M, N, p, q⟩ := h
  let J := g.J.toFunctor
  let J' := g.J'.toFunctor
  obtain ⟨U, Y, rk, zero, short⟩ := Act.exists_modules_rank_act_and_short ![B.toAct.map J, K.toAct.map J', X.toAct.map J', Q.toAct.map J', L.toAct.map J, M.toAct.map J, N.toAct.map J]
  have like {V} {W : Mod Λ V} {Y : Mod Λ U} (F : LenFunctor ℚ _ g.D 1) (rk : ∀ a, Y.dim (Y.im a) = rank (F.map (Hall.act W.toAct.ρ a)))
      (zero : ∀ a, rank (F.map (Hall.act W.toAct.ρ a)) = 0 → Y.act a = 0) : Y.Like W := by
    simp only [rank_map F.toFunctor, one_mul, rank_toAct] at rk zero
    exact ⟨funext fun a => congrArg₂ (· - ·) (by simpa only [im_one, dim_top] using rk 1) (rk a), fun a z => zero a (by simp [im, z])⟩
  exact ⟨U, Y 0, Y 1, Y 2, Y 3, like g.J (rk 0) (zero 0), like g.J' (rk 1) (zero 1), like g.J' (rk 2) (zero 2), like g.J' (rk 3) (zero 3),
    ⟨_, _, _, short 5 0 6 (p.toAct.map J), short 4 5 2 ((q.toAct.map J).iso (Q' := X.toAct.map J') τ gen.comm)⟩, short 1 2 3 (k.toAct.map J')⟩

theorem Tiles.congr {U j} {Y : Mod Λ U} (h : W.Tiles j Y) (e : X.top = W.top) : X.Tiles j Y := by
  induction h with
  | one k => exact .one (k.trans e.symm)
  | ext s _ _ a c => exact .ext s a c

end Mod

namespace Band
variable {I : Type} {𝔹 : Band Λ} {μ : ∀ ⦃V⦄, Mod Λ V → ℝ} {ε C D θ : ℝ} {V : I → Values} {m : ℕ → Λ → ℝ} {l : Filter I} {b : I → ℕ} {B : ∀ i, Mod Λ (V i)}
  {w : I → ℕ → Λ → ℝ}

theorem IsBoxes.congr (S : 𝔹.IsBoxes m D θ l b B w) (s : HasSpectators Λ) {U : I → Values} {P : ∀ i, Mod Λ (U i)} (h : ∀ i, (P i).Like (B i)) :
    𝔹.IsBoxes m D θ l b P w := by
  have top (i) := Mod.top_congr s (h i).corank
  refine ⟨S.pos, S.nonneg, S.box.mono fun i k => ⟨k.depth.of_zero (h i).zero, ?_, closure_mono ?_ k.tiles, k.generic⟩, S.deep, ?_, S.thick⟩
  · simpa only [defect, ← Mod.corank_zero, (h i).corank] using k.flat
  · rintro v ⟨_, _, _, d, t, e⟩; exact ⟨_, _, _, d, t.congr (top i), e⟩
  · simpa only [top] using S.generic

theorem IsBoxes.additive_of_ranks [Algebra ℚ Λ] {η} (S : 𝔹.IsBoxes m D θ l b B w) (r : 𝔹.IsFirm) (ref : 𝔹.IsWeight m) (h : IsGauge 𝔹.Z C μ)
    (C0 : 0 ≤ C) (η0 : 0 < η) (steady : 𝔹.Steady η μ) (s : HasSpectators Λ) : ∀ᶠ i in l, ∀ ⦃W : Mod Λ (V i)⦄, W.Subquotient (B i) →
      ∀ ⦃U⦄ ⦃K X Q : Mod Λ U⦄, X.Lies 𝔹.Z → X.corank = W.corank → K.Short X Q → μ K + μ Q ≤ μ X + 3 * (14 * η * (D + θ) + θ * C) := by
  have key (ε : ℝ) (i) : ∃ (U : Values) (P : Mod Λ U), P.Like (B i) ∧ ((∀ ⦃K X Q : Mod Λ U⦄, X.Subquotient P → K.Short X Q → μ K + μ Q ≤ μ X + ε) →
      ∀ ⦃W : Mod Λ (V i)⦄, W.Subquotient (B i) → ∀ ⦃U⦄ ⦃K X Q : Mod Λ U⦄, X.Lies 𝔹.Z → X.corank = W.corank → K.Short X Q → μ K + μ Q ≤ μ X + ε) := by
    by_contra! bad
    obtain ⟨-, W, sub, U, K, X, Q, lies, same, k, lt⟩ := bad _ (B i) ⟨rfl, fun _ => id⟩
    obtain ⟨_, P, K', X', Q', p, a, x, q, sub, k'⟩ := sub.exists_glued s same k
    have e {U V} {X : Mod Λ U} {W : Mod Λ V} (k : X.Like W) (l : W.Lies 𝔹.Z) := h.congr (l.of_zero k.zero) l (congrFun k.corank)
    linarith [(bad _ P p).1 sub k', e x lies, e a (lies.of_zero fun _ z => (k.zero z).1), e q (lies.of_zero fun _ z => (k.zero z).2)]
  choose U P like k using key (3 * (14 * η * (D + θ) + θ * C))
  exact ((S.congr s like).additive r ref h C0 η0 steady).mono k

end Band
end FormsAsCovers.Bound.Flat
