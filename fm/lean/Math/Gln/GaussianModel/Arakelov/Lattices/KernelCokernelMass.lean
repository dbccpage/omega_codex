import Gln.GaussianModel.Arakelov.Lattices.RanksAndHeights

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent GaussianCohomology Function Submodule
open scoped ENNReal
variable [Ground] {J J' : Type} {U U' U'' X : Submodule Tame (J →₀ Tame)} {V V' Y : Submodule Tame (J' →₀ Tame)}
  {f : (J →₀ Tame) →ₗ[Tame] J' →₀ Tame} {D D' : L.Div} {x y : Tame} {b ε : ℝ}

theorem within_const (c : R) : (Tame.ofConst c).Within 0 := Lin.Map.mor_zero_iff.2 (neutral_const c)
theorem _root_.Arakelov.Tame.Within.mono (h : x.Within D) (l : D ≤ D') : x.Within D' := Lin.Map.Mor.mono h (fun _ => le_rfl) fun _ => l
theorem _root_.Arakelov.Tame.Within.add (h : x.Within D) (k : y.Within D) : (x + y).Within D := Lin.Map.Mor.add h k
theorem _root_.Arakelov.Tame.Within.neg (h : x.Within D) : (-x).Within D := Lin.Map.Mor.neg h
@[simp] theorem within_zero : (0 : Tame).Within D := Lin.Map.Mor.zero
@[simp] theorem within_one : (1 : Tame).Within 0 := by simpa using within_const 1

theorem _root_.Arakelov.Tame.Within.mul (h : x.Within D) (k : y.Within D') : (x * y).Within (D + D') :=
  ((Lin.Map.Mor.add_const k D).mono (by simp) (by simp [add_comm])).comp h

theorem _root_.Arakelov.Tame.Within.smul (h : x.Within D) (g : Equiv.Perm Site) : (g • x).Within D := by
  simpa [Tame.Within, Lin.Map.mor_iff, graph_smul, deg, ht_perm g x.bundle_hasMap_toMap, vol_perm, -Hom.map_graph] using h

structure Poles (D : L.Div) (f : (J →₀ Tame) →ₗ[Tame] J' →₀ Tame) : Prop where
  nonneg : 0 ≤ D
  within (j j') : (f (.single j 1) j').Within D

theorem Poles.id : Poles (J := J) 0 .id := ⟨le_rfl, fun j j' => by by_cases h : j = j' <;> simp [h]⟩

theorem Poles.fibre (p : Poles D f) (h : X.FG) (k : Y.FG) : hgt (X ⊓ Y.comap f) + hgt (X.map f ⊔ Y) ≤ hgt X + hgt Y + ddeg D * rank.real (X.map f) Y := by
  classical
  obtain ⟨s, A, a, rfl⟩ := (eventually_block h).exists
  obtain ⟨t, ⟨B, b, rfl⟩, C, -, c⟩ := ((eventually_block k).and (eventually_block (fg_range (f ∘ₗ emb (Lattice.within s))))).exists
  obtain ⟨g, e⟩ : ∃ g, f ∘ₗ emb (Lattice.within s) = emb (Lattice.within t) ∘ₗ g := ⟨coords (Lattice.within t) ∘ₗ f ∘ₗ emb _, LinearMap.ext fun u => by
    obtain ⟨v, -, e⟩ := c.ge ⟨u, rfl⟩
    rw [LinearMap.comp_apply (emb _), LinearMap.comp_apply (coords _), ← e, coords_emb v]⟩
  have m : (mapOf g).Mor 0 fun _ => D := .of_entries (a := fun j i => toMap (g (Pi.single i 1) j).val) (fun j i => by
    have := congr($e (Pi.single i 1) (Lattice.within t j))
    rw [LinearMap.comp_apply (emb _), emb_apply] at this
    rw [← this]; simpa [emb, Tame.Within] using! p.within i j) (mapOf_apply g)
  have im : (block (Lattice.within s) A).map f = block (Lattice.within t) ((mapOf g).image A) := by simp only [block, vectors_image g a, ← map_comp, e]
  have pre : block (Lattice.within s) A ⊓ (block (Lattice.within t) B).comap f = block (Lattice.within s) (A ⊓ (mapOf g).preimage B) := by
    rw [block, map_inf_eq_map_inf_comap, ← comap_comp, e, comap_comp, block, comap_map_eq_of_injective coords_emb.injective]; simp [block]
  have i := m.bundle_image a
  have := m.fibre a b
  rw [pre, im, block_sup i b, height_block a, height_block b, height_block (Bdl.sup i b), height_block (Bdl.inf a (m.bundle_preimage₂ b)), QuaternionForms.Gauge.real, rank_block i b,
    ENNReal.toReal_ofReal (exc_nonneg ..), exc]
  simp only [deg_zero, deg_const] at this; linarith

@[simps] def twisted (b : ℝ) (p : 0 ≤ b) : Height (Submodule Tame (J →₀ Tame)) where
  __ := height
  toFun X := hgt X + b * rank.real X ⊥
  nonneg _ := add_nonneg (height_submodule_nonneg _) (mul_nonneg p (by simp))
  submodular h k := by rw [rank_real_inf h, rank_real_sup h k]; have := height.submodular h k; simp only [height_toFun] at this; linarith

theorem exists_kernel {M : Type} [AddCommGroup M] [Module Tame M] {X : Submodule Tame M} (h : X.FG) (U) {ε : ℝ≥0∞} (p : ε ≠ 0) :
    ∃ Z ≤ X ⊓ U, Z.FG ∧ rank X Z ≤ rank X U + ε := by
  obtain ⟨Z, l, z, e⟩ := rank.exists_fg_near (rank.ne_top_of_le (rank_ne_top h ⊥) (inf_le_left (b := U)) le_rfl) p
  exact ⟨Z, l, z, by grw [rank.triangle X (X ⊓ U), ← e]; simp⟩

theorem le_of_twists (p : 0 ≤ b) {s t : ℝ≥0∞} (h : ∀ c, height.IsTwist (twisted b p) U' U c → s ≤ t + .ofReal c) : s ≤ t + .ofReal b * rank U U' := by
  refine ENNReal.le_of_forall_pos_le_add fun ε e fin => ?_
  obtain ⟨δ, d, l⟩ := ENNReal.exists_pos_mul_lt (ENNReal.ofReal_ne_top (r := b)) (b := ε) (by simpa using e.ne')
  replace fin : ENNReal.ofReal b * rank U U' + ε ≠ ∞ := by simpa using (ENNReal.add_lt_top.1 fin).2.ne
  rw [add_assoc, ← ENNReal.ofReal_toReal fin]
  refine h _ ⟨rfl, fun _ y l => by simpa using mul_le_mul_of_nonneg_left (rank.real_mono l le_rfl (rank_ne_top y ⊥)) p, fun {Y} y => ?_⟩
  obtain ⟨Z, k, z, m⟩ := exists_kernel y.1 U' d.ne'
  have : (ENNReal.ofReal b * rank Y Z).toReal ≤ _ := ENNReal.toReal_mono fin (by grw [m, ← l, y.2, mul_add, mul_comm δ])
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal p, ← QuaternionForms.Gauge.real, rank_real_sub y.1 (k.trans inf_le_left)] at this
  exact ⟨Z, ⟨z, k.trans inf_le_right⟩, k.trans inf_le_left, by simp only [twisted_toFun, height_toFun]; linarith⟩

theorem Poles.isMap (p : Poles D f) : (twisted _ (divisor_degree_nonneg p.1)).IsMap height (map f) (comap f) :=
  ⟨gc_map_comap f, FG.map f, fg_inf_comap f, fun h k => by
    have := p.fibre h k
    simp only [twisted_toFun, height_toFun, rank_real_inf h, rank.real_map_left] at this ⊢; linarith⟩

theorem Poles.h0_le (p : Poles D f) : height.h0 (U ⊓ V'.comap f) U ≤ height.h0 V' (U.map f ⊔ V') + .ofReal (ddeg D) * rank (U.map f) V' := by
  rw [rank.map_left, ← rank.self_inf]
  exact le_of_twists _ fun c t => (t.h0_le inf_le_left).trans (add_le_add_left (p.isMap.h0_le inf_le_left (map_le_iff_le_comap.2 inf_le_right) le_rfl le_rfl) _)

theorem exists_fg_of_le_map {M N : Type} [AddCommGroup M] [Module Tame M] [AddCommGroup N] [Module Tame N] {f : M →ₗ[Tame] N} {U : Submodule Tame M} {V Y}
    (h : Y.FG) (l : Y ≤ U.map f ⊔ V) : ∃ X ≤ U, ∃ Z ≤ V, X.FG ∧ Z.FG ∧ Y ≤ X.map f ⊔ Z := by
  induction Y, h using fg_induction with
  | singleton x =>
    obtain ⟨_, ⟨u, a, rfl⟩, v, b, rfl⟩ := mem_sup.1 (l (mem_span_singleton_self x))
    exact ⟨Tame ∙ u, by simpa, Tame ∙ v, by simpa, fg_span_singleton _, fg_span_singleton _,
      (span_singleton_le_iff_mem ..).2 (add_mem_sup (mem_map_of_mem (mem_span_singleton_self u)) (mem_span_singleton_self v))⟩
  | sup _ _ _ _ p q =>
    obtain ⟨X, a, Z, b, c, d, e⟩ := p (le_sup_left.trans l)
    obtain ⟨X', a', Z', b', c', d', e'⟩ := q (le_sup_right.trans l)
    exact ⟨_, sup_le a a', _, sup_le b b', c.sup c', d.sup d', by grw [e, e', Submodule.map_sup, sup_sup_sup_comm]⟩

theorem Poles.h1_le (p : Poles D f) : height.h1 V' (U.map f ⊔ V') ≤ height.h1 (U ⊓ V'.comap f) U + .ofReal (ddeg D) * rank (U.map f) V' := by
  rw [rank.map_left, ← rank.self_inf]
  refine le_of_twists _ fun c t => le_trans (p.isMap.h1_le inf_le_left le_sup_right (map_le_iff_le_comap.2 inf_le_right) le_sup_left fun B b => ?_) (t.h1_le inf_le_left)
  obtain ⟨X, a, Z, b, c, d, e⟩ := exists_fg_of_le_map b.1 b.2
  exact ⟨X, Z, ⟨c, a⟩, ⟨d, b⟩, e⟩

theorem mass_ne_top (h' : U'.FG) (h : U.FG) (l : U' ≤ U) : mass U' U ≠ ∞ := Height.mass_ne_top h' h l

theorem mass_self : mass U U = 0 := Height.mass_self

theorem mass_le_add (l' : U'' ≤ U') (l : U' ≤ U) : mass U'' U ≤ mass U'' U' + mass U' U := Height.mass_le_add l' l
theorem mass_sub_le (l' : U'' ≤ U') (l : U' ≤ U) : mass U'' U' ≤ mass U'' U + mass U' U := Height.mass_sub_le l' l
theorem mass_quot_le (l' : U'' ≤ U') (l : U' ≤ U) : mass U' U ≤ mass U'' U + mass U'' U' := Height.mass_quot_le l' l

section
variable (p : Poles D f) (u : U' ≤ U) (v : V' ≤ V) (h' : U' ≤ V'.comap f) (h : U ≤ V.comap f)
include p u v h' h
open Arakelov.Height

theorem mass_ker : mass U' (U ⊓ V'.comap f) ≤ mass U' U + mass V' V + .ofReal (ddeg D) * rank (U.map f) V' := by
  simp only [Lattice.mass, Height.mass]
  grw [Height.h0_sub_le (le_inf u h') inf_le_left, h1_sub_le (le_inf u h') inf_le_left, p.h0_le, Height.h0_sub_le le_sup_right (sup_le (map_le_iff_le_comap.2 h) v)]
  exact le_iff_exists_add.2 ⟨height.h1 V' V, by ring⟩

theorem mass_coimage : mass (U ⊓ V'.comap f) U ≤ mass U' U + mass V' V + .ofReal (ddeg D) * rank (U.map f) V' := by
  simp only [Lattice.mass, Height.mass]
  grw [Height.h1_quot_le (le_inf u h') inf_le_left, p.h0_le, Height.h0_sub_le le_sup_right (sup_le (map_le_iff_le_comap.2 h) v)]
  exact le_iff_exists_add.2 ⟨height.h0 U' U + height.h1 V' V, by ring⟩

theorem mass_image : mass V' (U.map f ⊔ V') ≤ mass U' U + mass V' V + .ofReal (ddeg D) * rank (U.map f) V' := by
  simp only [Lattice.mass, Height.mass]
  grw [p.h1_le, Height.h1_quot_le (le_inf u h') inf_le_left, Height.h0_sub_le le_sup_right (sup_le (map_le_iff_le_comap.2 h) v)]
  exact le_iff_exists_add.2 ⟨height.h0 U' U + height.h1 V' V, by ring⟩

theorem mass_coker : mass (U.map f ⊔ V') V ≤ mass U' U + mass V' V + .ofReal (ddeg D) * rank (U.map f) V' := by
  simp only [Lattice.mass, Height.mass]
  grw [h0_quot_le le_sup_right (sup_le (map_le_iff_le_comap.2 h) v), Height.h1_quot_le le_sup_right (sup_le (map_le_iff_le_comap.2 h) v), p.h1_le,
    Height.h1_quot_le (le_inf u h') inf_le_left]
  exact le_iff_exists_add.2 ⟨height.h0 U' U, by ring⟩
end

theorem mass_retract {g} (p : Poles 0 f) (q : Poles 0 g) (u : U' ≤ U) (v : V' ≤ V) (h' : U' ≤ V'.comap f) (h : U ≤ V.comap f)
    (k' : V' ≤ U'.comap g) (k : V ≤ U.comap g) (e : ∀ x ∈ U, g (f x) - x ∈ U') : mass U' U ≤ mass V' V := by
  have a : U ⊓ V'.comap f = U' := le_antisymm (fun x m => by simpa using sub_mem (show g (f x) ∈ U' from k' m.2) (e x m.1)) (le_inf u h')
  have b : V.map g ⊔ U' = U := le_antisymm (sup_le (map_le_iff_le_comap.2 k) u) fun x m => by simpa using sub_mem_sup (mem_map_of_mem (f := g) (h m)) (e x m)
  exact add_le_add (le_trans (by simpa [a] using p.h0_le (U := U) (V' := V')) (Height.h0_sub_le le_sup_right (sup_le (map_le_iff_le_comap.2 h) v)))
    (le_trans (by simpa [b] using q.h1_le (U := V) (V' := U')) (Height.h1_quot_le (le_inf v k') inf_le_left))

theorem mass_sup {V V' : Submodule Tame (J →₀ Tame)} {s : Set J} (u : U' ≤ U) (v : V' ≤ V) (h : U ≤ Finsupp.supported _ _ s)
    (k : V ≤ Finsupp.supported _ _ sᶜ) : mass (U' ⊔ V') (U ⊔ V) ≤ mass U' U + mass V' V := by
  classical
  have one {U' U V : Submodule Tame (J →₀ Tame)} {s : Set J} (u : U' ≤ U) (h : U ≤ Finsupp.supported _ _ s) (k : V ≤ Finsupp.supported _ _ sᶜ) :
      mass (U' ⊔ V) (U ⊔ V) ≤ mass U' U := by
    let f := (Finsupp.supported Tame Tame s).subtype ∘ₗ Finsupp.restrictDom _ _ s
    have e (x j) : f x j = if j ∈ s then x j else 0 := rfl
    have a {x} (m : x ∈ U) : f x = x := by ext1 j; have := (Finsupp.mem_supported' _ _).1 (h m) j; grind
    have b {x} (m : x ∈ V) : f x = 0 := by ext1 j; simpa [e] using (Finsupp.mem_supported' _ _).1 (k m) j
    have c {X} (l : X ≤ U) : X ⊔ V ≤ X.comap f := sup_le (fun x m => by simpa [a (l m)]) fun x m => by simp [b m]
    refine mass_retract ⟨le_rfl, fun j j' => by rw [e, Finsupp.single_apply]; split_ifs <;> simp⟩ .id (by gcongr) u (c u) (c le_rfl) le_sup_left le_sup_left fun x m => ?_
    obtain ⟨y, p, z, q, rfl⟩ := mem_sup.1 m
    simpa [a p, b q] using mem_sup_right q
  grw [mass_le_add (sup_le_sup_right u V') (sup_le_sup_left v U), one u h (v.trans k), sup_comm U, sup_comm U, one v k (by simpa)]

theorem mass_le_of_cofinal {m : ℝ≥0∞} (l : U' ≤ U) (h : ∀ X' ≤ U', ∀ X ≤ U, X'.FG → X.FG →
    ∃ Y' Y, X' ≤ Y' ∧ Y' ≤ U' ∧ X ≤ Y ∧ Y ≤ U ∧ Y' ≤ Y ∧ mass Y' Y ≤ m) : mass U' U ≤ m :=
  Height.mass_le_of_cofinal l fun _ _ a b => h _ a.2 _ b.2 a.1 b.1

end Arakelov.Lattice
