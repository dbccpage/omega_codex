import Gln.GaussianModel.Arakelov.Lattices.Subbundles
import Gln.GaussianModel.Varieties.Pascal.BasicFormula

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent GaussianCohomology Function Filter Submodule
open scoped ENNReal
variable [Ground] {ι κ J M N : Type} [AddCommGroup M] [Module Tame M] [AddCommGroup N] [Module Tame N]

theorem exists_idempotent (a : Tame) : ∃ b, a * (b * a) = a ∧ b * a * (b * a) = b * a ∧ ‖(b * a).val‖ = ‖a.val‖ := by
  obtain ⟨b, h⟩ := RegularRing.regular a
  rw [mul_assoc] at h
  exact ⟨b, h, by rw [mul_assoc, h], (rank_mul_le_right b.val a.val).antisymm (le_of_eq_of_le (by rw [← map_mul, h]) (rank_mul_le_right a.val (b * a).val))⟩

open QuaternionForms.Gauge.Build in
theorem good : Good fun a : Tame => .ofReal (1 - ‖a.val‖) := by
  have add (a b : Ops) := (ENNReal.ofReal_add (sub_nonneg.2 (rank_le_one a)) (sub_nonneg.2 (rank_le_one b))).symm
  refine ⟨by simp, fun I b => le_antisymm (ENNReal.le_iInf₂_add_iInf₂ fun d p s q => ?_) (le_iInf₂ fun a m => ?_)⟩
  · obtain ⟨t, a, m, rfl⟩ := Ideal.mem_span_singleton_sup.1 (show d ∈ Tame ∙ b ⊔ I by simpa using p)
    obtain ⟨s', -, i, r⟩ := exists_idempotent s
    refine (QuaternionForms.Gauge.Build.step_le (a := t * s' * (s * b) + a) (by simpa using add_mem (I.mul_mem_left _ q) m)).trans ((ENNReal.ofReal_le_ofReal ?_).trans (add ..).ge)
    have := norm_add_le (t * s' * (s * b) + a).val (t.val * (1 - (s' * s).val) * b.val)
    grw [rank_mul_le_mid, rank_one_sub (e := (s' * s).val) (congrArg Tame.val i)] at this
    rw [show (t * s' * (s * b) + a).val + t.val * (1 - (s' * s).val) * b.val = (t * b + a).val by simp only [map_add, map_mul]; noncomm_ring] at this
    linarith
  obtain ⟨a', -, i, r⟩ := exists_idempotent a
  replace m : a' * a ∈ I := I.mul_mem_left _ (by simpa using m)
  generalize a' * a = e at *
  obtain ⟨c, hc⟩ : ∃ c, c = b * (1 - e) := ⟨_, rfl⟩
  have z : c * e = 0 := by simp [hc, mul_assoc, sub_mul, i]
  obtain ⟨c', h, j, -⟩ := exists_idempotent c
  have k : c * ((1 - e) * c' * c) = c := by simpa [← mul_assoc, mul_sub, z] using h
  refine (add_le_add (QuaternionForms.Gauge.Build.step_le (a := e + (1 - e) * c' * c) ?_) (QuaternionForms.Gauge.Build.step_le (a := 1 - c * c') ?_)).trans
    ((add ..).trans_le (ENNReal.ofReal_le_ofReal ?_))
  · rw [smul_eq_mul, mul_one]
    refine add_mem (mem_sup_right m) (Ideal.mul_mem_left _ _ ?_)
    rw [hc, mul_sub, mul_one]; exact sub_mem (mem_sup_left (mem_span_singleton_self b)) (mem_sup_right (I.mul_mem_left _ m))
  · have : (1 - c * c') * (b * (1 - e)) = 0 := by rw [← hc, sub_mul, mul_assoc, h]; simp
    rw [← mul_assoc, mul_sub, mul_one, sub_eq_zero] at this
    rw [smul_eq_mul, this]; exact I.mul_mem_left _ m
  have p := rank_add (R := Ops) (e := e.val) (f := ((1 - e) * c' * c).val) (congrArg Tame.val i) (by rw [← map_mul, mul_assoc _ c, k])
    (by rw [← map_mul]; simp [-map_mul, ← mul_assoc, mul_sub, i]) (by rw [← map_mul, mul_assoc, z]; simp)
  have q := rank_mul_le_right c.val ((1 - e) * c' * c).val
  have s : ‖(c * c').val‖ ≤ _ := rank_mul_le_left c.val c'.val
  rw [← map_mul, k] at q
  rw [map_add, p, map_sub, map_one, rank_one_sub (by rw [← map_mul, ← mul_assoc, mul_assoc c, h])]
  linarith

theorem rank_span (x : M) (Y) : rank (Tame ∙ x) Y = ⨅ (a : Tame) (_ : a • x ∈ Y), .ofReal (1 - ‖a.val‖) := by
  rw [rank, dite_eq_left good, good.gauge_span]

theorem rank_ne_top {X : Submodule Tame M} (h : X.FG) (Y) : rank X Y ≠ ∞ := by
  induction X, h using fg_induction generalizing Y with
  | singleton x => exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((rank_span x Y).trans_le (iInf₂_le 0 (by simp)))
  | sup _ _ _ _ a b => simp [rank.sup_left, a, b]

theorem rank_real_sub {X Y : Submodule Tame M} (h : X.FG) (l : Y ≤ X) : rank.real X Y = rank.real X ⊥ - rank.real Y ⊥ :=
  eq_sub_of_add_eq (rank.real_add_of_le l bot_le (rank_ne_top h _))

theorem rank_real_sup {X Y : Submodule Tame M} (h : X.FG) (k : Y.FG) : rank.real (X ⊔ Y) ⊥ = rank.real X Y + rank.real Y ⊥ := by
  rw [← rank.real_sup_self X Y, rank_real_sub (h.sup k) le_sup_right (Y := Y), sub_add_cancel]

theorem rank_real_inf {X : Submodule Tame M} (h : X.FG) (Y) : rank.real (X ⊓ Y) ⊥ = rank.real X ⊥ - rank.real X Y := by
  rw [← rank.real_self_inf X Y, rank_real_sub h (inf_le_left (b := Y)), sub_sub_cancel]

theorem fg_inf_comap [Module.Projective Tame N] (f : M →ₗ[Tame] N) {X : Submodule Tame M} {Y : Submodule Tame N} (h : X.FG) (k : Y.FG) : (X ⊓ Y.comap f).FG := by
  have := Module.Finite.of_fg h; have := Module.Finite.of_fg k
  rw [← map_comap_subtype, ← comap_comp]; exact FG.of_finite.map _

theorem fg_inf [Module.Projective Tame M] {X Y : Submodule Tame M} (h : X.FG) (k : Y.FG) : (X ⊓ Y).FG := fg_inf_comap .id h k

section
variable [Finite ι] [Finite κ] {A B : L.Sub ι}

theorem rank_vectors (a : Bdl A) (b : Bdl B) : rank (vectors A) (vectors B) = .ofReal (exc A B) := by
  suffices ∀ U : Submodule Tame (ι → Tame), U.FG → rank U (vectors B) = .ofReal (exc (space U) B) by simp [this _ (fg_vectors a), a]
  intro U h
  induction U, h using fg_induction generalizing B with
  | sup U V u v p q =>
    rw [rank.sup_left, p b, space_sup u v]
    conv_lhs => enter [2]; rw [← vectors_space u, ← vectors_sup (bundle_space U) b, q (Bdl.sup (bundle_space U) b)]
    rw [← ENNReal.ofReal_add (exc_nonneg ..) (exc_nonneg ..)]
    simp [exc, sup_assoc, sup_left_comm]
  | singleton u =>
    let f : (Unit → Tame) →ₗ[Tame] ι → Tame := LinearMap.toSpanSingleton _ _ u ∘ₗ .proj ()
    have e : Tame ∙ u = .map f ⊤ := by ext; simp [mem_span_singleton, f, exists_unit_fun]
    have m (a : Tame) : a • u ∈ vectors B ↔ Op.range (L := L) (Mirror.of.symm a.val) ≤ (mapOf f).preimage B := by
      have t (w) : mapOf f (fun _ => app a.val w) = ev w (a • u) := mapOf_ev f fun _ => a
      simp only [mem_vectors, ← t, SetLike.le_def, Op.mem_range, Lin.Map.mem_preimage]
      exact ⟨fun h x ⟨w, e⟩ => (funext fun _ => e : _ = x) ▸ h w, fun h w => h ⟨w, rfl⟩⟩
    have r := (mapOf f).rk_preimage B
    rw [rank_span, e, space_map _ Module.Finite.fg_top, space_top, show exc ((mapOf f).image ⊤) B = 1 - rk ((mapOf f).preimage B) by simp [r]]
    obtain ⟨g, k⟩ := exists_range ((bundle_hasMap_mapOf f).preimage b)
    have : Op.range (L := L) (Mirror.of.symm (g (Pi.single () 1) ()).val) = (mapOf g).range := by
      ext; simp [mapOf_apply, funext_iff, exists_unit_fun, Unique.forall_iff]; rfl
    exact le_antisymm (iInf₂_le_of_le _ ((m _).2 (this.trans k).le) (by rw [← k, ← this]; rfl)) (le_iInf₂ fun a h => by gcongr; exact rk_mono ((m a).1 h))

theorem rank_eq_rk {U : Submodule Tame (ι → Tame)} (h : U.FG) : rank U ⊥ = .ofReal (rk (space U)) := by
  simpa [vectors_space h] using rank_vectors (bundle_space U) Bdl.bot
end

theorem rank_range [Fintype ι] [Fintype κ] (A : Matrix ι κ Tame) : rank A.vecMulLinear.range ⊥ = .ofReal (mrank (A.map Tame.val)) := by
  classical
  have : Pascal.matrixMap (A.map Tame.val) = mapOf A.vecMulLinear := by ext; simp [mapOf_apply]; rfl
  rw [rank_eq_rk (fg_range _), ← Submodule.map_top, space_map _ Module.Finite.fg_top, space_top, Pascal.mrank_eq_ker, this, ← Nat.card_eq_fintype_card,
    ← (mapOf A.vecMulLinear).rk_ker_add_range, add_sub_cancel_left]

variable [Fintype ι] [Finite κ] {A B : L.Sub ι} {X Y : Submodule Tame (J →₀ Tame)} {e : ι ↪ J}

def emb (e : ι ↪ J) : (ι → Tame) →ₗ[Tame] J →₀ Tame := Fintype.linearCombination _ fun i => .single (e i) 1

@[simp] theorem coords_apply (e : κ → J) (u) : coords e u = fun i => u (e i) := rfl

@[simp] theorem emb_apply (u i) : emb e u (e i) = u i := by classical simp [emb, Fintype.linearCombination_apply, Finsupp.single_apply]

theorem emb_of_ne (u) {j} (h : ∀ i, e i ≠ j) : emb e u j = 0 := by classical simp [emb, Fintype.linearCombination_apply, h]

theorem coords_emb : LeftInverse (coords e) (emb e) := fun u => funext (emb_apply u)

theorem emb_coords {u : J →₀ Tame} (h : ∀ j, (∀ i, e i ≠ j) → u j = 0) : emb e (coords e u) = u := Finsupp.ext fun j => by
  by_cases! k : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := k; exact emb_apply ..
  · rw [emb_of_ne _ k, h j k]

def block (e : ι ↪ J) (A : L.Sub ι) : Submodule Tame (J →₀ Tame) := (vectors A).map (emb e)

theorem fg_block (a : Bdl A) : (block e A).FG := (fg_vectors a).map _
@[simp] theorem block_bot : block e ⊥ = ⊥ := by simp [block]
@[gcongr] theorem block_mono (h : A ≤ B) : block e A ≤ block e B := map_mono (vectors_mono h)
theorem block_inf : block e A ⊓ block e B = block e (A ⊓ B) := by simp [block, Submodule.map_inf _ coords_emb.injective]
theorem block_sup (a : Bdl A) (b : Bdl B) : block e A ⊔ block e B = block e (A ⊔ B) := by simp [block, vectors_sup a b]
theorem block_le_iff (a : Bdl A) : block e A ≤ block e B ↔ A ≤ B := (map_le_map_iff_of_injective coords_emb.injective ..).trans (vectors_le_iff a)

theorem rank_block (a : Bdl A) (b : Bdl B) : rank (block e A) (block e B) = .ofReal (exc A B) := (rank.map_eq coords_emb.injective ..).trans (rank_vectors a b)

@[simp] theorem rank_real_block (a : Bdl A) : rank.real (block e A) ⊥ = rk A := by rw [QuaternionForms.Gauge.real, ← block_bot (e := e), rank_block a Bdl.bot]; simp

theorem exists_block (h : X.FG) (l : X ≤ block e A) : ∃ B, Bdl B ∧ B ≤ A ∧ block e B = X := by
  have : block e (space (X.map (coords e))) = X := by
    rw [block, vectors_space (h.map _), ← map_comp]
    exact SetLike.coe_injective (Set.EqOn.image_eq_self fun u m => by obtain ⟨v, -, rfl⟩ := l m; rw [LinearMap.comp_apply, coords_emb v]; rfl)
  exact ⟨_, bundle_space _, (block_le_iff (bundle_space _)).1 (this.trans_le l), this⟩

abbrev within (s : Finset J) : s ↪ J := .subtype _

theorem eventually_block (h : X.FG) : ∀ᶠ s : Finset J in atTop, ∃ A, Bdl A ∧ block (within s) A = X := by
  classical
  obtain ⟨t, e⟩ := id h
  refine (eventually_ge_atTop (t.sup Finsupp.support)).mono fun s l => (exists_block (A := ⊤) h (e ▸ span_le.2 fun u m => ?_)).imp fun _ h => ⟨h.1, h.2.2⟩
  exact ⟨_, by simp, emb_coords fun j n => Finsupp.notMem_support_iff.1 fun k => n ⟨j, Finset.sup_le_iff.1 l u m k⟩ rfl⟩

theorem space_coords (a : Bdl A) (c : κ → J) : space ((block e A).map (coords c)) = A.map (.comp (.pull c) (.extend e)) := by
  rw [← space_vectors (Bdl.map a), vectors_map _ a, block, ← map_comp]
  congr 2; refine LinearMap.ext fun u => funext fun k => ?_
  by_cases! h : ∃ i, e i = c k
  · obtain ⟨i, h⟩ := h; simp [← h, e.injective.extend_apply]
  · simp [emb_of_ne _ h, h]

@[simp] theorem height_block (a : Bdl A) : hgt (block e A) = ht A := by
  simp only [hgt, space_coords a]
  refine le_antisymm (ciSup_le fun _ => ht_map_le _ a) (le_ciSup_of_le ⟨_, Set.forall_mem_range.2 fun _ => ht_map_le _ a⟩ (Finset.univ.map e) ?_)
  exact (ht_map_eq (.pull fun i => (⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩ : Finset.univ.map e)) a (by simp [e.injective.extend_apply])).ge

theorem height_submodule_nonneg (X : Submodule Tame (J →₀ Tame)) : 0 ≤ hgt X := Real.iSup_nonneg fun _ => ht_nonneg (bundle_space _)

@[simp] theorem height_bot₂ : hgt (⊥ : Submodule Tame (J →₀ Tame)) = 0 := by simp [hgt]

@[simps] def height : Height (Submodule Tame (J →₀ Tame)) where
  Coherent := FG
  toFun := hgt
  bot := fg_bot
  sup := FG.sup
  inf := fg_inf
  nonneg _ := height_submodule_nonneg _
  submodular h k := by
    obtain ⟨s, ⟨A, a, rfl⟩, B, b, rfl⟩ := ((eventually_block h).and (eventually_block k)).exists
    simpa [block_inf, block_sup, a, b, Bdl.inf a b, Bdl.sup a b, add_comm] using ht_sup_add_inf a b

abbrev mass (U' U : Submodule Tame (J →₀ Tame)) : ℝ≥0∞ := height.mass U' U

abbrev degree (U' U : Submodule Tame (J →₀ Tame)) : ℝ := height.deg U' U

theorem least_block (h : IsSubbundlePair A B) : height.least (block e B) (block e A) = ht A - h0 A B 0 := by
  obtain ⟨a, b, l⟩ := id h
  refine le_antisymm (le_sub_comm.1 (h0_le h fun C c p q => ?_)) (Height.Part.le_least ⟨fg_block a, block_mono l⟩ fun Y y k => ?_)
  · have := Height.Part.least_le (η := height) ⟨fg_block (e := e) c, block_mono q⟩ (block_mono p)
    simp only [height_toFun, height_block c] at this; linarith
  · obtain ⟨C, c, q, rfl⟩ := exists_block y.1 y.2
    simp only [height_toFun, height_block c]; linarith [le_h0 h c ((block_le_iff a).1 k) q 0]

theorem h0_block (h : IsSubbundlePair A B) : height.h0 (block e A) (block e B) = .ofReal (h0 A B 0) := by
  rw [Height.h0_coherent (fg_block h.1) (block_mono h.3), least_block h]; simp [h.1]

theorem h1_block (h : IsSubbundlePair A B) : height.h1 (block e A) (block e B) = .ofReal (h1 A B 0) := by
  rw [Height.h1_coherent (fg_block h.1) (fg_block h.2) (block_mono h.3), least_block h, height_toFun, height_block h.2]
  congr 1; linarith [h0_sub_h1 A B 0]

theorem mass_block (h : IsSubbundlePair A B) : mass (block e A) (block e B) = .ofReal (∫ x, |x| ∂slopes A B) := by
  rw [mass, Height.mass, h0_block h, h1_block h, ← ENNReal.ofReal_add (h0_nonneg h 0) (h1_nonneg h 0), h0_eq_integral h, h1_eq_integral h]
  simp only [add_zero, sub_zero, ← MeasureTheory.integral_add (integrable_slopes h).pos_part (integrable_slopes h).neg_part, max_zero_add_max_neg_zero_eq_abs_self]

end Arakelov.Lattice
