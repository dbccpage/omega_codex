import Gln.GaussianModel.AllRanks.ThetaLift.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal
variable {m n k : ℕ} {E : Type} [Field E] [NumberField E] {V W : Submodule E (Fin n → E)} {γ : GL (Fin n) E} {u v : GA n E}

variable (n E) in
abbrev Box := Fin n → Fin n → Adele E

scoped instance : (volume : Measure (Box n E)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure (Fin n → Adele E))

variable (n E) in
def tile : Set (Box n E) := Set.univ.pi fun _ => Set.univ.pi fun _ => domain E

variable (n E) in
abbrev periods : AddSubgroup (Box n E) := (rat.compLeft (Fin n)).range

scoped instance : Countable (periods n E) := (AddMonoidHom.rangeRestrict_surjective _).countable

theorem box_eq : box n E = volume.restrict (tile n E) := by
  rw [volume_pi, tile, Measure.restrict_pi_pi]; simp only [RamanujanBound.Cusp.box, cell_eq]

theorem fundamental_tile (y) : IsAddFundamentalDomain (periods n E) ((· + y) ⁻¹' tile n E) :=
  .mk' ((MeasurableSet.univ_pi fun _ => .univ_pi fun _ => measurableSet_domain).preimage (measurable_add_const y)).nullMeasurableSet fun x => by
    choose a m u using fun i => existsUnique_rat (x i + y i)
    simp only [← add_assoc] at m u
    exact ⟨⟨_, a, rfl⟩, fun i _ => m i, by rintro ⟨_, b, rfl⟩ m; exact Subtype.ext (funext fun i => congrArg rat (u i _ (m i trivial)))⟩

theorem integral_box_add {f : Box n E → ℂ} (p : ∀ (a : Fin n → Fin n → E) x, f ((fun i => rat (a i)) + x) = f x) (y) : ∫ x, f (x + y) ∂box n E = ∫ x, f x ∂box n E := by
  rw [box_eq, ← (measurePreserving_add_right volume y).setIntegral_preimage_emb (measurableEmbedding_addRight y) f,
    (fundamental_tile y).setIntegral_eq (fundamental_tile 0) (by rintro ⟨_, a, rfl⟩ x; exact (congrArg f (add_assoc ..)).trans (p a _))]
  simp only [add_zero, Set.preimage_id']

theorem lintegral_box_add {f : Box n E → ℝ≥0∞} (p : ∀ (a : Fin n → Fin n → E) x, f ((fun i => rat (a i)) + x) = f x) (y) : ∫⁻ x, f (x + y) ∂box n E = ∫⁻ x, f x ∂box n E := by
  rw [box_eq, ← (measurePreserving_add_right volume y).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight y) f,
    (fundamental_tile y).setLIntegral_eq (fundamental_tile 0) _ (by rintro ⟨_, a, rfl⟩ x; exact (congrArg f (add_assoc ..)).trans (p a _))]
  simp only [add_zero, Set.preimage_id']

variable (n E) in
theorem exists_box : ∃ C, IsCompact C ∧ ∀ᵐ x ∂box n E, x ∈ C :=
  have ⟨r, _, s⟩ := exists_domain_subset E
  ⟨_, isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_cube (r := r), Bounded.ae_mem_domain.mono fun _ h i _ k _ => s (h i k)⟩

def radical (V : Submodule E (Fin n → E)) : Subgroup (GA n E) where
  carrier := {u | (∀ v ∈ V, rat v ᵥ* u.1 = rat v) ∧ ∀ w, (∀ v ∈ V, v ⬝ᵥ w = 0) → u.1 *ᵥ rat w = rat w}
  one_mem' := by simp
  mul_mem' a b := ⟨fun v h => by rw [Units.val_mul, ← vecMul_vecMul, a.1 v h, b.1 v h], fun w h => by rw [Units.val_mul, ← mulVec_mulVec, b.2 w h, a.2 w h]⟩
  inv_mem' a := ⟨fun v h => by nth_rw 1 [← a.1 v h, vecMul_vecMul, Units.mul_inv, vecMul_one], fun w h => by nth_rw 1 [← a.2 w h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩

theorem conj_mem_radical (e : ∀ v, v ∈ W ↔ v ᵥ* γ.1 ∈ V) (a : u ∈ radical V) : global γ * u * (global γ)⁻¹ ∈ radical W := by
  refine ⟨fun v h => ?_, fun w h => ?_⟩
  · have := a.1 _ ((e v).1 h)
    rw [rat_vecMul, rationalMatrix_val] at this
    rw [Units.val_mul, Units.val_mul, ← vecMul_vecMul, ← vecMul_vecMul, this, vecMul_vecMul, Units.mul_inv, vecMul_one]
  · have := a.2 (γ⁻¹.1 *ᵥ w) fun v m => by rw [dotProduct_mulVec]; exact h _ (by rwa [e, vecMul_vecMul, Units.inv_mul, vecMul_one])
    rw [rat_mulVec, rationalMatrix_val, map_inv] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, this, mulVec_mulVec, Units.mul_inv, one_mulVec]

omit [NumberField E] in
theorem moved_symm (e : ∀ v, v ∈ W ↔ v ᵥ* γ.1 ∈ V) (v) : v ∈ V ↔ v ᵥ* γ⁻¹.1 ∈ W := by rw [e, vecMul_vecMul, Units.inv_mul, vecMul_one]

structure IsMean (V : Submodule E (Fin n → E)) (p : Box n E → GA n E) : Prop where
  continuous : Continuous p
  add (x y) : p (x + y) = p x * p y
  mem (x) : p x ∈ radical V
  onto {u : GA n E} : u ∈ radical V → ∃ x, p x = u
  rational (a : Fin n → Fin n → E) : ∃ γ, p (fun i => rat (a i)) = global γ

namespace IsMean
variable {p q : Box n E → GA n E}

theorem comm (a : IsMean V p) (h : u ∈ radical V) (k : v ∈ radical V) : u * v = v * u := by
  obtain ⟨x, rfl⟩ := a.onto h
  obtain ⟨y, rfl⟩ := a.onto k
  rw [← a.add, add_comm, a.add]

theorem conj (a : IsMean W p) (e : ∀ v, v ∈ W ↔ v ᵥ* γ.1 ∈ V) : IsMean V fun x => (global γ)⁻¹ * p x * global γ where
  continuous := (a.continuous.const_mul _).mul_const _
  add x y := by rw [a.add]; group
  mem x := by simpa only [map_inv, inv_inv] using conj_mem_radical (moved_symm e) (a.mem x)
  onto h := (a.onto (conj_mem_radical e h)).imp fun x k => by rw [k]; group
  rational c := have ⟨δ, h⟩ := a.rational c; ⟨γ⁻¹ * δ * γ, by simp only [h, map_mul, map_inv]⟩

theorem lintegral_eq (a : IsMean V p) (b : IsMean V q) {w : GA n E → ℝ≥0∞} (m : Measurable w) (left : ∀ γ, global γ ∈ radical V → ∀ g, w (global γ * g) = w g) :
    ∫⁻ x, w (p x) ∂box n E = ∫⁻ x, w (q x) ∂box n E := by
  have key {p q} (a : IsMean V p) (b : IsMean V q) (y) : ∫⁻ x, w (p x * q y) ∂box n E = ∫⁻ x, w (p x) ∂box n E := by
    obtain ⟨z, e⟩ := a.onto (b.mem y)
    simp only [← e, ← a.add]
    refine lintegral_box_add (f := fun x => w (p x)) (fun c x => ?_) z
    obtain ⟨γ, h⟩ := a.rational c
    simp only [a.add, h, left γ (h ▸ a.mem _)]
  have := lintegral_lintegral_swap (μ := box n E) (ν := box n E) (f := fun y x => w (p x * q y))
    (m.comp ((a.1.measurable.comp measurable_snd).mul (b.1.measurable.comp measurable_fst))).aemeasurable
  simp only [key a b] at this
  simpa only [fun x y => a.comm (a.mem x) (b.mem y), key b a, lintegral_const, measure_univ, mul_one] using this

end IsMean

variable (n E) in
def standard (k : ℕ) : Submodule E (Fin n → E) := .pi {i | i.1 < k} fun _ => ⊥

omit [NumberField E] in
theorem mem_standard {v} : v ∈ standard n E k ↔ ∀ i : Fin n, i < k → v i = 0 := .rfl

theorem val_unipotent {R : Type} [CommRing R] (x : Fin n → Fin n → R) : (unipotent k x).1 = 1 + of fun i j : Fin n => if i < k ∧ k ≤ j then x i j else 0 := rfl

theorem rat_single (i : Fin n) : rat (Pi.single i (1 : E)) = Pi.single i 1 := funext fun j => by simp [Pi.single_apply]

theorem isMean_standard : IsMean (standard n E k) fun x => unipotent k (-x) where
  continuous := continuous_unipotent.comp continuous_neg
  add x y := by rw [neg_add, unipotent_add]
  rational a := ⟨(unipotent k a)⁻¹, by rw [map_inv, global_unipotent, unipotent_inv]⟩
  mem x := by
    refine ⟨fun v h => ?_, fun w h => ?_⟩
    · rw [val_unipotent, vecMul_add, vecMul_one, add_eq_left]
      funext j; rw [vecMul, dotProduct, Pi.zero_apply]
      exact Finset.sum_eq_zero fun i _ => by simp +contextual [mem_standard.1 h i]
    · have (j : Fin n) (l : k ≤ j) : w j = 0 := by simpa using h (Pi.single j 1) (mem_standard.2 fun i p => Pi.single_eq_of_ne (by omega) _)
      rw [val_unipotent, add_mulVec, one_mulVec, add_eq_left]
      funext i; rw [mulVec, dotProduct, Pi.zero_apply]
      exact Finset.sum_eq_zero fun j _ => by simp +contextual [this j]
  onto {u} h := by
    refine ⟨-fun i j => u.1 i j, Units.ext (Matrix.ext fun i j => ?_)⟩
    rw [neg_neg, unipotent_apply]
    obtain p | p := lt_or_ge i.1 k
    · obtain q | q := lt_or_ge j.1 k
      · simpa [rat_single, Pi.single_apply, q.not_ge] using (congrFun (h.2 (Pi.single j 1) fun v m => by simpa using mem_standard.1 m j q) i).symm
      · simp [p, q, show i ≠ j by omega]
    · simpa [rat_single, Pi.single_apply, p.not_gt, eq_comm] using congrFun (h.1 (Pi.single i 1) (mem_standard.2 fun j q => Pi.single_eq_of_ne (by omega) _)) j

omit [NumberField E] in
theorem exists_standard (V : Submodule E (Fin n → E)) : ∃ (k : ℕ) (γ : GL (Fin n) E), ∀ v, v ∈ V ↔ v ᵥ* γ.1 ∈ standard n E k := by
  obtain ⟨W, c⟩ := V.exists_isCompl
  have d : finrank E W + finrank E V = n := by simpa using Submodule.finrank_add_eq_of_isCompl c.symm
  let σ := finSumFinEquiv.trans (finCongr d)
  let b := ((Module.finBasis E W).prod (Module.finBasis E V)).map (W.prodEquivOfIsCompl V c.symm)
  let f := (b.reindex σ).equivFun
  have e (v) : v ᵥ* (LinearMap.toMatrix' f.toLinearMap)ᵀ = f v := by simp [vecMul_transpose]
  obtain ⟨γ, h⟩ : IsUnit (LinearMap.toMatrix' f.toLinearMap)ᵀ := vecMul_injective_iff_isUnit.1 fun x y q => f.injective (by simpa only [e] using q)
  have g (v i) : f v (σ i) = b.repr v i := by simp [f]
  refine ⟨finrank E W, γ, fun v => ?_⟩
  rw [h, e, mem_standard, σ.surjective.forall, ← Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero W V c.symm, (Module.finBasis E W).ext_elem_iff]
  simp only [g]; simp [σ, b, -Submodule.prodEquivOfIsCompl_symm_apply]

theorem IsCusp.exists_mean {φ : GA n E → ℂ} (c : IsCusp φ) (V) : ∃ p, IsMean V p ∧ (V ≠ ⊥ → V ≠ ⊤ → ∀ g, ∫ x, φ ((p x)⁻¹ * g) ∂box n E = 0) := by
  obtain ⟨k, γ, e⟩ := exists_standard V
  refine ⟨_, isMean_standard.conj (moved_symm e), fun a b g => ?_⟩
  simp only [map_inv, inv_inv, _root_.mul_inv_rev, mul_assoc, c.left, unipotent_inv, neg_neg]
  refine c.zero k (Nat.pos_of_ne_zero fun z => b (top_unique fun v _ => by simp [e, mem_standard, z])) (not_le.1 fun l => a (bot_unique fun v m => ?_)) _
  exact vecMul_injective_iff_isUnit.2 γ.isUnit (funext fun i => by simpa using mem_standard.1 ((e v).1 m) i (by omega))

def rows (t : Matrix (Fin m) (Fin n) E) : Submodule E (Fin n → E) := t.vecMulLinear.range

variable {t : Matrix (Fin m) (Fin n) E}

section
omit [NumberField E]

theorem mem_rows {v} : v ∈ rows t ↔ ∃ a, a ᵥ* t = v := .rfl

theorem row_mem (i) : t i ∈ rows t := ⟨Pi.single i 1, by simp; rfl⟩

theorem mem_rows_mul {v} : v ∈ rows (t * γ⁻¹.1) ↔ v ᵥ* γ.1 ∈ rows t := exists_congr fun a => by
  change a ᵥ* _ = v ↔ a ᵥ* t = _
  rw [← (vecMul_injective_iff_isUnit.2 γ.isUnit).eq_iff]; simp only [vecMul_vecMul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem eq_zero_of_rows (h : rows t = ⊥) : t = 0 := funext fun i => (Submodule.mem_bot E).1 (h ▸ row_mem i)

theorem exists_inner (t : Matrix (Fin m) (Fin n) E) : ∃ s : Matrix (Fin n) (Fin m) E, t * s * t = t := by
  obtain ⟨a, e⟩ := (toLin' t).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨b, rfl⟩ := a.exists_extend
  refine ⟨LinearMap.toMatrix' b, toLin'.injective (LinearMap.ext fun v => ?_)⟩
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
  exact congr(($e ((toLin' t).rangeRestrict v)).1)

theorem le_card_of_rows (h : rows t = ⊤) (s : Finset (Fin m)) (z : ∀ i ∉ s, t i = 0) : n ≤ s.card := by
  have := finrank_le_of_span_eq_top (R := E) (v := fun i : s => t i) <| top_unique <| by
    rw [← h, rows, range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases k : i ∈ s
    exacts [Submodule.subset_span ⟨⟨i, k⟩, rfl⟩, by simp [Matrix.row, z i k]]
  simpa using this

end

theorem mul_radical (h : u ∈ radical (rows t)) : rationalMatrix t * u.1 = rationalMatrix t := funext fun i => h.1 _ (row_mem i)

theorem radical_mul (h : u ∈ radical V) {s : Matrix (Fin n) (Fin m) E} (z : ∀ v ∈ V, v ᵥ* s = 0) : u.1 * rationalMatrix s = rationalMatrix s :=
  Matrix.ext fun i j => congrFun (h.2 (fun i => s i j) fun v m => congrFun (z v m) j) i

theorem exists_of_radical (h : u ∈ radical (rows t)) : ∃ Y : Mat n m E, u.1 = 1 + Y * rationalMatrix t := by
  obtain ⟨s, e⟩ := exists_inner t
  have := radical_mul h (s := 1 - s * t) fun v m => by
    obtain ⟨a, rfl⟩ := mem_rows.1 m
    simp [Matrix.mul_sub, ← Matrix.mul_assoc, e]
  rw [show rationalMatrix (1 - s * t) = 1 - rationalMatrix s * rationalMatrix t by simp [rationalMatrix, Matrix.map_sub]] at this
  refine ⟨(u.1 - 1) * rationalMatrix s, ?_⟩
  rw [Matrix.mul_assoc]; generalize rationalMatrix s * rationalMatrix t = P at this
  rw [← sub_eq_zero, ← sub_eq_zero.2 this]; noncomm_ring

end Grand.Edge
