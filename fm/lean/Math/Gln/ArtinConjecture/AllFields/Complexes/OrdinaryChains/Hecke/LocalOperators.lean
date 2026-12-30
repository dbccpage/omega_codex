import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.FiniteFieldSubspaces
noncomputable section
open scoped Classical
open Matrix Module WithZero
namespace ArtinAllFields.Cx.HeckeOperators
variable {F M B B' : Type} [Field F] [AddCommGroup M] [CommRing B] [CommRing B'] {N n i : ℕ}

theorem map_rad' (f : B →+* B') (b) (w : Fin n → B) : (rad b w).map f = rad b (f ∘ w) := by
  ext i j
  cases b <;> induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [rad, radMat, blocks, one_apply]

def tp (g : GL (Fin N) B) : GL (Fin N) B := ⟨g.valᵀ, g⁻¹.valᵀ, by simp [← transpose_mul], by simp [← transpose_mul]⟩
@[simp] theorem transpose_val (g : GL (Fin N) B) : (tp g).val = g.valᵀ := rfl

structure Dvr (F : Type) [Field F] where
  {O k : Type}
  [ring : CommRing O] [field : Field k] [fin : Finite k]
  ι : O →+* F
  r : O →+* k
  v : Valuation F ℤᵐ⁰
  π : Fˣ
  inj : Function.Injective ι
  onto : Function.Surjective r
  mem : ∀ x, v x ≤ 1 ↔ ∃ a, ι a = x
  ker : ∀ a, r a = 0 ↔ v (ι a) < 1
  unif : v π = exp 1
attribute [instance] Dvr.ring Dvr.field Dvr.fin

namespace Dvr
variable (D : Dvr F) {g u : GL (Fin N) F} {y : Matrix (Fin N) (Fin N) F}

def IsIntegralVector₉ (ξ : Fin N → F) : Prop := ∀ i, D.v (ξ i) ≤ 1
def IsIntegralMatrix₁₅ (y : Matrix (Fin N) (Fin N) F) : Prop := ∀ i, D.IsIntegralVector₉ (y i)
def K (N : ℕ) : Subgroup (GL (Fin N) F) := (GeneralLinearGroup.map D.ι).range
def uniformiserDiagonal₃ (N i : ℕ) : GL (Fin N) F :=
  .mkOfDetNeZero (diagonal fun j => if j.1 < i then D.π else 1) (by simp [Finset.prod_ite])
theorem val_uniformiserDiagonal : (D.uniformiserDiagonal₃ N i).val = diagonal fun j => if j.1 < i then D.π.val else 1 := rfl
structure Has (g : GL (Fin N) F) (W : CoordinateSubspace₂ D.k N) : Prop where
  int : ∀ ξ, D.IsIntegralVector₉ (ξ ᵥ* g.val) → D.IsIntegralVector₉ ξ
  iff : ∀ z : Fin N → D.O, D.IsIntegralVector₉ (D.ι ∘ z ᵥ* g.val) ↔ ∀ x ∈ W, D.r ∘ z ⬝ᵥ x = 0

variable {D} {W W' : CoordinateSubspace₂ D.k N}
@[simp] theorem v_le (a) : D.v (D.ι a) ≤ 1 := (D.mem _).2 ⟨a, rfl⟩
theorem v_eq {a} : D.v (D.ι a) = 1 ↔ D.r a ≠ 0 := by rw [Ne, D.ker, (v_le a).not_lt_iff_eq]
theorem isUnit_iff {a} : IsUnit a ↔ D.r a ≠ 0 := ⟨fun h => (h.map _).ne_zero, fun h => by
  obtain ⟨c, e⟩ := (D.mem (D.ι a)⁻¹).1 (by simp [v_eq.2 h])
  exact .of_mul_eq_one c (D.inj (by rw [map_mul, e, map_one, mul_inv_cancel₀ fun e => by simpa [e] using v_eq.2 h]))⟩
theorem IsIntegralVector₉.lift {ξ : Fin N → F} (h : D.IsIntegralVector₉ ξ) : ∃ z, D.ι ∘ z = ξ := by
  choose z e using fun i => (D.mem _).1 (h i); exact ⟨z, funext e⟩
theorem IsIntegralMatrix₁₅.lift (h : D.IsIntegralMatrix₁₅ y) : ∃ z, D.ι.mapMatrix z = y := by
  choose z e using fun i => (h i).lift; exact ⟨.of z, funext e⟩
theorem IsIntegralVector₉.mul {ξ : Fin N → F} (h : D.IsIntegralVector₉ ξ) (k : D.IsIntegralMatrix₁₅ y) : D.IsIntegralVector₉ (ξ ᵥ* y) := fun j =>
  D.v.map_sum_le (s := .univ) fun i _ => (map_mul ..).trans_le (mul_le_one' (h i) (k i j))
theorem intg_transpose_iff : D.IsIntegralMatrix₁₅ yᵀ ↔ D.IsIntegralMatrix₁₅ y := ⟨fun h i j => h j i, fun h i j => h j i⟩

theorem mem_K : g ∈ D.K N ↔ D.IsIntegralMatrix₁₅ g.val ∧ D.v g.val.det = 1 := by
  have (z : Matrix (Fin N) (Fin N) D.O) : D.v (D.ι.mapMatrix z).det = 1 ↔ IsUnit z := by
    rw [← RingHom.map_det, v_eq, ← isUnit_iff, isUnit_iff_isUnit_det]
  refine ⟨by rintro ⟨z, rfl⟩; exact ⟨fun _ _ => v_le _, (this z.val).2 z.isUnit⟩, fun ⟨a, c⟩ => ?_⟩
  obtain ⟨z, e⟩ := a.lift
  exact ⟨((this z).1 (e ▸ c)).unit, Units.ext e⟩
theorem mem_K' : g ∈ D.K N ↔ D.IsIntegralMatrix₁₅ g.val ∧ D.IsIntegralMatrix₁₅ g⁻¹.val := by
  refine ⟨fun h => ⟨(mem_K.1 h).1, (mem_K.1 (inv_mem h)).1⟩, fun ⟨a, c⟩ => ?_⟩
  obtain ⟨z, e⟩ := a.lift
  obtain ⟨z', e'⟩ := c.lift
  have : z * z' = 1 := (show Function.Injective D.ι.mapMatrix from map_injective D.inj) (by rw [map_mul, map_one, e, e', g.mul_inv])
  exact ⟨⟨z, z', this, mul_eq_one_comm.1 this⟩, Units.ext e⟩
theorem transpose_mem₂ (h : g ∈ D.K N) : tp g ∈ D.K N := by simpa [mem_K, intg_transpose_iff] using h
theorem in_mul (h : u ∈ D.K N) {ξ} : D.IsIntegralVector₉ (ξ ᵥ* u.val) ↔ D.IsIntegralVector₉ ξ := ⟨fun a => by simpa using a.mul (mem_K'.1 h).2, (·.mul (mem_K.1 h).1)⟩

theorem Has.coset (h : D.Has g W) (h' : D.Has u W) : g⁻¹ * u ∈ D.K N := by
  have {g u} (h : D.Has g W) (h' : D.Has u W) : D.IsIntegralMatrix₁₅ (g⁻¹ * u).val := fun i => by
    have a : D.IsIntegralVector₉ (g⁻¹.val i ᵥ* g.val) := (mem_K.1 (by simp : g⁻¹ * g ∈ D.K N)).1 i
    obtain ⟨z, e⟩ := (h.int _ a).lift
    rwa [← e, h.iff, ← h'.iff, e] at a
  exact mem_K'.2 ⟨this h h', by rw [_root_.mul_inv_rev, inv_inv]; exact this h' h⟩
theorem Has.unique (h : D.Has g W) (h' : D.Has u W') (m : g⁻¹ * u ∈ D.K N) : W = W' := by
  refine Subspace.dualAnnihilator_inj.1 (Submodule.ext fun f => ?_)
  obtain ⟨z, rfl⟩ := (dotProductEquiv D.k (Fin N)).surjective.comp D.onto.comp_left f
  simp only [Submodule.mem_dualAnnihilator]
  refine (h.iff z).symm.trans (.trans ?_ (h'.iff z))
  rw [← in_mul m, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel_left]
theorem Has.move (h : D.Has g W) (u : GL (Fin N) D.O) : D.Has ((u.map D.ι)⁻¹ * g) (mv (u.map D.r) W) := by
  refine ⟨fun ξ a => (in_mul (inv_mem ⟨u, rfl⟩)).1 (h.int _ (by rwa [vecMul_vecMul])), fun z => ?_⟩
  have e {B : Type} [CommRing B] (f : D.O →+* B) : f ∘ z ᵥ* (u.map f)⁻¹.val = f ∘ (z ᵥ* u⁻¹.val) :=
    funext fun i => (f.map_vecMul u⁻¹.val z i).symm
  rw [Units.val_mul, ← vecMul_vecMul, e, h.iff, ← e, (mulVec_surjective_iff_isUnit.2 (u.map D.r).isUnit).forall]
  simp only [dotProduct_mulVec, vecMul_vecMul, Units.inv_mul, vecMul_one, mem_mv]

theorem mul_le {x : F} : D.v x * D.v D.π ≤ 1 ↔ D.v x < 1 := by
  rw [D.unif, ← lt_mul_exp_iff_le one_ne_zero, mul_lt_mul_iff_left₀ exp_pos]

theorem exists_finrank_eq_and_has_dia (le : i ≤ N) : ∃ W : CoordinateSubspace₂ D.k N, finrank D.k W = i ∧ D.Has (D.uniformiserDiagonal₃ N i) W := by
  refine ⟨Pi.spanSubset D.k {a | a.1 < i}, ?_, fun ξ h j => ?_, fun z => ?_⟩
  · rw [Pi.dim_spanSubset]; exact Nat.card_eq_fintype_card.trans (Fintype.card_fin_lt_of_le le)
  · have := h j
    rw [val_uniformiserDiagonal, vecMul_diagonal, map_mul] at this
    split_ifs at this; exacts [(mul_le.1 this).le, by simpa using this]
  show _ ↔ _ ≤ LinearMap.ker (dotProductEquiv D.k _ (D.r ∘ z))
  rw [Pi.spanSubset, Submodule.span_le, Set.image_subset_iff]
  refine forall_congr' fun j => ?_
  by_cases h : j.1 < i <;> simp [val_uniformiserDiagonal, vecMul_diagonal, h, mul_le, D.ker]

theorem exists_rep (W : CoordinateSubspace₂ D.k N) : ∃ g, D.Has g W ∧ ∃ u ∈ D.K N, g = u * D.uniformiserDiagonal₃ N (finrank D.k W) := by
  obtain ⟨Z, d, h⟩ := exists_finrank_eq_and_has_dia (D := D) (le_of_gr (mem_gr.2 (rfl : finrank D.k W = _)))
  obtain ⟨g, e⟩ := exists_mv d.symm
  obtain ⟨z, hz⟩ : ∃ z, D.r.mapMatrix z = g.val := D.onto.comp_left.comp_left g.val
  obtain ⟨u, rfl⟩ : IsUnit z := by rw [isUnit_iff_isUnit_det, isUnit_iff, RingHom.map_det, hz]; exact g.det_ne_zero
  have := h.move u
  rw [show GeneralLinearGroup.map D.r u = g from Units.ext hz, ← e] at this
  exact ⟨_, this, _, inv_mem ⟨u, rfl⟩, rfl⟩

def rep (W : CoordinateSubspace₂ D.k N) : GL (Fin N) F := (exists_rep W).choose
theorem has_rep (W : CoordinateSubspace₂ D.k N) : D.Has (rep W) W := (exists_rep W).choose_spec.1
theorem rep_eq (h : W ∈ gr D.k N i) : ∃ u ∈ D.K N, rep W = u * D.uniformiserDiagonal₃ N i := mem_gr.1 h ▸ (exists_rep W).choose_spec.2
theorem rep_inj (h : (rep W)⁻¹ * rep W' ∈ D.K N) : W = W' := (has_rep W).unique (has_rep W') h
theorem rep_surj (le : i ≤ N) (h : u ∈ D.K N) : ∃ W ∈ gr D.k N i, (rep W)⁻¹ * (u * D.uniformiserDiagonal₃ N i) ∈ D.K N := by
  obtain ⟨Z, d, k⟩ := exists_finrank_eq_and_has_dia (D := D) le
  obtain ⟨z, e⟩ := inv_mem h
  have := k.move z
  rw [e, inv_inv] at this
  exact ⟨_, mem_gr.2 ((finrank_mv ..).trans d), (has_rep _).coset this⟩
theorem uniformiserDiagonal_zero₃ : D.uniformiserDiagonal₃ N 0 = 1 := Units.ext (by simp [val_uniformiserDiagonal])
theorem det_uniformiserDiagonal₂ (le : i ≤ N) : (D.uniformiserDiagonal₃ N i).val.det = D.π.val ^ i := by simp [val_uniformiserDiagonal, Finset.prod_ite, Fin.card_filter_val_lt, le]
theorem v_rep (h : W ∈ gr D.k N i) : D.v (rep W).val.det = exp (i : ℤ) := by
  obtain ⟨u, m, e⟩ := rep_eq h
  rw [e, Units.val_mul, det_mul, map_mul, (mem_K.1 m).2, det_uniformiserDiagonal₂ (le_of_gr h), map_pow, D.unif, ← WithZero.exp_nsmul]; simp

theorem Has.levi {g : GL (Fin n) F} {W} (h : D.Has g W) (c : Bool) : D.Has (levi (g, D.uniformiserDiagonal₃ 1 c.toNat)) (pr W c) := by
  have e (ξ t) : D.IsIntegralVector₉ (Fin.snoc ξ t ᵥ* (Cx.levi (g, D.uniformiserDiagonal₃ 1 c.toNat)).val) ↔ D.IsIntegralVector₉ (ξ ᵥ* g.val) ∧ if c then D.v t < 1 else D.v t ≤ 1 := by
    cases c <;> simp [IsIntegralVector₉, Fin.forall_fin_succ' (n := n), Cx.levi, blocks, vecMul, dotProduct, Fin.sum_univ_castSucc, val_uniformiserDiagonal, mul_le]
  refine ⟨forall_snoc.2 fun ξ t a => ?_, forall_snoc.2 fun z t => ?_⟩
  · obtain ⟨a, k⟩ := (e ..).1 a
    refine Fin.forall_fin_succ'.2 ⟨by simpa [IsIntegralVector₉] using h.int _ a, ?_⟩
    rw [Fin.snoc_last]; split_ifs at k; exacts [k.le, k]
  have d (x y : Fin n → D.k) (s t) : Fin.snoc x s ⬝ᵥ Fin.snoc y t = x ⬝ᵥ y + s * t := by simp [dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.comp_snoc, e, h.iff, ← D.ker, v_le, forall_snoc (n := n), snoc_mem_prodSubspace, d]
  refine ⟨fun ⟨a, k⟩ x s ⟨m, o⟩ => ?_, fun H => ⟨fun x m => by simpa [m] using H x 0, by simpa using H 0 1⟩⟩
  rcases o with rfl | rfl
  · simp [a x m, show D.r t = 0 from k]
  · simp [a x m]

theorem Has.apply {Φ : GL (Fin N) F → M} (hK : ∀ u ∈ D.K N, ∀ g, Φ (g * u) = Φ g) (h : D.Has g W) : Φ (rep W) = Φ g := by
  simpa using hK _ (h.coset (has_rep W)) g

theorem satake (b) {Φ : GL (Fin (n + 1)) F → M} (hK : ∀ u ∈ D.K _, ∀ g, Φ (g * u) = Φ g) (hU : ∀ w g, Φ (rad b w * g) = Φ g) (i) :
    ∑ W ∈ gr D.k (n + 1) (i + 1), Φ (rep W) =
      Nat.card D.k ^ (if b then n - i else 0) • ∑ W ∈ gr D.k n i, Φ (levi (rep W, D.uniformiserDiagonal₃ 1 1)) +
        Nat.card D.k ^ (if b then 0 else i + 1) • ∑ W ∈ gr D.k n (i + 1), Φ (levi (rep W, 1)) := by
  rw [sum_gr_succ b]
  · simp only [((has_rep _).levi _).apply hK, Bool.toNat_true, Bool.toNat_false, uniformiserDiagonal_zero₃]
  intro w W
  obtain ⟨w, rfl⟩ := D.onto.comp_left w
  rw [← map_rad', ((has_rep W).move _).apply hK, ← hU (D.ι ∘ w), map_rad', mul_inv_cancel_left]

theorem sum_one {Φ : GL (Fin 1) F → M} (hK : ∀ u ∈ D.K _, ∀ g, Φ (g * u) = Φ g) : ∑ W ∈ gr D.k 1 1, Φ (rep W) = Φ (D.uniformiserDiagonal₃ 1 1) := by
  obtain ⟨W, d, h⟩ := exists_finrank_eq_and_has_dia (D := D) (le_refl 1)
  have t {W : CoordinateSubspace₂ D.k 1} (d : finrank D.k W = 1) : W = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa)
  rw [Finset.sum_eq_single_of_mem W (mem_gr.2 d) fun Z m ne => (ne ((t (mem_gr.1 m)).trans (t d).symm)).elim, h.apply hK]

variable (D) in
def cnt (i : ℕ) (y : Matrix (Fin N) (Fin N) F) : ℕ := {W ∈ gr D.k N i | D.IsIntegralMatrix₁₅ (y * (rep W).val)}.card

theorem cnt_zero (h : ¬ D.IsIntegralMatrix₁₅ y) : D.cnt i y = 0 := by
  rw [cnt, Finset.filter_false_of_mem fun W _ a => h fun i => (has_rep W).int _ (a i)]; rfl
theorem cnt_eq (z : Matrix (Fin N) (Fin N) D.O) : D.cnt i (D.ι.mapMatrix z) = (gr D.k (N - (D.r.mapMatrix z).rank) i).card := by
  have := (D.r.mapMatrix z).mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fin_fun _)
  rw [Matrix.rank, ← Nat.eq_sub_of_add_eq' this, ← card_le, cnt]
  exact congrArg _ (Finset.filter_congr fun W _ => ⟨fun h x m => funext fun i => ((has_rep W).iff (z i)).1 (h i) x m,
    fun h i => ((has_rep W).iff (z i)).2 fun x m => congrFun (h m) i⟩)

theorem cnt_transpose : D.cnt i yᵀ = D.cnt i y := by
  by_cases h : D.IsIntegralMatrix₁₅ y
  · obtain ⟨z, rfl⟩ := h.lift
    rw [cnt_eq, ← rank_transpose]; exact cnt_eq zᵀ
  · rw [cnt_zero h, cnt_zero (intg_transpose_iff.not.2 h)]

theorem tamagawa (y : Matrix (Fin N) (Fin N) F) :
    ∑ i ∈ .range (N + 1), (-1 : ℤ) ^ i * Nat.card D.k ^ i.choose 2 * D.cnt i y = if D.IsIntegralMatrix₁₅ y ∧ D.v y.det = 1 then 1 else 0 := by
  by_cases h : D.IsIntegralMatrix₁₅ y
  swap; · simp [h, cnt_zero h]
  obtain ⟨z, rfl⟩ := h.lift
  simp only [cnt_eq, moebius (N.sub_le _)]
  refine if_congr ?_ rfl rfl
  have := (D.r.mapMatrix z).mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fin_fun _)
  rw [Matrix.rank, ← Nat.eq_sub_of_add_eq' this, and_iff_right h, ← RingHom.map_det, v_eq, RingHom.map_det, ← isUnit_iff_ne_zero,
    ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
  rfl

variable (D) in
def delta (y : Matrix (Fin N) (Fin N) F) : ℤ := if D.IsIntegralMatrix₁₅ y ∧ D.v y.det = 1 then 1 else 0
theorem delta_val (g : GL (Fin N) F) : D.delta g.val = if g ∈ D.K N then 1 else 0 := if_congr mem_K.symm rfl rfl
theorem delta_transpose : D.delta yᵀ = D.delta y := by simp [delta, intg_transpose_iff]

theorem delta_le (y : Matrix (Fin N) (Fin N) F) : ∑ W ∈ gr D.k N i, D.delta (y * (rep W).val) ≤ ∑ W ∈ gr D.k N i, D.delta (yᵀ * (rep W).val) := by
  by_cases h : y.det = 0
  · simp [delta, h]
  obtain ⟨g, rfl⟩ := (isUnit_iff_isUnit_det _).2 (Ne.isUnit h)
  simp only [← transpose_val, ← Units.val_mul, delta_val, Finset.sum_boole, Nat.cast_le]
  refine Finset.card_le_card_of_forall_subsingleton (fun _ _ => True) (fun W m => ?_) fun _ _ W ⟨m, _⟩ W' ⟨m', _⟩ => rep_inj ?_
  · obtain ⟨m, k⟩ := Finset.mem_filter.1 m
    obtain ⟨u, hu, e⟩ := rep_eq m
    obtain ⟨Z, a, c⟩ := rep_surj (le_of_gr m) (inv_mem (transpose_mem₂ k))
    rw [show tp (g * rep W) = D.uniformiserDiagonal₃ N i * tp u * tp g from Units.ext (by simp [e, val_uniformiserDiagonal])] at c
    exact ⟨Z, Finset.mem_filter.2 ⟨a, by convert mul_mem (inv_mem (transpose_mem₂ hu)) (inv_mem c) using 1; group⟩, trivial⟩
  · simpa [mul_assoc] using mul_mem (inv_mem (Finset.mem_filter.1 m).2) (Finset.mem_filter.1 m').2

theorem delta_comm (i j) (y : Matrix (Fin N) (Fin N) F) :
    ∑ W ∈ gr D.k N i, ∑ Z ∈ gr D.k N j, D.delta (y * (rep W).val * (rep Z).val) =
      ∑ W ∈ gr D.k N j, ∑ Z ∈ gr D.k N i, D.delta (y * (rep W).val * (rep Z).val) := by
  obtain l | le := lt_or_ge N i
  · simp [gr_big l]
  obtain ⟨R, hR⟩ : ∃ R : ℕ → End ℤ (Matrix (Fin N) (Fin N) F → ℤ), ∀ i φ y, R i φ y = ∑ W ∈ gr D.k N i, φ (y * (rep W).val) :=
    ⟨fun i => ∑ W ∈ gr D.k N i, .funLeft ℤ ℤ (· * (rep W).val), by simp⟩
  obtain ⟨L, hL⟩ : ∃ R : ℕ → End ℤ (Matrix (Fin N) (Fin N) F → ℤ), ∀ i φ y, R i φ y = ∑ W ∈ gr D.k N i, φ (yᵀ * (rep W).val)ᵀ :=
    ⟨fun i => ∑ W ∈ gr D.k N i, .funLeft ℤ ℤ fun y => (yᵀ * (rep W).val)ᵀ, by simp⟩
  let P (R : ℕ → End ℤ (Matrix (Fin N) (Fin N) F → ℤ)) := ∑ i ∈ .range (N + 1), ((-1 : ℤ) ^ i * Nat.card D.k ^ i.choose 2) • R i
  have hP (R φ y) : P R φ y = ∑ i ∈ .range (N + 1), (-1 : ℤ) ^ i * Nat.card D.k ^ i.choose 2 * R i φ y := by
    simp only [P, LinearMap.sum_apply, Finset.sum_apply]; rfl
  have cP {A : End ℤ _} {R : ℕ → End ℤ _} (h : ∀ i φ, R i (A φ) = A (R i φ)) (φ) : P R (A φ) = A (P R φ) := by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, h]
  clear_value P
  have c (i j φ) : R i (L j φ) = L j (R i φ) := by ext y; simp only [hR, hL]; rw [Finset.sum_comm]; simp [mul_assoc]
  let o (y : Matrix (Fin N) (Fin N) F) : ℤ := if D.IsIntegralMatrix₁₅ y then 1 else 0
  have Ro (i y) : R i o y = D.cnt i y := by rw [hR, Finset.sum_boole]; rfl
  have e1 (i) : L i o = R i o := by ext y; rw [Ro, ← cnt_transpose, ← Ro, hL, hR]; simp only [o, intg_transpose_iff]
  have e2 (i) : L i D.delta = R i D.delta := by ext y; simp only [hL, hR, delta_transpose]; exact (delta_le yᵀ).antisymm (delta_le y)
  have t : P R o = D.delta := by ext y; simp only [hP, Ro]; exact tamagawa y
  have t' : P L o = D.delta := by rw [← t]; ext y; simp only [hP, e1]
  have cL (j) := cP (A := R j) (R := L) fun i φ => (c j i φ).symm
  have key : P R (R j D.delta) = R j (P R D.delta) := by
    conv_lhs => rw [← t', ← cL, ← e1, cP fun i φ => (cL i φ).symm, cP fun i => c i j, t, e2, cL]
    congr 1; ext y; simp only [hP, e2]
  have z (i j : ℕ) (h : D.v y.det * exp (i : ℤ) * exp (j : ℤ) ≠ 1) : R i (R j D.delta) y = 0 := by
    simp only [hR]
    exact Finset.sum_eq_zero fun W a => Finset.sum_eq_zero fun Z c => if_neg fun e => h (by simpa only [det_mul, map_mul, v_rep a, v_rep c] using e.2)
  suffices R i (R j D.delta) y = R j (R i D.delta) y by simpa only [hR]
  by_cases h : D.v y.det * exp (i : ℤ) * exp (j : ℤ) = 1
  swap; · rw [z i j h, z j i (by rwa [mul_right_comm])]
  have ne (l : ℕ) (a : l ≠ i) : D.v y.det * exp (l : ℤ) * exp (j : ℤ) ≠ 1 := fun e => a <| Nat.cast_injective (R := ℤ) <| exp_injective <|
    mul_left_cancel₀ (left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h)) (mul_right_cancel₀ exp_ne_zero (e.trans h.symm))
  have := congrFun key y
  have m := Finset.mem_range_succ_iff.2 le
  rw [hP, Finset.sum_eq_single_of_mem i m fun l _ a => by rw [z l j (ne l a), mul_zero], hR j] at this
  simp only [hP] at this
  rw [Finset.sum_comm] at this
  simp only [← Finset.mul_sum, ← hR] at this
  rw [Finset.sum_eq_single_of_mem i m fun l _ a => by rw [z j l (by rw [mul_right_comm]; exact ne l a), mul_zero]] at this
  exact mul_left_cancel₀ (by simp [Nat.card_pos.ne']) this

theorem comm {Φ : GL (Fin N) F → M} (hK : ∀ u ∈ D.K N, ∀ g, Φ (g * u) = Φ g) (i j) :
    ∑ W ∈ gr D.k N i, ∑ Z ∈ gr D.k N j, Φ (rep W * rep Z) = ∑ W ∈ gr D.k N j, ∑ Z ∈ gr D.k N i, Φ (rep W * rep Z) := by
  let s (i j) : GL (Fin N) F ⧸ D.K N →₀ ℤ := ∑ W ∈ gr D.k N i, ∑ Z ∈ gr D.k N j, .single (QuotientGroup.mk (rep W * rep Z)) 1
  have : s i j = s j i := by
    ext g
    induction g using QuotientGroup.induction_on with | H g => ?_
    simpa only [s, Finsupp.finset_sum_apply, Finsupp.single_apply, eq_comm (b := QuotientGroup.mk g), QuotientGroup.eq, ← Units.val_mul, delta_val, mul_assoc]
      using delta_comm (D := D) i j g⁻¹.val
  have o (g : GL (Fin N) F) : Φ (QuotientGroup.mk g : _ ⧸ D.K N).out = Φ g := by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (D.K N) g; rw [e, hK _ u.2]
  simpa [s, o] using congrArg (Finsupp.linearCombination ℤ fun g => Φ g.out) this

end ArtinAllFields.Cx.HeckeOperators.Dvr
