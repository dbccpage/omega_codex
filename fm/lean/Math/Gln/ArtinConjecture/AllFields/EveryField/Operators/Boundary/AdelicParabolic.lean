import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Defs
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.AdelicParabolic
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.RelativePositions
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Bd
export ArtinAllFields.EF.Sh.Face (bl toBlockMatrix_apply diagonalBlocks_radical_mul_levi ad par_inj par_inv cell_mul emb_par leviPart_apply nat_levi part_rad part_levi inverseTranspose_unipotentRadical inverseTranspose_levi exists_rad_levi_iff split_spec
  split_eq split_mul_snd continuous_levi continuous_rad levi_mem_par rad_mem_par emb_levi emb_rad rad_add rad_neg)
namespace Md
export ArtinAllFields.Bd.Md (mem_lat cong_le_lat part_mem_lat eq_of_parts onLat onLat_apply onLat_congr onLat_out sum_onLat eventually_lat onLat_mem_coef coef_lattices nat_mem_iff)
open Matrix Ch ArtinAllFields.Cx Lc Topology
open Kron (IsTest IsDist)
open Zeta (lat)
variable {p q n n' N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S S' : Set (Pl K)} {b : Bool} {w w' : Fin n × Fin n' → Af K} {m m' : LA n n' K} {a x : GA K (n + n')}

theorem cast_ne (i : Fin n) (j : Fin n') : i.castAdd n' ≠ j.natAdd n ∧ j.natAdd n ≠ i.castAdd n' := by simp only [Ne, Fin.ext_iff]; simp; omega

theorem mem_cong_iff_block : a ∈ cong q K _ ↔ (∀ i j, bl a⁻¹ i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) ∧ ∀ i j (v : Pl K), ArtinSoluble.Z.K.Ad.val v ((bl a - 1) i j) ≤ v.valuation K q := by
  simp only [mem_cong, finSumFinEquiv.surjective.forall, toBlockMatrix_apply, Matrix.sub_apply, one_apply, Equiv.apply_eq_iff_eq]

theorem nat_cell : X.nat (cell X b w m) = rad b w * levi (m.map X.nat X.nat) := by rw [cell, map_mul, X.nat_nat, nat_levi]; rfl
theorem nat_par : X.nat (rad b w * levi m) = cell X b w (m.map X.nat X.nat) := by rw [map_mul, nat_levi]; rfl
theorem cell_zero : cell X b 0 m = levi m := by simp [cell]

theorem cell_inj (h : cell X b w m = cell X b w' m') : w = w' ∧ m = m' :=
  (par_inj (nat_cell.symm.trans ((congrArg X.nat h).trans nat_cell))).imp_right
    (((Function.Involutive.injective X.nat_nat).prodMap (Function.Involutive.injective X.nat_nat)) ·)

variable (X b w m) in
theorem cell_inv : ∃ w', (cell X b w m)⁻¹ = cell X b w' m⁻¹ :=
  ⟨-((ad b (m⁻¹.map X.nat X.nat)).val *ᵥ w), inv_eq_of_mul_eq_one_left (by rw [cell_mul, neg_add_cancel, inv_mul_cancel, cell_zero, map_one])⟩

theorem part_cell (T : Set (Pl K)) : part T (cell X b w m) = cell X b (idem T • w) (pm T m) := by
  rw [cell, map_mul, ← X.nat_part, part_rad, part_levi]; rfl

variable (X b n n') in
def adelicParabolic : Subgroup (GA K (n + n')) where
  carrier := {t | ∃ w m, t = cell X b w m}
  one_mem' := ⟨0, 1, by rw [cell_zero, map_one]⟩
  mul_mem' := by rintro _ _ ⟨w, m, rfl⟩ ⟨w', m', rfl⟩; exact ⟨_, _, cell_mul ..⟩
  inv_mem' := by rintro _ ⟨w, m, rfl⟩; exact (cell_inv X b w m).imp fun _ e => ⟨_, e⟩

theorem cell_mem : cell X b w m ∈ adelicParabolic n n' X b := ⟨w, m, rfl⟩
theorem part_mem_adelicParabolic (T : Set (Pl K)) (h : a ∈ adelicParabolic n n' X b) : part T a ∈ adelicParabolic n n' X b := by obtain ⟨w, m, rfl⟩ := h; exact ⟨_, _, part_cell T⟩

variable (X) in
theorem emb_eq_cell (γ : par (endSub n n' K b)) : ∃ w, X.emb γ.1 = cell X b w (X.emb (split b γ.1).2.1, X.emb (split b γ.1).2.2) :=
  ⟨_, (congrArg X.emb (split_spec γ.2)).symm.trans (emb_par ..)⟩

theorem emb_mem (γ : par (endSub n n' K b)) : X.emb γ.1 ∈ adelicParabolic n n' X b := (emb_eq_cell X γ).imp fun _ e => ⟨_, e⟩

theorem levi_mem_cong (h : m ∈ (cong q K n).prod (cong q K n')) : levi m ∈ cong q K _ := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 h
  rw [mem_cong] at h1 h2
  rw [mem_cong_iff_block, ← map_inv]
  simp only [Matrix.sub_apply, one_apply] at h1 h2 ⊢
  simp [-map_inv, -coe_units_inv, h1.1, h1.2, h2.1, h2.2]

theorem of_cell_mem_cong (h : cell X b w m ∈ cong q K _) : m ∈ (cong q K n).prod (cong q K n') := by
  rw [← nat_mem_iff (X := X), nat_cell, mem_cong_iff_block, par_inv] at h
  have e1 (w) (m : LA n n' K) (i j) : bl (rad b w * levi m) (.inl i) (.inl j) = m.1.val i j := congrFun₂ (diagonalBlocks_radical_mul_levi w m).1 i j
  have e2 (w) (m : LA n n' K) (i j) : bl (rad b w * levi m) (.inr i) (.inr j) = m.2.val i j := congrFun₂ (diagonalBlocks_radical_mul_levi w m).2 i j
  rw [Subgroup.mem_prod, ← nat_mem_iff (X := X) (g := m.1), ← nat_mem_iff (X := X) (g := m.2)]
  simp only [mem_cong]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro i j
  · have := h.1 (.inl i) (.inl j); rwa [e1] at this
  · simpa only [Matrix.sub_apply, e1, one_apply, Sum.inl.injEq, Prod.map_fst] using h.2 (.inl i) (.inl j)
  · have := h.1 (.inr i) (.inr j); rwa [e2] at this
  · simpa only [Matrix.sub_apply, e2, one_apply, Sum.inr.injEq, Prod.map_snd] using h.2 (.inr i) (.inr j)

variable (X b) in
theorem exists_lat (lev : IsLev p S') (x : GA K (n + n')) : ∃ w m, (cell X b w m)⁻¹ * x ∈ lat p _ S' := by
  obtain ⟨w, m, u, hu, e⟩ := Sh.Face.iwasawa_end b (X.nat x)
  refine ⟨w, m.map X.nat X.nat, ?_⟩
  rw [← X.nat_nat x, e, map_mul, nat_par, inv_mul_cancel_left]
  exact part_mem_cong_of_tame (fun v h k => h (lev.wild k)) (nat_mem_iff.2 hu)

theorem exists_cell_lat : (∃ w', (cell X b w m)⁻¹ * cell X b w' m' ∈ lat p _ S') ↔ m.1⁻¹ * m'.1 ∈ lat p n S' ∧ m.2⁻¹ * m'.2 ∈ lat p n' S' := by
  refine ⟨fun ⟨w', h⟩ => ?_, fun h => ⟨w, ?_⟩⟩
  · obtain ⟨z, e⟩ := cell_inv X b w m
    rw [e, cell_mul, mem_lat, part_cell] at h
    exact of_cell_mem_cong h
  · rw [show (cell X b w m)⁻¹ * cell X b w m' = levi (m⁻¹ * m') by simp [cell, mul_assoc], mem_lat, part_levi]
    exact levi_mem_cong h

theorem over_cell : Over X S' b (cell X b w m) m := ⟨w, 1, one_mem _, by simp⟩

theorem over_left (w) (t : LA n n' K) (h : Over X S' b a m) : Over X S' b (cell X b w t * a) (t * m) := by
  obtain ⟨w', u, hu, rfl⟩ := h
  rw [← mul_assoc, cell_mul]; exact ⟨_, u, hu, rfl⟩

theorem over_act (γ : par (endSub n n' K b)) (h : Over X S' b a m) :
    Over X S' b ((X.emb γ.1)⁻¹ * a) ((X.emb (split b γ.1).2.1, X.emb (split b γ.1).2.2)⁻¹ * m) := by
  obtain ⟨w, e⟩ := emb_eq_cell X γ
  rw [e, (cell_inv X b w _).choose_spec]; exact over_left _ _ h

theorem over_right {u} (hu : u ∈ cong p K _) (h : Over X S' b a m) : Over X S' b (a * part S'ᶜ u) m := by
  obtain ⟨w, u', hu', rfl⟩ := h
  exact ⟨w, _, mul_mem hu' hu, by rw [map_mul, mul_assoc]⟩

theorem over_unique (h : Over X S' b a m) (h' : Over X S' b a m') : ∃ u ∈ (cong p K n).prod (cong p K n'), m' = m * pm S'ᶜ u := by
  obtain ⟨w, u, hu, rfl⟩ := h
  obtain ⟨w', u', hu', e⟩ := h'
  obtain ⟨z, ez⟩ := cell_inv X b w m
  rw [← mul_inv_eq_iff_eq_mul, mul_assoc, ← eq_inv_mul_iff_mul_eq, ez, cell_mul, ← map_inv, ← map_mul] at e
  refine ⟨_, of_cell_mem_cong (e ▸ part_mem_cong S'ᶜ (mul_mem hu (inv_mem hu'))), ?_⟩
  have := congrArg (part S'ᶜ) e
  rw [part_part, Set.inter_self, e, part_cell] at this
  rw [← (cell_inj this).2, mul_inv_cancel_left]

theorem over_of_parts (e : part S' a = part S' (cell X b w m)) (h : (cell X b w' m')⁻¹ * a ∈ lat p _ S') : Over X S' b a (pm S' m * pm S'ᶜ m') := by
  convert over_right (mem_lat.1 h) (over_left (idem S' • w) (pm S' m) (over_cell (X := X) (b := b) (S' := S') (w := idem S'ᶜ • w') (m := pm S'ᶜ m'))) using 1
  rw [← part_cell, ← part_cell]
  apply eq_of_parts S' <;> simp [part_part, e]

theorem over_mix (h : (cell X b w m)⁻¹ * x ∈ lat p _ S') : Over X S' b (mix S' (levi m, x)) m := by
  simpa only [leviPart_apply, Prod.mk_mul_mk, part_mul_compl] using over_of_parts (X := X) (b := b) (S' := S') (a := mix S' (levi m, x)) (w := 0) (m := m)
    (w' := w) (m' := m) (by simp [cell_zero, mix_eq, part_part]) (by simpa [mem_lat, mix_eq, part_part] using h)

theorem exists_over (lev : IsLev p S') : (∃ m, Over X S' b a m) ↔ part S' a ∈ adelicParabolic n n' X b := by
  refine ⟨fun ⟨m, w, u, _, e⟩ => by simpa [e, part_part] using part_mem_adelicParabolic S' (cell_mem (X := X) (b := b) (w := w) (m := m)), fun ⟨w, m, e⟩ => ?_⟩
  obtain ⟨w', m', h⟩ := exists_lat X b lev a
  exact ⟨_, over_of_parts (w := w) (m := m) (by simp [← e, part_part]) h⟩

theorem exists_over_left (h : x ∈ adelicParabolic n n' X b) : (∃ m, Over X S' b (x * a) m) ↔ ∃ m, Over X S' b a m :=
  have k {x a} (h : x ∈ adelicParabolic n n' X b) : (∃ m, Over X S' b a m) → ∃ m, Over X S' b (x * a) m := by
    obtain ⟨w, t, rfl⟩ := h; exact fun ⟨m, h⟩ => ⟨_, over_left w t h⟩
  ⟨fun e => by simpa using k (inv_mem h) e, k h⟩

variable (p S') in
def IsUnr (k : LA n n' K → W) : Prop := ∀ u ∈ (cong p K n).prod (cong p K n'), ∀ m, k (m * pm S'ᶜ u) = k m

variable {k : LA n n' K → W}

theorem infl_of_not (h : ¬ ∃ m, Over X S' b a m) : infl X S' b k x a = 0 := dif_neg h
theorem infl_off (h : x⁻¹ * a ∉ lat p _ S') : infl X S' b k x a = 0 := by simp [infl, h]

theorem infl_congr (h : x⁻¹ * a ∈ lat p _ S') : infl X S' b k x = infl X S' b k a := by
  ext y; simp only [infl, ← QuotientGroup.eq, QuotientGroup.eq.2 h]

theorem infl_eq (hk : IsUnr p S' k) (h : Over X S' b a m) : infl X S' b k x a = if x⁻¹ * a ∈ lat p _ S' then k m else 0 := by
  have ex : ∃ m, Over X S' b a m := ⟨m, h⟩
  obtain ⟨u, hu, e⟩ := over_unique h ex.choose_spec
  rw [infl, dif_pos ex, e, hk u hu]

theorem infl_left (hk : IsUnr p S' k) (w t) :
    (fun a => infl X S' b k x (cell X b w t * a)) = infl X S' b (fun m => k (t * m)) ((cell X b w t)⁻¹ * x) := by
  ext a
  by_cases h : ∃ m, Over X S' b a m
  · obtain ⟨m, h⟩ := h
    rw [infl_eq hk (over_left w t h), infl_eq (fun u hu m => by simp only [← mul_assoc, hk u hu]) h, _root_.mul_inv_rev, inv_inv, mul_assoc]
  · rw [infl_of_not h, infl_of_not (mt (exists_over_left cell_mem).1 h)]

theorem infl_right {u} (hu : u ∈ cong p K _) : infl X S' b k x (a * part S'ᶜ u) = infl X S' b k x a := by
  have (m : LA n n' K) : Over X S' b (a * part S'ᶜ u) m ↔ Over X S' b a m := ⟨fun h => by simpa using over_right (inv_mem hu) h, over_right hu⟩
  simp only [infl, ← mul_assoc, mul_mem_cancel_right (cong_le_lat (S' := S') (part_mem_cong S'ᶜ hu))]
  exact congrArg (fun P : LA n n' K → Prop => if h : ∃ m, P m then if x⁻¹ * a ∈ lat p _ S' then k h.choose else 0 else 0) (funext fun m => propext (this m))

theorem onLat_infl : onLat p S' a (infl X S' b k x) = if a⁻¹ * x ∈ lat p _ S' then infl X S' b k x else 0 := by
  ext y
  rw [onLat_apply, ite_apply]
  by_cases h : x⁻¹ * y ∈ lat p _ S'
  · simp only [← QuotientGroup.eq, QuotientGroup.eq.2 h, Pi.zero_apply]
  · simp [infl_off h]

theorem mk_mix (g x : GA K N) : ((mix S' (g, x) : GA K N) : GA K N ⧸ lat p N S') = x := QuotientGroup.eq.2 (by simp [mem_lat, mix_eq, part_part])

theorem count_infl [Fact p.Prime] [Algebra ℤ_[p] R] (hk : IsUnr p S' k) (m) :
    count R X S' b (infl X S' b k x) m = if ∃ w, x⁻¹ * cell X b w m ∈ lat p _ S' then (tw R X b m).val • k m else 0 := by
  rw [count, finsum_eq_single _ (x : GA K _ ⧸ lat p _ S') fun L h => by
    rw [infl_off (by rwa [← QuotientGroup.eq, mk_mix, QuotientGroup.out_eq', eq_comm]), finsum_zero], finsum_eq_if]
  by_cases h : ∃ w, x⁻¹ * cell X b w m ∈ lat p _ S'
  · obtain ⟨w, e⟩ := h.imp fun w e => (QuotientGroup.eq.2 e).symm
    rw [if_pos h, if_pos ⟨w, e⟩, infl_eq hk (over_mix (QuotientGroup.eq.1 (e.trans (QuotientGroup.out_eq' _).symm))),
      if_pos (by rw [← QuotientGroup.eq, mk_mix, QuotientGroup.out_eq'])]
  · rw [if_neg h, if_neg fun ⟨w, e⟩ => h ⟨w, QuotientGroup.eq.1 e.symm⟩, smul_zero]

theorem loc_end (v : Pl K) : X.loc (endSub n n' K b) v = endSub n n' _ (if v ∈ X.P then !b else b) := by
  rw [← Sh.Face.baseChange_endSub (K := K) (k := v.adicCompletion K), Side.loc]
  split_ifs
  · rw [← Sh.Face.ann_end]
    exact congrArg (fun s => Submodule.span _ (_ '' s)) (Set.ext fun ξ => by simp [EndAndLeviPositions.mem_ann, dotProduct_comm])
  · rfl

def Ent {B : Type} [Zero B] (b : Bool) (y : Matrix (Fin (n + n')) (Fin (n + n')) B) : Prop :=
  ∀ i : Fin n × Fin n', (if b then y (i.2.natAdd n) (i.1.castAdd n') else y (i.1.castAdd n') (i.2.natAdd n)) = 0

theorem ent_iff {B : Type} [CommRing B] (b) {g : GL (Fin (n + n')) B} : (∃ w m, g = rad b w * levi m) ↔ Ent b g.val := by
  rw [exists_rad_levi_iff]
  cases b
  exacts [⟨fun h i => congrFun₂ h i.1 i.2, fun h => Matrix.ext fun i j => h (i, j)⟩, ⟨fun h i => congrFun₂ h i.2 i.1, fun h => Matrix.ext fun i j => h (j, i)⟩]

theorem mem_tri {y : Mat K (n + n') (n + n')} : y ∈ tri n n' X b ↔ ∀ v, Ent (if v ∈ X.P then !b else b) (y.map (ev v)) := by
  have key {k : Type} [Field k] (b) (y : Matrix (Fin (n + n')) (Fin (n + n')) k) : (∀ x ∈ endSub n n' k b, y *ᵥ x ∈ endSub n n' k b) ↔ Ent b y := by
    have e (x : Fin (n + n') → k) : Sh.Face.sp x = (fun i => x (.castAdd n' i), fun i => x (.natAdd n i)) := rfl
    simp only [Sh.Face.mem_endSub, Ent, e, funext_iff, Pi.zero_apply, Prod.forall]
    cases b <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
      refine ⟨fun h i j => ?_, fun h x hx => by simp [mulVec, dotProduct, Fin.sum_univ_add, h, hx]⟩
    · simpa using h (Pi.single (j.natAdd n) 1) (by simp [cast_ne]) i
    · simpa using h (Pi.single (i.castAdd n') 1) (by simp [cast_ne]) j
  simp only [tri, Side.Stable, Set.mem_setOf_eq, loc_end, key, Set.mem_univ, true_imp_iff]

theorem isClosed_tri : IsClosed (tri n n' X b) := by
  rw [show tri n n' X b = {y | _} from Set.ext fun y => mem_tri]
  simp only [Ent, Set.setOf_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun i => isClosed_eq (.if_const _ ((ArtinSoluble.Z.K.Ad.continuous_ev v).comp (continuous_id.matrix_elem _ _))
    ((ArtinSoluble.Z.K.Ad.continuous_ev v).comp (continuous_id.matrix_elem _ _))) continuous_const

theorem val_mem_tri : a.val ∈ tri n n' X b ↔ a ∈ adelicParabolic n n' X b := by
  have k {B : Type} [CommRing B] (b) (g : GL (Fin (n + n')) B) (h : Ent b g.val) : Ent (!b) (inverseTranspose₇ g).val := by
    obtain ⟨w, m, rfl⟩ := (ent_iff b).2 h
    exact (ent_iff _).1 ⟨_, _, by rw [map_mul, inverseTranspose_unipotentRadical, inverseTranspose_levi]⟩
  have e : a ∈ adelicParabolic n n' X b ↔ Ent b (X.nat a).val := Iff.trans
    ⟨fun ⟨w, m, e⟩ => ⟨w, _, e ▸ nat_cell⟩, fun ⟨w, m, e⟩ => ⟨w, _, by rw [← X.nat_nat a, e, nat_par]⟩⟩ (ent_iff b)
  have e' (g : GA K (n + n')) : Ent b g.val ↔ ∀ v, Ent b (evG v g).val := by
    simp only [Ent, val_evalGL, map_apply, ← apply_ite (ev _)]
    exact ⟨fun h v i => by rw [h, map_zero], fun h i => ArtinSoluble.Z.K.Ad.ev_ext (h · i)⟩
  rw [e, e', mem_tri]
  refine forall_congr' fun v => ?_
  rw [evalGL_nat, ← val_evalGL]
  split_ifs
  · exact ⟨fun h => by simpa using k _ _ h, fun h => by simpa using k _ _ h⟩
  · rfl

section
variable (y : LeviMatrix₃ n n' K) (z : Fin n × Fin n' → Af K) (i i' : Fin n) (j j' : Fin n')

theorem radMat_eq : radMat b z = (rad b z).val := rfl
@[simp] theorem blockMat_cc : blockMat X b y z (i.castAdd n') (i'.castAdd n') = y.1 i i' := by cases b <;> simp [blockMat, radMat, blk, one_apply]
@[simp] theorem blockMat_natAdd_natAdd₂ : blockMat X b y z (j.natAdd n) (j'.natAdd n) = y.2 j j' := by cases b <;> simp [blockMat, radMat, blk, one_apply]

@[simp] theorem blockMat_cl : blockMat X b y z (i.castAdd n') (j.natAdd n) = idem (if b then X.Pᶜ else X.P) * z (i, j) := by
  cases b <;> simp [blockMat, radMat, blk, cast_ne]

@[simp] theorem blockMat_lc : blockMat X b y z (j.natAdd n) (i.castAdd n') = idem (if b then X.P else X.Pᶜ) * z (i, j) := by
  cases b <;> simp [blockMat, radMat, blk, cast_ne]

def unblock (y : Mat K (n + n') (n + n')) : LeviMatrix₃ n n' K × (Fin n × Fin n' → Af K) :=
  ((y.submatrix (Fin.castAdd n') (Fin.castAdd n'), y.submatrix (Fin.natAdd n) (Fin.natAdd n)),
    fun i => y (i.1.castAdd n') (i.2.natAdd n) + y (i.2.natAdd n) (i.1.castAdd n'))

@[simp] theorem unblock_blockMat : unblock (blockMat X b y z) = (y, z) :=
  Prod.ext (Prod.ext (Matrix.ext (by simp [unblock])) (Matrix.ext (by simp [unblock])))
    (funext fun i => by cases b <;> simp [unblock, ← add_mul, idem_compl])

theorem blockMat_mem : blockMat X b y z ∈ tri n n' X b :=
  mem_tri.2 fun v i => by by_cases h : v ∈ X.P <;> cases b <;> simp [h, ArtinSoluble.Z.K.Ad.ev_idem]
end

theorem blockMat_unblock {y} (hy : y ∈ tri n n' X b) : blockMat X b (unblock y).1 (unblock y).2 = y := mat_ext fun v => by
  have := mem_tri.1 hy v
  by_cases h : v ∈ X.P <;> cases b <;> simp [h, Ent] at this <;> simp [← Matrix.ext_iff, Fin.forall_fin_add, unblock, h, ArtinSoluble.Z.K.Ad.ev_idem, this]

theorem tri_eq_range : tri n n' X b = .range fun x : LeviMatrix₃ n n' K × _ => blockMat X b x.1 x.2 :=
  subset_antisymm (fun _ h => ⟨_, blockMat_unblock h⟩) (Set.range_subset_iff.2 fun _ => blockMat_mem _ _)

@[fun_prop] theorem continuous_unblock : Continuous (unblock (n := n) (n' := n') (K := K)) :=
  ((continuous_id.matrix_submatrix _ _).prodMk (continuous_id.matrix_submatrix _ _)).prodMk
    (continuous_pi fun _ => (continuous_id.matrix_elem _ _).add (continuous_id.matrix_elem _ _))

theorem isClosedEmbedding_blockMat : IsClosedEmbedding fun x : LeviMatrix₃ n n' K × _ => blockMat X b x.1 x.2 :=
  Function.LeftInverse.isClosedEmbedding (f := unblock) (fun _ => unblock_blockMat _ _) continuous_unblock <| continuous_matrix <| by
    simp only [Fin.forall_fin_add, blockMat_cc, blockMat_cl, blockMat_lc, blockMat_natAdd_natAdd₂]
    exact ⟨fun i => ⟨continuous_fst.fst.matrix_elem i, fun _ => by fun_prop⟩, fun i => ⟨fun _ => by fun_prop, continuous_fst.snd.matrix_elem i⟩⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {O Z U V : Set Y} {μ : Set Y → R}

theorem exists_extend [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (op : IsOpen O) {f : Z → W} (s : IsSch (Subtype.val ⁻¹' O) f) {M : Submodule R W} (m : ∀ y, f y ∈ M) :
    ∃ g : Y → W, IsSch O g ∧ (∀ y, g y ∈ M) ∧ ∀ y : Z, g y = f y := by
  refine s.induction (P := fun f => ∃ g : Y → W, IsSch O g ∧ (∀ y, g y ∈ M) ∧ ∀ y : Z, g y = f y) ⟨_, .zero, by simp⟩
    (fun _ _ ⟨g, s, m, e⟩ ⟨g', s', m', e'⟩ => ⟨_, s.add s', fun y => add_mem (m y) (m' y), by simp [e, e']⟩) fun U x t => ?_
  obtain ⟨O', o, rfl⟩ := isOpen_induced_iff.1 t.2
  choose V tV mV using fun y : ↥(O ∩ O') => Kron.exists_test ((op.inter o).mem_nhds y.2)
  obtain ⟨T, hT⟩ := (t.1.image continuous_subtype_val).elim_finite_subcover V (fun y => (tV y).2)
    (Set.image_subset_iff.2 fun y h => Set.mem_iUnion.2 ⟨⟨y, t.3 h, h⟩, mV _⟩)
  have t := IsTest.biUnion (s := T) fun y _ => tV y
  exact ⟨_, .ite ⟨t.1, t.2, fun _ h => (t.3 h).1⟩ (f x), fun y => by split_ifs <;> simp [m], fun y => if_congr ⟨fun h => (t.3 h).2, fun h => hT ⟨y, h, rfl⟩⟩ rfl rfl⟩

variable (d : IsDist O μ) (su : ∀ U, IsTest O U → Disjoint U Z → μ U = 0)
include d su

theorem onClosed_eq (t : IsTest O U) (e : U ∩ Z = V ∩ Z) : onClosed O Z μ V = μ U := by
  have ex : ∃ U, IsTest O U ∧ U ∩ Z = V ∩ Z := ⟨U, t, e⟩
  have key {U U'} (t : IsTest O U) (t' : IsTest O U') (e : U ∩ Z = U' ∩ Z) : μ U = μ (U ∩ U') := by
    rw [← d.inter_add_diff t t'.isClopen, su _ (t.diff t'.isClopen) (Set.disjoint_left.2 fun y h z => h.2 (e.le ⟨h.1, z⟩).1), add_zero]
  obtain ⟨t', e'⟩ := ex.choose_spec
  rw [onClosed, dif_pos ex, key t t' (e.trans e'.symm), key t' t (e'.trans e.symm), Set.inter_comm]

theorem integ_onClosed {f g : Y → W} (s : IsSch O g) (e : Z.EqOn g f) : integ (onClosed O Z μ) f = integ μ g := finsum_congr fun w => by
  by_cases h : w = 0
  · simp [h]
  · rw [onClosed_eq d su (s.fibre h) (by rw [Set.inter_comm, e.inter_preimage_eq, Set.inter_comm])]

end ArtinAllFields.EF.Op.Bd.Md
