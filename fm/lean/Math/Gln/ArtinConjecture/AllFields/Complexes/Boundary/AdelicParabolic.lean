import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Blocks
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions.Ends
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
noncomputable section
open scoped Classical
namespace ArtinAllFields.Bd.Md
open Matrix Ch ArtinAllFields.Cx Lc Topology
open Blk (pm)
open Kron (IsTest IsDist)
open Zeta (lat)
variable {p q n N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S S' : Set (Pl K)} {b : Bool} {w w' : Fin n → Af K} {m m' : LA n K} {a x : GA K (n + 1)}

theorem mem_lat {l : GA K N} : l ∈ lat p N S' ↔ part S'ᶜ l ∈ cong p K N := .rfl
theorem cong_le_lat : cong p K N ≤ lat p N S' := fun _ => part_mem_cong _

theorem part_mem_lat (le : S ⊆ S') (g : GA K N) : part S g ∈ lat p N S' := by
  rw [mem_lat, part_part, (Set.disjoint_compl_left_iff_subset.2 le).inter_eq, part_empty]; exact one_mem _

theorem eq_of_parts (T : Set (Pl K)) {g h : GA K N} (e : part T g = part T h) (e' : part Tᶜ g = part Tᶜ h) : g = h := by
  rw [← part_mul_compl T g, e, e', part_mul_compl]

variable (p S') in
def onLat (x : GA K N) (f : GA K N → W) : GA K N → W := {a | x⁻¹ * a ∈ lat p N S'}.indicator f

theorem onLat_apply (x a : GA K N) (f : GA K N → W) : onLat p S' x f a = if x⁻¹ * a ∈ lat p N S' then f a else 0 := Set.indicator_apply ..

theorem onLat_congr {x y : GA K N} (h : x⁻¹ * y ∈ lat p N S') (f : GA K N → W) : onLat p S' x f = onLat p S' y f := by
  simp only [onLat, ← QuotientGroup.eq, QuotientGroup.eq.2 h]

theorem onLat_out (L : GA K N ⧸ lat p N S') (a : GA K N) (f : GA K N → W) : onLat p S' L.out f a = if L = a then f a else 0 := by
  simp only [onLat_apply, ← QuotientGroup.eq, QuotientGroup.out_eq']

theorem sum_onLat {f : GA K N → W} {T : Finset (GA K N ⧸ lat p N S')} (h : ∀ a : GA K N, ↑a ∉ T → f a = 0) : ∑ L ∈ T, onLat p S' L.out f = f := by
  ext a; simpa [onLat_out, eq_comm] using h a

theorem eventually_lat [Fact p.Prime] (x : GA K N) : ∀ᶠ t in 𝓝 1, ∀ a, x⁻¹ * (t * a) ∈ lat p N S' ↔ x⁻¹ * a ∈ lat p N S' := by
  filter_upwards [(IsTopologicalGroup.continuous_conj x⁻¹).tendsto' 1 1 (by simp) ((isOpen_cong (p := p)).mem_nhds (one_mem _))] with t h a
  simpa [mul_assoc] using mul_mem_cancel_left (y := x⁻¹ * a) (cong_le_lat (S' := S') h)

theorem onLat_mem_coef [Fact p.Prime] (le : S ⊆ S') {π : Submodule R (GA K N → W)} {f} (h : f ∈ coef S (cong p K N) π) (x) :
    onLat p S' x f ∈ coef S (cong p K N) π := by
  rw [show onLat p S' x f = _ from funext (onLat_apply x · f)]
  refine coef_pointwise h (fun a w => if x⁻¹ * a ∈ lat p N S' then w else 0) (by simp) (fun u m a => ?_)
    ((eventually_lat (p := p) (S' := S') x).mono fun t e a => by simp only [e]) fun y g m => ?_
  · simp only [← mul_assoc, mul_mem_cancel_right (cong_le_lat (S' := S') (part_mem_cong Sᶜ m))]
  · simp only [← mul_assoc, mul_mem_cancel_right (part_mem_lat (p := p) le _)]
    split_ifs; exacts [m, π.zero_mem]

theorem coef_lattices [Fact p.Prime] (le : S ⊆ S') {π : Submodule R (GA K N → W)} {U f} (h : f ∈ coef S U π) :
    ∃ T : Finset (GA K N ⧸ lat p N S'), ∀ a : GA K N, ↑a ∉ T → f a = 0 := by
  obtain ⟨T, hT⟩ := coef_finite h (isOpen_cong (p := p))
  refine ⟨T.image (↑), fun a => not_imp_comm.1 fun ne => Finset.mem_image.2 ((hT a ne).imp fun t => And.imp_right fun e => QuotientGroup.eq.2 ?_)⟩
  rw [← part_mul_compl Sᶜ a, compl_compl, ← mul_assoc]
  exact mul_mem (cong_le_lat e) (part_mem_lat le _)

theorem nat_cell : X.nat (X.cell b w m) = rad b w * levi (m.map X.nat X.nat) := by rw [Side.cell, map_mul, X.nat_nat, nat_levi]; rfl
theorem nat_par : X.nat (rad b w * levi m) = X.cell b w (m.map X.nat X.nat) := by rw [map_mul, nat_levi]; rfl
theorem cell_zero : X.cell b 0 m = levi m := by simp [Side.cell]

theorem cell_inj (h : X.cell b w m = X.cell b w' m') : w = w' ∧ m = m' :=
  (Blk.par_inj (nat_cell.symm.trans ((congrArg X.nat h).trans nat_cell))).imp_right
    (((Function.Involutive.injective X.nat_nat).prodMap (Function.Involutive.injective X.nat_nat)) ·)

variable (X b w m) in
theorem cell_inv : ∃ w', (X.cell b w m)⁻¹ = X.cell b w' m⁻¹ :=
  ⟨-((Blk.ad b (m⁻¹.map X.nat X.nat)).val *ᵥ w), inv_eq_of_mul_eq_one_left (by rw [Blk.cell_mul, neg_add_cancel, inv_mul_cancel, cell_zero, map_one])⟩

theorem part_cell (T : Set (Pl K)) : part T (X.cell b w m) = X.cell b (idem T • w) (pm T m) := by
  rw [Side.cell, map_mul, ← X.nat_part, part_rad, part_levi]; rfl

variable (X b n) in
def adelicParabolic₂ : Subgroup (GA K (n + 1)) where
  carrier := {t | ∃ w m, t = X.cell b w m}
  one_mem' := ⟨0, 1, by rw [cell_zero, map_one]⟩
  mul_mem' := by rintro _ _ ⟨w, m, rfl⟩ ⟨w', m', rfl⟩; exact ⟨_, _, Blk.cell_mul ..⟩
  inv_mem' := by rintro _ ⟨w, m, rfl⟩; exact (cell_inv X b w m).imp fun _ e => ⟨_, e⟩

theorem cell_mem : X.cell b w m ∈ adelicParabolic₂ n X b := ⟨w, m, rfl⟩
theorem part_mem_adelicParabolic₂ (T : Set (Pl K)) (h : a ∈ adelicParabolic₂ n X b) : part T a ∈ adelicParabolic₂ n X b := by obtain ⟨w, m, rfl⟩ := h; exact ⟨_, _, part_cell T⟩

variable (X) in
theorem emb_eq_cell (γ : par (endSub n K b)) : ∃ w, X.emb γ.1 = X.cell b w (X.emb (split b γ.1).2.1, X.emb (split b γ.1).2.2) :=
  ⟨_, (congrArg X.emb (split_spec γ.2)).symm.trans (Blk.emb_par ..)⟩

theorem emb_mem (γ : par (endSub n K b)) : X.emb γ.1 ∈ adelicParabolic₂ n X b := (emb_eq_cell X γ).imp fun _ e => ⟨_, e⟩

theorem nat_mem_iff {g : GA K N} : X.nat g ∈ cong q K N ↔ g ∈ cong q K N :=
  have k {g : GA K N} (h : g ∈ cong q K N) : X.nat g ∈ cong q K N := mix_mem_cong X.P (contra_mem_cong h) h
  ⟨fun h => X.nat_nat g ▸ k h, k⟩

theorem levi_mem_cong (h : m ∈ (cong q K n).prod (cong q K 1)) : levi m ∈ cong q K _ := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 h
  rw [mem_cong] at h1 h2 ⊢
  rw [← map_inv]
  simp only [Matrix.sub_apply, one_apply] at h1 h2 ⊢
  have := h2.2 0 0
  rw [if_pos rfl] at this
  simp [-map_inv, -coe_units_inv, Fin.forall_fin_succ', h1.1, h1.2, h2.1, this, (Fin.castSucc_ne_last _).symm]

theorem of_cell_mem_cong (h : X.cell b w m ∈ cong q K _) : m ∈ (cong q K n).prod (cong q K 1) := by
  rw [← nat_mem_iff (X := X), nat_cell, mem_cong, Blk.par_inv] at h
  have e1 (w) (m : LA n K) (i j : Fin n) : (rad b w * levi m).val i.castSucc j.castSucc = m.1.val i j := congrFun₂ (Blk.blocks_rad_mul_levi_diagonal w m).1 i j
  have e2 (w) (m : LA n K) : (rad b w * levi m).val (.last n) (.last n) = m.2.val 0 0 := congrFun₂ (Blk.blocks_rad_mul_levi_diagonal w m).2 0 0
  rw [Subgroup.mem_prod, ← nat_mem_iff (X := X) (g := m.1), ← nat_mem_iff (X := X) (g := m.2)]
  simp only [mem_cong, Fin.forall_fin_one]
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, ?_, ?_⟩
  · have := h.1 i.castSucc j.castSucc; rwa [e1] at this
  · simpa only [Matrix.sub_apply, e1, one_apply, Fin.castSucc_inj, Prod.map_fst] using h.2 i.castSucc j.castSucc
  · have := h.1 (.last n) (.last n); rwa [e2] at this
  · simpa only [Matrix.sub_apply, e2, one_apply_eq, Prod.map_snd] using h.2 (.last n) (.last n)

variable (X b) in
theorem exists_lat (lev : IsLev p S') (x : GA K (n + 1)) : ∃ w m, (X.cell b w m)⁻¹ * x ∈ lat p _ S' := by
  obtain ⟨w, m, u, hu, e⟩ := EndAndLeviPositions.iwasawa_end b (X.nat x)
  refine ⟨w, m.map X.nat X.nat, ?_⟩
  rw [← X.nat_nat x, e, map_mul, nat_par, inv_mul_cancel_left]
  exact part_mem_cong_of_tame (fun v h k => h (lev.wild k)) (nat_mem_iff.2 hu)

theorem exists_cell_lat : (∃ w', (X.cell b w m)⁻¹ * X.cell b w' m' ∈ lat p _ S') ↔ m.1⁻¹ * m'.1 ∈ lat p n S' ∧ m.2⁻¹ * m'.2 ∈ lat p 1 S' := by
  refine ⟨fun ⟨w', h⟩ => ?_, fun h => ⟨w, ?_⟩⟩
  · obtain ⟨z, e⟩ := cell_inv X b w m
    rw [e, Blk.cell_mul, mem_lat, part_cell] at h
    exact of_cell_mem_cong h
  · rw [show (X.cell b w m)⁻¹ * X.cell b w m' = levi (m⁻¹ * m') by simp [Side.cell, mul_assoc], mem_lat, part_levi]
    exact levi_mem_cong h

theorem over_cell : Over X S' b (X.cell b w m) m := ⟨w, 1, one_mem _, by simp⟩

theorem over_left (w) (t : LA n K) (h : Over X S' b a m) : Over X S' b (X.cell b w t * a) (t * m) := by
  obtain ⟨w', u, hu, rfl⟩ := h
  rw [← mul_assoc, Blk.cell_mul]; exact ⟨_, u, hu, rfl⟩

theorem over_act (γ : par (endSub n K b)) (h : Over X S' b a m) :
    Over X S' b ((X.emb γ.1)⁻¹ * a) ((X.emb (split b γ.1).2.1, X.emb (split b γ.1).2.2)⁻¹ * m) := by
  obtain ⟨w, e⟩ := emb_eq_cell X γ
  rw [e, (cell_inv X b w _).choose_spec]; exact over_left _ _ h

theorem over_right {u} (hu : u ∈ cong p K _) (h : Over X S' b a m) : Over X S' b (a * part S'ᶜ u) m := by
  obtain ⟨w, u', hu', rfl⟩ := h
  exact ⟨w, _, mul_mem hu' hu, by rw [map_mul, mul_assoc]⟩

theorem over_unique (h : Over X S' b a m) (h' : Over X S' b a m') : ∃ u ∈ (cong p K n).prod (cong p K 1), m' = m * pm S'ᶜ u := by
  obtain ⟨w, u, hu, rfl⟩ := h
  obtain ⟨w', u', hu', e⟩ := h'
  obtain ⟨z, ez⟩ := cell_inv X b w m
  rw [← mul_inv_eq_iff_eq_mul, mul_assoc, ← eq_inv_mul_iff_mul_eq, ez, Blk.cell_mul, ← map_inv, ← map_mul] at e
  refine ⟨_, of_cell_mem_cong (e ▸ part_mem_cong S'ᶜ (mul_mem hu (inv_mem hu'))), ?_⟩
  have := congrArg (part S'ᶜ) e
  rw [part_part, Set.inter_self, e, part_cell] at this
  rw [← (cell_inj this).2, mul_inv_cancel_left]

theorem over_of_parts (e : part S' a = part S' (X.cell b w m)) (h : (X.cell b w' m')⁻¹ * a ∈ lat p _ S') : Over X S' b a (pm S' m * pm S'ᶜ m') := by
  convert over_right (mem_lat.1 h) (over_left (idem S' • w) (pm S' m) (over_cell (X := X) (b := b) (S' := S') (w := idem S'ᶜ • w') (m := pm S'ᶜ m'))) using 1
  rw [← part_cell, ← part_cell]
  apply eq_of_parts S' <;> simp [part_part, e]

theorem over_mix (h : (X.cell b w m)⁻¹ * x ∈ lat p _ S') : Over X S' b (mix S' (levi m, x)) m := by
  simpa only [Blk.partPair_apply, Prod.mk_mul_mk, part_mul_compl] using over_of_parts (X := X) (b := b) (S' := S') (a := mix S' (levi m, x)) (w := 0) (m := m)
    (w' := w) (m' := m) (by simp [cell_zero, mix_eq, part_part]) (by simpa [mem_lat, mix_eq, part_part] using h)

theorem exists_over (lev : IsLev p S') : (∃ m, Over X S' b a m) ↔ part S' a ∈ adelicParabolic₂ n X b := by
  refine ⟨fun ⟨m, w, u, _, e⟩ => by simpa [e, part_part] using part_mem_adelicParabolic₂ S' (cell_mem (X := X) (b := b) (w := w) (m := m)), fun ⟨w, m, e⟩ => ?_⟩
  obtain ⟨w', m', h⟩ := exists_lat X b lev a
  exact ⟨_, over_of_parts (w := w) (m := m) (by simp [← e, part_part]) h⟩

theorem exists_over_left (h : x ∈ adelicParabolic₂ n X b) : (∃ m, Over X S' b (x * a) m) ↔ ∃ m, Over X S' b a m :=
  have k {x a} (h : x ∈ adelicParabolic₂ n X b) : (∃ m, Over X S' b a m) → ∃ m, Over X S' b (x * a) m := by
    obtain ⟨w, t, rfl⟩ := h; exact fun ⟨m, h⟩ => ⟨_, over_left w t h⟩
  ⟨fun e => by simpa using k (inv_mem h) e, k h⟩

variable (p S') in
def IsUnr (k : LA n K → W) : Prop := ∀ u ∈ (cong p K n).prod (cong p K 1), ∀ m, k (m * pm S'ᶜ u) = k m

variable {k : LA n K → W}

theorem infl_of_not (h : ¬ ∃ m, Over X S' b a m) : infl X S' b k x a = 0 := dif_neg h
theorem infl_off (h : x⁻¹ * a ∉ lat p _ S') : infl X S' b k x a = 0 := by simp [infl, h]

theorem infl_congr (h : x⁻¹ * a ∈ lat p _ S') : infl X S' b k x = infl X S' b k a := by
  ext y; simp only [infl, ← QuotientGroup.eq, QuotientGroup.eq.2 h]

theorem infl_eq (hk : IsUnr p S' k) (h : Over X S' b a m) : infl X S' b k x a = if x⁻¹ * a ∈ lat p _ S' then k m else 0 := by
  have ex : ∃ m, Over X S' b a m := ⟨m, h⟩
  obtain ⟨u, hu, e⟩ := over_unique h ex.choose_spec
  rw [infl, dif_pos ex, e, hk u hu]

theorem infl_left (hk : IsUnr p S' k) (w t) :
    (fun a => infl X S' b k x (X.cell b w t * a)) = infl X S' b (fun m => k (t * m)) ((X.cell b w t)⁻¹ * x) := by
  ext a
  by_cases h : ∃ m, Over X S' b a m
  · obtain ⟨m, h⟩ := h
    rw [infl_eq hk (over_left w t h), infl_eq (fun u hu m => by simp only [← mul_assoc, hk u hu]) h, _root_.mul_inv_rev, inv_inv, mul_assoc]
  · rw [infl_of_not h, infl_of_not (mt (exists_over_left cell_mem).1 h)]

theorem infl_right {u} (hu : u ∈ cong p K _) : infl X S' b k x (a * part S'ᶜ u) = infl X S' b k x a := by
  have (m : LA n K) : Over X S' b (a * part S'ᶜ u) m ↔ Over X S' b a m := ⟨fun h => by simpa using over_right (inv_mem hu) h, over_right hu⟩
  simp only [infl, ← mul_assoc, mul_mem_cancel_right (cong_le_lat (S' := S') (part_mem_cong S'ᶜ hu))]
  exact congrArg (fun P : LA n K → Prop => if h : ∃ m, P m then if x⁻¹ * a ∈ lat p _ S' then k h.choose else 0 else 0) (funext fun m => propext (this m))

theorem onLat_infl : onLat p S' a (infl X S' b k x) = if a⁻¹ * x ∈ lat p _ S' then infl X S' b k x else 0 := by
  ext y
  rw [onLat_apply, ite_apply]
  by_cases h : x⁻¹ * y ∈ lat p _ S'
  · simp only [← QuotientGroup.eq, QuotientGroup.eq.2 h, Pi.zero_apply]
  · simp [infl_off h]

theorem mk_mix (g x : GA K N) : ((mix S' (g, x) : GA K N) : GA K N ⧸ lat p N S') = x := QuotientGroup.eq.2 (by simp [mem_lat, mix_eq, part_part])

theorem count_infl [Fact p.Prime] [Algebra ℤ_[p] R] (hk : IsUnr p S' k) (m) :
    count R X S' b (infl X S' b k x) m = if ∃ w, x⁻¹ * X.cell b w m ∈ lat p _ S' then (tw R X b m).val • k m else 0 := by
  rw [count, finsum_eq_single _ (x : GA K _ ⧸ lat p _ S') fun L h => by
    rw [infl_off (by rwa [← QuotientGroup.eq, mk_mix, QuotientGroup.out_eq', eq_comm]), finsum_zero], finsum_eq_if]
  by_cases h : ∃ w, x⁻¹ * X.cell b w m ∈ lat p _ S'
  · obtain ⟨w, e⟩ := h.imp fun w e => (QuotientGroup.eq.2 e).symm
    rw [if_pos h, if_pos ⟨w, e⟩, infl_eq hk (over_mix (QuotientGroup.eq.1 (e.trans (QuotientGroup.out_eq' _).symm))),
      if_pos (by rw [← QuotientGroup.eq, mk_mix, QuotientGroup.out_eq'])]
  · rw [if_neg h, if_neg fun ⟨w, e⟩ => h ⟨w, QuotientGroup.eq.1 e.symm⟩, smul_zero]

theorem loc_end (v : Pl K) : X.loc (endSub n K b) v = endSub n _ (if v ∈ X.P then !b else b) := by
  rw [← EndAndLeviPositions.baseChange_endSub₂ (K := K) (k := v.adicCompletion K), Side.loc]
  split_ifs
  · rw [← EndAndLeviPositions.ann_end]
    exact congrArg (fun s => Submodule.span _ (_ '' s)) (Set.ext fun ξ => by simp [EndAndLeviPositions.mem_ann, dotProduct_comm])
  · rfl

def Ent {B : Type} [Zero B] (b : Bool) (y : Matrix (Fin (n + 1)) (Fin (n + 1)) B) : Prop :=
  ∀ i : Fin n, (if b then y (.last n) i.castSucc else y i.castSucc (.last n)) = 0

theorem mem_tri {y : Mat K (n + 1) (n + 1)} : y ∈ tri n X b ↔ ∀ v, Ent (if v ∈ X.P then !b else b) (y.map (ev v)) := by
  have key {k : Type} [Field k] (b) (y : Matrix (Fin (n + 1)) (Fin (n + 1)) k) : (∀ x ∈ endSub n k b, y *ᵥ x ∈ endSub n k b) ↔ Ent b y := by
    simp only [EndAndLeviPositions.mem_end, Ent]
    cases b <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
      refine ⟨fun h i => ?_, fun h x hx => by simp [mulVec, dotProduct, Fin.sum_univ_castSucc, h, hx]⟩
    · simpa using h (Pi.single (.last n) 1) (by simp) i
    · simpa using h (Pi.single i.castSucc 1) (by simp)
  simp only [tri, Side.Stable, Set.mem_setOf_eq, loc_end, key, Set.mem_univ, true_imp_iff]

theorem isClosed_tri : IsClosed (tri n X b) := by
  rw [show tri n X b = {y | _} from Set.ext fun y => mem_tri]
  simp only [Ent, Set.setOf_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun i => isClosed_eq (.if_const _ ((ArtinSoluble.Z.K.Ad.continuous_ev v).comp (continuous_id.matrix_elem _ _))
    ((ArtinSoluble.Z.K.Ad.continuous_ev v).comp (continuous_id.matrix_elem _ _))) continuous_const

theorem val_mem_tri : a.val ∈ tri n X b ↔ a ∈ adelicParabolic₂ n X b := by
  have k {B : Type} [CommRing B] (b) (g : GL (Fin (n + 1)) B) (h : Ent b g.val) : Ent (!b) (inverseTranspose₇ g).val := by
    obtain ⟨w, m, rfl⟩ := (exists_rad_levi_iff b).2 h
    exact (exists_rad_levi_iff _).1 ⟨_, _, by rw [map_mul, inverseTranspose_rad, inverseTranspose_levi₂]⟩
  have e : a ∈ adelicParabolic₂ n X b ↔ Ent b (X.nat a).val := Iff.trans
    ⟨fun ⟨w, m, e⟩ => ⟨w, _, e ▸ nat_cell⟩, fun ⟨w, m, e⟩ => ⟨w, _, by rw [← X.nat_nat a, e, nat_par]⟩⟩ (exists_rad_levi_iff b)
  have e' (g : GA K (n + 1)) : Ent b g.val ↔ ∀ v, Ent b (evG v g).val := by
    simp only [Ent, val_evalGL, map_apply, ← apply_ite (ev _)]
    exact ⟨fun h v i => by rw [h, map_zero], fun h i => ArtinSoluble.Z.K.Ad.ev_ext (h · i)⟩
  rw [e, e', mem_tri]
  refine forall_congr' fun v => ?_
  rw [evalGL_nat, ← val_evalGL]
  split_ifs
  · exact ⟨fun h => by simpa using k _ _ h, fun h => by simpa using k _ _ h⟩
  · rfl

section
variable (y : LeviMatrix₅ n K) (z : Fin n → Af K) (i j : Fin n)

theorem radMat_eq : radMat b z = (rad b z).val := rfl
@[simp] theorem blockMat_cc : blockMat X b y z i.castSucc j.castSucc = y.1 i j := by simp [blockMat, radMat_eq, blocks, one_apply]
@[simp] theorem blockMat_apply_last_last : blockMat X b y z (.last n) (.last n) = y.2 0 0 := by simp [blockMat, radMat_eq, blocks]

@[simp] theorem blockMat_cl : blockMat X b y z i.castSucc (.last n) = idem (if b then X.Pᶜ else X.P) * z i := by
  cases b <;> simp [blockMat, radMat_eq, blocks]

@[simp] theorem blockMat_lc : blockMat X b y z (.last n) i.castSucc = idem (if b then X.P else X.Pᶜ) * z i := by
  cases b <;> simp [blockMat, radMat_eq, blocks, (Fin.castSucc_ne_last _).symm]

def unblock (y : Mat K (n + 1) (n + 1)) : LeviMatrix₅ n K × (Fin n → Af K) :=
  ((y.submatrix Fin.castSucc Fin.castSucc, y.submatrix (fun _ => .last n) fun _ => .last n), fun i => y i.castSucc (.last n) + y (.last n) i.castSucc)

@[simp] theorem unblock_blockMat : unblock (blockMat X b y z) = (y, z) :=
  Prod.ext (Prod.ext (Matrix.ext (by simp [unblock])) (Matrix.ext (by simp [unblock])))
    (funext fun i => by cases b <;> simp [unblock, ← add_mul, idem_compl])

theorem blockMat_mem : blockMat X b y z ∈ tri n X b :=
  mem_tri.2 fun v i => by by_cases h : v ∈ X.P <;> cases b <;> simp [h, ArtinSoluble.Z.K.Ad.ev_idem]
end

theorem blockMat_unblock {y} (hy : y ∈ tri n X b) : blockMat X b (unblock y).1 (unblock y).2 = y := mat_ext fun v => by
  have := mem_tri.1 hy v
  by_cases h : v ∈ X.P <;> cases b <;> simp [h, Ent] at this <;> simp [← Matrix.ext_iff, Fin.forall_fin_succ', unblock, h, ArtinSoluble.Z.K.Ad.ev_idem, this]

theorem tri_eq_range : tri n X b = .range fun x : LeviMatrix₅ n K × _ => blockMat X b x.1 x.2 :=
  subset_antisymm (fun _ h => ⟨_, blockMat_unblock h⟩) (Set.range_subset_iff.2 fun _ => blockMat_mem _ _)

@[fun_prop] theorem continuous_unblock : Continuous (unblock (n := n) (K := K)) :=
  ((continuous_id.matrix_submatrix _ _).prodMk (continuous_id.matrix_submatrix _ _)).prodMk
    (continuous_pi fun _ => (continuous_id.matrix_elem _ _).add (continuous_id.matrix_elem _ _))

theorem isClosedEmbedding_blockMat : IsClosedEmbedding fun x : LeviMatrix₅ n K × _ => blockMat X b x.1 x.2 :=
  Function.LeftInverse.isClosedEmbedding (f := unblock) (fun _ => unblock_blockMat _ _) continuous_unblock <| continuous_matrix <| by
    simp only [Fin.forall_fin_succ', blockMat_cc, blockMat_cl, blockMat_lc, blockMat_apply_last_last]
    exact ⟨fun i => ⟨continuous_fst.fst.matrix_elem i, by fun_prop⟩, fun i => by fun_prop, continuous_fst.snd.matrix_elem 0 0⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {Z U V : Set Y} {μ : Set Y → R}

theorem exists_extend [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] {f : Z → W} (s : IsSch .univ f) {M : Submodule R W} (m : ∀ y, f y ∈ M) :
    ∃ g : Y → W, IsSch .univ g ∧ (∀ y, g y ∈ M) ∧ ∀ y : Z, g y = f y := by
  refine s.induction (P := fun f => ∃ g : Y → W, IsSch .univ g ∧ (∀ y, g y ∈ M) ∧ ∀ y : Z, g y = f y) ⟨_, .zero, by simp⟩
    (fun _ _ ⟨g, s, m, e⟩ ⟨g', s', m', e'⟩ => ⟨_, s.add s', fun y => add_mem (m y) (m' y), by simp [e, e']⟩) fun U x t => ?_
  obtain ⟨O, o, rfl⟩ := isOpen_induced_iff.1 t.2
  choose V tV mV using fun y : O => Kron.exists_test (o.mem_nhds y.2)
  obtain ⟨T, hT⟩ := (t.1.image continuous_subtype_val).elim_finite_subcover V (fun y => (tV y).2)
    (Set.image_subset_iff.2 fun y h => Set.mem_iUnion.2 ⟨⟨y, h⟩, mV _⟩)
  have t := IsTest.biUnion (s := T) fun y _ => tV y
  exact ⟨_, .ite t.univ (f x), fun y => by split_ifs <;> simp [m], fun y => if_congr ⟨(t.3 ·), fun h => hT ⟨y, h, rfl⟩⟩ rfl rfl⟩

variable (d : IsDist .univ μ) (su : ∀ U, IsTest .univ U → Disjoint U Z → μ U = 0)
include d su

theorem onClosed_eq (t : IsTest .univ U) (e : U ∩ Z = V ∩ Z) : onClosed Z μ V = μ U := by
  have ex : ∃ U, IsTest .univ U ∧ U ∩ Z = V ∩ Z := ⟨U, t, e⟩
  have key {U U'} (t : IsTest .univ U) (t' : IsTest .univ U') (e : U ∩ Z = U' ∩ Z) : μ U = μ (U ∩ U') := by
    rw [← d.inter_add_diff t t'.isClopen, su _ (t.diff t'.isClopen) (Set.disjoint_left.2 fun y h z => h.2 (e.le ⟨h.1, z⟩).1), add_zero]
  obtain ⟨t', e'⟩ := ex.choose_spec
  rw [onClosed, dif_pos ex, key t t' (e.trans e'.symm), key t' t (e'.trans e.symm), Set.inter_comm]

theorem integ_onClosed {f g : Y → W} (s : IsSch .univ g) (e : Z.EqOn g f) : integ (onClosed Z μ) f = integ μ g := finsum_congr fun w => by
  by_cases h : w = 0
  · simp [h]
  · rw [onClosed_eq d su (s.fibre h) (by rw [Set.inter_comm, e.inter_preimage_eq, Set.inter_comm])]

end ArtinAllFields.Bd.Md
