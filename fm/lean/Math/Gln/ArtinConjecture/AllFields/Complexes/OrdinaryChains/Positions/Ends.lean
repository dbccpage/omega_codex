import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions.Combinatorics
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PrincipalSeries.Bruhat
noncomputable section
open scoped Classical
open Matrix Module Finset
namespace ArtinAllFields.Cx.EndAndLeviPositions
open Ch Lc
variable {p N n : ℕ} {K k : Type} [Field K] [Field k] {b : Bool}

theorem mem_end {x : Fin (n + 1) → k} : x ∈ endSub n k b ↔ if b then x (.last n) = 0 else ∀ i : Fin n, x i.castSucc = 0 := by
  change (∀ i : Fin (n + 1), i.1 ∉ endType n b → x i = 0) ↔ _
  have ne (i : Fin n) : i.1 ≠ n := i.2.ne
  rw [Fin.forall_fin_succ']
  cases b <;> simp [endType, ne]

abbrev pr : (Fin (n + 1) → k) →ₗ[k] Fin n → k := LinearMap.funLeft k k Fin.castSucc
def inc : (Fin n → k) →ₗ[k] Fin (n + 1) → k := .pi (Fin.lastCases 0 .proj)
@[simp] theorem inc_last (x : Fin n → k) : inc x (.last n) = 0 := by simp [inc]
@[simp] theorem inc_cast (x : Fin n → k) (i : Fin n) : inc x i.castSucc = x i := by simp [inc]
theorem proj_incl₂ (x : Fin n → k) : pr (inc x) = x := by ext; simp
theorem incl_proj₂ (x : Fin (n + 1) → k) : inc (pr x) = x - x (.last n) • Pi.single (.last n) 1 := by
  ext i; cases i using Fin.lastCases <;> simp

theorem end_false : endSub n k false = k ∙ Pi.single (.last n) 1 := by
  ext x
  rw [mem_end, Submodule.mem_span_singleton]
  exact ⟨fun h => ⟨x (.last n), by ext i; cases i using Fin.lastCases <;> simp_all⟩, by rintro ⟨_, rfl⟩; simp⟩
theorem ann_end (b) : ann (endSub n k b) = endSub n k (!b) := by
  ext x
  cases b <;> simp only [mem_ann, mem_end, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false] <;>
    refine ⟨fun h => ?_, fun h y e => by simp [dotProduct, Fin.sum_univ_castSucc, h, e]⟩
  · simpa using h (Pi.single (.last n) 1)
  · intro i; simpa [(Fin.castSucc_ne_last i).symm] using h (Pi.single i.castSucc 1)
theorem finrank_end (b) : finrank k (endSub n k b) = #(endType n b) := by
  have a : finrank k (endSub n k false) = 1 := by rw [end_false, finrank_span_singleton (by simp)]
  have c := finrank_ann (endSub n k false)
  rw [ann_end, Bool.not_false] at c
  cases b <;> simp [endType] <;> omega
theorem baseChange_endSub₂ [Algebra K k] (b) : bc k (endSub n K b) = endSub n k b := by
  ext x
  cases b <;> simp [mem_baseChange_iff₂, mem_end, @forall_comm (k →ₗ[K] K), Module.forall_dual_apply_eq_zero_iff]
theorem end_le (ne : n ≠ 0) {c} (h : endSub n k b ≤ endSub n k c) : b = c := by
  have i : Fin n := ⟨0, by omega⟩
  cases b <;> cases c <;> try rfl
  · simpa [mem_end] using @h (Pi.single (.last n) 1)
  · simpa using mem_end.1 (@h (Pi.single i.castSucc 1) (by simp [mem_end, (Fin.castSucc_ne_last i).symm])) i

section
variable {U U' : CoordSubspace k (n + 1)}
theorem jump_last : Jump U (.last n) ↔ ∃ x ∈ U, x (.last n) ≠ 0 := by simp [Jump, (Fin.le_last _).not_gt]
theorem jump_cast (i : Fin n) : Jump U i.castSucc ↔ Jump (U.comap inc) i :=
  ⟨fun ⟨x, m, a, c⟩ => ⟨pr x, by simpa [incl_proj₂, c _ i.castSucc_lt_last] using m, a, fun _ l => c _ l⟩,
    fun ⟨x, m, a, c⟩ => ⟨inc x, m, by simpa, by simpa [Fin.forall_fin_succ'] using c⟩⟩

theorem comap_le_map (U : CoordSubspace k (n + 1)) : U.comap inc ≤ U.map pr := fun x m => ⟨_, m, proj_incl₂ x⟩
theorem split_iff : U.comap inc = U.map pr ↔ U ≤ endSub n k true ∨ endSub n k false ≤ U := by
  rw [← (comap_le_map U).ge_iff_eq, Submodule.map_le_iff_le_comap, end_false, Submodule.span_singleton_le_iff_mem]
  simp only [SetLike.le_def, ← forall_or_right]
  refine forall₂_congr fun x m => ?_
  by_cases e : x (.last n) = 0 <;> simp [incl_proj₂, mem_end, e, m, U.sub_mem_iff_right m, U.smul_mem_iff]

variable (b U) in
def Near : Prop := if b then U ≤ endSub n k true else endSub n k false ≤ U
theorem Near.split (h : Near b U) : U ≤ endSub n k true ∨ endSub n k false ≤ U := by cases b; exacts [.inr h, .inl h]
theorem Near.mem (h : Near b U) (x) : x ∈ U ↔ pr x ∈ U.map pr ∧ (b → x (.last n) = 0) := by
  rw [← split_iff.2 h.split, Submodule.mem_comap, incl_proj₂]
  cases b
  · rw [U.sub_mem_iff_left (h (by simp [mem_end]))]; simp
  · by_cases e : x (.last n) = 0 <;> simp [e]; exact fun m => e (mem_end.1 (h m))
theorem Near.ext (h : Near b U) (h' : Near b U') (e : U.map pr = U'.map pr) : U = U' := by ext; rw [h.mem, h'.mem, e]
theorem near_of_total (h : U ≤ endSub n k b ∨ endSub n k b ≤ U) : U = ⊥ ∨ U = ⊤ ∨ Near b U := by
  rcases eq_or_ne U (endSub n k b) with rfl | ne
  · cases b <;> simp [Near]
  cases b <;> rcases h with h | h <;> try exact .inr (.inr h)
  · exact .inl (by simpa [finrank_end, endType] using Submodule.finrank_lt_finrank_of_lt (h.lt_of_ne ne))
  · exact .inr (.inl (Submodule.eq_of_le_of_finrank_le le_top
      (by simpa [finrank_end, endType] using Submodule.finrank_lt_finrank_of_lt (h.lt_of_ne' ne))))
theorem Near.rad (h : Near b U) (w x) : (rad b w).val *ᵥ x ∈ U ↔ x ∈ U := by
  rw [h.mem, h.mem x]
  generalize U.map pr = V
  cases b <;> simp +contextual [LinearMap.funLeft, Function.comp_def, mulVec, dotProduct, Fin.sum_univ_castSucc, pr]

theorem jump_line (g : GL (Fin (n + 1)) k) :
    Jump ((endSub n k false).comap g.val.mulVecLin) (.last n) ↔ g⁻¹.val (.last n) (.last n) ≠ 0 := by
  simp only [jump_last, Submodule.mem_comap, end_false, Submodule.mem_span_singleton, mulVecLin_apply]
  refine ⟨fun ⟨x, ⟨c, e⟩, a⟩ h => a ?_, fun h => ⟨g⁻¹.val *ᵥ Pi.single (.last n) 1, ⟨1, ?_⟩, by simpa using h⟩⟩
  · simpa [-coe_units_inv, mulVec_smul, h] using congrArg (fun y => (g⁻¹.val *ᵥ y) (.last n)) e.symm
  · rw [mulVec_mulVec, g.mul_inv, one_mulVec, one_smul]
theorem jump_plane (g : GL (Fin (n + 1)) k) :
    ¬ Jump ((endSub n k true).comap g.val.mulVecLin) (.last n) ↔ ∀ i : Fin n, g.val (.last n) i.castSucc = 0 := by
  simp only [jump_last, Submodule.mem_comap, mem_end, if_true, mulVecLin_apply, not_exists, not_and, not_not]
  refine ⟨fun h i => ?_, fun h x => ?_⟩
  · simpa [mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm] using
      h (Fin.snoc (α := fun _ => k) (fun j => if j = i then -g.val (.last n) (.last n) else 0) (g.val (.last n) i.castSucc))
  · have : g.val (.last n) (.last n) ≠ 0 := fun e =>
      g.det_ne_zero (det_eq_zero_of_row_eq_zero (.last n) (Fin.forall_fin_succ'.2 ⟨h, e⟩))
    simp [mulVec, dotProduct, Fin.sum_univ_castSucc, h, this]
end

variable [NumberField K] (X : Side p K) {v : Pl K} {S : Set (Pl K)}

theorem localSubspaceInFrame_eq_comap (F : CoordSubspace K N) (a v) : localSubspaceInFrame X F a v = (X.loc F v).comap (evG v a).val.mulVecLin := rfl

theorem pos_nat {F F' : CoordSubspace K N} (g a : GA K N) (h : ∀ x, (evG v g).val *ᵥ x ∈ bc _ F' ↔ x ∈ bc _ F) :
    X.pos F' (X.nat g * a) v = X.pos F a v := by
  rw [pos_eq, pos_eq, show localSubspaceInFrame X F' (X.nat g * a) v = localSubspaceInFrame X F a v from ?_]
  ext x
  simp only [localSubspaceInFrame_eq_comap, Submodule.mem_comap, mulVecLin_apply, map_mul, Units.val_mul, ← mulVec_mulVec, evalGL_nat, loc_eq]
  generalize (evG v a).val *ᵥ x = y
  generalize evG v g = g at h
  split_ifs
  · rw [bc_ann_comm, bc_ann_comm, mem_ann, (mulVec_surjective_iff_isUnit.2 g.isUnit).forall, mem_ann]
    simp only [h, val_inverseTranspose, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, g.inv_mul, one_mulVec]
  · exact h y

theorem Near.pos {F : CoordSubspace K (n + 1)} (h : Near b F) (w m) : X.pos F (X.cell b w m) = X.pos F (levi m) := by
  refine funext fun v => pos_nat X _ _ ?_
  rw [evalGL_rad]
  refine Near.rad ?_ _
  simp only [Near, ← baseChange_endSub₂ (K := K) (k := v.adicCompletion K)] at h ⊢
  split_ifs at h ⊢ <;> exact Submodule.span_mono (Set.image_mono h)

theorem pos_levi (F : CoordSubspace K (n + 1)) (m v) :
    X.pos F (levi m) v ∩ range n = X.pos (if v ∈ X.P then F.map pr else F.comap inc) m.1 v := by
  have e : localSubspaceInFrame X (if v ∈ X.P then F.map pr else F.comap inc) m.1 v = (localSubspaceInFrame X F (levi m) v).comap inc := by
    ext x
    have a : (evG v (levi m)).val *ᵥ inc x = inc ((evG v m.1).val *ᵥ x) := by
      funext i; cases i using Fin.lastCases <;> simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [localSubspaceInFrame_eq_comap, Submodule.mem_comap, mulVecLin_apply, a, loc_eq, mem_baseChange_iff₂]
    generalize (evG v m.1).val *ᵥ x = y
    refine forall_congr' fun φ => ?_
    rw [show φ ∘ inc y = inc (φ ∘ y) by ext i; cases i using Fin.lastCases <;> simp]
    split_ifs
    · simp [mem_ann, dotProduct, Fin.sum_univ_castSucc]
    · rfl
  ext i
  simp only [mem_inter, mem_pos, e, ← jump_cast, mem_range, Fin.castSucc_mk]
  exact ⟨fun ⟨⟨_, h⟩, l⟩ => ⟨l, h⟩, fun ⟨l, h⟩ => ⟨⟨_, h⟩, l⟩⟩

theorem pos_end (b) (a : GA K (n + 1)) (v) : X.pos (endSub n K b) a v = endType n b ↔
    if b ↔ v ∈ X.P then (evG v a)⁻¹.val (.last n) (.last n) ≠ 0 else ∀ i : Fin n, (evG v a).val (.last n) i.castSucc = 0 := by
  have e : X.pos (endSub n K b) a v = endType n b ↔ (n ∈ X.pos (endSub n K b) a v ↔ b = false) := by
    refine ⟨fun h => h ▸ mem_endType, fun h => ?_⟩
    have c := (card_pos X _ a v).trans (finrank_end b)
    cases b
    · exact (eq_of_subset_of_card_le (by simpa [endType] using h) c.le).symm
    · exact eq_of_subset_of_card_le ((subset_insert_iff_of_notMem (by simpa using h)).1 ((pos_subset ..).trans range_add_one.le)) c.ge
  rw [e, mem_pos, exists_prop_of_true n.lt_succ_self, ← jump_line, ← jump_plane, localSubspaceInFrame_eq_comap, loc_eq]
  cases b <;> by_cases m : v ∈ X.P <;> simp [m, ann_end, baseChange_endSub₂, Fin.last]

theorem pos_end_levi (b) (m : GA K n × GA K 1) (v) : X.pos (endSub n K b) (levi m) v = endType n b := by
  rw [pos_end, evalGL_levi, ← map_inv, levi_last_last]
  split_ifs
  exacts [right_ne_zero_of_mul_eq_one (inv_mul_one _), fun _ => levi_lc ..]

theorem exists_adele (x : ∀ v : Pl K, v.adicCompletion K) (fin : S.Finite) (h : ∀ v ∉ S, Valued.v (x v) ≤ 1) : ∃ a : Af K, ∀ v, ev v a = x v :=
  ⟨⟨x, fin.eventually_cofinite_notMem.mono h⟩, fun _ => rfl⟩

open ArtinSoluble.ClassicalResults in
theorem iwasawa (a : GA K N) : ∃ u ∈ cong 1 K N, ∀ i j, j < i → (a * u⁻¹).val i j = 0 := by
  choose t ht hu using fun v : Pl K => PS.iwasawa (K := v.adicCompletion K) (evG v a)
  have lift (g : ∀ v : Pl K, GL (Fin N) (v.adicCompletion K)) (h : ∀ v, g v ∈ PS.Cpt N (v.adicCompletion K)) :
      ∃ A : Mat K N N, (∀ i j, A i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) ∧ ∀ v, A.map (ev v) = g v := by
    have le (v i j) : Valued.v ((g v).val i j) ≤ 1 := by
      simpa using (ArtinSoluble.Z.K.Ad.v_le (z := (g v).val i j) (m := 1)).2 (by rw [map_one, norm_one]; exact (h v).1 i j)
    choose A e using fun i j => exists_adele (fun v => (g v).val i j) Set.finite_empty fun v _ => le v i j
    exact ⟨.of A, fun i j v => (congrArg Valued.v (e i j v)).trans_le (le v i j), fun v => Matrix.ext fun i j => e i j v⟩
  obtain ⟨A, iA, eA⟩ := lift _ hu
  obtain ⟨B, iB, eB⟩ := lift _ fun v => inv_mem (hu v)
  have e : A * B = 1 := mat_ext fun v => by rw [Matrix.map_mul, eA, eB, Units.mul_inv]; simp
  let u : GA K N := ⟨A, B, e, mul_eq_one_comm.1 e⟩
  refine ⟨u, mem_cong_one.2 ⟨iA, iB⟩, fun i j l => ArtinSoluble.Z.K.Ad.ev_ext fun v => ?_⟩
  have : evG v (a * u⁻¹) ∈ PS.BorelSubgroup N (v.adicCompletion K) := by simpa [show evG v u = _ from Units.ext (eA v)] using ht v
  exact this l

theorem iwasawa_end (b) (a : GA K (n + 1)) : ∃ w m, ∃ u ∈ cong 1 K _, a = rad b w * levi m * u := by
  have key (a : GA K (n + 1)) : ∃ w m, ∃ u ∈ cong 1 K _, a = rad true w * levi m * u := by
    obtain ⟨u, hu, t⟩ := iwasawa a
    obtain ⟨w, m, e⟩ := (exists_rad_levi_iff true (g := a * u⁻¹)).2 fun i => t _ _ i.castSucc_lt_last
    exact ⟨w, m, u, hu, eq_mul_of_mul_inv_eq e⟩
  cases b
  · obtain ⟨w, m, u, hu, e⟩ := key (inverseTranspose₇ a)
    exact ⟨-w, (inverseTranspose₇ m.1, inverseTranspose₇ m.2), inverseTranspose₇ u, contra_mem_cong hu, by simpa [inverseTranspose_rad, inverseTranspose_levi₂] using congrArg inverseTranspose₇ e⟩
  · exact key a

theorem evalGL_cell (b w) (m : GA K n × GA K 1) (v) :
    evG v (X.cell b w m) = (if v ∈ X.P then rad (!b) (-(ev v ∘ w)) else rad b (ev v ∘ w)) * evG v (levi m) := by
  simp only [Side.cell, map_mul, evalGL_nat, evalGL_rad, inverseTranspose_rad]
theorem mem_supportedOnPlaces {w : Fin n → Af K} : w ∈ supportedOnPlaces (Fin n) S ↔ ∀ v ∉ S, ev v ∘ w = 0 := by
  refine ⟨?_, fun h => ⟨w, funext fun i => ArtinSoluble.Z.K.Ad.ev_ext fun v => ?_⟩⟩
  · rintro ⟨w, rfl⟩ v m; exact (ev_idem_smul S v w).trans (if_neg m)
  · exact congrFun ((ev_idem_smul S v w).trans (ite_eq_left_iff.2 fun m => (h v m).symm)) i

theorem isStd_cell {w} (hw : w ∈ supportedOnPlaces (Fin n) (X.cellPlaces S b)) (m w' u) :
    IsStd S (X.pos (endSub n K b) (X.cell b w m * part S (rad true w') * part Sᶜ u)) (endType n b) := fun v s => by
  rw [pos_end]
  simp only [map_mul, evalGL_part, s, Set.mem_compl_iff, not_true, if_true, if_false, mul_one, evalGL_cell, evalGL_levi, evalGL_rad]
  generalize (evG v m.1, evG v m.2) = m
  by_cases c : b ↔ v ∈ X.P
  · have key (x y) : (rad false x * levi m * rad true y)⁻¹.val (.last n) (.last n) ≠ 0 := by
      simp only [_root_.mul_inv_rev, ← rad_neg, ← map_inv]
      generalize m⁻¹ = m
      simpa [Matrix.mul_apply, Fin.sum_univ_castSucc] using right_ne_zero_of_mul_eq_one (inv_mul_one m.2)
    rw [if_pos c]
    cases b <;> simp only [← c, if_true, Bool.false_eq_true, if_false] <;> exact key _ _
  · rw [if_neg c, mem_supportedOnPlaces.1 hw v (by cases b <;> simpa [Side.cellPlaces, s] using c)]
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem exists_cell (h : IsLev p S) {a : GA K (n + 1)} (st : IsStd S (X.pos (endSub n K b) a) (endType n b)) :
    ∃ w ∈ supportedOnPlaces (Fin n) (X.cellPlaces S b), ∃ m w', ∃ u ∈ cong p K _, a = X.cell b w m * part S (rad true w') * part Sᶜ u := by
  obtain ⟨x, x0, hx⟩ : ∃ x : Fin n → Af K, (∀ v, ¬ (v ∈ S ∧ (b ↔ v ∈ X.P)) → ev v ∘ x = 0) ∧
      ∀ v ∈ S, ∀ i : Fin n, (rad false (ev v ∘ x) * evG v a).val (.last n) i.castSucc = 0 := by
    choose x e using fun j : Fin n => exists_adele (fun v => if v ∈ S ∧ (b ↔ v ∈ X.P) then
      (evG v a)⁻¹.val (.last n) j.castSucc / (evG v a)⁻¹.val (.last n) (.last n) else 0) h.finite fun v m => by simp [m]
    refine ⟨x, fun v m => funext fun j => (e j v).trans (if_neg m), fun v s i => ?_⟩
    have q := (pos_end X b a v).1 (st v s)
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, rad_lc, rad_last_last, Bool.false_eq_true, if_false, Function.comp, e, s, true_and]
    generalize evG v a = g at q
    split_ifs at q ⊢
    · have := congrFun₂ g.inv_mul (.last n) i.castSucc
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, one_apply_ne i.castSucc_ne_last.symm] at this
      simp only [div_mul_eq_mul_div, ← sum_div]
      rw [eq_neg_of_add_eq_zero_left this, neg_div, mul_div_cancel_left₀ _ q]; ring
    · simp [q]
  obtain ⟨w₁, m₁, e₁⟩ := (exists_rad_levi_iff true (g := part S (rad false x * a))).2 fun i => ArtinSoluble.Z.K.Ad.ev_ext fun v => by
    change (evG v (part S (rad false x * a))).val (.last n) i.castSucc = 0
    rw [evalGL_part, map_mul, evalGL_rad]
    split_ifs with s
    exacts [hx v s i, one_apply_ne i.castSucc_ne_last.symm]
  obtain ⟨w', e'⟩ : ∃ w', rad true w₁ * levi m₁ = levi m₁ * rad true w' :=
    ⟨radAct true m₁⁻¹ *ᵥ w₁, by rw [← mul_inv_eq_of_eq_mul (levi_mul_rad true w₁ m₁⁻¹), map_inv]; group⟩
  obtain ⟨w₂, m₂, u, hu, e₂⟩ := iwasawa_end b a
  obtain ⟨w, ew⟩ : ∃ w : Fin n → Af K, ∀ v, ev v ∘ w = if v ∈ S then if b then ev v ∘ x else -(ev v ∘ x) else ev v ∘ w₂ :=
    ⟨idem S • (if b then x else -x) + idem Sᶜ • w₂, fun v => by
      funext i; cases b <;> by_cases s : v ∈ S <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, s]⟩
  have PS {v} (m : v ∈ X.P) : v ∈ S := by obtain ⟨_, _, -, -, e⟩ := X.quad; exact h.wild (e.le m).1
  refine ⟨w, mem_supportedOnPlaces.2 fun v m => ?_, (mix S (m₁.1, m₂.1), mix S (m₁.2, m₂.2)), w', _,
    part_mem_cong_of_tame (T := Sᶜ) (fun v m q => m (h.wild q)) hu, ga_ext fun v => ?_⟩
  · have : v ∈ S ∧ ¬ (b ↔ v ∈ X.P) := by cases b <;> simp [Side.cellPlaces] at m <;> simp [m, PS]
    simp [ew, this.1, x0 v fun q => this.2 q.2]
  by_cases s : v ∈ S <;>
    simp only [map_mul, evalGL_cell, ew, evalGL_part, evalGL_levi, evalGL_mix, s, Set.mem_compl_iff, not_true, not_false_iff, if_true, if_false, mul_one]
  · have q := congrArg (evG v) (e₁.trans e')
    rw [evalGL_part, if_pos s, map_mul, map_mul, evalGL_levi] at q
    rw [mul_assoc, ← q, evalGL_rad]
    by_cases c : b ↔ v ∈ X.P
    · cases b <;> simp [← c, rad_neg]
    · simp [x0 v fun q => c q.2]
  · rw [if_neg (mt PS s), e₂]; simp

variable [Fact p.Prime] {𝓘 : Types}

theorem mirror (h : IsLev p S) (ne : n ≠ 0) (pp : IsProper n 𝓘) (E) (F : CoordSubspace K (n + 1)) (m : GA K n × GA K 1) :
    X.Allows (X.allow S (step n 𝓘 E)) F (levi m) ↔ (F ≤ endSub n K true ∨ endSub n K false ≤ F) ∧ (∀ b, F = endSub n K b → b ∈ E) ∧
      X.Allows (X.allow S 𝓘) (F.map pr) m.1 := by
  have dom (e : F.comap inc = F.map pr) (v i) (l : i ≤ n) : sl X v (X.pos F (levi m) v) i = sl X v (X.pos (F.map pr) m.1 v) i :=
    sl_inj.2 (lo_congr (by rw [pos_levi, e, ite_self, inter_eq_left.2 (pos_subset ..)]) l)
  refine ⟨fun al => ?_, fun ⟨sp, en, al⟩ => ?_⟩
  · obtain ⟨T, t, a⟩ := (allows_iff h).1 al
    obtain ⟨⟨u, -, pu, x⟩, w, -, pw, y⟩ := squeeze h fun v m => (spec_iff.1 t v m).2 n
    have le := x.trans y
    rw [lo, lo, pos_levi, pos_levi, if_pos pu, if_neg pw, card_pos, card_pos] at le
    have e := Submodule.eq_of_le_of_finrank_le (comap_le_map F) le
    refine ⟨split_iff.1 e, ?_, Dom.down h (fun v _ i l => (dom e v i l).le) al⟩
    rintro b rfl
    rcases al with q | q | q
    · simpa using end_le (c := !b) ne (q.trans_le bot_le)
    · simpa using end_le (b := !b) ne (le_top.trans q.ge)
    · exact (end_std pp).1 (q.2 _ fun v _ => pos_end_levi ..)
  refine (Dom.up h (fun v _ i l => (dom (split_iff.2 sp) v i l).ge) al).imp_right (.imp_right fun q => ⟨q.1, fun T s => Or.imp_right ?_ (q.2 T s)⟩)
  rintro ⟨b, -, rfl⟩
  refine ⟨b, en b ?_, rfl⟩
  obtain ⟨v, mv, -⟩ := sides X h
  have c : finrank K F = finrank K (endSub n K b) := by rw [finrank_end, ← s v mv, card_pos]
  rcases sp with l | l <;> have i := @pos_mono _ _ _ _ _ X _ _ l (levi m) v n <;> rw [pos_end_levi, s v mv] at i <;>
    simp [mem_endType] at i <;> subst i
  exacts [Submodule.eq_of_le_of_finrank_eq l c, (Submodule.eq_of_le_of_finrank_eq l c.symm).symm]

theorem allows_cell (h : IsLev p S) (pp : IsProper n 𝓘) {E} (hb : b ∈ E) {F : CoordSubspace K (n + 1)} (c : F ≤ endSub n K b ∨ endSub n K b ≤ F) (w m) :
    X.Allows (X.allow S (step n 𝓘 E)) F (X.cell b w m) ↔ X.Allows (X.allow S 𝓘) (F.map pr) m.1 := by
  rcases eq_or_ne n 0 with rfl | ne
  · have := is_simple_module_of_finrank_eq_one (K := K) (A := K) (V := Fin (0 + 1) → K) (by simp)
    exact iff_of_true ((eq_bot_or_eq_top F).imp_right .inl) (.inl (Subsingleton.elim ..))
  rcases near_of_total c with rfl | rfl | q
  · simp [Side.Allows]
  · exact iff_of_true (.inr (.inl rfl)) (.inr (.inl (top_unique (comap_le_map ⊤))))
  rw [Side.Allows, q.pos, ← Side.Allows, mirror X h ne pp, and_iff_right q.split, and_iff_right]
  rintro b' rfl
  rcases c with c | c <;> exact end_le ne c ▸ hb

end ArtinAllFields.Cx.EndAndLeviPositions
