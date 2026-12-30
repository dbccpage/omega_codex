import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.HeightsLatticeFlow
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.LocalComponents
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.BoundedChains
open _root_.ArtinAllFields.Cx Lc Filter Topology Function Sh.Par
open Sh.WeightEigenvalues (dst)
open Sh.Meta (ordAt)
open Sh.Meta.IdeleCharacterComponents (ordAt_mul ordAt_zero)
open Sh.Meta.Tm (ord)
open Ch (GeneralLinearOver SubspaceFlagVertex)
variable {p N N' : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (B : Sh.Blk N N' K) {T : Set (Pl K)}
local notation "𝔴" => part (B := Mat K N N) (wild p K)

variable (T) in
abbrev prT : Subgroup (GA K N) := (blockParabolicSubgroup₃ B).comap (part T)

variable {B} in
theorem mem_parabolicAtPlaces_iff {g} : g ∈ prT B T ↔ ∀ v ∈ T, (evG v g).val.BlockTriangular (lab B v) :=
  forall_congr' fun v => by by_cases m : v ∈ T <;> simp [m, Matrix.blockTriangular_one]

variable (T) in
theorem exists_beta : ∃ β : GA K N → prT B T, Continuous β ∧ ∀ z b, β (z * b.1) = β z * b := by
  have cl : IsClosed ((blockParabolicSubgroup₃ B).comap (part T) : Set (GA K N)) := isClosed_parabolic.preimage (continuous_part T)
  obtain ⟨C, c, l, cpt, cc, lc, eq, mul, fix⟩ : ∃ (C : Set (GA K N)) (c : GA K N → C) (l : GA K N → (blockParabolicSubgroup₃ B).comap (part T)), IsCompact C ∧ Continuous c ∧
      Continuous l ∧ (∀ a, a * l a = c a) ∧ (∀ a h, h * l (a * h.1) = l a ∧ c (a * h.1) = c a) ∧ ∀ x : C, c x = x := by
    obtain ⟨σ, s⟩ := BorelIwasawa.tower.exists_sec cl
    refine ⟨σ '' cong 1 K N, fun a => ⟨σ a, let ⟨b, m, k⟩ := BorelIwasawa.iwasawa a; ⟨_, k, s.inv a b (borel_le_parabolic (BorelIwasawa.part_mem_borel m T))⟩⟩, fun a => ⟨_, s.mem a⟩⁻¹,
      isCompact_cong.image s.cont, s.cont.subtype_mk _, ((s.cont.inv.mul continuous_id).subtype_mk _).inv, by simp,
      fun a h => by simp [Subtype.ext_iff, s.inv a _ h.2, mul_assoc], ?_⟩
    rintro ⟨_, a, _, rfl⟩; exact Subtype.ext (by simpa using (s.inv (σ a) _ (s.mem a)).symm)
  exact ⟨fun z => (l z)⁻¹, lc.inv, fun z b => by simp only [← (mul z b).1, mul_inv_rev, inv_mul_cancel_right]⟩

theorem exists_lev (fin : T.Finite) : ∃ L : prT B T →* prT B T, Continuous L ∧
    ∀ v ∈ T, ∀ x i j, (evG v (L x).1).val i j = if lab B v i = lab B v j then (evG v x.1).val i j else 0 := by
  let φ (v) (m : v ∈ T) : prT B T →* Matrix (Fin N) (Fin N) (v.adicCompletion K) :=
    { toFun x := .of fun i j => if lab B v i = lab B v j then (evG v x.1).val i j else 0
      map_one' := Matrix.ext fun i j => by by_cases e : i = j <;> simp [Matrix.one_apply, e]
      map_mul' x y := Matrix.ext fun i j => by
        simp only [Matrix.of_apply, Subgroup.coe_mul, map_mul, Units.val_mul, Matrix.mul_apply]
        split_ifs with e
        · refine Finset.sum_congr rfl fun k _ => ?_
          by_cases c : lab B v k = lab B v i
          · rw [if_pos c.symm, if_pos (c.trans e)]
          · rw [if_neg (Ne.symm c), zero_mul, term_eq (mem_parabolicAtPlaces_iff.1 x.2 v m) (mem_parabolicAtPlaces_iff.1 y.2 v m) e c]
        · refine (Finset.sum_eq_zero fun k _ => ?_).symm
          by_cases c : lab B v i = lab B v k
          · rw [if_neg (c ▸ e : ¬ lab B v k = _), mul_zero]
          · rw [if_neg c, zero_mul] }
  obtain ⟨π, c, e⟩ := Sh.Par.glue fin (fun v (x : prT B T) => .of fun i j => if lab B v i = lab B v j then x.1.val i j else 0)
    (fun v => continuous_matrix fun i j => ((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j).if_const _ continuous_const)
    (fun v => if m : v ∈ T then φ v m else 1) fun v x => by
      split_ifs; exacts [Matrix.ext fun i j => ((apply_ite (ev v) ..).trans (by rw [map_zero]; rfl)).symm, rfl]
  have k : ∀ v ∈ T, ∀ x i j, (evG v (π x)).val i j = if lab B v i = lab B v j then (evG v x.1).val i j else 0 := fun v m x i j => by rw [e, dif_pos m]; rfl
  exact ⟨π.codRestrict _ fun x => mem_parabolicAtPlaces_iff.2 fun v m i j l => (k v m x i j).trans (if_neg l.ne'), c.subtype_mk _, k⟩

theorem exists_nu (v : T) (i : Fin N) : ∃ ν : prT B T → ℤ, IsLocallyConstant ν ∧ (∀ x y, ν (x * y) = ν x + ν y) ∧
    ∀ x, Valued.v (dl B v (evG v.1 x.1).val i) = WithZero.exp (-ν x) := by
  let D : prT B T →* v.1.adicCompletion K := ⟨⟨fun x => dl B v (evG v.1 x.1).val i, by simp⟩,
    fun x y => by simp only [Subgroup.coe_mul, map_mul, Units.val_mul, diagonalEntry_mul₂ (mem_parabolicAtPlaces_iff.1 x.2 _ v.2) (mem_parabolicAtPlaces_iff.1 y.2 _ v.2)]⟩
  have c : Continuous D := continuous_const.if_const _ ((Units.continuous_val.comp ((continuous_evalGL v.1).comp continuous_subtype_val)).matrix_elem i i)
  exact ⟨fun x => ord (D.toHomUnits x), (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    mem_of_superset (c.tendsto x (Valued.locally_const (Valued.v.ne_zero_iff.2 (D.toHomUnits x).ne_zero))) fun y h => congrArg (-WithZero.log ·) h,
    fun x y => by simp only [map_mul, Sh.Meta.Tm.ord_mul], fun x => Sh.Meta.Tm.val_eq (D.toHomUnits x)⟩

theorem exists_tau [Fintype T] : ∃ τ : AddChar (Option (T × Fin N) → ℤ) (Fin N → (Af K)ˣ), ∀ μ v (m : v ∈ T) (i : Fin N),
    Valued.v (ev v (τ μ i).1) = WithZero.exp (-if B.Has v i then 0 else μ (some (⟨v, m⟩, i))) := by
  have sec (v : T) (μ : T → ℤ) : ordAt v.1 (∏ w : T, unif w.1 ^ μ w) = μ v := by
    have pr (f : T → (Af K)ˣ) : ordAt v.1 (∏ w, f w) = ∑ w, ordAt v.1 (f w) := map_prod (MonoidHom.mk' (G := Multiplicative ℤ) (ordAt v.1) (ordAt_mul v.1)) _ _
    simp only [pr, Sh.Meta.Tm.hom_zpow (ordAt_mul v.1)]
    rw [Fintype.sum_eq_single v fun w n => by rw [ordAt_zero.2 (by rw [valuation_unif, if_neg fun e => n (Subtype.ext e.symm)]), smul_zero], Sh.Meta.IdeleCharacterComponents.ordAt_unif]
    exact mul_one _
  refine ⟨⟨fun μ i => ∏ v : T, unif v.1 ^ if B.Has v i then 0 else μ (some (v, i)), funext fun i => by simp, fun x y => funext fun i => ?_⟩,
    fun μ v m i => (Sh.Meta.Tm.val_eq (evU v _)).trans (congrArg (WithZero.exp <| - ·) (sec ⟨v, m⟩ _))⟩
  rw [Pi.mul_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by split_ifs <;> simp [zpow_add]

section
variable {B} {L : prT B (wild p K) →* prT B (wild p K)}
  (hL : ∀ v ∈ wild p K, ∀ x i j, (evG v (L x).1).val i j = if lab B v i = lab B v j then (evG v x.1).val i j else 0)

theorem mem_stab (X : Side p K) (le : B.V ⊆ wild p K) {b} : b ∈ stab p B ↔ b ∈ prT B (wild p K) ∧ ∀ x ∈ [b, b⁻¹], ∀ v (i j : Fin N), B.Has v i → B.Has v j →
    Valued.v ((evG v x).val i j) ≤ 1 := by
  have key {x : GA K N} {g : GA K N'} (e : ∀ v, (evG v g).val = bl B v (evG v (𝔴 x)).val) :
      (∀ i j, g.val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) ↔ ∀ v (i j : Fin N), B.Has v i → B.Has v j → Valued.v ((evG v x).val i j) ≤ 1 := by
    change (∀ i j v, Valued.v ((evG v g).val i j) ≤ 1) ↔ _
    simp only [e, bl, evalGL_part]
    refine ⟨fun h v i j a c => ?_, fun h i j v => ?_⟩
    · obtain ⟨i, rfl⟩ := exists_idx a
      obtain ⟨j, rfl⟩ := exists_idx c
      simpa [a.1, le a.1] using h i j v
    · by_cases m : v ∈ B.V
      · simpa [m, le m] using h v _ _ (has_idx m i) (has_idx m j)
      · by_cases c : i = j <;> simp [Matrix.one_apply, m, c]
  have one : ∀ x ∈ stab p B, ∀ v (i j : Fin N), B.Has v i → B.Has v j → Valued.v ((evG v x).val i j) ≤ 1 := fun x ⟨_, g, m, e⟩ => (key e).1 (entry_mem_integers_of_mem_cong m)
  refine ⟨fun h => ⟨h.1, fun x m => one x (by obtain rfl | rfl := List.mem_pair.1 m; exacts [h, inv_mem h])⟩, fun ⟨m, h⟩ => ?_⟩
  obtain ⟨π, τ, -, -, tr⟩ := exists_proj (B := B) X ((finite_wild p K).subset le)
  have e (b v) := (isTri_iff.1 (tr b) v).2.1
  exact ⟨m, π ⟨_, m⟩, mem_cong_one.2 ⟨(key (e ⟨_, m⟩)).2 (h b (by simp)), (key (x := b⁻¹) fun v => by rw [← map_inv, e, map_inv 𝔴]; rfl).2 (h _ (by simp))⟩, e _⟩

include hL
theorem lev_uni (x y : prT B (wild p K)) (e : y = x⁻¹ * L x ∨ y = L x * x⁻¹) {v} (m : v ∈ wild p K) {i j} (l : lab B v j ≤ lab B v i) : ((evG v y.1).val - 1) i j = 0 := by
  obtain l | l := l.eq_or_lt
  · have : evG v (L (L x)).1 = evG v (L x).1 := Units.ext (Matrix.ext fun i j => by simp +contextual only [hL v m, if_true])
    have : evG v (L y).1 = 1 := by obtain rfl | rfl := e <;> simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, this, inv_mul_cancel, mul_inv_cancel]
    rw [Matrix.sub_apply, ← (hL v m y i j).trans (if_pos l.symm), this, Units.val_one, sub_self]
  · rw [Matrix.sub_apply, mem_parabolicAtPlaces_iff.1 y.2 v m l, Matrix.one_apply_ne (ne_of_apply_ne _ l.ne'), sub_self]

theorem exists_low {M : ℕ} [NeZero M] (dv : p ∣ M) {g} (h : g ∈ cong M K N) : ∃ b ∈ prT B (wild p K), 𝔴 b ∈ cong M K N ∧
    ∀ v ∈ wild p K, ∀ i j, lab B v i ≤ lab B v j → ((evG v (g * b)).val - 1) i j = 0 := by
  obtain ⟨b, ⟨mb, sb⟩, -, low⟩ := Sh.WeightEigenvalues.exists_mul_sub_one_upper_eq_zero dv (Sh.WeightEigenvalues.mem_level_iff_part_mem_congruence.2 ⟨part_mem_cong _ h, part_mem_cong _ (cong_anti dv h)⟩) N
  replace mb := (Sh.WeightEigenvalues.mem_level_iff_part_mem_congruence.1 mb).1
  have tr (v) (x : GA K N) (i j) : (evG v (contra x⁻¹)).val i j = (evG v x).val j i := by rw [evalGL_contra, val_inverseTranspose, map_inv, inv_inv]; rfl
  obtain ⟨x, hx⟩ : ∃ x : prT B (wild p K), x.1 = contra (g * b)⁻¹ := ⟨⟨_, mem_parabolicAtPlaces_iff.2 fun v m i j l => (tr ..).trans
    ((sub_eq_zero.1 (low v m j i j.2 (lab_lt_lab_iff.1 l).1.le)).trans (Matrix.one_apply_ne (lab_lt_lab_iff.1 l).1.ne))⟩, rfl⟩
  refine ⟨b * (contra (L x).1⁻¹)⁻¹, mul_mem (borel_le_parabolic (BorelIwasawa.mem_stb_iff_part_mem.1 sb).1) (inv_mem (mem_parabolicAtPlaces_iff.2 fun v m i j l => by rw [tr, hL v m, if_neg l.ne])), ?_, fun v m i j l => ?_⟩
  · rw [map_mul, map_inv 𝔴]
    refine mul_mem mb (inv_mem ((Sh.WeightEigenvalues.mem_cong_wild dv).2 fun v m i j => ?_))
    rw [dst, Matrix.sub_apply, tr, hL v m, hx, tr]
    split_ifs with e
    · exact (Sh.WeightEigenvalues.mem_cong_wild (g := g * b) dv).1 (by rw [map_mul]; exact mul_mem (part_mem_cong _ h) mb) v m i j
    · rw [Matrix.one_apply_ne' (ne_of_apply_ne _ e), sub_self, norm_zero]; exact norm_nonneg _
  · rw [show g * (b * (contra (L x).1⁻¹)⁻¹) = contra ((L x)⁻¹ * x).1⁻¹ by simp [hx, contra_eq, mul_assoc], Matrix.sub_apply, tr, ← Matrix.transpose_one]
    exact lev_uni hL x⁻¹ _ (.inr (by simp)) m l
end

theorem mem_ints_of_valuation_le_one {g : GA K N} {i j} (h : ∀ v, Valued.v ((evG v g).val i j) ≤ 1) : g.val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := h

set_option maxHeartbeats 600000 in
theorem exists_geo (X : Side p K) (le : B.V ⊆ wild p K) (rep : GA K N ⧸ WildIntegralSubgroup p N K → GeneralLinearOver K N) :
    ∃ (ι : Type) (_ : Finite ι) (t : ι → ℤ) (ht mv a : _), IsGeo p (stab p B) rep t ht mv a := by
  have := (finite_wild p K).fintype
  obtain ⟨β, cβ, rβ⟩ := exists_beta B (wild p K)
  obtain ⟨L, cL, hL⟩ := exists_lev B (finite_wild p K)
  obtain ⟨τ, hτ⟩ := exists_tau B (T := wild p K)
  have d (v) (t : Fin N → (Af K)ˣ) : (evG v (diag t)).val = .diagonal fun i => ev v (t i).val := map_diag ..
  obtain ⟨ν, lc, mul, ν0, unit⟩ : ∃ ν : prT B (wild p K) → Option (wild p K × Fin N) → ℤ, Continuous ν ∧ (∀ x y, ν (x * y) = ν x + ν y) ∧ (∀ x, ν x none = 0) ∧
      ∀ x μ, x.1 ∈ stab p B → (diag (τ (μ + ν x)))⁻¹ * ((L x).1 * diag (τ μ)) ∈ WildIntegralSubgroup p N K := by
    choose f lc mul val using exists_nu B (T := wild p K)
    let ν (x) (i : Option (wild p K × Fin N)) := i.elim 0 fun i => f i.1 i.2 x
    replace mul (x y) : ν (x * y) = ν x + ν y := funext fun i => by cases i <;> simp [ν, mul]
    have int (x μ) (h : x.1 ∈ stab p B) (i j) : (𝔴 ((diag (τ (μ + ν x)))⁻¹ * ((L x).1 * diag (τ μ)))).val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := mem_ints_of_valuation_le_one fun v => by
      rw [evalGL_part]; split_ifs with m
      swap; · by_cases c : i = j <;> simp [Matrix.one_apply, c]
      rw [← map_inv, ← τ.map_neg_eq_inv, (evG v).map_mul, (evG v).map_mul, Units.val_mul, Units.val_mul, d, d, Matrix.diagonal_mul, Matrix.mul_diagonal, hL v m]
      split_ifs with e
      swap; · simp
      rw [map_mul, map_mul, hτ _ v m, hτ _ v m]
      by_cases c : B.Has v i ∧ B.Has v j
      · simpa [c] using ((mem_stab X le).1 h).2 x (by simp) v i j c.1 c.2
      obtain rfl := (blockIndex_eq_iff.1 e.symm).resolve_right c
      rw [and_self] at c
      have := val ⟨v, m⟩ j x
      rw [dl, if_neg c] at this
      rw [this, if_neg c, if_neg c, ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      simp only [Pi.neg_apply, Pi.add_apply, ν, Option.elim]; omega
    refine ⟨ν, continuous_pi fun i => by cases i; exacts [continuous_const, (lc _ _).continuous], mul, fun _ => rfl, fun x μ h => mem_cong_one.2 ⟨int x μ h, ?_⟩⟩
    have := int x⁻¹ (μ + ν x) (inv_mem h)
    rw [add_assoc, ← mul, mul_inv_cancel, Sh.Meta.Tm.hom_one mul, add_zero, L.map_inv] at this
    rwa [← map_inv 𝔴, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  obtain ⟨t, t0, hE⟩ : ∃ t : Option (wild p K × Fin N) → ℤ, t none = 1 ∧ ∀ v ∈ wild p K, ∀ i j, (‖ev v (τ t j).1‖ ≤ ‖ev v (τ t i).1‖ → lab B v i ≤ lab B v j) ∧
      (‖ev v (τ (-t) j).1‖ ≤ ‖ev v (τ (-t) i).1‖ → lab B v j ≤ lab B v i) := by
    refine ⟨fun i => i.elim 1 fun i => (i.2.1 : ℤ) - B.o i.1, rfl, fun v m i j => ?_⟩
    rw [Valued.toNormedField.norm_le_iff, Valued.toNormedField.norm_le_iff]
    simp only [hτ _ v m, WithZero.exp_le_exp, lab, Pi.neg_apply, Option.elim]
    split_ifs <;> omega
  have ds (μ) : diag (τ μ) ∈ stab p B := (mem_stab X le).2 ⟨mem_parabolicAtPlaces_iff.2 fun v _ => d v _ ▸ Matrix.blockTriangular_diagonal _, fun x m v i j a _ => by
    obtain ⟨μ, rfl⟩ : ∃ μ, x = diag (τ μ) := by obtain rfl | rfl := List.mem_pair.1 m; exacts [⟨μ, rfl⟩, ⟨-μ, by rw [τ.map_neg_eq_inv, map_inv]⟩]
    rw [d, Matrix.diagonal_apply]; split_ifs
    · rw [hτ _ v (le a.1), if_pos a]; rfl
    · simp⟩
  clear hτ
  have := QuotientGroup.discreteTopology (isOpen_wildIntegralSubgroup (p := p) (N := N) (K := K))
  have cτ : Continuous τ := continuous_of_discreteTopology
  have cn : Continuous fun z => ((β z)⁻¹ * L (β z)).1 := continuous_subtype_val.comp (cβ.inv.mul (cL.comp cβ))
  refine ⟨_, inferInstance, t, fun z => ν (β z), fun z μ => if μ none = 0 then 1 else rep ↑(z * ((β z)⁻¹ * L (β z)).1 * diag (τ (μ - ν (β z)))), fun μ m => diag (τ (μ + m • t)),
    fun _ => if_pos rfl, fun b h => ?_, (IsLocallyConstant.iff_continuous _).2 (lc.comp cβ), fun μ => ?_, fun _ _ => ds _,
    fun μ μ' m => by rw [← map_inv, ← map_mul, inv_mul_eq_div, ← τ.map_sub_eq_div, add_sub_add_right_eq_sub, zero_smul, add_zero], fun μ C c => ?_, fun M ne dv μ V hV => ?_⟩
  · lift b to prT B (wild p K) using h.1
    refine ⟨ν b, fun z => ⟨funext fun μ => congrArg _ (congrArg rep (QuotientGroup.eq.2 ?_).symm), by rw [rβ, mul]⟩⟩
    simpa [rβ, mul, mul_assoc, ← sub_sub] using unit b (μ - ν (β z) - ν b) h
  · exact (IsLocallyConstant.of_discrete fun q => if μ none = 0 then 1 else rep q).comp_continuous
      (QuotientGroup.continuous_mk.comp ((continuous_id.mul cn).mul (continuous_diag_adelicGL.comp (cτ.comp (continuous_const.sub (lc.comp cβ))))))
  · filter_upwards [eventually_gt_atTop (μ none).natAbs, contract (p := p) (τ (-μ)) (τ (-t)) (c.image cn) (cong_nhds one_ne_zero)] with m ne k z mz
    replace k := k _ ⟨z, mz, rfl⟩ fun v hv i j l => lev_uni hL _ _ (.inl rfl) hv ((hE v hv i j).2 l)
    rw [← τ.map_nsmul_eq_pow, ← τ.map_add_eq_mul, smul_neg, ← neg_add, τ.map_neg_eq_inv, diag.map_inv] at k
    rw [if_neg (by simp [ν0, t0]; omega), add_sub_cancel_right]
    exact congrArg rep (QuotientGroup.eq.2 (by simpa [WildIntegralSubgroup, mul_assoc] using k)).symm
  · have : NeZero M := ⟨ne⟩
    filter_upwards [contract (p := p) (τ μ) (τ t) (isCompact_cong (p := M)) hV] with m k u nr
    rw [← τ.map_nsmul_eq_pow, ← τ.map_add_eq_mul] at k
    have ma := ds (μ + m • t)
    generalize diag (τ (μ + m • t)) = a at k nr ma ⊢
    obtain ⟨b, sb, mb, low⟩ := exists_low hL dv nr.2
    have ww : 𝔴 (𝔴 b) = 𝔴 b := by simp [part_part]
    have wi : 𝔴 (a * 𝔴 b * a⁻¹) = a * 𝔴 b * a⁻¹ := by simpa only [inv_inv] using conj_wild ww a⁻¹
    have st : 𝔴 b ∈ stab p B := (mem_stab X le).2 ⟨by rw [Subgroup.mem_comap, ww]; exact sb, fun x m v i j _ _ =>
      entry_mem_integers_of_mem_cong (p := M) (a := x) (by obtain rfl | rfl := List.mem_pair.1 m; exacts [mb, inv_mem mb]) i j v⟩
    refine ⟨a * 𝔴 b * a⁻¹, mul_mem (mul_mem ma st) (inv_mem ma), ⟨wi, by simpa [mul_assoc] using mb⟩, ?_⟩
    have := k _ (mul_mem nr.2 mb) fun v hv i j l => by rw [map_mul, evalGL_part, if_pos hv, ← map_mul]; exact low v hv i j ((hE v hv i j).1 l)
    rwa [show a * (a⁻¹ * u * a * 𝔴 b) * a⁻¹ = u * (a * 𝔴 b * a⁻¹) by group, map_mul, wi, nr.1] at this

end ArtinAllFields.EF.Op.BoundedChains
