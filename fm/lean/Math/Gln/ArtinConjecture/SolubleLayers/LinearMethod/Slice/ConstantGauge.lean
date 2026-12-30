import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.PluckerVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.RelativeGauge
namespace ArtinSoluble.L.SliceTheory
open Charts

namespace RigidFromResidual
open Matrix Module
variable {K k ι Q H : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem space_mono {a e : K} (ha : a ≠ 0) (he : e ≠ 0) {A B : Matrix ι ι K} {d : ι → K} (hd : ∀ z, d z ≠ 0) {c : ι → ι} (hc : c.Involutive)
    (h : ∀ z w, B z w * d w = e * d z * A (c z) (c w)) :
    space (graphVec a B) = (space (graphVec a A)).map (LagrangianBundles.mono (Sum.map c c) (Sum.elim d fun z => e * d z)) := by
  refine (Submodule.map_comap_eq_of_surjective (fun v => ?_) _).symm.trans (congrArg _ ?_)
  · refine ⟨(v / Sum.elim d fun z => e * d z) ∘ Sum.map c c, ?_⟩
    ext (z | z) <;> simp [hc z, mul_div_cancel₀, hd, he]
  ext v
  rw [Submodule.mem_comap, mem_space_graphVec ha, mem_space_graphVec ha, funext_iff, funext_iff]
  refine .trans (forall_congr' fun z => ?_) hc.surjective.forall.symm
  change e * d z * v (.inr (c z)) = ∑ w, B z w * (d w * v (.inl (c w))) ↔ v (.inr (c z)) = ∑ w, A (c z) w * v (.inl w)
  rw [← hc.bijective.sum_comp fun w => A (c z) w * v (.inl w), ← mul_right_inj' (b := v _) (mul_ne_zero he (hd z)), Finset.mul_sum]
  simp only [← mul_assoc, h]

theorem rank_le {A : Matrix Q ι K} (W : Submodule K (Q → K)) [Finite Q] (Y : Finset ι) (h : ∀ j ∉ Y, A.col j ∈ W) : A.rank ≤ finrank K W + Y.card := by
  classical
  rw [rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_)) ((Submodule.finrank_add_le_finrank_add_finrank W _).trans
    (Nat.add_le_add_left ((finrank_span_finset_le_card (Y.image A.col)).trans Finset.card_image_le) _))
  rintro _ ⟨j, rfl⟩
  by_cases m : j ∈ Y
  exacts [Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_image_of_mem _ m)), Submodule.mem_sup_left (h j m)]

theorem eq_zero [Fintype Q] [DecidableEq Q] {A : Matrix ι ι K} {e : Q → ι} (h : A.rank ≤ (A.submatrix e e).rank) {v} (hv : v ∈ LinearMap.range A.mulVecLin)
    (z : ∀ i, v (e i) = 0) : v = 0 := by
  let f := LinearMap.funLeft K K e ∘ₗ (LinearMap.range A.mulVecLin).subtype
  have a := rank_le (A := A.submatrix e e) (LinearMap.range f) ∅ fun j _ => ⟨⟨A.col (e j), Pi.single (e j) 1, by simp⟩, rfl⟩
  have b : _ = A.rank := f.finrank_range_add_finrank_ker
  rw [Finset.card_empty] at a
  exact congrArg Subtype.val (LinearMap.ker_eq_bot'.1 (Submodule.finrank_eq_zero (S := LinearMap.ker f) |>.1 (by omega)) ⟨v, hv⟩ (funext z))

variable [IsAlgClosed K] [CharZero K] [Field k] [IsAlgClosed k] [Uncountable k] [Fintype Q] [DecidableEq Q] [Fintype H] [DecidableEq H] [Group H]
  {p r R : ℕ} [Fact p.Prime] [CharP k p] {S : G.TwistRankBound.Sp K k} {ω : H →* ℤˣ} {g : G.Pair Q K} {P : G.Pair (Q × H) K}

theorem const (h : GaugeRigidity.Residual p r S ω g P) (hR : r * Fintype.card H = R) (rk : (G.diff P).rank ≤ R) (sk : ∀ t, (g t)ᵀ = -g t)
    (big : 24 * (r + R + R * Fintype.card H) + 16 + G.enough r ≤ Fintype.card Q) {d : Q × H → K} (hd : ∀ z, d z ≠ 0) {e : K} (he : e = 1 ∨ e = -1)
    (mem : ∀ t j, (fun z => ∑ y, P false z (j, y) * d (j, y) - d z * (e * g t z.1 j)) ∈ LinearMap.range (G.diff P).mulVecLin) :
    ∃ c, ∀ z, d z = c := by
  obtain ⟨g', U, red, hU, sp⟩ := h.base
  replace sp : G.Spec (G.ents g) (G.ents U) := .trans (S.spec fun x => red _ _ _) sp
  let M : Matrix (Q × H) Q K := of fun z j => ∑ y, P false z (j, y) * d (j, y) - d z * (e * g false z.1 j)
  obtain ⟨Y, cY, hY⟩ := (h.good false).tight (e • g false) (by
      rcases he with rfl | rfl
      · rw [one_smul]
      · rw [neg_one_smul, ← sk]; exact funext fun J => det_transpose ((g false).submatrix _ _))
    Q (.refl _) R (.span K (Set.range M.row)) (by rw [← rank_eq_finrank_span_row]; exact (rank_le (A := M) _ ∅ fun j _ => mem false j).trans rk)
    (by omega) (fun i x => d (i, x)) fun i x => Submodule.subset_span ⟨(i, x), rfl⟩
  replace mem : ∀ t, ∀ j ∉ Y, (fun z => g false z.1 j * d (j, 1) - d z * (e * g t z.1 j)) ∈ LinearMap.range (G.diff P).mulVecLin := fun t j m => by
    obtain ⟨c, hc⟩ : ∃ c, ∀ y, d (j, y) = c := ⟨_, fun y => hY j m y 1⟩
    simpa only [hc, ← Finset.sum_mul, (h.good false).row] using mem t j
  have low : (g false - G.gauge (fun i => d (i, 1)) (e • g true)).rank ≤ r + R + R * Fintype.card H := by
    refine (rank_le ((LinearMap.range (G.diff P).mulVecLin).map (LinearMap.funLeft K K (·, 1))) Y fun j m =>
      ⟨_, Submodule.smul_mem _ (d (j, 1))⁻¹ (mem true j m), funext fun i => ?_⟩).trans
      (add_le_add ((Submodule.finrank_map_le _ _).trans (le_add_left rk)) cY)
    have := hd (j, 1)
    simp [G.gauge]; field_simp
  obtain rfl := he.resolve_right fun he => GaugeRigidity.Rel.not_transposed (R := r + R + R * Fintype.card H)
    (Ring.two_ne_zero (by rw [ringChar.eq k p]; exact h.odd)) hU sp (by omega) (by omega) (fun i => hd (i, 1)) (by rwa [he, neg_one_smul, ← sk] at low)
  rw [one_smul] at low
  obtain ⟨Z, cZ, hZ⟩ := G.Gauge.const_of_rank (GaugeRigidity.Rel.indep hU sp) (fun i => hd (i, 1)) low (h.rank.trans (by omega))
  have card : G.enough r < (Y ∪ Z)ᶜ.card := by have := Y.card_union_le Z; rw [Finset.card_compl]; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt card)
  rw [Finset.mem_compl, Finset.notMem_union] at hj
  have := eq_zero (rk.trans (hR.ge.trans (h.le_rank (ι := ↥(Y ∪ Z)ᶜ) (.subtype _) (by rw [Fintype.card_coe]; exact card.le)))) (mem false j hj.1) (by
    rintro ⟨⟨i, m⟩, x⟩
    have hi := Finset.notMem_union.1 (Finset.mem_compl.1 m)
    simp [(hY i hi.1 x 1).trans (hZ i hi.2 j hj.2), mul_comm])
  refine ⟨d (j, 1), fun ⟨i, x⟩ => ?_⟩
  rcases eq_or_ne i j with rfl | ne
  · exact hY i hj.1 x 1
  · have : g false i j * d (j, 1) - d (i, x) * (1 * g false i j) = 0 := congrFun this (i, x)
    exact mul_left_cancel₀ ((h.good false).base.ne i j ne) (by linear_combination -this)

end RigidFromResidual

variable {p : ℕ} [Fact p.Prime] (r : ℕ) (H : Type) [Fintype H] [DecidableEq H] [Group H]

theorem exists_rigid : ∃ n, ∀ (K k Q : Type) [Field K] [IsAlgClosed K] [CharZero K] [Uncountable K] [Field k] [IsAlgClosed k] [Uncountable k]
    [CharP k p] [Fintype Q] [DecidableEq Q] (S : G.TwistRankBound.Sp K k) (ω : H →* ℤˣ) (g : G.Pair Q K) (P : G.Pair (Q × H) K) (c : H →* H) (a : Bool → K),
    n ≤ Fintype.card Q → GaugeRigidity.Residual p r S ω g P → (G.diff P).rank ≤ r * Fintype.card H → Function.Involutive c →
    (∀ t, IsSkew (Prod.map id c) (P t)) → (∀ t, a t ≠ 0) → LagrangianBundles.Rigid c (r * Fintype.card H) fun t => graphVec (a t) (P t) := by
  refine ⟨max (GaugeRigidity.lineCountBound r (Fintype.card H)) (24 * (r + r * Fintype.card H + r * Fintype.card H * Fintype.card H) + 16 + G.enough r), ?_⟩
  intro K k Q _ _ _ _ _ _ _ _ _ _ S ω g P c a big h rk hc sk ha
  rw [max_le_iff] at big
  refine ⟨fun t e => ha t (by simpa only [graphVec_sel_eq_mul_pminor, pminor_empty, mul_one, Pi.zero_apply] using congrFun e (sel ∅)), ?_, fun w hw => ?_, fun d e hd H z z' => ?_⟩
  · rw [finrank_flag ha, rk.antisymm (h.le_rank (.refl Q) (by omega))]
  · have e : ∀ t, w t (sel ∅) = a t := fun t => by rw [hw.form, graphVec_sel_eq_mul_pminor, pminor_empty, mul_one]
    choose P' hP using fun t => exists_graphVec (hw.pluck t) (e t ▸ ha t)
    simp only [e] at hP
    obtain rfl := funext hP
    obtain ⟨d, hd, k | k⟩ := h.equivalent big.1 (P := P')
      (funext fun x => mul_left_cancel₀ (ha x.1) (by simpa only [graphVec_sel_eq_mul_pminor, G.polys] using hw.form x.1 x.2))
      (by have := hw.rank; rw [finrank_flag ha] at this; omega)
    · refine ⟨d⁻¹, 1, by simpa using hd, fun t => ?_⟩
      rw [LagrangianBundles.move, LagrangianBundles.flipPerm, if_pos rfl, ← Sum.map_id_id]
      refine RigidFromResidual.space_mono (c := id) (ha t) (by simp) (fun z => inv_ne_zero (hd z)) (fun _ => rfl) fun z w => ?_
      have := hd z
      simp [k, G.gauge]; field_simp
    · refine ⟨d, -1, hd, fun t => ?_⟩
      rw [LagrangianBundles.move, LagrangianBundles.flipPerm, if_neg (by decide)]
      refine RigidFromResidual.space_mono (c := Prod.map id c) (ha t) (by simp) hd (fun z => Prod.ext rfl (hc _)) fun z w => ?_
      have := hd z
      rw [sk t w z]; simp [k, G.gauge]; field_simp
  suffices ∃ c, ∀ z, d z = c from this.elim fun c e => by rw [e, e]
  refine RigidFromResidual.const h rfl rk (fun t => ?_) big.2 hd (e := (e : ℤ)) (by rcases Int.units_eq_one_or e with rfl | rfl <;> simp) fun t j => ?_
  · ext i j
    change g t j i = -g t i j
    rw [← (h.good t).col (i, c 1) j, ← (h.good t).row (i, 1) j, ← Finset.sum_neg_distrib, ← hc.bijective.sum_comp]
    exact Finset.sum_congr rfl fun y _ => sk t (i, 1) (j, y)
  have m : Sum.elim (Pi.single j 1) (g t · j) ∘ Sum.map Prod.fst Prod.fst ∈ space (graphVec (a t) (P t)) := by
    rw [mem_space_graphVec (ha t)]; ext z
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Pi.single_apply, (h.good t).row]
  obtain ⟨u, hu, v, hv, s⟩ := Submodule.mem_sup.1 (H (Sum.elim (Pi.single j 1) (g t · j))
    (by cases t; exacts [Submodule.mem_sup_right m, Submodule.mem_sup_left m]))
  rw [mem_space_graphVec (ha _)] at hu hv
  refine ⟨u ∘ .inl, Eq.trans (b := (P false).mulVec ((u + v) ∘ .inl) - (u + v) ∘ .inr) ?_ ?_⟩
  · simp [G.diff, Pi.add_comp, hu, hv, Matrix.mulVec_add]
  rw [s]; ext z
  by_cases e1 : e = 1 <;> simp [LagrangianBundles.flipPerm, LagrangianBundles.flipCoef, e1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Pi.single_apply]
  ring

end ArtinSoluble.L.SliceTheory
