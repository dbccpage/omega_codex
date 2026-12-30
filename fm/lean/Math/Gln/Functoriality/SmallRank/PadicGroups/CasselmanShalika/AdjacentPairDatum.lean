import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.SimpleAffineRoots
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a b : SymplecticIndex₂ n}
theorem mem_unitaryIwahori_of_matrix_eq_blockEmbedding {r : ℕ} {f : Fin r → OddUnitaryIndex n} (hf : Function.Injective f) {M : Matrix (Fin r) (Fin r) (Fv F v)}
    {g : OddUnitaryAtPlace n v} (hg : mat g = Φ f M)
    (h1 : ∀ p q, ‖M p q‖ ≤ 1) (h2 : ∀ p q, pp (f p) < pp (f q) → ‖M p q‖ ≤ (qv v)⁻¹) : g ∈ UnitaryIwahori n v := by
  refine mem_I.2 ⟨fun i j => ?_, fun i j l => ?_⟩ <;> rw [hg]
  · by_cases hi : ∃ p, i = f p
    · by_cases hj : ∃ q, j = f q
      · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj; rw [blockEmbedding_apply_apply hf]; exact h1 p q
      · push Not at hj; rw [Φ_off _ (.inr hj), one_apply]; split_ifs <;> simp
    · push Not at hi; rw [Φ_off _ (.inl hi), one_apply]; split_ifs <;> simp
  · have ij : i ≠ j := fun z => by rw [z] at l; exact l.false
    by_cases hi : ∃ p, i = f p
    · by_cases hj : ∃ q, j = f q
      · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj; rw [blockEmbedding_apply_apply hf]; exact h2 p q l
      · push Not at hj; rw [Φ_off _ (.inr hj), one_apply_ne ij, norm_zero]; exact (inv_pos.2 (residueCard_pos₃ v)).le
    · push Not at hi; rw [Φ_off _ (.inl hi), one_apply_ne ij, norm_zero]; exact (inv_pos.2 (residueCard_pos₃ v)).le
theorem hne (hw : wtB n a = wtB n b + 1) : a ≠ b := fun e => by subst e; omega
theorem εG_one {i : OddUnitaryIndex n} (h : εG a b i = 1) : i = l a ∨ i = l b.swap := by
  rcases i with c | c
  · simp only [εG, Sum.elim_inl, ε] at h
    split_ifs at h with x y <;> first | omega | exact x.imp (congrArg _) (congrArg _)
  · simp [εG] at h
theorem εG_neg {i : OddUnitaryIndex n} (h : εG a b i = -1) : i = l b ∨ i = l a.swap := by
  rcases i with c | c
  · simp only [εG, Sum.elim_inl, ε] at h
    split_ifs at h with x y <;> first | omega | exact y.imp (congrArg _) (congrArg _)
  · simp [εG] at h
theorem εG_bd (i : OddUnitaryIndex n) : -1 ≤ εG a b i ∧ εG a b i ≤ 1 := by
  rcases i with c | c
  · simp only [εG, Sum.elim_inl, ε]; split_ifs <;> omega
  · simp [εG]
section gen
variable {k : Type} [Field k] [StarRing k]
def YAm (c : k) : Matrix (Fin 4) (Fin 4) k := !![1, 0, 0, 0; c, 1, 0, 0; 0, 0, 1, 0; 0, 0, -star c, 1]
set_option maxHeartbeats 2000000 in
theorem reflection_conj_root_matrix (c : k) : SAm * XAm c * SAm = YAm c := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [SAm, XAm, YAm, Matrix.mul_apply, Fin.sum_univ_four]
set_option maxHeartbeats 4000000 in
theorem reflection_rootElem_product_eq {c : k} (hc : c ≠ 0) : SAm * XAm c * SAm * XAm (-c⁻¹) * SAm =
    !![-c⁻¹, 1, 0, 0; 0, c, 0, 0; 0, 0, (star c)⁻¹, 1; 0, 0, 0, -star c] := by
  rw [reflection_conj_root_matrix]
  have : star c ≠ 0 := by simpa using hc
  ext p q; fin_cases p <;> fin_cases q <;> simp [SAm, XAm, YAm, Matrix.mul_apply, Fin.sum_univ_four, hc, this]
end gen
variable (hw : wtB n a = wtB n b + 1)
include hw
theorem position_adjacent_pair : pp (l a) = pp (l b) + 1 ∧ pp (l b.swap) = pp (l a.swap) + 1 := by
  simp only [position_isotropic_eq_weight, borelWeight_swap_eq_neg]; omega
set_option maxHeartbeats 4000000 in
theorem xA_I {c : Fv F v} (hc : ‖c‖ ≤ 1) : xA (hne hw) (nsw hw) c ∈ UnitaryIwahori n v := by
  have := position_adjacent_pair hw
  refine mem_unitaryIwahori_of_matrix_eq_blockEmbedding (quadrupleIndex_injective (hne hw) (nsw hw)) rfl (fun p q => ?_) fun p q l => ?_
  · fin_cases p <;> fin_cases q <;> simp [XAm, hc]
  · fin_cases p <;> fin_cases q <;> simp [XAm, f4, (residueCard_pos₃ v).le] at l ⊢ <;> omega
set_option maxHeartbeats 4000000 in
theorem conj_adjacentRootElement_mem_unitaryIwahori {c : Fv F v} (hc : ‖c‖ ≤ (qv v)⁻¹) :
    sA (hne hw) (nsw hw) * xA (hne hw) (nsw hw) c * (sA (hne hw) (nsw hw))⁻¹ ∈ UnitaryIwahori n v := by
  have := position_adjacent_pair hw
  have c1 : ‖c‖ ≤ 1 := hc.trans (qInv_lt (v := v)).le
  rw [sA_inv]
  refine mem_unitaryIwahori_of_matrix_eq_blockEmbedding (quadrupleIndex_injective (hne hw) (nsw hw)) (M := YAm c) (by
    rw [mat_mul, mat_mul]; change Φ (f4 a b) SAm * Φ (f4 a b) (XAm c) * Φ (f4 a b) SAm = _
    rw [← Φ_mul (quadrupleIndex_injective (hne hw) (nsw hw)), ← Φ_mul (quadrupleIndex_injective (hne hw) (nsw hw)), reflection_conj_root_matrix])
    (fun p q => ?_) fun p q l => ?_
  · fin_cases p <;> fin_cases q <;> simp [YAm, c1]
  · fin_cases p <;> fin_cases q <;> simp [YAm, f4, (residueCard_pos₃ v).le] at l ⊢ <;> first | omega | simpa using hc
theorem conj_adjacentRootElement_entry (c : Fv F v) :
    mat (sA (hne hw) (nsw hw) * xA (hne hw) (nsw hw) c * (sA (hne hw) (nsw hw))⁻¹) (l b) (l a) = c := by
  rw [sA_inv, mat_mul, mat_mul]
  change ((Φ (f4 a b) SAm * Φ (f4 a b) (XAm c) * Φ (f4 a b) SAm : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) (l b) (l a)) = c
  rw [← Φ_mul (quadrupleIndex_injective (hne hw) (nsw hw)), ← Φ_mul (quadrupleIndex_injective (hne hw) (nsw hw)), reflection_conj_root_matrix]
  exact (blockEmbedding_apply_apply (quadrupleIndex_injective (hne hw) (nsw hw)) (YAm c) 1 0).trans (by simp [YAm])
omit hw in
theorem matrix_mul_single_apply_eq_ite (M : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) (p q : OddUnitaryIndex n) (x : Fv F v) (i j) :
    (M * single p q x) i j = if j = q then M i p * x else 0 := by
  rw [mul_apply, Finset.sum_eq_single p (fun k _ h => by simp [single_apply, Ne.symm h]) (by simp)]
  by_cases e : j = q
  · simp [single_apply, e]
  · simp [single_apply, e, Ne.symm e]
theorem mat_mul_xA_inv_apply_eq_zero {j : OddUnitaryAtPlace n v} (d0 : mat j (l a) (l a) ≠ 0) :
    mat (j * (xA (hne hw) (nsw hw) (mat j (l a) (l b) / mat j (l a) (l a)))⁻¹) (l a) (l b) = 0 := by
  have H := ne4 (hne hw) (nsw hw)
  rw [xA_inv, mat_mul, mat_xA, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.add_apply,
    matrix_mul_single_apply_eq_ite, matrix_mul_single_apply_eq_ite, if_pos rfl, if_neg H.2.2.2.2.2.2.1]
  field_simp; ring
theorem sA_conj_mul_xA_inv_mem_iwahori {g0 : OddUnitaryAtPlace n v} (hg0 : g0 ∈ UnitaryIwahori n v) {c : Fv F v} (hc : ‖c‖ ≤ 1) (z : mat (g0 * (xA (hne hw) (nsw hw) c)⁻¹) (l a) (l b) = 0) :
    sA (hne hw) (nsw hw) * (g0 * (xA (hne hw) (nsw hw) c)⁻¹) * (sA (hne hw) (nsw hw))⁻¹ ∈ UnitaryIwahori n v := by
  have gI : g0 * (xA (hne hw) (nsw hw) c)⁻¹ ∈ UnitaryIwahori n v := mul_mem hg0 (inv_mem (xA_I hw hc))
  have r : IsSimpleAffineRoot₂ a b 0 := .inl ⟨rfl, hw⟩
  have f0 : (fun i : OddUnitaryIndex n => (0 : ℤ) * εG a b i) = fun _ => 0 := by funext; simp
  have P : Pg (τG (hne hw)) (fun _ => 0) = fun i => pp i - (wtB n a - wtB n b + (2 * n + 1) * 0) * εG a b i := by
    rw [← f0]; exact r.reflection_action_point
  have wa := borelWeight_bounds a; have wb := borelWeight_bounds b; have sa := borelWeight_swap_eq_neg a; have sb := borelWeight_swap_eq_neg b
  have hE : ∀ i j, pp j ≤ pp i → (wtB n a - wtB n b + (2 * n + 1) * 0) * (εG a b i - εG a b j) > pp i - pp j →
      ‖mat (g0 * (xA (hne hw) (nsw hw) c)⁻¹) i j‖ ≤ (qv v)⁻¹ := by
    intro i j l x
    have K1 : wtB n a - wtB n b + (2 * n + 1) * 0 = 1 := by omega
    rw [K1, one_mul] at x
    have b1 := εG_bd (a := a) (b := b) i; have b2 := εG_bd (a := a) (b := b) j
    have D : εG a b i - εG a b j = 2 := by
      by_contra h
      have : pp i = pp j := by omega
      rw [← eq_iff_position_eq] at this; subst this; omega
    rcases εG_one (show εG a b i = 1 by omega) with rfl | rfl <;>
      rcases εG_neg (show εG a b j = -1 by omega) with rfl | rfl
    · rw [z, norm_zero]; exact (inv_pos.2 (residueCard_pos₃ v)).le
    · simp only [position_isotropic_eq_weight, borelWeight_swap_eq_neg] at l x; omega
    · simp only [position_isotropic_eq_weight, borelWeight_swap_eq_neg] at l x; omega
    · have := twin gI (position_adjacent_pair hw).1 (by rw [z, norm_zero]; exact (inv_pos.2 (residueCard_pos₃ v)).le)
      rwa [indexSwap_isotropic, indexSwap_isotropic] at this
  have hE2 : ∀ i j, pp i < pp j → pp i - pp j - (wtB n a - wtB n b + (2 * n + 1) * 0) * (εG a b i - εG a b j) <
      -(2 * n + 1) → ‖mat (g0 * (xA (hne hw) (nsw hw) c)⁻¹) i j‖ ≤ (qv v)⁻¹ ^ 2 := by
    intro i j l x
    exfalso
    have K1 : wtB n a - wtB n b + (2 * n + 1) * 0 = 1 := by omega
    rw [K1, one_mul] at x
    have b1 := εG_bd (a := a) (b := b) i; have b2 := εG_bd (a := a) (b := b) j
    have := neg_le_position_and_le i; have := neg_le_position_and_le j
    rcases εG_one (show εG a b i = 1 by omega) with rfl | rfl <;> simp only [position_isotropic_eq_weight, borelWeight_swap_eq_neg] at * <;> omega
  have := (mon_sA (v := v) (hne hw) (nsw hw)).bd (P ▸ bd_root r gI hE hE2)
  rwa [sA_inv] at this ⊢
set_option maxHeartbeats 4000000 in
variable (v) in
def AdjacentPairRankOneDatum : R1 (UnitaryIwahori n v) where
  s := sA (hne hw) (nsw hw)
  X := {g | ∃ c : Fv F v, ‖c‖ ≤ 1 ∧ g = xA (hne hw) (nsw hw) c}
  xI := by rintro _ ⟨c, hc, rfl⟩; exact xA_I hw hc
  dec j hj := by
    have d := I_diag hj (l a)
    have d0 : mat j (l a) (l a) ≠ 0 := fun z => by simp [z] at d
    have hc : ‖mat j (l a) (l b) / mat j (l a) (l a)‖ ≤ 1 := by rw [norm_div, d, div_one]; exact (mem_I.1 hj).1 _ _
    exact ⟨_, ⟨_, hc, rfl⟩, sA_conj_mul_xA_inv_mem_iwahori hw hj hc (mat_mul_xA_inv_apply_eq_zero hw d0)⟩
  ss := by
    have := mul_inv_cancel (sA (hne hw) (nsw hw) : OddUnitaryAtPlace n v); rw [sA_inv] at this; rw [this]; exact one_mem _
  un := by
    rintro _ ⟨c, hc, rfl⟩ hn
    have c1 : ‖c‖ = 1 := hc.eq_or_lt.resolve_right fun l => hn (conj_adjacentRootElement_mem_unitaryIwahori hw ((norm_lt_one_iff c).1 l))
    have c0 : c ≠ 0 := by intro z; simp [z] at c1
    have := position_adjacent_pair hw
    refine ⟨_, ⟨c⁻¹, by simp [c1], rfl⟩, ?_⟩
    rw [show sA (hne hw) (nsw hw) * xA (hne hw) (nsw hw) c * (sA (hne hw) (nsw hw) * xA (hne hw) (nsw hw) c⁻¹ *
      (sA (hne hw) (nsw hw))⁻¹)⁻¹ = sA (hne hw) (nsw hw) * xA (hne hw) (nsw hw) c * sA (hne hw) (nsw hw) *
        xA (hne hw) (nsw hw) (-c⁻¹) * sA (hne hw) (nsw hw) by
      simp only [_root_.mul_inv_rev, inv_inv, sA_inv, xA_inv, mul_assoc]]
    refine mem_unitaryIwahori_of_matrix_eq_blockEmbedding (quadrupleIndex_injective (hne hw) (nsw hw)) (M := !![-c⁻¹, 1, 0, 0; 0, c, 0, 0; 0, 0, (star c)⁻¹, 1; 0, 0, 0, -star c])
      (by
        rw [mat_mul, mat_mul, mat_mul, mat_mul]
        change Φ (f4 a b) SAm * Φ (f4 a b) (XAm c) * Φ (f4 a b) SAm * Φ (f4 a b) (XAm (-c⁻¹)) * Φ (f4 a b) SAm = _
        rw [← Φ_mul (quadrupleIndex_injective (hne hw) (nsw hw)), ← Φ_mul (quadrupleIndex_injective (hne hw) (nsw hw)), ← Φ_mul (quadrupleIndex_injective (hne hw) (nsw hw)),
          ← Φ_mul (quadrupleIndex_injective (hne hw) (nsw hw)), reflection_rootElem_product_eq c0]) (fun p q => ?_) fun p q l => ?_
    · fin_cases p <;> fin_cases q <;> simp [c1]
    · fin_cases p <;> fin_cases q <;> simp [f4, (residueCard_pos₃ v).le] at l ⊢ <;> omega
  op := I_open
end UnitaryLift.UnitaryCasselmanShalika₂
