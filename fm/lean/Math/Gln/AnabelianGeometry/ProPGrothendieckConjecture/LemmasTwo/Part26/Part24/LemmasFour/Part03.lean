import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part22
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_power_basis_coeff_value_le {F K : Type} [Field F] [Field K] [Algebra K F] {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) {n : ℕ} (τ : Fin n → RingAut F) (hτ : ∀ i c, τ i (algebraMap K F c) = algebraMap K F c)
    (M : IntermediateField K F) [FiniteDimensional K M] (le : Module.finrank K M ≤ n) (hi : ∀ i, ∀ a ∈ M, v (τ i a) = v a) {w : F} (hw : w ∈ M) (h : v w ≤ 1)
    (h' : ∀ i j, i ≠ j → 1 ≤ v (τ i w - τ j w)) (a : F) (ha : a ∈ M) : ∃ b : Fin n → K, a = ∑ i, algebraMap K F (b i) * w ^ i.1 ∧ ∀ i, v (algebraMap K F (b i)) ≤ v a := by
  have key : ∀ (b : Fin n → K) k, v (algebraMap K F (b k)) ≤ v (∑ i, algebraMap K F (b i) * w ^ i.1) := fun b =>
    et_coef hv (fun i => τ i w) (fun i => by rwa [hi i w hw]) h' _ (v.nonneg _) fun j => by
      rw [← hi j (∑ i, algebraMap K F (b i) * w ^ i.1) (sum_mem fun i _ => mul_mem (M.algebraMap_mem _) (pow_mem hw _))]
      simp [hτ]
  have li : LinearIndependent K fun i : Fin n => (⟨w, hw⟩ : M) ^ i.1 := by
    refine Fintype.linearIndependent_iff.mpr fun b hb k => ?_
    have e : ∑ i, algebraMap K F (b i) * w ^ i.1 = 0 := by simpa [Algebra.smul_def] using congrArg Subtype.val hb
    have := key b k
    rw [e, map_zero] at this
    simpa using le_antisymm this (v.nonneg _)
  have sp := li.span_eq_top_of_card_eq_finrank' (le_antisymm li.fintype_card_le_finrank (by rwa [Fintype.card_fin]))
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (sp.ge (Submodule.mem_top (x := ⟨a, ha⟩)))
  have e : a = ∑ i, algebraMap K F (b i) * w ^ i.1 := by simpa [Algebra.smul_def] using congrArg Subtype.val hb.symm
  exact ⟨b, e, e ▸ key b⟩
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {s : F}
theorem exists_norm_le_one_far_from_finset {I : Type} (S : Finset I) (t : I → Qb p) (h : ∀ i, ‖t i‖ ≤ 1) : ∃ c : Qb p, ‖c‖ ≤ 1 ∧ ∀ i ∈ S, 1 ≤ ‖c - t i‖ := by
  classical
  have m : (X * ∏ i ∈ S, (X - C (t i))).Monic := monic_X.mul (monic_prod_X_sub_C _ _)
  have d : 0 < (X * ∏ i ∈ S, (X - C (t i))).degree := natDegree_pos_iff_degree_pos.1 (by rw [natDegree_X_mul (monic_prod_X_sub_C _ _).ne_zero]; omega)
  obtain ⟨c, e⟩ := IsAlgClosed.exists_root (X * ∏ i ∈ S, (X - C (t i)) - C 1) (by rw [degree_sub_C d]; exact d.ne')
  replace e : ‖c‖ * ∏ i ∈ S, ‖c - t i‖ = 1 := by
    rw [← norm_prod, ← norm_mul, ← norm_one (α := Qb p)]
    simpa [eval_prod, sub_eq_zero] using congrArg norm (sub_eq_zero.1 (by simpa [eval_prod] using e) : c * ∏ i ∈ S, (c - t i) = 1)
  have c1 : ‖c‖ ≤ 1 := not_lt.1 fun o => e.not_gt (one_lt_mul_of_lt_of_le o (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => not_lt.1 fun l =>
    o.not_ge (by simpa using (IsUltrametricDist.norm_add_le_max (c - t i) (t i)).trans (max_le l.le (h i)))))
  refine ⟨c, c1, fun i m => not_lt.1 fun l => e.not_lt ?_⟩
  rw [← Finset.mul_prod_erase _ _ m, mul_left_comm]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l (mul_le_one₀ c1 (by positivity) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le c1 (by simpa using h j))))
variable (nv : H.NormalizedValueCondition p v)
include nv
theorem exists_integral_forall_one_le_valuation_linearMap {I : Type} (S : Finset I) (φ : I → F →ₗ[Qb p] F) (h : ∀ i ∈ S, ∃ a ∈ L, v a ≤ 1 ∧ 1 ≤ v (φ i a)) : ∃ a ∈ L, v a ≤ 1 ∧ ∀ i ∈ S, 1 ≤ v (φ i a) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp, by simp⟩
  | insert q S _ ih =>
    obtain ⟨z, z1, z2, z3⟩ := ih fun i m => h i (Finset.mem_insert_of_mem m)
    obtain ⟨a, a1, a2, a3⟩ := h q (Finset.mem_insert_self _ _)
    have sm := abv_smul_eq_norm_mul nv.2
    have (i : I) : ∃ t : Qb p, ‖t‖ ≤ 1 ∧ ∀ c : Qb p, ‖c‖ ≤ 1 → v (φ i z + c • φ i a) < 1 → v (φ i z + t • φ i a) < 1 := by
      by_cases o : ∃ c : Qb p, ‖c‖ ≤ 1 ∧ v (φ i z + c • φ i a) < 1
      exacts [o.imp fun _ k => ⟨k.1, fun _ _ _ => k.2⟩, ⟨0, by simp, fun c k l => absurd ⟨c, k, l⟩ o⟩]
    choose t t1 t2 using this
    obtain ⟨c, c1, c2⟩ := exists_norm_le_one_far_from_finset (insert q S) t t1
    refine ⟨z + c • a, add_mem z1 (L.smul_mem a1), abv_add_le_of_le_of_le nv.1 z2 (sm c a ▸ mul_le_one₀ c1 (v.nonneg _) a2), fun i m => not_lt.1 fun l => ?_⟩
    rw [map_add, map_smul] at l
    have k := abv_sub_lt_of_lt_of_lt nv.1 l (t2 i c c1 l)
    rw [add_sub_add_left_eq_sub, ← sub_smul, sm] at k
    replace k := (le_mul_of_one_le_left (v.nonneg _) (c2 i m)).trans_lt k
    rcases Finset.mem_insert.1 m with rfl | m
    · exact a3.not_gt k
    · exact (z3 i m).not_gt (lt_of_eq_of_lt (congrArg v (add_sub_cancel_right _ _).symm) (abv_sub_lt_of_lt_of_lt nv.1 l ((sm c _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right c1 (v.nonneg _) k))))
theorem discrete_subfield_step_of_separated_conjugates (p2 : p ≠ 2) (le : L ≤ L') [FiniteDimensional L (extendScalars le)] {n : ℕ} (fr : Module.finrank L (extendScalars le) ≤ n) (τ : Fin n → RingAut F) (fx : ∀ i, ∀ a ∈ L, τ i a = a)
    (hi : ∀ i, ∀ a ∈ L', v (τ i a) = v a) (sp : ∀ i j, i ≠ j → ∃ a ∈ L', v a ≤ 1 ∧ 1 ≤ v (τ i a - τ j a)) (hs : IsSmoothWithCoordinate v D L s) (A : Finset L') :
    ∃ (N : Subfield F) (ϖ : Qb p), N ≤ L'.toSubfield ∧ (∀ a ∈ A, a.1 ∈ N) ∧ algebraMap _ F ϖ ∈ N ∧ ∀ a ∈ N, (a ≠ 0 → ∃ n : ℤ, v a = ‖ϖ‖ ^ n) ∧ (v a ≤ 1 → ∃ b : Fin p → N, v (a - ∑ i, s ^ i.1 * (b i).1 ^ p) < 1) := by
  classical
  have hv := nv.1
  have vp := (H.val_prime_pos_and_lt_one nv).2
  have h0 := (s0_holds p F v D L p2 hv nv.2 s hs).1
  let T (i) : F →ₗ[Qb p] F := (AlgEquiv.ofRingEquiv (f := τ i) fun c => fx i _ (L.algebraMap_mem c)).toLinearMap
  obtain ⟨z, zL, vz, hd⟩ := exists_integral_forall_one_le_valuation_linearMap nv (L := L') (Finset.univ.offDiag) (fun q => T q.1 - T q.2) fun q m => sp _ _ (Finset.mem_offDiag.1 m).2.2
  have zR : z ∈ abvIntegerSubring hv := vz
  have hd' : ∀ i j, i ≠ j → 1 ≤ v (τ i (z ^ p) - τ j (z ^ p)) := fun i j e => by
    by_contra! c
    have a : τ j z ∈ abvIntegerSubring hv := (hi j z zL).trans_le vz
    have := et_frob hv vp 1 (sub_mem (show τ i z ∈ abvIntegerSubring hv from (hi i z zL).trans_le vz) a) a
    rw [v.map_sub, pow_one, sub_add_cancel, ← map_pow (τ i), ← map_pow (τ j)] at this
    have := et_tr hv this c
    rw [add_sub_cancel_right, map_pow] at this
    exact this.not_ge (one_le_pow₀ (hd (i, j) (by simp [e])))
  have wL := pow_mem zL p
  choose β eβ _ using fun a : L' => exists_power_basis_coeff_value_le hv τ (fun i c => fx i _ c.2) (extendScalars le) fr hi wL (pow_mem zR p) hd' a a.2
  obtain ⟨N, ϖ, n1, n2, n3, n4⟩ := hs.2.1 ((insert ⟨z, zL⟩ (insert ⟨_, pow_mem wL n⟩ A)).biUnion fun a => Finset.univ.image (β a))
  replace n2 (a) (m) (i) := n2 (β a i) (Finset.mem_biUnion.2 ⟨a, m, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have iN : ∀ x ∈ N, x ∈ N⟮z ^ p⟯ := fun x hx => N⟮z ^ p⟯.algebraMap_mem ⟨x, hx⟩
  have aN (a : L') (m : ∀ i, (β a i).1 ∈ N) : a.1 ∈ N⟮z ^ p⟯ := by
    rw [eβ a]
    exact sum_mem fun i _ => mul_mem (iN _ (m i)) (pow_mem (mem_adjoin_simple_self _ _) _)
  have zN : z ∈ N⟮z ^ p⟯ := aN ⟨z, zL⟩ (n2 _ (by simp))
  have dg := degree_sum_fin_lt fun i => (⟨_, n2 ⟨_, pow_mem wL n⟩ (by simp) i⟩ : N)
  have hm := monic_X_pow_sub dg
  have e0 : aeval (z ^ p) (X ^ n - ∑ i : Fin n, C (⟨_, n2 ⟨_, pow_mem wL n⟩ (by simp) i⟩ : N) * X ^ i.1) = 0 := by
    simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_C]
    exact sub_eq_zero.2 (eβ ⟨_, pow_mem wL n⟩)
  have hI : IsIntegral N (z ^ p) := ⟨_, hm, e0⟩
  have := adjoin.finiteDimensional hI
  have NL : ∀ a ∈ N⟮z ^ p⟯, a ∈ L' := fun a m => (adjoin_simple_le_iff (K := L'.toSubfield.toIntermediateField fun c : N => le (n1 c.2))).2 wL m
  have sq := exists_power_basis_coeff_value_le hv τ (fun i c => fx i _ (n1 c.2)) N⟮z ^ p⟯ (by
    rw [adjoin.finrank hI]
    exact natDegree_le_iff_degree_le.2 ((minpoly.min N _ hm e0).trans ((degree_sub_le _ _).trans (max_le (degree_X_pow_le n) dg.le)))) (fun i a m => hi i a (NL a m)) (mem_adjoin_simple_self _ _) (pow_mem zR p) hd'
  refine ⟨N⟮z ^ p⟯.toSubfield, ϖ, NL, fun a ha => aN a (n2 a (by simp [ha])), iN _ n3, fun a ha => ?_⟩
  obtain ⟨b, e, hb⟩ := sq a ha
  refine ⟨fun a0 => ?_, fun va => ?_⟩
  · obtain ⟨i, -, hi⟩ := hv.finset_image_add_of_nonempty (fun i : Fin n => algebraMap N F (b i) * (z ^ p) ^ i.1) (Finset.nonempty_of_sum_ne_zero (e ▸ a0))
    rw [← e, map_mul] at hi
    have : v a = v (b i).1 := le_antisymm (hi.trans (mul_le_of_le_one_right (v.nonneg _) (pow_mem (pow_mem zR p) _))) (hb i)
    rw [this]
    exact (n4 _ (b i).2).1 fun c => a0 (by simpa [c] using this)
  choose m hm using fun i => (n4 _ (b i).2).2 ((hb i).trans va)
  have vm (i j) : (m i j).1 ∈ abvIntegerSubring hv := et_le1 hp.out.ne_zero ((map_pow v _ _).trans_le ((h0 (fun j => ⟨m i j, n1 (m i j).2⟩) j).trans (et_int hv (hm i) ((hb i).trans va))))
  refine ⟨fun j => ⟨∑ i, (m i j).1 * z ^ i.1, N⟮z ^ p⟯.sum_mem fun i _ => mul_mem (iN _ (m i j).2) (pow_mem zN _)⟩, et_tr hv (b := ∑ i, (∑ j, s ^ j.1 * m i j ^ p) * (z ^ p) ^ i.1) ?_ ?_⟩
  · rw [e, ← Finset.sum_sub_distrib]
    exact abv_sum_lt_one_of_forall_lt_one hv fun i _ => by rw [← sub_mul]; exact abv_mul_lt_of_lt_of_le_one (hm i) (pow_mem (pow_mem zR p) i)
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine abv_sum_lt_one_of_forall_lt_one hv fun j _ => ?_
    have := abv_mul_lt_of_lt_of_le_one (abv_sum_pow_sub_sum_pow_lt_one hv vp (s := Finset.univ) (f := fun i => m i j * z ^ i.1) fun i _ => mul_mem (vm i j) (pow_mem zR i)) (pow_mem (show s ∈ abvIntegerSubring hv from hs.1.2.1) j)
    rw [v.map_sub]
    convert this using 2
    rw [sub_mul, mul_comm, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
theorem local_function_descends_tame_step {n : ℕ} (np : ¬ p ∣ n) (τ : Fin n → RingAut F) (fx : ∀ i, ∀ a ∈ L, τ i a = a) (hi : ∀ i, ∀ a ∈ L', τ i a ∈ L' ∧ v (τ i a) = v a) (le : L ≤ L') (i₀) (h₀ : ∀ a ∈ L', τ i₀ a = a)
    (hL : ∀ t, (∀ (σ : RingAut F) (e : Equiv.Perm (Fin n)), (∀ i, ∀ b ∈ L', σ (τ i b) = τ (e i) b) → σ t = t) → t ∈ L) (sL : s ∈ L) {W} (pt : IsSpecialFibrePoint₂ p v W) {a b} (aL : a ∈ L) (m : b ∈ ModelLocalRing L' s W) (l : v (a - b) < 1) :
    ∃ b ∈ ModelLocalRing L s W, v (a - b) < 1 := by
  obtain ⟨y, yW, ey, β, β1, β2, β3⟩ := m
  have yL : y ∈ L := by
    rcases ey with rfl | rfl
    exacts [sL, inv_mem sL]
  have v1 {c} (m : c ∈ ModelChart L' y) : v c ≤ 1 := pt.1 _ (mem_of_mem_modelChart pt yW m)
  have RL : Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1})) ≤ L.toSubring := Subring.closure_le.2 (Set.insert_subset yL (by rintro _ ⟨c, -, rfl⟩; exact L.algebraMap_mem c))
  have mv (i) {c} (m : c ∈ ModelChart L' y) : τ i c ∈ ModelChart L' y := ⟨(hi i c m.1).1, m.2.map (AlgEquiv.ofRingEquiv (f := τ i) fun r : Subring.closure _ => fx i _ (RL r.2))⟩
  let J : Ideal (integralChartSubring L' y) :=
    { carrier := {c | ∃ γ ∈ integralChartSubring L' y, v (a * c - γ) < 1}
      add_mem' := fun ⟨γ, g, o⟩ ⟨γ', g', o'⟩ => ⟨γ + γ', add_mem g g', by convert et_alt nv.1 o o' using 2; push_cast; ring⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      smul_mem' := fun r c ⟨γ, g, o⟩ => ⟨γ * r, mul_mem g r.2, by convert abv_mul_lt_of_lt_of_le_one o (v1 r.2) using 2; rw [smul_eq_mul]; push_cast; ring⟩ }
  have jm (i) {c γ} (c1 : c ∈ L') (g : γ ∈ ModelChart L' y) (o : v (a * c - γ) < 1) : v (a * τ i c - τ i γ) < 1 := by
    rwa [← fx i a aL, ← map_mul, ← map_sub, (hi i _ (sub_mem (mul_mem (le aL) c1) g.1)).2]
  let f : (integralChartSubring L' y)[X] := ∏ i, (X - C ⟨τ i β, mv i β1⟩)
  have f1 : f.map (Ideal.Quotient.mk J) = X ^ n := by
    have (i : Fin n) : Ideal.Quotient.mk J ⟨τ i β, mv i β1⟩ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ⟨_, mv i β3, jm i β1.1 β3 (by rw [← sub_mul]; exact abv_mul_lt_of_lt_of_le_one l (v1 β1))⟩
    simp [f, Polynomial.map_prod, this]
  have f2 : f.map (integralChartSubring L' y).subtype = ∏ i, (X - C (τ i β)) := by simp [f, Polynomial.map_prod]
  have f3 (k) : (f.coeff k).1 = (∏ i, (X - C (τ i β))).coeff k := by rw [← f2, coeff_map]; rfl
  obtain ⟨k, kn, k1⟩ : ∃ k ∈ Finset.range n, ¬ W.valuation (f.coeff k) < 1 := by
    by_contra! c
    have e : (∏ i, (X - C (τ i β))).eval β = 0 := by rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h₀ β β1.1])
    have dn : (∏ i, (X - C (τ i β))).natDegree = n := by simp
    rw [eval_eq_sum_range, Finset.sum_range_succ, (monic_prod_X_sub_C _ _).coeff_natDegree, dn, one_mul, add_eq_zero_iff_eq_neg] at e
    have := W.valuation.map_sum_lt one_ne_zero fun k m => show W.valuation ((∏ i, (X - C (τ i β))).coeff k * β ^ k) < 1 by simpa [β2, f3] using c k m
    simp [e, β2] at this
  replace k1 : W.valuation (f.coeff k) = 1 := ((W.valuation_le_one_iff _).2 (mem_of_mem_modelChart pt yW (f.coeff k).2)).eq_of_not_lt k1
  obtain ⟨γ, g, o⟩ : f.coeff k ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [← coeff_map, f1, coeff_X_pow, if_neg (Finset.mem_range.1 kn).ne])
  have kL : (f.coeff k).1 ∈ L := hL _ fun σ e u => by
    rw [f3]
    conv_rhs => rw [← Equiv.prod_comp e fun i => X - C (τ i β)]
    refine (coeff_map (σ : F →+* F) k).symm.trans (congrArg (coeff · k) ((Polynomial.map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => ?_)))
    rw [Polynomial.map_sub, map_X, map_C, ← u _ _ β1.1]
    rfl
  have k0 : (f.coeff k).1 ≠ 0 := fun e => by simp [e] at k1
  have vn : v n = 1 := (nv.1.apply_natCast_le_one (n := n) (by simp) (map_one v)).eq_of_not_lt (by simpa using not_abv_intCast_lt_one_of_not_dvd nv.1 (H.val_prime_pos_and_lt_one nv).2 (n := n) (by exact_mod_cast np))
  have n0 : (n : F) ≠ 0 := fun e => by simp [e] at vn
  refine ⟨(n : F)⁻¹ * (∑ i, τ i γ) * (f.coeff k).1⁻¹, ⟨y, yW, ey, _, ⟨kL, (f.coeff k).2.2⟩, k1, ?_⟩, ?_⟩
  · rw [inv_mul_cancel_right₀ k0]
    refine ⟨mul_mem (inv_mem (_root_.natCast_mem _ n)) (hL _ fun σ e u => by simp only [map_sum, u _ _ g.1, Equiv.sum_comp e fun i => τ i γ]), .mul ?_ (.sum _ fun i _ => (mv i g).2)⟩
    exact isIntegral_algebraMap (R := Subring.closure _) (x := ⟨(n : F)⁻¹, Subring.subset_closure (.inr ⟨(n : Qb p)⁻¹, by simp [← nv.2, vn], by simp⟩)⟩)
  · have := abv_mul_lt_of_lt_of_le_one (abv_mul_lt_of_lt_of_le_one (abv_sum_lt_one_of_forall_lt_one nv.1 (s := Finset.univ) fun i _ => jm i (le kL) g o) (b := (n : F)⁻¹) (by simp [vn])) (pt.1 _ ((W.valuation_le_one_iff (f.coeff k).1⁻¹).1 (by simp [k1])))
    convert this using 2
    simp only [fx _ _ kL, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
