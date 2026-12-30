import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.GeometricTail
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc Filter Topology
open WithZero (exp log)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem)
variable {K W I : Type} [Field K] [NumberField K] [CommRing W] [IsDomain W] {j m : ℕ} [hj : Fact j.Prime] {e : AddChar ℚ W} [Fintype I] [DecidableEq I]

theorem sum_line (o : ℤ) {t : ℚ} (h : e (j ^ (m + 1) * t) = 1) :
    ∑ c ∈ .range (j ^ (2 * (m + 1))), (if ∃ z : ℤ, (c : ℚ) / j ^ (m + 1) - o = j * z then e (c / j ^ (m + 1) * t) else 0) = j ^ m * if e (j * t) = 1 then e (o * t) else 0 := by
  have pos := hj.out.pos
  obtain ⟨r, q, lt, rfl⟩ : ∃ (r : ℕ) (q : ℤ), r < j ∧ o = r + j * q := ⟨(o : ZMod j).val, o / j, ZMod.val_lt _, by rw [ZMod.val_intCast, Int.emod_add_mul_ediv]⟩
  have cn (z : ℕ) : ((j ^ (m + 1) * (r + j * z) : ℕ) : ℚ) / j ^ (m + 1) = r + j * z := by push_cast; exact mul_div_cancel_left₀ _ (NeZero.ne _)
  have mem z : j ^ (m + 1) * (r + j * z) ∈ Finset.range (j ^ (2 * (m + 1))) ↔ z ∈ Finset.range (j ^ m) := by
    rw [Finset.mem_range, Finset.mem_range, two_mul, pow_add j (m + 1) (m + 1), Nat.mul_lt_mul_left (by positivity), pow_succ]
    constructor <;> intro _ <;> nlinarith
  trans ∑ z ∈ .range (j ^ m), e (r * t) * e (j * t) ^ z
  · refine (Finset.sum_of_injOn (fun z => j ^ (m + 1) * (r + j * z)) (fun a _ b _ k => by simpa [pos.ne'] using k) (fun z => (mem z).2) (fun c k n => if_neg ?_) fun z _ => ?_).symm
    · rintro ⟨z, eq⟩
      rw [sub_eq_iff_eq_add, div_eq_iff (NeZero.ne _)] at eq
      have eq : (c : ℤ) = j ^ (m + 1) * (r + j * (z + q)) := by qify; rw [eq]; push_cast; ring
      have : (0 : ℤ) ≤ r + j * (z + q) := nonneg_of_mul_nonneg_right (eq ▸ Int.natCast_nonneg c) (by positivity)
      obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (a := z + q) (by zify at lt pos; by_contra! c; nlinarith)
      obtain rfl : c = j ^ (m + 1) * (r + j * y) := by rw [hy] at eq; exact_mod_cast eq
      exact n ⟨y, (mem y).1 k, rfl⟩
    rw [cn, if_pos ⟨z - q, by push_cast; ring⟩, ← e.map_nsmul_eq_pow, ← e.map_add_eq_mul, nsmul_eq_mul]; congr 1; ring
  split_ifs with c
  · have : e (q • (j * t)) = 1 := e.toAddMonoidHom.ker.zsmul_mem (x := j * t) c q
    rw [show ((r + j * q : ℤ) : ℚ) * t = r * t + q • (j * t) by simp; ring, e.map_add_eq_mul, this]; simp [c]
  have := geom_sum_mul (e (j * t)) (j ^ m)
  rw [← e.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← pow_succ, h, sub_self] at this
  rw [← Finset.mul_sum, (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 c), mul_zero, mul_zero]

variable (σ : I ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 K))

def node (c : I → Fin (j ^ (2 * m))) : K := ∑ d, ((c d : ℕ) / (j : ℚ) ^ m) • integralBasis K (σ d)

theorem dv_node_sub_one_iff_exists_mul (c : I → Fin (j ^ (2 * m))) : IsWildMultiple j (node σ c - 1) ↔ ∃ x : 𝓞 K, node σ c - 1 = j * x :=
  isWildMultiple_iff fun v n => Valuation.map_sub_le _ (Valuation.map_sum_le _ fun d _ => by
    rw [Rat.smul_def, map_mul, integralBasis_apply]
    exact mul_le_one' (by simp [valuation_tame n, valuation_nat_le]) (int_le v _)) (map_one _).le

theorem norm_node {c : I → Fin (j ^ (2 * m))} (h : IsWildMultiple j (node σ c - 1)) : padicValRat j (Algebra.norm ℚ (node σ c)) = 0 := by
  obtain ⟨x, e⟩ := (dv_node_sub_one_iff_exists_mul σ c).1 h
  obtain ⟨r, k⟩ := Algebra.norm_one_add_smul (j : ℤ) x
  rw [show node σ c = ((1 + (j : ℤ) • x : 𝓞 K) : K) by simp [eq_add_of_sub_eq' e], ← Algebra.coe_norm_int, k, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd, Nat.cast_zero]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp

theorem sum_nodes (he : ∀ x, e x = 1 ↔ ¬ j ∣ x.den) (l : K) : ∀ᶠ m : ℕ in atTop, ∑ c : I → Fin (j ^ (2 * (m + 1))),
    (if IsWildMultiple j (node σ c - 1) then tr e (node σ c * l) else 0) = (j ^ m) ^ Fintype.card I * if Perp e (j * l) then tr e l else 0 := by
  let t d := Algebra.trace ℚ K (integralBasis K (σ d) * l)
  let b := (RingOfIntegers.basis K).reindex σ.symm
  have hb (x : 𝓞 K) : (x : K) = ∑ d, (b.equivFun x d : ℚ) • integralBasis K (σ d) := by
    conv_lhs => rw [← b.sum_equivFun x]
    simp [b, Rat.smul_def, -Module.Basis.sum_repr]
  have pr (r : I → ℚ) : tr e ((∑ d, r d • integralBasis K (σ d)) * l) = ∏ d, e (r d * t d) := by
    simp only [tr_apply, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
    exact map_sum e.toAddMonoidHom (fun d => r d * t d) .univ
  have one : (1 : K) = _ := hb 1
  filter_upwards [eventually_all.2 fun d => (tendsto_add_atTop_nat 1).eventually (eventually_one he (t d))] with m h
  have := Finset.prod_congr (s₁ := .univ) rfl fun d _ => sum_line (b.equivFun 1 d) (h d)
  simp only [Finset.sum_range, Fintype.prod_sum, Finset.prod_mul_distrib, Fintype.prod_ite_zero, ← pr, ← one, one_mul, Finset.prod_const] at this
  refine (Finset.sum_congr rfl fun c _ => if_congr ?_ rfl rfl).trans (this.trans (congrArg _ (if_congr ?_ rfl rfl)))
  · rw [dv_node_sub_one_iff_exists_mul, Classical.skolem, b.equivFun.surjective.exists]
    refine exists_congr fun x => ?_
    rw [node, one, hb x, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp only [← sub_smul, smul_smul]
    exact ⟨Fintype.linearIndependent_iffₛ.1 ((integralBasis K).linearIndependent.comp _ σ.injective) _ _, fun k => by simp only [k]⟩
  rw [perp_iff, σ.surjective.forall]
  refine forall_congr' fun d => ?_
  rw [mul_assoc, ← nsmul_eq_mul, ← nsmul_eq_mul, tr_apply, map_nsmul (Algebra.trace ℚ K), mul_comm l]

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
