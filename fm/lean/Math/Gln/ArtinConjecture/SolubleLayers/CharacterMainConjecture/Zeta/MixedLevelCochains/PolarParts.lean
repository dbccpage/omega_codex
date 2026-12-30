import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.Frame
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.Fourier

noncomputable section
namespace ArtinSoluble.C.Zeta.MixedLevelCochains
open NumberField Module
open scoped Z.K Matrix
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime]
  {X : Z.K.CMTypeData k p} {r N L q : ℕ} {V Mx : Set (Pl K)} {n : Type} [Fintype n] [DecidableEq n] {a : K × UnitsAt V → ℤ}

theorem mem_ball {y y' : n → k} {α δ : k} {c : ℂ} (h : (n → k) → ℤ) (α0 : α ≠ 0) (δ0 : δ ≠ 0) (hy : EisensteinKronecker.Dvd X L (y' - y))
    (hα : ∀ σ : X.Φ, (p : ℝ) ^ L ≤ ‖X.ι (σ.1 α)‖) (hc : ‖X.ι c‖ ≤ ∏ b : n × X.Φ, ‖X.ι (b.2.1 α)‖)
    (per : ∀ l x, (∀ i, IsIntegral ℤ (x i / α)) → h (l + x) = h l) (supp : ∀ l, h l ≠ 0 → ∀ i, IsIntegral ℤ (δ * l i)) :
    (fun l => h l * (c * EisensteinKronecker.chr y' l)) ∈ EisensteinKronecker.ball X L y := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : AddSubgroup (n → k), ∀ x, x ∈ P ↔ ∀ i, IsIntegral ℤ (x i / α) :=
    ⟨.pi .univ fun _ => (integralClosure ℤ k).toSubring.toAddSubgroup.comap (.mulRight α⁻¹), fun x => by
      simp [AddSubgroup.mem_pi, mem_integralClosure_iff, div_eq_mul_inv]⟩
  have eq (l x : n → k) : (l : _ ⧸ P) = x ↔ ∀ i, IsIntegral ℤ ((l i - x i) / α) := QuotientAddGroup.eq_iff_sub_mem.trans (hP _)
  obtain ⟨M, M0, hM⟩ := exists_nat (mul_ne_zero δ0 α0)
  obtain ⟨Q, _, f, -, hf⟩ := exists_code_nat (K := k) .univ M0
  have fin : (QuotientAddGroup.mk (s := P) '' h.support).Finite := finite_of_code (fun l i => f (δ * l i)) fun l hl x hx e =>
    (eq _ _).2 fun i => DividesAt.isInt (V := .univ) (by
      rw [← dividesAt_mul_left_iff (mul_ne_zero δ0 α0), mul_one, mul_assoc, mul_div_cancel₀ _ α0, mul_sub]
      exact (hM _).trans (hf (.int (supp l hl i)) (.int (supp x hx i)) (congrFun e i))) (by simp [DividesAt])
  convert (EisensteinKronecker.ball X L y).sum_mem (t := fin.toFinset) fun x _ =>
    (EisensteinKronecker.ball X L y).zsmul_mem (AddSubgroup.subset_closure ⟨α, x.out, y', c, hy, fun σ m => hα ⟨σ, m⟩, hc, rfl⟩) (h x.out) using 1
  ext l
  obtain ⟨x, e⟩ := QuotientAddGroup.mk_out_eq_mul P l
  simp only [← eq, QuotientAddGroup.out_eq', Finset.sum_apply, Pi.smul_apply, Set.indicator_apply, Set.mem_setOf_eq, smul_ite,
    smul_zero, Finset.sum_ite_eq, e, per l x ((hP _).1 x.2)]
  by_cases z : h l = 0
  · simp [z]
  · rw [if_pos (fin.mem_toFinset.2 ⟨l, z, rfl⟩)]; simp

variable (V Mx N) in
def integralTestFunctions : AddSubgroup (K × UnitsAt V → ℤ) where
  carrier := {a | KoszulCochains.IsPeriodicBoundedSupport V Mx N Vᶜ a ∧ ∀ y, a (0, y) = a (0, 1)}
  zero_mem' := ⟨⟨.of_forall fun _ => rfl, 0, by simp⟩, fun _ => rfl⟩
  add_mem' a b := ⟨a.1.map₂ b.1 (· + ·) rfl, fun y => congrArg₂ (· + ·) (a.2 y) (b.2 y)⟩
  neg_mem' a := ⟨a.1.map (-·) rfl, fun y => congrArg (-·) (a.2 y)⟩

instance : DistribMulAction (UnitsAt V) (integralTestFunctions N V Mx) where
  smul g a := ⟨fun z => a.1 (g • z), a.2.1.smul g, fun y => by simp only [KoszulCochains.smul_eq, mul_zero]; exact (a.2.2 _).trans (a.2.2 _).symm⟩
  one_smul a := Subtype.ext (funext fun z => congrArg a.1 (one_smul (UnitsAt V) z))
  mul_smul g h a := Subtype.ext (funext fun z => congrArg a.1 (mul_comm h g ▸ mul_smul h g z))
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem coe_smul (g : UnitsAt V) (a : integralTestFunctions N V Mx) : (g • a).1 = pull g a.1 := rfl

theorem isTest (a : integralTestFunctions N V Mx) : IsTest V Mx N a.1 := a.2.1.isTest le_rfl

open Classical in
def cut (i : _ ⧸ one V (q : K)) (a : K × UnitsAt V → ℤ) (z : K × UnitsAt V) : ℂ := if (z.2 : _ ⧸ one V (q : K)) = i then a z else 0

theorem isTest_cut [NeZero q] (h : IsTest V Mx N a) (i : _ ⧸ one V (q : K)) : IsTest V ∅ 0 (cut i a) := by
  obtain ⟨M, h0, h1, h2, -⟩ := h
  refine ⟨q * M, mul_pos (NeZero.pos q) h0, fun x y h => ?_, fun x x' y y' h k => ?_, by simp⟩
  · have := DividesAt.dividesAt_mul_left (h1 x y fun e => h (by simp [cut, e])) (.nat q)
    simpa [Near, DividesAt, mul_assoc] using this
  · simp only [cut]
    rw [one_eq.2 ((DividesAt.dvd (dvd_mul_right q M)).trans k),
      h2 x x' y y' ((DividesAt.dvd (dvd_mul_left M q)).trans h) ((DividesAt.dvd (dvd_mul_left M q)).trans k)]

theorem test_periods {φ : K × UnitsAt V → ℂ} (h : IsTest V Mx N φ) (x : K) : (periods fun y => φ (x, y)).FiniteIndex := by
  obtain ⟨M, h0, -, h2, -⟩ := h
  have := finiteIndex V (c := (M : K)) (mod_cast h0.ne')
  exact Subgroup.finiteIndex_of_le (H := one V (M : K)) fun z hz y =>
    h2 _ _ _ _ (by simp [Near]) (one_eq.1 (QuotientGroup.mk_mul_of_mem y hz))

def denom (p r L N : ℕ) : ℕ := p ^ (2 * (r + 1)) * (p ^ L * (N * (N * p)))

theorem denom_ne (h : N ≠ 0) : denom p r L N ≠ 0 := by simp [denom, h, hp.out.ne_zero]

namespace Frame
variable (S : Frame X r V Mx n)

open Classical in
theorem term_mem (h : IsTest V Mx N a) {β : k} (β0 : β ≠ 0) (int : IsIntegral ℤ (algebraMap k K β))
    (dv : DividesAt V ((p ^ L : ℕ) : K) (algebraMap k K β)) {c : ℂ} (hc : ‖X.ι c‖ * ‖X.ι (∏ i, S.σ i (algebraMap k K β))‖ ≤ 1)
    (i : _ ⧸ one V ((p ^ L : ℕ) : K)) (y : UnitsAt V) :
    (fun x => if DividesAt V 1 (x * algebraMap k K β) then c * (cut i a (x, y) * psi V (x / y.1)) else 0) ∘ S.co.symm ∈
      EisensteinKronecker.ball X L (S.y (i.out.1 : K)⁻¹) := by
  by_cases hy : (y : _ ⧸ one V ((p ^ L : ℕ) : K)) = i
  swap
  · simp only [cut, if_neg hy, zero_mul, mul_zero, ite_self]; exact zero_mem _
  obtain ⟨M, h0, h1, h2, -⟩ := h
  simp only [Near, sub_zero, Nat.cast_one] at h1
  have M0 : (M : K) ≠ 0 := mod_cast h0.ne'
  obtain ⟨α, α0, α1, α2⟩ := S.exists_alpha β0 M0
  obtain ⟨D, D0, hD⟩ := S.exists_co
  obtain ⟨z, z1, z2⟩ := HeckeSeries₂.approx S.finite (c := algebraMap k K β * M) (mul_ne_zero (by simpa) M0) fun _ => (y.1 : K)⁻¹
  replace z1 := (DividesAt.rfl.dividesAt_mul_right (.nat M)).trans fun v m => z1 ⟨v, m⟩
  replace z2 := (DividesAt.rfl.dividesAt_mul_left (V := Vᶜ) (.int int)).trans z2
  convert mem_ball (X := X) (L := L) (y := S.y (i.out.1 : K)⁻¹) (y' := S.y z) (c := c) (δ := D * (M * β))
    (fun l => if DividesAt V 1 (S.co.symm l * algebraMap k K β) then a (S.co.symm l, y) else 0) α0 (by simp [D0, h0.ne', β0])
    ?_ (S.res_surj.forall.2 fun j => ?_) ?_ (fun l x hx => ?_) (fun l hl j => ?_) using 1
  · refine funext (S.co.surjective.forall.2 fun x => ?_)
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply, cut, if_pos hy]
    by_cases e : a (x, y) = 0
    · simp [e]
    split_ifs with d
    swap; · simp
    rw [mul_left_comm, EisensteinKronecker.chr, y_co, Algebra.trace_trace, HeckeSeries₂.psi_eq (t := z * x)]
    · exact fun v m => le_of_eq_of_le (congrArg _ (by ring)) ((d.trans (DividesAt.rfl.mul z1) v m).trans (map_one _).le)
    · exact fun v m => (DividesAt.trans (h1 x y e) (z2.mul .rfl) v m).trans (map_one _).le
  · rw [← map_sub, ← sub_add_sub_cancel z (y.1 : K)⁻¹]
    exact S.dvd_y ((dv.trans z1).add (dividesAt_inv_sub_inv_iff.2 (one_eq.1 (hy.trans i.out_eq'.symm))))
  · rw [α1]
    exact le_inv_of_le_inv₀ (by simpa) ((S.dividesAt_iff_norm_le.1 dv j).trans (by simp [norm_p]))
  · rw [S.prod_eq, Algebra.norm_algebraMap_of_basis S.b] at hc
    simp only [α1]
    rw [Finset.prod_inv_distrib, ← one_div, le_div_iff₀ (Finset.prod_pos fun _ _ => by simpa), Fintype.prod_prod_type_right]
    simpa using hc
  · obtain ⟨d, e⟩ := α2 x hx
    rw [map_add, add_mul]
    exact if_congr ⟨fun h v m => by simpa using Valuation.map_sub_le _ (h v m) (d v m), fun h => h.add d⟩
      (h2 _ _ _ _ (by rw [Near, add_sub_cancel_left]; exact e) (by simp [Near])) rfl
  · obtain ⟨d, e⟩ := ite_ne_right_iff.1 hl
    have := hD ((M * β) • S.co.symm l) (by
      convert (d.dividesAt_mul_left (.nat M)).isInt (mul_assoc (M : K) _ _ ▸ DividesAt.dividesAt_mul_right (h1 _ _ e) (.int int)) using 1
      simp [Algebra.smul_def]; ring) j
    simpa [mul_assoc] using this

theorem denom_mul_fourier_mem_ball (N0 : N ≠ 0) (h : IsTest V Mx N a) (i : _ ⧸ one V ((p ^ L : ℕ) : K)) :
    (fun l => denom p r L N ^ (r + 1) * ft (fun y => cut i a (S.co.symm l, y)) (S.co.symm l)) ∈ EisensteinKronecker.ball X L (S.y (i.out.1 : K)⁻¹) := by
  obtain ⟨M, M0, hM⟩ := mixed_period S.finite ⟨_, S.place_embedding_mem 0⟩ S.lt N0 h
  obtain ⟨ε, int, e1, e2⟩ := S.sep (· ∉ X.Φ) M0
  replace e1 (j) := S.norm_eq_one (e1 (ComplexEmbedding.conjugate (S.σ j)) fun h => (X.type _).1 h (S.mem j))
  have β0 : denom p r L N * ε ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (denom_ne N0)) fun e => by simpa [e] using e1 0
  have b0 := (map_ne_zero (algebraMap k K)).2 β0
  obtain ⟨c, hc⟩ : ∃ c, c = ((p ^ L * (N * (N * p)) : ℕ) : K) * algebraMap k K ε := ⟨_, rfl⟩
  have eq : algebraMap k K (denom p r L N * ε) = p ^ finrank ℚ K * c := by simp [hc, denom, S.degree, mul_assoc]
  have dv {m : ℕ} (h : m ∣ p ^ L * (N * (N * p))) : DividesAt V (m : K) c := hc ▸ (DividesAt.dvd h).dividesAt_mul_right (.int int)
  have per (x : K) : one V c ≤ periods fun y => cut i a (x, y) := fun z hz y => by
    simp only [cut]
    rw [QuotientGroup.mk_mul_of_mem (s := one V _) y ((dv (dvd_mul_right _ _)).trans hz),
      hM x y z (DividesAt.trans (by simpa using dv (dvd_mul_left _ _)) hz) fun v m => (hz v m.1).trans ?_]
    exact hc ▸ e2.dividesAt_mul_left (.nat _) v fun ⟨τ, h, e⟩ => m.2 (e ▸ S.mixed τ h (e ▸ m.1))
  have cb : DividesAt V c (algebraMap k K (denom p r L N * ε)) := by rw [eq, ← Nat.cast_pow]; exact DividesAt.rfl.dividesAt_mul_left (.nat _)
  replace int : IsIntegral ℤ (algebraMap k K (denom p r L N * ε)) := by simpa using int.nsmul (denom p r L N)
  have nm : ‖X.ι (∏ j, ComplexEmbedding.conjugate (S.σ j) (algebraMap k K (denom p r L N * ε)))‖ = ‖X.ι (denom p r L N ^ (r + 1))‖ := by
    simp only [map_prod, norm_prod, map_mul, norm_mul, e1]; simp
  generalize denom p r L N * ε = β at *
  have fi := finiteIndex V b0
  have := (one V (algebraMap k K β)).fintypeQuotientOfFiniteIndex
  have le := norm_index S.finite S.lt b0 int
  rw [← map_ratCast X.ι, S.norm_eq, map_mul, norm_mul, nm, mul_comm] at le
  have mem := S.term_mem h β0 int ((dv (dvd_mul_right _ _)).trans cb) (c := denom p r L N ^ (r + 1) / (one V (algebraMap k K β)).index)
    (by rw [map_div₀, norm_div, map_natCast, div_mul_eq_mul_div]; exact div_le_one_of_le₀ le (norm_nonneg _)) i
  convert AddSubgroup.sum_mem _ (t := .univ) fun (y : _ ⧸ one V (algebraMap k K β)) _ => mem y.out using 1
  ext l
  simp only [Finset.sum_apply, Function.comp_apply]
  generalize S.co.symm l = x
  split_ifs with d
  · rw [ft, HeckeSeries₂.mean_eq_quot (H := one V (algebraMap k K β)) fun z hz => periods_inf_le_periods_mul_psi S.finite d ⟨per x (cb.trans hz), hz⟩,
      Fintype.expect_eq_sum_div_card, ← Finset.mul_sum, ← Nat.card_eq_fintype_card, Subgroup.index]; ring
  · rw [not_not.1 fun ne => d (eq ▸ dividesAt_of_fourier_ne_zero (x := x) S.finite ⟨_, S.place_embedding_mem 0⟩ S.lt (right_ne_zero_of_mul (eq ▸ b0))
      (dv (by simp [← mul_assoc])) (per x) ne)]; simp

variable (L) in
def input (N0 : N ≠ 0) {c : ℕ} (h : ∀ i a, ‖X.ι (S.v i a)‖ * p ^ c ≤ p ^ L)
    (h' : ∀ i (a : n × X.Φ), ‖X.Ω a.2‖ * ‖X.ι (S.v i a)‖ * 2 ≤ p ^ L) :
    EisensteinKronecker.Input X n (r + 1) c L (UnitsAt V) (_ ⧸ one V ((p ^ L : ℕ) : K)) (integralTestFunctions N V Mx) :=
  have unit (g : UnitsAt V) (i) : ‖∑ a : n × X.Φ, X.Ω a.2 * X.ι (Z.K.emb X.Φ (S.y (g.1 : K)⁻¹) a * S.v i a)‖ = 1 := by
    rw [sum_y, norm_mul, S.ω_unit]; simp [S.norm_eq_one (g.2 _ (S.place_embedding_mem i))]
  { v := S.v
    ρ := S.ρ.comp (UnitsAt V).subtype
    aut := S.isAut
    diag := fun g => S.isDiag g
    y := fun i => S.y (i.out.1 : K)⁻¹
    frame := fun i => ⟨h, unit _⟩
    int := fun i => S.dvd_y (by simpa using DividesAt.inv i.out)
    ne := fun i d => (unit i.out 0).not_lt <| lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg one_half_pos.le
      fun a _ => by
        simp only [map_mul, norm_mul]
        linarith [d a, mul_le_mul_of_nonneg_left (h' 0 a) (norm_nonneg (X.ι (Z.K.emb X.Φ (S.y (i.out.1 : K)⁻¹) a)))]) one_half_lt_one
    y_smul := fun g i => by
      rw [MonoidHom.comp_apply, y_ρ, ← map_sub]
      refine S.dvd_y ?_
      simpa using dividesAt_inv_sub_inv_iff.2 (one_eq.1 ((MulAction.Quotient.mk_smul_out _ g⁻¹ (g • i)).trans ((inv_smul_smul g i).trans i.out_eq'.symm)))
    m := ((p ^ L) ^ (2 * (r + 1))).factorial
    m_ne := Nat.factorial_ne_zero _
    pow_smul := fun g => QuotientGroup.forall_mk.2 fun y => (congrArg QuotientGroup.mk (mul_comm _ y)).trans
      (QuotientGroup.mk_mul_of_mem y (pow_mem (NeZero.ne _) (by rw [S.degree]) g))
    proj := projective _ fun a h => finite_range (isTest ⟨a, h⟩)
    φ := fun i => .mk' (fun a l => denom p r L N ^ (r + 1) * ft (fun y => cut i a.1 (S.co.symm l, y)) (S.co.symm l)) fun a b => by
      ext l
      rw [Pi.add_apply, ← mul_add, ← fourier_add_of_finiteIndex S.finite (test_periods (isTest_cut (isTest a) i) _) (test_periods (isTest_cut (isTest b) i) _)]
      simp [cut, ite_add_ite]
    φ_smul := fun g i a => S.co.surjective.forall.2 fun x => by
      simp only [AddMonoidHom.mk'_apply, MonoidHom.comp_apply, ρ_co, LinearEquiv.symm_apply_apply, Subgroup.subtype_apply]
      rw [fourier_unit_mul S.finite (test_periods (isTest_cut (isTest a) _) _)]
      congr 2; ext y
      classical exact if_congr (smul_left_cancel_iff g).symm rfl rfl
    mem := fun i a => S.denom_mul_fourier_mem_ball N0 (isTest a) i
    at0 := .mk' (fun a => a.1 (0, 1)) fun _ _ => rfl
    at0_smul := fun g a => by simpa [coe_smul, pull] using a.2.2 g
    vanishes := fun i a (z : a.1 _ = 0) j => by
      obtain ⟨M, h0, -, h2, -⟩ := isTest a
      obtain ⟨α, -, α1, α2⟩ := S.exists_alpha (β := p ^ j) (by simp [hp.out.ne_zero]) (M := (M : K)) (mod_cast h0.ne')
      refine Filter.mem_iInf_of_mem α (Filter.mem_iInf_of_mem (fun σ m => by simpa [norm_p] using α1 ⟨σ, m⟩) fun x hx =>
        mul_eq_zero_of_right _ (fourier_eq_zero_of_forall_eq_zero fun y => ?_))
      simp [cut, h2 (S.co.symm x) 0 y y (by rw [Near, sub_zero]; exact (α2 x hx).2) (by simp [Near]), a.2.2 y, z]
    one := ⟨_, KoszulCochains.isPeriodicBoundedSupport_box le_rfl 0, fun _ => rfl⟩
    at0_one := by simp [KoszulCochains.box, KoszulCochains.IsBoundedByDivisor] }

end Frame
end ArtinSoluble.C.Zeta.MixedLevelCochains
