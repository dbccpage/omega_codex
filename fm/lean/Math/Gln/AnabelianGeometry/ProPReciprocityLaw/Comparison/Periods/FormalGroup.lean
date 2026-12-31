import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Series
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Descent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
open MvPowerSeries

section injective
variable {σ τ Q : Type} [Fintype σ] [CommRing Q] {U V : σ → MvPowerSeries τ Q}

theorem le_order_prod_sub_prod (hU : ∀ i, constantCoeff (U i) = 0)
    (hV : ∀ i, constantCoeff (V i) = 0) {m : ℕ∞} (h : ∀ i, m + 1 ≤ (U i - V i).order) (d : σ →₀ ℕ) :
    m + d.degree ≤ (∏ i, U i ^ d i - ∏ i, V i ^ d i).order := by
  let S : Submonoid (Multiplicative ℕ∞ × MvPowerSeries τ Q × MvPowerSeries τ Q) :=
    { carrier := {x | x.1.toAdd ≤ x.2.1.order ∧ x.1.toAdd ≤ x.2.2.order ∧
        m + x.1.toAdd ≤ (x.2.1 - x.2.2).order}
      one_mem' := by simp
      mul_mem' := by
        rintro ⟨k, u, v⟩ ⟨l, u', v'⟩ ⟨h₁, h₂, h₃⟩ ⟨k₁, k₂, k₃⟩
        refine ⟨(add_le_add h₁ k₁).trans le_order_mul, (add_le_add h₂ k₂).trans le_order_mul, ?_⟩
        change m + (k.toAdd + l.toAdd) ≤ (u * u' - v * v').order
        rw [show u * u' - v * v' = (u - v) * u' + v * (u' - v') by ring]
        refine (le_min ?_ ?_).trans min_order_le_add
        · exact (add_assoc ..).ge.trans ((add_le_add h₃ k₁).trans le_order_mul)
        · exact (add_left_comm ..).le.trans ((add_le_add h₂ k₃).trans le_order_mul) }
  have : ∏ i, (Multiplicative.ofAdd (1 : ℕ∞), U i, V i) ^ d i ∈ S := by
    refine S.prod_mem fun i _ => S.pow_mem ?_ _
    exact ⟨one_le_order_iff_constCoeff_eq_zero.2 (hU i), one_le_order_iff_constCoeff_eq_zero.2 (hV i),
      h i⟩
  simpa [Prod.fst_prod, Prod.snd_prod, Finsupp.degree_eq_sum] using this.2.2

theorem eq_of_subst_eq [DecidableEq σ] {f : σ → MvPowerSeries σ Q}
    (hf : ∀ i j, coeff (Finsupp.single j 1) (f i) = if i = j then 1 else 0)
    (hU : ∀ i, constantCoeff (U i) = 0) (hV : ∀ i, constantCoeff (V i) = 0)
    (h : ∀ i, subst U (f i) = subst V (f i)) : U = V := by
  have sU := hasSubst_of_constantCoeff_zero hU
  have sV := hasSubst_of_constantCoeff_zero hV
  suffices key : ∀ (m : ℕ) (i) (e : τ →₀ ℕ), e.degree ≤ m → coeff e (U i - V i) = 0 from
    funext fun i => sub_eq_zero.1 (MvPowerSeries.ext fun e => key _ i e le_rfl)
  intro m
  induction m with
  | zero =>
    intro i e he
    obtain rfl := (Finsupp.degree_eq_zero_iff e).1 (Nat.le_zero.1 he)
    simp [hU, hV]
  | succ m ih =>
    intro i e he
    have := sub_eq_zero.2 (congrArg (coeff e) (h i))
    rw [coeff_subst sU, coeff_subst sV,
      ← finsum_sub_distrib (coeff_subst_finite sU _ _) (coeff_subst_finite sV _ _),
      finsum_eq_single _ (Finsupp.single i 1)] at this
    · simpa [hf, -Finsupp.prod_pow] using this
    intro d hd
    obtain h0 | h1 | h2 : d.degree = 0 ∨ d.degree = 1 ∨ 2 ≤ d.degree := by omega
    · simp [(Finsupp.degree_eq_zero_iff d).1 h0]
    · obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff d).1 h1
      simp [hf, show i ≠ j by rintro rfl; exact hd rfl]
    · rw [← smul_sub, ← map_sub, Finsupp.prod_pow, Finsupp.prod_pow,
        coeff_of_lt_order (d := e), smul_zero]
      refine lt_of_lt_of_le ?_ (le_order_prod_sub_prod hU hV (m := m) (fun j =>
        nat_le_order (n := m + 1) fun e he => ih j e (Nat.le_of_lt_succ he)) d)
      exact_mod_cast (by omega : e.degree < m + d.degree)

end injective

variable {σ τ υ K : Type} [NormedField K] {g : ℕ}

structure IsFormalPoint (U : σ → MvPowerSeries τ K) : Prop where
  constant : ∀ i, constantCoeff (U i) = 0
  integral : ∀ i, BoundedBy 1 (U i)

theorem IsFormalPoint.hasSubst [Finite σ] {U : σ → MvPowerSeries τ K} (hU : IsFormalPoint U) :
    HasSubst U := hasSubst_of_constantCoeff_zero hU.constant

theorem isFormalPoint_zero : IsFormalPoint (0 : σ → MvPowerSeries τ K) :=
  ⟨by simp, by simp [BoundedBy]⟩

theorem isFormalPoint_X (e : σ → τ) : IsFormalPoint fun i => (X (e i) : MvPowerSeries τ K) := by
  classical
  refine ⟨by simp, fun i d => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp

theorem IsFormalPoint.sumElim {U V : σ → MvPowerSeries τ K} (hU : IsFormalPoint U)
    (hV : IsFormalPoint V) : IsFormalPoint (Sum.elim U V) :=
  ⟨Sum.rec hU.1 hV.1, Sum.rec hU.2 hV.2⟩

variable [IsUltrametricDist K]

theorem IsFormalPoint.comp [Fintype τ] [Fintype υ] {U : σ → MvPowerSeries τ K}
    {V : τ → MvPowerSeries υ K} (hU : IsFormalPoint U) (hV : IsFormalPoint V) :
    IsFormalPoint fun i => subst V (U i) :=
  ⟨fun i => constantCoeff_subst_eq_zero hV.hasSubst hV.1 (hU.1 i), fun i => (hU.2 i).subst hV.1 hV.2⟩

variable (K) in
def unitBall : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' h := by simpa using h
  add_mem' h k := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
  mul_mem' h k := (norm_mul_le_of_le h k).trans_eq (one_mul 1)

variable [CharZero K]

abbrev IsIntegralLaw (G : ThetaLaw K g) : Prop := G.IsOver (unitBall K)

variable {G : ThetaLaw K g} (hG : IsIntegralLaw G)
include hG

theorem isFormalPoint_add : IsFormalPoint G.add := ⟨hG.constantCoeff_add, hG.add_mem⟩

theorem isFormalPoint_sub : IsFormalPoint G.sub := ⟨hG.constantCoeff_sub, hG.sub_mem⟩

theorem constantCoeff_formalLog (i : Fin g) : constantCoeff (G.log i) = 0 :=
  quasiLog_castAdd G i ▸ hG.constantCoeff_quasiLog _

theorem exists_combinations : ∃ x : ℤ × ℤ → Fin g → MvPowerSeries (Fin g ⊕ Fin g) K,
    (∀ v, IsFormalPoint (x v)) ∧ x 0 = 0 ∧ x (1, 0) = (fun i => X (.inl i)) ∧
    x (0, 1) = (fun i => X (.inr i)) ∧
    (∀ v w, x (v + w) = fun i => subst (Sum.elim (x v) (x w)) (G.add i)) ∧
    ∀ v w, x (v - w) = fun i => subst (Sum.elim (x v) (x w)) (G.sub i) := by
  let R (v : ℤ × ℤ) (U : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K) : Prop := IsFormalPoint U ∧
    ∀ i, subst U (G.log i) = v.1 • left (G.log i) + v.2 • right (G.log i)
  have h0 : R 0 0 := ⟨isFormalPoint_zero, fun i => by
    simp [subst_zero_of_constantCoeff_zero (constantCoeff_formalLog hG i)]⟩
  have h1 : R (1, 0) fun i => X (.inl i) := ⟨isFormalPoint_X _, by simp [left]⟩
  have h2 : R (0, 1) fun i => X (.inr i) := ⟨isFormalPoint_X _, by simp [right]⟩
  have hop {v w U V} (hU : R v U) (hV : R w V) :
      R (v + w) (fun i => subst (Sum.elim U V) (G.add i)) ∧
      R (v - w) (fun i => subst (Sum.elim U V) (G.sub i)) := by
    have hW := hU.1.sumElim hV.1
    have hl (f : MvPowerSeries (Fin g) K) : subst (Sum.elim U V) (left f) = subst U f := by
      simp only [left, subst_comp_subst_apply (hasSubst_X (K := K) _) hW.hasSubst,
        subst_X hW.hasSubst, Sum.elim_inl]
    have hr (f : MvPowerSeries (Fin g) K) : subst (Sum.elim U V) (right f) = subst V f := by
      simp only [right, subst_comp_subst_apply (hasSubst_X (K := K) _) hW.hasSubst,
        subst_X hW.hasSubst, Sum.elim_inr]
    refine ⟨⟨(isFormalPoint_add hG).comp hW, fun i => ?_⟩, (isFormalPoint_sub hG).comp hW,
      fun i => ?_⟩
    · rw [← subst_comp_subst_apply (isFormalPoint_add hG).hasSubst hW.hasSubst, hG.log_add,
        subst_add hW.hasSubst, hl, hr, hU.2, hV.2, Prod.fst_add, Prod.snd_add]
      module
    · rw [← subst_comp_subst_apply (isFormalPoint_sub hG).hasSubst hW.hasSubst, hG.log_sub,
        subst_sub hW.hasSubst, hl, hr, hU.2, hV.2, Prod.fst_sub, Prod.snd_sub]
      module
  let S : AddSubgroup (ℤ × ℤ) :=
    { carrier := {v | ∃ U, R v U}
      zero_mem' := ⟨_, h0⟩
      add_mem' := fun ⟨_, hU⟩ ⟨_, hV⟩ => ⟨_, (hop hU hV).1⟩
      neg_mem' := fun {v} ⟨_, hU⟩ => zero_sub v ▸ ⟨_, (hop h0 hU).2⟩ }
  have hS (v) : v ∈ S := by
    simpa using S.add_mem (S.zsmul_mem ⟨_, h1⟩ v.1) (S.zsmul_mem ⟨_, h2⟩ v.2)
  choose x hx using hS
  have uniq {v U} (hU : R v U) : x v = U :=
    eq_of_subst_eq hG.coeff_log (hx v).1.1 hU.1.1 fun i => ((hx v).2 i).trans (hU.2 i).symm
  exact ⟨x, fun v => (hx v).1, uniq h0, uniq h1, uniq h2, fun v w => uniq (hop (hx v) (hx w)).1,
    fun v w => uniq (hop (hx v) (hx w)).2⟩

end MainClauses.AnabelianReciprocity.ProP.Comparison.Periods
