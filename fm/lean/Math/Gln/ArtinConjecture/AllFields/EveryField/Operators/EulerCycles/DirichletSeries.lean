import Mathlib
noncomputable section
open scoped Classical
open Filter Topology
namespace ArtinAllFields.EF.Op.EulerCycleRatio
variable {L V κ R : Type} {ω : L → ℂ} [Field R]

def mass (ω : L → ℂ) (Z : L → Prop) : ℂ := ∑' l, if Z l then ω l else 0

theorem tendsto_mass (h : Summable ω) {f : Filter κ} {Z : κ → L → Prop} {Z' : L → Prop} (e : ∀ l, ∀ᶠ t in f, (Z t l ↔ Z' l)) :
    Tendsto (fun t => mass ω (Z t)) f (𝓝 (mass ω Z')) :=
  tendsto_tsum_of_dominated_convergence h.norm (fun l => tendsto_const_nhds.congr' ((e l).mono fun _ e => by simp only [e]))
    (.of_forall fun _ _ => by split_ifs <;> simp)

theorem hasSum_mass (h : Summable ω) (Z : L → Prop) (n : L → κ) : HasSum (fun k => mass ω fun l => n l = k ∧ Z l) (mass ω Z) := by
  refine ((h.indicator {l | Z l}).hasSum.tsum_fiberwise n).congr_fun fun k => ?_
  rw [tsum_subtype, Set.indicator_indicator]
  exact tsum_congr fun _ => by simp [Set.indicator_apply]

theorem tendsto_euler (h : Summable ω) {n : L → V → ℤ} (fin : ∀ l, (Function.support (n l)).Finite) 
    (pos : ∀ (T : Finset V) v, ∀ k < 0, mass ω (fun l => n l v = k ∧ ∀ u ∈ T, n l u = 0) = 0)
    {N : ℕ} {a : V → ℕ → ℂ} (one : ∀ v, a v 0 = 1) (rel : ∀ T : Finset V, ∀ v ∉ T, ∀ k,
      mass ω (fun l => n l v = k ∧ n l v = 0 ∧ ∀ u ∈ T, n l u = 0) = ∑ i ∈ .range (N + 1), a v i * mass ω fun l => n l v + i = k ∧ ∀ u ∈ T, n l u = 0) :
    Tendsto (fun T : Finset V => (∏ v ∈ T, ∑ i ∈ .range (N + 1), a v i) * ∑' l, ω l) atTop (𝓝 (mass ω fun l => ∀ v, n l v = 0)) ∧
      ((mass ω fun l => ∀ v, n l v = 0) = 0 → ∑' l, ω l = 0) := by
  have big l : ∀ᶠ T : Finset V in atTop, ∀ v ∉ T, n l v = 0 :=
    (eventually_ge_atTop (fin l).toFinset).mono fun T le v m => by_contra fun c => m (le ((fin l).mem_toFinset.2 c))
  refine ⟨(tendsto_mass h (Z := fun (T : Finset V) l => ∀ u ∈ T, n l u = 0) fun l => (big l).mono fun _ _ => by grind).congr fun T => ?_, fun z => ?_⟩
  · induction T using Finset.induction with
    | empty => simp [mass]
    | insert v T m ih =>
      simp only [Finset.forall_mem_insert]
      rw [Finset.prod_insert m, mul_assoc, ← ih, Finset.sum_mul]
      exact (hasSum_mass h _ (n · v)).unique ((hasSum_sum fun (i : ℕ) _ => (hasSum_mass h _ (n · v + i)).mul_left (a v i)).congr_fun (rel T v m))
  have key (T : Finset V) : mass ω (fun l => ∀ u ∉ T, n l u = 0) = 0 := by
    induction T using Finset.induction with
    | empty => simpa using z
    | insert v T m ih =>
      have r (k) : mass ω (fun l => k = 0 ∧ ∀ u ∉ T, n l u = 0) = ∑ i ∈ .range (N + 1), a v i * mass ω fun l => n l v = k - i ∧ ∀ u ∉ insert v T, n l u = 0 :=
        tendsto_nhds_unique_of_eventuallyEq (l := atTop) (hfg := .of_forall fun U : Finset V => rel (U \ insert v T) v (by simp) k)
          (tendsto_mass h fun l => (big l).mono fun _ _ => by grind)
          (tendsto_finset_sum _ fun i _ => (tendsto_mass h fun l => (big l).mono fun _ _ => by grind).const_mul _)
      refine (hasSum_mass h _ (n · v)).unique (hasSum_zero.congr_fun fun k => ?_)
      induction k using Int.strongRec (m := 0) with
      | lt k lt =>
        exact tendsto_nhds_unique_of_eventuallyEq (l := atTop) (hfg := .of_forall fun U : Finset V => pos (U \ insert v T) v k lt)
          (tendsto_mass h fun l => (big l).mono fun _ _ => by grind) tendsto_const_nhds
      | ge k _ ik =>
        have := r k
        rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by rw [ik _ (by omega), mul_zero], one, zero_add, one_mul, Nat.cast_zero, sub_zero] at this
        rw [← this]
        by_cases c : k = 0
        exacts [by simpa [c] using ih, by simp [c, mass]]
  have := tendsto_mass h (f := atTop) (Z := fun (T : Finset V) l => ∀ u ∉ T, n l u = 0) (Z' := fun _ => True) fun l => (big l).mono fun _ => iff_true_intro
  simp only [key] at this
  simpa [mass, eq_comm] using this

def lval (P : V → ℂ) : ℂ := if Multipliable P then (∏' v, P v)⁻¹ else 0

theorem hasProd_inv_lval_of_ne_zero {P : V → ℂ} (h : lval P ≠ 0) : HasProd P (lval P)⁻¹ := by
  have := (ite_ne_right_iff.1 h).1
  simpa [lval, this] using this.hasProd

def IsEulerProductMultiple (ι : ℂ →+* R) (P : κ → V → ℂ) (Z : κ → R) : Prop := ∃ C, ∀ ξ, (C ≠ 0 → lval (P ξ) ≠ 0) ∧ Z ξ = C * ι (lval (P ξ))

theorem isEulerProductMultiple_of_forms {ι : ℂ →+* R} {P : κ → V → ℂ} {Z : κ → R} (h : ∀ ℓ : R →+ ℂ, (∀ c x, ℓ (ι c * x) = c * ℓ x) → ∃ C, ∀ ξ,
    Tendsto (fun T : Finset V => (∏ v ∈ T, P ξ v) * ℓ (Z ξ)) atTop (𝓝 C) ∧ (C = 0 → ℓ (Z ξ) = 0)) : IsEulerProductMultiple ι P Z := by
  by_cases! z : ∀ ξ, Z ξ = 0
  · exact ⟨0, by simp [z]⟩
  obtain ⟨o, z⟩ := z
  let _ := ι.toAlgebra
  choose C h z0 using fun ℓ : Module.Dual ℂ R => h ℓ.toAddMonoidHom ℓ.map_smul
  simp only [LinearMap.toAddMonoidHom_coe] at h z0
  obtain ⟨ℓ, n⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).1 z)
  have c0 := mt (z0 ℓ o) n
  have ne ξ : lval (P ξ) ≠ 0 := by
    have n : ℓ (Z ξ) ≠ 0 := fun e => c0 (by simpa [e, eq_comm] using h ℓ ξ)
    have : HasProd (P ξ) (C ℓ / ℓ (Z ξ)) := ((h ℓ ξ).div_const _).congr fun _ => mul_div_cancel_right₀ _ n
    simp [lval, this.multipliable, this.tprod_eq, n, c0]
  have e (ℓ : Module.Dual ℂ R) ξ : (lval (P ξ))⁻¹ * ℓ (Z ξ) = C ℓ := tendsto_nhds_unique (Tendsto.mul_const _ (hasProd_inv_lval_of_ne_zero (ne ξ))) (h ℓ ξ)
  refine ⟨(lval (P o))⁻¹ • Z o, fun ξ => ⟨fun _ => ne ξ, .trans (b := lval (P ξ) • (lval (P o))⁻¹ • Z o) ?_ (mul_comm _ _)⟩⟩
  refine Module.eval_apply_injective ℂ (LinearMap.ext fun ℓ => show ℓ _ = ℓ _ from ?_)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, e, ← e ℓ ξ, mul_inv_cancel_left₀ (ne ξ)]

end ArtinAllFields.EF.Op.EulerCycleRatio
