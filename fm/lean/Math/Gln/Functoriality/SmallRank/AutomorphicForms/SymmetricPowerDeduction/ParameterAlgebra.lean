import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.Conclusions
section
open Filter
namespace SymmetricPowerDeduction
namespace Loc
variable {l : Loc}
theorem mem_tensorParameter {φ ψ : l.Par} {x} : x ∈ tenP φ ψ ↔
    ∃ a ∈ φ, ∃ b ∈ ψ, x.1 ∈ l.ten a.1 b.1 ∧ x.2 = a.2 + b.2 := by
  simp only [tenP, Multiset.mem_bind, Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩; exact ⟨a, ha, b, hb, hc, rfl⟩
  · rintro ⟨a, ha, b, hb, hc, h⟩; exact ⟨a, ha, b, hb, x.1, hc, Prod.ext rfl h.symm⟩
@[simp] theorem tensorParameter_add (φ ψ χ : l.Par) : tenP φ (ψ + χ) = tenP φ ψ + tenP φ χ := by
  simp [tenP, Multiset.bind_add]
@[simp] theorem add_tensorParameter (φ ψ χ : l.Par) : tenP (φ + ψ) χ = tenP φ χ + tenP ψ χ := by
  simp [tenP]
@[simp] theorem tensorParameter_zero (φ : l.Par) : tenP φ 0 = 0 := by simp [tenP]
@[simp] theorem zero_tensorParameter (φ : l.Par) : tenP 0 φ = 0 := by simp [tenP]
theorem tensorParameter_bind {α} (φ : l.Par) (S : Multiset α) (f : α → l.Par) :
    tenP φ (S.bind f) = S.bind fun x => tenP φ (f x) := by
  induction S using Multiset.induction_on <;> simp [*]
theorem bind_tensorParameter {α} (φ : l.Par) (S : Multiset α) (f : α → l.Par) :
    tenP (S.bind f) φ = S.bind fun x => tenP (f x) φ := by
  induction S using Multiset.induction_on <;> simp [*]
theorem tensorParameter_sum {α} (φ : l.Par) (S : Finset α) (f : α → l.Par) :
    tenP φ (∑ x ∈ S, f x) = ∑ x ∈ S, tenP φ (f x) := by
  classical induction S using Finset.induction_on <;> simp [*]
theorem tensorParameter_nsmul (φ ψ : l.Par) (n : ℕ) : tenP φ (n • ψ) = n • tenP φ ψ := by
  induction n <;> simp [*, succ_nsmul]
@[simp] theorem shift_add (x) (φ ψ : l.Par) : shift x (φ + ψ) = shift x φ + shift x ψ := by
  simp [shift]
@[simp] theorem shift_zero (φ : l.Par) : shift 0 φ = φ := by simp [shift]
@[simp] theorem shift_nil (x) : shift x (0 : l.Par) = 0 := by simp [shift]
theorem shift_shift (x y) (φ : l.Par) : shift x (shift y φ) = shift (y + x) φ := by
  simp [shift, add_assoc]
theorem shift_bind {α} (x) (S : Multiset α) (f : α → l.Par) :
    shift x (S.bind f) = S.bind fun a => shift x (f a) := by simp [shift, Multiset.map_bind]
theorem tensorParameter_shift (x) (φ ψ : l.Par) : tenP φ (shift x ψ) = shift x (tenP φ ψ) := by
  simp [tenP, shift, Multiset.map_bind, Multiset.bind_map, add_assoc]
theorem shift_tensorParameter (x) (φ ψ : l.Par) : tenP (shift x φ) ψ = shift x (tenP φ ψ) := by
  simp [tenP, shift, Multiset.map_bind, Multiset.bind_map, add_assoc, add_comm x]
@[simp] theorem dualParameter_add₂ (φ ψ : l.Par) : dualP (φ + ψ) = dualP φ + dualP ψ := by simp [dualP]
@[simp] theorem dualParameter_zero : dualP (0 : l.Par) = 0 := by simp [dualP]
theorem dualParameter_shift (x) (φ : l.Par) : dualP (shift x φ) = shift (-x) (dualP φ) := by
  simp [dualP, shift, add_comm]
@[simp] theorem parameterDim_add (φ ψ : l.Par) : parameterDim (φ + ψ) = parameterDim φ + parameterDim ψ := by simp [parameterDim]
@[simp] theorem parameterDim_zero : parameterDim (0 : l.Par) = 0 := by simp [parameterDim]
@[simp] theorem parameterDim_shift (x) (φ : l.Par) : parameterDim (shift x φ) = parameterDim φ := by simp [parameterDim, shift]
@[simp] theorem sup_add (φ ψ : l.Par) : sup (φ + ψ) = sup φ + sup ψ := by simp [sup]
@[simp] theorem sup_zero : sup (0 : l.Par) = 0 := by simp [sup]
theorem sup_shift (x) (φ : l.Par) : sup (shift x φ) = shift x (sup φ) := by
  simp [sup, shift, Multiset.map_bind, Multiset.bind_map, add_right_comm]
theorem sup_bind {α} (S : Multiset α) (f : α → l.Par) :
    sup (S.bind f) = S.bind fun a => sup (f a) := by simp [sup, Multiset.bind_assoc]
@[simp] theorem unr_add {φ ψ : l.Par} : Unr (φ + ψ) ↔ Unr φ ∧ Unr ψ := by
  simp [Unr, or_imp, forall_and]
@[simp] theorem unr_shift {x} {φ : l.Par} : Unr (shift x φ) ↔ Unr φ := by
  simp only [Unr, shift, Multiset.forall_mem_map_iff]
theorem unr_bind {α} {S : Multiset α} {f : α → l.Par} : Unr (S.bind f) ↔ ∀ a ∈ S, Unr (f a) := by
  simp only [Unr, Multiset.mem_bind]; aesop
theorem tempered_tensorParameter {φ ψ : l.Par} (h : IsTemperedParameter₂ φ) (h' : IsTemperedParameter₂ ψ) : IsTemperedParameter₂ (tenP φ ψ) := fun x hx => by
  obtain ⟨a, ha, b, hb, -, e⟩ := mem_tensorParameter.1 hx; rw [e, h a ha, h' b hb, add_zero]
theorem isTemperedParameter_dualParameter {φ : l.Par} (h : IsTemperedParameter₂ φ) : IsTemperedParameter₂ (dualP φ) := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx; simp [h a ha]
@[simp] theorem sat_add (φ ψ : l.Par) : sat (φ + ψ) = sat φ + sat ψ := by simp [sat]
@[simp] theorem sat_zero : sat (0 : l.Par) = 0 := by simp [sat]
theorem sat_shift (hq : l.q ≠ 0) (x) (φ : l.Par) :
    sat (shift x φ) = (sat φ).map (· * (l.q : ℂ) ^ (-(x : ℂ))) := by
  simp only [sat, shift, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast hq)]; push_cast; ring_nf
@[simp] theorem parameterLFactorInv_add (φ ψ : l.Par) (s) : ParameterLFactorInv (φ + ψ) s = ParameterLFactorInv φ s * ParameterLFactorInv ψ s := by
  simp [ParameterLFactorInv]
@[simp] theorem parameterEpsilon_add (φ ψ : l.Par) (s) : parameterEpsilon (φ + ψ) s = parameterEpsilon φ s * parameterEpsilon ψ s := by simp [parameterEpsilon]
@[simp] theorem parameterLFactorInv_zero₂ (s) : ParameterLFactorInv (0 : l.Par) s = 1 := by simp [ParameterLFactorInv]
@[simp] theorem parameterEpsilon_zero (s) : parameterEpsilon (0 : l.Par) s = 1 := by simp [parameterEpsilon]
theorem parameterLFactorInv_shift (x : ℝ) (φ : l.Par) (s) : ParameterLFactorInv (shift x φ) s = ParameterLFactorInv φ (s + x) := by
  simp [ParameterLFactorInv, shift, add_assoc, add_comm (x : ℂ)]
theorem parameterEpsilon_shift (x : ℝ) (φ : l.Par) (s) : parameterEpsilon (shift x φ) s = parameterEpsilon φ (s + x) := by
  simp [parameterEpsilon, shift, add_assoc, add_comm (x : ℂ)]

namespace Laws
variable (H : l.Laws)
include H
theorem one_tensorParameter (φ : l.Par) : tenP {(l.one, 0)} φ = φ := by
  simp only [tenP, H.oneTensor, Multiset.singleton_bind, Multiset.map_singleton, zero_add]
  exact (Multiset.bind_singleton φ id).trans (Multiset.map_id φ)
theorem tensorParameter_one (φ : l.Par) : tenP φ {(l.one, 0)} = φ := by rw [H.tensorComm₂, H.one_tensorParameter]
theorem dim_pos (a) : 0 < l.dim a := (H.len_pos a).trans (H.len_le a)
theorem dim_tensorParameter (φ ψ : l.Par) : parameterDim (tenP φ ψ) = parameterDim φ * parameterDim ψ := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a φ ih =>
    rw [← Multiset.singleton_add, add_tensorParameter, parameterDim_add, ih, parameterDim_add, add_mul]; congr 1
    induction ψ using Multiset.induction_on with
    | empty => simp
    | cons b ψ ih' =>
      have := H.dimTensor a.1 b.1
      simp only [tenP, parameterDim, Multiset.singleton_bind, Multiset.map_singleton, Multiset.sum_singleton,
        Multiset.map_bind, Multiset.map_map, Function.comp_def, Multiset.sum_bind, H.dimTensor]
      rw [Multiset.sum_map_mul_left]
theorem parameterDim_dualParameter (φ : l.Par) : parameterDim (dualP φ) = parameterDim φ := by simp [parameterDim, dualP, H.dim_dual]
theorem dualParameter_dualParameter (φ : l.Par) : dualP (dualP φ) = φ := by simp [dualP, H.dual_dual]
theorem dual_tensorParameter (φ ψ : l.Par) : dualP (tenP φ ψ) = tenP (dualP φ) (dualP ψ) := by
  simp [dualP, tenP, Multiset.map_bind, Multiset.bind_map, ← H.dual_tensor₂, add_comm]
theorem card_le_parameterDim (φ : l.Par) : φ.card ≤ parameterDim φ := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a φ ih => have := H.dim_pos a.1; simp [parameterDim] at ih ⊢; omega
omit H in
theorem dim_le_parameterDim {φ : l.Par} {a} (h : a ∈ φ) : l.dim a.1 ≤ parameterDim φ :=
  Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem (fun a => l.dim a.1) h)
theorem card_unr {φ : l.Par} (h : Unr φ) : φ.card = parameterDim φ := by
  rw [parameterDim, Multiset.map_congr rfl fun a ha => (H.unr_dim _ (h a ha)).1]; simp
theorem one_mem (a) : l.one ∈ l.ten (l.dual a) a := by
  apply H.frob a l.one a
  have := H.tensorParameter_one {(a, 0)}
  simp [tenP] at this
  obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 (this ▸ Multiset.mem_singleton_self _ :
    (a, (0 : ℝ)) ∈ (l.ten a l.one).map fun c => (c, (0 : ℝ)))
  cases e; exact hc
theorem unramified_tensorParameter {φ ψ : l.Par} (h : Unr φ) (h' : Unr ψ) : Unr (tenP φ ψ) := fun x hx => by
  obtain ⟨a, ha, b, hb, e, -⟩ := mem_tensorParameter.1 hx
  obtain ⟨c, e', hc, -⟩ := H.unramifiedTensor₂ _ _ (h a ha) (h' b hb)
  rw [e', Multiset.mem_singleton] at e; rwa [e]
theorem unramified_dualParameter {φ : l.Par} (h : Unr φ) : Unr (dualP φ) := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx; exact (H.unr_dual _ (h a ha)).1
theorem sup_of_len {φ : l.Par} (h : ∀ a ∈ φ, l.len a.1 = 1) : sup φ = φ := by
  rw [sup, Multiset.bind_congr (g := fun a => {a}) fun a ha => by simp [h a ha, H.cuspidalPart_eq_self _ (h a ha)]]
  exact (Multiset.bind_singleton φ id).trans (Multiset.map_id φ)
theorem sup_unr {φ : l.Par} (h : Unr φ) : sup φ = φ := H.sup_of_len fun a ha =>
  le_antisymm ((H.unr_dim _ (h a ha)).1 ▸ H.len_le _) (H.len_pos _)
theorem satakeClass_tensorParameter (hq : l.q ≠ 0) {φ ψ : l.Par} (h : Unr φ) (h' : Unr ψ) :
    sat (tenP φ ψ) = (sat φ).bind fun α => (sat ψ).map (α * ·) := by
  simp only [sat, tenP, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun a ha => ?_
  rw [← Multiset.bind_singleton]
  refine Multiset.bind_congr fun b hb => ?_
  obtain ⟨c, e', -, hc⟩ := H.unramifiedTensor₂ _ _ (h a ha) (h' b hb)
  rw [e', Multiset.map_singleton, hc]; push_cast
  rw [neg_add, Complex.cpow_add _ _ (by exact_mod_cast hq)]; congr 1; ring
theorem trPow_satake_tensorParameter (hq : l.q ≠ 0) {φ ψ : l.Par} (h : Unr φ) (h' : Unr ψ) (k) :
    DirichletSeriesPositivity.trPow (sat (tenP φ ψ)) k = DirichletSeriesPositivity.trPow (sat φ) k * DirichletSeriesPositivity.trPow (sat ψ) k := by
  rw [H.satakeClass_tensorParameter hq h h']
  simp [DirichletSeriesPositivity.trPow, Multiset.map_bind, Multiset.sum_bind, mul_pow, Multiset.sum_map_mul_left,
    Multiset.sum_map_mul_right]
theorem sat_dual {φ : l.Par} (h : Unr φ) : sat (dualP φ) = (sat φ).map (·⁻¹) := by
  simp only [sat, dualP, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun a ha => ?_
  rw [(H.unr_dual _ (h a ha)).2, mul_inv, Complex.cpow_neg _ (a.2 : ℂ)]; simp
theorem norm_sat (hq : 0 < l.q) {φ : l.Par} (h : Unr φ) {α} (hα : α ∈ sat φ) :
    ∃ a ∈ φ, ‖α‖ = l.q ^ (-a.2) := by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hα
  refine ⟨a, ha, ?_⟩
  rw [norm_mul, (H.unr_dim _ (h a ha)).2, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq]; simp
theorem stable_sat (hq : 0 < l.q) {φ : l.Par} (h : Unr φ)
    (e : φ.map (fun a => (a.1, -a.2)) = φ) : DirichletSeriesPositivity.Stable (sat φ) := by
  unfold DirichletSeriesPositivity.Stable
  conv_rhs => rw [← e]
  simp only [sat, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun a ha => ?_
  have h1 := (H.unr_dim _ (h a ha)).2
  have : ((l.q : ℂ) ^ (-(a.2 : ℂ))) = ((l.q ^ (-a.2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hq.le]; simp
  rw [map_mul, mul_inv, this, Complex.conj_ofReal, ← this, ← Complex.inv_eq_conj h1, inv_inv,
    Complex.cpow_neg]; simp
end Laws
end Loc
end SymmetricPowerDeduction
end
section
open Filter
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable (W : AutomorphicData)

structure IfNice : Prop where
  nice_zero : ∀ K, Nice (0 : W.Fam K)
  nice_add : ∀ {K} {φ ψ : W.Fam K}, Nice φ → Nice ψ → Nice (φ + ψ)
  nice_shift : ∀ {K} {φ : W.Fam K} (x : ℝ), Nice φ → Nice (shiftFamily x φ)
  nice_ind : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) {φ : W.Fam K} (N : ℕ), (∀ w, parameterDim (φ w) = N) →
    (∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl w))) → Nice φ → Nice (InduceFamily h φ)
  meroFuncEq_zero : ∀ K, HasMeromorphicFunctionalEq (0 : W.Fam K)
  meroFuncEq_add : ∀ {K} {φ ψ : W.Fam K}, HasMeromorphicFunctionalEq φ → HasMeromorphicFunctionalEq ψ → HasMeromorphicFunctionalEq (φ + ψ)
  meroFuncEq_shift : ∀ {K} {φ : W.Fam K} (x : ℝ), HasMeromorphicFunctionalEq φ → HasMeromorphicFunctionalEq (shiftFamily x φ)
  meroFuncEq_ind : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) {φ : W.Fam K} (N : ℕ), (∀ w, parameterDim (φ w) = N) →
    (∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl w))) → HasMeromorphicFunctionalEq φ → HasMeromorphicFunctionalEq (InduceFamily h φ)
  lam_fin : ∀ {K} {φ ψ : W.Fam K} {f g : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ g →
    IsLam φ 1 f → IsLam ψ 1 g → (∀ v : TotallyRealFieldFinitePlace K, φ (.inl v) = ψ (.inl v)) →
    ∀ s, f s * ∏ v : TotallyRealFieldInfinitePlace K, ParameterLFactorInv (φ (.inr v)) s = g s * ∏ v : TotallyRealFieldInfinitePlace K, ParameterLFactorInv (ψ (.inr v)) s
  lam_mul : ∀ {K} {φ ψ : W.Fam K} {f g k : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ g →
    Differentiable ℂ k → IsLam φ 1 f → IsLam ψ 1 g → IsLam (φ + ψ) 1 k → ∀ s, k s = f s * g s

open Classical in
structure IfOrd : Prop where
  zero : ∀ K, Ord (0 : W.Fam K) 0
  add : ∀ {K} {φ ψ : W.Fam K} {d e}, Ord φ d → Ord ψ e → Ord (φ + ψ) (d + e)
  uniq : ∀ {K} {φ : W.Fam K} {d e}, Ord φ d → Ord φ e → d = e
  ind : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) {φ : W.Fam K} {d},
    (∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl w))) → Ord φ d → Ord (InduceFamily h φ) d
  rs : ∀ {K} (ρ ρ' : W.Cusp K),
    Ord (tensorFamily₂ (W.par ρ) (dualFamily₂ (W.par ρ'))) (if ρ = ρ' then 1 else 0)

structure IfReal : Prop where
  ps_add : ∀ {K} (φ ψ : W.Fam K) v, realPlaceExponents (φ + ψ) v = realPlaceExponents φ v + realPlaceExponents ψ v
  ps_shift : ∀ {K} (φ : W.Fam K) (x : ℝ) v, realPlaceExponents (shiftFamily x φ) v = (realPlaceExponents φ v).map (· + (x : ℂ))
  psTensor : ∀ {K} (φ ψ : W.Fam K) v,
    realPlaceExponents (tensorFamily₂ φ ψ) v = (realPlaceExponents φ v).bind fun p => (realPlaceExponents ψ v).map (p + ·)
  card_ps : ∀ {K} (φ : W.Fam K) v, (realPlaceExponents φ v).card = parameterDim (φ (.inr v))
  ps_stable : ∀ {K} (ρ : W.Cusp K) v,
    (realPlaceExponents (W.par ρ) v).map (fun p => -starRingEnd ℂ p) = realPlaceExponents (W.par ρ) v
  inG : ∀ {K n lam v₀}, (2 * n + 1).Prime → Dv v₀ 2 → (∀ v, Spread 1 (lam v)) →
    ∀ τ ∈ W.T K n lam v₀, InRegularSelfDualClass (2 * n + 1) τ ∧ ∀ v, realPlaceExponents (W.par τ) v = symmetricWeights (lam v)
  temp : ∀ {K m} {τ : W.Cusp K}, Odd m → InRegularSelfDualClass m τ → ∀ v, IsTemperedAt τ v

def CuspidalBaseChangeExists₂ : Prop := ∀ {F K : TotallyRealSubfield} (h : F ≤ K) (m : ℕ) (τ : W.Cusp F), m.Prime → Odd m → InRegularSelfDualClass m τ →
  ∃ τ' : W.Cusp K, W.par τ' = RestrictFamily h (W.par τ)
end SymmetricPowerDeduction
end
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData

def HoldsCodiscretely (p : ℂ → Prop) : Prop := ∀ z, ∀ᶠ s in 𝓝[≠] z, p s
theorem HoldsCodiscretely.and {p q} (h : HoldsCodiscretely p) (h' : HoldsCodiscretely q) : HoldsCodiscretely fun s => p s ∧ q s := fun z => (h z).and (h' z)
theorem HoldsCodiscretely.mono {p q : ℂ → Prop} (h : HoldsCodiscretely p) (h' : ∀ s, p s → q s) : HoldsCodiscretely q :=
  fun z => (h z).mono h'
theorem HoldsCodiscretely.of_all {p : ℂ → Prop} (h : ∀ s, p s) : HoldsCodiscretely p := fun _ => .of_forall h
theorem HoldsCodiscretely.ex {p} (h : HoldsCodiscretely p) : ∃ s, p s := (h 0).exists
theorem holdsCodiscretely_ne_zero_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∃ s, f s ≠ 0) : HoldsCodiscretely fun s => f s ≠ 0 := by
  intro z
  have ha : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
  rcases (hf.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · obtain ⟨s, hs⟩ := h
    exact absurd (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z) h0 (Set.mem_univ s)) hs
  · exact h0
theorem ext_half {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (x₀ : ℝ)
    (h : HoldsCodiscretely fun s => x₀ < s.re → f s = g s) (s) : f s = g s := by
  have h1 : ∀ᶠ s in 𝓝[≠] ((x₀ + 1 : ℝ) : ℂ), x₀ < s.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  have := ((h _).and h1).mono fun s hs => hs.1 hs.2
  exact congrFun (AnalyticOnNhd.eq_of_frequently_eq (fun x _ => hf.analyticAt x)
    (fun x _ => hg.analyticAt x) this.frequently) s
theorem holdsCodiscretely_prod_ne_zero {α} (S : Finset α) (f : α → ℂ → ℂ) (h : ∀ a ∈ S, HoldsCodiscretely fun s => f a s ≠ 0) :
    HoldsCodiscretely fun s => ∏ a ∈ S, f a s ≠ 0 := fun z =>
  ((eventually_all_finset S).2 fun a ha => h a ha z).mono fun _ hs => Finset.prod_ne_zero_iff.2 hs

namespace Loc
variable {l : Loc}
theorem parameterLFactorInv_sum₂ {α} (S : Finset α) (f : α → l.Par) (s) :
    ParameterLFactorInv (∑ a ∈ S, f a) s = ∏ a ∈ S, ParameterLFactorInv (f a) s := by
  classical induction S using Finset.induction_on <;> simp [*]
theorem parameterEpsilon_sum {α} (S : Finset α) (f : α → l.Par) (s) :
    parameterEpsilon (∑ a ∈ S, f a) s = ∏ a ∈ S, parameterEpsilon (f a) s := by
  classical induction S using Finset.induction_on <;> simp [*]
theorem dualParameter_sum {α} (S : Finset α) (f : α → l.Par) :
    dualP (∑ a ∈ S, f a) = ∑ a ∈ S, dualP (f a) := by
  classical induction S using Finset.induction_on <;> simp [*]
theorem Laws.diff_L (H : l.Laws) (φ : l.Par) :
    Differentiable ℂ (ParameterLFactorInv φ) ∧ HoldsCodiscretely fun s => ParameterLFactorInv φ s ≠ 0 := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨by unfold ParameterLFactorInv; simp, .of_all (by simp)⟩
  | cons a φ ih =>
    have e : ParameterLFactorInv (a ::ₘ φ) = fun s => l.Linv a.1 (s + a.2) * ParameterLFactorInv φ s := by
      ext s; simp [ParameterLFactorInv]
    have d : Differentiable ℂ fun s => l.Linv a.1 (s + a.2) :=
      (H.L_diff a.1).1.comp (differentiable_id.add_const _)
    obtain ⟨s, hs⟩ := (H.L_diff a.1).2
    rw [e]
    exact ⟨d.mul ih.1, ((holdsCodiscretely_ne_zero_of_differentiable d ⟨s - a.2, by simpa using hs⟩).and ih.2).mono
      fun s h => mul_ne_zero h.1 h.2⟩
theorem Laws.diff_eps (H : l.Laws) (φ : l.Par) :
    Differentiable ℂ (parameterEpsilon φ) ∧ ∀ s, parameterEpsilon φ s ≠ 0 := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨by unfold parameterEpsilon; simp, by simp⟩
  | cons a φ ih =>
    have e : parameterEpsilon (a ::ₘ φ) = fun s => l.eps a.1 (s + a.2) * parameterEpsilon φ s := by
      ext s; simp [parameterEpsilon]
    rw [e]
    exact ⟨((H.eps_diff a.1).1.comp (differentiable_id.add_const _)).mul ih.1,
      fun s => mul_ne_zero ((H.eps_diff a.1).2 _) (ih.2 s)⟩
end Loc

variable {W : AutomorphicData} {F K : TotallyRealSubfield}
theorem two_le_qv₂ (v : TotallyRealFieldFinitePlace K) : 2 ≤ qv v := by
  have h0 : qv v ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : qv v ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega
theorem residueCard_cast_ne_zero₇ (v : TotallyRealFieldFinitePlace K) : (qv v : ℂ) ≠ 0 := by have := two_le_qv₂ v; norm_cast; omega
theorem trPow_add (a b : Multiset ℂ) (k) : DirichletSeriesPositivity.trPow (a + b) k = DirichletSeriesPositivity.trPow a k + DirichletSeriesPositivity.trPow b k := by
  simp [DirichletSeriesPositivity.trPow]
theorem tr_add (φ ψ : W.Fam K) : tr (φ + ψ) = tr φ + tr ψ := by
  ext v k; simp [tr, trPow_add]
theorem tr_zero : tr (0 : W.Fam K) = 0 := by ext v k; simp [tr, DirichletSeriesPositivity.trPow]
theorem AutomorphicData.HasPartialEulerProduct.uniq {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s z z'} (h : HasPartialEulerProduct c S s z) (h' : HasPartialEulerProduct c S s z') : z = z' := by
  obtain ⟨y, a, rfl⟩ := h; obtain ⟨y', a', rfl⟩ := h'; rw [a.unique a']
theorem AutomorphicData.HasPartialEulerProduct.ne {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s z} (h : HasPartialEulerProduct c S s z) : z ≠ 0 := by
  obtain ⟨y, -, rfl⟩ := h; exact Complex.exp_ne_zero _
theorem AutomorphicData.HasPartialEulerProduct.add {c c' : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s z z'} (h : HasPartialEulerProduct c S s z) (h' : HasPartialEulerProduct c' S s z') :
    HasPartialEulerProduct (c + c') S s (z * z') := by
  obtain ⟨y, a, rfl⟩ := h; obtain ⟨y', a', rfl⟩ := h'
  refine ⟨y + y', ?_, (Complex.exp_add _ _).symm⟩
  convert a.add a' using 2
  simp [term]; ring
theorem eul_zero (S : Finset (Pl K)) (s) : HasPartialEulerProduct 0 S s 1 :=
  ⟨0, by convert hasSum_zero using 2; simp [term], by simp⟩
theorem AutomorphicData.HasPartialEulerProduct.congr {c c' : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s z} (h : HasPartialEulerProduct c S s z)
    (e : ∀ v, Sum.inl v ∉ S → c v = c' v) : HasPartialEulerProduct c' S s z := by
  obtain ⟨y, a, rfl⟩ := h
  refine ⟨y, ?_, rfl⟩
  convert a using 1
  ext x; simp [term, e x.1.1 x.1.2]
theorem tr_shift (H : LocalFacts W) (x : ℝ) (φ : W.Fam K) (v k) :
    tr (shiftFamily x φ) v k = tr φ v k * (qv v : ℂ) ^ (-((k : ℂ) * x)) := by
  have hq : (W.loc K (.inl v)).q ≠ 0 := by rw [H.q_eq]; exact_mod_cast residueCard_cast_ne_zero₇ v
  simp only [tr, shiftFamily, sat_shift hq, DirichletSeriesPositivity.trPow, Multiset.map_map, Function.comp_def, mul_pow,
    Multiset.sum_map_mul_right, H.q_eq]
  rw [← Complex.cpow_nat_mul]; simp
theorem eul_shift (H : LocalFacts W) (x : ℝ) (φ : W.Fam K) {S s z} :
    HasPartialEulerProduct (tr (shiftFamily x φ)) S s z ↔ HasPartialEulerProduct (tr φ) S (s + x) z := by
  have : term (tr (shiftFamily x φ)) S s = term (tr φ) S (s + x) := by
    ext y; simp only [term, tr_shift H]
    rw [mul_assoc, ← Complex.cpow_add _ _ (residueCard_cast_ne_zero₇ _)]; push_cast; ring_nf
  simp [HasPartialEulerProduct, this]

theorem isLam_zero : IsLam (0 : W.Fam K) 1 1 :=
  .of_forall fun S => ⟨0, fun s _ => ⟨1, by rw [tr_zero]; exact eul_zero S s, by simp⟩⟩
theorem AutomorphicData.IsLam.add {φ ψ : W.Fam K} {P Q f g} (h : IsLam φ P f) (h' : IsLam ψ Q g) :
    IsLam (φ + ψ) (P * Q) (f * g) := by
  filter_upwards [h, h'] with S ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨max x y, fun s hs => ?_⟩
  obtain ⟨z, a, b⟩ := hx s (lt_of_le_of_lt (le_max_left _ _) hs)
  obtain ⟨z', a', b'⟩ := hy s (lt_of_le_of_lt (le_max_right _ _) hs)
  refine ⟨z * z', tr_add φ ψ ▸ a.add a', ?_⟩
  simp only [Pi.add_apply, Pi.mul_apply, parameterLFactorInv_add, Finset.prod_mul_distrib]
  linear_combination (g s * ∏ v ∈ S, ParameterLFactorInv (ψ v) s) * b + P s * z * b'
theorem AutomorphicData.IsLam.shift (H : LocalFacts W) {φ : W.Fam K} {P f} (x : ℝ) (h : IsLam φ P f) :
    IsLam (shiftFamily x φ) (fun s => P (s + x)) fun s => f (s + x) := by
  filter_upwards [h] with S ⟨y, hy⟩
  refine ⟨y - x, fun s hs => ?_⟩
  obtain ⟨z, a, b⟩ := hy (s + x) (by simp; linarith)
  exact ⟨z, (eul_shift H x φ).2 a, by simpa [shiftFamily, parameterLFactorInv_shift] using b⟩
theorem AutomorphicData.IsEps.add {φ ψ : W.Fam K} {e e'} (h : IsEps φ e) (h' : IsEps ψ e') :
    IsEps (φ + ψ) (e * e') := by
  filter_upwards [h, h'] with S a b s
  simp [a s, b s, Finset.prod_mul_distrib]
theorem AutomorphicData.IsEps.shift {φ : W.Fam K} {e} (x : ℝ) (h : IsEps φ e) :
    IsEps (shiftFamily x φ) fun s => e (s + x) := by
  filter_upwards [h] with S a s
  simp [a, shiftFamily, parameterEpsilon_shift]
theorem isEps_zero : IsEps (0 : W.Fam K) 1 := .of_forall fun S s => by simp
theorem dualFamily_add (φ ψ : W.Fam K) : dualFamily₂ (φ + ψ) = dualFamily₂ φ + dualFamily₂ ψ := by
  ext1 v; simp [dualFamily₂]
theorem dualFamily_zero : dualFamily₂ (0 : W.Fam K) = 0 := by ext1 v; simp [dualFamily₂]
theorem dualFamily_shift (x) (φ : W.Fam K) : dualFamily₂ (shiftFamily x φ) = shiftFamily (-x) (dualFamily₂ φ) := by
  ext1 v; simp [dualFamily₂, shiftFamily, dualParameter_shift]

theorem nice_zero : Nice (0 : W.Fam K) :=
  ⟨1, 1, 1, differentiable_const _, differentiable_const _, isLam_zero, dualFamily_zero ▸ isLam_zero,
    isEps_zero, by simp, fun _ _ => ⟨1, by simp⟩⟩
theorem meroFuncEq_zero : HasMeromorphicFunctionalEq (0 : W.Fam K) :=
  ⟨1, 1, 1, 1, 1, differentiable_const _, differentiable_const _, differentiable_const _,
    differentiable_const _, one_ne_zero, one_ne_zero, isLam_zero, dualFamily_zero ▸ isLam_zero,
    isEps_zero, by simp⟩
theorem nice_add {φ ψ : W.Fam K} (h : Nice φ) (h' : Nice ψ) : Nice (φ + ψ) := by
  obtain ⟨f, g, e, a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨f', g', e', b1, b2, b3, b4, b5, b6, b7⟩ := h'
  refine ⟨f * f', g * g', e * e', a1.mul b1, a2.mul b2, by simpa using a3.add b3,
    by simpa [dualFamily_add] using a4.add b4, a5.add b5, fun s => by simp [a6 s, b6 s]; ring,
    fun a b => ?_⟩
  obtain ⟨C, hC⟩ := a7 a b; obtain ⟨C', hC'⟩ := b7 a b
  exact ⟨C * C', fun s h1 h2 => by
    simpa using mul_le_mul (hC s h1 h2) (hC' s h1 h2) (norm_nonneg _)
      ((norm_nonneg _).trans (hC s h1 h2))⟩
theorem ne_ex {P : ℂ → ℂ} (h : P ≠ 0) : ∃ s, P s ≠ 0 := Function.ne_iff.1 h
theorem ent_mul_ne {P Q : ℂ → ℂ} (a : Differentiable ℂ P) (b : Differentiable ℂ Q) (c : P ≠ 0)
    (d : Q ≠ 0) : P * Q ≠ 0 := by
  obtain ⟨s, h1, h2⟩ := ((holdsCodiscretely_ne_zero_of_differentiable a (ne_ex c)).and (holdsCodiscretely_ne_zero_of_differentiable b (ne_ex d))).ex
  exact Function.ne_iff.2 ⟨s, mul_ne_zero h1 h2⟩
theorem meroFuncEq_add {φ ψ : W.Fam K} (h : HasMeromorphicFunctionalEq φ) (h' : HasMeromorphicFunctionalEq ψ) : HasMeromorphicFunctionalEq (φ + ψ) := by
  obtain ⟨f, g, e, P, Q, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  obtain ⟨f', g', e', P', Q', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h'
  refine ⟨f * f', g * g', e * e', P * P', Q * Q', a1.mul b1, a2.mul b2, a3.mul b3, a4.mul b4,
    ent_mul_ne a3 b3 a5 b5, ent_mul_ne a4 b4 a6 b6, a7.add b7, dualFamily_add φ ψ ▸ a8.add b8,
    a9.add b9, fun s => ?_⟩
  simp only [Pi.mul_apply]
  linear_combination (f' s * Q' (1 - s)) * a10 s + (e s * P s * g (1 - s)) * b10 s
theorem differentiable_comp_add_const_complex {f : ℂ → ℂ} (h : Differentiable ℂ f) (x : ℂ) : Differentiable ℂ fun s => f (s + x) :=
  h.comp (differentiable_id.add_const _)
theorem nice_shift (H : LocalFacts W) {φ : W.Fam K} (x : ℝ) (h : Nice φ) : Nice (shiftFamily x φ) := by
  obtain ⟨f, g, e, a1, a2, a3, a4, a5, a6, a7⟩ := h
  refine ⟨_, _, _, differentiable_comp_add_const_complex a1 x, differentiable_comp_add_const_complex a2 (-x : ℝ), a3.shift H x, dualFamily_shift x φ ▸ a4.shift H (-x),
    a5.shift x, fun s => by rw [a6]; push_cast; ring_nf, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := a7 (a + x) (b + x)
  exact ⟨C, fun s h1 h2 => hC _ (by simpa) (by simpa)⟩
theorem meroFuncEq_shift (H : LocalFacts W) {φ : W.Fam K} (x : ℝ) (h : HasMeromorphicFunctionalEq φ) : HasMeromorphicFunctionalEq (shiftFamily x φ) := by
  obtain ⟨f, g, e, P, Q, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  have k : ∀ {P : ℂ → ℂ} (y : ℂ), P ≠ 0 → (fun s => P (s + y)) ≠ 0 := fun y h => by
    obtain ⟨s, hs⟩ := ne_ex h
    exact Function.ne_iff.2 ⟨s - y, by simpa using hs⟩
  refine ⟨_, _, _, _, _, differentiable_comp_add_const_complex a1 x, differentiable_comp_add_const_complex a2 (-x : ℝ), differentiable_comp_add_const_complex a3 x, differentiable_comp_add_const_complex a4 (-x : ℝ), k _ a5, k _ a6,
    a7.shift H x, dualFamily_shift x φ ▸ a8.shift H (-x), a9.shift x, fun s => ?_⟩
  have := a10 (s + x)
  rw [show 1 - (s + x) = 1 - s + ((-x : ℝ) : ℂ) by push_cast; ring] at this
  exact this
end SymmetricPowerDeduction
end
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem mem_above' {h : F ≤ K} {v w} : w ∈ above h v ↔ below h w = v := by simp [above]
open Classical in
noncomputable def pre (h : F ≤ K) (S : Finset (Pl F)) : Finset (Pl K) := S.biUnion (above h)
theorem mem_pre {h : F ≤ K} {S w} : w ∈ pre h S ↔ below h w ∈ S := by simp [pre, mem_above']
theorem tendsto_pre (h : F ≤ K) : Tendsto (pre h) atTop atTop := by
  classical
  refine tendsto_atTop.2 fun T => ?_
  filter_upwards [eventually_ge_atTop (T.image (below h))] with S hS w hw
  exact mem_pre.2 (hS (Finset.mem_image_of_mem _ hw))
theorem prod_pre (h : F ≤ K) (S) (g : Pl K → ℂ) :
    ∏ v ∈ S, ∏ w ∈ above h v, g w = ∏ w ∈ pre h S, g w := by
  classical
  rw [pre, Finset.prod_biUnion]
  intro a _ b _ hab
  refine Finset.disjoint_left.2 fun w h1 h2 => hab ?_
  rw [← mem_above'.1 h1, ← mem_above'.1 h2]
theorem ev_out {p : TotallyRealFieldFinitePlace K → Prop} (h : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ S : Finset (Pl K) in atTop, ∀ v, Sum.inl v ∉ S → p v := by
  classical
  filter_upwards [eventually_ge_atTop ((Set.Finite.toFinset h).image Sum.inl)] with S hS v hv
  by_contra hp
  exact hv (hS (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 hp)))

theorem trPow_bind {α} (S : Multiset α) (f : α → Multiset ℂ) (k) :
    DirichletSeriesPositivity.trPow (S.bind f) k = (S.map fun a => DirichletSeriesPositivity.trPow (f a) k).sum := by
  simp [DirichletSeriesPositivity.trPow, Multiset.map_bind, Multiset.sum_bind]
theorem trPow_sat_sum {α} {l : Loc} (S : Finset α) (f : α → l.Par) (k) :
    DirichletSeriesPositivity.trPow (sat (∑ a ∈ S, f a)) k = ∑ a ∈ S, DirichletSeriesPositivity.trPow (sat (f a)) k := by
  classical induction S using Finset.induction_on with
  | empty => simp [DirichletSeriesPositivity.trPow]
  | insert a S ha ih => simp [ha, ih, trPow_add]

theorem trPow_satake_inducedParameter (H : LocalFacts W) (h : F ≤ K) {v w} (e : finitePlaceBelow h w = v) (e1 : placeRamificationIdx h w = 1)
    (φ : W.Fam K) (u : Unr (φ (.inl w))) (k : ℕ) :
    DirichletSeriesPositivity.trPow (sat (induceParameter h (.inl v) (.inl w) (φ (.inl w)))) k
      = if placeResidueDeg h w ∣ k then placeResidueDeg h w * tr φ w (k / placeResidueDeg h w) else 0 := by
  obtain ⟨hq, -, ha⟩ := H.ind_unr h v w e e1
  have : ∀ a ∈ φ (.inl w), DirichletSeriesPositivity.trPow (sat ((W.ind h (.inl v) (.inl w) a.1).map fun c => (c, a.2))) k
      = if placeResidueDeg h w ∣ k then placeResidueDeg h w * ((W.loc K (.inl w)).ev a.1 *
        ((W.loc K (.inl w)).q : ℂ) ^ (-(a.2 : ℂ))) ^ (k / placeResidueDeg h w) else 0 := by
    intro a ha'
    have := (ha a.1 (u a ha')).2 k
    simp only [DirichletSeriesPositivity.trPow, sat, Multiset.map_map, Function.comp_def, mul_pow,
      Multiset.sum_map_mul_right] at this ⊢
    rw [this]
    split_ifs with hd
    · obtain ⟨j, rfl⟩ := hd
      have hf : 0 < placeResidueDeg h w := (H.ind_unr h v w e e1).2.1
      rw [Nat.mul_div_cancel_left _ hf, H.q_eq, H.q_eq, hq, mul_assoc, pow_mul]
      congr 3
      push_cast
      rw [← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    · simp
  have e2 : sat (induceParameter h (.inl v) (.inl w) (φ (.inl w))) = (φ (.inl w)).bind fun a =>
      sat ((W.ind h (.inl v) (.inl w) a.1).map fun c => (c, a.2)) := by
    simp [sat, induceParameter, Multiset.map_bind]
  rw [e2, trPow_bind, Multiset.map_congr rfl this]
  split_ifs
  · simp [tr, DirichletSeriesPositivity.trPow, sat, Multiset.sum_map_mul_left]
  · simp

theorem eul_ind (H : LocalFacts W) (h : F ≤ K) {φ : W.Fam K} {S s z}
    (g : ∀ w, Sum.inl w ∉ pre h S → placeRamificationIdx h w = 1 ∧ Unr (φ (.inl w)))
    (E : HasPartialEulerProduct (tr φ) (pre h S) s z) : HasPartialEulerProduct (tr (InduceFamily h φ)) S s z := by
  obtain ⟨y, hy, rfl⟩ := E
  refine ⟨y, ?_, rfl⟩
  let t : Out (pre h S) × ℕ → ℂ := fun x =>
    DirichletSeriesPositivity.trPow (sat (induceParameter h (.inl (finitePlaceBelow h x.1.1)) (.inl x.1.1) (φ (.inl x.1.1)))) (x.2 + 1)
      * (qv (finitePlaceBelow h x.1.1) : ℂ) ^ (-((x.2 + 1 : ℂ) * s)) / (x.2 + 1)
  have hf : ∀ w : Out (pre h S), 1 ≤ placeResidueDeg h w.1 := fun w =>
    (H.ind_unr h _ w.1 rfl (g _ w.2).1).2.1
  let i : Out (pre h S) × ℕ → Out (pre h S) × ℕ := fun x => (x.1, placeResidueDeg h x.1.1 * (x.2 + 1) - 1)
  have hi1 : ∀ x, (i x).2 + 1 = placeResidueDeg h x.1.1 * (x.2 + 1) := fun x => by
    have : 0 < placeResidueDeg h x.1.1 * (x.2 + 1) := Nat.mul_pos (hf _) (by omega)
    simp only [i]; omega
  have hi : Function.Injective i := by
    rintro ⟨a, b⟩ ⟨c, d⟩ e
    have e1 : a = c := congrArg Prod.fst e
    subst e1
    have := (hi1 (a, b)).symm.trans ((congrArg (·.2 + 1) e).trans (hi1 (a, d)))
    have := Nat.eq_of_mul_eq_mul_left (hf a) this
    simpa using this
  have ht : HasSum t y := by
    rw [← hi.hasSum_iff]
    · convert hy using 1
      ext x
      have c1 : (((i x).2 : ℂ) + 1) = placeResidueDeg h x.1.1 * (x.2 + 1) := by exact_mod_cast hi1 x
      have hf0 : (placeResidueDeg h x.1.1 : ℂ) ≠ 0 := by have := hf x.1; norm_cast; omega
      simp only [Function.comp, t, term]
      rw [c1, hi1, show (i x).1 = x.1 from rfl, trPow_satake_inducedParameter H h rfl (g _ x.1.2).1 φ (g _ x.1.2).2,
        if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (hf _),
        (H.ind_unr h _ x.1.1 rfl (g _ x.1.2).1).1]
      push_cast
      rw [← Complex.natCast_cpow_natCast_mul]
      have : (x.2 : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero x.2
      rw [show (placeResidueDeg h x.1.1 : ℂ) * -((x.2 + 1) * s) = -(placeResidueDeg h x.1.1 * (x.2 + 1) * s) by ring]
      field_simp
    · intro x hx
      simp only [t]
      rw [trPow_satake_inducedParameter H h rfl (g _ x.1.2).1 φ (g _ x.1.2).2, if_neg]
      · simp
      · rintro ⟨j, hj⟩
        apply hx
        rcases j with _ | j
        · omega
        · exact ⟨(x.1, j), Prod.ext rfl (by simp only [i]; omega)⟩
  let m : Out (pre h S) × ℕ → Out S × ℕ := fun x =>
    (⟨finitePlaceBelow h x.1.1, fun c => x.1.2 (mem_pre.2 c)⟩, x.2)
  rw [← (Equiv.sigmaFiberEquiv m).hasSum_iff] at ht
  refine ht.sigma fun x => ?_
  let G : Pl K → ℂ := fun w => DirichletSeriesPositivity.trPow (sat (induceParameter h (.inl x.1.1) w (φ w))) (x.2 + 1)
      * (qv x.1.1 : ℂ) ^ (-((x.2 + 1 : ℂ) * s)) / (x.2 + 1)
  have e1 : term (tr (InduceFamily h φ)) S s x = ∑ w ∈ above h (.inl x.1.1), G w := by
    simp only [term, tr, InduceFamily, trPow_sat_sum, G, Finset.sum_mul, Finset.sum_div]
  let b : {y // m y = x} → above h (.inl x.1.1) := fun y =>
    ⟨.inl y.1.1.1, mem_above'.2 (congrArg (fun z : Out S × ℕ => (Sum.inl z.1.1 : Pl F)) y.2)⟩
  have hb : Function.Bijective b := by
    constructor
    · rintro ⟨⟨a, k⟩, e⟩ ⟨⟨a', k'⟩, e'⟩ c
      have c1 : a = a' := Subtype.ext (Sum.inl.inj (congrArg Subtype.val c))
      have c2 : k = k' := (congrArg Prod.snd e).trans (congrArg Prod.snd e').symm
      subst c1 c2; rfl
    · rintro ⟨w | w, hw⟩
      · have hw' := mem_above'.1 hw
        exact ⟨⟨(⟨w, fun c => x.1.2 (hw' ▸ mem_pre.1 c)⟩, x.2),
          Prod.ext (Subtype.ext (Sum.inl.inj hw')) rfl⟩, rfl⟩
      · cases mem_above'.1 hw
  have := (Equiv.ofBijective b hb).hasSum_iff.2 ((above h (.inl x.1.1)).hasSum G)
  rw [e1]
  convert this using 1
  ext ⟨y, hy⟩
  subst hy
  rfl

theorem good_pre (H : FieldFacts) (h : F ≤ K) {φ : W.Fam K}
    (u : ∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl w))) : ∀ᶠ S in atTop,
    ∀ w, Sum.inl w ∉ pre h S → placeRamificationIdx h w = 1 ∧ Unr (φ (.inl w)) :=
  (tendsto_pre h).eventually (ev_out ((H.unram h).and u))
theorem isLam_ind (H : Hyp W) (h : F ≤ K) {φ : W.Fam K} {P f}
    (u : ∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl w))) (a : IsLam φ P f) : IsLam (InduceFamily h φ) P f := by
  filter_upwards [good_pre H.ff h u, (tendsto_pre h).eventually a] with S g ⟨x, hx⟩
  refine ⟨x, fun s hs => ?_⟩
  obtain ⟨z, a, b⟩ := hx s hs
  refine ⟨z, eul_ind H.lf h g a, ?_⟩
  rw [← b, ← prod_pre]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [InduceFamily, parameterLFactorInv_sum₂]
  exact Finset.prod_congr rfl fun w hw => (H.lf.ind_L h v w (mem_above'.1 hw) _ s).1
theorem isEps_ind (H : Hyp W) (h : F ≤ K) {φ : W.Fam K} {e} (N) (d : ∀ w, parameterDim (φ w) = N)
    (a : IsEps φ e) : IsEps (InduceFamily h φ) e := by
  filter_upwards [(tendsto_pre h).eventually (H.lf.lam_prod h), (tendsto_pre h).eventually a]
    with S g a s
  have : ∏ w ∈ pre h S, (W.lam h w ^ N * parameterEpsilon (φ w) s) = e s := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow, g, a]; simp
  rw [← this, ← prod_pre]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [InduceFamily, parameterEpsilon_sum]
  exact Finset.prod_congr rfl fun w hw => by
    rw [(H.lf.ind_L h v w (mem_above'.1 hw) _ s).2, d]
theorem dualFamily_induced (H : LocalFacts W) (h : F ≤ K) (φ : W.Fam K) :
    dualFamily₂ (InduceFamily h φ) = InduceFamily h (dualFamily₂ φ) := by
  ext1 v
  simp only [dualFamily₂, InduceFamily, dualParameter_sum]
  exact Finset.sum_congr rfl fun w hw => (H.ind_dual h v w (mem_above'.1 hw) _).symm
theorem eventually_unramified_dualFamily (H : LocalFacts W) {φ : W.Fam K}
    (u : ∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl w))) :
    ∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (dualFamily₂ φ (.inl w)) := u.mono fun _ a => (H.laws _ _).unramified_dualParameter a
end SymmetricPowerDeduction
end
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem diff_prodL (H : LocalFacts W) (φ : W.Fam K) {α} (S : Finset α) (i : α → Pl K) :
    Differentiable ℂ (fun s => ∏ v ∈ S, ParameterLFactorInv (φ (i v)) s) ∧
    HoldsCodiscretely fun s => ∏ v ∈ S, ParameterLFactorInv (φ (i v)) s ≠ 0 :=
  ⟨Differentiable.fun_finsetProd fun _ _ => ((H.laws _ _).diff_L _).1,
    holdsCodiscretely_prod_ne_zero S _ fun _ _ => ((H.laws _ _).diff_L _).2⟩

theorem lam_cmp (H : LocalFacts W) {φ ψ : W.Fam K} {P Q f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    (a : IsLam φ P f) (b : IsLam ψ Q g) (e : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, φ (.inl v) = ψ (.inl v)) :
    ∀ᶠ S : Finset (Pl K) in atTop, ∀ s,
      f s * Q s * ∏ v ∈ S, ParameterLFactorInv (φ v) s = g s * P s * ∏ v ∈ S, ParameterLFactorInv (ψ v) s := by
  filter_upwards [a, b, ev_out e] with S ⟨x, hx⟩ ⟨y, hy⟩ e
  refine ext_half ((hf.mul hQ).mul (diff_prodL H φ S id).1) ((hg.mul hP).mul (diff_prodL H ψ S id).1)
    (max x y) (.of_all fun s hs => ?_)
  obtain ⟨z, a, b⟩ := hx s (lt_of_le_of_lt (le_max_left _ _) hs)
  obtain ⟨z', a', b'⟩ := hy s (lt_of_le_of_lt (le_max_right _ _) hs)
  have : z = z' := (a.congr fun v hv => by ext k; simp [tr, e v hv]).uniq a'
  subst this
  linear_combination Q s * b - P s * b'

theorem prod_split (g : Pl K → ℂ) : ∀ᶠ S : Finset (Pl K) in atTop,
    ∏ v ∈ S, g v = (∏ v ∈ S.toLeft, g (.inl v)) * ∏ v : TotallyRealFieldInfinitePlace K, g (.inr v) := by
  classical
  filter_upwards [eventually_ge_atTop (Finset.univ.image (Sum.inr : TotallyRealFieldInfinitePlace K → Pl K))] with S hS
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  congr 2
  exact Finset.eq_univ_of_forall fun v => Finset.mem_toRight.2 (hS (by simp))
theorem prod_split' : ∀ᶠ S : Finset (Pl K) in atTop, ∀ g : Pl K → ℂ,
    ∏ v ∈ S, g v = (∏ v ∈ S.toLeft, g (.inl v)) * ∏ v : TotallyRealFieldInfinitePlace K, g (.inr v) := by
  classical
  filter_upwards [eventually_ge_atTop (Finset.univ.image (Sum.inr : TotallyRealFieldInfinitePlace K → Pl K))] with S hS g
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  congr 2
  exact Finset.eq_univ_of_forall fun v => Finset.mem_toRight.2 (hS (by simp))

theorem ent_cancel {f g p : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hp : HoldsCodiscretely fun s => p s ≠ 0) (e : ∀ s, f s * p s = g s * p s) (s) : f s = g s :=
  ext_half hf hg 0 (hp.mono fun s h _ => mul_right_cancel₀ h (e s)) s

theorem ifNice (H : Hyp W) : IfNice W where
  nice_zero _ := nice_zero
  nice_add := nice_add
  nice_shift x := nice_shift H.lf x
  nice_ind h _ N d u := fun ⟨f, g, e, a1, a2, a3, a4, a5, a6, a7⟩ =>
    ⟨f, g, e, a1, a2, isLam_ind H h u a3,
      dualFamily_induced H.lf h _ ▸ isLam_ind H h (eventually_unramified_dualFamily H.lf u) a4, isEps_ind H h N d a5, a6, a7⟩
  meroFuncEq_zero _ := meroFuncEq_zero
  meroFuncEq_add := meroFuncEq_add
  meroFuncEq_shift x := meroFuncEq_shift H.lf x
  meroFuncEq_ind h _ N d u := fun ⟨f, g, e, P, Q, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ =>
    ⟨f, g, e, P, Q, a1, a2, a3, a4, a5, a6, isLam_ind H h u a7,
      dualFamily_induced H.lf h _ ▸ isLam_ind H h (eventually_unramified_dualFamily H.lf u) a8, isEps_ind H h N d a9, a10⟩
  lam_fin := by
    intro K φ ψ f g hf hg a b e
    obtain ⟨S, h1, h2⟩ := ((lam_cmp H.lf hf hg (differentiable_const 1) (differentiable_const 1)
      a b (.of_forall e)).and prod_split').exists
    refine ent_cancel (hf.mul (diff_prodL H.lf φ _ Sum.inr).1) (hg.mul (diff_prodL H.lf ψ _ Sum.inr).1)
      (diff_prodL H.lf ψ S.toLeft Sum.inl).2 fun s => ?_
    have := h1 s
    rw [h2 fun v => ParameterLFactorInv (φ v) s, h2 fun v => ParameterLFactorInv (ψ v) s] at this
    simp only [e] at this
    linear_combination this
  lam_mul := by
    intro K φ ψ f g k hf hg hk a b c
    obtain ⟨S, h1⟩ := (lam_cmp H.lf hk (hf.mul hg) (differentiable_const 1)
      ((differentiable_const 1).mul (differentiable_const 1)) c (a.add b)
      (.of_forall fun _ => rfl)).exists
    exact ent_cancel hk (hf.mul hg) (diff_prodL H.lf (φ + ψ) S id).2 fun s => by simpa using h1 s

theorem tend_real : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : s ≠ 1 := ne_of_gt hs
    simpa using this

theorem ord_lt {φ : W.Fam K} {d e} (a : Ord φ d) (b : Ord φ e) : ¬ d < e := by
  intro h
  obtain ⟨S, ⟨L, c, hc, h1, h2⟩, L', c', hc', h1', h2'⟩ := (a.and b).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have t0 : Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ (k + 1)) (𝓝[>] 1) (𝓝 0) := by
    have : Continuous fun s : ℝ => ((s : ℂ) - 1) ^ (k + 1) := by fun_prop
    exact (this.tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
  have := t0.mul h2
  rw [zero_mul] at this
  refine hc' (tendsto_nhds_unique h2' (this.congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [(h1 s hs).uniq (h1' s hs)]; ring

theorem ifOrd (H : Hyp W) : IfOrd W where
  zero K := .of_forall fun S => ⟨1, 1, one_ne_zero,
    fun s _ => by rw [tr_zero]; exact eul_zero S s, by simp⟩
  add := by
    intro K φ ψ d e a b
    filter_upwards [a, b] with S ⟨L, c, hc, h1, h2⟩ ⟨L', c', hc', h1', h2'⟩
    refine ⟨L * L', c * c', mul_ne_zero hc hc',
      fun s hs => tr_add φ ψ ▸ (h1 s hs).add (h1' s hs), ?_⟩
    convert h2.mul h2' using 2
    simp only [Pi.mul_apply]; ring
  uniq a b := le_antisymm (not_lt.1 (ord_lt b a)) (not_lt.1 (ord_lt a b))
  ind := by
    intro F K h φ d u a
    filter_upwards [good_pre H.ff h u, (tendsto_pre h).eventually a] with S g ⟨L, c, hc, h1, h2⟩
    exact ⟨L, c, hc, fun s hs => eul_ind H.lf h g (h1 s hs), h2⟩
  rs := by
    intro K ρ ρ'
    filter_upwards [H.af.rs ρ ρ'] with S ⟨L, h1, _, _, h4, h5⟩
    split_ifs with e
    · obtain ⟨c, hc, t⟩ := h4 e
      exact ⟨fun s => L s, c, hc, fun s hs => h1 s (by simpa),
        by simpa [Function.comp_def] using t.comp tend_real⟩
    · obtain ⟨c, hc, t⟩ := h5 e
      exact ⟨fun s => L s, c, hc, fun s hs => h1 s (by simpa),
        by simpa [Function.comp_def] using t.comp tend_real⟩
end SymmetricPowerDeduction
end
section
open NumberField IsDedekindDomain Cardinal
namespace SymmetricPowerDeduction

theorem exists_padicComplexIso (l : ℕ) (hl : l.Prime) : ∃ ι : PrimeWithPadicComplexIso, ι.l = l := by
  haveI : Fact l.Prime := ⟨hl⟩
  have h1 : #ℚ_[l] ≤ 𝔠 := by
    refine (Cardinal.mk_quotient_le).trans ((Cardinal.mk_subtype_le _).trans ?_)
    simp
  have h2 : #(PadicAlgCl l) ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[l] _).trans (max_le h1 aleph0_le_continuum)
  have h3 : 𝔠 ≤ #(PadicAlgCl l) := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[l]).trans
    (Cardinal.mk_le_of_injective (algebraMap ℚ_[l] (PadicAlgCl l)).injective)
  have h4 : #(PadicAlgCl l) = #ℂ := by rw [Cardinal.mk_complex]; exact le_antisymm h2 h3
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := PadicAlgCl l) (L := ℂ)
    (aleph0_lt_continuum.trans_le h3) (Cardinal.eq.1 h4)
  exact ⟨⟨l, ⟨hl⟩, e⟩, rfl⟩

theorem exists_liesOverRationalPrime (K : TotallyRealSubfield) (p : ℕ) (hp : p.Prime) : ∃ v : TotallyRealFieldFinitePlace K, Dv v p := by
  have hne : Ideal.span {(p : 𝓞 K.K)} ≠ ⊤ := by
    intro h
    have := congrArg Ideal.absNorm h
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top] at this
    have h0 : Module.finrank ℤ (𝓞 K.K) ≠ 0 := Module.finrank_pos.ne'
    exact hp.one_lt.ne' ((pow_eq_one_iff_left h0).1 this)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hp' : (p : 𝓞 K.K) ∈ M := hle (Ideal.subset_span rfl)
  refine ⟨⟨M, hM.isPrime, fun h => ?_⟩, hp'⟩
  rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hp'; exact hp.ne_zero hp'
theorem exists_dyadic (K : TotallyRealSubfield) : ∃ v : TotallyRealFieldFinitePlace K, Dv v 2 := exists_liesOverRationalPrime K 2 Nat.prime_two

theorem not_liesOverRationalPrime_and_of_coprime {K : TotallyRealSubfield} (v : TotallyRealFieldFinitePlace K) {p q : ℕ} (h : p.Coprime q) : ¬ (Dv v p ∧ Dv v q) := by
  rintro ⟨h1, h2⟩
  obtain ⟨a, b, e⟩ : IsCoprime (p : 𝓞 K.K) q := Nat.Coprime.cast h
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (e ▸ add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)))
theorem not_liesOverRationalPrime_three_and_five {K : TotallyRealSubfield} (v : TotallyRealFieldFinitePlace K) : ¬ (Dv v 3 ∧ Dv v 5) := not_liesOverRationalPrime_and_of_coprime v (by norm_num)

theorem mem_belowF {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) (x) :
    x ∈ (finitePlaceBelow h w).asIdeal ↔ RingOfIntegers.mapRingHom (incl h) x ∈ w.asIdeal := Iff.rfl
theorem dividesPrime_belowF {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) (p : ℕ) : Dv (finitePlaceBelow h w) p ↔ Dv w p := by
  rw [Dv, mem_belowF, map_natCast]; rfl
theorem belowF_trans {F K M : TotallyRealSubfield} (h : F ≤ K) (h' : K ≤ M) (w : TotallyRealFieldFinitePlace M) :
    finitePlaceBelow h (finitePlaceBelow h' w) = finitePlaceBelow (h.trans h') w := by
  ext x; rfl
theorem below_trans {F K M : TotallyRealSubfield} (h : F ≤ K) (h' : K ≤ M) (w : Pl M) :
    below h (below h' w) = below (h.trans h') w := by
  rcases w with w | w
  · exact congrArg Sum.inl (belowF_trans h h' w)
  · rfl
@[simp] theorem mem_above {F K : TotallyRealSubfield} (h : F ≤ K) {v w} : w ∈ above h v ↔ below h w = v := by
  simp [above]
@[simp] theorem below_inl {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) :
    below h (.inl w) = .inl (finitePlaceBelow h w) := rfl
@[simp] theorem below_inr {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldInfinitePlace K) :
    below h (.inr w) = .inr (w.comap (incl h)) := rfl
theorem tendsto_belowF {F K : TotallyRealSubfield} (h : F ≤ K) :
    Filter.Tendsto (finitePlaceBelow h) Filter.cofinite Filter.cofinite := by
  refine Filter.Tendsto.cofinite_of_finite_preimage_singleton fun v => ?_
  refine Set.Finite.to_subtype (((below_finite h (.inl v)).preimage
    Sum.inl_injective.injOn).subset fun w hw => ?_)
  exact congrArg Sum.inl hw
theorem finite_liesOverRationalPrime (K : TotallyRealSubfield) (p : ℕ) (hp : p ≠ 0) : {v : TotallyRealFieldFinitePlace K | Dv v p}.Finite := by
  have : Ideal.span {(p : 𝓞 K.K)} ≠ 0 := by simpa using hp
  refine (Ideal.finite_factors this).subset fun v hv => ?_
  exact Ideal.dvd_span_singleton.2 hv
theorem rk_pos {F K : TotallyRealSubfield} (h : F ≤ K) : 0 < rk F K :=
  Nat.div_pos (by
    have := F.fd; have := K.fd
    exact IntermediateField.finrank_le_of_le_right (show F.K ≤ K.K from h)) Module.finrank_pos

theorem two_pow_sum (n : ℕ) (ε : Fin n → ℤ) (h : ∀ i, ε i = 0 ∨ ε i = 1 ∨ ε i = -1)
    (h0 : ∑ i, ε i * 2 ^ (n - 1 - i) = 0) : ε = 0 := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [Fin.sum_univ_castSucc] at h0
    have e : ∑ i : Fin n, ε i.castSucc * 2 ^ (n + 1 - 1 - (i.castSucc : ℕ))
        = 2 * ∑ i : Fin n, ε i.castSucc * 2 ^ (n - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : n + 1 - 1 - (i.castSucc : ℕ) = n - 1 - i + 1 := by simp; omega
      rw [this]; ring
    rw [e] at h0
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one] at h0
    have hl : ε (Fin.last n) = 0 := by have := h (Fin.last n); omega
    have := ih (fun i => ε i.castSucc) (fun i => h _) (by omega)
    funext i
    refine Fin.lastCases hl (fun j => congrFun this j) i

theorem exists_spread (n L : ℕ) : ∃ lam : Fin n → ℕ, Spread L lam := by
  refine ⟨fun i => (L + 1) * 2 ^ (n - 1 - i), fun i j hij => ?_, fun i => by positivity,
    fun ε h h0 => ?_⟩
  · have : (i : ℕ) < j := hij
    have := j.2
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) (by omega)) (by omega)
  · have h1 : ∑ i, ε i * 2 ^ (n - 1 - i) ≠ 0 := fun e => h0 (two_pow_sum n ε h e)
    have e : ∑ i, ε i * (((L + 1) * 2 ^ (n - 1 - i) : ℕ) : ℤ)
        = (L + 1) * ∑ i, ε i * 2 ^ (n - 1 - i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ L + 1)]
    have := Int.one_le_abs h1
    nlinarith

theorem Spread.mono {n L L' : ℕ} {lam : Fin n → ℕ} (h : Spread L lam) (hL : L' ≤ L) :
    Spread L' lam := ⟨h.1, h.2.1, fun ε a b => le_trans (by exact_mod_cast hL) (h.2.2 ε a b)⟩

theorem Spread.gap {n L : ℕ} {lam : Fin n → ℕ} (h : Spread L lam) {p p' : ℂ} (hp : p ∈ symmetricWeights lam)
    (hp' : p' ∈ symmetricWeights lam) (hne : p ≠ p') : (L : ℝ) ≤ ‖p - p'‖ := by
  classical
  have one : ∀ (i) (s : ℤ), s = 1 ∨ s = -1 → (L : ℤ) ≤ |s * lam i| := fun i s hs => by
    have := h.2.2 (Pi.single i s) (fun j => by by_cases e : j = i <;> simp [e, Pi.single_apply]; omega)
      (fun e => by have := congrFun e i; simp at this; omega)
    simpa [Pi.single_apply] using this
  have two : ∀ (i j) (s t : ℤ), s = 1 ∨ s = -1 → t = 1 ∨ t = -1 → s * lam i ≠ t * lam j →
      (L : ℤ) ≤ |s * lam i - t * lam j| := fun i j s t hs ht hn => by
    by_cases e : i = j
    · subst e
      have := one i 1 (Or.inl rfl)
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp at hn this ⊢ <;>
        first | omega | (rw [le_abs]; omega)
    · have := h.2.2 (Pi.single i s + Pi.single j (-t)) (fun k => by
          by_cases e1 : k = i <;> by_cases e2 : k = j <;> simp [e1, e2, Pi.single_apply, e, Ne.symm e]
            <;> omega)
        (fun e' => by have := congrFun e' i; simp [Pi.single_apply, e] at this; omega)
      simpa [Pi.single_apply, add_mul, Finset.sum_add_distrib, sub_eq_add_neg] using this
  have key : ∀ p ∈ symmetricWeights lam, p = ((0 : ℤ) : ℂ) ∨
      ∃ (i : Fin n) (s : ℤ), (s = 1 ∨ s = -1) ∧ p = ((s * lam i : ℤ) : ℂ) := fun p hp => by
    simp only [symmetricWeights, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_map] at hp
    rcases hp with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · simp
    · exact .inr ⟨i, 1, by simp, by simp⟩
    · exact .inr ⟨i, -1, by simp, by simp⟩
  have fin : ∀ a b : ℤ, (L : ℤ) ≤ |a - b| → (L : ℝ) ≤ ‖(a : ℂ) - b‖ := fun a b e => by
    rw [← Int.cast_sub, Complex.norm_intCast]; exact_mod_cast e
  rcases key p hp with rfl | ⟨i, s, hs, rfl⟩ <;> rcases key p' hp' with rfl | ⟨j, t, ht, rfl⟩
  · exact absurd rfl hne
  · exact fin _ _ (by simpa using one j t ht)
  · exact fin _ _ (by simpa using one i s hs)
  · exact fin _ _ (two i j s t hs ht fun e => hne (by rw [e]))
end SymmetricPowerDeduction
end
section
open Complex
namespace SymmetricPowerDeduction.GlobalParameters₂

noncomputable def ps1 : RI × ℝ → Multiset ℂ
  | (.inl c, x) => {x + c.2 * I}
  | (.inr c, x) => {x + c.2 * I + ((c.1 : ℕ) : ℂ) / 2, x + c.2 * I - ((c.1 : ℕ) : ℂ) / 2}
noncomputable def realWeilDetParity (a : RI) : ZMod 2 :=
  Sum.elim (fun c => (c.1.toNat : ZMod 2)) (fun c => ((c.1 : ℕ) : ZMod 2) + 1) a
theorem detSign_eq (φ) : detSign φ = (φ.map fun a => realWeilDetParity a.1).sum := rfl

theorem pset_toRealWeilRep (φ : Multiset (RI × ℝ)) : DirichletSeriesPositivity.holomorphicExponents (toRealWeilRep φ) = φ.bind ps1 := by
  induction φ using Multiset.induction_on with
  | empty => simp [DirichletSeriesPositivity.holomorphicExponents, toRealWeilRep]
  | cons a φ ih =>
    rw [Multiset.cons_bind, ← ih]
    rcases a with ⟨c | c, x⟩ <;>
      simp only [DirichletSeriesPositivity.holomorphicExponents, toRealWeilRep, ps1, Multiset.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl,
        Sum.getLeft?_inr, Sum.getRight?_inr,
        Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Multiset.map_add,
        Multiset.map_singleton, Multiset.map_zero, Multiset.insert_eq_cons] <;>
      (try simp only [← Multiset.singleton_add]) <;> abel

theorem ps_D (k : ℕ) (t x : ℝ) : (RI.D k t).bind (fun c => ps1 (c, x))
    = {x + t * I + (k : ℂ) / 2, x + t * I - (k : ℂ) / 2} := by
  unfold RI.D; split_ifs with h
  · simp [ps1]
  · have : k = 0 := by omega
    subst this; simp [ps1]
theorem det_D (k : ℕ) (t : ℝ) : ((RI.D k t).map realWeilDetParity).sum = k + 1 := by
  unfold RI.D; split_ifs with h
  · simp [realWeilDetParity]
  · have : k = 0 := by omega
    subst this; simp [realWeilDetParity]

theorem bind_ps1_tensor (a b : RI) (x y : ℝ) : (a.realWeilTensorDecomposition b).bind (fun c => ps1 (c, x + y))
    = (ps1 (a, x)).bind fun p => (ps1 (b, y)).map (p + ·) := by
  rcases a with a | a <;> rcases b with b | b
  · simp [RI.realWeilTensorDecomposition, ps1]; ring
  · simp only [RI.realWeilTensorDecomposition, ps1, Multiset.singleton_bind, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton]
    push_cast; congr 1 <;> [ring; (congr 1; ring)]
  · simp only [RI.realWeilTensorDecomposition, ps1, Multiset.singleton_bind, Multiset.insert_eq_cons, Multiset.cons_bind,
      Multiset.map_singleton, Multiset.singleton_add]
    push_cast; congr 1 <;> [ring; (congr 1; ring)]
  · simp only [RI.realWeilTensorDecomposition, Multiset.add_bind, ps_D]
    simp only [ps1, Multiset.singleton_bind, Multiset.add_bind, Multiset.map_add,
      Multiset.insert_eq_cons, Multiset.map_singleton, ← Multiset.singleton_add]
    set u : ℂ := ((x + y : ℝ) : ℂ) + ((a.2 + b.2 : ℝ) : ℂ) * I with hu
    set k : ℂ := ((a.1 : ℕ) : ℂ)
    set l : ℂ := ((b.1 : ℕ) : ℂ)
    have e1 : x + a.2 * I + k / 2 + (y + b.2 * I + l / 2) = u + (k + l) / 2 := by
      rw [hu]; push_cast; ring
    have e2 : x + a.2 * I + k / 2 + (y + b.2 * I - l / 2) = u + (k - l) / 2 := by
      rw [hu]; push_cast; ring
    have e3 : x + a.2 * I - k / 2 + (y + b.2 * I + l / 2) = u - (k - l) / 2 := by
      rw [hu]; push_cast; ring
    have e4 : x + a.2 * I - k / 2 + (y + b.2 * I - l / 2) = u - (k + l) / 2 := by
      rw [hu]; push_cast; ring
    rw [e1, e2, e3, e4, Nat.cast_add]
    rcases Int.natAbs_eq (((a.1 : ℕ) : ℤ) - (b.1 : ℕ)) with h | h
    · have : (((((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs : ℕ) : ℂ) = k - l := by
        have := congrArg (Int.cast (R := ℂ)) h
        simp only [Int.cast_sub, Int.cast_natCast] at this; exact this.symm
      rw [this]; abel
    · have : (((((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs : ℕ) : ℂ) = -(k - l) := by
        have := congrArg (Int.cast (R := ℂ)) h
        simp only [Int.cast_sub, Int.cast_natCast, Int.cast_neg] at this; rw [this, neg_neg]
      rw [this, neg_div, ← sub_eq_add_neg, sub_neg_eq_add]; abel

theorem sum_map_det1_tensor (a b : RI) : ((a.realWeilTensorDecomposition b).map realWeilDetParity).sum = b.dim * realWeilDetParity a + a.dim * realWeilDetParity b := by
  have two : (2 : ZMod 2) = 0 := rfl
  rcases a with a | a <;> rcases b with b | b
  · rcases a with ⟨_ | _, _⟩ <;> rcases b with ⟨_ | _, _⟩ <;> simp [RI.realWeilTensorDecomposition, realWeilDetParity, RI.dim] <;> rfl
  · simp [RI.realWeilTensorDecomposition, realWeilDetParity, RI.dim, two]
  · simp [RI.realWeilTensorDecomposition, realWeilDetParity, RI.dim, two]
  · simp only [RI.realWeilTensorDecomposition, Multiset.map_add, Multiset.sum_add, det_D, RI.dim, Sum.elim_inr,
      Nat.cast_ofNat, two, zero_mul, add_zero]
    have : 2 ∣ ((a.1 : ℕ) + b.1 + 1) + ((((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs + 1) := by omega
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ 2).2 this

def Std (a : RI × ℝ) : Prop := (∃ ε, a = (.inl (ε, 0), 0)) ∨ ∃ k, a = (.inr (k, 0), 0)

theorem std_of_int {a : RI × ℝ} (h : |a.2| < 1 / 2) (hi : ∀ p ∈ ps1 a, ∃ n : ℤ, p = n) : Std a := by
  rw [abs_lt] at h
  rcases a with ⟨c | c, x⟩
  · obtain ⟨n, e⟩ := hi (x + c.2 * I) (by simp [ps1])
    have e1 := congrArg re e; have e2 := congrArg im e
    simp at e1 e2 h
    have : n = 0 := by
      have h1 : (-1 : ℝ) < n := by linarith [h.1]
      have h2 : (n : ℝ) < 1 := by linarith [h.2]
      have h1 : -1 < n := by exact_mod_cast h1
      have h2 : n < 1 := by exact_mod_cast h2
      omega
    exact .inl ⟨c.1, by rw [e1, this, ← e2]; simp only [Int.cast_zero, e2]; rw [← e2]⟩
  · obtain ⟨n, e⟩ := hi (x + c.2 * I + ((c.1 : ℕ) : ℂ) / 2) (by simp [ps1])
    have e1 := congrArg re e; have e2 := congrArg im e
    simp at e1 e2 h
    have : 2 * n - (c.1 : ℕ) = 0 := by
      have h1 : (-1 : ℝ) < ((2 * n - (c.1 : ℕ) : ℤ) : ℝ) := by push_cast; linarith [h.1]
      have h2 : ((2 * n - (c.1 : ℕ) : ℤ) : ℝ) < 1 := by push_cast; linarith [h.2]
      have h1 : -1 < 2 * n - (c.1 : ℕ) := by exact_mod_cast h1
      have h2 : 2 * n - (c.1 : ℕ) < 1 := by exact_mod_cast h2
      omega
    have h3 : ((2 * n - (c.1 : ℕ) : ℤ) : ℝ) = 0 := by rw [this]; simp
    push_cast at h3
    have : x = 0 := by linarith
    exact .inr ⟨c.1, by rw [this, ← e2]⟩

open Classical in
theorem std_parts (φ : Multiset (RI × ℝ)) (h : ∀ a ∈ φ, Std a) :
    φ.filter (fun a => ¬ a.1.isLeft) = ((φ.bind ps1).filter fun p => 0 < p.re).map
      (fun p => (.inr (⌊2 * p.re⌋₊.toPNat', 0), 0)) ∧
    (φ.filter fun a => a.1.isLeft).card = (φ.bind ps1).count 0 := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a φ ih =>
    obtain ⟨i1, i2⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    rcases h a (Multiset.mem_cons_self _ _) with ⟨ε, rfl⟩ | ⟨k, rfl⟩
    · simp [ps1, Multiset.filter_cons, Multiset.filter_singleton] at i1 i2 ⊢
      exact ⟨i1, i2⟩
    · have hk : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.2
      have h0 : ((k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.2.ne'
      have h1 : ¬ (((k : ℕ) : ℝ) / 2 < 0) := by linarith
      have h2 : 2 * (((k : ℕ) : ℝ) / 2) = (k : ℕ) := by ring
      simp [ps1, Multiset.filter_cons, Multiset.filter_singleton, hk, h0, h1, h2,
        Multiset.count_cons, Multiset.count_singleton, eq_comm (a := (0 : ℂ))] at i1 i2 ⊢
      exact ⟨i1, i2⟩

theorem real_exact {φ ψ : Multiset (RI × ℝ)} (M : Multiset ℤ) (hM : M.Nodup)
    (hφ : ∀ a ∈ φ, |a.2| < 1 / 2) (hψ : ∀ a ∈ ψ, |a.2| < 1 / 2)
    (e : φ.bind ps1 = M.map (↑)) (e' : ψ.bind ps1 = M.map (↑)) (hd : detSign φ = detSign ψ) :
    φ = ψ := by
  classical
  have std : ∀ φ : Multiset (RI × ℝ), (∀ a ∈ φ, |a.2| < 1 / 2) → φ.bind ps1 = M.map (↑) →
      ∀ a ∈ φ, Std a := fun φ h e a ha => std_of_int (h a ha) fun p hp => by
    obtain ⟨n, -, hn⟩ := Multiset.mem_map.1 (e ▸ Multiset.mem_bind.2 ⟨a, ha, hp⟩)
    exact ⟨n, hn.symm⟩
  have s1 := std φ hφ e; have s2 := std ψ hψ e'
  obtain ⟨a1, a2⟩ := std_parts φ s1
  obtain ⟨b1, b2⟩ := std_parts ψ s2
  rw [e] at a1 a2; rw [e'] at b1 b2
  have hD := a1.trans b1.symm
  have hc : (M.map (Int.cast (R := ℂ))).count 0 ≤ 1 :=
    Multiset.nodup_iff_count_le_one.1 (hM.map Int.cast_injective) 0
  have dφ := Multiset.filter_add_not (fun a : RI × ℝ => a.1.isLeft = true) φ
  have dψ := Multiset.filter_add_not (fun a : RI × ℝ => a.1.isLeft = true) ψ
  rw [← dφ, ← dψ, hD, detSign_eq, detSign_eq, Multiset.map_add, Multiset.map_add, Multiset.sum_add,
    Multiset.sum_add, add_left_inj] at hd
  rw [← dφ, ← dψ, hD, add_left_inj]
  obtain h0 | h0 : (M.map (Int.cast (R := ℂ))).count 0 = 0 ∨ (M.map (Int.cast (R := ℂ))).count 0 = 1 := by
    omega
  · rw [h0, Multiset.card_eq_zero] at a2 b2; rw [a2, b2]
  · rw [h0, Multiset.card_eq_one] at a2 b2
    obtain ⟨a, a2⟩ := a2; obtain ⟨b, b2⟩ := b2
    have ha := Multiset.mem_filter.1 (a2 ▸ Multiset.mem_singleton_self a)
    have hb := Multiset.mem_filter.1 (b2 ▸ Multiset.mem_singleton_self b)
    rw [a2, b2] at hd ⊢
    rcases s1 a ha.1 with ⟨ε, rfl⟩ | ⟨k, rfl⟩
    · rcases s2 b hb.1 with ⟨ε', rfl⟩ | ⟨k, rfl⟩
      · cases ε <;> cases ε' <;> simp [realWeilDetParity] at hd ⊢
      · simp at hb
    · simp at ha
end SymmetricPowerDeduction.GlobalParameters₂
end
section
open Complex Filter
namespace SymmetricPowerDeduction.GlobalParameters₂
open Loc AutomorphicData
variable {W : AutomorphicData} {K F : TotallyRealSubfield}

theorem ps_eq (φ : W.Fam K) (v) : realPlaceExponents φ v = (reP φ v).bind ps1 := pset_toRealWeilRep _
theorem eq_of_realParameter_eq {φ ψ : W.Fam K} {v} (h : reP φ v = reP ψ v) : φ (.inr v) = ψ (.inr v) :=
  Multiset.map_injective (fun a b e => by
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e; exact Prod.ext e.1 e.2) h
theorem realParameter_tensorFamily (H : LocalFacts W) (φ ψ : W.Fam K) (v) : reP (tensorFamily₂ φ ψ) v =
    (reP φ v).bind fun a => (reP ψ v).bind fun b => (a.1.realWeilTensorDecomposition b.1).map fun c => (c, a.2 + b.2) := by
  simp only [reP, tensorFamily₂, tenP, Multiset.map_bind, Multiset.bind_map, ← H.real_tensor, Multiset.map_map,
    Function.comp_def]
theorem sum_dim_realParameter (H : LocalFacts W) (φ : W.Fam K) (v) :
    ((reP φ v).map fun a => a.1.dim).sum = parameterDim (φ (.inr v)) := by
  simp only [reP, parameterDim, Multiset.map_map, Function.comp_def, (H.re_dim K v _).1]
theorem realParameter_restrict (H : LocalFacts W) (h : F ≤ K) (φ : W.Fam F) (w : TotallyRealFieldInfinitePlace K) :
    reP (RestrictFamily h φ) w = reP φ (w.comap (incl h)) := by
  have := (H.re_res h (w.comap (incl h)) w rfl).1
  simp only [reP, RestrictFamily, restrictParameter, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  rw [← Multiset.bind_singleton]
  refine Multiset.bind_congr fun a _ => ?_
  have e := congrArg (Multiset.map fun c => (c, a.2)) (this a.1)
  simp only [Multiset.map_map, Function.comp_def, Multiset.map_singleton] at e
  exact e
theorem abs_lt_half_of_mem_realParameter {φ : W.Fam K} {v} (h : Small (φ (.inr v))) : ∀ a ∈ reP φ v, |a.2| < 1 / 2 :=
  fun a ha => by obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha; exact h b hb

theorem ps_tensor (H : LocalFacts W) (φ ψ : W.Fam K) (v) :
    realPlaceExponents (tensorFamily₂ φ ψ) v = (realPlaceExponents φ v).bind fun p => (realPlaceExponents ψ v).map (p + ·) := by
  simp only [ps_eq, realParameter_tensorFamily H, Multiset.bind_assoc, Multiset.bind_map, bind_ps1_tensor, Multiset.map_bind]
  exact Multiset.bind_congr fun a _ => Multiset.bind_bind _ _
theorem detSign_tensorFamily_eq_zero (H : LocalFacts W) (φ ψ : W.Fam K) (v) (h : detSign (reP φ v) = 0)
    (h' : detSign (reP ψ v) = 0) : detSign (reP (tensorFamily₂ φ ψ) v) = 0 := by
  rw [detSign_eq] at h h' ⊢
  simp only [realParameter_tensorFamily H, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def,
    sum_map_det1_tensor, Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right, h', h]
  simp

theorem exists_nodup_int_symmetricWeights {n L : ℕ} {lam : Fin n → ℕ} (h : Spread L lam) :
    ∃ M : Multiset ℤ, M.Nodup ∧ symmetricWeights lam = M.map (↑) := by
  refine ⟨0 ::ₘ (Finset.univ.val.map (fun i => (lam i : ℤ)) +
    Finset.univ.val.map fun i => -(lam i : ℤ)), ?_, by
    simp only [symmetricWeights, Multiset.map_cons, Multiset.map_add, Multiset.map_map, Function.comp_def,
      Int.cast_neg, Int.cast_natCast, Int.cast_zero]⟩
  have hp := h.2.1
  have inj := h.1.injective
  rw [Multiset.nodup_cons, Multiset.nodup_add]
  refine ⟨?_, Finset.univ.nodup.map fun i j e => inj (by simpa using e),
    Finset.univ.nodup.map fun i j e => inj (by simpa using e), ?_⟩
  · simp only [Multiset.mem_add, Multiset.mem_map, not_or, not_exists, not_and]
    exact ⟨fun i _ => by have := hp i; omega, fun i _ => by have := hp i; omega⟩
  · rw [Multiset.disjoint_left]
    simp only [Multiset.mem_map]
    rintro a ⟨i, -, rfl⟩ ⟨j, -, e⟩
    have := hp i; have := hp j; omega

theorem temperedAt_infinite_of_RA (H : Hyp W) {τ : W.Cusp K} (h : IsRegularAlgebraicOddRank τ) (v : TotallyRealFieldInfinitePlace K) : IsTemperedAt τ (.inr v) := by
  intro a ha
  obtain ⟨M, -, e⟩ := h v
  have hm : (W.re v a.1, a.2) ∈ reP (W.par τ) v := Multiset.mem_map_of_mem _ ha
  have := std_of_int (a := (W.re v a.1, a.2)) ((H.af.exp τ _).1 a ha) fun p hp => by
    obtain ⟨n, -, hn⟩ := Multiset.mem_map.1 (e ▸ ps_eq _ v ▸ Multiset.mem_bind.2 ⟨_, hm, hp⟩)
    exact ⟨n, hn.symm⟩
  rcases this with ⟨_, e⟩ | ⟨_, e⟩ <;> exact congrArg Prod.snd e

theorem ifReal (H : Hyp W) : IfReal W where
  ps_add φ ψ v := by simp [ps_eq, reP]
  ps_shift φ x v := by
    simp only [ps_eq, reP, shiftFamily, shift, Multiset.map_map, Multiset.bind_map, Function.comp_def,
      Multiset.map_bind]
    refine Multiset.bind_congr fun a _ => ?_
    rcases W.re v a.1 with c | c
    · simp [ps1]; ring
    · simp only [ps1, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      push_cast; congr 1 <;> [ring; (congr 1; ring)]
  psTensor := ps_tensor H.lf
  card_ps φ v := by
    rw [← sum_dim_realParameter H.lf, ps_eq, Multiset.card_bind]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    rcases a with ⟨c | c, x⟩ <;> simp [ps1, RI.dim]
  ps_stable ρ v := by
    conv_rhs => rw [ps_eq, reP, ← (H.af.exp ρ (.inr v)).2]
    simp only [ps_eq, reP, Multiset.map_map, Multiset.bind_map, Function.comp_def, Multiset.map_bind]
    refine Multiset.bind_congr fun a _ => ?_
    rcases W.re v a.1 with c | c
    · simp [ps1]; ring
    · simp only [ps1, Multiset.insert_eq_cons, Multiset.map_add, Multiset.map_singleton,
        ← Multiset.singleton_add]
      rw [add_comm]; congr 2 <;> simp [map_ofNat] <;> ring
  inG {K n lam v₀} hp hv hs τ hτ := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := H.l11 K n lam v₀ hp hv hs τ hτ
    have e : ∀ v, realPlaceExponents (W.par τ) v = symmetricWeights (lam v) := fun v => by
      rw [ps_eq, h5, Multiset.cons_bind, Multiset.bind_map, symmetricWeights, ← Multiset.singleton_add,
        ← Multiset.bind_singleton, ← Multiset.bind_singleton, ← Multiset.bind_add]
      congr 1
      · simp [ps1]
      · refine Multiset.bind_congr fun i _ => ?_
        have h0 := (hs v).2.1 i
        have : 2 * (lam v i - 1) + 2 = 2 * lam v i := by omega
        simp [ps1, this]
    exact ⟨⟨h1, fun v => e v ▸ exists_nodup_int_symmetricWeights (hs v), h2, h3, v₀, hv, h4⟩, e⟩
  temp {K m τ} hm h v := by
    rcases v with v | v
    · exact (H.gf.auxiliaryCompatibilityDatum τ (h.1 ▸ hm) h.2.1 h.2.2.1).2.1 v
    · exact temperedAt_infinite_of_RA H h.2.1 v
end SymmetricPowerDeduction.GlobalParameters₂
end
section
namespace SymmetricPowerDeduction.Ex
open Loc
noncomputable def realLoc : Loc :=
  { Irr := RI, dim := RI.dim, one := .inl (false, 0), dual := RI.dual, ten := RI.realWeilTensorDecomposition, cu := id,
    len := fun _ => 1, unr := fun _ => False, ev := fun _ => 1, q := 1, Linv := RI.RealWeilLFactorInv,
    eps := fun _ _ => 1 }

theorem D_pos (k : ℕ+) (t : ℝ) : RI.D k t = {.inr (k, t)} := by simp [RI.D]; rfl
theorem D_zero (t : ℝ) : RI.D 0 t = {.inl (false, t), .inl (true, t)} := by simp [RI.D]
theorem realWeilD_tensor_character (k : ℕ) (t : ℝ) (e u) : (RI.D k t).bind (RI.realWeilTensorDecomposition · (.inl (e, u))) = RI.D k (t + u) := by
  unfold RI.D; split_ifs
  · simp [RI.realWeilTensorDecomposition]
  · cases e <;> simp [RI.realWeilTensorDecomposition]
    exact Multiset.pair_comm _ _
theorem realWeilD_tensor_twoDim (k : ℕ) (t : ℝ) (l : ℕ+) (u) : (RI.D k t).bind (RI.realWeilTensorDecomposition · (.inr (l, u)))
    = RI.D (k + l) (t + u) + RI.D ((k : ℤ) - (l : ℕ)).natAbs (t + u) := by
  rcases k with _ | k
  · simp [D_zero, RI.realWeilTensorDecomposition, D_pos]
  · simp [RI.D, RI.realWeilTensorDecomposition]
theorem tensor_comm₂ (a b : RI) : a.realWeilTensorDecomposition b = b.realWeilTensorDecomposition a := by
  rcases a with ⟨e, t⟩ | ⟨k, t⟩ <;> rcases b with ⟨e', t'⟩ | ⟨k', t'⟩ <;>
    simp [RI.realWeilTensorDecomposition, add_comm, Bool.xor_comm]
  congr 1; omega
theorem four (f : ℕ → Multiset RI) (a b c : ℕ) :
    f (a + b + c) + f (((a + b : ℕ) : ℤ) - c).natAbs + (f (((a : ℤ) - b).natAbs + c)
      + f (((((a : ℤ) - b).natAbs : ℕ) : ℤ) - c).natAbs)
    = f (a + b + c) + (f ((a : ℤ) + b - c).natAbs + f ((a : ℤ) - b + c).natAbs
      + f (-(a : ℤ) + b + c).natAbs) := by
  rw [add_assoc, add_assoc (f _) (f _) (f _)]
  congr 2
  rcases le_total a b with h | h
  · rw [add_comm]; congr 2 <;> omega
  · congr 2 <;> omega
theorem ll (a b) : RI.realWeilTensorDecomposition (.inl a) (.inl b) = {.inl (xor a.1 b.1, a.2 + b.2)} := rfl
theorem lr (a b) : RI.realWeilTensorDecomposition (.inl a) (.inr b) = {.inr (b.1, a.2 + b.2)} := rfl
theorem rl (a b) : RI.realWeilTensorDecomposition (.inr a) (.inl b) = {.inr (a.1, a.2 + b.2)} := rfl
theorem rr (a b) : RI.realWeilTensorDecomposition (.inr a) (.inr b) = RI.D (a.1 + b.1) (a.2 + b.2)
    + RI.D (((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs (a.2 + b.2) := rfl
theorem tensor_assoc₂ (a b c : RI) : (a.realWeilTensorDecomposition b).bind (RI.realWeilTensorDecomposition · c) = (b.realWeilTensorDecomposition c).bind (RI.realWeilTensorDecomposition · a) := by
  rcases a with ⟨e, t⟩ | ⟨k, t⟩ <;> rcases b with ⟨e', t'⟩ | ⟨k', t'⟩ <;>
    rcases c with ⟨e'', t''⟩ | ⟨k'', t''⟩ <;>
    simp only [ll, lr, rl, rr, Multiset.singleton_bind, Multiset.add_bind, realWeilD_tensor_character, realWeilD_tensor_twoDim,
      show t' + t'' + t = t + t' + t'' by ring]
  · cases e <;> cases e' <;> cases e'' <;> rfl
  · congr 2 <;> omega
  · congr 2 <;> omega
  · have a := four (RI.D · (t + t' + t'')) k k' k''
    have b := four (RI.D · (t + t' + t'')) k' k'' k
    rw [a, b, ← add_rotate (RI.D (Int.natAbs _) _)]
    congr 2
    · omega
    · congr 2 <;> omega
    · congr 2; omega
theorem mem_D {k t c} (h : c ∈ RI.D k t) : (k = 0 ∧ ∃ e, c = .inl (e, t)) ∨
    ∃ l : ℕ+, (l : ℕ) = k ∧ c = .inr (l, t) := by
  unfold RI.D at h; split_ifs at h with hk
  · exact .inr ⟨_, rfl, by simpa using h⟩
  · exact .inl ⟨by omega, by simp at h; rcases h with h | h <;> exact ⟨_, h⟩⟩
theorem D_mem {k : ℕ} {l : ℕ+} (h : k = l) (t) : Sum.inr (l, t) ∈ RI.D k t := by simp [h, D_pos]
theorem frob (a b c : RI) (h : c ∈ a.realWeilTensorDecomposition b) : b ∈ a.dual.realWeilTensorDecomposition c := by
  rcases a with ⟨e, t⟩ | ⟨k, t⟩ <;> rcases b with ⟨e', t'⟩ | ⟨k', t'⟩ <;>
    simp only [ll, lr, rl, rr, Multiset.mem_singleton, Multiset.mem_add] at h
  · subst h; cases e <;> cases e' <;> simp [RI.dual, ll]
  · subst h; simp [RI.dual, lr]
  · subst h; cases e' <;> simp [RI.dual, rr, D_zero]
  · rcases h with h | h <;> rcases mem_D h with ⟨h0, e, rfl⟩ | ⟨l, hl, rfl⟩
    · have := k.pos; omega
    · simp only [RI.dual, Sum.map_inr, rr, neg_add_cancel_left, Multiset.mem_add]
      exact .inr (D_mem (by omega) _)
    · have : k = k' := PNat.eq (by omega)
      simp [RI.dual, rl, this]
    · simp only [RI.dual, Sum.map_inr, rr, neg_add_cancel_left, Multiset.mem_add]
      rcases le_total (k : ℕ) k' with h | h
      exacts [.inl (D_mem (by omega) _), .inr (D_mem (by omega) _)]
theorem D_dual (k t) : (RI.D k t).map RI.dual = RI.D k (-t) := by
  unfold RI.D; split_ifs <;> simp [RI.dual]
theorem D_dim (k t) : ((RI.D k t).map RI.dim).sum = 2 := by
  unfold RI.D; split_ifs <;> simp [RI.dim]
theorem sup_id (φ : realLoc.Par) : sup φ = φ := by
  simp only [sup, realLoc, Multiset.range_succ, Multiset.range_zero]
  simp; exact (Multiset.bind_singleton φ id).trans (Multiset.map_id φ)

theorem laws : realLoc.Laws where
  tensorComm₂ φ ψ := by
    rw [tenP, tenP, Multiset.bind_bind]
    simp only [realLoc, tensor_comm₂, add_comm]
  tensorAssoc₂ φ ψ χ := by
    simp only [tenP, Multiset.bind_assoc, Multiset.bind_map]
    refine Multiset.bind_congr fun a _ => Multiset.bind_congr fun b _ => ?_
    rw [Multiset.bind_bind]
    refine Multiset.bind_congr fun c _ => ?_
    have := congrArg (Multiset.map fun x => (x, a.2 + b.2 + c.2)) (tensor_assoc₂ a.1 b.1 c.1)
    simp only [Multiset.map_bind, tensor_comm₂ _ a.1] at this
    simpa only [realLoc, add_assoc, tensor_comm₂ _ a.1] using this
  oneTensor := by rintro (a | a) <;> simp [realLoc, ll, lr] <;> rfl
  dimTensor := by rintro (a | a) (b | b) <;> simp [realLoc, ll, lr, rl, rr, D_dim] <;> rfl
  dim_one := rfl
  dual_one := by simp [realLoc, RI.dual]
  dual_dual := by rintro (a | a) <;> simp [realLoc, RI.dual]
  dim_dual := by rintro (a | a) <;> rfl
  dual_tensor₂ := by
    rintro (a | a) (b | b) <;> simp [realLoc, ll, lr, rl, rr, D_dual] <;>
      simp [RI.dual, ll, lr, rl, rr, add_comm]
  frob := frob
  len_pos _ := le_rfl
  len_le := by rintro (a | a) <;> simp [realLoc, RI.dim]
  length_cuspidalPart _ := rfl
  cuspidalPart_eq_self _ _ := rfl
  supTensor φ ψ := by simp only [sup_id]
  sup_dual φ := by simp only [sup_id]
  L_diff := by
    rintro (a | a)
    · refine ⟨Complex.differentiable_Gammaℝ_inv.comp (by fun_prop), 1 - a.2 * Complex.I, ?_⟩
      refine inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_); simp; positivity
    · refine ⟨?_, 1 - a.2 * Complex.I, inv_ne_zero ?_⟩
      · have : Differentiable ℂ fun s : ℂ => (Complex.Gammaℂ s)⁻¹ := by
          simp only [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
          exact Complex.differentiable_Gammaℝ_inv.mul
            (Complex.differentiable_Gammaℝ_inv.comp (by fun_prop))
        exact this.comp (by fun_prop)
      · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
        refine mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
          (Complex.Gammaℝ_ne_zero_of_re_pos ?_) <;> simp <;> positivity
  eps_diff _ := ⟨differentiable_const _, fun _ => one_ne_zero⟩
  gam φ s := by simp only [sup_id]
  unr_dim _ h := h.elim
  unramifiedTensor₂ _ _ h := h.elim
  unr_dual _ h := h.elim
end SymmetricPowerDeduction.Ex
end
section
open Complex Filter
namespace SymmetricPowerDeduction.GlobalParameters₂
open Loc AutomorphicData
variable {W : AutomorphicData} {K F E : TotallyRealSubfield}

theorem cont_res {ι} (h : F ≤ K) {r : MatrixGaloisRep ι F} (hr : r.IsContinuousRep) : (r.res h).IsContinuousRep :=
  Continuous.comp (g := r.ρ) (f := Subgroup.inclusion (GG_antitone h)) hr
    (Continuous.subtype_mk continuous_subtype_val _)

theorem residueCard_pos₈ (v : TotallyRealFieldFinitePlace K) : 0 < qv v :=
  Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem sat_res (H : LocalFacts W) (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) (he : placeRamificationIdx h w = 1)
    {φ : (W.loc F (.inl (finitePlaceBelow h w))).Par} (hφ : Unr φ) :
    Unr (restrictParameter h (.inl (finitePlaceBelow h w)) (.inl w) φ) ∧
    sat (restrictParameter h (.inl (finitePlaceBelow h w)) (.inl w) φ) = (sat φ).map (· ^ placeResidueDeg h w) := by
  constructor
  · refine unr_bind.2 fun a ha x hx => ?_
    obtain ⟨c, e, hc, -⟩ := H.res_unr h _ w rfl a.1 (hφ a ha)
    rw [e, Multiset.map_singleton, Multiset.mem_singleton] at hx; rw [hx]; exact hc
  simp only [sat, restrictParameter, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  rw [← Multiset.bind_singleton]
  refine Multiset.bind_congr fun a ha => ?_
  obtain ⟨c, e, -, hc⟩ := H.res_unr h _ w rfl a.1 (hφ a ha)
  rw [e, Multiset.map_singleton, hc, H.q_eq, H.q_eq, (H.ind_unr h _ w rfl he).1, mul_pow]
  push_cast
  rw [← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

structure Comp {ι : PrimeWithPadicComplexIso} (r : MatrixGaloisRep ι F) (Φ : W.Fam F) : Prop where
  cont : r.IsContinuousRep
  ht : W.IsHT r
  wd : ∀ v, ¬ Dv v ι.l → W.WD r v = Φ (.inl v)
  wt : ∀ v, (W.HT r v).map (↑) = realPlaceExponents Φ v
  small : ∀ v, Small (Φ (.inr v))
  det : ∀ v, detSign (reP Φ v) = 0
  cc : ∀ᶠ v : TotallyRealFieldFinitePlace F in cofinite, Unr (Φ (.inl v)) ∧ (sat (Φ (.inl v))).prod = 1

theorem Comp.res (H : Hyp W) {ι} {r : MatrixGaloisRep ι F} {Φ : W.Fam F} (c : Comp r Φ) (h : F ≤ E) :
    Comp (r.res h) (RestrictFamily h Φ) where
  cont := cont_res h c.cont
  ht := ((H.gf.wd_res h r c.cont).2 c.ht).1
  wd w hw := by
    rw [(H.gf.wd_res h r c.cont).1 w hw, c.wd _ (mt (dividesPrime_belowF h w _).1 hw)]; rfl
  wt w := by rw [((H.gf.wd_res h r c.cont).2 c.ht).2, c.wt, realPlaceExponents, realPlaceExponents, realParameter_restrict H.lf]
  small w x hx := by
    obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.1 hx
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hx
    exact c.small _ a ha
  det w := by rw [realParameter_restrict H.lf, c.det]
  cc := by
    filter_upwards [(tendsto_belowF h).eventually c.cc, H.ff.unram h] with w h1 h2
    obtain ⟨a, b⟩ := sat_res H.lf h w h2 h1.1
    refine ⟨a, ?_⟩
    have : sat (RestrictFamily h Φ (.inl w)) = _ := b
    rw [this, Multiset.prod_map_pow, Multiset.map_id', h1.2, one_pow]

theorem comp_gal (H : Hyp W) (ι) {τ : W.Cusp F} (h1 : Odd (W.rank τ)) (h2 : IsRegularAlgebraicOddRank τ) (h3 : SD τ)
    (h4 : HasTrivialCentralCharacter τ) : Comp (W.gal ι τ) (W.par τ) := by
  obtain ⟨-, a, -, b, c, d⟩ := (H.gf.auxiliaryCompatibilityDatum τ h1 h2 h3).2.2 ι
  exact ⟨a, b, d, c, fun v => (H.af.exp τ _).1, H.af.cc τ h4, (H.af.par_unr τ).and h4⟩

theorem eventually_not_liesOverRationalPrime (ι : PrimeWithPadicComplexIso) : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, ¬ Dv v ι.l := by
  simpa [eventually_cofinite] using finite_liesOverRationalPrime K ι.l ι.pr.out.ne_zero

theorem Comp.exact1 (H : Hyp W) {ι} {r : MatrixGaloisRep ι F} {Φ : W.Fam F} (c : Comp r Φ) {ρ : W.Cusp F}
    (h1 : Odd (W.rank ρ)) (h2 : IsRegularAlgebraicOddRank ρ) (h3 : SD ρ) (i : (W.gal ι ρ).Iso r) :
    (∀ v, ¬ Dv v ι.l → W.par ρ (.inl v) = Φ (.inl v)) ∧ ∀ v, W.par ρ (.inr v) = Φ (.inr v) := by
  obtain ⟨-, a, -, b, c', d⟩ := (H.gf.auxiliaryCompatibilityDatum ρ h1 h2 h3).2.2 ι
  obtain ⟨e1, e2⟩ := H.gf.wd_iso _ _ a c.cont i
  have hf : ∀ v, ¬ Dv v ι.l → W.par ρ (.inl v) = Φ (.inl v) := fun v hv => by
    rw [← d v hv, e1 v hv, c.wd v hv]
  refine ⟨hf, fun v => ?_⟩
  have cc : HasTrivialCentralCharacter ρ := by
    filter_upwards [c.cc, eventually_not_liesOverRationalPrime ι] with v h h'
    rw [hf v h', h.2]
  obtain ⟨M, hM, e⟩ := h2 v
  refine eq_of_realParameter_eq (real_exact M hM (abs_lt_half_of_mem_realParameter (H.af.exp ρ _).1) (abs_lt_half_of_mem_realParameter (c.small v))
    (ps_eq _ v ▸ e) ?_ ((H.af.cc ρ cc v).trans (c.det v).symm))
  rw [← ps_eq, ← c.wt, ← (e2 b).2, c', e]

theorem isobaricParameter_singleton (ρ : W.Cusp K) : isobaricParameter ({(ρ, 0)} : W.IsobaricSumRealShifts K) = W.par ρ := by
  funext v; simp [isobaricParameter]
theorem strong_multiplicity_one₃ (H : Hyp W) {ρ ρ' : W.Cusp K}
    (h : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, W.par ρ (.inl v) = W.par ρ' (.inl v)) : ρ = ρ' := by
  have := H.af.smo {(ρ, 0)} {(ρ', 0)} (by simpa [isobaricParameter_singleton] using h)
  simpa using this

theorem exact2 (H : Hyp W) {ι ι' : PrimeWithPadicComplexIso} (h3 : ι.l = 3) (h5 : ι'.l = 5) {r : MatrixGaloisRep ι F}
    {r' : MatrixGaloisRep ι' F} {Φ : W.Fam F} (c : Comp r Φ) (c' : Comp r' Φ) (a : Aut (W := W) r)
    (a' : Aut (W := W) r') : ∃ ρ : W.Cusp F, W.par ρ = Φ := by
  obtain ⟨ρ, a1, a2, a3, a4⟩ := a
  obtain ⟨ρ', b1, b2, b3, b4⟩ := a'
  obtain ⟨e1, e2⟩ := c.exact1 H a1 a2 a3 a4
  obtain ⟨f1, -⟩ := c'.exact1 H b1 b2 b3 b4
  obtain rfl : ρ = ρ' := strong_multiplicity_one₃ H (by
    filter_upwards [eventually_not_liesOverRationalPrime ι, eventually_not_liesOverRationalPrime ι'] with v h h'
    rw [e1 v h, f1 v h'])
  refine ⟨ρ, funext fun v => ?_⟩
  rcases v with v | v
  · by_cases h : Dv v ι.l
    · exact f1 v fun h' => not_liesOverRationalPrime_three_and_five v ⟨h3 ▸ h, h5 ▸ h'⟩
    · exact e1 v h
  · exact e2 v

theorem galoisRep_irreducible_of_odd (H : Hyp W) {m} {τ : W.Cusp F} (hm : Odd m) (h : InRegularSelfDualClass m τ) (ι : PrimeWithPadicComplexIso)
    (hι : ι.l ≠ 2) : (W.gal ι τ).Irred := by
  obtain ⟨h1, h2, h3, h4, u, hu, a, e, ha⟩ := h
  have c := comp_gal H ι (h1 ▸ hm) h2 h3 h4
  have : ¬ Dv u ι.l := fun h => not_liesOverRationalPrime_and_of_coprime u
    ((Nat.coprime_primes Nat.prime_two ι.pr.out).2 (Ne.symm hι)) ⟨hu, h⟩
  exact H.gf.wd_irr _ u a 0 c.cont this ((c.wd u this).trans e) ha

theorem cuspidalBaseChangeExists_of_hyp (H : Hyp W) : CuspidalBaseChangeExists₂ W := by
  intro F K h m τ hp hm hG
  obtain ⟨h1, h2, h3, h4, -⟩ := id hG
  obtain ⟨τ', a1, a2, a3, a4⟩ := H.B h τ {2} (h1 ▸ hp) (h1 ▸ hm) h2 h3
    fun ι hι => galoisRep_irreducible_of_odd H hm hG ι (by simpa using hι)
  obtain ⟨ι, e⟩ := exists_padicComplexIso 3 (by norm_num)
  obtain ⟨ι', e'⟩ := exists_padicComplexIso 5 (by norm_num)
  have ho : Odd (W.rank τ') := by rw [a1, h1]; exact hm
  exact exact2 H e e' ((comp_gal H ι (h1 ▸ hm) h2 h3 h4).res H h)
    ((comp_gal H ι' (h1 ▸ hm) h2 h3 h4).res H h)
    ⟨τ', ho, a2, a3, a4 ι (by simp [e])⟩ ⟨τ', ho, a2, a3, a4 ι' (by simp [e'])⟩
end SymmetricPowerDeduction.GlobalParameters₂
end
section
open Filter
namespace SymmetricPowerDeduction.GlobalParameters₂
open Loc AutomorphicData
variable {W : AutomorphicData} {K F E : TotallyRealSubfield}

section
open Classical
noncomputable def ip {α} (S S' : Multiset α) : ℕ := (S.map fun p => S'.count p).sum
theorem multisetInner_eq_sum_count {α} (S S' : Multiset α) (T : Finset α) (h : S.toFinset ⊆ T) :
    ip S S' = ∑ x ∈ T, S.count x * S'.count x := by
  rw [ip, Finset.sum_multiset_map_count]
  exact Finset.sum_subset h fun x _ hx => by
    rw [Multiset.count_eq_zero.2 (by simpa using hx), zero_smul]
theorem exists_eq_add_singleton_of_multisetInner {α} (P N : Multiset α) (h : ip P P + ip N N = ip P N + ip N P + 1) :
    ∃ x, P = N + {x} ∨ N = P + {x} := by
  set T := P.toFinset ∪ N.toFinset
  simp only [multisetInner_eq_sum_count P _ T Finset.subset_union_left, multisetInner_eq_sum_count N _ T Finset.subset_union_right] at h
  have h1 : ∑ x ∈ T, ((P.count x : ℤ) - N.count x) ^ 2 = 1 := by
    have := congrArg (Nat.cast (R := ℤ)) h
    push_cast at this
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]
    simp only [sq]
    simp only [mul_comm (N.count _ : ℤ) (P.count _ : ℤ)] at this
    linarith
  obtain ⟨x, hx, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
  rw [← Finset.add_sum_erase _ _ hx] at h1
  have p1 : 0 ≤ ∑ y ∈ T.erase x, ((P.count y : ℤ) - N.count y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p2 : 0 < ((P.count x : ℤ) - N.count x) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
  have p3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
    (show ∑ y ∈ T.erase x, ((P.count y : ℤ) - N.count y) ^ 2 = 0 by omega)
  have p4 : ∀ y, y ≠ x → P.count y = N.count y := fun y hy => by
    by_cases hT : y ∈ T
    · have := pow_eq_zero_iff two_ne_zero |>.1 (p3 y (Finset.mem_erase.2 ⟨hy, hT⟩)); omega
    · simp only [T, Finset.mem_union, Multiset.mem_toFinset, not_or] at hT
      rw [Multiset.count_eq_zero.2 hT.1, Multiset.count_eq_zero.2 hT.2]
  have p5 := sq_eq_one_iff.1 (show ((P.count x : ℤ) - N.count x) ^ 2 = 1 by omega)
  refine ⟨x, p5.imp (fun e => ?_) fun e => ?_⟩ <;> ext y <;> by_cases hy : y = x
  · subst hy; simp; omega
  · simp [hy, p4 y hy]
  · subst hy; simp; omega
  · simp [hy, p4 y hy]
end

theorem tensorFamily_add (φ ψ χ : W.Fam K) : tensorFamily₂ φ (ψ + χ) = tensorFamily₂ φ ψ + tensorFamily₂ φ χ := by
  funext v; simp [tensorFamily₂]
theorem add_tensorFamily (φ ψ χ : W.Fam K) : tensorFamily₂ (φ + ψ) χ = tensorFamily₂ φ χ + tensorFamily₂ ψ χ := by
  funext v; simp [tensorFamily₂]
theorem dualFamily_add_eq_add (φ ψ : W.Fam K) : dualFamily₂ (φ + ψ) = dualFamily₂ φ + dualFamily₂ ψ := by
  funext v; simp [dualFamily₂]
theorem tensorFamily_sum_nsmul {I} (φ : W.Fam K) (s : Finset I) (n : I → ℕ) (X : I → W.Fam K) :
    tensorFamily₂ φ (∑ i ∈ s, n i • X i) = ∑ i ∈ s, n i • tensorFamily₂ φ (X i) := by
  funext v; simp [tensorFamily₂, Finset.sum_apply, tensorParameter_sum, tensorParameter_nsmul]
theorem isobaricParameter_add (S S' : W.IsobaricSumRealShifts K) : isobaricParameter (S + S') = isobaricParameter S + isobaricParameter S' := by
  funext v; simp [isobaricParameter]
theorem isobaricParameter_zero : isobaricParameter (0 : W.IsobaricSumRealShifts K) = 0 := by funext v; simp [isobaricParameter]
theorem isobaricParameter_sum_nsmul {I} (s : Finset I) (n : I → ℕ) (X : I → W.IsobaricSumRealShifts K) :
    isobaricParameter (∑ i ∈ s, n i • X i) = ∑ i ∈ s, n i • isobaricParameter (X i) :=
  let f : W.IsobaricSumRealShifts K →+ W.Fam K := ⟨⟨isobaricParameter, isobaricParameter_zero⟩, isobaricParameter_add⟩
  (map_sum f _ s).trans (Finset.sum_congr rfl fun i _ => map_nsmul f _ _)
theorem unitary_sum {I} (s : Finset I) (n : I → ℕ) (X : I → W.IsobaricSumRealShifts K) (h : ∀ i, Unitary (X i)) :
    Unitary (∑ i ∈ s, n i • X i) := fun p hp => by
  obtain ⟨i, -, hp⟩ := Multiset.mem_sum.1 hp
  exact h i p (Multiset.mem_of_mem_nsmul hp)
theorem ord_sum (hO : IfOrd W) {I} (s : Finset I) (n d : I → ℕ) (X : I → W.Fam K)
    (h : ∀ i, Ord (X i) (d i)) : Ord (∑ i ∈ s, n i • X i) (∑ i ∈ s, n i * d i) := by
  classical
  have : ∀ i (m : ℕ), Ord (m • X i) (m * d i) := fun i m => by
    induction m with
    | zero => simpa using hO.zero K
    | succ m ih => rw [succ_nsmul, add_mul, one_mul]; exact hO.add ih (h i)
  induction s using Finset.induction_on with
  | empty => simpa using hO.zero K
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact hO.add (this _ _) ih

theorem order_tensor_dual_isobaricParameter (hO : IfOrd W) (S S' : W.IsobaricSumRealShifts K) (h : Unitary S) (h' : Unitary S') :
    Ord (tensorFamily₂ (isobaricParameter S) (dualFamily₂ (isobaricParameter S'))) (ip S S') := by
  induction S using Multiset.induction_on with
  | empty =>
    convert hO.zero K using 1
    · funext v; simp [tensorFamily₂, isobaricParameter]
    · simp [ip]
  | cons p S ih =>
    obtain ⟨ρ, x⟩ := p
    obtain rfl : x = 0 := h _ (Multiset.mem_cons_self _ _)
    rw [ip, Multiset.map_cons, Multiset.sum_cons, ← Multiset.singleton_add, isobaricParameter_add, add_tensorFamily,
      isobaricParameter_singleton]
    refine hO.add ?_ (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))
    clear ih h
    induction S' using Multiset.induction_on with
    | empty =>
      convert hO.zero K using 1
      · funext v; simp [tensorFamily₂, isobaricParameter, dualFamily₂]
      · simp
    | cons p S' ih =>
      obtain ⟨ρ', x⟩ := p
      obtain rfl : x = 0 := h' _ (Multiset.mem_cons_self _ _)
      rw [@Multiset.count_cons _ fun a b => Classical.propDecidable (a = b), add_comm, ← Multiset.singleton_add, isobaricParameter_add, dualFamily_add_eq_add, tensorFamily_add,
        isobaricParameter_singleton]
      refine hO.add ?_ (ih fun q hq => h' q (Multiset.mem_cons_of_mem hq))
      convert hO.rs ρ ρ' using 2
      simp

theorem cancel (hO : IfOrd W) (Φ B : W.Fam K) (P N : W.IsobaricSumRealShifts K) (hP : Unitary P) (hN : Unitary N)
    (e : isobaricParameter P = Φ + isobaricParameter N) (h0 : Φ ≠ 0) (b : ℕ) (hB : Ord B b)
    (hB' : Ord (tensorFamily₂ Φ (dualFamily₂ Φ) + B) (b + 1)) : ∃ ρ : W.Cusp K, W.par ρ = Φ := by
  have o1 := hO.add (hO.add (order_tensor_dual_isobaricParameter hO P P hP hP) (order_tensor_dual_isobaricParameter hO N N hN hN)) hB
  have o2 := hO.add (hO.add (order_tensor_dual_isobaricParameter hO P N hP hN) (order_tensor_dual_isobaricParameter hO N P hN hP)) hB'
  have : tensorFamily₂ (isobaricParameter P) (dualFamily₂ (isobaricParameter P)) + tensorFamily₂ (isobaricParameter N) (dualFamily₂ (isobaricParameter N)) + B =
      tensorFamily₂ (isobaricParameter P) (dualFamily₂ (isobaricParameter N)) + tensorFamily₂ (isobaricParameter N) (dualFamily₂ (isobaricParameter P)) + (tensorFamily₂ Φ (dualFamily₂ Φ) + B) := by
    simp only [e, dualFamily_add_eq_add, tensorFamily_add, add_tensorFamily]; abel
  have := hO.uniq (this ▸ o1) o2
  obtain ⟨⟨ρ, x⟩, h | h⟩ := exists_eq_add_singleton_of_multisetInner P N (by omega)
  · obtain rfl : x = 0 := hP (ρ, x) (by simp [h])
    rw [h, isobaricParameter_add, isobaricParameter_singleton, add_comm] at e
    exact ⟨ρ, add_right_cancel e⟩
  · refine absurd (funext fun v => ?_) h0
    have := congrArg Multiset.card (congrFun e v)
    rw [h, isobaricParameter_add] at this
    simp only [Pi.add_apply, Multiset.card_add] at this
    exact Multiset.card_eq_zero.1 (by omega)
end SymmetricPowerDeduction.GlobalParameters₂
end
