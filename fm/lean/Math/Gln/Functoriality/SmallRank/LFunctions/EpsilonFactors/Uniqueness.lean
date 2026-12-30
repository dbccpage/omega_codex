import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.Padding
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.RamanujanSelberg
open Filter Topology
namespace WeilDeligneTheory.E
open SymmetricPowerDeduction Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}
structure EulerFactorInduction (W : AutomorphicData) : Prop where
  q_eq : ∀ K (v : TotallyRealFieldFinitePlace K), (W.loc K (.inl v)).q = qv v
  ind_unr : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, finitePlaceBelow h w = v → placeRamificationIdx h w = 1 →
    qv w = qv v ^ placeResidueDeg h w ∧ 1 ≤ placeResidueDeg h w ∧ ∀ a, (W.loc K (.inl w)).unr a →
    (∀ c ∈ W.ind h (.inl v) (.inl w) a, (W.loc F (.inl v)).unr c) ∧ ∀ k : ℕ,
      DirichletSeriesPositivity.trPow ((W.ind h (.inl v) (.inl w) a).map (W.loc F (.inl v)).ev) k
        = if placeResidueDeg h w ∣ k then placeResidueDeg h w * (W.loc K (.inl w)).ev a ^ (k / placeResidueDeg h w) else 0
  ind_L : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) v w, below h w = v → ∀ (φ : (W.loc K w).Par) s,
    ParameterLFactorInv (induceParameter h v w φ) s = ParameterLFactorInv φ s
theorem trPow_satake_induction (H : EulerFactorInduction W) (h : F ≤ K) {v w} (e : finitePlaceBelow h w = v) (e1 : placeRamificationIdx h w = 1)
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

theorem eulerProduct_induction (H : EulerFactorInduction W) (h : F ≤ K) {φ : W.Fam K} {S s z}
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
      rw [c1, hi1, show (i x).1 = x.1 from rfl, trPow_satake_induction H h rfl (g _ x.1.2).1 φ (g _ x.1.2).2,
        if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (hf _),
        (H.ind_unr h _ x.1.1 rfl (g _ x.1.2).1).1]
      push_cast
      rw [← Complex.natCast_cpow_natCast_mul]
      have : (x.2 : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero x.2
      rw [show (placeResidueDeg h x.1.1 : ℂ) * -((x.2 + 1) * s) = -(placeResidueDeg h x.1.1 * (x.2 + 1) * s) by ring]
      field_simp
    · intro x hx
      simp only [t]
      rw [trPow_satake_induction H h rfl (g _ x.1.2).1 φ (g _ x.1.2).2, if_neg]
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

theorem isLam_induction (H : EulerFactorInduction W) (h : F ≤ K) {φ : W.Fam K} {P f}
    (u : ∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl w))) (a : IsLam φ P f) : IsLam (InduceFamily h φ) P f := by
  filter_upwards [good_pre main_FieldFacts h u, (tendsto_pre h).eventually a] with S g ⟨x, hx⟩
  refine ⟨x, fun s hs => ?_⟩
  obtain ⟨z, a, b⟩ := hx s hs
  refine ⟨z, eulerProduct_induction H h g a, ?_⟩
  rw [← b, ← prod_pre]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [InduceFamily, parameterLFactorInv_sum₂]
  exact Finset.prod_congr rfl fun w hw => H.ind_L h v w (mem_above'.1 hw) _ s
theorem lam_uniq {φ : W.Fam K} {P Q f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q) (h0 : P ≠ 0) (a : IsLam φ P f) (b : IsLam φ Q g) (s) :
    f s * Q s = g s * P s := by
  obtain ⟨S, ⟨x, hx⟩, y, hy⟩ := (a.and b).exists
  refine ext_half (hf.mul hQ) (hg.mul hP) (max x y) ((holdsCodiscretely_ne_zero_of_differentiable hP (ne_ex h0)).mono fun s h1 hs => ?_) s
  obtain ⟨z, a, b⟩ := hx s (lt_of_le_of_lt (le_max_left _ _) hs)
  obtain ⟨z', a', b'⟩ := hy s (lt_of_le_of_lt (le_max_right _ _) hs)
  obtain rfl := a.uniq a'
  refine mul_right_cancel₀ (b := ∏ v ∈ S, ParameterLFactorInv (φ v) s) (fun e => mul_ne_zero h1 a.ne (by rw [← b, e, mul_zero])) ?_
  simp only [Pi.mul_apply]
  linear_combination Q s * b - P s * b'
theorem eps_uniq {φ : W.Fam F} {f g e P Q : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q) (P0 : P ≠ 0) (Q0 : Q ≠ 0) (a : IsLam φ P f)
    (b : IsLam (dualFamily₂ φ) Q g) (c : ∀ s, f s * Q (1 - s) = e s * P s * g (1 - s)) (m : HasMeromorphicFunctionalEq φ) :
    ∃ e' s, IsEps φ e' ∧ e' s = e s := by
  obtain ⟨f', g', e', P', Q', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := m
  obtain ⟨s, ⟨h1, h2⟩, h3, h4⟩ := (((holdsCodiscretely_ne_zero_of_differentiable hP (ne_ex P0)).and (holdsCodiscretely_ne_zero_of_differentiable a3 (ne_ex a5))).and
    ((holdsCodiscretely_one_sub_ne_zero hg (holdsCodiscretely_ne_zero_of_differentiable hg (lam_ne hQ Q0 b))).and (holdsCodiscretely_one_sub_ne_zero a4 (holdsCodiscretely_ne_zero_of_differentiable a4 (ne_ex a6))))).ex
  refine ⟨e', s, a9, mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)) ?_⟩
  have k1 := lam_uniq hf a1 hP a3 P0 a a7 s
  have k2 := lam_uniq hg a2 hQ a4 Q0 b a8 (1 - s)
  linear_combination (e' s * P s * P' s) * k2 - (P s * Q (1 - s)) * a10 s + (P' s * Q' (1 - s)) * c s -
    (Q (1 - s) * Q' (1 - s)) * k1
end WeilDeligneTheory.E
