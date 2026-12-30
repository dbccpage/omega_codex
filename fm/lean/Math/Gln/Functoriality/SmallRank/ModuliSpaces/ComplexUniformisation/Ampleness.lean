import Mathlib
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ExtensionOfPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Smooth.NormalLocalization
section
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness

section
variable {R : Type} [CommRing R] [Algebra ℂ R] [IsNoetherianRing R]

def CommonZeros (C : Set R) : Set (R →ₐ[ℂ] ℂ) := {σ | ∀ g ∈ C, σ g = 0}

theorem stab (C : ℕ → Set R) (h : ∀ e, CommonZeros (C (e + 1)) ⊆ CommonZeros (C e)) : ∃ e₀, ∀ e ≥ e₀, CommonZeros (C e) = CommonZeros (C e₀) := by
  have hanti : Antitone fun e => CommonZeros (C e) := antitone_nat_of_succ_le h
  let J : ℕ →o Ideal R :=
    { toFun := fun e =>
        { carrier := {r | ∀ σ ∈ CommonZeros (C e), σ r = 0}
          add_mem' := fun ha hb σ hσ => by rw [map_add, ha σ hσ, hb σ hσ, add_zero]
          zero_mem' := fun σ _ => map_zero σ
          smul_mem' := fun c x hx σ hσ => by rw [smul_eq_mul, map_mul, hx σ hσ, mul_zero] }
      monotone' := fun a b hab r hr σ hσ => hr σ (hanti hab hσ) }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian R R) J
  refine ⟨n, fun e he => Set.Subset.antisymm (hanti he) fun σ hσ g hg => ?_⟩
  have h1 : g ∈ J e := fun τ hτ => hτ g hg
  rw [← hn e he] at h1
  exact h1 σ hσ

theorem fin_gen {ι : Type} (g : ι → R) : ∃ T : Set ι, T.Finite ∧
    ∀ σ : R →ₐ[ℂ] ℂ, (∀ t ∈ T, σ (g t) = 0) → ∀ t, σ (g t) = 0 := by
  classical
  obtain ⟨s', hs', he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range g)).1
    (IsNoetherian.noetherian _)
  rw [← Set.image_univ] at hs'
  obtain ⟨T, -, rfl⟩ := Finset.subset_set_image_iff.1 hs'
  refine ⟨T, T.finite_toSet, fun σ hσ t => ?_⟩
  have h1 : Ideal.span (Set.range g) ≤ RingHom.ker σ.toRingHom := by
    change Submodule.span R (Set.range g) ≤ _
    rw [he]
    refine Submodule.span_le.2 fun r hr => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hr)
    exact hσ u hu
  exact h1 (Ideal.subset_span ⟨t, rfl⟩)
end

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)]
  [∀ i, Algebra.FiniteType ℂ (A i)]

def wt (e : ℕ) : ℕ := (e + 1).factorial
theorem wt_succ (e : ℕ) : wt (e + 1) = (e + 2) * wt e := Nat.factorial_succ _

def dl (s s' : ∀ i, A i) (i i' : I) : A i ⊗[ℂ] A i' := s i ⊗ₜ s' i' - s' i ⊗ₜ s i'

theorem pow_mem {𝒮 : ℕ → Set (∀ i, A i)} (hmul : ∀ m m' s s', s ∈ 𝒮 m → s' ∈ 𝒮 m' → s * s' ∈ 𝒮 (m + m'))
    {m : ℕ} {s : ∀ i, A i} (hs : s ∈ 𝒮 m) (E : ℕ) : s ^ (E + 1) ∈ 𝒮 ((E + 1) * m) := by
  induction E with
  | zero => simpa using hs
  | succ E ih =>
    have := hmul _ _ _ _ ih hs
    rwa [← pow_succ, ← Nat.succ_mul] at this

theorem stab_fin (𝒮 : ℕ → Set (∀ i, A i)) (hmul : ∀ m m' s s', s ∈ 𝒮 m → s' ∈ 𝒮 m' → s * s' ∈ 𝒮 (m + m')) :
    ∃ (e : ℕ) (T : Set (∀ i, A i)), T.Finite ∧ T ⊆ 𝒮 (wt e) ∧
      (∀ i (σ : A i →ₐ[ℂ] ℂ), (∀ t ∈ T, σ (t i) = 0) → ∀ e' ≥ e, ∀ s ∈ 𝒮 (wt e'), σ (s i) = 0) ∧
      (∀ i i' (y : A i →ₐ[ℂ] ℂ) (y' : A i' →ₐ[ℂ] ℂ),
        (∀ t ∈ T, ∀ t' ∈ T, y (t i) * y' (t' i') = y (t' i) * y' (t i')) →
        ∀ e' ≥ e, ∀ s ∈ 𝒮 (wt e'), ∀ s' ∈ 𝒮 (wt e'), y (s i) * y' (s' i') = y (s' i) * y' (s i')) := by
  classical
  have nA : ∀ i, IsNoetherianRing (A i) := fun i => Algebra.FiniteType.isNoetherianRing ℂ _
  have nB : ∀ i i', IsNoetherianRing (A i ⊗[ℂ] A i') := fun i i' => by
    have h1 : Algebra.FiniteType (A i) (A i ⊗[ℂ] A i') := inferInstance
    have h2 : Algebra.FiniteType ℂ (A i ⊗[ℂ] A i') := Algebra.FiniteType.trans (S := A i) inferInstance h1
    exact Algebra.FiniteType.isNoetherianRing ℂ _
  let C₁ : ∀ i, ℕ → Set (A i) := fun i e => (fun s => s i) '' 𝒮 (wt e)
  let C₂ : ∀ i i', ℕ → Set (A i ⊗[ℂ] A i') := fun i i' e =>
    (fun p : (∀ i, A i) × (∀ i, A i) => dl p.1 p.2 i i') '' (𝒮 (wt e) ×ˢ 𝒮 (wt e))
  have a₁ : ∀ i e, CommonZeros (C₁ i (e + 1)) ⊆ CommonZeros (C₁ i e) := by
    rintro i e σ hσ _ ⟨s, hs, rfl⟩
    have h1 := pow_mem hmul hs (e + 1)
    rw [show (e + 1 + 1) * wt e = wt (e + 1) by rw [wt_succ]] at h1
    have h2 := hσ _ ⟨_, h1, rfl⟩
    simp only [Pi.pow_apply, map_pow] at h2
    exact pow_eq_zero_iff (Nat.succ_ne_zero _) |>.1 h2
  have hdl : ∀ i i' (σ : A i ⊗[ℂ] A i' →ₐ[ℂ] ℂ) (s s' : ∀ i, A i), σ (dl s s' i i') =
      σ (s i ⊗ₜ 1) * σ (1 ⊗ₜ s' i') - σ (s' i ⊗ₜ 1) * σ (1 ⊗ₜ s i') := fun i i' σ s s' => by
    rw [dl, map_sub, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul, one_mul]
  have a₂ : ∀ i i' e, CommonZeros (C₂ i i' (e + 1)) ⊆ CommonZeros (C₂ i i' e) := by
    rintro i i' e σ hσ _ ⟨⟨s, s'⟩, ⟨hs, hs'⟩, rfl⟩
    have hk : ∀ t t', t ∈ 𝒮 (wt (e + 1)) → t' ∈ 𝒮 (wt (e + 1)) →
        σ (t i ⊗ₜ 1) * σ (1 ⊗ₜ t' i') = σ (t' i ⊗ₜ 1) * σ (1 ⊗ₜ t i') := fun t t' ht ht' => by
      have := hσ _ ⟨(t, t'), ⟨ht, ht'⟩, rfl⟩
      rw [hdl] at this
      exact sub_eq_zero.1 this
    have hw : wt (e + 1) = (e + 1 + 1) * wt e := wt_succ e
    have p1 : s ^ (e + 1 + 1) ∈ 𝒮 (wt (e + 1)) := hw ▸ pow_mem hmul hs (e + 1)
    have p2 : s' ^ (e + 1 + 1) ∈ 𝒮 (wt (e + 1)) := hw ▸ pow_mem hmul hs' (e + 1)
    have p3 : s ^ (e + 1) * s' ∈ 𝒮 (wt (e + 1)) := by
      have := hmul _ _ _ _ (pow_mem hmul hs e) hs'
      rwa [← Nat.succ_mul, ← hw] at this
    have hL : ∀ u v : A i, σ ((u * v) ⊗ₜ 1) = σ (u ⊗ₜ 1) * σ (v ⊗ₜ 1) := fun u v => by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hR : ∀ u v : A i', σ (1 ⊗ₜ (u * v)) = σ (1 ⊗ₜ u) * σ (1 ⊗ₜ v) := fun u v => by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hLp : ∀ (u : A i) (n : ℕ), σ ((u ^ n) ⊗ₜ 1) = σ (u ⊗ₜ 1) ^ n := fun u n => by
      induction n with
      | zero =>
        rw [pow_zero, pow_zero]
        exact map_one σ
      | succ n ih => rw [pow_succ, hL, ih, pow_succ]
    have hRp : ∀ (u : A i') (n : ℕ), σ (1 ⊗ₜ (u ^ n)) = σ (1 ⊗ₜ u) ^ n := fun u n => by
      induction n with
      | zero =>
        rw [pow_zero, pow_zero]
        exact map_one σ
      | succ n ih => rw [pow_succ, hR, ih, pow_succ]
    change σ (dl s s' i i') = 0
    rw [hdl]
    set α := σ (s i ⊗ₜ 1)
    set β := σ (1 ⊗ₜ s i')
    set γ := σ (s' i ⊗ₜ 1)
    set δ := σ (1 ⊗ₜ s' i')
    by_cases hz : α = 0 ∨ β = 0
    · have h1 := hk _ _ p1 p2
      simp only [Pi.pow_apply, hLp, hRp] at h1
      replace h1 : α ^ (e + 1 + 1) * δ ^ (e + 1 + 1) = γ ^ (e + 1 + 1) * β ^ (e + 1 + 1) := h1
      rw [sub_eq_zero]
      rcases hz with h0 | h0
      · rw [h0, zero_pow (Nat.succ_ne_zero _), zero_mul, ← mul_pow] at h1
        rw [h0, zero_mul]
        exact (pow_eq_zero_iff (Nat.succ_ne_zero _)).1 h1.symm |>.symm
      · rw [h0, zero_pow (Nat.succ_ne_zero _), mul_zero, ← mul_pow] at h1
        rw [h0, mul_zero]
        exact (pow_eq_zero_iff (Nat.succ_ne_zero _)).1 h1
    · push Not at hz
      have h1 := hk _ _ p1 p3
      simp only [Pi.pow_apply, Pi.mul_apply, hL, hR, hLp, hRp] at h1
      replace h1 : α ^ (e + 1 + 1) * (β ^ (e + 1) * δ) = α ^ (e + 1) * γ * β ^ (e + 1 + 1) := h1
      have h2 : α ^ (e + 1) * β ^ (e + 1) * (α * δ - γ * β) = 0 := by
        have : α ^ (e + 1 + 1) * (β ^ (e + 1) * δ) - α ^ (e + 1) * γ * β ^ (e + 1 + 1) = 0 := sub_eq_zero.2 h1
        rw [← this]; ring
      exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (pow_ne_zero _ hz.1) (pow_ne_zero _ hz.2))
  choose e₁ he₁ using fun i => stab (C₁ i) (a₁ i)
  choose e₂ he₂ using fun i i' => stab (C₂ i i') (a₂ i i')
  let e : ℕ := Finset.univ.sup e₁ ⊔ Finset.univ.sup (fun p : I × I => e₂ p.1 p.2)
  have le₁ : ∀ i, e₁ i ≤ e := fun i => le_sup_of_le_left (Finset.le_sup (f := e₁) (Finset.mem_univ i))
  have le₂ : ∀ i i', e₂ i i' ≤ e := fun i i' => le_sup_of_le_right
    (Finset.le_sup (f := fun p : I × I => e₂ p.1 p.2) (Finset.mem_univ (i, i')))
  choose T₁ f₁ g₁ using fun i => fin_gen (ι := 𝒮 (wt e)) fun s => s.1 i
  choose T₂ f₂ g₂ using fun i i' => fin_gen (ι := ↥(𝒮 (wt e) ×ˢ 𝒮 (wt e))) fun p => dl p.1.1 p.1.2 i i'
  let T : Set (∀ i, A i) := (⋃ i, Subtype.val '' T₁ i) ∪ (⋃ i, ⋃ i', (fun p => p.1.1) '' T₂ i i') ∪
    (⋃ i, ⋃ i', (fun p => p.1.2) '' T₂ i i')
  have mT₁ : ∀ i, ∀ t ∈ T₁ i, t.1 ∈ T := fun i t ht =>
    Or.inl (Or.inl (Set.mem_iUnion.2 ⟨i, t, ht, rfl⟩))
  have mT₂ : ∀ i i', ∀ p ∈ T₂ i i', p.1.1 ∈ T := fun i i' p hp =>
    Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨i, i', p, hp, rfl⟩))
  have mT₃ : ∀ i i', ∀ p ∈ T₂ i i', p.1.2 ∈ T := fun i i' p hp =>
    Or.inr (Set.mem_iUnion₂.2 ⟨i, i', p, hp, rfl⟩)
  refine ⟨e, T, ?_, ?_, ?_, ?_⟩
  · refine ((Set.finite_iUnion fun i => (f₁ i).image _).union ?_).union ?_ <;>
      exact Set.finite_iUnion fun i => Set.finite_iUnion fun i' => (f₂ i i').image _
  · rintro t ((ht | ht) | ht)
    · obtain ⟨i, s, -, rfl⟩ := Set.mem_iUnion.1 ht
      exact s.2
    · obtain ⟨i, i', p, -, rfl⟩ := Set.mem_iUnion₂.1 ht
      exact p.2.1
    · obtain ⟨i, i', p, -, rfl⟩ := Set.mem_iUnion₂.1 ht
      exact p.2.2
  · intro i σ hσ e' he' s hs
    have h1 : σ ∈ CommonZeros (C₁ i e) := by
      rintro _ ⟨s₀, hs₀, rfl⟩
      exact g₁ i σ (fun t ht => hσ _ (mT₁ i t ht)) ⟨s₀, hs₀⟩
    rw [he₁ i e (le₁ i), ← he₁ i e' ((le₁ i).trans he')] at h1
    exact h1 _ ⟨s, hs, rfl⟩
  · intro i i' y y' hyy e' he' s hs s' hs'
    let σ : A i ⊗[ℂ] A i' →ₐ[ℂ] ℂ := Algebra.TensorProduct.productMap y y'
    have hv : ∀ t t' : ∀ i, A i, σ (dl t t' i i') = y (t i) * y' (t' i') - y (t' i) * y' (t i') := fun t t' => by
      simp only [dl, map_sub, σ, Algebra.TensorProduct.productMap_apply_tmul]
    have h1 : σ ∈ CommonZeros (C₂ i i' e) := by
      rintro _ ⟨⟨s₀, s₀'⟩, hs₀, rfl⟩
      refine g₂ i i' σ (fun p hp => ?_) ⟨(s₀, s₀'), hs₀⟩
      rw [hv]
      exact sub_eq_zero.2 (hyy _ (mT₂ i i' p hp) _ (mT₃ i i' p hp))
    rw [he₂ i i' e (le₂ i i'), ← he₂ i i' e' ((le₂ i i').trans he')] at h1
    have h2 := h1 _ ⟨(s, s'), ⟨hs, hs'⟩, rfl⟩
    exact sub_eq_zero.1 ((hv s s').symm.trans h2)
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open Filter Topology MvPolynomial
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitarySimilitudeShimura.ExtensionOfPoints

theorem prod_ge (ε : ℝ) (hε : 0 ≤ ε) (t : ℂ) (s : Multiset ℂ) (h : ∀ τ ∈ s, ε ≤ ‖t - τ‖) :
    ε ^ Multiset.card s ≤ ‖(s.map fun τ => t - τ).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self _ _))
      (ih fun τ hτ => h τ (Multiset.mem_cons_of_mem hτ)) (pow_nonneg hε _) (norm_nonneg _)

theorem root_near (Q : Polynomial ℂ) (hQ : Q.Monic) (t : ℂ) (ε : ℝ) (hε : 0 < ε)
    (h : ‖Q.eval t‖ < ε ^ Q.natDegree) : ∃ τ, Q.eval τ = 0 ∧ ‖t - τ‖ < ε := by
  by_contra hc
  push Not at hc
  have hs := IsAlgClosed.splits Q
  have h1 := prod_ge ε hε.le t Q.roots fun τ hτ => hc τ (Polynomial.isRoot_of_mem_roots hτ)
  rw [← hs.natDegree_eq_card_roots, ← hs.eval_eq_prod_roots_of_monic hQ t] at h1
  exact absurd h (not_lt.2 h1)

section
variable {m : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] [Algebra (MvPolynomial (Fin m) ℂ) B]
  [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) B] [IsDomain B] [FaithfulSMul (MvPolynomial (Fin m) ℂ) B]
  [Module.Finite (MvPolynomial (Fin m) ℂ) B]

theorem growth (b : B) : HasPolynomialGrowth₄ (pt m : (B →ₐ[ℂ] ℂ) → Fin m → ℂ) fun y => ‖y b‖ := by
  have hi : IsIntegral (MvPolynomial (Fin m) ℂ) b := Algebra.IsIntegral.isIntegral b
  refine HasPolynomialGrowth₄.root _ (minpoly _ b) (minpoly.monic hi) _ fun y => ?_
  rw [← pt_aeval, minpoly.aeval, map_zero]

theorem near (θ : B) (y₁ : B →ₐ[ℂ] ℂ) (c : MvPolynomial (Fin m) ℂ) (hc : c ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : B →ₐ[ℂ] ℂ, eval (pt m y) c ≠ 0 ∧ ‖pt m y - pt m y₁‖ < ε ∧ ‖y θ - y₁ θ‖ < ε := by
  have hi : IsIntegral (MvPolynomial (Fin m) ℂ) θ := Algebra.IsIntegral.isIntegral θ
  set P := minpoly (MvPolynomial (Fin m) ℂ) θ with hP
  have hm : P.Monic := minpoly.monic hi
  have h0 : (P.map (eval (pt m y₁))).eval (y₁ θ) = 0 := by
    rw [← pt_aeval, minpoly.aeval, map_zero]
  have hcont : Continuous fun a : Fin m → ℂ => (P.map (eval a)).eval (y₁ θ) :=
    (contDiff_eval_map_eval P).continuous.comp (continuous_id.prodMk continuous_const)
  have hpos : 0 < ε ^ P.natDegree := pow_pos hε _
  obtain ⟨δ, hδ, hd⟩ := Metric.continuous_iff.1 hcont (pt m y₁) _ hpos
  obtain ⟨a, ⟨ha1, ha2⟩⟩ := (dense_ne c hc).inter_open_nonempty (Metric.ball (pt m y₁) (min δ ε)) Metric.isOpen_ball
    ⟨pt m y₁, Metric.mem_ball_self (lt_min hδ hε)⟩
  have hd' := hd a (Metric.ball_subset_ball (min_le_left _ _) ha1)
  rw [h0, dist_zero_right] at hd'
  obtain ⟨τ, hτ, hτ'⟩ := root_near (P.map (eval a)) (hm.map _) (y₁ θ) ε hε
    (by rw [hm.natDegree_map]; exact hd')
  obtain ⟨y, hy1, hy2⟩ := exists_pt θ a τ hτ
  refine ⟨y, by rw [hy1]; exact ha2, ?_, ?_⟩
  · rw [hy1, ← dist_eq_norm]
    exact lt_of_lt_of_le ha1 (min_le_right _ _)
  · rw [hy2, norm_sub_rev]; exact hτ'

theorem fib_fin (y₁ : B →ₐ[ℂ] ℂ) : {w : B →ₐ[ℂ] ℂ | pt m w = pt m y₁}.Finite := by
  classical
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule (MvPolynomial (Fin m) ℂ) B).FG)
  set a₁ := pt m y₁
  let Φ : (B →ₐ[ℂ] ℂ) → (S → ℂ) := fun w s => w s.1
  have hinj : Set.InjOn Φ {w | pt m w = a₁} := by
    intro w hw w' hw' e
    have hall : ∀ b ∈ Submodule.span (MvPolynomial (Fin m) ℂ) (S : Set B), w b = w' b := fun b hb => by
      induction hb using Submodule.span_induction with
      | mem x hx => exact congrFun e ⟨x, hx⟩
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul r x _ hx =>
        rw [Algebra.smul_def, map_mul, map_mul, hx, pt_eval, pt_eval, show pt m w = a₁ from hw,
          show pt m w' = a₁ from hw']
    exact AlgHom.ext fun b => hall b (by rw [hS]; trivial)
  refine Set.Finite.of_finite_image ?_ hinj
  have hfin : (Set.pi Set.univ fun s : S =>
      {t | ((minpoly (MvPolynomial (Fin m) ℂ) s.1).map (eval a₁)).IsRoot t}).Finite :=
    Set.Finite.pi fun s => Polynomial.finite_setOfPred_isRoot
      ((minpoly.monic (Algebra.IsIntegral.isIntegral s.1)).map _).ne_zero
  refine hfin.subset ?_
  rintro _ ⟨w, hw, rfl⟩ s _
  change ((minpoly (MvPolynomial (Fin m) ℂ) s.1).map (eval a₁)).eval (w s.1) = 0
  rw [← show pt m w = a₁ from hw, ← pt_aeval, minpoly.aeval, map_zero]

theorem sep (y₁ : B →ₐ[ℂ] ℂ) : ∃ θ : B, y₁ θ = 1 ∧ ∀ w : B →ₐ[ℂ] ℂ, pt m w = pt m y₁ → w θ = 1 → w = y₁ := by
  classical
  have hF := fib_fin (m := m) y₁
  have hθ : ∀ w : B →ₐ[ℂ] ℂ, ∃ θ : B, y₁ θ = 1 ∧ (w ≠ y₁ → w θ = 0) := by
    intro w
    by_cases h : w = y₁
    · exact ⟨1, map_one _, fun h' => absurd h h'⟩
    · obtain ⟨u, hu⟩ : ∃ u, y₁ u ≠ w u := by
        by_contra hc
        push Not at hc
        exact h (AlgHom.ext fun b => (hc b).symm)
      have hu' := sub_ne_zero.2 hu
      refine ⟨algebraMap ℂ B (y₁ u - w u)⁻¹ * (u - algebraMap ℂ B (w u)), ?_, fun _ => ?_⟩
      · rw [map_mul, AlgHom.commutes, map_sub, AlgHom.commutes]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        exact inv_mul_cancel₀ hu'
      · rw [map_mul, map_sub, AlgHom.commutes]
        simp
  choose θ h1 h2 using hθ
  refine ⟨∏ w ∈ hF.toFinset, θ w, ?_, fun w hw hw1 => ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun w _ => h1 w
  · by_contra hne
    rw [map_prod, Finset.prod_eq_zero (hF.mem_toFinset.2 hw) (h2 w hne)] at hw1
    exact zero_ne_one hw1
end
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Y : SmallScheme₄} {f : Y ⟶ Sp ℂ}

theorem opens_le_of_complexPoints [LocallyOfFiniteType f] {U V : Y.Opens} (h : ∀ y : ComplexPointsOver f, In y U → In y V) : U ≤ V := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace f
  intro x hx
  by_contra hxV
  have hS : IsLocallyClosed ((U : Set Y) ∩ (V : Set Y)ᶜ) :=
    U.isOpen.isLocallyClosed.inter V.isOpen.isClosed_compl.isLocallyClosed
  have h1 := JacobsonSpace.closure_inter_closedPoints_eq_closure hS
  have h2 : (closure ((U : Set Y) ∩ (V : Set Y)ᶜ)).Nonempty := ⟨x, subset_closure ⟨hx, hxV⟩⟩
  rw [← h1, closure_nonempty_iff] at h2
  obtain ⟨c, ⟨hc1, hc2⟩, hc3⟩ := h2
  let y : ComplexPointsOver f := ⟨pointOfClosedPoint f c hc3, pointOfClosedPoint_comp f c hc3⟩
  have hy : y.1 (IsLocalRing.closedPoint ℂ) = c := pointOfClosedPoint_apply f c hc3 _
  exact hc2 (hy ▸ (in_iff y V).1 (h y ((in_iff y U).2 (hy ▸ hc1))))

theorem isCompact_K {W : Y.Opens} (hW : IsAffineOpen W) {ι : Type} (g : ι → Γ(Y, W)) (r : ι → ℝ)
    (hb : ∀ b : Γ(Y, W), ∃ R : ℝ, ∀ y : ComplexPointsOver f, In y W → (∀ q, ‖ev W (g q) y‖ ≤ r q) → ‖ev W b y‖ ≤ R) :
    IsCompact {y : ComplexPointsOver f | In y W ∧ ∀ q, ‖ev W (g q) y‖ ≤ r q} := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro 𝓕 hF
  have hK : ∀ᶠ y in (𝓕 : Filter (ComplexPointsOver f)), In y W ∧ ∀ q, ‖ev W (g q) y‖ ≤ r q := hF (Filter.mem_principal_self _)
  have hW' : ∀ᶠ y in (𝓕 : Filter (ComplexPointsOver f)), In y W := hK.mono fun _ h => h.1
  have hl : ∀ b : Γ(Y, W), ∃ t : ℂ, Tendsto (ev W b) (𝓕 : Filter (ComplexPointsOver f)) (𝓝 t) := fun b => by
    obtain ⟨R, hR⟩ := hb b
    have h1 : ↑(𝓕.map (ev W b)) ≤ 𝓟 (Metric.closedBall (0 : ℂ) R) := by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      filter_upwards [hK] with y hy
      simpa using hR y hy.1 hy.2
    obtain ⟨t, _, ht⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds _ h1
    exact ⟨t, ht⟩
  choose ℓ hℓ using hl
  have e_add : ∀ b c, ℓ (b + c) = ℓ b + ℓ c := fun b c => tendsto_nhds_unique (hℓ _)
    (((hℓ b).add (hℓ c)).congr' (hW'.mono fun y hy => (ev_add b c hy).symm))
  have e_mul : ∀ b c, ℓ (b * c) = ℓ b * ℓ c := fun b c => tendsto_nhds_unique (hℓ _)
    (((hℓ b).mul (hℓ c)).congr' (hW'.mono fun y hy => (ev_mul b c hy).symm))
  have e_rho : ∀ c, ℓ (rho f W c) = c := fun c => tendsto_nhds_unique (hℓ _)
    ((tendsto_const_nhds (x := c)).congr' (hW'.mono fun y hy => (ev_rho c hy).symm))
  let σ : Γ(Y, W) →+* ℂ :=
    { toFun := ℓ, map_one' := by simpa using e_rho 1, map_mul' := e_mul,
      map_zero' := by simpa using e_rho 0, map_add' := e_add }
  have hy := In_jp_of_isAffineOpen hW σ e_rho
  have hv := eval_pointOfRingHom hW σ e_rho
  refine ⟨jp hW σ e_rho, ⟨hy, fun q => ?_⟩, tendsto_of_aff hW hy hW' fun b => ?_⟩
  · rw [hv]
    exact le_of_tendsto (hℓ (g q)).norm (hK.mono fun y h => h.2 q)
  · rw [hv]; exact hℓ b

variable {M : ℕ} (i : Y ⟶ PP ℂ M)

abbrev ChartPreimage (l : Fin (M + 1)) : Y.Opens := i ⁻¹ᵁ ProjectiveCoordinateChart l
def uu (l q : Fin (M + 1)) : Γ(Y, ChartPreimage i l) := i.app (ProjectiveCoordinateChart l) (aw l (ProjSpace.ratio ℂ M l q))
variable {i}
theorem zp (hi : i ≫ ProjSpace.π ℂ M = f) (y : ComplexPointsOver f) : (y.1 ≫ i) ≫ ProjSpace.π ℂ M = 𝟙 _ := by
  rw [Category.assoc, hi, y.2]

theorem ev_app {U : (PP ℂ M).Opens} (φ : Γ(PP ℂ M, U)) {y : ComplexPointsOver f} (h : In y (i ⁻¹ᵁ U)) :
    ev _ (i.app U φ) y = evalAt (y.1 ≫ i) U h φ := by
  have := evalAt_comp y.1 i (le_refl _) h h φ
  rw [Scheme.Hom.appLE_eq_app] at this
  rw [ev_of _ h]
  exact this.symm

theorem eval_coordRatio (hi : i ≫ ProjSpace.π ℂ M = f) {y : ComplexPointsOver f} {l : Fin (M + 1)} (h : In y (ChartPreimage i l)) (q : Fin (M + 1)) :
    ev _ (uu i l q) y = chartPointAlgHom (y.1 ≫ i) (zp hi y) h (ProjSpace.ratio ℂ M l q) := ev_app _ h

theorem ev_uu_self (hi : i ≫ ProjSpace.π ℂ M = f) {y : ComplexPointsOver f} {l : Fin (M + 1)} (h : In y (ChartPreimage i l)) :
    ev _ (uu i l l) y = 1 := by
  rw [eval_coordRatio hi h, ProjSpace.ratio_self, map_one]

theorem eval_coordRatio_ne_zero (hi : i ≫ ProjSpace.π ℂ M = f) {y : ComplexPointsOver f} {l l' : Fin (M + 1)} (h : In y (ChartPreimage i l))
    (h' : In y (ChartPreimage i l')) : ev _ (uu i l l') y ≠ 0 := by
  have a : ⊤ ≤ (y.1 ≫ i) ⁻¹ᵁ ProjectiveCoordinateChart l := h
  have b : ⊤ ≤ (y.1 ≫ i) ⁻¹ᵁ ProjectiveCoordinateChart l' := h'
  rw [eval_coordRatio hi h]
  exact rat_ne (y.1 ≫ i) (zp hi y) a b

theorem ev_uu_mul_change_chart (hi : i ≫ ProjSpace.π ℂ M = f) {y : ComplexPointsOver f} {l l' : Fin (M + 1)} (h : In y (ChartPreimage i l))
    (hr : ev _ (uu i l l') y ≠ 0) : In y (ChartPreimage i l') ∧ ∀ q, ev _ (uu i l' q) y * ev _ (uu i l l') y = ev _ (uu i l q) y := by
  rw [eval_coordRatio hi h] at hr
  obtain ⟨h', H⟩ := in_move' _ (zp hi y) h hr
  refine ⟨h', fun q => ?_⟩
  rw [eval_coordRatio hi h, eval_coordRatio hi h', eval_coordRatio hi h]
  exact H q

theorem chartPreimage_inf_eq_basicOpen [LocallyOfFiniteType f] (hi : i ≫ ProjSpace.π ℂ M = f) (l l' : Fin (M + 1)) :
    ChartPreimage i l ⊓ ChartPreimage i l' = Y.basicOpen (uu i l l') := by
  refine le_antisymm (opens_le_of_complexPoints (f := f) fun y h => ?_) (opens_le_of_complexPoints (f := f) fun y h => ?_)
  · obtain ⟨h1, h2⟩ := in_inf.1 h
    exact (in_basicOpen _ h1).2 (eval_coordRatio_ne_zero hi h1 h2)
  · have h1 : In y (ChartPreimage i l) := h.mono (Y.basicOpen_le _)
    exact in_inf.2 ⟨h1, (ev_uu_mul_change_chart hi h1 ((in_basicOpen _ h1).1 h)).1⟩

theorem exists_K (hi : i ≫ ProjSpace.π ℂ M = f) (y : ComplexPointsOver f) :
    ∃ l, In y (ChartPreimage i l) ∧ ∀ q, ‖ev _ (uu i l q) y‖ ≤ 1 := by
  obtain ⟨l₀, h₀⟩ := exists_projectiveCoordinateChart (y.1 ≫ i)
  have h₀ : In y (ChartPreimage i l₀) := h₀
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun q => ‖ev _ (uu i l₀ q) y‖) ⟨l₀, Finset.mem_univ _⟩
  have h1 : 1 ≤ ‖ev _ (uu i l₀ l) y‖ := by
    have := hl l₀ (Finset.mem_univ _)
    rwa [ev_uu_self hi h₀, norm_one] at this
  have h2 : ev _ (uu i l₀ l) y ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at h1
    linarith
  obtain ⟨h3, h4⟩ := ev_uu_mul_change_chart hi h₀ h2
  refine ⟨l, h3, fun q => ?_⟩
  have h5 := hl q (Finset.mem_univ _)
  rw [← h4 q, norm_mul] at h5
  have h6 : 0 < ‖ev _ (uu i l₀ l) y‖ := norm_pos_iff.2 h2
  nlinarith [mul_le_mul_of_nonneg_right (le_refl 1) h6.le]

theorem isAffineOpen_chartPreimage [IsAffineHom i] (l : Fin (M + 1)) : IsAffineOpen (ChartPreimage i l) := (isAffineOpen_Dl l).preimage i

theorem bdd_K [IsFinite i] (hi : i ≫ ProjSpace.π ℂ M = f) (l : Fin (M + 1)) (b : Γ(Y, ChartPreimage i l)) :
    ∃ R : ℝ, ∀ y : ComplexPointsOver f, In y (ChartPreimage i l) → (∀ q, ‖ev _ (uu i l q) y‖ ≤ 1) → ‖ev _ b y‖ ≤ R := by
  let ψ : AA l →+* Γ(Y, ChartPreimage i l) := (i.app (ProjectiveCoordinateChart l)).hom.comp (aw l)
  have hv : ∀ (y : ComplexPointsOver f) (h : In y (ChartPreimage i l)) (s : AA l), ev _ (ψ s) y = chartPointAlgHom (y.1 ≫ i) (zp hi y) h s :=
    fun y h s => ev_app _ h
  have hA : ∀ s : AA l, ∃ R : ℝ, ∀ y : ComplexPointsOver f, In y (ChartPreimage i l) → (∀ q, ‖ev _ (uu i l q) y‖ ≤ 1) → ‖ev _ (ψ s) y‖ ≤ R := by
    intro s
    have hs : s ∈ Algebra.adjoin ℂ (Set.range (ProjSpace.ratio ℂ M l)) := by
      rw [ProjSpace.adjoin_range_ratio]; trivial
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact ⟨1, fun y _ h2 => h2 q⟩
    | algebraMap c =>
      refine ⟨‖c‖, fun y h _ => ?_⟩
      rw [hv y h, AlgHom.commutes]
      rfl
    | add a b _ _ ha hb =>
      obtain ⟨R₁, h₁⟩ := ha
      obtain ⟨R₂, h₂⟩ := hb
      refine ⟨R₁ + R₂, fun y h h' => ?_⟩
      rw [hv y h, map_add, ← hv y h, ← hv y h]
      exact (norm_add_le _ _).trans (add_le_add (h₁ y h h') (h₂ y h h'))
    | mul a b _ _ ha hb =>
      obtain ⟨R₁, h₁⟩ := ha
      obtain ⟨R₂, h₂⟩ := hb
      refine ⟨R₁ * R₂, fun y h h' => ?_⟩
      rw [hv y h, map_mul, ← hv y h, ← hv y h, norm_mul]
      exact mul_le_mul (h₁ y h h') (h₂ y h h') (norm_nonneg _) ((norm_nonneg _).trans (h₁ y h h'))
  have hfin : ψ.Finite := RingHom.Finite.comp (IsFinite.finite_app i _ (isAffineOpen_Dl l))
    (RingHom.Finite.of_surjective _ (aw_bijective l).2)
  obtain ⟨p, hp, hb⟩ := hfin.to_isIntegral b
  choose R hR using hA
  refine ⟨1 + ∑ k ∈ Finset.range p.natDegree, R (p.coeff k), fun y h h' => ?_⟩
  have h1 : ((p.map (chartPointAlgHom (y.1 ≫ i) (zp hi y) h).toRingHom).eval (ev _ b y)) = 0 := by
    have e : (chartPointAlgHom (y.1 ≫ i) (zp hi y) h).toRingHom = (evR y.1 _ h).comp ψ := RingHom.ext fun s => by
      have := hv y h s
      rw [ev_of _ h] at this
      exact this.symm
    rw [e, Polynomial.eval_map, ev_of _ h]
    have := Polynomial.hom_eval₂ p ψ (evR y.1 _ h) b
    rw [hb, map_zero] at this
    exact this.symm
  have h2 := UnitarySimilitudeShimura.ExtensionOfPoints.root_le _ (hp.map _) _ h1
  refine h2.trans ?_
  rw [hp.natDegree_map]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
  rw [Polynomial.coeff_map]
  have := hR (p.coeff k) y h h'
  rwa [hv y h] at this
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues

theorem exists_kill {B L : Type} [CommRing B] [IsNoetherianRing B] (p : Ideal B) [p.IsPrime]
    [CommRing L] [Algebra B L] [IsLocalization.AtPrime L p] :
    ∃ h, h ∉ p ∧ ∀ b, algebraMap B L b = 0 → h * b = 0 := by
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (RingHom.ker (algebraMap B L)) : Submodule.FG _)
  have key : ∀ T' : Finset B, (∀ t ∈ T', algebraMap B L t = 0) → ∃ h, h ∉ p ∧ ∀ t ∈ T', h * t = 0 := by
    intro T'
    classical
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    | insert a s _ ih =>
      intro h
      obtain ⟨h₁, hp, hs⟩ := ih fun t ht => h t (Finset.mem_insert_of_mem ht)
      obtain ⟨⟨m, hm⟩, e⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl L a).1 (h a (Finset.mem_insert_self _ _))
      refine ⟨m * h₁, fun h0 => (Ideal.IsPrime.mem_or_mem ‹_› h0).elim hm hp, fun t ht => ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · rw [mul_right_comm, e, zero_mul]
      · rw [mul_assoc, hs t ht, mul_zero]
  have hmem : ∀ t ∈ T, algebraMap B L t = 0 := fun t ht => by
    have : t ∈ RingHom.ker (algebraMap B L) := hT ▸ Submodule.subset_span ht
    exact this
  obtain ⟨h, hp, hz⟩ := key T hmem
  have hall : ∀ b ∈ Submodule.span B (T : Set B), h * b = 0 := fun b hb' => by
    induction hb' using Submodule.span_induction with
    | mem x hx => exact hz x hx
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  exact ⟨h, hp, fun b hb => hall b (hT ▸ hb)⟩

theorem domain_of_kill {B S L : Type} [CommRing B] [CommRing S] [CommRing L] [Algebra B S] [Algebra B L]
    (g : B) [IsLocalization.Away g S] [IsDomain L] (hg : IsUnit (algebraMap B L g))
    (hk : ∀ b, algebraMap B L b = 0 → g * b = 0) : IsDomain S := by
  have hinj : Function.Injective (IsLocalization.Away.lift (S := S) g hg) := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers g) s
    have h1 := congrArg (IsLocalization.Away.lift (S := S) g hg) hb
    simp only [map_mul, hs, zero_mul, IsLocalization.Away.lift_eq] at h1
    have h2 := hk b h1.symm
    have hu : IsUnit (algebraMap B S g) := IsLocalization.Away.algebraMap_isUnit g
    have h3 : algebraMap B S b = 0 := by
      have := congrArg (algebraMap B S) h2
      rw [map_mul, map_zero] at this
      exact (hu.mul_right_eq_zero).1 this
    rw [h3] at hb
    have hb' : s * algebraMap B S g ^ n = 0 := by simpa [map_pow] using hb
    exact (hu.pow n).mul_left_eq_zero.1 hb'
  exact hinj.isDomain _

variable {Y : SmallScheme₄} {f : Y ⟶ Sp ℂ}

theorem rho_smooth (hs : Smooth f) {W : Y.Opens} (hW : IsAffineOpen W) : (rho f W).Smooth := by
  have h1 := hs.smooth_appLE (isAffineOpen_top (Sp ℂ)) hW (le_top : W ≤ f ⁻¹ᵁ ⊤)
  exact (RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm.bijective).comp h1

theorem exists_normal (hs : Smooth f) {W₀ U : Y.Opens} (hW₀ : IsAffineOpen W₀) {y₀ : ComplexPointsOver f}
    (h₁ : In y₀ W₀) (h₂ : In y₀ U) :
    ∃ b : Γ(Y, W₀), In y₀ (Y.basicOpen b) ∧ Y.basicOpen b ≤ U ∧ IsDomain Γ(Y, Y.basicOpen b) ∧
      IsIntegrallyClosed Γ(Y, Y.basicOpen b) := by
  let := algOn f W₀
  have sm : Algebra.Smooth ℂ Γ(Y, W₀) := rho_smooth hs hW₀
  have : IsNoetherianRing Γ(Y, W₀) := Algebra.FiniteType.isNoetherianRing ℂ _
  let p : Ideal Γ(Y, W₀) := RingHom.ker (evA y₀ W₀ h₁).toRingHom
  have : p.IsPrime := RingHom.ker_isPrime _
  have hp : ∀ b, b ∉ p ↔ ev W₀ b y₀ ≠ 0 := fun b => by
    rw [← evA_apply y₀ W₀ h₁, not_iff_not]
    exact Iff.rfl
  have hL := Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime ℂ Γ(Y, W₀) p
    (Localization.AtPrime p)
  have := hL.1
  obtain ⟨h, hhp, hk⟩ := exists_kill (L := Localization.AtPrime p) p
  obtain ⟨g, hg1, hg2⟩ := hW₀.exists_basicOpen_le (V := W₀ ⊓ U)
    ⟨y₀.1 (IsLocalRing.closedPoint ℂ), (in_iff y₀ _).1 (in_inf.2 ⟨h₁, h₂⟩)⟩ ((in_iff y₀ _).1 h₁)
  have hg0 : ev W₀ g y₀ ≠ 0 := (in_basicOpen g h₁).1 ((in_iff y₀ _).2 hg2)
  have hb0 : ev W₀ (g * h) y₀ ≠ 0 := by
    rw [ev_mul _ _ h₁]; exact mul_ne_zero hg0 ((hp h).1 hhp)
  have hle : Y.basicOpen (g * h) ≤ W₀ ⊓ U := by
    rw [Scheme.basicOpen_mul]
    exact inf_le_left.trans hg1
  refine ⟨g * h, (in_basicOpen _ h₁).2 hb0, hle.trans inf_le_right, ?_⟩
  have := hW₀.isLocalization_basicOpen (g * h)
  have hdom : IsDomain Γ(Y, Y.basicOpen (g * h)) := domain_of_kill (L := Localization.AtPrime p) (g * h)
    (IsLocalization.map_units (Localization.AtPrime p) (⟨g * h, (hp _).2 hb0⟩ : p.primeCompl))
    fun b hb => by rw [mul_assoc, hk b hb, mul_zero]
  refine ⟨hdom, ?_⟩
  let := algOn f (Y.basicOpen (g * h))
  have sm2 : Algebra.Smooth ℂ Γ(Y, Y.basicOpen (g * h)) := rho_smooth hs (hW₀.basicOpen _)
  refine IsIntegrallyClosed.of_localization_maximal fun q _ hq => ?_
  have := hq.isPrime
  exact (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime ℂ _ q
    (Localization.AtPrime q)).2
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.ExtensionOfPoints
variable {X Y : SmallScheme₄} {f : Y ⟶ Sp ℂ}

def IsLocallyHolomorphicAt (φ : ComplexPointsOver f → ℂ) (y₀ : ComplexPointsOver f) : Prop :=
  ∃ (W : Y.Opens) (_ : IsAffineOpen W) (n : ℕ) (t : Fin n → Γ(Y, W)) (r : ℝ) (G : (Fin n → ℂ) → ℂ),
      In y₀ W ∧ 0 < r ∧ DifferentiableOn ℂ G (Metric.ball 0 r) ∧
      ∀ᶠ z in 𝓝 y₀, In z W ∧ (fun q => ev W (t q) z - ev W (t q) y₀) ∈ Metric.ball (0 : Fin n → ℂ) r ∧
        φ z = G fun q => ev W (t q) z - ev W (t q) y₀

theorem IsLocallyHolomorphicAt.cont {φ : ComplexPointsOver f → ℂ} {y₀ : ComplexPointsOver f} (h : IsLocallyHolomorphicAt φ y₀) : ContinuousAt φ y₀ := by
  obtain ⟨W, hW, n, t, r, G, hy, hr, hG, hev⟩ := h
  have h0 : ContinuousAt G 0 := (hG.differentiableAt (Metric.ball_mem_nhds _ hr)).continuousAt
  have h1 : ContinuousAt (fun z => fun q => ev W (t q) z - ev W (t q) y₀) y₀ :=
    continuousAt_pi.2 fun q => (ev_cont (t q) hy).sub continuousAt_const
  have h2 : (fun q => ev W (t q) y₀ - ev W (t q) y₀) = 0 := by ext; simp
  have h3 : ContinuousAt (fun z => G fun q => ev W (t q) z - ev W (t q) y₀) y₀ :=
    ContinuousAt.comp (g := G) (by rw [h2]; exact h0) h1
  exact (continuousAt_congr (hev.mono fun z hz => hz.2.2)).2 h3

variable {m : ℕ} {p : (Fin m → ℂ) → ComplexPointsOver f} {a₀ : Fin m → ℂ} {W' : Y.Opens}

theorem tendsto_p (hW' : IsAffineOpen W') (h1 : ∀ᶠ a in 𝓝 a₀, In (p a) W')
    (h2 : ∀ b : Γ(Y, W'), DifferentiableAt ℂ (fun a => ev W' b (p a)) a₀) : Tendsto p (𝓝 a₀) (𝓝 (p a₀)) :=
  tendsto_of_aff hW' h1.self_of_nhds h1 fun b => (h2 b).continuousAt.tendsto

theorem diff_ev (hW' : IsAffineOpen W') (h1 : ∀ᶠ a in 𝓝 a₀, In (p a) W')
    (h2 : ∀ b : Γ(Y, W'), DifferentiableAt ℂ (fun a => ev W' b (p a)) a₀) {U : Y.Opens} (φ : Γ(Y, U))
    (hU : In (p a₀) U) : DifferentiableAt ℂ (fun a => ev U φ (p a)) a₀ := by
  obtain ⟨g, b, n, hy, hle, hz⟩ := frac hW' φ h1.self_of_nhds hU
  have hg : ev W' g (p a₀) ≠ 0 := (in_basicOpen g h1.self_of_nhds).1 hy
  have e1 : ∀ᶠ a in 𝓝 a₀, In (p a) (Y.basicOpen g) :=
    (tendsto_p hW' h1 h2).eventually (ev_in hy)
  have hgp : DifferentiableAt ℂ (fun a => ev W' g (p a) ^ n) a₀ := (h2 g).pow n
  have hinv : DifferentiableAt ℂ (fun a => (ev W' g (p a) ^ n)⁻¹) a₀ := hgp.fun_inv (pow_ne_zero _ hg)
  have hd : DifferentiableAt ℂ (fun a => ev W' b (p a) * (ev W' g (p a) ^ n)⁻¹) a₀ := (h2 b).fun_mul hinv
  refine hd.congr_of_eventuallyEq (e1.mono fun a ha => ?_)
  have hne : ev W' g (p a) ≠ 0 := (in_basicOpen g (ha.mono (Y.basicOpen_le g))).1 ha
  change ev U φ (p a) = ev W' b (p a) * (ev W' g (p a) ^ n)⁻¹
  rw [← hz _ ha, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hne), mul_one]

theorem IsLocallyHolomorphicAt.diff {φ : ComplexPointsOver f → ℂ} (h : IsLocallyHolomorphicAt φ (p a₀)) (hW' : IsAffineOpen W') (h1 : ∀ᶠ a in 𝓝 a₀, In (p a) W')
    (h2 : ∀ b : Γ(Y, W'), DifferentiableAt ℂ (fun a => ev W' b (p a)) a₀) :
    DifferentiableAt ℂ (fun a => φ (p a)) a₀ := by
  obtain ⟨W, hW, n, t, r, G, hy, hr, hG, hev⟩ := h
  have h0 : DifferentiableAt ℂ G 0 := hG.differentiableAt (Metric.ball_mem_nhds _ hr)
  have h3 : DifferentiableAt ℂ (fun a => fun q => ev W (t q) (p a) - ev W (t q) (p a₀)) a₀ :=
    differentiableAt_pi.2 fun q => (diff_ev hW' h1 h2 (t q) hy).sub_const _
  have h4 : (fun q => ev W (t q) (p a₀) - ev W (t q) (p a₀)) = 0 := by ext; simp
  have h5 : DifferentiableAt ℂ (fun a => G fun q => ev W (t q) (p a) - ev W (t q) (p a₀)) a₀ :=
    DifferentiableAt.comp (g := G) a₀ (by rw [h4]; exact h0) h3
  refine h5.congr_of_eventuallyEq (((tendsto_p hW' h1 h2).eventually hev).mono fun a ha => ha.2.2)

section
variable {W : Y.Opens} (hW : IsAffineOpen W) [Algebra ℂ Γ(Y, W)] (hA : algebraMap ℂ Γ(Y, W) = rho f W)

def jpA (σ : Γ(Y, W) →ₐ[ℂ] ℂ) : ComplexPointsOver f :=
  jp hW σ.toRingHom fun c => by
    have := σ.commutes c
    rw [hA] at this
    exact this
omit [Algebra ℂ Γ(Y, W)] in
theorem pointOfAlgHom_mem [Algebra ℂ Γ(Y, W)] (hA : algebraMap ℂ Γ(Y, W) = rho f W) (σ : Γ(Y, W) →ₐ[ℂ] ℂ) :
    In (jpA hW hA σ) W := In_jp_of_isAffineOpen _ _ _
theorem eval_pointOfAlgHom (σ : Γ(Y, W) →ₐ[ℂ] ℂ) (b : Γ(Y, W)) : ev W b (jpA hW hA σ) = σ b := eval_pointOfRingHom _ _ _ _
def evB (y : ComplexPointsOver f) (h : In y W) : Γ(Y, W) →ₐ[ℂ] ℂ :=
  { evR y.1 W h with
    commutes' := fun c => by
      have := ev_rho (f := f) c h
      rw [ev_of _ h, ← hA] at this
      exact this }
theorem evalAlgHom_apply₂ (y : ComplexPointsOver f) (h : In y W) (b : Γ(Y, W)) : evB hA y h b = ev W b y := by
  rw [ev_of _ h]; rfl

variable [Algebra (MvPolynomial (Fin m) ℂ) Γ(Y, W)] [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) Γ(Y, W)]
  [IsDomain Γ(Y, W)] [FaithfulSMul (MvPolynomial (Fin m) ℂ) Γ(Y, W)]
  [Module.Finite (MvPolynomial (Fin m) ℂ) Γ(Y, W)]

include hW in
theorem dense_D (c : MvPolynomial (Fin m) ℂ) (hc : c ≠ 0) {y₁ : ComplexPointsOver f} (h₁ : In y₁ W) :
    y₁ ∈ closure {y : ComplexPointsOver f | ∃ h : In y W, eval (pt m (evB hA y h)) c ≠ 0} := by
  set σ₁ := evB hA y₁ h₁ with hσ₁
  obtain ⟨θ, hθ1, hθ2⟩ := sep (m := m) σ₁
  have hn : ∀ n : ℕ, ∃ σ : Γ(Y, W) →ₐ[ℂ] ℂ, eval (pt m σ) c ≠ 0 ∧ ‖pt m σ - pt m σ₁‖ < 1 / (n + 1 : ℝ) ∧
      ‖σ θ - σ₁ θ‖ < 1 / (n + 1 : ℝ) := fun n => near θ σ₁ c hc _ (by positivity)
  choose σ s1 s2 s3 using hn
  let g : Fin m → Γ(Y, W) := fun q => algebraMap (MvPolynomial (Fin m) ℂ) Γ(Y, W) (X q)
  let r : Fin m → ℝ := fun q => ‖pt m σ₁ q‖ + 1
  have hr : ∀ q, 0 ≤ r q := fun q => by positivity
  have hev : ∀ (y : ComplexPointsOver f) (h : In y W) (q : Fin m), ev W (g q) y = pt m (evB hA y h) q := fun y h q =>
    (evalAlgHom_apply₂ hA y h _).symm
  have hK := isCompact_K (f := f) hW g r fun b => by
    obtain ⟨C, D, hC, hb⟩ := growth (m := m) b
    refine ⟨C * (1 + ∑ q, r q) ^ D, fun y h h' => ?_⟩
    have h2 : ‖evB hA y h b‖ ≤ C * (1 + ‖pt m (evB hA y h)‖) ^ D := hb (evB hA y h)
    rw [evalAlgHom_apply₂] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ D) hC)
    have h3 : ‖pt m (evB hA y h)‖ ≤ ∑ q, r q := by
      refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun q _ => hr q)).2 fun q => ?_
      rw [← hev y h q]
      exact (h' q).trans (Finset.single_le_sum (f := r) (fun q _ => hr q) (Finset.mem_univ q))
    linarith
  let yn : ℕ → ComplexPointsOver f := fun n => jpA hW hA (σ n)
  have hy : ∀ n, In (yn n) W := fun n => pointOfAlgHom_mem hW hA (σ n)
  have he : ∀ n, evB hA (yn n) (hy n) = σ n := fun n => AlgHom.ext fun b => by
    rw [evalAlgHom_apply₂, eval_pointOfAlgHom]
  have hyK : ∀ n, yn n ∈ {y : ComplexPointsOver f | In y W ∧ ∀ q, ‖ev W (g q) y‖ ≤ r q} := fun n => ⟨hy n, fun q => by
    rw [hev _ (hy n), he]
    have h1 : ‖(pt m (σ n) - pt m σ₁) q‖ ≤ 1 := (norm_le_pi_norm _ q).trans ((s2 n).le.trans (by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith))
    have h2 : pt m (σ n) q = pt m σ₁ q + (pt m (σ n) - pt m σ₁) q := by simp
    rw [h2]
    exact (norm_add_le _ _).trans (by simpa [r] using h1)⟩
  let 𝓤 : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (𝓤 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨z, hzK, hz⟩ := hK.ultrafilter_le_nhds (𝓤.map yn)
    (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact Filter.univ_mem' hyK)
  have hz' : Tendsto yn 𝓤 (𝓝 z) := hz
  have hlim : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) 𝓤 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hpt : pt m (evB hA z hzK.1) = pt m σ₁ := funext fun q => by
    have t1 : Tendsto (fun n => ev W (g q) (yn n)) 𝓤 (𝓝 (ev W (g q) z)) :=
      (ev_cont (g q) hzK.1).tendsto.comp hz'
    have t2 : Tendsto (fun n => ev W (g q) (yn n)) 𝓤 (𝓝 (pt m σ₁ q)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
      rw [hev _ (hy n), he]
      exact (norm_le_pi_norm (pt m (σ n) - pt m σ₁) q).trans (s2 n).le
    rw [← hev z hzK.1 q]
    exact tendsto_nhds_unique t1 t2
  have hth : evB hA z hzK.1 θ = 1 := by
    have t1 : Tendsto (fun n => ev W θ (yn n)) 𝓤 (𝓝 (ev W θ z)) := (ev_cont θ hzK.1).tendsto.comp hz'
    have t2 : Tendsto (fun n => ev W θ (yn n)) 𝓤 (𝓝 (σ₁ θ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
      rw [← evalAlgHom_apply₂ hA _ (hy n), he]
      exact (s3 n).le
    rw [evalAlgHom_apply₂]
    exact (tendsto_nhds_unique t1 t2).trans hθ1
  have hzy : z = y₁ := by
    have := hθ2 _ hpt hth
    refine complexPointsOver_ext_of_ev_eq hW hzK.1 h₁ fun b => ?_
    rw [← evalAlgHom_apply₂ hA z hzK.1, this, hσ₁, evalAlgHom_apply₂]
  rw [← hzy]
  refine mem_closure_of_tendsto hz' (Filter.Eventually.of_forall fun n => ⟨hy n, ?_⟩)
  rw [he]
  exact s1 n
end
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.ExtensionOfPoints
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y : SmallScheme₄} {f : Y ⟶ Sp ℂ}

structure Fam (ω : Coc X) (a : Y ⟶ X) (m : ℕ) (S : ω.I → ComplexPointsOver f → ℂ) : Prop where
  tr : ∀ i i' (y : ComplexPointsOver f), In y (a ⁻¹ᵁ (ω.U i ⊓ ω.U i')) → S i y = ev _ (cc ω a i i') y ^ m * S i' y
  loc : ∀ i (y₀ : ComplexPointsOver f), In y₀ (PullbackCoverOpen ω a i) → IsLocallyHolomorphicAt (S i) y₀

theorem ext1 {A : Y.Opens} (hA : IsAffineOpen A) (v : Γ(Y, A)) (w : Γ(Y, Y.basicOpen v)) :
    ∃ (n : ℕ) (t : Γ(Y, A)), ∀ y : ComplexPointsOver f, In y (Y.basicOpen v) → ev A t y = ev A v y ^ n * ev _ w y := by
  obtain ⟨n, t, ht⟩ := exists_eq_pow_mul_of_isAffineOpen Y A hA v w
  refine ⟨n, t, fun y hy => ?_⟩
  have hyA := hy.mono (Y.basicOpen_le v)
  have h2 : Y.presheaf.map (homOfLE (Y.basicOpen_le v)).op t =
      (Y.presheaf.map (homOfLE (Y.basicOpen_le v)).op v) ^ n * w := ht
  have h3 := congrArg (fun q => ev _ q y) h2
  simp only [ev_mul _ _ hy, ev_pow _ _ hy, ev_res _ _ hy] at h3
  exact h3

theorem in_pre_inf {Z : SmallScheme₄} {a : Y ⟶ Z} {U V : Z.Opens} {y : ComplexPointsOver f} :
    In y (a ⁻¹ᵁ (U ⊓ V)) ↔ In y (a ⁻¹ᵁ U) ∧ In y (a ⁻¹ᵁ V) := by
  simp only [in_iff]; exact Iff.rfl

theorem exists_mem_pullbackCoverOpen (ω : Coc X) (a : Y ⟶ X) (y : ComplexPointsOver f) : ∃ i, In y (PullbackCoverOpen ω a i) := by
  have h : a (y.1 (IsLocalRing.closedPoint ℂ)) ∈ (⨆ i, ω.U i : X.Opens) := by
    rw [ω.cov]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 h
  exact ⟨i, (in_iff y _).2 hi⟩

variable {M m : ℕ} {pr : Y ⟶ PP ℂ M} {ω : Coc X} {a : Y ⟶ X} {S : ω.I → ComplexPointsOver f → ℂ}

theorem bound [IsFinite pr] [LocallyOfFiniteType f] [IsAffineHom a] (hsep : ∀ U V : Y.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))
    (hi : pr ≫ ProjSpace.π ℂ M = f) (fam : Fam ω a m S) (i₀ : ω.I) (l₀ : Fin (M + 1)) (b : Γ(Y, ChartPreimage pr l₀))
    (hD : Y.basicOpen b ≤ PullbackCoverOpen ω a i₀) :
    ∃ (E e : ℕ) (C : Fin (M + 1) → ℝ), ∀ l (y : ComplexPointsOver f), In y (Y.basicOpen b) → In y (ChartPreimage pr l) →
      (∀ q, ‖ev _ (uu pr l q) y‖ ≤ 1) → ‖ev _ b y ^ E * S i₀ y‖ ≤ C l * ‖ev _ (uu pr l₀ l) y‖ ^ e := by
  classical
  have hle : ∀ l, Y.basicOpen (uu pr l l₀) ≤ ChartPreimage pr l₀ := fun l => by
    rw [← chartPreimage_inf_eq_basicOpen hi]; exact inf_le_right
  have hA : ∀ l, ∃ (n : ℕ) (h : Γ(Y, ChartPreimage pr l)), ∀ y : ComplexPointsOver f, In y (ChartPreimage pr l) → In y (ChartPreimage pr l₀) →
      ev _ h y = ev _ (uu pr l l₀) y ^ n * ev _ b y := fun l => by
    obtain ⟨n, t, ht⟩ := ext1 (isAffineOpen_chartPreimage l) (uu pr l l₀) (Y.presheaf.map (homOfLE (hle l)).op b)
    refine ⟨n, t, fun y h1 h2 => ?_⟩
    have h3 : In y (Y.basicOpen (uu pr l l₀)) := (in_basicOpen _ h1).2 (eval_coordRatio_ne_zero hi h1 h2)
    rw [ht y h3, ev_res _ _ h3]
  choose n₁ h₁ hh₁ using hA
  set e := Finset.univ.sup n₁ + 1 with he
  have hn₁ : ∀ l, n₁ l < e := fun l => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ l))
  let h : ∀ l, Γ(Y, ChartPreimage pr l) := fun l => (uu pr l l₀) ^ (e - n₁ l) * h₁ l
  have hh : ∀ l (y : ComplexPointsOver f), In y (ChartPreimage pr l) → In y (ChartPreimage pr l₀) → ev _ (h l) y = ev _ (uu pr l l₀) y ^ e * ev _ b y := by
    intro l y h1 h2
    rw [ev_mul _ _ h1, ev_pow _ _ h1, hh₁ l y h1 h2, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hn₁ l).le]
  have hz : ∀ l (y : ComplexPointsOver f), In y (ChartPreimage pr l) → ¬ In y (ChartPreimage pr l₀) → ev _ (h l) y = 0 := by
    intro l y h1 h2
    have h3 : ev _ (uu pr l l₀) y = 0 := by
      by_contra h0
      exact h2 (ev_uu_mul_change_chart hi h1 h0).1
    rw [ev_mul _ _ h1, ev_pow _ _ h1, h3, zero_pow (Nat.sub_pos_of_lt (hn₁ l)).ne', zero_mul]
  have hDh : ∀ l (y : ComplexPointsOver f), In y (ChartPreimage pr l) → ev _ (h l) y ≠ 0 → In y (Y.basicOpen b) := by
    intro l y h1 h2
    by_cases h3 : In y (ChartPreimage pr l₀)
    · rw [hh l y h1 h3] at h2
      exact (in_basicOpen _ h3).2 (right_ne_zero_of_mul h2)
    · exact absurd (hz l y h1 h3) h2
  have hB : ∀ p : Fin (M + 1) × ω.I, ∃ (n : ℕ) (t : Γ(Y, PullbackCoverOpen ω a p.2 ⊓ ChartPreimage pr p.1)), ∀ y : ComplexPointsOver f,
      In y (PullbackCoverOpen ω a p.2 ⊓ ChartPreimage pr p.1) → ev _ (h p.1) y ≠ 0 →
      ev _ t y = ev _ (h p.1) y ^ n * ev _ (cc ω a i₀ p.2) y ^ m := by
    rintro ⟨l, i'⟩
    have hAff := hsep _ _ ((ω.aff i').preimage a) (isAffineOpen_chartPreimage (i := pr) l)
    set v : Γ(Y, PullbackCoverOpen ω a i' ⊓ ChartPreimage pr l) := Y.presheaf.map (homOfLE inf_le_right).op (h l) with hv
    have hle2 : Y.basicOpen v ≤ a ⁻¹ᵁ (ω.U i₀ ⊓ ω.U i') := opens_le_of_complexPoints (f := f) fun y hy => by
      have h1 := hy.mono (Y.basicOpen_le v)
      have h2 := (in_inf.1 h1).2
      have h3 := (in_basicOpen _ h1).1 hy
      rw [hv, ev_res _ _ h1] at h3
      exact in_pre_inf.2 ⟨(hDh l y h2 h3).mono hD, (in_inf.1 h1).1⟩
    obtain ⟨n, t, ht⟩ := ext1 hAff v (Y.presheaf.map (homOfLE hle2).op (cc ω a i₀ i' ^ m))
    refine ⟨n, t, fun y h1 h2 => ?_⟩
    have h3 : ev _ v y ≠ 0 := by rwa [hv, ev_res _ _ h1]
    have h4 := (in_basicOpen _ h1).2 h3
    rw [ht y h4, ev_res _ _ h4, ev_pow _ _ (h4.mono hle2), hv, ev_res _ _ h1]
  choose n₂ t₂ ht₂ using hB
  set E := Finset.univ.sup n₂ + 1 with hE
  have hn₂ : ∀ p, n₂ p < E := fun p => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ p))
  let res : ∀ l i', Γ(Y, ChartPreimage pr l) → Γ(Y, PullbackCoverOpen ω a i' ⊓ ChartPreimage pr l) := fun l i' g =>
    Y.presheaf.map (homOfLE inf_le_right).op g
  let t : ∀ l i', Γ(Y, PullbackCoverOpen ω a i' ⊓ ChartPreimage pr l) := fun l i' => (res l i' (h l)) ^ (E - n₂ (l, i')) * t₂ (l, i')
  let F : Fin (M + 1) → ComplexPointsOver f → ℂ := fun l y => if ev _ (h l) y ≠ 0 then ev _ (h l) y ^ E * S i₀ y else 0
  have hF : ∀ l i' (y : ComplexPointsOver f), In y (PullbackCoverOpen ω a i' ⊓ ChartPreimage pr l) → F l y = ev _ (t l i') y * S i' y := by
    intro l i' y h1
    have h2 := (in_inf.1 h1).2
    have e1 : ev _ (res l i' (h l)) y = ev _ (h l) y := ev_res _ _ h1
    by_cases h3 : ev _ (h l) y = 0
    · simp only [F, t, h3, ne_eq, not_true_eq_false, if_false]
      rw [ev_mul _ _ h1, ev_pow _ _ h1, e1, h3, zero_pow (Nat.sub_pos_of_lt (hn₂ (l, i'))).ne']
      simp
    · have h4 : In y (PullbackCoverOpen ω a i₀) := (hDh l y h2 h3).mono hD
      simp only [F, t, ne_eq, h3, not_false_eq_true, if_true]
      rw [ev_mul _ _ h1, ev_pow _ _ h1, e1, ht₂ (l, i') y h1 h3,
        fam.tr i₀ i' y (in_pre_inf.2 ⟨h4, (in_inf.1 h1).1⟩)]
      have e2 : ev _ (h l) y ^ E = ev _ (h l) y ^ (E - n₂ (l, i')) * ev _ (h l) y ^ n₂ (l, i') := by
        rw [← pow_add, Nat.sub_add_cancel (hn₂ (l, i')).le]
      rw [e2]
      ring
  have hcont : ∀ l (y : ComplexPointsOver f), In y (ChartPreimage pr l) → ContinuousAt (F l) y := by
    intro l y h1
    obtain ⟨i', h2⟩ := exists_mem_pullbackCoverOpen ω a y
    have h3 : In y (PullbackCoverOpen ω a i' ⊓ ChartPreimage pr l) := in_inf.2 ⟨h2, h1⟩
    have h4 : ContinuousAt (fun z => ev _ (t l i') z * S i' z) y :=
      (ev_cont _ h3).mul (fam.loc i' y h2).cont
    exact (continuousAt_congr ((ev_in h3).mono fun z hz => hF l i' z hz)).2 h4
  have hK : ∀ l, ∃ C : ℝ, ∀ y ∈ {y : ComplexPointsOver f | In y (ChartPreimage pr l) ∧ ∀ q, ‖ev _ (uu pr l q) y‖ ≤ 1}, ‖F l y‖ ≤ C := fun l =>
    (isCompact_K (isAffineOpen_chartPreimage l) (uu pr l) (fun _ => 1) (bdd_K hi l)).exists_bound_of_continuousOn
      fun y hy => (hcont l y hy.1).continuousWithinAt
  choose C hC using hK
  refine ⟨E, e * E, C, fun l y h1 h2 h3 => ?_⟩
  have h4 : In y (ChartPreimage pr l₀) := h1.mono (Y.basicOpen_le b)
  have h5 : ev _ (uu pr l l₀) y ≠ 0 := eval_coordRatio_ne_zero hi h2 h4
  have h6 := (ev_uu_mul_change_chart hi h2 h5).2 l
  rw [ev_uu_self hi h2] at h6
  have hb0 : ev _ b y ≠ 0 := (in_basicOpen _ h4).1 h1
  have h7 : ev _ (h l) y ≠ 0 := by
    rw [hh l y h2 h4]
    exact mul_ne_zero (pow_ne_zero _ h5) hb0
  have h8 := hC l y ⟨h2, h3⟩
  simp only [F, ne_eq, h7, not_false_eq_true, if_true] at h8
  rw [hh l y h2 h4] at h8
  set u := ev _ (uu pr l l₀) y
  set u' := ev _ (uu pr l₀ l) y
  have h9 : ev _ b y ^ E * S i₀ y = (u' ^ (e * E)) * ((u ^ e * ev _ b y) ^ E * S i₀ y) := by
    have key : u' ^ (e * E) * u ^ (e * E) = 1 := by rw [← mul_pow, h6, one_pow]
    calc ev _ b y ^ E * S i₀ y = (u' ^ (e * E) * u ^ (e * E)) * (ev _ b y ^ E * S i₀ y) := by
          rw [key, one_mul]
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  rw [h9, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right h8 (by positivity)
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial Opposite
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.ExtensionOfPoints
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y : SmallScheme₄} {f : Y ⟶ Sp ℂ} {M m : ℕ} {pr : Y ⟶ PP ℂ M} {ω : Coc X} {a : Y ⟶ X}
  {S : ω.I → ComplexPointsOver f → ℂ}

theorem reg [IsFinite pr] [LocallyOfFiniteType f] [IsAffineHom a] (hs : Smooth f)
    (hsep : ∀ U V : Y.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))
    (hi : pr ≫ ProjSpace.π ℂ M = f) (fam : Fam ω a m S) (i₀ : ω.I) {y₀ : ComplexPointsOver f} (h₀ : In y₀ (PullbackCoverOpen ω a i₀)) :
    ∃ (U : Y.Opens) (φ : Γ(Y, U)), In y₀ U ∧ U ≤ PullbackCoverOpen ω a i₀ ∧ ∀ y : ComplexPointsOver f, In y U → S i₀ y = ev U φ y := by
  obtain ⟨l₀, h₁, -⟩ := exists_K hi y₀
  obtain ⟨b, hb1, hb2, dom, ic⟩ := exists_normal hs (isAffineOpen_chartPreimage l₀) h₁ h₀
  obtain ⟨E, e, C, hB⟩ := bound hsep hi fam i₀ l₀ b hb2
  set D := Y.basicOpen b with hDdef
  have hDa : IsAffineOpen D := (isAffineOpen_chartPreimage l₀).basicOpen b
  have hDl : D ≤ ChartPreimage pr l₀ := Y.basicOpen_le b
  let := algOn f D
  have hA : algebraMap ℂ Γ(Y, D) = rho f D := rfl
  have sm : Algebra.Smooth ℂ Γ(Y, D) := rho_smooth hs hDa
  obtain ⟨s, x, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ Γ(Y, D)
  let : Algebra (MvPolynomial (Fin s) ℂ) Γ(Y, D) := x.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin s) ℂ) Γ(Y, D) :=
    IsScalarTower.of_algebraMap_eq fun z => (x.commutes z).symm
  have : FaithfulSMul (MvPolynomial (Fin s) ℂ) Γ(Y, D) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Module.Finite (MvPolynomial (Fin s) ℂ) Γ(Y, D) := hfin
  let bD : Γ(Y, D) := Y.presheaf.map (homOfLE hDl).op b
  have hbD : ∀ y : ComplexPointsOver f, In y D → ev D bD y = ev _ b y := fun y hy => ev_res _ _ hy
  let F : (Γ(Y, D) →ₐ[ℂ] ℂ) → ℂ := fun σ => σ bD ^ E * S i₀ (jpA hDa hA σ)
  let ul : Fin (M + 1) → Γ(Y, D) := fun l => Y.presheaf.map (homOfLE hDl).op (uu pr l₀ l)
  have hPG : HasPolynomialGrowth₄ (pt s : (Γ(Y, D) →ₐ[ℂ] ℂ) → Fin s → ℂ) fun σ => ∑ l, |C l| * ‖σ (ul l)‖ ^ e :=
    HasPolynomialGrowth₄.sum _ _ fun l _ => (HasPolynomialGrowth₄.const _ _).mul ((growth (ul l)).pow (fun _ => norm_nonneg _) e)
      fun _ => by positivity
  obtain ⟨Cg, Dg, hCg, hg⟩ := hPG
  have hbd : ∀ σ, ‖F σ‖ ≤ Cg * (1 + ‖pt s σ‖) ^ Dg := fun σ => by
    refine le_trans ?_ (hg σ)
    have hz := pointOfAlgHom_mem hDa hA σ
    obtain ⟨l, h2, h3⟩ := exists_K hi (jpA hDa hA σ)
    have h4 := hB l _ hz h2 h3
    have e1 : ev _ b (jpA hDa hA σ) = σ bD := by rw [← hbD _ hz, eval_pointOfAlgHom]
    have e2 : ev _ (uu pr l₀ l) (jpA hDa hA σ) = σ (ul l) := by
      rw [← ev_res hDl _ hz, eval_pointOfAlgHom]
    rw [e1, e2] at h4
    refine h4.trans (le_trans ?_ (Finset.single_le_sum (f := fun l => |C l| * ‖σ (ul l)‖ ^ e)
      (fun _ _ => by positivity) (Finset.mem_univ l)))
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hol : ∀ (U : Set (Fin s → ℂ)) (q : (Fin s → ℂ) → (Γ(Y, D) →ₐ[ℂ] ℂ)), IsOpen U →
      (∀ a ∈ U, pt s (q a) = a) → (∀ b, DifferentiableOn ℂ (fun a => q a b) U) →
      DifferentiableOn ℂ (fun a => F (q a)) U := fun U q hU _ h3 a₀ ha₀ => by
    refine DifferentiableAt.differentiableWithinAt ?_
    have hd : ∀ b : Γ(Y, D), DifferentiableAt ℂ (fun a => ev D b (jpA hDa hA (q a))) a₀ := fun b => by
      simp only [eval_pointOfAlgHom]
      exact (h3 b).differentiableAt (hU.mem_nhds ha₀)
    have h4 : DifferentiableAt ℂ (fun a => S i₀ (jpA hDa hA (q a))) a₀ :=
      IsLocallyHolomorphicAt.diff (fam.loc i₀ _ ((pointOfAlgHom_mem hDa hA (q a₀)).mono hb2)) hDa
        (Eventually.of_forall fun a => pointOfAlgHom_mem hDa hA (q a)) hd
    have h5 : DifferentiableAt ℂ (fun a => q a bD) a₀ := (h3 bD).differentiableAt (hU.mem_nhds ha₀)
    exact (h5.fun_pow E).fun_mul h4
  obtain ⟨b', c, hc, hv⟩ := holReg' (m := s) F Cg Dg hbd hol
  have hjp : ∀ (y : ComplexPointsOver f) (h : In y D), jpA hDa hA (evB hA y h) = y := fun y h =>
    complexPointsOver_ext_of_ev_eq hDa (pointOfAlgHom_mem hDa hA _) h fun b => by rw [eval_pointOfAlgHom, evalAlgHom_apply₂]
  have hall : ∀ y : ComplexPointsOver f, In y D → ev D bD y ^ E * S i₀ y = ev D b' y := by
    intro y₁ h1
    by_contra hne
    have hcont : ContinuousAt (fun y => ev D bD y ^ E * S i₀ y - ev D b' y) y₁ :=
      (((ev_cont bD h1).pow E).mul (fam.loc i₀ _ (h1.mono hb2)).cont).sub (ev_cont b' h1)
    have h2 := hcont.eventually_ne (sub_ne_zero.2 hne)
    have h3 := mem_closure_iff_frequently.1 (dense_D hDa hA c hc h1)
    obtain ⟨y, hy1, ⟨hy2, hy3⟩⟩ := (h2.and_frequently h3).exists
    apply hy1
    have h4 := hv (evB hA y hy2) hy3
    simp only [F, hjp, evalAlgHom_apply₂] at h4
    exact sub_eq_zero.2 h4
  have := (isAffineOpen_chartPreimage l₀).isLocalization_basicOpen b
  obtain ⟨⟨w, hw⟩⟩ : Nonempty {w : Γ(Y, D) // bD * w = 1} := by
    obtain ⟨w, hw⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, D)) b).exists_right_inv
    exact ⟨⟨w, hw⟩⟩
  refine ⟨D, b' * w ^ E, hb1, hb2, fun y hy => ?_⟩
  have h1 : ev D bD y * ev D w y = 1 := by rw [← ev_mul _ _ hy, hw, ev_one hy]
  rw [ev_mul _ _ hy, ev_pow _ _ hy, ← hall y hy]
  have h2 : (ev D bD y * ev D w y) ^ E = 1 := by rw [h1, one_pow]
  rw [mul_pow] at h2
  calc S i₀ y = (ev D bD y ^ E * ev D w y ^ E) * S i₀ y := by rw [h2, one_mul]
    _ = _ := by ring

theorem isReduced_of_smooth (hs : Smooth f) : IsReduced Y := by
  have : ∀ x : Y, _root_.IsReduced (Y.presheaf.stalk x) := fun x => by
    obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
    let := algOn f W
    have sm : Algebra.Smooth ℂ Γ(Y, W) := rho_smooth hs hW
    let := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hx⟩ : W)
    have := hW.isLocalization_stalk ⟨x, hx⟩
    have := (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime ℂ Γ(Y, W)
      (hW.primeIdealOf ⟨x, hx⟩).asIdeal (Y.presheaf.stalk x)).1
    infer_instance
  exact isReduced_of_isReduced_stalk Y

theorem ext_ev [LocallyOfFiniteType f] [IsReduced Y] {U : Y.Opens} {φ ψ : Γ(Y, U)}
    (h : ∀ y : ComplexPointsOver f, In y U → ev U φ y = ev U ψ y) : φ = ψ := by
  have h1 : Y.basicOpen (φ - ψ) ≤ ⊥ := opens_le_of_complexPoints (f := f) fun y hy => by
    have hU := hy.mono (Y.basicOpen_le _)
    have h2 := (in_basicOpen _ hU).1 hy
    have h3 : ev U (φ - ψ) y = ev U φ y - ev U ψ y := by
      simp only [ev_of _ hU]
      exact map_sub (evR y.1 U hU) φ ψ
    rw [h3, h y hU, sub_self] at h2
    exact absurd rfl h2
  exact sub_eq_zero.1 ((basicOpen_eq_bot_iff _).1 (le_bot_iff.1 h1))

theorem sect [IsFinite pr] [LocallyOfFiniteType f] [IsAffineHom a] (hs : Smooth f)
    (hsep : ∀ U V : Y.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))
    (hi : pr ≫ ProjSpace.π ℂ M = f) (fam : Fam ω a m S) (i₀ : ω.I) :
    ∃ φ : Γ(Y, PullbackCoverOpen ω a i₀), ∀ y : ComplexPointsOver f, In y (PullbackCoverOpen ω a i₀) → S i₀ y = ev _ φ y := by
  have := isReduced_of_smooth hs
  have hr := fun y : {y : ComplexPointsOver f // In y (PullbackCoverOpen ω a i₀)} => reg hs hsep hi fam i₀ y.2
  choose U φ h1 h2 h3 using hr
  have hc : PullbackCoverOpen ω a i₀ ≤ iSup U := opens_le_of_complexPoints (f := f) fun y hy => in_iSup.2 ⟨⟨y, hy⟩, h1 ⟨y, hy⟩⟩
  obtain ⟨s, hs1⟩ : ∃ s : Γ(Y, PullbackCoverOpen ω a i₀), ∀ y, Y.presheaf.map (homOfLE (h2 y)).op s = φ y :=
    (Y.sheaf.existsUnique_gluing' U (PullbackCoverOpen ω a i₀) (fun y => homOfLE (h2 y)) hc φ
    (fun y y' => ext_ev (f := f) fun z hz => by
      have a1 := in_inf.1 hz
      change ev _ (Y.presheaf.map (homOfLE inf_le_left).op (φ y)) z =
        ev _ (Y.presheaf.map (homOfLE inf_le_right).op (φ y')) z
      rw [ev_res _ _ hz, ev_res _ _ hz, ← h3 y z a1.1, ← h3 y' z a1.2])).exists
  refine ⟨s, fun y hy => ?_⟩
  rw [h3 ⟨y, hy⟩ y (h1 _), ← hs1 ⟨y, hy⟩, ev_res _ _ (h1 _)]
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial Opposite
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues
variable {Y : SmallScheme₄} {f : Y ⟶ Sp ℂ} {T : Type} [CommRing T]

theorem ι_appLE (W : Y.Opens) : W.ι.appLE W ⊤ (by intro p _; exact p.2) = W.topIso.inv := by
  simp [Scheme.Opens.topIso_inv, Scheme.Hom.appLE]
  exact (Y.presheaf.map_comp _ _).symm

theorem top_le_ι (W : Y.Opens) (x : Sp T ⟶ W.toScheme) : ⊤ ≤ (x ≫ W.ι) ⁻¹ᵁ W := by
  intro p _
  change (x ≫ W.ι) p ∈ W
  rw [Scheme.Hom.comp_apply]
  exact (x p).2

theorem toSpecΓ_pt (W : Y.Opens) (x : Sp T ⟶ W.toScheme) :
    x ≫ W.toSpecΓ = spm (evR (x ≫ W.ι) W (top_le_ι W x)) := by
  have e1 := Scheme.Hom.appLE_comp_appLE x W.ι W ⊤ ⊤ (by intro p _; exact p.2) le_top
  rw [ι_appLE] at e1
  have e2 : x.appLE ⊤ ⊤ le_top = x.appTop := Scheme.Hom.appLE_eq_app _
  rw [e2] at e1
  change _ = Spec.map ((x ≫ W.ι).appLE W ⊤ (top_le_ι W x) ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).hom)
  rw [← e1, Scheme.Opens.toSpecΓ, Scheme.toSpecΓ_naturality_assoc, Spec.map_comp, Spec.map_comp,
    SpecMap_ΓSpecIso_hom]

theorem toSpecΓ_f (W : Y.Opens) : W.toSpecΓ ≫ spm (rho f W) = W.ι ≫ f := by
  have e1 := Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top W
  have e2 : spm (rho f W) = Spec.map (Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op) ≫ spm (rho f ⊤) := by
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact (rho_res le_top c).symm
  have e3 : Y.toSpecΓ ≫ spm (rho f ⊤) = f := by
    have e4 : spm (rho f ⊤) = Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
      have e5 : f.appLE ⊤ ⊤ le_top = f.appTop := Scheme.Hom.appLE_eq_app _
      rw [← Spec.map_comp, ← e5]
      rfl
    rw [e4, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  rw [e2, ← Category.assoc, e1, Category.assoc, e3]

theorem top_le_basicOpen (x : Sp T ⟶ Y) {U : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (φ : Γ(Y, U))
    (hu : IsUnit (evR x U h φ)) : ⊤ ≤ x ⁻¹ᵁ Y.basicOpen φ := by
  have e1 := Scheme.basicOpen_appLE x ⊤ U h φ
  rw [top_inf_eq] at e1
  rw [← e1]
  have hu' : IsUnit (x.appLE U ⊤ h φ) := by
    have h2 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of T)) (x.appLE U ⊤ h φ)
    rw [← h2]
    exact hu.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom
  rw [Scheme.basicOpen_of_isUnit _ hu']

theorem inj_of_closed {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [JacobsonSpace A] [T0Space A]
    {p : A → B} (hc : Continuous p) (hcl : IsClosedMap p)
    (hi : ∀ a ∈ closedPoints A, ∀ b ∈ closedPoints A, p a = p b → a = b) : Function.Injective p := by
  have key : ∀ a b, p a = p b → closure {a} ⊆ closure {b} := by
    intro a b e
    have hS : IsLocallyClosed (closure {a} : Set A) := isClosed_closure.isLocallyClosed
    have h1 := JacobsonSpace.closure_inter_closedPoints_eq_closure hS
    rw [closure_closure] at h1
    rw [← h1]
    refine closure_minimal ?_ isClosed_closure
    rintro c ⟨hca, hc'⟩
    have hcb : p c ∈ p '' closure {b} := by
      have h2 : p '' closure {a} ⊆ p '' closure {b} := by
        have h3 : p '' closure {b} = closure (p '' {b}) :=
          (hcl.closure_image_eq_of_continuous hc _).symm
        have h4 : p '' closure {a} = closure (p '' {a}) :=
          (hcl.closure_image_eq_of_continuous hc _).symm
        rw [h3, h4, Set.image_singleton, Set.image_singleton, e]
      exact h2 ⟨c, hca, rfl⟩
    obtain ⟨d, hd, hdc⟩ := hcb
    have hpc : IsClosed ({p c} : Set B) := by simpa using hcl _ hc'
    have hF : IsClosed (closure {b} ∩ p ⁻¹' {p c}) := isClosed_closure.inter (hpc.preimage hc)
    have h5 := JacobsonSpace.closure_inter_closedPoints_eq_closure hF.isLocallyClosed
    have h6 : (closure ((closure {b} ∩ p ⁻¹' {p c}) ∩ closedPoints A)).Nonempty := by
      rw [h5]
      exact ⟨d, subset_closure ⟨hd, hdc⟩⟩
    rw [closure_nonempty_iff] at h6
    obtain ⟨c', ⟨hc1, hc2⟩, hc3⟩ := h6
    have h7 := hi c hc' c' hc3 hc2.symm
    rw [h7]
    exact hc1
  intro a b e
  exact (specializes_iff_closure_subset.2 (key b a e.symm)).antisymm
    (specializes_iff_closure_subset.2 (key a b e)) |>.eq
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial Opposite
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues
variable {Y : SmallScheme₄} {f : Y ⟶ Sp ℂ} {κ : Type} {W : Y.Opens} (g : κ → Γ(Y, W))

def phi (f : Y ⟶ Sp ℂ) (g : κ → Γ(Y, W)) : MvPolynomial κ ℂ →+* Γ(Y, W) := MvPolynomial.eval₂Hom (rho f W) g
def pW (f : Y ⟶ Sp ℂ) (g : κ → Γ(Y, W)) : W.toScheme ⟶ Sp (MvPolynomial κ ℂ) := W.toSpecΓ ≫ spm (phi f g)
abbrev c0 (κ : Type) : Sp (MvPolynomial κ ℂ) ⟶ Sp ℂ := spm (algebraMap ℂ (MvPolynomial κ ℂ))

theorem comp_pW_eq_spm {T : Type} [CommRing T] (x : Sp T ⟶ W.toScheme) :
    x ≫ pW f g = spm ((evR (x ≫ W.ι) W (top_le_ι W x)).comp (phi f g)) := by
  rw [pW, ← Category.assoc, toSpecΓ_pt, ← Spec.map_comp]
  rfl

theorem pW_comp_c0 : pW f g ≫ c0 κ = W.ι ≫ f := by
  rw [pW, Category.assoc, ← toSpecΓ_f, ← Spec.map_comp]
  congr 2
  ext c
  exact MvPolynomial.eval₂_C _ _ c

theorem eq_of_spectrumMap_eq {A B : Type} [CommRing A] [CommRing B] {u v : A →+* B} (h : spm u = spm v) : u = v := by
  have := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom this
theorem specMap_comp_specMap₂ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (u : A →+* B) (v : B →+* C) :
    spm v ≫ spm u = spm (v.comp u) := by
  rw [← Spec.map_comp]; rfl
theorem evalAt_congr {T : Type} [CommRing T] {x x' : Sp T ⟶ Y} (e : x = x') {U : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U)
    (h' : ⊤ ≤ x' ⁻¹ᵁ U) (s : Γ(Y, U)) : evalAt x U h s = evalAt x' U h' s := by
  subst e; rfl

theorem p_val [UniversallyClosed f] {Λ : Type} (D : Λ → Y.Opens) (hD : ⨆ α, D α = ⊤) (θ : ∀ α, Γ(Y, D α))
    (k : Λ → κ)
    (h1 : ∀ α, Y.presheaf.map (homOfLE inf_le_left).op (θ α) *
      Y.presheaf.map (homOfLE inf_le_right).op (g (k α)) = (1 : Γ(Y, D α ⊓ W)))
    (h2 : ∀ α, Y.basicOpen (θ α) ≤ W) : ValuativeCriterion.Existence (pW f g) := by
  intro S
  have hfE : ValuativeCriterion.Existence f := by
    have : (ValuativeCriterion.Existence ⊓ @QuasiCompact) f := by
      rw [← UniversallyClosed.eq_valuativeCriterion]
      exact ‹UniversallyClosed f›
    exact this.1
  let S' : ValuativeCommSq f :=
    { R := S.R, K := S.K, i₁ := S.i₁ ≫ W.ι, i₂ := S.i₂ ≫ c0 κ
      commSq := ⟨by
        rw [Category.assoc, ← pW_comp_c0 g, ← Category.assoc, S.commSq.w, Category.assoc]⟩ }
  obtain ⟨⟨L⟩⟩ := hfE S'
  obtain ⟨ℓ, hl, hr⟩ := L
  have hl' : spm (algebraMap S.R S.K) ≫ ℓ = S.i₁ ≫ W.ι := hl
  obtain ⟨ψ, hψ⟩ : ∃ ψ : MvPolynomial κ ℂ →+* S.R, S.i₂ = spm ψ :=
    ⟨(Spec.preimage S.i₂).hom, (Spec.map_preimage _).symm⟩
  have hmem : ℓ (IsLocalRing.closedPoint S.R) ∈ (⨆ α, D α : Y.Opens) := by rw [hD]; trivial
  obtain ⟨α, hα⟩ := TopologicalSpace.Opens.mem_iSup.1 hmem
  have h₁ : ⊤ ≤ ℓ ⁻¹ᵁ D α := fun p _ => by
    have hs : p ⤳ IsLocalRing.closedPoint S.R := IsLocalRing.specializes_closedPoint p
    exact (hs.map ℓ.continuous).mem_open (D α).isOpen hα
  have hqW : ⊤ ≤ (S.i₁ ≫ W.ι) ⁻¹ᵁ W := top_le_ι W S.i₁
  have hqD : ⊤ ≤ (S.i₁ ≫ W.ι) ⁻¹ᵁ D α := by
    rw [← hl']
    intro p _
    change (spm (algebraMap S.R S.K) ≫ ℓ) p ∈ D α
    rw [Scheme.Hom.comp_apply]
    exact h₁ (Set.mem_univ _)
  have hqDW : ⊤ ≤ (S.i₁ ≫ W.ι) ⁻¹ᵁ (D α ⊓ W) := fun p h => ⟨hqD h, hqW h⟩
  have e1 : evalAt _ (D α) hqD (θ α) * evalAt _ W hqW (g (k α)) = 1 := by
    have h4 := congrArg (evalAt _ (D α ⊓ W) hqDW) (h1 α)
    rw [evalAt_mul, evalAt_res _ _ _ hqD, evalAt_res _ _ _ hqW] at h4
    rw [h4]
    exact map_one (evR _ _ hqDW)
  have e2 : evalAt _ (D α) hqD (θ α) = algebraMap S.R S.K (evR ℓ (D α) h₁ (θ α)) := by
    have h' : ⊤ ≤ (spm (algebraMap S.R S.K) ≫ ℓ) ⁻¹ᵁ D α := hl' ▸ hqD
    rw [evalAt_congr hl'.symm hqD h']
    exact evalAt_spm_comp _ _ _ h₁ h' _
  have hw := S.commSq.w
  have e3 : algebraMap S.R S.K (ψ (X (k α))) = evalAt _ W hqW (g (k α)) := by
    have h3 := hw
    rw [comp_pW_eq_spm, hψ, specMap_comp_specMap₂] at h3
    have h5 := congrArg (fun u => u (X (k α))) (eq_of_spectrumMap_eq h3)
    simp only [RingHom.comp_apply, phi, coe_eval₂Hom, eval₂_X] at h5
    exact h5.symm
  have e4 : evR ℓ (D α) h₁ (θ α) * ψ (X (k α)) = 1 :=
    IsFractionRing.injective S.R S.K (by rw [map_mul, ← e2, e3, e1, map_one])
  have hu : IsUnit (evR ℓ (D α) h₁ (θ α)) := IsUnit.of_mul_eq_one _ e4
  have h3 : ⊤ ≤ ℓ ⁻¹ᵁ W := (top_le_basicOpen ℓ h₁ (θ α) hu).trans (ℓ.preimage_mono (h2 α))
  have hrange : Set.range ℓ ⊆ Set.range W.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact h3 (Set.mem_univ p)
  have hℓ' := IsOpenImmersion.lift_fac W.ι ℓ hrange
  set ℓ' := IsOpenImmersion.lift W.ι ℓ hrange
  have fl : spm (algebraMap S.R S.K) ≫ ℓ' = S.i₁ := by
    rw [← cancel_mono W.ι, Category.assoc, hℓ', hl']
  have fr : ℓ' ≫ pW f g = S.i₂ := by
    have h4 : spm (algebraMap S.R S.K) ≫ ℓ' ≫ pW f g = spm (algebraMap S.R S.K) ≫ S.i₂ := by
      rw [← Category.assoc, fl]
      exact hw
    rw [comp_pW_eq_spm, hψ, specMap_comp_specMap₂, specMap_comp_specMap₂] at h4
    rw [comp_pW_eq_spm, hψ]
    congr 2
    exact RingHom.ext fun r => IsFractionRing.injective S.R S.K (congrArg (fun u => u r) (eq_of_spectrumMap_eq h4))
  exact ⟨⟨⟨ℓ', fl, fr⟩⟩⟩
theorem phi_X (c : κ) : phi f g (X c) = g c := eval₂_X _ _ _

theorem pts_eq {xa xb : Sp ℂ ⟶ W.toScheme} (ca : xa ≫ W.ι ≫ f = 𝟙 _) (cb : xb ≫ W.ι ≫ f = 𝟙 _)
    (e : xa ≫ pW f g = xb ≫ pW f g)
    (hinj : ∀ y y' : ComplexPointsOver f, In y W → In y' W → (∀ c, ev W (g c) y = ev W (g c) y') → y = y') : xa = xb := by
  rw [comp_pW_eq_spm, comp_pW_eq_spm] at e
  have e2 := eq_of_spectrumMap_eq e
  have ia : In (⟨xa ≫ W.ι, by rw [Category.assoc]; exact ca⟩ : ComplexPointsOver f) W := top_le_ι W xa
  have ib : In (⟨xb ≫ W.ι, by rw [Category.assoc]; exact cb⟩ : ComplexPointsOver f) W := top_le_ι W xb
  have e4 := hinj _ _ ia ib fun c => by
    have h3 := RingHom.congr_fun e2 (X c)
    simp only [RingHom.comp_apply] at h3
    rw [phi_X] at h3
    rw [ev_of _ ia, ev_of _ ib]
    exact h3
  exact (cancel_mono W.ι).1 (congrArg Subtype.val e4)

theorem aff_of [Finite κ] [IsSeparated f] [UniversallyClosed f] [LocallyOfFiniteType f]
    [TopologicalSpace.NoetherianSpace Y] {Λ : Type} (D : Λ → Y.Opens) (hD : ⨆ α, D α = ⊤) (θ : ∀ α, Γ(Y, D α))
    (k : Λ → κ)
    (h1 : ∀ α, Y.presheaf.map (homOfLE inf_le_left).op (θ α) *
      Y.presheaf.map (homOfLE inf_le_right).op (g (k α)) = (1 : Γ(Y, D α ⊓ W)))
    (h2 : ∀ α, Y.basicOpen (θ α) ≤ W)
    (hinj : ∀ y y' : ComplexPointsOver f, In y W → In y' W → (∀ c, ev W (g c) y = ev W (g c) y') → y = y') :
    IsAffineOpen W := by
  have hv := p_val (f := f) g D hD θ k h1 h2
  have hc0 : LocallyOfFiniteType (c0 κ) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have hLFT : LocallyOfFiniteType (pW f g) := by
    have : LocallyOfFiniteType (pW f g ≫ c0 κ) := by rw [pW_comp_c0]; infer_instance
    exact locallyOfFiniteType_of_comp _ (c0 κ)
  have hSep : IsSeparated (pW f g) := by
    have : IsSeparated (pW f g ≫ c0 κ) := by rw [pW_comp_c0]; infer_instance
    exact IsSeparated.of_comp _ (c0 κ)
  have hNS : TopologicalSpace.NoetherianSpace W.toScheme := TopologicalSpace.NoetherianSpace.set (W : Set Y)
  have hUC : UniversallyClosed (pW f g) := UniversallyClosed.of_valuativeCriterion _ hv
  have hPr : IsProper (pW f g) := {}
  have hJ : JacobsonSpace W.toScheme := LocallyOfFiniteType.jacobsonSpace (W.ι ≫ f)
  have key : ∀ a ∈ closedPoints W.toScheme, ∀ b ∈ closedPoints W.toScheme, pW f g a = pW f g b → a = b := by
    intro a ha b hb e
    have ca := pointOfClosedPoint_comp (W.ι ≫ f) a ha
    have cb := pointOfClosedPoint_comp (W.ι ≫ f) b hb
    have pa := pointOfClosedPoint_apply (W.ι ≫ f) a ha
    have pb := pointOfClosedPoint_apply (W.ι ≫ f) b hb
    have u1 : ∀ (x : Sp ℂ ⟶ W.toScheme) (p : ↥(Sp ℂ)), (x ≫ pW f g) p = pW f g (x p) := fun x p =>
      Scheme.Hom.comp_apply _ _ _
    have e5 := pts_eq g ca cb (ext_of_apply_closedPoint_eq (c0 κ)
      (by rw [Category.assoc, pW_comp_c0]; exact ca) (by rw [Category.assoc, pW_comp_c0]; exact cb)
      ((u1 _ _).trans ((congrArg _ (pa _)).trans (e.trans ((congrArg _ (pb _)).symm.trans (u1 _ _).symm))))) hinj
    rw [← pa (IsLocalRing.closedPoint ℂ), ← pb (IsLocalRing.closedPoint ℂ), e5]
  have hinj' := inj_of_closed (pW f g).continuous (pW f g).isClosedMap key
  have hQF : LocallyQuasiFinite (pW f g) := LocallyQuasiFinite.of_injective hinj'
  have hFin : IsFinite (pW f g) := IsFinite.of_isProper_of_locallyQuasiFinite (pW f g)
  have : IsAffine W.toScheme := isAffine_of_isAffineHom (pW f g)
  exact this
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial Opposite
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.ExtensionOfPoints
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y : SmallScheme₄} {f : Y ⟶ Sp ℂ} {N M m : ℕ} {pr : Y ⟶ PP ℂ M} {ω : Coc X} {a : Y ⟶ X} {P : Per f N}

def PowerSections (ω : Coc X) (a : Y ⟶ X) (m : ℕ) : Set (∀ i, Γ(Y, PullbackCoverOpen ω a i)) := {s | ω.Sec a m s}

theorem sc_mul (m m' : ℕ) (s s' : ∀ i, Γ(Y, PullbackCoverOpen ω a i)) (h : s ∈ PowerSections ω a m) (h' : s' ∈ PowerSections ω a m') :
    s * s' ∈ PowerSections ω a (m + m') := fun i j => by
  simp only [Pi.mul_apply, map_mul]
  rw [h i j, h' i j, pow_add]
  ring

theorem cc_ne (i i' : ω.I) {y : ComplexPointsOver f} (h : In y (a ⁻¹ᵁ (ω.U i ⊓ ω.U i'))) : ev _ (cc ω a i i') y ≠ 0 := by
  rw [ev_of _ h]
  exact (((ω.c i i').isUnit.map (a.app (ω.U i ⊓ ω.U i')).hom).map (evR y.1 _ h)).ne_zero

theorem sec_ev {s : ∀ i, Γ(Y, PullbackCoverOpen ω a i)} (hs : s ∈ PowerSections ω a m) (i i' : ω.I) {y : ComplexPointsOver f}
    (h : In y (PullbackCoverOpen ω a i)) (h' : In y (PullbackCoverOpen ω a i')) :
    ev _ (s i) y = ev _ (cc ω a i i') y ^ m * ev _ (s i') y := by
  have hy : In y (a ⁻¹ᵁ (ω.U i ⊓ ω.U i')) := in_pre_inf.2 ⟨h, h'⟩
  have h1 := congrArg (fun q => ev _ q y) (hs i i')
  simp only [ev_mul _ _ hy, ev_pow _ _ hy, ev_res _ _ hy] at h1
  exact h1

theorem sec_ne {s : ∀ i, Γ(Y, PullbackCoverOpen ω a i)} (hs : s ∈ PowerSections ω a m) (i i' : ω.I) {y : ComplexPointsOver f}
    (h : In y (PullbackCoverOpen ω a i)) (h' : In y (PullbackCoverOpen ω a i')) (h0 : ev _ (s i) y ≠ 0) : ev _ (s i') y ≠ 0 := by
  rw [sec_ev hs i i' h h'] at h0
  exact right_ne_zero_of_mul h0

theorem sec_z {s : ∀ i, Γ(Y, PullbackCoverOpen ω a i)} (hs : s ∈ PowerSections ω a m) (i i' : ω.I) {y : ComplexPointsOver f}
    (h : In y (PullbackCoverOpen ω a i)) (h' : In y (PullbackCoverOpen ω a i')) (h0 : ev _ (s i) y = 0) : ev _ (s i') y = 0 := by
  by_contra h1
  exact sec_ne hs i' i h' h h1 h0

section
variable [IsFinite pr] [LocallyOfFiniteType f] [IsAffineHom a] {n : ℕ}
  (hs : SmoothOfRelativeDimension n f)
  (hsep : ∀ U V : Y.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))
  (hi : pr ≫ ProjSpace.π ℂ M = f) (τ : P.Taut ω a)
include hs hsep hi

theorem form_sec {F : P.J → (Fin N → ℂ) → ℂ} (hF : ∀ j, UnitarySimilitudeShimura.IsBallModularForm (P.Q j) (P.Γ j) (m * N) (F j)) :
    ∃ s ∈ PowerSections ω a m, ∀ i j v (y : ComplexPointsOver f), In y (PullbackCoverOpen ω a i) → τ.Fr i j v → P.π j v = y.1 →
      ev _ (s i) y = F j v := by
  have hsm := hs.smooth
  have fam : Fam ω a m (val τ F) :=
    { tr := fun i i' y h => val_trans τ hF h
      loc := fun i y₀ h => by
        obtain ⟨W, hW, t, r, G, h1, -, h3, h4, h5⟩ := val_loc τ hF hs h
        exact ⟨W, hW, n, t, r, G, h1, h3, h4, h5⟩ }
  choose s hsv using fun i => sect hsm hsep hi fam i
  have hc := isReduced_of_smooth hsm
  refine ⟨s, fun i j => ext_ev (f := f) fun y hy => ?_, fun i j v y hy h1 h2 => ?_⟩
  · have h1 : In y (PullbackCoverOpen ω a i) := (in_pre_inf.1 hy).1
    have h2 : In y (PullbackCoverOpen ω a j) := (in_pre_inf.1 hy).2
    rw [ev_res _ _ hy, ev_mul _ _ hy, ev_pow _ _ hy, ev_res _ _ hy, ← hsv i y h1, ← hsv j y h2]
    exact val_trans τ hF hy
  · rw [← hsv i y hy, val_eq τ hF h1 h2]
end
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial Opposite
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.ExtensionOfPoints
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y : SmallScheme₄} {f : Y ⟶ Sp ℂ} {N M m : ℕ} {pr : Y ⟶ PP ℂ M} {ω : Coc X} {a : Y ⟶ X} {P : Per f N}

theorem isBallModularForm_zero {Q : Matrix (Fin N) (Fin N) ℂ} {Γ : Subgroup (GL (Fin N) ℂ)} (k : ℕ) :
    UnitarySimilitudeShimura.IsBallModularForm Q Γ k fun _ => 0 :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, fun _ _ _ _ => rfl⟩

open Classical in
def Fup (j : P.J) (F₀ : (Fin N → ℂ) → ℂ) : P.J → (Fin N → ℂ) → ℂ := Function.update (fun _ _ => 0) j F₀

theorem extendByZero_of_ne {j j' : P.J} {F₀ : (Fin N → ℂ) → ℂ} (h : j' ≠ j) : Fup j F₀ j' = fun _ => 0 := by
  classical
  unfold Fup
  convert Function.update_of_ne h _ _

theorem IsMF_Fup {j : P.J} {F₀ : (Fin N → ℂ) → ℂ} {k : ℕ} (h : UnitarySimilitudeShimura.IsBallModularForm (P.Q j) (P.Γ j) k F₀) (j' : P.J) :
    UnitarySimilitudeShimura.IsBallModularForm (P.Q j') (P.Γ j') k (Fup j F₀ j') := by
  classical
  by_cases e : j' = j
  · subst e
    simpa [Fup] using h
  · simpa [Fup, Function.update_of_ne e] using isBallModularForm_zero k

section
variable [IsFinite pr] [LocallyOfFiniteType f] [IsAffineHom a] {n : ℕ}
  (hs : SmoothOfRelativeDimension n f)
  (hsep : ∀ U V : Y.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V))
  (hi : pr ≫ ProjSpace.π ℂ M = f) (τ : P.Taut ω a) (hP : UnitarySimilitudeShimura.PoincareSeriesOnBall)
include hs hsep hi hP τ

theorem sec_nz (y : ComplexPointsOver f) : ∃ m₀, ∀ m ≥ m₀, ∃ s ∈ PowerSections ω a m, ∀ i, In y (PullbackCoverOpen ω a i) → ev _ (s i) y ≠ 0 := by
  obtain ⟨i₁, h₁⟩ := exists_mem_pullbackCoverOpen ω a y
  obtain ⟨j, v, hv, e⟩ := exists_rep τ y h₁
  have hvN := (τ.mem _ _ _ hv).1
  have hN := pos_of_neg hvN
  obtain ⟨k₀, hk⟩ := (hP N (P.Q j) (P.Γ j) (P.lor j) (P.fix j) (P.disc j) (P.free j)).1 v hvN
  refine ⟨k₀, fun m hm => ?_⟩
  obtain ⟨F₀, hF₀, hv0⟩ := hk (m * N) (hm.trans (Nat.le_mul_of_pos_right m hN))
  obtain ⟨s, hsc, hval⟩ := form_sec hs hsep hi τ (IsMF_Fup (P := P) hF₀)
  refine ⟨s, hsc, fun i h => sec_ne hsc i₁ i h₁ h ?_⟩
  rw [hval i₁ j v y h₁ hv e]
  simpa [Fup] using hv0

theorem sec_sep {y y' : ComplexPointsOver f} (hne : y ≠ y') : ∃ m₀, ∀ m ≥ m₀, ∃ s ∈ PowerSections ω a m,
    (∀ i, In y (PullbackCoverOpen ω a i) → ev _ (s i) y ≠ 0) ∧ ∀ i, In y' (PullbackCoverOpen ω a i) → ev _ (s i) y' = 0 := by
  obtain ⟨i₁, h₁⟩ := exists_mem_pullbackCoverOpen ω a y
  obtain ⟨j, v, hv, e⟩ := exists_rep τ y h₁
  obtain ⟨i₂, h₂⟩ := exists_mem_pullbackCoverOpen ω a y'
  obtain ⟨j', v', hv', e'⟩ := exists_rep τ y' h₂
  have hvN := (τ.mem _ _ _ hv).1
  have hvN' := (τ.mem _ _ _ hv').1
  have hN := pos_of_neg hvN
  have hp := hP N (P.Q j) (P.Γ j) (P.lor j) (P.fix j) (P.disc j) (P.free j)
  by_cases hj : j' = j
  · subst hj
    have hcond : ∀ γ ∈ P.Γ j', ∀ c : ℂ, γ.val.mulVec v ≠ c • v' := by
      intro γ hγ c hc
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        have h0 : v = 0 := by
          have := congrArg (fun w => (γ⁻¹).val.mulVec w) hc
          simpa [Matrix.mulVec_mulVec] using this
        rw [h0] at hvN
        simp [UnitarySimilitudeShimura.Neg] at hvN
      have h2 : v' = c⁻¹ • γ.val.mulVec v := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      exact hne (Subtype.ext (e.symm.trans (((P.eq_iff j' j' v hvN v' hvN').2
        ⟨rfl, γ, hγ, c⁻¹, h2⟩).trans e')))
    obtain ⟨k₀, hk⟩ := hp.2 v hvN v' hvN' hcond
    refine ⟨k₀, fun m hm => ?_⟩
    obtain ⟨F₀, hF₀, hv0, hv1⟩ := hk (m * N) (hm.trans (Nat.le_mul_of_pos_right m hN))
    obtain ⟨s, hsc, hval⟩ := form_sec hs hsep hi τ (IsMF_Fup (P := P) hF₀)
    refine ⟨s, hsc, fun i h => sec_ne hsc i₁ i h₁ h ?_, fun i h => sec_z hsc i₂ i h₂ h ?_⟩
    · rw [hval i₁ j' v y h₁ hv e]
      simpa [Fup] using hv0
    · rw [hval i₂ j' v' y' h₂ hv' e']
      simpa [Fup] using hv1
  · obtain ⟨k₀, hk⟩ := hp.1 v hvN
    refine ⟨k₀, fun m hm => ?_⟩
    obtain ⟨F₀, hF₀, hv0⟩ := hk (m * N) (hm.trans (Nat.le_mul_of_pos_right m hN))
    obtain ⟨s, hsc, hval⟩ := form_sec hs hsep hi τ (IsMF_Fup (P := P) hF₀)
    refine ⟨s, hsc, fun i h => sec_ne hsc i₁ i h₁ h ?_, fun i h => sec_z hsc i₂ i h₂ h ?_⟩
    · rw [hval i₁ j v y h₁ hv e]
      simpa [Fup] using hv0
    · rw [hval i₂ j' v' y' h₂ hv' e']
      rw [extendByZero_of_ne hj]

theorem exists_family : ∃ (m : ℕ) (T : Set (∀ i, Γ(Y, PullbackCoverOpen ω a i))), 0 < m ∧ T.Finite ∧ T ⊆ PowerSections ω a m ∧
    (∀ y : ComplexPointsOver f, ∃ t ∈ T, ∀ i, In y (PullbackCoverOpen ω a i) → ev _ (t i) y ≠ 0) ∧
    ∀ y y' : ComplexPointsOver f, y ≠ y' → ∃ t ∈ T, ∃ t' ∈ T, ∃ i i', In y (PullbackCoverOpen ω a i) ∧ In y' (PullbackCoverOpen ω a i') ∧
      ev _ (t i) y * ev _ (t' i') y' ≠ ev _ (t' i) y * ev _ (t i') y' := by
  have hsm := hs.smooth
  let _ : ∀ i, Algebra ℂ Γ(Y, PullbackCoverOpen ω a i) := fun i => algOn f _
  have hA : ∀ i, algebraMap ℂ Γ(Y, PullbackCoverOpen ω a i) = rho f (PullbackCoverOpen ω a i) := fun i => rfl
  have _ : ∀ i, Algebra.FiniteType ℂ Γ(Y, PullbackCoverOpen ω a i) := fun i => by
    have sm : Algebra.Smooth ℂ Γ(Y, PullbackCoverOpen ω a i) := rho_smooth hsm ((ω.aff i).preimage a)
    infer_instance
  obtain ⟨e, T, hfin, hT, hZ, hB⟩ := stab_fin (A := fun i => Γ(Y, PullbackCoverOpen ω a i)) (fun m => PowerSections ω a m) sc_mul
  have hwt : ∀ k, k ≤ wt (e + k) := fun k => by
    exact (Nat.le_succ _).trans (Nat.self_le_factorial _) |>.trans' (by omega)
  refine ⟨wt e, T, Nat.factorial_pos _, hfin, hT, fun y => ?_, fun y y' hne => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨i, hy⟩ := exists_mem_pullbackCoverOpen ω a y
    have h1 : ∀ t ∈ T, evB (hA i) y hy (t i) = 0 := fun t ht => by
      obtain ⟨i', h1, h2⟩ := hc t ht
      rw [evalAlgHom_apply₂]
      exact sec_z (hT ht) i' i h1 hy h2
    obtain ⟨m₀, hm₀⟩ := sec_nz hs hsep hi τ hP y
    obtain ⟨s, hsc, hs0⟩ := hm₀ (wt (e + m₀)) (hwt m₀)
    have h2 := hZ i _ h1 (e + m₀) (by omega) s hsc
    rw [evalAlgHom_apply₂] at h2
    exact hs0 i hy h2
  · by_contra hc
    push Not at hc
    obtain ⟨i, hy⟩ := exists_mem_pullbackCoverOpen ω a y
    obtain ⟨i', hy'⟩ := exists_mem_pullbackCoverOpen ω a y'
    have h1 : ∀ t ∈ T, ∀ t' ∈ T, evB (hA i) y hy (t i) * evB (hA i') y' hy' (t' i') =
        evB (hA i) y hy (t' i) * evB (hA i') y' hy' (t i') := fun t ht t' ht' => by
      simp only [evalAlgHom_apply₂]
      exact hc t ht t' ht' i i' hy hy'
    obtain ⟨m₁, hm₁⟩ := sec_sep hs hsep hi τ hP hne
    obtain ⟨m₂, hm₂⟩ := sec_nz hs hsep hi τ hP y'
    have hle : ∀ k, k ≤ m₁ + m₂ → k ≤ wt (e + (m₁ + m₂)) := fun k hk => hk.trans (hwt _)
    obtain ⟨s, hsc, hs0, hs1⟩ := hm₁ (wt (e + (m₁ + m₂))) (hle _ (by omega))
    obtain ⟨s', hsc', hs2⟩ := hm₂ (wt (e + (m₁ + m₂))) (hle _ (by omega))
    have h2 := hB i i' _ _ h1 (e + (m₁ + m₂)) (by omega) s hsc s' hsc'
    simp only [evalAlgHom_apply₂] at h2
    rw [hs1 i' hy', mul_zero] at h2
    exact mul_ne_zero (hs0 i hy) (hs2 i' hy') h2
end
end UnitarySimilitudeShimura.AutomorphicAmpleness
end
end
section
open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial Opposite
noncomputable section
namespace UnitarySimilitudeShimura.AutomorphicAmpleness
open UnitaryShimuraModels UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.ExtensionOfPoints
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y : SmallScheme₄} {f : Y ⟶ Sp ℂ} {m : ℕ} {ω : Coc X} {a : Y ⟶ X}

theorem inv_on {A : Y.Opens} (hA : IsAffineOpen A) (b : Γ(Y, A)) :
    ∃ u : Γ(Y, Y.basicOpen b), ∀ z : ComplexPointsOver f, In z (Y.basicOpen b) → ev A b z * ev _ u z = 1 := by
  have := hA.isLocalization_basicOpen b
  obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, Y.basicOpen b)) b).exists_right_inv
  refine ⟨u, fun z hz => ?_⟩
  have h1 := congrArg (fun q => ev _ q z) hu
  have e : algebraMap Γ(Y, A) Γ(Y, Y.basicOpen b) b = Y.presheaf.map (homOfLE (Y.basicOpen_le b)).op b := rfl
  simp only [e, ev_mul _ _ hz, ev_res _ _ hz, ev_one hz] at h1
  exact h1

theorem mem_nz {t : ∀ i, Γ(Y, PullbackCoverOpen ω a i)} (ht : t ∈ PowerSections ω a m) {y : ComplexPointsOver f} (h : In y (ω.nz a t)) (i : ω.I)
    (hi : In y (PullbackCoverOpen ω a i)) : ev _ (t i) y ≠ 0 := by
  obtain ⟨j, hj⟩ := in_iSup.1 h
  have hj' := hj.mono (Y.basicOpen_le _)
  exact sec_ne ht j i hj' hi ((in_basicOpen _ hj').1 hj)

theorem nz_mem {t : ∀ i, Γ(Y, PullbackCoverOpen ω a i)} {y : ComplexPointsOver f} {i : ω.I} (hi : In y (PullbackCoverOpen ω a i))
    (h : ev _ (t i) y ≠ 0) : In y (ω.nz a t) :=
  in_iSup.2 ⟨i, (in_basicOpen _ hi).2 h⟩

theorem exists_ratio [LocallyOfFiniteType f] [IsReduced Y] {t t₀ : ∀ i, Γ(Y, PullbackCoverOpen ω a i)} (ht : t ∈ PowerSections ω a m)
    (ht₀ : t₀ ∈ PowerSections ω a m) (hV : ∀ i, IsAffineOpen (PullbackCoverOpen ω a i)) :
    ∃ g : Γ(Y, ω.nz a t₀), ∀ (y : ComplexPointsOver f) (i : ω.I), In y (ω.nz a t₀) → In y (PullbackCoverOpen ω a i) →
      ev _ g y * ev _ (t₀ i) y = ev _ (t i) y := by
  choose u hu using fun i => inv_on (f := f) (hV i) (t₀ i)
  let D : ω.I → Y.Opens := fun i => Y.basicOpen (t₀ i)
  let gi : ∀ i, Γ(Y, D i) := fun i => Y.presheaf.map (homOfLE (Y.basicOpen_le _)).op (t i) * u i
  have hgi : ∀ i (z : ComplexPointsOver f), In z (D i) → ev _ (gi i) z * ev _ (t₀ i) z = ev _ (t i) z := fun i z hz => by
    have hz' : In z (PullbackCoverOpen ω a i) := hz.mono (Y.basicOpen_le _)
    rw [ev_mul _ _ hz, ev_res _ _ hz, mul_assoc, mul_comm (ev _ (u i) z), hu i z hz, mul_one]
  have huniq : ∀ i j (z : ComplexPointsOver f), In z (D i) → In z (D j) → ev _ (gi i) z = ev _ (gi j) z := fun i j z hi hj => by
    have hi' : In z (PullbackCoverOpen ω a i) := hi.mono (Y.basicOpen_le _)
    have hj' : In z (PullbackCoverOpen ω a j) := hj.mono (Y.basicOpen_le _)
    have hc := pow_ne_zero m (cc_ne i j (in_pre_inf.2 ⟨hi', hj'⟩))
    have h0 : ev _ (t₀ j) z ≠ 0 := (in_basicOpen _ hj').1 hj
    have h1 := hgi i z hi
    have h2 := hgi j z hj
    rw [sec_ev ht i j hi' hj', sec_ev ht₀ i j hi' hj', ← h2] at h1
    have h3 : ev _ (cc ω a i j) z ^ m * ev _ (t₀ j) z * ev _ (gi i) z =
        ev _ (cc ω a i j) z ^ m * ev _ (t₀ j) z * ev _ (gi j) z := by
      linear_combination h1
    exact mul_left_cancel₀ (mul_ne_zero hc h0) h3
  obtain ⟨g, hg⟩ : ∃ g : Γ(Y, ω.nz a t₀), ∀ i, Y.presheaf.map (homOfLE (le_iSup D i)).op g = gi i :=
    (Y.sheaf.existsUnique_gluing' D (ω.nz a t₀) (fun i => homOfLE (le_iSup D i)) le_rfl gi
    (fun i j => ext_ev (f := f) fun z hz => by
      have a1 := in_inf.1 hz
      change ev _ (Y.presheaf.map (homOfLE inf_le_left).op (gi i)) z =
        ev _ (Y.presheaf.map (homOfLE inf_le_right).op (gi j)) z
      rw [ev_res _ _ hz, ev_res _ _ hz]
      exact huniq i j z a1.1 a1.2)).exists
  refine ⟨g, fun y i hy hi => ?_⟩
  obtain ⟨j, hj⟩ := in_iSup.1 hy
  have hj' : In y (PullbackCoverOpen ω a j) := hj.mono (Y.basicOpen_le _)
  have h1 : ev _ g y = ev _ (gi j) y := by
    rw [← hg j]
    exact (ev_res (le_iSup D j) g hj).symm
  have h2 := hgi j y hj
  rw [h1]
  have hc := sec_ev ht i j hi hj'
  have hc₀ := sec_ev ht₀ i j hi hj'
  rw [hc, hc₀, ← h2]
  ring
theorem nz_aff [IsSeparated f] [UniversallyClosed f] [LocallyOfFiniteType f] [IsReduced Y]
    [TopologicalSpace.NoetherianSpace Y] {T : Set (∀ i, Γ(Y, PullbackCoverOpen ω a i))} (hfin : T.Finite) (hT : T ⊆ PowerSections ω a m)
    (hV : ∀ i, IsAffineOpen (PullbackCoverOpen ω a i))
    (hb : ∀ y : ComplexPointsOver f, ∃ t ∈ T, ∀ i, In y (PullbackCoverOpen ω a i) → ev _ (t i) y ≠ 0)
    (hd : ∀ y y' : ComplexPointsOver f, y ≠ y' → ∃ t ∈ T, ∃ t' ∈ T, ∃ i i', In y (PullbackCoverOpen ω a i) ∧ In y' (PullbackCoverOpen ω a i') ∧
      ev _ (t i) y * ev _ (t' i') y' ≠ ev _ (t' i) y * ev _ (t i') y')
    {t₀ : ∀ i, Γ(Y, PullbackCoverOpen ω a i)} (ht₀ : t₀ ∈ T) : IsAffineOpen (ω.nz a t₀) := by
  have : Finite T := hfin.to_subtype
  have hs₀ := hT ht₀
  choose g hg using fun t : T => exists_ratio (f := f) (hT t.2) hs₀ hV
  choose u hu using fun p : T × ω.I => inv_on (f := f) (hV p.2) (p.1.1 p.2)
  let D : T × ω.I → Y.Opens := fun p => Y.basicOpen (p.1.1 p.2)
  let θ : ∀ p, Γ(Y, D p) := fun p => Y.presheaf.map (homOfLE (Y.basicOpen_le _)).op (t₀ p.2) * u p
  have hθ : ∀ p (z : ComplexPointsOver f), In z (D p) → ev _ (θ p) z * ev _ (p.1.1 p.2) z = ev _ (t₀ p.2) z := fun p z hz => by
    rw [ev_mul _ _ hz, ev_res _ _ hz, mul_assoc, mul_comm (ev _ (u p) z), hu p z hz, mul_one]
  refine aff_of (f := f) g D ?_ θ Prod.fst (fun p => ext_ev (f := f) fun z hz => ?_) (fun p => ?_) ?_
  · refine top_le_iff.1 (opens_le_of_complexPoints (f := f) fun y _ => ?_)
    obtain ⟨t, ht, h1⟩ := hb y
    obtain ⟨i, hi⟩ := exists_mem_pullbackCoverOpen ω a y
    exact in_iSup.2 ⟨(⟨t, ht⟩, i), (in_basicOpen _ hi).2 (h1 i hi)⟩
  · obtain ⟨h1, h2⟩ := in_inf.1 hz
    have h3 : In z (PullbackCoverOpen ω a p.2) := h1.mono (Y.basicOpen_le _)
    have h4 := hθ p z h1
    have h5 := hg p.1 z p.2 h2 h3
    have h6 := mem_nz hs₀ h2 p.2 h3
    rw [ev_mul _ _ hz, ev_res _ _ hz, ev_res _ _ hz, ev_one hz]
    refine mul_right_cancel₀ h6 ?_
    rw [mul_assoc, h5, h4, one_mul]
  · refine opens_le_of_complexPoints (f := f) fun y hy => ?_
    have h1 : In y (D p) := hy.mono (Y.basicOpen_le _)
    have h3 : In y (PullbackCoverOpen ω a p.2) := h1.mono (Y.basicOpen_le _)
    have h4 := (in_basicOpen _ h1).1 hy
    have h5 := (in_basicOpen _ h3).1 h1
    refine nz_mem h3 ?_
    rw [← hθ p y h1]
    exact mul_ne_zero h4 h5
  · intro y y' hy hy' hc
    by_contra hne
    obtain ⟨t, ht, t', ht', i, i', hi, hi', hdet⟩ := hd y y' hne
    apply hdet
    rw [← hg ⟨t, ht⟩ y i hy hi, ← hg ⟨t', ht'⟩ y' i' hy' hi', ← hg ⟨t', ht'⟩ y i hy hi,
      ← hg ⟨t, ht⟩ y' i' hy' hi', hc ⟨t, ht⟩, hc ⟨t', ht'⟩]
    ring
end UnitarySimilitudeShimura.AutomorphicAmpleness

namespace UnitarySimilitudeShimura
open UnitaryShimuraModels UnitarySimilitudeShimura.AutomorphicAmpleness AlgebraicGeometry CategoryTheory

theorem amp : UnitarySimilitudeShimura.PoincareSeriesOnBall → UnitaryShimuraModels.HodgeBundleAmpleAlgebraic := by
  intro hP X Y f N P ω a ha hs hproj ⟨τ⟩
  obtain ⟨M, pr, hfin, hpi⟩ := hproj
  have hsm := hs.smooth
  have hlfp : LocallyOfFinitePresentation f := inferInstance
  have hlft : LocallyOfFiniteType f := inferInstance
  have hprop : IsProper f := by
    rw [← hpi]; infer_instance
  have hsep : ∀ U V : Y.Opens, IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V) := fun U V hU hV =>
    isAffineHom_diagonal_iff.1 (inferInstance : IsAffineHom (Limits.pullback.diagonal f)) ⊤
      (isAffineOpen_top _) U le_top V le_top hU hV
  have hln : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have hcs : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  have hno : IsNoetherian Y := {}
  have hred := isReduced_of_smooth hsm
  obtain ⟨m, T, hm, hT, hTs, hb, hd⟩ := exists_family hs hsep hpi τ hP
  have hV : ∀ i, IsAffineOpen (PullbackCoverOpen ω a i) := fun i => (ω.aff i).preimage a
  have := hT.fintype
  let e := Fintype.equivFin T
  refine ⟨m, Fintype.card T, fun l => (e.symm l).1, hm, fun l => hTs (e.symm l).2,
    fun l => nz_aff hT hTs hV hb hd (e.symm l).2, ?_⟩
  refine top_le_iff.1 (opens_le_of_complexPoints (f := f) fun y _ => ?_)
  obtain ⟨t, ht, h1⟩ := hb y
  obtain ⟨i, hi⟩ := exists_mem_pullbackCoverOpen ω a y
  refine in_iSup.2 ⟨e ⟨t, ht⟩, ?_⟩
  change In y (ω.nz a (e.symm (e ⟨t, ht⟩)).1)
  rw [Equiv.symm_apply_apply]
  exact nz_mem hi (h1 i hi)
end UnitarySimilitudeShimura
end
end
