import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ConstantCoefficients
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
section

open TensorProduct

namespace EtaleCohomologyTheory

section Aux

variable {l : ℕ} [Fact l.Prime]

theorem padicInt_eq_unit_mul_pow {c : ℤ_[l]} (hc : c ≠ 0) :
    ∃ (u : ℤ_[l]ˣ) (n : ℕ), c = u * (l : ℤ_[l]) ^ n :=
  ⟨PadicInt.unitCoeff hc, c.valuation, PadicInt.unitCoeff_spec hc⟩

variable {M : Type} [AddCommGroup M] [Module ℤ_[l] M]

theorem padic_pow_smul_eq_padicInt_pow_smul (m : ℕ) (v : ℚ_[l] ⊗[ℤ_[l]] M) :
    (l : ℚ_[l]) ^ m • v = (l : ℤ_[l]) ^ m • v := by
  rw [← algebraMap_smul ℚ_[l] ((l : ℤ_[l]) ^ m) v]
  simp

theorem exists_pow_smul_eq_one_tmul (v : ℚ_[l] ⊗[ℤ_[l]] M) :
    ∃ (m : ℕ) (x : M), (l : ℚ_[l]) ^ m • v = (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x := by
  obtain ⟨⟨x, s⟩, h⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[l])
    (TensorProduct.mk ℤ_[l] ℚ_[l] M 1) v
  obtain ⟨u, n, hs⟩ := padicInt_eq_unit_mul_pow (nonZeroDivisors.ne_zero s.2)
  refine ⟨n, ((u⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) • x, ?_⟩
  have h' : ((s : ℤ_[l])) • v = (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x := h
  rw [hs] at h'
  rw [padic_pow_smul_eq_padicInt_pow_smul, TensorProduct.tmul_smul, ← h', smul_smul, ← mul_assoc]
  simp

theorem torsion_exists_pow_smul_eq_zero_of_one_tmul_eq_zero (x : M) (h : (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x = 0) :
    ∃ m : ℕ, (l : ℤ_[l]) ^ m • x = 0 := by
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[l])
    (TensorProduct.mk ℤ_[l] ℚ_[l] M 1)).1 h
  obtain ⟨u, n, hu⟩ := padicInt_eq_unit_mul_pow (nonZeroDivisors.ne_zero s.2)
  refine ⟨n, ?_⟩
  have h' : ((s : ℤ_[l])) • x = 0 := hs
  rw [hu, mul_smul] at h'
  exact (smul_eq_zero_iff_eq u).1 h'

theorem pow_smul_eq_one_tmul_of_le {v : ℚ_[l] ⊗[ℤ_[l]] M} {m N : ℕ} {x : M} (hmN : m ≤ N)
    (h : (l : ℚ_[l]) ^ m • v = (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x) :
    (l : ℚ_[l]) ^ N • v = (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] ((l : ℤ_[l]) ^ (N - m) • x) := by
  rw [TensorProduct.tmul_smul, ← h, ← padic_pow_smul_eq_padicInt_pow_smul, smul_smul, ← pow_add,
    Nat.sub_add_cancel hmN]

theorem exists_pow_smul_eq_tmul_family {r : ℕ} (v : Fin r → ℚ_[l] ⊗[ℤ_[l]] M) :
    ∃ (m : ℕ) (x : Fin r → M), ∀ i, (l : ℚ_[l]) ^ m • v i = (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x i := by
  choose m x h using fun i => exists_pow_smul_eq_one_tmul (v i)
  refine ⟨Finset.univ.sup m, fun i => (l : ℤ_[l]) ^ (Finset.univ.sup m - m i) • x i, fun i => ?_⟩
  exact pow_smul_eq_one_tmul_of_le (Finset.le_sup (Finset.mem_univ i)) (h i)

theorem exists_basis_one_tmul₂ [Module.Finite ℤ_[l] M] :
    ∃ (r : ℕ) (a : Fin r → M) (e : Module.Basis (Fin r) ℚ_[l] (ℚ_[l] ⊗[ℤ_[l]] M)),
      ∀ i, e i = (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] a i := by
  classical
  set s : Set (ℚ_[l] ⊗[ℤ_[l]] M) := Set.range fun x : M => (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x with hs
  have hspan : Submodule.span ℚ_[l] s = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨m, x, h⟩ := exists_pow_smul_eq_one_tmul v
    have hl : (l : ℚ_[l]) ^ m ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
    rw [← Submodule.smul_mem_iff _ hl, h]
    exact Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨b, hbs, hbspan, hli⟩ := exists_linearIndependent ℚ_[l] s
  have htop : ⊤ ≤ Submodule.span ℚ_[l] (Set.range ((↑) : b → ℚ_[l] ⊗[ℤ_[l]] M)) := by
    rw [Subtype.range_coe, hbspan, hspan]
  let e0 := Module.Basis.mk hli htop
  have : Finite b := Module.Finite.finite_basis e0
  let _ : Fintype b := Fintype.ofFinite b
  let e := e0.reindex (Fintype.equivFin b)
  have hmem : ∀ i, ∃ x : M, (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x = e i := by
    intro i
    have : e i ∈ s := by
      simp only [e, e0, Module.Basis.reindex_apply, Module.Basis.mk_apply]
      exact hbs (Subtype.coe_prop _)
    exact this
  choose a ha using hmem
  exact ⟨_, a, e, fun i => (ha i).symm⟩

end Aux

theorem trace_eq_sum_coord {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    {r : ℕ} (e : Module.Basis (Fin r) K V) (f : V →ₗ[K] V) :
    LinearMap.trace K V f = ∑ p, e.coord p (f (e p)) := by
  rw [LinearMap.trace_eq_matrix_trace K e f, Matrix.trace]
  simp [LinearMap.toMatrix_apply]

theorem exists_eq_of_nondegenerate_bilinear {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (Q : W →ₗ[K] V →ₗ[K] K)
    (h₁ : ∀ x, (∀ y, Q x y = 0) → x = 0) (h₂ : ∀ y, (∀ x, Q x y = 0) → y = 0)
    (g : V →ₗ[K] K) : ∃ w, Q w = g := by
  have i₁ : Function.Injective Q := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact h₁ x fun y => by rw [hx]; rfl
  have i₂ : Function.Injective Q.flip := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    exact h₂ y fun x => by
      have := LinearMap.congr_fun hy x
      simpa using this
  have d₁ := LinearMap.finrank_le_finrank_of_injective i₁
  have d₂ := LinearMap.finrank_le_finrank_of_injective i₂
  have e₁ : Module.finrank K (V →ₗ[K] K) = Module.finrank K V := Subspace.dual_finrank_eq
  have e₂ : Module.finrank K (W →ₗ[K] K) = Module.finrank K W := Subspace.dual_finrank_eq
  have hs : Function.Surjective Q :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).1 i₁
  exact hs g

theorem exists_pow_mul_eq_padicInt₃ {l : ℕ} [Fact l.Prime] (c : ℚ_[l]) :
    ∃ (m : ℕ) (d : ℤ_[l]), (l : ℚ_[l]) ^ m * c = (d : ℚ_[l]) := by
  obtain ⟨⟨x, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[l]) c
  obtain ⟨u, n, hs⟩ := padicInt_eq_unit_mul_pow (nonZeroDivisors.ne_zero s.2)
  refine ⟨n, ((u⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * x, ?_⟩
  have h' : c * ((s : ℤ_[l]) : ℚ_[l]) = (x : ℚ_[l]) := h
  have hu : ((u : ℤ_[l]) : ℚ_[l]) * (((u⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) = 1 := by
    rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
  rw [hs] at h'
  push_cast at h' ⊢
  rw [← h']
  linear_combination (-(l : ℚ_[l]) ^ n * c) * hu

theorem exists_pow_mul_eq_padicInt_family {l : ℕ} [Fact l.Prime] {r : ℕ} (c : Fin r → ℚ_[l]) :
    ∃ (m : ℕ) (d : Fin r → ℤ_[l]), ∀ j, (l : ℚ_[l]) ^ m * c j = (d j : ℚ_[l]) := by
  choose m d h using fun j => exists_pow_mul_eq_padicInt₃ (c j)
  refine ⟨Finset.univ.sup m, fun j => (l : ℤ_[l]) ^ (Finset.univ.sup m - m j) * d j, fun j => ?_⟩
  have hj : m j ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ j)
  rw [PadicInt.coe_mul, ← h j, PadicInt.coe_pow, PadicInt.coe_natCast, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hj]

theorem exists_pow_smul_mem_span₂ {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] [Module ℤ_[l] A]
    [Module.Finite ℤ_[l] A] {r : ℕ} (a : Fin r → A)
    (e : Module.Basis (Fin r) ℚ_[l] (ℚ_[l] ⊗[ℤ_[l]] A))
    (he : ∀ i, e i = (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] a i) :
    ∃ m : ℕ, ∀ x : A, (l : ℤ_[l]) ^ m • x ∈ Submodule.span ℤ_[l] (Set.range a) := by
  classical
  set S := Submodule.span ℤ_[l] (Set.range a) with hS
  have one : ∀ x : A, ∃ m : ℕ, (l : ℤ_[l]) ^ m • x ∈ S := by
    intro x
    obtain ⟨m, d, hd⟩ := exists_pow_mul_eq_padicInt_family (e.repr ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x))
    have hz : (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] ((l : ℤ_[l]) ^ m • x - ∑ j, d j • a j) = 0 := by
      have hterm : ∀ j, (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (d j • a j) = (d j : ℚ_[l]) • e j := by
        intro j
        rw [TensorProduct.tmul_smul, he j, ← algebraMap_smul ℚ_[l] (d j)]
        rfl
      rw [TensorProduct.tmul_sub, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
        ← padic_pow_smul_eq_padicInt_pow_smul, Finset.sum_congr rfl fun j _ => hterm j, sub_eq_zero]
      conv_lhs => rw [← e.sum_repr ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, hd j]
    obtain ⟨m', hm'⟩ := torsion_exists_pow_smul_eq_zero_of_one_tmul_eq_zero _ hz
    refine ⟨m' + m, ?_⟩
    rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hm'
    rw [hm']
    exact S.smul_mem _ (S.sum_mem fun j _ => S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨G, hG⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ_[l] A).FG)
  choose mm hmm using one
  refine ⟨G.sup mm, fun x => ?_⟩
  have hle : Submodule.span ℤ_[l] (G : Set A) ≤
      S.comap (LinearMap.lsmul ℤ_[l] A ((l : ℤ_[l]) ^ G.sup mm)) := by
    rw [Submodule.span_le]
    intro g hg
    have hgm : mm g ≤ G.sup mm := Finset.le_sup hg
    change (l : ℤ_[l]) ^ G.sup mm • g ∈ S
    rw [← Nat.sub_add_cancel hgm, pow_add, mul_smul]
    exact S.smul_mem _ (hmm g)
  have hx : x ∈ Submodule.span ℤ_[l] (G : Set A) := by rw [hG]; trivial
  exact hle hx

theorem exists_families_pow_mul_trace_baseChange_eq {l : ℕ} [Fact l.Prime] {A B : Type} [AddCommGroup A] [Module ℤ_[l] A]
    [Module.Finite ℤ_[l] A] [AddCommGroup B] [Module ℤ_[l] B] [Module.Finite ℤ_[l] B]
    (P : B →ₗ[ℤ_[l]] A →ₗ[ℤ_[l]] ℤ_[l])
    (P' : ℚ_[l] ⊗[ℤ_[l]] B →ₗ[ℚ_[l]] ℚ_[l] ⊗[ℤ_[l]] A →ₗ[ℚ_[l]] ℚ_[l])
    (hP : ∀ x y, P' (1 ⊗ₜ x) (1 ⊗ₜ y) = (P x y : ℚ_[l]))
    (h₁ : ∀ x, (∀ y, P' x y = 0) → x = 0) (h₂ : ∀ y, (∀ x, P' x y = 0) → y = 0) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (r : ℕ) (a : Fin r → A) (b : Fin r → B),
      (∀ p q, P (b p) (a q) = if p = q then (l : ℤ_[l]) ^ N else 0) ∧
      (∀ x : A, (l : ℤ_[l]) ^ N₀ • x ∈ Submodule.span ℤ_[l] (Set.range a)) ∧
      ∀ U : A →ₗ[ℤ_[l]] A, (l : ℚ_[l]) ^ N * LinearMap.trace ℚ_[l] _ (U.baseChange ℚ_[l]) =
        ∑ p, (P (b p) (U (a p)) : ℚ_[l]) := by
  classical
  obtain ⟨r, a, e, he⟩ := exists_basis_one_tmul₂ (l := l) (M := A)
  choose β hβ using fun p => exists_eq_of_nondegenerate_bilinear P' h₁ h₂ (e.coord p)
  obtain ⟨m₁, b₀, hb₀⟩ := exists_pow_smul_eq_tmul_family β
  obtain ⟨m₂, hm₂⟩ := exists_pow_smul_mem_span₂ a e he
  refine ⟨max m₁ m₂, fun N hN => ?_⟩
  have hm₁N : m₁ ≤ N := le_trans (le_max_left _ _) hN
  let b : Fin r → B := fun p => (l : ℤ_[l]) ^ (N - m₁) • b₀ p
  have hb : ∀ p, (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] b p = (l : ℚ_[l]) ^ N • β p := fun p =>
    (pow_smul_eq_one_tmul_of_le hm₁N (hb₀ p)).symm
  have key : ∀ p (v : ℚ_[l] ⊗[ℤ_[l]] A), P' ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] b p) v =
      (l : ℚ_[l]) ^ N * e.coord p v := by
    intro p v
    rw [hb, map_smul, LinearMap.smul_apply, hβ, smul_eq_mul]
  refine ⟨r, a, b, fun p q => ?_, fun x => ?_, fun U => ?_⟩
  · apply Subtype.ext
    rw [← hP, ← he q, key, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases h : p = q
    · subst h; simp
    · simp [h]
  · have hdiff : max m₁ m₂ = (max m₁ m₂ - m₂) + m₂ := (Nat.sub_add_cancel (le_max_right _ _)).symm
    rw [hdiff, pow_add, mul_smul]
    exact Submodule.smul_mem _ _ (hm₂ x)
  · rw [trace_eq_sum_coord e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← key, he p, LinearMap.baseChange_tmul, hP]

end EtaleCohomologyTheory
end
section

open TensorProduct

namespace EtaleCohomologyTheory

theorem norm_padicInt_smul₂ {l : ℕ} [Fact l.Prime] (c : ℤ_[l]) (q : ℚ_[l]) :
    ‖c • q‖ = ‖c‖ * ‖q‖ := by
  rw [Algebra.smul_def, norm_mul]
  rfl

theorem exists_norm_le_of_finite_padicInt_linear {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] [Module ℤ_[l] A]
    [Module.Finite ℤ_[l] A] (ψ : A →ₗ[ℤ_[l]] ℚ_[l]) : ∃ C : ℝ, ∀ y : A, ‖ψ y‖ ≤ C := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ_[l] A).FG)
  refine ⟨∑ a ∈ s, ‖ψ a‖, fun y => ?_⟩
  have hC : 0 ≤ ∑ a ∈ s, ‖ψ a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hy : y ∈ Submodule.span ℤ_[l] (s : Set A) := hs ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx =>
    exact Finset.single_le_sum (f := fun a => ‖ψ a‖) (fun _ _ => norm_nonneg _) hx
  | zero => simpa using hC
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  | smul c a _ ha =>
    rw [map_smul, norm_padicInt_smul₂]
    calc ‖c‖ * ‖ψ a‖ ≤ 1 * ‖ψ a‖ :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one c) (norm_nonneg _)
      _ ≤ _ := by simpa using ha

theorem continuousOn_linear_of_adic_congr {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] [Module ℤ_[l] A]
    [Module.Finite ℤ_[l] A] {Γ : Type} [TopologicalSpace Γ] (S : Set Γ)
    (v : Γ → A) (hv : ∀ (n : ℕ), ∀ g ∈ S, ∀ᶠ g' in nhdsWithin g S,
      ∃ y, v g' - v g = (l : ℤ_[l]) ^ n • y)
    (ψ : A →ₗ[ℤ_[l]] ℚ_[l]) : ContinuousOn (fun g => ψ (v g)) S := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_finite_padicInt_linear ψ
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  intro g hg
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hpos : (0 : ℝ) < |C| + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos) (inv_lt_one_of_one_lt₀ hl)
  filter_upwards [hv n g hg] with g' ⟨y, hy⟩
  have hd : ψ (v g') - ψ (v g) = (l : ℤ_[l]) ^ n • ψ y := by
    rw [← map_sub, hy, map_smul]
  rw [dist_eq_norm, hd, norm_padicInt_smul₂, norm_pow, PadicInt.norm_p]
  have h1 : ‖ψ y‖ ≤ |C| + 1 := (hC y).trans ((le_abs_self C).trans (by linarith))
  calc ((l : ℝ)⁻¹) ^ n * ‖ψ y‖ ≤ ((l : ℝ)⁻¹) ^ n * (|C| + 1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ < ε := (lt_div_iff₀ hpos).1 hn

theorem continuousOn_dual_baseChange_apply {l : ℕ} [Fact l.Prime] {A : Type} [AddCommGroup A] [Module ℤ_[l] A]
    [Module.Finite ℤ_[l] A] {Γ : Type} [TopologicalSpace Γ] (S : Set Γ)
    (u : Γ → (A →ₗ[ℤ_[l]] A))
    (hu : ∀ (x : A) (n : ℕ), ∀ g ∈ S, ∀ᶠ g' in nhdsWithin g S,
      ∃ y, u g' x - u g x = (l : ℤ_[l]) ^ n • y)
    (x : ℚ_[l] ⊗[ℤ_[l]] A) (φ : Module.Dual ℚ_[l] (ℚ_[l] ⊗[ℤ_[l]] A)) :
    ContinuousOn (fun g => φ ((u g).baseChange ℚ_[l] x)) S := by
  induction x using TensorProduct.induction_on with
  | zero => simpa using continuousOn_const
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | tmul a x₀ =>
    let ψ : A →ₗ[ℤ_[l]] ℚ_[l] :=
      (φ.restrictScalars ℤ_[l]).comp (TensorProduct.mk ℤ_[l] ℚ_[l] A 1)
    have h := continuousOn_linear_of_adic_congr S (fun g => u g x₀) (fun n g hg => hu x₀ n g hg) ψ
    have he : (fun g => φ ((u g).baseChange ℚ_[l] (a ⊗ₜ[ℤ_[l]] x₀))) =
        fun g => a * ψ (u g x₀) := by
      funext g
      have : a ⊗ₜ[ℤ_[l]] (u g x₀) = a • ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (u g x₀)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [LinearMap.baseChange_tmul, this, map_smul, smul_eq_mul]
      rfl
    rw [he]
    exact continuousOn_const.mul h

end EtaleCohomologyTheory
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian CharactersWithLocalConditions TensorProduct
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable (l : ℕ) [Fact l.Prime] {X Y : SmallScheme₂}
def Zn (n : ℕ) : ModuleCat.{0} ℤ_[l] :=
  letI : Algebra ℤ_[l] (ZMod (l ^ n)) := (PadicInt.toZModPow n).toAlgebra
  ModuleCat.of ℤ_[l] (ZMod (l ^ n))
variable {l} in
def Zn.r {n m : ℕ} (h : m ≤ n) : Zn l n ⟶ Zn l m :=
  letI : Algebra ℤ_[l] (ZMod (l ^ n)) := (PadicInt.toZModPow n).toAlgebra
  letI : Algebra ℤ_[l] (ZMod (l ^ m)) := (PadicInt.toZModPow m).toAlgebra
  ModuleCat.ofHom (X := ZMod (l ^ n)) (Y := ZMod (l ^ m))
    { toFun := ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m))
      map_add' := map_add _
      map_smul' := fun a x => by
        change ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) (PadicInt.toZModPow n a * x) =
          PadicInt.toZModPow m a * ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) x
        rw [map_mul, ← PadicInt.zmod_cast_comp_toZModPow m n h]; rfl }
abbrev TorsionEtaleCohomology (X : SmallScheme₂) (n i : ℕ) : Type := ConstantSheafCohomology X (Zn l n) i
variable {l} in
def red (X : SmallScheme₂) {n m : ℕ} (h : m ≤ n) (i : ℕ) : TorsionEtaleCohomology l X n i →ₗ[ℤ_[l]] TorsionEtaleCohomology l X m i := ConstantSheafCohomology.map X (Zn.r h) i
def IntegralAdicCohomology (X : SmallScheme₂) (i : ℕ) : Submodule ℤ_[l] (∀ n, TorsionEtaleCohomology l X n i) where
  carrier := {x | ∀ n m (h : m ≤ n), red X h i (x n) = x m}
  add_mem' hx hy n m h := by rw [Pi.add_apply, map_add, hx n m h, hy n m h, Pi.add_apply]
  zero_mem' n m h := map_zero _
  smul_mem' r x hx n m h := by rw [Pi.smul_apply, map_smul, hx n m h, Pi.smul_apply]
variable {l}
def IntegralAdicCohomology.map {i j : ℕ} (u : ∀ n, TorsionEtaleCohomology l X n i →ₗ[ℤ_[l]] TorsionEtaleCohomology l Y n j) : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l Y j :=
  if h : ∀ n m (h : m ≤ n) x, red Y h j (u n x) = u m (red X h i x) then
    { toFun := fun x => ⟨fun n => u n (x.1 n), fun n m e => by rw [h, x.2 n m e]⟩
      map_add' := fun x y => Subtype.ext (funext fun n => map_add (u n) _ _)
      map_smul' := fun r x => Subtype.ext (funext fun n => map_smul (u n) _ _) }
  else 0
variable (l)
abbrev RationalAdicCohomology (X : SmallScheme₂) (i : ℕ) : Type := ℚ_[l] ⊗[ℤ_[l]] IntegralAdicCohomology l X i
def W : UnitarySimilitudeShimura.Coh l where
  H X i := ModuleCat.of ℚ_[l] (RationalAdicCohomology l X i)
  pull f i := (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull f (Zn l n) i).baseChange ℚ_[l]
  tr c i := (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr c (Zn l n) i).baseChange ℚ_[l]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]

theorem zn_smul_eq_toZModPow_mul (n : ℕ) (c : ℤ_[l]) (z : Zn l n) :
    c • z = (show ZMod (l ^ n) from (PadicInt.toZModPow n c : ZMod (l ^ n)) * (show ZMod (l ^ n) from z)) := rfl

theorem zn_r_eq_castHom {n m : ℕ} (h : m ≤ n) (z : Zn l n) :
    Zn.r h z = ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) (show ZMod (l ^ n) from z) := rfl

theorem zn_r_refl (n : ℕ) : Zn.r (le_refl n) = 𝟙 (Zn l n) := by
  ext z
  rw [zn_r_eq_castHom, RingHom.ext_zmod (ZMod.castHom _ _) (RingHom.id _)]; rfl

theorem zn_r_comp {n m k : ℕ} (h : m ≤ n) (h' : k ≤ m) : Zn.r (l := l) h ≫ Zn.r h' = Zn.r (h'.trans h) := by
  ext z
  change (ZMod.castHom (pow_dvd_pow l h') (ZMod (l ^ k))) ((ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)))
    (show ZMod (l ^ n) from z)) = ZMod.castHom (pow_dvd_pow l (h'.trans h)) (ZMod (l ^ k)) (show ZMod (l ^ n) from z)
  rw [← RingHom.comp_apply, RingHom.ext_zmod ((ZMod.castHom _ _).comp (ZMod.castHom _ _)) (ZMod.castHom _ _)]

theorem smul_id_zn_eq_of_toZModPow_eq (n : ℕ) (c c' : ℤ_[l]) (h : PadicInt.toZModPow n c = PadicInt.toZModPow n c') :
    c • 𝟙 (Zn l n) = c' • 𝟙 (Zn l n) := by
  ext z
  change c • z = c' • z
  rw [zn_smul_eq_toZModPow_mul, zn_smul_eq_toZModPow_mul, h]

theorem toZModPow_intCast (a n : ℕ) (c : ℤ_[l]) (k : ℤ) (hk : PadicInt.toZModPow (a + n) c = (k : ZMod (l ^ (a + n)))) :
    PadicInt.toZModPow a c = (k : ZMod (l ^ a)) := by
  rw [← PadicInt.zmod_cast_comp_toZModPow a (a + n) (Nat.le_add_right a n), RingHom.comp_apply, hk, map_intCast]

def zmodMulPowHom (a n : ℕ) : ZMod (l ^ a) →+ ZMod (l ^ (a + n)) :=
  ZMod.lift (l ^ a) ⟨(AddMonoidHom.mulLeft ((l : ZMod (l ^ (a + n))) ^ n)).comp (Int.castAddHom _), by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, Int.coe_castAddHom,
      AddMonoidHom.coe_mulLeft]
    push_cast
    rw [← pow_add, add_comm, ← Nat.cast_pow, ZMod.natCast_self]⟩

theorem zmodMulPowHom_int (a n : ℕ) (k : ℤ) :
    zmodMulPowHom (l := l) a n (k : ZMod (l ^ a)) = (l : ZMod (l ^ (a + n))) ^ n * (k : ZMod (l ^ (a + n))) := by
  simp [zmodMulPowHom]

def zmodMulPowMap (a n : ℕ) : Zn l a ⟶ Zn l (a + n) :=
  letI : Algebra ℤ_[l] (ZMod (l ^ a)) := (PadicInt.toZModPow a).toAlgebra
  letI : Algebra ℤ_[l] (ZMod (l ^ (a + n))) := (PadicInt.toZModPow (a + n)).toAlgebra
  ModuleCat.ofHom (X := ZMod (l ^ a)) (Y := ZMod (l ^ (a + n)))
    { toFun := zmodMulPowHom a n
      map_add' := map_add _
      map_smul' := fun c z => by
        change zmodMulPowHom a n (PadicInt.toZModPow a c * z) = PadicInt.toZModPow (a + n) c * zmodMulPowHom a n z
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (PadicInt.toZModPow (a + n) c)
        obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
        rw [toZModPow_intCast a n c k hk.symm, ← hk, ← Int.cast_mul, zmodMulPowHom_int, zmodMulPowHom_int]
        push_cast; ring }

theorem zmodMulPowMap_int (a n : ℕ) (k : ℤ) : zmodMulPowMap (l := l) a n (k : ZMod (l ^ a)) =
    (show ZMod (l ^ (a + n)) from (l : ZMod (l ^ (a + n))) ^ n * (k : ZMod (l ^ (a + n)))) :=
  zmodMulPowHom_int a n k

theorem zmodMulPowMap_comp_reduction (a n : ℕ) : zmodMulPowMap (l := l) a n ≫ Zn.r (Nat.le_add_left n a) = 0 := by
  ext z
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective (show ZMod (l ^ a) from z)
  change ZMod.castHom (pow_dvd_pow l (Nat.le_add_left n a)) (ZMod (l ^ n)) (zmodMulPowHom a n (j : ZMod (l ^ a))) = 0
  rw [zmodMulPowHom_int, map_mul, map_pow, map_natCast, map_intCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

def zmodPowShortComplex (a n : ℕ) : ShortComplex (ModuleCat.{0} ℤ_[l]) :=
  ShortComplex.mk (zmodMulPowMap a n) (Zn.r (Nat.le_add_left n a)) (zmodMulPowMap_comp_reduction a n)

theorem zmodPowShortComplex_exact (a n : ℕ) : (zmodPowShortComplex (l := l) a n).ShortExact := by
  have hl : (l : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro z hz
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective (show ZMod (l ^ (a + n)) from z)
    have h0 : (j : ZMod (l ^ n)) = 0 := by
      rw [← map_intCast (ZMod.castHom (pow_dvd_pow l (Nat.le_add_left n a)) (ZMod (l ^ n)))]; exact hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨q, rfl⟩ := h0
    exact ⟨(q : ZMod (l ^ a)), by change zmodMulPowMap a n (q : ZMod (l ^ a)) = _; rw [zmodMulPowMap_int]; push_cast; rfl⟩
  · rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective (show ZMod (l ^ a) from z)
    have h0 : (((l : ℤ) ^ n * j : ℤ) : ZMod (l ^ (a + n))) = 0 := by
      have := hz; change zmodMulPowMap a n (j : ZMod (l ^ a)) = 0 at this; rw [zmodMulPowMap_int] at this; push_cast; exact this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, pow_add, mul_comm ((l : ℤ) ^ a),
      mul_dvd_mul_iff_left (pow_ne_zero _ hl)] at h0
    change ((j : ℤ) : ZMod (l ^ a)) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h0
  · rw [ModuleCat.epi_iff_surjective]; exact fun w => ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow l (Nat.le_add_left n a)) (ZMod (l ^ n))) w

theorem reduction_comp_zmodMulPowMap {a a' : ℕ} (n : ℕ) (h : a' ≤ a) :
    Zn.r h ≫ zmodMulPowMap (l := l) a' n = zmodMulPowMap a n ≫ Zn.r (Nat.add_le_add_right h n) := by
  ext z
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective (show ZMod (l ^ a) from z)
  change zmodMulPowHom a' n (ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ a')) (j : ZMod (l ^ a))) =
    ZMod.castHom (pow_dvd_pow l (Nat.add_le_add_right h n)) (ZMod (l ^ (a' + n))) (zmodMulPowHom a n (j : ZMod (l ^ a)))
  rw [map_intCast, zmodMulPowHom_int, zmodMulPowHom_int, map_mul, map_pow, map_natCast, map_intCast]

def zmodPowShortComplexMap {a a' : ℕ} (n : ℕ) (h : a' ≤ a) : zmodPowShortComplex (l := l) a n ⟶ zmodPowShortComplex a' n where
  τ₁ := Zn.r h
  τ₂ := Zn.r (Nat.add_le_add_right h n)
  τ₃ := 𝟙 _
  comm₁₂ := reduction_comp_zmodMulPowMap n h
  comm₂₃ := by
    change Zn.r (Nat.add_le_add_right h n) ≫ Zn.r (Nat.le_add_left n a') = Zn.r (Nat.le_add_left n a) ≫ 𝟙 _
    rw [zn_r_comp, Category.comp_id]

theorem ι_r' (a n : ℕ) : zmodMulPowMap a n ≫ Zn.r (Nat.le_add_right a n) = ((l : ℤ_[l]) ^ n) • 𝟙 (Zn l a) := by
  ext z
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective (show ZMod (l ^ a) from z)
  change ZMod.castHom (pow_dvd_pow l (Nat.le_add_right a n)) (ZMod (l ^ a)) (zmodMulPowHom a n (j : ZMod (l ^ a))) =
    ((l : ℤ_[l]) ^ n) • (show Zn l a from (j : ZMod (l ^ a)))
  rw [zn_smul_eq_toZModPow_mul, zmodMulPowHom_int, map_mul, map_pow, map_natCast, map_intCast, map_pow, map_natCast]

theorem r_ι' (a n : ℕ) : Zn.r (Nat.le_add_right a n) ≫ zmodMulPowMap a n = ((l : ℤ_[l]) ^ n) • 𝟙 (Zn l (a + n)) := by
  ext z
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective (show ZMod (l ^ (a + n)) from z)
  change zmodMulPowHom a n (ZMod.castHom (pow_dvd_pow l (Nat.le_add_right a n)) (ZMod (l ^ a)) (j : ZMod (l ^ (a + n)))) =
    ((l : ℤ_[l]) ^ n) • (show Zn l (a + n) from (j : ZMod (l ^ (a + n))))
  rw [zn_smul_eq_toZModPow_mul, map_intCast, zmodMulPowHom_int, map_pow, map_natCast]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X : SmallScheme₂}

theorem torsionCohomology_red_refl (n i : ℕ) (x : TorsionEtaleCohomology l X n i) : red X (le_refl n) i x = x := by
  rw [red, zn_r_refl, ConstantSheafCohomology.map_id]; rfl

theorem torsionCohomology_red_red {n m k : ℕ} (h : m ≤ n) (h' : k ≤ m) (i : ℕ) (x : TorsionEtaleCohomology l X n i) :
    red X h' i (red X h i x) = red X (h'.trans h) i x := by
  simp only [red]; rw [← zn_r_comp h h', ConstantSheafCohomology.map_comp]; rfl

theorem torsionCohomology_smul_eq_of_toZModPow_eq (n i : ℕ) (c c' : ℤ_[l]) (h : PadicInt.toZModPow n c = PadicInt.toZModPow n c')
    (x : TorsionEtaleCohomology l X n i) : c • x = c' • x := by
  have e1 := ConstantSheafCohomology.map_smul' (X := X) c (𝟙 (Zn l n)) i
  have e2 := ConstantSheafCohomology.map_smul' (X := X) c' (𝟙 (Zn l n)) i
  rw [smul_id_zn_eq_of_toZModPow_eq n c c' h, ConstantSheafCohomology.map_id] at e1
  rw [ConstantSheafCohomology.map_id] at e2
  have := congrArg (fun f => f x) (e1.symm.trans e2)
  simpa using this

theorem torsionCohomology_pow_smul_eq_zero (n i : ℕ) (x : TorsionEtaleCohomology l X n i) : ((l : ℤ_[l]) ^ n) • x = 0 := by
  rw [torsionCohomology_smul_eq_of_toZModPow_eq n i _ 0 (by rw [map_pow, map_natCast, map_zero, ← Nat.cast_pow, ZMod.natCast_self]) x, zero_smul]

theorem exists_map_inclusion_eq_of_red_eq_zero (a n i : ℕ) (x : TorsionEtaleCohomology l X (a + n) i) (hx : red X (Nat.le_add_left n a) i x = 0) :
    ∃ y : TorsionEtaleCohomology l X a i, ConstantSheafCohomology.map X (zmodMulPowMap a n) i y = x := by
  have hS := (zmodPowShortComplex_exact (l := l) a n).map_of_exact (cst ℤ_[l] X)
  exact Ext.covariant_sequence_exact₂ (one ℤ_[l] X) hS x hx

def bocksteinConnecting (a n i : ℕ) (y : TorsionEtaleCohomology l X n i) : TorsionEtaleCohomology l X a (i + 1) :=
  y.comp ((zmodPowShortComplex_exact (l := l) a n).map_of_exact (cst ℤ_[l] X)).extClass rfl

theorem exists_red_eq_of_connecting_eq_zero (a n i : ℕ) (y : TorsionEtaleCohomology l X n i) (hy : bocksteinConnecting a n i y = 0) :
    ∃ x : TorsionEtaleCohomology l X (a + n) i, red X (Nat.le_add_left n a) i x = y := by
  have hS := (zmodPowShortComplex_exact (l := l) a n).map_of_exact (cst ℤ_[l] X)
  exact Ext.covariant_sequence_exact₃ (one ℤ_[l] X) hS y rfl hy

theorem connecting_smul_torsionCohomology (a n i : ℕ) (c : ℤ_[l]) (y : TorsionEtaleCohomology l X n i) : bocksteinConnecting a n i (c • y) = c • bocksteinConnecting a n i y :=
  Ext.smul_comp _ _ _ _

theorem gen_ι_δ {C : Type*} [Category C] [Abelian C] [HasExt.{0} C] {S : ShortComplex C} (hS : S.ShortExact)
    {Y : C} {i : ℕ} (y : Ext.{0} Y S.X₃ i) : (y.comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero _) = 0 := by
  rw [Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.comp_zero]

theorem ext_comp_extClass_naturality {C : Type*} [Category C] [Abelian C] [HasExt.{0} C] {X₁ X₂ X₁' X₂' X₃ : C}
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {w : f ≫ g = 0} {f' : X₁' ⟶ X₂'} {g' : X₂' ⟶ X₃} {w' : f' ≫ g' = 0}
    (h₁ : (ShortComplex.mk f g w).ShortExact) (h₂ : (ShortComplex.mk f' g' w').ShortExact) (t₁ : X₁ ⟶ X₁')
    (t₂ : X₂ ⟶ X₂') (t₃ : X₃ ⟶ X₃) (c₁ : t₁ ≫ f' = f ≫ t₂) (c₂ : t₂ ≫ g' = g ≫ t₃) (ht₃ : t₃ = 𝟙 X₃)
    {Y : C} {i : ℕ} (y : Ext.{0} Y X₃ i) :
    (y.comp h₁.extClass rfl).comp (Ext.mk₀ t₁) (add_zero _) = y.comp h₂.extClass rfl := by
  have := h₁.extClass_naturality h₂ ⟨t₁, t₂, t₃, c₁, c₂⟩
  dsimp only at this
  rw [Ext.comp_assoc_of_third_deg_zero, this, ht₃, Ext.mk₀_id_comp]

theorem zmodMulPowMap_bocksteinConnecting (a n i : ℕ) (y : TorsionEtaleCohomology l X n i) : ConstantSheafCohomology.map X (zmodMulPowMap a n) (i + 1) (bocksteinConnecting (X := X) a n i y) = 0 :=
  gen_ι_δ ((zmodPowShortComplex_exact (l := l) a n).map_of_exact (cst ℤ_[l] X)) y

theorem red_δ {a a' : ℕ} (n i : ℕ) (h : a' ≤ a) (y : TorsionEtaleCohomology l X n i) :
    red X h (i + 1) (bocksteinConnecting a n i y) = bocksteinConnecting a' n i y := by
  have hS := (zmodPowShortComplex_exact (l := l) a n).map_of_exact (cst ℤ_[l] X)
  have hS' := (zmodPowShortComplex_exact (l := l) a' n).map_of_exact (cst ℤ_[l] X)
  exact ext_comp_extClass_naturality hS hS' _ _ _ ((cst ℤ_[l] X).mapShortComplex.map (zmodPowShortComplexMap (l := l) n h)).comm₁₂
    ((cst ℤ_[l] X).mapShortComplex.map (zmodPowShortComplexMap (l := l) n h)).comm₂₃ ((cst ℤ_[l] X).map_id _) y

theorem red_map_inclusion_eq_pow_smul (a n i : ℕ) (y : TorsionEtaleCohomology l X a i) :
    red X (Nat.le_add_right a n) i (ConstantSheafCohomology.map X (zmodMulPowMap a n) i y) = ((l : ℤ_[l]) ^ n) • y := by
  rw [red, ← LinearMap.comp_apply, ← ConstantSheafCohomology.map_comp, ι_r', ConstantSheafCohomology.map_smul', ConstantSheafCohomology.map_id]; rfl

theorem map_inclusion_red_eq_pow_smul (a n i : ℕ) (x : TorsionEtaleCohomology l X (a + n) i) :
    ConstantSheafCohomology.map X (zmodMulPowMap a n) i (red X (Nat.le_add_right a n) i x) = ((l : ℤ_[l]) ^ n) • x := by
  rw [red, ← LinearMap.comp_apply, ← ConstantSheafCohomology.map_comp, r_ι', ConstantSheafCohomology.map_smul', ConstantSheafCohomology.map_id]; rfl

theorem red_map_inclusion_naturality {a a' : ℕ} (n i : ℕ) (h : a' ≤ a) (y : TorsionEtaleCohomology l X a i) :
    red X (Nat.add_le_add_right h n) i (ConstantSheafCohomology.map X (zmodMulPowMap a n) i y) = ConstantSheafCohomology.map X (zmodMulPowMap a' n) i (red X h i y) := by
  simp only [red]; rw [← LinearMap.comp_apply, ← ConstantSheafCohomology.map_comp, ← LinearMap.comp_apply, ← ConstantSheafCohomology.map_comp, reduction_comp_zmodMulPowMap]

theorem red_surj (i : ℕ) (h : ∀ n, Subsingleton (TorsionEtaleCohomology l X n (i + 1))) {n m : ℕ} (e : m ≤ n) :
    Function.Surjective (red (l := l) X e i) := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + m := ⟨n - m, by omega⟩
  intro y
  exact exists_red_eq_of_connecting_eq_zero a m i y (Subsingleton.elim _ _)

theorem red_ker (i : ℕ) (h : ∀ n, Subsingleton (TorsionEtaleCohomology l X n (i + 1))) {n m : ℕ} (e : m ≤ n) (x : TorsionEtaleCohomology l X n i)
    (hx : red X e i x = 0) : ∃ y, x = (l : ℤ_[l]) ^ m • y := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + m := ⟨n - m, by omega⟩
  obtain ⟨z, rfl⟩ := exists_map_inclusion_eq_of_red_eq_zero a m i x hx
  obtain ⟨y, rfl⟩ := red_surj i h (Nat.le_add_right a m) z
  exact ⟨y, map_inclusion_red_eq_pow_smul a m i y⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Abelian
noncomputable section
namespace EtaleCohomologyTheory

theorem exists_compatible_of_finite_inverse_system {H : ℕ → Type} (r : ∀ {n m : ℕ}, m ≤ n → H n → H m)
    (r_id : ∀ n (x : H n), r (le_refl n) x = x)
    (r_comp : ∀ {n m k : ℕ} (h : m ≤ n) (h' : k ≤ m) x, r h' (r h x) = r (h'.trans h) x)
    (P : ∀ n, H n → Prop) (fin : ∀ n, Finite {x // P n x}) (ne : ∀ n, ∃ x, P n x)
    (hP : ∀ {n m : ℕ} (h : m ≤ n) x, P n x → P m (r h x)) :
    ∃ s : ∀ n, H n, (∀ n, P n (s n)) ∧ ∀ n m (h : m ≤ n), r h (s n) = s m := by
  let F : ℕᵒᵖ ⥤ Type :=
    { obj := fun n => {x // P n.unop x}
      map := fun {n m} f => TypeCat.ofHom (fun x => ⟨r (leOfHom f.unop) x.1, hP _ _ x.2⟩)
      map_id := fun n => by ext x; exact r_id _ x.1
      map_comp := fun f g => by ext x; exact (r_comp _ _ x.1).symm }
  have : ∀ j, Finite (F.obj j) := fun j => fin j.unop
  have : ∀ j, Nonempty (F.obj j) := fun j => let ⟨x, hx⟩ := ne j.unop; ⟨⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun n => (s (Opposite.op n)).1, fun n => (s (Opposite.op n)).2, fun n m h => ?_⟩
  exact congrArg Subtype.val (hs (homOfLE h).op)

variable {l : ℕ} [Fact l.Prime] {X : SmallScheme₂}

def AllFin (l : ℕ) [Fact l.Prime] (X : SmallScheme₂) : Prop := ∀ n i, Finite (TorsionEtaleCohomology l X n i)

theorem red_tl_apply {i : ℕ} (x : IntegralAdicCohomology l X i) {n m : ℕ} (h : m ≤ n) : red X h i (x.1 n) = x.1 m := x.2 n m h

theorem AllFin.ker (h : AllFin l X) (i n : ℕ) (x : IntegralAdicCohomology l X i) (hx : x.1 n = 0) :
    ∃ y : IntegralAdicCohomology l X i, x = (l : ℤ_[l]) ^ n • y := by
  have : ∀ m, Finite (TorsionEtaleCohomology l X m i) := fun m => h m i
  obtain ⟨s, hs, hc⟩ := exists_compatible_of_finite_inverse_system (H := fun a => TorsionEtaleCohomology l X a i) (fun e z => red X e i z)
    (fun a z => torsionCohomology_red_refl a i z) (fun e e' z => torsionCohomology_red_red e e' i z)
    (fun a z => ConstantSheafCohomology.map X (zmodMulPowMap a n) i z = x.1 (a + n)) (fun a => inferInstance)
    (fun a => exists_map_inclusion_eq_of_red_eq_zero a n i _ (by rw [red_tl_apply]; exact hx))
    (fun {a a'} e z hz => by rw [← red_map_inclusion_naturality n i e z, hz, red_tl_apply])
  refine ⟨⟨s, fun a b e => hc a b e⟩, Subtype.ext <| funext fun a => ?_⟩
  show x.1 a = (l : ℤ_[l]) ^ n • s a
  rw [← red_map_inclusion_eq_pow_smul a n i (s a), hs a, red_tl_apply]

def compatibleSeqSubring (l : ℕ) : Subring (∀ n, ZMod (l ^ n)) where
  carrier := {s | ∀ n m (h : m ≤ n), ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) (s n) = s m}
  mul_mem' := fun ha hb n m h => by simp only [Pi.mul_apply, map_mul, ha n m h, hb n m h]
  one_mem' := fun n m h => by simp only [Pi.one_apply, map_one]
  add_mem' := fun ha hb n m h => by simp only [Pi.add_apply, map_add, ha n m h, hb n m h]
  zero_mem' := fun n m h => by simp only [Pi.zero_apply, map_zero]
  neg_mem' := fun ha n m h => by simp only [Pi.neg_apply, map_neg, ha n m h]

theorem exists_padicInt_of_compatible_zmod (s : ∀ n, ZMod (l ^ n))
    (hs : ∀ n m (h : m ≤ n), ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) (s n) = s m) :
    ∃ z : ℤ_[l], ∀ n, PadicInt.toZModPow n z = s n := by
  let f : ∀ k : ℕ, compatibleSeqSubring l →+* ZMod (l ^ k) := fun k => (Pi.evalRingHom _ k).comp (compatibleSeqSubring l).subtype
  have fc : ∀ (k1 k2) (hk : k1 ≤ k2), (ZMod.castHom (pow_dvd_pow l hk) _).comp (f k2) = f k1 :=
    fun k1 k2 hk => RingHom.ext fun x => x.2 k2 k1 hk
  refine ⟨PadicInt.lift fc ⟨s, hs⟩, fun n => ?_⟩
  rw [← RingHom.comp_apply, PadicInt.lift_spec]; rfl

theorem exists_lim_fun {A : Type} [AddCommGroup A] [Module ℤ_[l] A] (t : ∀ n, A →ₗ[ℤ_[l]] Zn l n)
    (h : ∀ n m (e : m ≤ n) x, Zn.r e (t n x) = t m x) :
    ∃! T : A →ₗ[ℤ_[l]] ℤ_[l], ∀ n x, (PadicInt.toZModPow n (T x) : ZMod (l ^ n)) = t n x := by
  have ex := fun x : A => exists_padicInt_of_compatible_zmod (fun n => (show ZMod (l ^ n) from t n x)) (fun n m e => h n m e x)
  choose T hT using ex
  refine ⟨{ toFun := T, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ }, fun n x => hT x n, ?_⟩
  · refine PadicInt.ext_of_toZModPow.mp fun n => ?_
    rw [map_add, hT, hT, hT, map_add]; rfl
  · refine PadicInt.ext_of_toZModPow.mp fun n => ?_
    rw [RingHom.id_apply, smul_eq_mul, map_mul, hT, hT, map_smul]; rfl
  · intro T' hT'
    refine LinearMap.ext fun x => PadicInt.ext_of_toZModPow.mp fun n => ?_
    rw [hT']; exact (hT x n).symm

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]
section abs
variable (T : SmallScheme₂ → ℕ → Type) [∀ X i, AddCommMonoid (T X i)] [∀ X i, Module ℤ_[l] (T X i)]
  (P : ∀ {X Y : SmallScheme₂}, (X ⟶ Y) → ∀ i, T Y i →ₗ[ℤ_[l]] T X i) (R : ∀ {X Y : SmallScheme₂}, (X ⟶ Y) → ∀ i, T X i →ₗ[ℤ_[l]] T Y i)
def mkCoh : UnitarySimilitudeShimura.Coh l where
  H X i := ModuleCat.of ℚ_[l] (ℚ_[l] ⊗[ℤ_[l]] T X i)
  pull f i := (P f i).baseChange ℚ_[l]
  tr c i := (R c i).baseChange ℚ_[l]
theorem mkCoh_trace {X C : SmallScheme₂} (c a : C ⟶ X) (γ : X ⟶ X) (i : ℕ) (u v : Module.End ℚ_[l] ((mkCoh T P R).H X i))
    (hu : u = (mkCoh T P R).tr c i ∘ₗ (mkCoh T P R).pull a i) (hv : v = (mkCoh T P R).pull γ i) :
    LinearMap.trace ℚ_[l] ((mkCoh T P R).H X i) (u * v) =
      LinearMap.trace ℚ_[l] _ ((R c i ∘ₗ P a i ∘ₗ P γ i).baseChange ℚ_[l]) := by
  subst hu hv
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]; rfl
theorem mkCoh_cont {X : SmallScheme₂} {i : ℕ} {Γ : Type} [TopologicalSpace Γ] (S : Set Γ) (γ : Γ → (X ⟶ X))
    (H : ∀ (x : ℚ_[l] ⊗[ℤ_[l]] T X i) (φ : Module.Dual ℚ_[l] (ℚ_[l] ⊗[ℤ_[l]] T X i)),
      ContinuousOn (fun g => φ ((P (γ g) i).baseChange ℚ_[l] x)) S)
    (x : (mkCoh T P R).H X i) (φ : Module.Dual ℚ_[l] ((mkCoh T P R).H X i)) :
    ContinuousOn (fun g => φ ((mkCoh T P R).pull (γ g) i x)) S := H x φ
end abs
theorem W_eq_mkCoh : W l = mkCoh (fun X i => IntegralAdicCohomology l X i) (fun f i => IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull f (Zn l n) i)
    (fun c i => IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr c (Zn l n) i) := rfl
def wdU {X C : SmallScheme₂} (c a : C ⟶ X) (γ : X ⟶ X) (i : ℕ) : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X i :=
  (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr c (Zn l n) i) ∘ₗ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull a (Zn l n) i) ∘ₗ
    (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull γ (Zn l n) i)
theorem wdU_trace' {X C : SmallScheme₂} (c a : C ⟶ X) (γ : X ⟶ X) (i : ℕ) (V : UnitarySimilitudeShimura.Coh l) (hV : V = W l)
    (u v : Module.End ℚ_[l] (V.H X i)) (hu : u = V.tr c i ∘ₗ V.pull a i) (hv : v = V.pull γ i) :
    LinearMap.trace ℚ_[l] (V.H X i) (u * v) =
      LinearMap.trace ℚ_[l] _ ((wdU (l := l) c a γ i).baseChange ℚ_[l]) := by
  rw [W_eq_mkCoh] at hV
  subst hV
  exact mkCoh_trace _ _ _ c a γ i u v hu hv
theorem wdU_trace {X C : SmallScheme₂} (c a : C ⟶ X) (γ : X ⟶ X) (i : ℕ) (u v : Module.End ℚ_[l] ((W l).H X i))
    (hu : u = (W l).tr c i ∘ₗ (W l).pull a i) (hv : v = (W l).pull γ i) :
    LinearMap.trace ℚ_[l] ((W l).H X i) (u * v) =
      LinearMap.trace ℚ_[l] _ ((wdU (l := l) c a γ i).baseChange ℚ_[l]) := wdU_trace' c a γ i _ rfl u v hu hv
theorem wd_cont' {X : SmallScheme₂} {i : ℕ} {Γ : Type} [TopologicalSpace Γ] (S : Set Γ) (γ : Γ → (X ⟶ X))
    (H : ∀ (x : RationalAdicCohomology l X i) (φ : Module.Dual ℚ_[l] (RationalAdicCohomology l X i)),
      ContinuousOn (fun g => φ ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull (γ g) (Zn l n) i).baseChange ℚ_[l] x)) S)
    (V : UnitarySimilitudeShimura.Coh l) (hV : V = W l) (x : V.H X i) (φ : Module.Dual ℚ_[l] (V.H X i)) :
    ContinuousOn (fun g => φ (V.pull (γ g) i x)) S := by
  rw [W_eq_mkCoh] at hV
  subst hV
  exact mkCoh_cont _ _ _ S γ H x φ
theorem wd_cont {X : SmallScheme₂} {i : ℕ} {Γ : Type} [TopologicalSpace Γ] (S : Set Γ) (γ : Γ → (X ⟶ X))
    (H : ∀ (x : RationalAdicCohomology l X i) (φ : Module.Dual ℚ_[l] (RationalAdicCohomology l X i)),
      ContinuousOn (fun g => φ ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull (γ g) (Zn l n) i).baseChange ℚ_[l] x)) S)
    (x : (W l).H X i) (φ : Module.Dual ℚ_[l] ((W l).H X i)) : ContinuousOn (fun g => φ ((W l).pull (γ g) i x)) S :=
  wd_cont' S γ H _ rfl x φ
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X : SmallScheme₂}

theorem cont_toZModPow (n : ℕ) : Continuous (PadicInt.toZModPow (p := l) n) := by
  rw [continuous_discrete_rng]
  intro b
  rw [Metric.isOpen_iff]
  intro z hz
  refine ⟨(l : ℝ) ^ (-n : ℤ), by have := (Fact.out : l.Prime).pos; positivity, fun w hw => ?_⟩
  have h1 : ‖w - z‖ ≤ (l : ℝ) ^ (-n : ℤ) := le_of_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hw)
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
  rw [h1, hz]

theorem integralAdicCohomology_sum_smul_apply {i r : ℕ} (c : Fin r → ℤ_[l]) (g : Fin r → IntegralAdicCohomology l X i) (n : ℕ) :
    (∑ j, c j • g j).1 n = ∑ j, c j • (g j).1 n := by
  rw [Submodule.coe_sum, Finset.sum_apply]; rfl

theorem integralAdicCohomology_smul_apply {i : ℕ} (c : ℤ_[l]) (x : IntegralAdicCohomology l X i) (n : ℕ) : (c • x).1 n = c • x.1 n := rfl

theorem integralAdicCohomology_apply_eq_zero_of_pow_smul {i : ℕ} (x : IntegralAdicCohomology l X i) (n : ℕ) (y : IntegralAdicCohomology l X i) (hx : x = (l : ℤ_[l]) ^ n • y) : x.1 n = 0 := by
  rw [hx, integralAdicCohomology_smul_apply, torsionCohomology_pow_smul_eq_zero]

theorem exists_generators_mod_pow_integralAdic (h : AllFin l X) (i : ℕ) : ∃ (r : ℕ) (g : Fin r → IntegralAdicCohomology l X i),
    ∀ n (x : IntegralAdicCohomology l X i), ∃ c : Fin r → ℤ_[l], ∃ y : IntegralAdicCohomology l X i, x = ∑ j, c j • g j + (l : ℤ_[l]) ^ n • y := by
  have : Finite (TorsionEtaleCohomology l X 1 i) := h 1 i
  let E := Set.range (fun x : IntegralAdicCohomology l X i => x.1 1)
  let e : Fin (Nat.card E) ≃ E := (Finite.equivFin E).symm
  have hg : ∀ j, ∃ x : IntegralAdicCohomology l X i, x.1 1 = (e j).1 := fun j => (e j).2
  choose g hg using hg
  refine ⟨Nat.card E, g, fun n => ?_⟩
  have step : ∀ y : IntegralAdicCohomology l X i, ∃ d : Fin (Nat.card E) → ℤ_[l], ∃ z : IntegralAdicCohomology l X i, y = ∑ k, d k • g k + (l : ℤ_[l]) • z := by
    intro y
    obtain ⟨j, hj⟩ := e.surjective ⟨y.1 1, y, rfl⟩
    obtain ⟨z, hz⟩ := AllFin.ker h i 1 (y - g j) (by
      rw [Submodule.coe_sub, Pi.sub_apply, hg, hj, sub_self])
    refine ⟨fun k => if k = j then 1 else 0, z, ?_⟩
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [pow_one] at hz; rw [← hz]; abel
  induction n with
  | zero => intro x; exact ⟨0, x, by simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, pow_zero, one_smul, zero_add]⟩
  | succ n ih =>
    intro x
    obtain ⟨c, y, hx⟩ := ih x
    obtain ⟨d, z, hy⟩ := step y
    refine ⟨fun k => c k + (l : ℤ_[l]) ^ n * d k, z, ?_⟩
    rw [hx, hy]
    simp only [smul_add, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib, pow_succ, add_assoc]

theorem AllFin.fg (h : AllFin l X) (i : ℕ) : Module.Finite ℤ_[l] (IntegralAdicCohomology l X i) := by
  obtain ⟨r, g, hg⟩ := exists_generators_mod_pow_integralAdic h i
  refine ⟨Submodule.fg_def.2 ⟨Set.range g, Set.finite_range g, eq_top_iff.2 fun x _ => ?_⟩⟩
  rw [Submodule.mem_span_range_iff_exists_fun]
  let A : ℕ → Set (Fin r → ℤ_[l]) := fun n => {c | (x - ∑ j, c j • g j).1 n = 0}
  have sat : ∀ n c c', (∀ j, PadicInt.toZModPow n (c j) = PadicInt.toZModPow n (c' j)) → c ∈ A n → c' ∈ A n := by
    intro n c c' hc hA
    simp only [A, Set.mem_setOf_eq, Submodule.coe_sub, Pi.sub_apply, integralAdicCohomology_sum_smul_apply] at hA ⊢
    have e : ∑ j, c' j • (g j).1 n = ∑ j, c j • (g j).1 n :=
      Finset.sum_congr rfl fun j _ => torsionCohomology_smul_eq_of_toZModPow_eq n i _ _ (hc j).symm _
    rw [e]; exact hA
  have closed : ∀ n, IsClosed (A n) := by
    intro n
    let F : (Fin r → ℤ_[l]) → (Fin r → ZMod (l ^ n)) := fun c j => PadicInt.toZModPow n (c j)
    have hF : Continuous F := continuous_pi fun j => (cont_toZModPow n).comp (continuous_apply j)
    have e : A n = F ⁻¹' (F '' A n) := by
      ext c; exact ⟨fun hc => ⟨c, hc, rfl⟩, fun ⟨c', hc', e⟩ => sat n c' c (fun j => congrFun e j) hc'⟩
    rw [e]; exact (isClosed_discrete _).preimage hF
  have ne : ∀ n, (A n).Nonempty := by
    intro n
    obtain ⟨c, y, hy⟩ := hg n x
    exact ⟨c, integralAdicCohomology_apply_eq_zero_of_pow_smul _ n y (by rw [hy]; abel)⟩
  have dec : ∀ n, A (n + 1) ⊆ A n := by
    intro n c hc
    simp only [A, Set.mem_setOf_eq] at hc ⊢
    rw [← red_tl_apply (x - ∑ j, c j • g j) (Nat.le_succ n), hc, map_zero]
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A dec ne
    (closed 0).isCompact closed
  rw [Set.mem_iInter] at hc
  refine ⟨c, ?_⟩
  have e : x - ∑ j, c j • g j = 0 := Subtype.ext (funext fun n => hc n)
  rw [sub_eq_zero] at e; exact e.symm

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X : SmallScheme₂}

theorem exists_bounded_pow_torsion (A : Type) [AddCommGroup A] [Module ℤ_[l] A] [Module.Finite ℤ_[l] A] :
    ∃ K : ℕ, ∀ (n : ℕ) (x : A), (l : ℤ_[l]) ^ n • x = 0 → (l : ℤ_[l]) ^ K • x = 0 := by
  have mono : ∀ {a b : ℕ} (_ : a ≤ b) (x : A), (l : ℤ_[l]) ^ a • x = 0 → (l : ℤ_[l]) ^ b • x = 0 := by
    intro a b e x hx
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le e
    rw [add_comm, pow_add, mul_smul, hx, smul_zero]
  let f : ℕ →o Submodule ℤ_[l] A := ⟨fun n => Submodule.torsionBy ℤ_[l] A ((l : ℤ_[l]) ^ n), fun a b e x hx => by
    rw [Submodule.mem_torsionBy_iff] at hx ⊢; exact mono e x hx⟩
  obtain ⟨K, hK⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian ℤ_[l] A) f
  refine ⟨K, fun n x hx => ?_⟩
  have h1 : x ∈ f (max n K) := (Submodule.mem_torsionBy_iff _ _).2 (mono (le_max_left _ _) x hx)
  rw [← hK _ (le_max_right _ _)] at h1
  exact (Submodule.mem_torsionBy_iff _ _).1 h1

theorem AllFin.lift (h : AllFin l X) (i : ℕ) :
    ∃ N : ℕ, ∀ n (y : TorsionEtaleCohomology l X n i), ∃ x : IntegralAdicCohomology l X i, x.1 n = (l : ℤ_[l]) ^ N • y := by
  have := h.fg (i + 1)
  obtain ⟨K, hK⟩ := exists_bounded_pow_torsion (l := l) (IntegralAdicCohomology l X (i + 1))
  refine ⟨K, fun n y => ?_⟩
  let β : IntegralAdicCohomology l X (i + 1) := ⟨fun a => bocksteinConnecting a n i y, fun a a' e => red_δ n i e y⟩
  have h1 : (l : ℤ_[l]) ^ n • β = 0 := Subtype.ext (funext fun a => by
    show (l : ℤ_[l]) ^ n • bocksteinConnecting a n i y = 0
    rw [← red_map_inclusion_eq_pow_smul a n (i + 1), zmodMulPowMap_bocksteinConnecting, map_zero])
  have h2 : ∀ a, bocksteinConnecting a n i ((l : ℤ_[l]) ^ K • y) = 0 := fun a => by
    rw [connecting_smul_torsionCohomology]; exact congrFun (congrArg Subtype.val (hK n β h1)) a
  have : ∀ m, Finite (TorsionEtaleCohomology l X m i) := fun m => h m i
  obtain ⟨s, hs, hc⟩ := exists_compatible_of_finite_inverse_system (H := fun a => TorsionEtaleCohomology l X (a + n) i)
    (fun e z => red X (Nat.add_le_add_right e n) i z)
    (fun a z => torsionCohomology_red_refl (a + n) i z) (fun e e' z => torsionCohomology_red_red _ _ i z)
    (fun a z => red X (Nat.le_add_left n a) i z = (l : ℤ_[l]) ^ K • y) (fun a => inferInstance)
    (fun a => exists_red_eq_of_connecting_eq_zero a n i _ (h2 a))
    (fun {a a'} e z hz => by rw [torsionCohomology_red_red]; exact hz)
  refine ⟨⟨fun a => red X (Nat.le_add_right a n) i (s a), fun a b e => ?_⟩, hs n⟩
  show red X e i (red X (Nat.le_add_right a n) i (s a)) = red X (Nat.le_add_right b n) i (s b)
  rw [← hc a b e, torsionCohomology_red_red, torsionCohomology_red_red]

theorem nondeg_abs {A B : Type} [AddCommGroup A] [Module ℤ_[l] A] [AddCommGroup B] [Module ℤ_[l] B]
    (P : A →ₗ[ℤ_[l]] B →ₗ[ℤ_[l]] ℤ_[l]) (P' : ℚ_[l] ⊗[ℤ_[l]] A →ₗ[ℚ_[l]] ℚ_[l] ⊗[ℤ_[l]] B →ₗ[ℚ_[l]] ℚ_[l])
    (hP : ∀ x y, P' (1 ⊗ₜ x) (1 ⊗ₜ y) = (P x y : ℚ_[l])) (N : ℕ)
    (ht : ∀ t : A, (∀ s, P t s = 0) → (l : ℤ_[l]) ^ N • t = 0) (x : ℚ_[l] ⊗[ℤ_[l]] A) (hx : ∀ y, P' x y = 0) :
    x = 0 := by
  obtain ⟨⟨t, c⟩, hc⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[l]) (TensorProduct.mk ℤ_[l] ℚ_[l] A 1) x
  have hc' : (algebraMap ℤ_[l] ℚ_[l] c.1) • x = 1 ⊗ₜ t := by rw [algebraMap_smul]; exact hc
  have h1 : (l : ℤ_[l]) ^ N • t = 0 := ht t fun s => by
    have e := hP t s
    rw [← hc', map_smul, LinearMap.smul_apply, hx, smul_zero] at e
    exact Subtype.ext e.symm
  have h2 : (algebraMap ℤ_[l] ℚ_[l] ((l : ℤ_[l]) ^ N * c.1)) • x = 0 := by
    rw [map_mul, mul_smul, hc', algebraMap_smul, ← TensorProduct.tmul_smul, h1, TensorProduct.tmul_zero]
  refine (smul_eq_zero.1 h2).resolve_left ?_
  rw [map_eq_zero_iff _ (IsFractionRing.injective ℤ_[l] ℚ_[l])]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)) (nonZeroDivisors.ne_zero c.2)

theorem AllFin.nondeg (h : AllFin l X) (i j : ℕ) (b : ∀ n, TorsionEtaleCohomology l X n i →ₗ[ℤ_[l]] TorsionEtaleCohomology l X n j →ₗ[ℤ_[l]] Zn l n)
    (hb : ∀ n x, (∀ y, b n x y = 0) → x = 0) (B : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X j →ₗ[ℤ_[l]] ℤ_[l])
    (hB : ∀ n x y, (PadicInt.toZModPow n (B x y) : ZMod (l ^ n)) = b n (x.1 n) (y.1 n))
    (B' : RationalAdicCohomology l X i →ₗ[ℚ_[l]] RationalAdicCohomology l X j →ₗ[ℚ_[l]] ℚ_[l])
    (hB' : ∀ x y, B' (1 ⊗ₜ x) (1 ⊗ₜ y) = (B x y : ℚ_[l])) (x : RationalAdicCohomology l X i) (hx : ∀ y, B' x y = 0) : x = 0 := by
  obtain ⟨N, hN⟩ := h.lift j
  refine nondeg_abs B B' hB' N (fun t ht => Subtype.ext (funext fun n => hb n _ fun y => ?_)) x hx
  obtain ⟨s, hs⟩ := hN n y
  have e := hB n t s
  rw [ht s, map_zero, hs, map_smul] at e
  show b n ((l : ℤ_[l]) ^ N • t.1 n) y = 0
  rw [map_smul, LinearMap.smul_apply]
  exact e.symm

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X : SmallScheme₂}

theorem AllFin.cont (h : AllFin l X) (i : ℕ) {Γ : Type} [TopologicalSpace Γ] (S : Set Γ)
    (u : Γ → (IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X i))
    (hu : ∀ (x : IntegralAdicCohomology l X i) n, ∀ g ∈ S, ∀ᶠ g' in nhdsWithin g S, (u g' x).1 n = (u g x).1 n)
    (x : RationalAdicCohomology l X i) (φ : Module.Dual ℚ_[l] (RationalAdicCohomology l X i)) :
    ContinuousOn (fun g => φ ((u g).baseChange ℚ_[l] x)) S := by
  have := h.fg i
  refine continuousOn_dual_baseChange_apply S u (fun x n g hg => (hu x n g hg).mono fun g' e => h.ker i n _ ?_) x φ
  rw [Submodule.coe_sub, Pi.sub_apply, e, sub_self]

theorem AllFin.dual_families (h : AllFin l X) (i j : ℕ) (B : IntegralAdicCohomology l X j →ₗ[ℤ_[l]] IntegralAdicCohomology l X i →ₗ[ℤ_[l]] ℤ_[l])
    (B' : RationalAdicCohomology l X j →ₗ[ℚ_[l]] RationalAdicCohomology l X i →ₗ[ℚ_[l]] ℚ_[l]) (hB' : ∀ x y, B' (1 ⊗ₜ x) (1 ⊗ₜ y) = (B x y : ℚ_[l]))
    (h₁ : ∀ x, (∀ y, B' x y = 0) → x = 0) (h₂ : ∀ y, (∀ x, B' x y = 0) → y = 0) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (r : ℕ) (a : Fin r → IntegralAdicCohomology l X i) (b : Fin r → IntegralAdicCohomology l X j),
      (∀ p q, B (b p) (a q) = if p = q then (l : ℤ_[l]) ^ N else 0) ∧
      (∀ n (y : TorsionEtaleCohomology l X n i), (l : ℤ_[l]) ^ N • y ∈ Submodule.span ℤ_[l] (Set.range fun p => (a p).1 n)) ∧
      ∀ U : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X i, (l : ℚ_[l]) ^ N * LinearMap.trace ℚ_[l] _ (U.baseChange ℚ_[l]) =
        ∑ p, (B (b p) (U (a p)) : ℚ_[l]) := by
  have := h.fg i
  have := h.fg j
  obtain ⟨M, hM⟩ := exists_families_pow_mul_trace_baseChange_eq B B' hB' h₁ h₂
  obtain ⟨K, hK⟩ := h.lift i
  refine ⟨M + K, fun N hN => ?_⟩
  obtain ⟨r, a, b, e₁, e₂, e₃⟩ := hM N (le_trans (Nat.le_add_right M K) hN)
  refine ⟨r, a, b, e₁, fun n y => ?_, e₃⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨s, hs⟩ := hK n y
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (e₂ s)
  have e : ∑ p, c p • (a p).1 n = (l : ℤ_[l]) ^ M • s.1 n := by
    rw [← integralAdicCohomology_sum_smul_apply, hc, integralAdicCohomology_smul_apply]
  rw [pow_add, pow_add, mul_smul, mul_smul, ← hs, ← e]
  exact Submodule.smul_mem _ _ ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, rfl⟩)

end EtaleCohomologyTheory
end
end
