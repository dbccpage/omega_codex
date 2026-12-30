import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.LatticeCoordinateChange

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem lat_red {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) (P : Polynomial K) :
    ∃ P' : Polynomial k, ∀ i, P'.coeff i = π (P.coeff i) := by
  refine ⟨∑ i ∈ P.support, Polynomial.monomial i (π (P.coeff i)), fun i => ?_⟩
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h0
  · rfl
  · rw [not_not.1 h0, h.zero]

theorem lat_mul {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) (A B : Polynomial K) (A' B' : Polynomial k)
    (hA : ∀ i, A.coeff i ∈ O) (hB : ∀ i, B.coeff i ∈ O) (hA' : ∀ i, A'.coeff i = π (A.coeff i)) (hB' : ∀ i, B'.coeff i = π (B.coeff i)) (i : ℕ) :
    (A' * B').coeff i = π ((A * B).coeff i) := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, h.sum _ _ fun _ _ => mul_mem (hA _) (hB _)]
  exact Finset.sum_congr rfl fun x _ => by rw [h.mul _ (hA _) _ (hB _), hA', hB']

theorem lat_line {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) (c ρ : K) (hρ : ρ ≠ 0) {n : ℕ} (u : Fin n → RatFunc K) :
    ∃ A : Fin n → Polynomial K, ∀ x : Fin n → K, ((∀ d, ∑ l, x l * (A l).coeff d = 0) → ∑ l, RatFunc.C (x l) * u l = 0) ∧
      ((∀ d, ∑ l, x l * (A l).coeff d ∈ O) → (∃ u', G0 O π c ρ (∑ l, RatFunc.C (x l) * u l) u') ∧
        (G0 O π c ρ (∑ l, RatFunc.C (x l) * u l) 0 → ∀ d, π (∑ l, x l * (A l).coeff d) = 0)) := by
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Polynomial K)) u
  choose Q hQ using hD
  have hD0 : (D : Polynomial K) ≠ 0 := nonZeroDivisors.ne_zero D.2
  obtain ⟨B0, hB0⟩ := exists_aeval_affineCoord_eq_algebraMap c ρ hρ D
  choose A0 hA0 using fun l => exists_aeval_affineCoord_eq_algebraMap c ρ hρ (Q l)
  have hB00 : B0 ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at hB0
    exact hD0 hB0
  obtain ⟨i, hi, hm⟩ := lat_max O B0.coeff (B0.support.finite_toSet.subset fun i hi => by simpa using hi)
    ⟨B0.natDegree, Polynomial.leadingCoeff_ne_zero.2 hB00⟩
  set t : RatFunc K := (RatFunc.X - RatFunc.C c) / RatFunc.C ρ with ht
  set B := Polynomial.C (B0.coeff i)⁻¹ * B0 with hB
  have hBO : ∀ d, B.coeff d ∈ O := fun d => by rw [hB, Polynomial.coeff_C_mul]; exact hm d
  obtain ⟨B', hB'⟩ := lat_red h B
  have hB'0 : B' ≠ 0 := by
    rintro rfl
    have := hB' i
    rw [hB, Polynomial.coeff_C_mul, inv_mul_cancel₀ hi, h.one, Polynomial.coeff_zero] at this
    exact zero_ne_one this
  have hBt : Polynomial.aeval t B ≠ 0 := fun e => by
    have := lat_inj c ρ hρ B e
    rw [this] at hB'
    exact hB'0 (Polynomial.ext fun d => by simp [hB', h.zero])
  refine ⟨fun l => Polynomial.C (B0.coeff i)⁻¹ * A0 l, fun x => ?_⟩
  set P := ∑ l, Polynomial.C (x l) * (Polynomial.C (B0.coeff i)⁻¹ * A0 l) with hP
  have hc : ∀ d, ∑ l, x l * (Polynomial.C (B0.coeff i)⁻¹ * A0 l).coeff d = P.coeff d := fun d => by
    rw [hP, Polynomial.finset_sum_coeff]
    exact Finset.sum_congr rfl fun l _ => (Polynomial.coeff_C_mul _).symm
  have he : (∑ l, RatFunc.C (x l) * u l) * Polynomial.aeval t B = Polynomial.aeval t P := by
    rw [hP, hB, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [map_mul, hB0, hA0, hQ, Algebra.smul_def, Polynomial.aeval_C, RatFunc.algebraMap_eq_C]
    ring
  simp only [hc]
  generalize (∑ l, RatFunc.C (x l) * u l) = w at he ⊢
  obtain ⟨P', hP'⟩ := lat_red h P
  refine ⟨fun h0 => ?_, fun hO => ⟨⟨algebraMap _ _ P' / algebraMap _ _ B', P, B, P', B', fun d => ⟨hO d, hBO d, hP' d, hB' d⟩, hB'0, he, ?_⟩, ?_⟩⟩
  · have : P = 0 := Polynomial.ext fun d => by simpa using h0 d
    rw [this, map_zero] at he
    exact (mul_eq_zero.1 he).resolve_right hBt
  · exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hB'0)
  · rintro ⟨A1, B1, A1', B1', hc1, hB1, he1, he2⟩ d
    rw [zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at he2
    have e1 : P * B1 = A1 * B := by
      rw [← sub_eq_zero]
      apply lat_inj c ρ hρ
      rw [map_sub, map_mul, map_mul, ← he1, ← ht, ← he]
      ring
    have e2 : P' * B1' = A1' * B' := Polynomial.ext fun d => by
      rw [lat_mul h P B1 P' B1' hO (fun i => (hc1 i).2.1) hP' (fun i => (hc1 i).2.2.2),
        lat_mul h A1 B A1' B' (fun i => (hc1 i).1) hBO (fun i => (hc1 i).2.2.1) hB', e1]
    rw [he2, zero_mul] at e2
    rw [← hP', (mul_eq_zero.1 e2).resolve_right hB1, Polynomial.coeff_zero]

theorem lat_fld {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) (c ρ : K) (hρ : ρ ≠ 0) (M : CoordinatisedFunctionField K)
    (b : Module.Basis (Fin M.deg) (RatFunc K) M.F) {n : ℕ} (g : Fin n → M.F) :
    ∃ A : Fin M.deg → Fin n → Polynomial K, ∀ x : Fin n → K, ((∀ m d, ∑ l, x l * (A m l).coeff d = 0) → ∑ l, x l • g l = 0) ∧
      ((∀ m d, ∑ l, x l * (A m l).coeff d ∈ O) → (∀ m, ∃ u', G0 O π c ρ (b.repr (∑ l, x l • g l) m) u') ∧
        ((∀ m, G0 O π c ρ (b.repr (∑ l, x l • g l) m) 0) → ∀ m d, π (∑ l, x l * (A m l).coeff d) = 0)) := by
  choose A hA using fun m => lat_line h c ρ hρ fun l => b.repr (g l) m
  refine ⟨A, fun x => ?_⟩
  have e : ∀ m, b.repr (∑ l, x l • g l) m = ∑ l, RatFunc.C (x l) * b.repr (g l) m := fun m => by
    rw [map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← algebraMap_smul (RatFunc K) (x l) (g l), map_smul, Finsupp.smul_apply, smul_eq_mul, RatFunc.algebraMap_eq_C]
  simp only [e]
  refine ⟨fun h0 => ?_, fun hO => ⟨fun m => ((hA m x).2 (hO m)).1, fun h0 m => ((hA m x).2 (hO m)).2 (h0 m)⟩⟩
  apply b.repr.injective
  ext m
  rw [e, (hA m x).1 (h0 m)]
  simp

theorem lat_of_ga1_ga2 : GaussValueGroupApproximation → GaussValuationsDefectless → LatticesReduceFullDimension := by
  intro h1 h2 K _ _ _ k _ _ _ O π h A I _ _ M c ρ s Φ n ω hn hω
  have hρ : ∀ j, ρ j ≠ 0 := fun j => (hn j).1
  have hs := fun a => (h1 K k O π h (M a) I c ρ (Φ a) hρ).1
  choose b hb using fun a j => (h2 K k O π h (M a) I c ρ (Φ a) hρ j).2.2.1
  choose B hB using fun a j => lat_fld h (c j) (ρ j) (hρ j) (M a) (b a j) fun l => (M a).κ (s j) * ω l a
  have hw : ∀ (x : Fin n → K) a j, ∑ l, x l • ((M a).κ (s j) * ω l a) = (M a).κ (s j) * (∑ l, x l • ω l) a := fun x a j => by
    rw [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, mul_smul_comm]
  simp only [hw] at hB
  let φ : (Σ a, (Φ a).V × Fin (M a).deg) × ℕ → (Fin n → K) →ₗ[K] K := fun i =>
    Fintype.linearCombination K fun l => (B i.1.1 ((Φ i.1.1).i i.1.2.1) i.1.2.2 l).coeff i.2
  have hφ : ∀ a v m d x, φ (⟨a, v, m⟩, d) x = ∑ l, x l * (B a ((Φ a).i v) m l).coeff d := fun a v m d x => by
    simp [φ, Fintype.linearCombination_apply]
  obtain ⟨p, e, -, hO, hd⟩ := lat_pure O φ (fun x => by
      refine (Set.finite_iUnion fun i : (Σ a, (Φ a).V × Fin (M a).deg) × Fin n =>
        (B i.1.1 ((Φ i.1.1).i i.1.2.1) i.1.2.2 i.2).support.finite_toSet.image (Prod.mk i.1)).subset ?_
      rintro ⟨⟨a, v, m⟩, d⟩ hi
      rw [Set.mem_setOf_eq, hφ] at hi
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      exact Set.mem_iUnion.2 ⟨(⟨a, v, m⟩, l), d, by simpa using right_ne_zero_of_mul hl, rfl⟩)
    (fun x hx => by
      refine funext (Fintype.linearIndependent_iff.1 hω x (funext fun a => ?_))
      obtain ⟨v, -⟩ := hs a (Classical.arbitrary I)
      have := (hB a ((Φ a).i v) x).1 fun m d => by rw [← hφ]; exact hx _
      exact (mul_eq_zero.1 this).resolve_left ((map_ne_zero _).2 (hn _).2)) n ⊤ (by simp)
  have hsum : ∀ (y : Fin n → K) m, φ (e m) (∑ l, y l • p l) = y m := fun y m => by
    simp [hd]
  have hcomb : ∀ y : Fin n → K, ∑ l, y l • ∑ m, p l m • ω m = ∑ m, (∑ l, y l • p l) m • ω m := fun y => by
    simp only [Finset.smul_sum, Finset.sum_apply, Finset.sum_smul, Pi.smul_apply, smul_assoc]
    exact Finset.sum_comm
  have hli : LinearIndependent K fun l => ∑ m, p l m • ω m := by
    refine Fintype.linearIndependent_iff.2 fun y hy m => ?_
    rw [hcomb] at hy
    rw [← hsum y m, funext (Fintype.linearIndependent_iff.1 hω _ hy)]
    exact map_zero _
  have hint : ∀ x : Fin n → K, (∀ i, φ i x ∈ O) → ∀ a v, (M a).κ (s ((Φ a).i v)) * (∑ m, x m • ω m) a ∈ (Φ a).R v := fun x hx a v =>
    (hb a _ _).1.2 ((hB a ((Φ a).i v) x).2 fun m d => by rw [← hφ]; exact hx _).1 v rfl
  refine ⟨_, hli, ?_, fun l => hint _ (hO l), ?_⟩
  · haveI : FiniteDimensional K (Submodule.span K (Set.range ω)) := FiniteDimensional.span_of_finite K (Set.finite_range ω)
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) (by rw [finrank_span_eq_card hli, finrank_span_eq_card hω])
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · refine Fintype.linearIndependent_iff.2 fun z hz m => ?_
    choose y hyO hy using fun l => h.sur (z l)
    have hx : ∀ i, φ i (∑ l, y l • p l) ∈ O := fun i => by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact sum_mem fun l _ => mul_mem (hyO l) (hO l i)
    have hsm : ∀ a v, sm ((Φ a).R v) ((M a).κ (s ((Φ a).i v)) * (∑ m, (∑ l, y l • p l) m • ω m) a) := fun a v => by
      refine (((Φ a).rs v).ker _ (hint _ hx a v)).1 ?_
      have hk : ∀ l, (M a).κ (y l) ∈ (Φ a).R v := fun l => (((Φ a).ga v).1 _).2 (hyO l)
      have e1 : (M a).κ (s ((Φ a).i v)) * (∑ m, (∑ l, y l • p l) m • ω m) a =
          ∑ l, (M a).κ (y l) * ((M a).κ (s ((Φ a).i v)) * (∑ m, p l m • ω m) a) := by
        rw [← hcomb, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [Pi.smul_apply, mul_smul_comm, Algebra.smul_def]
      have e2 := congrFun hz ⟨a, v⟩
      rw [Finset.sum_apply] at e2
      rw [e1, ((Φ a).rs v).sum _ _ fun l _ => mul_mem (hk l) (hint _ (hO l) a v)]
      refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) e2
      rw [((Φ a).rs v).mul _ (hk l) _ (hint _ (hO l) a v), (Φ a).cs v _ (hyO l), hy, Pi.smul_apply, Algebra.smul_def]
    rw [← hy, ← hsum y m]
    obtain ⟨⟨a, v, m'⟩, d⟩ := e m
    rw [hφ]
    refine ((hB a ((Φ a).i v) _).2 fun m d => by rw [← hφ]; exact hx _).2 ((hb a _ _).2.1 fun v' hv' => ?_) m' d
    rw [← hv']
    exact hsm a v'

end ProPGrothendieck.NodalCurveReduction
