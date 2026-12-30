import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements

noncomputable section
namespace ProPGrothendieck.IR
open Matrix Module
theorem exists_matrix_rep_of_right_action {R F N I : Type} [CommRing R] [AddCommGroup F] [Module R F] [Monoid N] [Fintype I] [DecidableEq I] {β : I → F} (li : LinearIndependent R β) (π : N → F →ₗ[R] F)
    (h1 : ∀ f, π 1 f = f) (h2 : ∀ u v f, π (u * v) f = π v (π u f)) (h : ∀ u a, π u (β a) ∈ Submodule.span R (Set.range β)) : ∃ ρ : N →* Matrix I I R, ∀ u a, π u (β a) = ∑ c, ρ u a c • β c := by
  choose ρ e using fun u a => (Submodule.mem_span_range_iff_exists_fun R).1 (h u a)
  refine ⟨⟨⟨fun u => of (ρ u), Matrix.ext fun a => Fintype.linearIndependent_iffₛ.1 li _ _ ?_⟩, fun u v => Matrix.ext fun a => Fintype.linearIndependent_iffₛ.1 li _ _ ?_⟩, fun u a => (e u a).symm⟩
  · simp [e, h1, one_apply]
  · simp only [of_apply, e, h2, mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm, ← e u a, map_sum]
    simp only [map_smul, ← e v, Finset.smul_sum, smul_smul]
theorem mem_span_powerSeries_of_mem_span_comp {K L I T : Type} [Field K] [Field L] [Fintype I] (ι : PowerSeries K →+* L) (n : Function.Injective ι) (β : I → T → PowerSeries K)
    (li : LinearIndependent K fun a q => PowerSeries.constantCoeff (β a q)) : LinearIndependent L (fun a => ι ∘ β a) ∧ LinearIndependent (PowerSeries K) β ∧
      ∀ g, ι ∘ g ∈ Submodule.span L (Set.range fun a => ι ∘ β a) → g ∈ Submodule.span (PowerSeries K) (Set.range β) := by
  classical
  choose μ hμ using fun b : I => Finsupp.mem_span_range_iff_exists_finsupp.1 ((span_flip_eq_top_iff_linearIndependent.2 li).ge (Submodule.mem_top (x := Pi.single b 1)))
  let γ : (T → PowerSeries K) → I → PowerSeries K := fun g b => ∑ q ∈ (μ b).support, PowerSeries.C (μ b q) * g q
  let G : Matrix I I (PowerSeries K) := of fun a => γ (β a)
  have u : IsUnit G.det := PowerSeries.isUnit_iff_constantCoeff.2 (by
    rw [RingHom.map_det, show PowerSeries.constantCoeff.mapMatrix G = 1 from Matrix.ext fun a b => by
      simpa [G, γ, Finsupp.sum, flip, Pi.single_apply, one_apply] using congrFun (hμ b) a, det_one]
    exact isUnit_one)
  have k : ∀ g (l : I → L), ∑ a, l a • ι ∘ β a = ι ∘ g → l = ι ∘ (γ g ᵥ* G⁻¹) := fun g l e => by
    have : l ᵥ* G.map ι = ι ∘ γ g := funext fun b => by
      have e' : ∀ q, ι (g q) = ∑ a, l a * ι (β a q) := fun q => by simpa using (congrFun e q).symm
      simp only [vecMul, dotProduct, G, γ, map_apply, of_apply, Function.comp, map_sum, map_mul, e', Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    funext b
    rw [Function.comp, RingHom.map_vecMul, ← this, vecMul_vecMul, ← Matrix.map_mul, mul_nonsing_inv _ u, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one]
  have l1 : LinearIndependent L fun a => ι ∘ β a := Fintype.linearIndependent_iff.2 fun l e a => by
    rw [k 0 l (e.trans (funext fun _ => (map_zero ι).symm)), show γ 0 = 0 from funext fun _ => by simp [γ]]
    simp
  refine ⟨l1, Fintype.linearIndependent_iff.2 fun l e a => n ((Fintype.linearIndependent_iff.1 l1 (ι ∘ l) (funext fun q => ?_) a).trans (map_zero _).symm), fun g m => ?_⟩
  · simpa using congrArg ι (congrFun e q)
  · obtain ⟨l, e⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 m
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨γ g ᵥ* G⁻¹, funext fun q => n ?_⟩
    simpa [k g l e] using congrFun e q
theorem span_eq_top_of_gram_det_ne_zero {K A : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (τ : A →ₗ[K] K) {n : ℕ} (d : finrank K A = n) (a : Fin n → A) (h : (of fun i j => τ (a i * a j)).det ≠ 0) :
    Submodule.span K (Set.range a) = ⊤ := by
  refine LinearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.linearIndependent_iff.2 fun c hc => ?_) (by rw [d, Fintype.card_fin])
  by_contra c0
  refine h (exists_vecMul_eq_zero_iff.1 ⟨c, fun e => c0 (congrFun e), funext fun j => ?_⟩)
  simpa [vecMul, dotProduct, Finset.sum_mul] using congrArg (fun z => τ (z * a j)) hc
theorem exists_int_combination_not_mem_submodules {K F I J : Type} [Field K] [CharZero K] [AddCommGroup F] [Module K F] [Fintype I] [Finite J] (W : J → Submodule K F) (l : I → F) (h : ∀ s, ∃ m, l m ∉ W s) :
    ∃ n : I → ℤ, ∀ s, ∑ m, n m • l m ∉ W s := by
  classical
  by_contra! z
  have := Fintype.ofFinite J
  obtain ⟨s, -, f⟩ := Submodule.exists_finiteIndex_of_cover (s := Finset.univ) (p := fun s => ((W s).restrictScalars ℤ).comap (Fintype.linearCombination ℤ l))
    (Set.eq_univ_of_forall fun n => by simpa [Fintype.linearCombination_apply] using z n)
  obtain ⟨m, e⟩ := h s
  have := AddSubgroup.nsmul_index_mem (((W s).restrictScalars ℤ).comap (Fintype.linearCombination ℤ l)).toAddSubgroup (Pi.single m 1)
  refine e ((Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := K)).2 f.1)).1 ?_)
  rw [Nat.cast_smul_eq_nsmul]
  convert this using 0
  simp [-nsmul_eq_mul]
section
variable (P K V : Type) [CommRing P] [IsDomain P] [TopologicalSpace P] [IsTopologicalRing P] [Field K] [Algebra P K] [IsFractionRing P K] [TopologicalSpace V]
def continuousWithDenominator : Submodule K (V → K) where
  carrier := {g | ∃ d : P, d ≠ 0 ∧ ∃ f : V → P, Continuous f ∧ ∀ y, algebraMap P K (f y) = algebraMap P K d * g y}
  zero_mem' := ⟨1, one_ne_zero, 0, continuous_const, fun _ => by simp⟩
  add_mem' := by
    rintro a b ⟨d, n, f, c, e⟩ ⟨d', n', f', c', e'⟩
    refine ⟨d * d', mul_ne_zero n n', d' • f + d • f', (c.const_smul _).add (c'.const_smul _), fun y => ?_⟩
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_add, map_mul, e, e']
    ring
  smul_mem' := by
    rintro a b ⟨d, n, f, c, e⟩
    obtain ⟨s, t, m, rfl⟩ := IsFractionRing.div_surjective P a
    have t0 := nonZeroDivisors.ne_zero m
    refine ⟨d * t, mul_ne_zero n t0, s • f, c.const_smul _, fun y => ?_⟩
    have t1 : algebraMap P K t ≠ 0 := by simpa using t0
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, e]
    field_simp
variable {P K V}
theorem algebraMap_comp_mem_continuousWithDenominator {f : V → P} (c : Continuous f) : algebraMap P K ∘ f ∈ continuousWithDenominator P K V := ⟨1, one_ne_zero, f, c, fun _ => by simp⟩
theorem comp_mem_continuousWithDenominator {U : Type} [TopologicalSpace U] {k : U → V} (c : Continuous k) {g : V → K} (m : g ∈ continuousWithDenominator P K V) : g ∘ k ∈ continuousWithDenominator P K U := by
  obtain ⟨d, n, f, a, e⟩ := m
  exact ⟨d, n, f ∘ k, a.comp c, fun _ => e _⟩
theorem exists_common_denominator_bilinear {A B : Type} [AddCommGroup A] [Module P A] [Module.Finite P A] [AddCommGroup B] [Module P B] [Module.Finite P B] (S : A →ₗ[P] B →ₗ[P] V → K) (h : ∀ a b, S a b ∈ continuousWithDenominator P K V) :
    ∃ (d : P) (T : A →ₗ[P] B →ₗ[P] V → P), d ≠ 0 ∧ ∀ a b, Continuous (T a b) ∧ ∀ y, algebraMap P K (T a b y) = algebraMap P K d * S a b y := by
  classical
  have k : ∀ z, TensorProduct.lift S z ∈ continuousWithDenominator P K V := fun z => by
    induction z with
    | zero => simp
    | tmul a b => exact h a b
    | add a b s t => exact map_add (TensorProduct.lift S) a b ▸ add_mem s t
  choose d n f c e using k
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := P) (M := TensorProduct P A B)
  have : ∀ z, ∃ f : V → P, Continuous f ∧ algebraMap P K ∘ f = (∏ w ∈ s, d w) • TensorProduct.lift S z := fun z => by
    induction hs.ge (Submodule.mem_top (x := z)) using Submodule.span_induction with
    | mem w m => exact ⟨(∏ u ∈ s.erase w, d u) • f w, (c w).const_smul _, by rw [← Finset.prod_erase_mul _ _ m, mul_smul]; funext y; simp [Algebra.smul_def (A := K), e]⟩
    | zero => exact ⟨0, continuous_const, funext fun _ => by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨f, c, e⟩ := a
      obtain ⟨f', c', e'⟩ := b
      exact ⟨f + f', c.add c', by rw [map_add, smul_add, ← e, ← e']; funext y; simp⟩
    | smul r _ _ a =>
      obtain ⟨f, c, e⟩ := a
      exact ⟨r • f, c.const_smul _, by rw [map_smul, smul_comm, ← e]; funext y; simp [Algebra.smul_def]⟩
  choose T c e using fun a b => this (a ⊗ₜ b)
  have e' : ∀ a b y, algebraMap P K (T a b y) = algebraMap P K (∏ w ∈ s, d w) * S a b y := fun a b y => (congrFun (e a b) y).trans (Algebra.smul_def _ _)
  have i := IsFractionRing.injective P K
  refine ⟨_, LinearMap.mk₂ P T ?_ ?_ ?_ ?_, Finset.prod_ne_zero_iff.2 fun w _ => n w, fun a b => ⟨c a b, e' a b⟩⟩ <;> intro a b c <;> funext y <;> apply i <;>
    simp only [e', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def] <;> ring
end
end ProPGrothendieck.IR
