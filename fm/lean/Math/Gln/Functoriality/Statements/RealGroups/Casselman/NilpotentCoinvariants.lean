import Gln.Functoriality.Statements.RealGroups.Casselman.WordLemma
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.CasselmanWordLemma
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
open LocalHarmonicAnalysis.Lr.C (hD Ad_expG_hD_single eq_zero_of_gronwall_rapid_decay)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] (σ : AbMod 𝕜 n V)
def nilpotentActionSpan : Submodule ℂ V := Submodule.span ℂ {x | ∃ i j c y, i < j ∧ x = σ.D (single i j c) y}
abbrev RegularDiagonalElement (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Mx 𝕜 n := hD 𝕜 fun a => (a : ℝ)
set_option maxHeartbeats 1000000 in
theorem nilpotentActionSpan_ne_top (sc : ∀ k, ∃ c : ℂ, ∀ v, σ.PP k 1 v = c • v) {V' ι : Type} [Fintype ι]
    (c : V' → GL (Fin n) 𝕜 → V →ₗ[ℂ] ℂ) (D' : Mx 𝕜 n → V' → V') (W : Set V') (b : ι → V') (hb : ∀ i, b i ∈ W)
    (hW : ∀ Y : Mx 𝕜 n, Yᴴ = -Y → ∀ w ∈ W, D' Y w ∈ W)
    (A' : ∀ v ∈ W, ∃ C, 0 ≤ C ∧ ∀ g y, ‖c v g y‖ ≤ C * ‖fun i => c (b i) g y‖)
    (cj : ∀ g X v y, c (D' (Ad g X) v) g y = -c v g (σ.D X y))
    (sm : ∀ (r : ℝ) X v g y, c (D' (r • X) v) g y = r * c (D' X v) g y)
    (dv : ∀ v X y t, HasDerivAt (fun t => c v (matrixExpGL X t) y) (c v (matrixExpGL X t) (σ.D X y)) t)
    (bd : ∃ m : ℕ, ∀ v y, ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → ‖c v (matrixExpGL (RegularDiagonalElement 𝕜 n) t) y‖ ≤ C * Real.exp (m * t))
    (nd : ∃ v ∈ W, ∃ y, c v (matrixExpGL (RegularDiagonalElement 𝕜 n) 1) y ≠ 0) : nilpotentActionSpan σ ≠ ⊤ := fun top => by
  let H : Mx 𝕜 n := hD 𝕜 fun a => (a : ℝ)
  let q : ℝ → V →ₗ[ℂ] (ι → ℂ) := fun t => LinearMap.pi fun i => c (b i) (matrixExpGL H t)
  have qa : ∀ t y i, q t y i = c (b i) (matrixExpGL H t) y := fun _ _ _ => rfl
  have A : ∀ v ∈ W, ∃ C, 0 ≤ C ∧ ∀ t y, ‖c v (matrixExpGL H t) y‖ ≤ C * ‖q t y‖ := fun v hv =>
    let ⟨C, C0, h⟩ := A' v hv; ⟨C, C0, fun t y => h _ y⟩
  let M : Submodule ℂ (V) → AddSubmonoid (ℝ → ℝ) := fun U => .closure {g | ∃ z ∈ U, g = fun t => ‖q t z‖}
  have Mm : ∀ {U z}, z ∈ U → (fun t => ‖q t z‖) ∈ M U := fun h => AddSubmonoid.subset_closure ⟨_, h, rfl⟩
  have Ms : ∀ U (c : ℂ), ∀ g ∈ M U, ‖c‖ • g ∈ M U := fun U c g hg => by
    induction hg using AddSubmonoid.closure_induction with
    | mem g h =>
      obtain ⟨z, hz, rfl⟩ := h
      convert Mm (U.smul_mem c hz) using 1
      funext t; simp [norm_smul]
    | zero => simp
    | add _ _ _ _ a b => rw [smul_add]; exact add_mem a b
  let cl : Submodule ℂ (V) → Submodule ℂ (V) := fun U =>
    { carrier := {y | ∃ g ∈ M U, ∀ t, 1 ≤ t → ‖q t y‖ ≤ g t}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := fun ⟨g, a, b⟩ ⟨g', a', b'⟩ => ⟨_, add_mem a a', fun t h => by
        rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (b t h) (b' t h))⟩
      smul_mem' := fun c y ⟨g, a, b⟩ => ⟨_, Ms U c g a, fun t h => by
        rw [map_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (b t h) (norm_nonneg _)⟩ }
  have Mi : ∀ {U} (P : (ℝ → ℝ) → Prop), (∀ z ∈ U, P fun t => ‖q t z‖) → P 0 → (∀ a b, P a → P b → P (a + b)) →
      ∀ g ∈ M U, P g := fun P h1 h2 h3 g hg =>
    AddSubmonoid.closure_induction (by rintro _ ⟨z, hz, rfl⟩; exact h1 z hz) h2 (fun a b _ _ => h3 a b) hg
  obtain ⟨U0, fd0, h0⟩ := fin_cl σ sc cl (fun U y hy => ⟨_, Mm hy, fun _ _ => le_rfl⟩)
    (fun U U' h y ⟨g, a, b⟩ => by
      obtain ⟨g', a', b'⟩ := Mi (fun g => ∃ g' ∈ M U', ∀ t, 1 ≤ t → g t ≤ g' t) h ⟨0, zero_mem _, by simp⟩
        (fun _ _ ⟨g, a, b⟩ ⟨g', a', b'⟩ => ⟨_, add_mem a a', fun t h => add_le_add (b t h) (b' t h)⟩) g a
      exact ⟨g', a', fun t h => (b t h).trans (b' t h)⟩)
    fun U hU i j c ij y hy => by
      have hY : (single i j c - single j i (conj c))ᴴ = -(single i j c - single j i (conj c)) := by
        simp [conjTranspose_single]
      choose C C0 hC using fun l => A _ (hW _ hY _ (hb l))
      refine ⟨_, add_mem (Ms U (∑ l, C l : ℝ) _ (Mm hy)) (Mm (hU _ hY y hy)), fun t ht => ?_⟩
      have ij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast ij
      set s : ℝ := t * (j - i)
      have s1 : 1 ≤ s := by nlinarith
      let Z : Mx 𝕜 n := Real.exp s • single i j c - Real.exp (-s) • single j i (conj c)
      have aZ : Ad (matrixExpGL H t) Z = single i j c - single j i (conj c) := by
        simp only [Z, H, map_sub, map_smul, Ad_expG_hD_single, smul_smul, ← Real.exp_add]
        rw [show s + t * (i - j) = 0 by ring, neg_add_cancel]; simp
      have e : (Real.exp s - Real.exp (-s)) • q t (σ.D (single i j c) y) =
          q t (σ.D Z y) - Real.exp (-s) • q t (σ.D (single i j c - single j i (conj c)) y) := by
        simp only [Z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower]
        module
      have e1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have e2 := Real.add_one_le_exp s
      have e3 : ‖q t (σ.D Z y)‖ ≤ (∑ l, C l) * ‖q t y‖ :=
        (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun l _ => C0 l) (norm_nonneg _))).2 fun l => by
          rw [qa, ← norm_neg, ← cj, aZ]
          exact (hC l t y).trans (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun l _ => C0 l) (Finset.mem_univ l)) (norm_nonneg _))
      have e4 := (congrArg norm e).le.trans (norm_sub_le _ _)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Real.exp_pos _).le] at e4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.norm_real]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun l _ => C0 l)]
      nlinarith [norm_nonneg (q t (σ.D (single i j c) y)), norm_nonneg (q t (σ.D (single i j c - single j i (conj c)) y))]
  let y := Module.finBasis ℂ U0
  let Φ : ℝ → _ → _ → ℂ := fun t j => q t (y j).1
  have B : ∀ z, ∃ C, 0 ≤ C ∧ ∀ t, 1 ≤ t → ‖q t z‖ ≤ C * ‖Φ t‖ := fun z => by
    obtain ⟨g, a, b⟩ := h0.ge (Submodule.mem_top (x := z))
    obtain ⟨C, C0, hC⟩ := Mi (fun g => ∃ C, 0 ≤ C ∧ ∀ t, g t ≤ C * ‖Φ t‖) (fun v hv =>
      ⟨∑ i, ‖y.repr ⟨v, hv⟩ i‖, by positivity, fun t => by
        beta_reduce
        rw [show q t v = ∑ i, y.repr ⟨v, hv⟩ i • Φ t i from
          (congrArg (q t ·.1) (y.sum_repr ⟨v, hv⟩)).symm.trans (by
            simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Φ]), Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg _)⟩) ⟨0, le_rfl, by simp⟩
      (fun _ _ ⟨g, a, b⟩ ⟨g', a', b'⟩ => ⟨_, add_nonneg a a', fun t => by
        rw [add_mul]; exact add_le_add (b t) (b' t)⟩) g a
    exact ⟨C, C0, fun t h => (b t h).trans (hC t)⟩
  obtain ⟨m, hm⟩ := bd
  have dec : ∀ (N : ℕ) (z : V) (v : V'), ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → ‖c v (matrixExpGL H t) z‖ ≤ C * Real.exp (m * t - N * t) :=
    fun N => by
    induction N with
    | zero => exact fun z v => by simpa using hm v z
    | succ N ih =>
      intro z v
      have hz := top.ge (Submodule.mem_top (x := z))
      induction hz using Submodule.span_induction with
      | mem x h =>
        obtain ⟨i, j, a, z, ij, rfl⟩ := h
        obtain ⟨C, C0, hC⟩ := ih z (D' (single i j a) v)
        refine ⟨C, C0, fun t ht => ?_⟩
        have ij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast ij
        rw [← norm_neg, ← cj, Ad_expG_hD_single, sm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine (mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_pos _).le).trans ?_
        rw [mul_left_comm, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by push_cast; nlinarith)) C0
      | zero => exact ⟨0, le_rfl, by simp⟩
      | add x x' _ _ a b =>
        obtain ⟨C, C0, a⟩ := a; obtain ⟨C', C0', b⟩ := b
        refine ⟨_, add_nonneg C0 C0', fun t h => ?_⟩
        rw [map_add, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (a t h) (b t h))
      | smul c x _ a =>
        obtain ⟨C, C0, a⟩ := a
        refine ⟨‖c‖ * C, by positivity, fun t h => ?_⟩
        rw [map_smul, norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (a t h) (norm_nonneg _)
  have dec' : ∀ (N : ℕ) (z : V) (v : V'), ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → ‖c v (matrixExpGL H t) z‖ ≤ C * Real.exp (-(N * t)) :=
    fun N z v => by
      obtain ⟨C, C0, h⟩ := dec (N + m) z v
      exact ⟨C, C0, fun t ht => by have := h t ht; push_cast at this; rwa [show (m : ℝ) * t - (N + m) * t = -(N * t) by ring] at this⟩
  choose K K0 hK using fun j => B (σ.D H (y j).1)
  have z1 : Φ 1 = 0 := eq_zero_of_gronwall_rapid_decay (Φ' := fun t j => q t (σ.D H (y j).1)) (K := ∑ j, K j)
    (fun t => hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun i => by
      simpa [Φ, qa] using dv (b i) H (y j).1 t)
    (fun t h => (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun l _ => K0 l) (norm_nonneg _))).2 fun l =>
      (hK l t h).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ => K0 l) (Finset.mem_univ l)) (norm_nonneg _)))
    fun N => by
      choose C C0 hC using fun j i => dec' N (y j).1 (b i)
      have : 0 ≤ ∑ j, ∑ i, C j i := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => C0 j i
      refine ⟨∑ j, ∑ i, C j i, fun t h => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hC j i t h).trans (mul_le_mul_of_nonneg_right
          ((Finset.single_le_sum (fun l _ => C0 j l) (Finset.mem_univ i)).trans (Finset.single_le_sum
            (f := fun j => ∑ i, C j i) (fun j _ => Finset.sum_nonneg fun i _ => C0 j i) (Finset.mem_univ j))) (Real.exp_pos _).le)⟩
  obtain ⟨v, hv, z, nz⟩ := nd
  obtain ⟨C, -, hC⟩ := A _ hv
  obtain ⟨C', -, h'⟩ := B z
  have := h' 1 le_rfl
  rw [z1, norm_zero, mul_zero, norm_le_zero_iff] at this
  have := this ▸ hC 1 z
  exact nz (by simpa using this)
theorem exists_finiteDimensional_sup_nilpotentActionSpan (sc : ∀ k, ∃ c : ℂ, ∀ v, σ.PP k 1 v = c • v) : ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ U ⊔ nilpotentActionSpan σ = ⊤ :=
  fin_cl σ sc (fun U => U ⊔ nilpotentActionSpan σ) (fun U => le_sup_left) (fun U U' h => sup_le h le_sup_right)
    fun U _ i j c ij y _ => Submodule.mem_sup_right (Submodule.subset_span ⟨i, j, c, y, ij, rfl⟩)
end AutomorphicRepComparison.CasselmanWordLemma
end
