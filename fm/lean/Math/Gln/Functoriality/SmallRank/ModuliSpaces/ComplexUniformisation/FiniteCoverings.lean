import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.PolynomialGrowth
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ThetaFunctions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Analysis.SeveralComplexVariables.HolomorphicIsSmooth
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ThetaFunctionAlgebra
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ValuesOfSections
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RatioOfSections
section
open Filter Topology Set
namespace UnitarySimilitudeShimura.ThetaRingFiniteness

structure Reps {Y W : Type} (r : Setoid Y) (Φ : Y → W) (a : W) {n : ℕ} (τ : Fin n → Y) : Prop where
  fib : ∀ i, Φ (τ i) = a
  inj : ∀ i j, r (τ i) (τ j) → i = j
  surj : ∀ y, Φ y = a → ∃ i, r y (τ i)

theorem Reps.equiv {Y W : Type} {r : Setoid Y} {Φ : Y → W} {a : W} {n n' : ℕ} {τ : Fin n → Y}
    {τ' : Fin n' → Y} (h : Reps r Φ a τ) (h' : Reps r Φ a τ') :
    ∃ e : Fin n ≃ Fin n', ∀ i, r (τ i) (τ' (e i)) := by
  choose f hf using fun i => h'.surj _ (h.fib i)
  choose g hg using fun i => h.surj _ (h'.fib i)
  exact ⟨⟨f, g, fun i => (h.inj _ _ (r.trans' (hf i) (hg (f i)))).symm,
    fun i => (h'.inj _ _ (r.trans' (hg i) (hf (g i)))).symm⟩, hf⟩

theorem exists_reps {Y W : Type} {r : Setoid Y} {Φ : Y → W} {a : W} (S : Set Y) (hS : S.Finite)
    (h1 : ∀ y ∈ S, Φ y = a) (h2 : ∀ y, Φ y = a → ∃ z ∈ S, r y z) :
    ∃ (n : ℕ) (τ : Fin n → Y), Reps r Φ a τ := by
  have hT : (Quotient.mk r '' S).Finite := hS.image _
  obtain ⟨n, e, he, hr⟩ := hT.fin_param
  have : ∀ i, ∃ y ∈ S, Quotient.mk r y = e i := fun i => by
    have : e i ∈ Quotient.mk r '' S := hr ▸ mem_range_self i
    exact this
  choose τ hτ hτ' using this
  refine ⟨n, τ, fun i => h1 _ (hτ i), fun i j hij => he ?_, fun y hy => ?_⟩
  · rw [← hτ', ← hτ']; exact Quotient.sound hij
  · obtain ⟨z, hz, hyz⟩ := h2 y hy
    have : Quotient.mk r z ∈ range e := hr ▸ mem_image_of_mem _ hz
    obtain ⟨i, hi⟩ := this
    exact ⟨i, r.trans' hyz (Quotient.exact (hi.symm.trans (hτ' i).symm))⟩

variable {Y W : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

structure Cov (r : Setoid Y) (Φ : Y → W) (U : Set W) : Prop where
  cont : Continuous Φ
  inv : ∀ y z, r y z → Φ y = Φ z
  prop : ∀ a, ∃ K, IsCompact K ∧ ∀ᶠ a' in 𝓝 a, ∀ y, Φ y = a' → ∃ z ∈ K, r y z
  etale : ∀ y, Φ y ∈ U → ∃ e : Y ≃L[ℂ] W, HasStrictFDerivAt Φ (e : Y →L[ℂ] W) y
  closed : IsClosed {p : Y × Y | r p.1 p.2}
  opn : ∀ y z, Φ y ∈ U → r y z → ∃ γ : Y → Y, ContinuousAt γ y ∧ γ y = z ∧ ∀ w, r w (γ w)

theorem Cov.loc {r : Setoid Y} {Φ : Y → W} {U : Set W} (h : Cov r Φ U) (a₀ : W) (ha : a₀ ∈ U) :
    ∃ (n : ℕ) (σ : Fin n → W → Y), (∀ i, DifferentiableAt ℂ (σ i) a₀) ∧
      ∀ᶠ a in 𝓝 a₀, Reps r Φ a fun i => σ i a := by
  have hs : ∀ y, Φ y = a₀ → ∃ σ : W → Y, DifferentiableAt ℂ σ a₀ ∧ σ a₀ = y ∧
      (∀ᶠ a in 𝓝 a₀, Φ (σ a) = a) ∧ ∀ᶠ z in 𝓝 y, σ (Φ z) = z := by
    rintro y rfl
    obtain ⟨e, he⟩ := h.etale y ha
    exact ⟨he.localInverse Φ e y, he.to_localInverse.differentiableAt, he.localInverse_apply_image,
      he.eventually_right_inverse, he.eventually_left_inverse⟩
  obtain ⟨K, hK, hKa⟩ := h.prop a₀
  have hfin : (K ∩ Φ ⁻¹' {a₀}).Finite := by
    refine (hK.inter_right (isClosed_singleton.preimage h.cont)).finite ?_
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro y hy
    obtain ⟨σ, -, h2, -, h4⟩ := hs y hy.2
    obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1 h4
    refine ⟨V, hVo, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hyV, hy⟩, fun z hz => ?_⟩⟩
    rw [← hV z hz.1, show Φ z = a₀ from hz.2.2, h2]
  obtain ⟨n, τ, hτ⟩ := exists_reps (r := r) (Φ := Φ) (a := a₀) _ hfin (fun y hy => hy.2) (fun y hy => by
    obtain ⟨z, hz, hyz⟩ := hKa.self_of_nhds y hy
    exact ⟨z, ⟨hz, (h.inv _ _ hyz).symm.trans hy⟩, hyz⟩)
  choose σ h1 h2 h3 h4 using fun i => hs (τ i) (hτ.fib i)
  refine ⟨n, σ, h1, ?_⟩
  have e1 : ∀ᶠ a in 𝓝 a₀, ∀ i, Φ (σ i a) = a := eventually_all.2 h3
  have e2 : ∀ᶠ a in 𝓝 a₀, ∀ i j, r (σ i a) (σ j a) → i = j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have : (σ i a₀, σ j a₀) ∈ {p : Y × Y | r p.1 p.2}ᶜ := by
      rw [h2, h2]; exact fun hh => hij (hτ.inj _ _ hh)
    have := ((h1 i).continuousAt.prodMk (h1 j).continuousAt).eventually
      (h.closed.isOpen_compl.mem_nhds this)
    exact this.mono fun a ha hh => (ha hh).elim
  have e3 : ∀ᶠ a in 𝓝 a₀, ∀ z ∈ K, Φ z = a → ∃ i, r z (σ i a) := by
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    by_cases hz : Φ z = a₀
    · obtain ⟨i, hi⟩ := hτ.surj z hz
      obtain ⟨γ, hγ, hγz, hr⟩ := h.opn z _ (hz ▸ ha) hi
      have : ∀ᶠ w in 𝓝 z, σ i (Φ (γ w)) = γ w := hγ.eventually (by rw [hγz]; exact h4 i)
      have := (continuous_snd.continuousAt (x := (a₀, z))).eventually this
      refine this.mono fun p hp hh => ⟨i, ?_⟩
      rw [← hh, h.inv _ _ (hr p.2), hp]; exact hr _
    · have : IsOpen {p : W × Y | Φ p.2 ≠ p.1} :=
        isOpen_ne_fun (h.cont.comp continuous_snd) continuous_fst
      exact Filter.mem_of_superset (this.mem_nhds (x := (a₀, z)) hz) fun p hp hh => (hp hh).elim
  filter_upwards [e1, e2, e3, hKa] with a e1 e2 e3 e4
  refine ⟨e1, e2, fun y hy => ?_⟩
  obtain ⟨z, hz, hyz⟩ := e4 y hy
  obtain ⟨i, hi⟩ := e3 z hz ((h.inv _ _ hyz).symm.trans hy)
  exact ⟨i, r.trans' hyz hi⟩

theorem Cov.glob {r : Setoid Y} {Φ : Y → W} {U : Set W} (h : Cov r Φ U) (hU : IsPreconnected U)
    (ho : IsOpen U) :
    ∃ (n : ℕ) (τ : W → Fin n → Y), (∀ a ∈ U, Reps r Φ a (τ a)) ∧ ∀ a₀ ∈ U, ∃ σ : Fin n → W → Y,
      (∀ i, DifferentiableAt ℂ (σ i) a₀) ∧
      ∀ᶠ a in 𝓝 a₀, ∃ e : Fin n ≃ Fin n, ∀ i, r (τ a i) (σ (e i) a) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨a₁, h₁⟩
  · exact ⟨0, fun _ => Fin.elim0, by simp, by simp⟩
  choose! N σ h1 h2 using h.loc
  have hc : ContinuousOn N U := fun a ha => by
    refine (continuousAt_const (y := N a)).continuousWithinAt.congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds (h2 a ha), self_mem_nhdsWithin] with b hb hbU
    obtain ⟨e, -⟩ := (h2 b hbU).self_of_nhds.equiv hb
    exact Fin.equiv_iff_eq.1 ⟨e⟩
  have key : ∀ a ∈ U, ∃ σ : Fin (N a₁) → W → Y, (∀ i, DifferentiableAt ℂ (σ i) a) ∧
      ∀ᶠ b in 𝓝 a, Reps r Φ b fun i => σ i b := fun a ha => by
    rw [hU.constant hc h₁ ha]; exact ⟨σ a, h1 a ha, h2 a ha⟩
  choose! ρ k1 k2 using key
  refine ⟨N a₁, fun a i => ρ a i a, fun a ha => (k2 a ha).self_of_nhds, fun a ha => ⟨ρ a, k1 a ha, ?_⟩⟩
  filter_upwards [k2 a ha, ho.mem_nhds ha] with b hb hbU
  exact (k2 b hbU).self_of_nhds.equiv hb

open MvPolynomial in
theorem conn_ne {m : ℕ} (c : MvPolynomial (Fin m) ℂ) :
    IsPreconnected {a : Fin m → ℂ | eval a c ≠ 0} := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  let l : ℂ → Fin m → ℂ := fun z => a + z • (b - a)
  have hl : Differentiable ℂ l := by fun_prop
  have hd : Differentiable ℂ fun z => eval (l z) c := (ExtensionOfPoints.diff_eval c).comp hl
  have hZ : {z | eval (l z) c = 0}.Countable := by
    have h1 : AnalyticOnNhd ℂ (fun z => eval (l z) c) univ := fun z _ => hd.analyticAt z
    have h2 := h1.preimage_zero_mem_codiscrete (x := 0) (by simpa [l] using ha)
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (by simpa [preimage, compl_ofPred] using (mem_codiscrete'.1 h2).2)
  have hp := hZ.isPathConnected_compl_of_one_lt_rank (by simp)
  refine ⟨l '' {z | eval (l z) c = 0}ᶜ, ?_, ⟨0, by simpa [l] using ha, by simp [l]⟩,
    ⟨1, by simpa [l] using hb, by simp [l]⟩, (hp.image hl.continuous).isConnected.isPreconnected⟩
  rintro _ ⟨z, hz, rfl⟩; exact hz
end UnitarySimilitudeShimura.ThetaRingFiniteness
end
section
open Filter Topology Set Polynomial
namespace UnitarySimilitudeShimura.ThetaRingFiniteness
open ExtensionOfPoints

theorem polynomialGrowth_prod₂ {ι E κ : Type} [SeminormedAddCommGroup E] {π : ι → E} (s : Finset κ) (g : κ → ι → ℝ)
    (hg : ∀ k ∈ s, HasPolynomialGrowth₄ π (g k)) (hp : ∀ k i, 0 ≤ g k i) : HasPolynomialGrowth₄ π fun i => ∏ k ∈ s, g k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasPolynomialGrowth₄.const π 1
  | insert k s hk ih =>
    simpa [Finset.prod_insert hk] using
      (hg k (by simp)).mul (ih fun k hk => hg k (by simp [hk])) fun i => Finset.prod_nonneg fun k _ => hp k i

theorem dprod {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {s : Finset ι} {f : ι → V → ℂ} {x : V}
    (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) : DifferentiableAt ℂ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  exact (HasFDerivAt.finsetProd fun i hi => (h i hi).hasFDerivAt).differentiableAt

theorem lagrange_exists_polynomial_interpolating_family {k : ℕ} (c : MvPolynomial (Fin k) ℂ) (hc : c ≠ 0) (n : ℕ) (Ψ : (Fin k → ℂ) → ℂ[X])
    (hn : ∀ a, (Ψ a).natDegree ≤ n)
    (hd : ∀ t, DifferentiableOn ℂ (fun a => (Ψ a).eval t) {a | MvPolynomial.eval a c ≠ 0})
    (hg : ∀ t, HasPolynomialGrowth₄ (fun a : {a | MvPolynomial.eval a c ≠ 0} => a.1) fun a => ‖(Ψ a).eval t‖) :
    ∃ Q : (MvPolynomial (Fin k) ℂ)[X], Q.natDegree ≤ n ∧
      ∀ a, MvPolynomial.eval a c ≠ 0 → Q.map (MvPolynomial.eval a) = Ψ a := by
  classical
  have h1 : ∀ t, ∃ q : MvPolynomial (Fin k) ℂ, ∀ a, MvPolynomial.eval a c ≠ 0 →
      (Ψ a).eval t = MvPolynomial.eval a q := fun t => by
    obtain ⟨C, D, -, h⟩ := hg t
    obtain ⟨q, -, hq⟩ := polyGrowth k D c _ C hc (hd t) fun a ha => h ⟨a, ha⟩
    exact ⟨q, hq⟩
  choose q hq using h1
  let s := Finset.range (n + 1)
  have hv : Set.InjOn (fun i : ℕ => (i : ℂ)) s := Nat.cast_injective.injOn
  refine ⟨∑ i ∈ s, C (q i) * (Lagrange.basis s (fun i : ℕ => (i : ℂ)) i).map MvPolynomial.C, ?_, fun a ha => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans
      (natDegree_map_le.trans ?_)
    rw [Lagrange.natDegree_basis hv hi]; simp [s]
  · rw [Lagrange.eq_interpolate (f := Ψ a) hv, Lagrange.interpolate_apply, Polynomial.map_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.map_mul, map_C, Polynomial.map_map, hq _ a ha]
      have : (MvPolynomial.eval a).comp MvPolynomial.C = RingHom.id ℂ := by ext; simp
      rw [this, Polynomial.map_id]
    · refine degree_le_natDegree.trans_lt ?_
      exact_mod_cast (by simpa [s] using Nat.lt_succ_of_le (hn a))

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {k n : ℕ}

structure Good (r : Setoid Y) (Φ : Y → Fin k → ℂ) (F : Y → ℂ) : Prop where
  inv : ∀ y z, r y z → F y = F z
  diff : Differentiable ℂ F
  pg : HasPolynomialGrowth₄ Φ fun y => ‖F y‖

structure Fib (r : Setoid Y) (Φ : Y → Fin k → ℂ) (c : MvPolynomial (Fin k) ℂ)
    (τ : (Fin k → ℂ) → Fin n → Y) : Prop where
  ne : c ≠ 0
  reps : ∀ a, MvPolynomial.eval a c ≠ 0 → Reps r Φ a (τ a)
  loc : ∀ a₀, MvPolynomial.eval a₀ c ≠ 0 → ∃ σ : Fin n → (Fin k → ℂ) → Y,
      (∀ i, DifferentiableAt ℂ (σ i) a₀) ∧
      ∀ᶠ a in 𝓝 a₀, ∃ e : Fin n ≃ Fin n, ∀ i, r (τ a i) (σ (e i) a)

variable {r : Setoid Y} {Φ : Y → Fin k → ℂ} {c : MvPolynomial (Fin k) ℂ} {τ : (Fin k → ℂ) → Fin n → Y}

theorem Fib.pg (h : Fib r Φ c τ) {F : Y → ℂ} (hF : Good r Φ F) (i : Fin n) :
    HasPolynomialGrowth₄ (fun a : {a | MvPolynomial.eval a c ≠ 0} => a.1) fun a => ‖F (τ a i)‖ := by
  obtain ⟨C, D, h0, h1⟩ := hF.pg
  refine ⟨C, D, h0, fun a => ?_⟩
  have := h1 (τ a i)
  rwa [(h.reps a a.2).fib] at this

theorem Fib.hasPolynomialGrowth_norm_prod (h : Fib r Φ c τ) {F : Y → ℂ} (hF : Good r Φ F) (t : ℂ) (s : Finset (Fin n)) :
    HasPolynomialGrowth₄ (fun a : {a | MvPolynomial.eval a c ≠ 0} => a.1) fun a => ‖∏ i ∈ s, (t - F (τ a i))‖ := by
  simp only [norm_prod]
  exact polynomialGrowth_prod₂ s _ (fun i _ => ((HasPolynomialGrowth₄.const _ ‖t‖).add (h.pg hF i)).mono fun a => norm_sub_le _ _)
    fun _ _ => norm_nonneg _

theorem Fib.norm (h : Fib r Φ c τ) {F : Y → ℂ} (hF : Good r Φ F) :
    ∃ Q : (MvPolynomial (Fin k) ℂ)[X], ∀ a, MvPolynomial.eval a c ≠ 0 → ∀ t,
      (Q.map (MvPolynomial.eval a)).eval t = ∏ i, (t - F (τ a i)) := by
  refine (lagrange_exists_polynomial_interpolating_family c h.ne n (fun a => ∏ i, (X - C (F (τ a i))))
    (fun a => by rw [natDegree_finsetProd_X_sub_C_eq_card]; simp) (fun t a ha => ?_) (fun t => by
      simpa [eval_prod] using h.hasPolynomialGrowth_norm_prod hF t Finset.univ)).imp
    fun Q hQ a ha t => by simp [hQ.2 a ha, eval_prod]
  obtain ⟨σ, h1, h2⟩ := h.loc a ha
  have hd : DifferentiableAt ℂ (fun a => ∏ i, (t - F (σ i a))) a :=
    dprod fun i _ => ((hF.diff _).comp a (h1 i)).const_sub t
  refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [h2] with b ⟨e, he⟩
  simp only [eval_prod, eval_sub, eval_X, eval_C]
  exact Fintype.prod_equiv e _ _ fun i => by rw [hF.inv _ _ (he i)]

theorem Fib.interp (h : Fib r Φ c τ) {F b : Y → ℂ} (hF : Good r Φ F) (hb : Good r Φ b) :
    ∃ Q : (MvPolynomial (Fin k) ℂ)[X], Q.natDegree ≤ n ∧ ∀ a, MvPolynomial.eval a c ≠ 0 → ∀ i,
      (Q.map (MvPolynomial.eval a)).eval (b (τ a i)) =
        F (τ a i) * ∏ j ∈ Finset.univ.erase i, (b (τ a i) - b (τ a j)) := by
  refine (lagrange_exists_polynomial_interpolating_family c h.ne n
    (fun a => ∑ i, C (F (τ a i)) * ∏ j ∈ Finset.univ.erase i, (X - C (b (τ a j))))
    (fun a => natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (by
      rw [natDegree_finsetProd_X_sub_C_eq_card]; simp)) (fun t a ha => ?_) (fun t => ?_)).imp
    fun Q ⟨hn, hQ⟩ => ⟨hn, fun a ha i => ?_⟩
  rotate_left 2
  · simp only [hQ a ha, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
    rw [Finset.prod_eq_zero (i := i) (by simp [hj.symm]) (sub_self _), mul_zero]
  · obtain ⟨σ, h1, h2⟩ := h.loc a ha
    have hd : DifferentiableAt ℂ
        (fun a => ∑ i, F (σ i a) * ∏ j ∈ Finset.univ.erase i, (t - b (σ j a))) a :=
      DifferentiableAt.fun_sum fun i _ => ((hF.diff _).comp a (h1 i)).mul
        (dprod fun i _ => ((hb.diff _).comp a (h1 i)).const_sub t)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [h2] with x ⟨e, he⟩
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [hF.inv _ _ (he i)]
    congr 1
    exact Finset.prod_equiv e (by simp) fun j _ => by rw [hb.inv _ _ (he j)]
  · simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    refine (HasPolynomialGrowth₄.sum Finset.univ _ fun i _ => (h.pg hF i).mul (h.hasPolynomialGrowth_norm_prod hb t (Finset.univ.erase i))
      fun _ => norm_nonneg _).mono fun a => (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul]

theorem Fib.root (h : Fib r Φ c τ) (hΦ : Continuous Φ) (inv : ∀ y z, r y z → Φ y = Φ z)
    (prop : ∀ a, ∃ K, IsCompact K ∧ ∀ᶠ a' in 𝓝 a, ∀ y, Φ y = a' → ∃ z ∈ K, r y z)
    {F : Y → ℂ} (hF : Good r Φ F) (Q : (MvPolynomial (Fin k) ℂ)[X])
    (hQ : ∀ a, MvPolynomial.eval a c ≠ 0 → ∀ t,
      (Q.map (MvPolynomial.eval a)).eval t = ∏ i, (t - F (τ a i)))
    (a : Fin k → ℂ) (t : ℂ) (ht : (Q.map (MvPolynomial.eval a)).eval t = 0) :
    ∃ y, Φ y = a ∧ F y = t := by
  by_contra! hne
  obtain ⟨K, hK, hKa⟩ := prop a
  have hc : Continuous fun y => ‖Φ y - a‖ + ‖t - F y‖ := by have := hF.diff.continuous; fun_prop
  obtain ⟨ε, hε, h1⟩ := hK.exists_forall_le' (a := 0) hc.continuousOn fun y _ => by
    by_cases hy : Φ y = a
    · exact CompatibilityTheory.add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.2 (sub_ne_zero.2 (hne y hy).symm))
    · exact CompatibilityTheory.add_pos_of_pos_of_nonneg (norm_pos_iff.2 (sub_ne_zero.2 hy)) (norm_nonneg _)
  have hq : Continuous fun a => ‖(Q.map (MvPolynomial.eval a)).eval t‖ := by
    have : ∀ a, (Q.map (MvPolynomial.eval a)).eval t = MvPolynomial.eval a (Q.eval (MvPolynomial.C t)) :=
      fun a => by rw [← eval₂_hom, eval_map]; simp
    simp only [this]
    exact (diff_eval _).continuous.norm
  have e1 : ∀ᶠ a' in 𝓝 a, ‖(Q.map (MvPolynomial.eval a')).eval t‖ < (ε / 2) ^ n :=
    hq.continuousAt.eventually_lt continuousAt_const (by simp only [ht, norm_zero]; positivity)
  have e2 : ∀ᶠ a' in 𝓝 a, ‖a' - a‖ < ε / 2 := by
    filter_upwards [Metric.ball_mem_nhds a (half_pos hε)] with b hb using by simpa [dist_eq_norm] using hb
  obtain ⟨b, hb, b1, b2, b3⟩ := (dense_ne c h.ne).inter_nhds_nonempty (e1.and (e2.and hKa))
  refine b1.not_ge ?_
  rw [hQ b hb, norm_prod]
  refine le_trans (by rw [Finset.prod_const]; simp only [Finset.card_univ, Fintype.card_fin, le_refl]) (Finset.prod_le_prod₀ (f := fun _ => ε / 2) (fun _ _ => by positivity) fun i _ => ?_)
  obtain ⟨z, hz, hr⟩ := b3 _ ((h.reps b hb).fib i)
  have := h1 z hz
  rw [← inv _ _ hr, (h.reps b hb).fib i, ← hF.inv _ _ hr] at this
  linarith
end UnitarySimilitudeShimura.ThetaRingFiniteness
end
section
open Filter Topology Set Complex
open scoped Real
namespace UnitarySimilitudeShimura.ThetaRingFiniteness
open ExtensionOfPoints
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ}

noncomputable def fac (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (m : ℕ) (a v : Fin g → ℂ) : ℂ :=
  exp (m * π * (2 * herm E v a + herm E a a))

theorem fac_ne (m : ℕ) (a v : Fin g → ℂ) : fac E m a v ≠ 0 := exp_ne_zero _
theorem fac_add (m n : ℕ) (a v : Fin g → ℂ) : fac E (m + n) a v = fac E m a v * fac E n a v := by
  simp only [fac, ← exp_add]; congr 1; push_cast; ring
theorem fac_mul (j m : ℕ) (a v : Fin g → ℂ) : fac E (j * m) a v = fac E m a v ^ j := by
  simp only [fac, ← exp_nat_mul]; congr 1; push_cast; ring

theorem herm_lin (a : Fin g → ℂ) : ∃ L : (Fin g → ℂ) →L[ℂ] ℂ, ∀ v, herm E v a = L v := by
  let L : (Fin g → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => herm E v a
      map_add' := fun v w => by simp [herm]; ring
      map_smul' := fun c v => by
        have h1 : c • v = c.re • v + c.im • (I • v) := by
          ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul]
          conv_lhs => rw [← re_add_im c]
          ring
        have h2 : I • c • v = c.re • (I • v) - c.im • v := by
          ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, real_smul]
          conv_lhs => rw [← re_add_im c]
          linear_combination (c.im * v i) * I_sq
        simp only [herm, h2, RingHom.id_apply, smul_eq_mul]
        rw [h1]
        simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul]
        push_cast
        conv_rhs => rw [← re_add_im c]
        linear_combination (-c.im * E v a) * I_sq }
  exact ⟨LinearMap.toContinuousLinearMap L, fun _ => rfl⟩

theorem fac_deriv (m : ℕ) (a : Fin g → ℂ) : ∃ L : (Fin g → ℂ) →L[ℂ] ℂ,
    ∀ v, HasFDerivAt (fac E m a) (fac E m a v • L) v := by
  obtain ⟨L, hL⟩ := herm_lin (E := E) a
  refine ⟨(m * π * 2 : ℂ) • L, fun v => ?_⟩
  have : fac E m a = fun v => exp (((m * π * 2 : ℂ) • L) v + m * π * herm E a a) := by
    ext v; simp only [fac, hL v, smul_apply, smul_eq_mul]; congr 1; ring
  rw [this]
  exact (((m * π * 2 : ℂ) • L).hasFDerivAt.add_const _).cexp

theorem fac_diff (m : ℕ) (a : Fin g → ℂ) : Differentiable ℂ (fac E m a) := fun v =>
  let ⟨_, h⟩ := fac_deriv (E := E) m a; (h v).differentiableAt

variable (Λ E) in
def Th (m : ℕ) : Submodule ℂ ((Fin g → ℂ) → ℂ) where
  carrier := {f | IsTheta Λ E m f}
  add_mem' := fun {f h} hf hh => ⟨hf.1.add hh.1, fun a ha v => by
    simp only [Pi.add_apply, hf.2 a ha, hh.2 a ha]; ring⟩
  zero_mem' := ⟨differentiable_const 0, fun a ha v => by simp⟩
  smul_mem' := fun c f hf => ⟨hf.1.const_smul c, fun a ha v => by
    simp only [Pi.smul_apply, hf.2 a ha, smul_eq_mul]; ring⟩

theorem Th.per {m : ℕ} {f} (hf : f ∈ Th Λ E m) {a} (ha : a ∈ Λ) (v) : f (v + a) = fac E m a v * f v :=
  hf.2 a ha v
theorem Th.mk' {m : ℕ} {f} (h1 : Differentiable ℂ f) (h2 : ∀ a ∈ Λ, ∀ v, f (v + a) = fac E m a v * f v) :
    f ∈ Th Λ E m := ⟨h1, h2⟩
theorem Th.mul {m n : ℕ} {f h} (hf : f ∈ Th Λ E m) (hh : h ∈ Th Λ E n) : f * h ∈ Th Λ E (m + n) :=
  Th.mk' (hf.1.mul hh.1) fun a ha v => by
    simp only [Pi.mul_apply, Th.per hf ha, Th.per hh ha, fac_add]; ring
theorem Th.one : 1 ∈ Th Λ E 0 := Th.mk' (differentiable_const 1) fun a _ v => by simp [fac]
theorem Th.pow {m : ℕ} {f} (hf : f ∈ Th Λ E m) (j : ℕ) : f ^ j ∈ Th Λ E (j * m) := by
  induction j with
  | zero => simpa using Th.one
  | succ j ih => rw [pow_succ, Nat.succ_mul]; exact Th.mul ih hf
theorem Th.prod {ι : Type} (s : Finset ι) (m : ι → ℕ) (f : ι → (Fin g → ℂ) → ℂ)
    (hf : ∀ i ∈ s, f i ∈ Th Λ E (m i)) : ∏ i ∈ s, f i ∈ Th Λ E (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Th.one
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact Th.mul (hf k (by simp)) (ih fun k hk => hf k (by simp [hk]))

theorem lat_red (hΛ : IsLat Λ) : ∃ R : ℝ, ∀ v, ∃ a ∈ Λ, ‖v + a‖ ≤ R := by
  obtain ⟨b, rfl⟩ := hΛ
  refine ⟨∑ i, ‖b i‖, fun v => ⟨-ZSpan.floor b v, neg_mem (ZSpan.floor b v).2, ?_⟩⟩
  rw [← sub_eq_add_neg]; exact ZSpan.norm_fract_le b v

theorem lat_closed (hΛ : IsLat Λ) : IsClosed (Λ : Set (Fin g → ℂ)) := by
  obtain ⟨b, rfl⟩ := hΛ
  exact AddSubgroup.isClosed_of_discrete (U := (Submodule.span ℤ (range b)).toAddSubgroup)

theorem Th.const (hΛ : IsLat Λ) {f} (hf : f ∈ Th Λ E 0) (v) : f v = f 0 := by
  obtain ⟨R, hR⟩ := lat_red hΛ
  refine hf.1.apply_eq_apply_of_bounded
    (((isCompact_closedBall 0 R).image hf.1.continuous).isBounded.subset ?_) _ _
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, ha, h⟩ := hR w
  exact ⟨w + a, by simpa using h, by simp [Th.per hf ha, fac]⟩

theorem ident {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f h : Y → ℂ}
    (hf : Differentiable ℂ f) (hh : Differentiable ℂ h) {p : Y} (hp : f p ≠ 0)
    (h0 : ∀ y, f y ≠ 0 → h y = 0) (q : Y) : h q = 0 := by
  let l : ℂ → Y := fun z => p + z • (q - p)
  have hl : Differentiable ℂ l := by fun_prop
  have h1 : AnalyticOnNhd ℂ (h ∘ l) univ := fun z _ => (hh.comp hl).analyticAt z
  have h2 : (h ∘ l) =ᶠ[𝓝 0] 0 := by
    have : ∀ᶠ z in 𝓝 0, (f ∘ l) z ≠ 0 :=
      (hf.comp hl).continuous.continuousAt.eventually_ne (by simpa [l] using hp)
    exact this.mono fun z hz => h0 _ hz
  simpa [l] using h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) h2
    (mem_univ 1)

theorem Th.finite {m N : ℕ} (h : ∀ n (θ : Fin n → (Fin g → ℂ) → ℂ), (∀ i, IsTheta Λ E m (θ i)) →
    LinearIndependent ℂ θ → n ≤ N) :
    ∃ (M : ℕ) (θ : Fin (M + 1) → (Fin g → ℂ) → ℂ), Submodule.span ℂ (range θ) = Th Λ E m := by
  have : Module.Finite ℂ (Th Λ E m) := by
    rw [← Module.rank_lt_aleph0_iff]
    refine (rank_le (n := N) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0)
    exact h s.card (fun i => (s.equivFin.symm i).1.1) (fun i => (s.equivFin.symm i).1.2)
      ((hs.map' (Th Λ E m).subtype (Submodule.ker_subtype _)).comp _ s.equivFin.symm.injective)
  obtain ⟨n, θ, hθ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 this)
  exact ⟨n, Fin.cons 0 θ, by rw [Fin.range_cons, Submodule.span_insert_zero, hθ]⟩
end UnitarySimilitudeShimura.ThetaRingFiniteness
end
section
open Filter Topology Set Complex
namespace UnitarySimilitudeShimura.ThetaRingFiniteness
open ExtensionOfPoints
variable {g k : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ}
  {m : ℕ} {s : Fin k → (Fin g → ℂ) → ℂ}

def ScaledSectionsMap (s : Fin k → (Fin g → ℂ) → ℂ) (y : ℂ × (Fin g → ℂ)) : Fin k → ℂ := fun i => y.1 * s i y.2

def rel (Λ : Submodule ℤ (Fin g → ℂ)) (s : Fin k → (Fin g → ℂ) → ℂ) : Setoid (ℂ × (Fin g → ℂ)) :=
  ⟨fun y z => z.2 - y.2 ∈ Λ ∧ ScaledSectionsMap s y = ScaledSectionsMap s z, fun y => ⟨by simp, rfl⟩,
    fun h => ⟨by simpa using neg_mem h.1, h.2.symm⟩,
    fun h h' => ⟨by simpa using add_mem h'.1 h.1, h.2.trans h'.2⟩⟩

variable (Λ E m s) in
structure Sys : Prop where
  lat : IsLat Λ
  th : ∀ i, s i ∈ Th Λ E m
  sectionsBasePointFree : ∀ v, ∃ i, s i v ≠ 0

theorem Sys.diff (h : Sys Λ E m s) : Differentiable ℂ (ScaledSectionsMap s) :=
  differentiable_pi.2 fun i => differentiable_fst.mul ((h.th i).1.comp differentiable_snd)

theorem Sys.gam (h : Sys Λ E m s) {a} (ha : a ∈ Λ) (y : ℂ × (Fin g → ℂ)) :
    rel Λ s y (y.1 / fac E m a y.2, y.2 + a) := by
  refine ⟨by simpa using ha, funext fun i => ?_⟩
  have := fac_ne (E := E) m a y.2
  simp only [ScaledSectionsMap, Th.per (h.th i) ha]; field_simp

theorem Sys.fst (h : Sys Λ E m s) {y z} (hr : rel Λ s y z) : y.1 = z.1 * fac E m (z.2 - y.2) y.2 := by
  obtain ⟨i, hi⟩ := h.sectionsBasePointFree y.2
  have h1 := congrFun hr.2 i
  have h2 := Th.per (h.th i) hr.1 y.2
  rw [add_sub_cancel] at h2
  simp only [ScaledSectionsMap, h2] at h1
  exact mul_right_cancel₀ hi (by rw [h1]; ring)

theorem Sys.red (h : Sys Λ E m s) : ∃ R ε : ℝ, 0 < ε ∧
    ∀ y, ∃ z, rel Λ s y z ∧ ‖z.2‖ ≤ R ∧ ε * ‖z.1‖ ≤ ‖ScaledSectionsMap s y‖ := by
  obtain ⟨R, hR⟩ := lat_red h.lat
  have hc : Continuous fun v => ‖fun i => s i v‖ :=
    (continuous_pi fun i => (h.th i).1.continuous).norm
  obtain ⟨ε, hε, h1⟩ := (isCompact_closedBall (0 : Fin g → ℂ) R).exists_forall_le' (a := 0)
    hc.continuousOn fun v _ => by
      obtain ⟨i, hi⟩ := h.sectionsBasePointFree v
      exact norm_pos_iff.2 fun hh => hi (congrFun hh i)
  refine ⟨R, ε, hε, fun y => ?_⟩
  obtain ⟨a, ha, h2⟩ := hR y.2
  refine ⟨_, h.gam ha y, h2, ?_⟩
  rw [(h.gam ha y).2]
  have : ∀ z : ℂ × (Fin g → ℂ), ScaledSectionsMap s z = z.1 • fun i => s i z.2 := fun _ => rfl
  rw [this, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h1 _ (by simpa using h2)) (norm_nonneg _)

theorem Sys.prop (h : Sys Λ E m s) (a : Fin k → ℂ) : ∃ K, IsCompact K ∧
    ∀ᶠ a' in 𝓝 a, ∀ y, ScaledSectionsMap s y = a' → ∃ z ∈ K, rel Λ s y z := by
  obtain ⟨R, ε, hε, h1⟩ := h.red
  refine ⟨Metric.closedBall 0 ((‖a‖ + 1) / ε) ×ˢ Metric.closedBall 0 R,
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), ?_⟩
  have : ∀ᶠ a' in 𝓝 a, ‖a'‖ < ‖a‖ + 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith)
  filter_upwards [this] with b hb y hy
  obtain ⟨z, h2, h3, h4⟩ := h1 y
  refine ⟨z, ⟨?_, by simpa using h3⟩, h2⟩
  rw [mem_closedBall_zero_iff, le_div_iff₀ hε]
  rw [hy] at h4; linarith

theorem Sys.cov (h : Sys Λ E m s) (U : Set (Fin k → ℂ))
    (he : ∀ y, ScaledSectionsMap s y ∈ U → ∃ e : (ℂ × (Fin g → ℂ)) ≃L[ℂ] (Fin k → ℂ),
      HasStrictFDerivAt (ScaledSectionsMap s) (e : (ℂ × (Fin g → ℂ)) →L[ℂ] (Fin k → ℂ)) y) :
    Cov (rel Λ s) (ScaledSectionsMap s) U where
  cont := h.diff.continuous
  inv := fun _ _ hr => hr.2
  prop := h.prop
  etale := he
  closed := ((lat_closed h.lat).preimage
      (f := fun p : (ℂ × (Fin g → ℂ)) × ℂ × (Fin g → ℂ) => p.2.2 - p.1.2) (by fun_prop)).inter
    (isClosed_eq (h.diff.continuous.comp continuous_fst) (h.diff.continuous.comp continuous_snd))
  opn := fun y z _ hr => by
    refine ⟨_, ?_, ?_, h.gam hr.1⟩
    · exact ((continuous_fst.div ((fac_diff m _).continuous.comp continuous_snd)
        fun _ => fac_ne _ _ _).prodMk (by fun_prop)).continuousAt
    · have := fac_ne (E := E) m (z.2 - y.2) y.2
      refine Prod.ext ?_ (by simp)
      simp only [h.fst hr]; field_simp

theorem Sys.good (h : Sys Λ E m s) {j : ℕ} {f} (hf : f ∈ Th Λ E (j * m)) :
    Good (rel Λ s) (ScaledSectionsMap s) fun y => f y.2 * y.1 ^ j := by
  have inv : ∀ y z, rel Λ s y z → f y.2 * y.1 ^ j = f z.2 * z.1 ^ j := fun y z hr => by
    have h2 := Th.per hf hr.1 y.2
    rw [add_sub_cancel] at h2
    rw [h.fst hr, h2, fac_mul]; ring
  refine ⟨inv, (hf.1.comp differentiable_snd).mul (differentiable_fst.pow j), ?_⟩
  obtain ⟨R, ε, hε, h1⟩ := h.red
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin g → ℂ) R).exists_bound_of_continuousOn
    hf.1.continuous.continuousOn
  refine HasPolynomialGrowth₄.of_bound (C / ε ^ j) j fun y => ?_
  obtain ⟨z, h2, h3, h4⟩ := h1 y
  have h5 := hC z.2 (by simpa using h3)
  rw [inv y z h2, norm_mul, norm_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  refine mul_le_mul h5 (pow_le_pow_left₀ (norm_nonneg _) ?_ j) (by positivity) ((norm_nonneg _).trans h5)
  rw [le_div_iff₀ hε]; linarith

theorem Good.sum {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {r : Setoid Y} {Φ : Y → Fin k → ℂ}
    (S : Finset ι) (F : ι → Y → ℂ) (hF : ∀ i, Good r Φ (F i)) : Good r Φ fun y => ∑ i ∈ S, F i y :=
  ⟨fun y z hr => Finset.sum_congr rfl fun i _ => (hF i).inv y z hr,
    Differentiable.fun_sum fun i _ => (hF i).diff,
    (HasPolynomialGrowth₄.sum S _ fun i _ => (hF i).pg).mono fun _ => norm_sum_le _ _⟩

open Polynomial

noncomputable def ev (y : ℂ × (Fin g → ℂ)) : ((Fin g → ℂ) → ℂ)[X] →+* ℂ :=
  eval₂RingHom (Pi.evalRingHom (fun _ => ℂ) y.2) y.1

theorem ev_monomial (y : ℂ × (Fin g → ℂ)) (j : ℕ) (f) : ev y (monomial j f) = f y.2 * y.1 ^ j := by
  simp [ev]

theorem ev_sum (y : ℂ × (Fin g → ℂ)) (p) : ev y p = ∑ j ∈ p.support, p.coeff j y.2 * y.1 ^ j := by
  simp [ev, eval₂_eq_sum, Polynomial.sum_def]

theorem ev_inj {p : ((Fin g → ℂ) → ℂ)[X]} (h : ∀ y, ev y p = 0) : p = 0 := by
  ext j v
  have : p.map (Pi.evalRingHom (fun _ => ℂ) v) = 0 :=
    Polynomial.funext fun t => by rw [eval_map, eval_zero]; exact h (t, v)
  simpa using congrArg (coeff · j) this

variable (Λ E m) in
def GradedThetaRing₂ : Subalgebra ℂ ((Fin g → ℂ) → ℂ)[X] where
  carrier := {p | ∀ j, p.coeff j ∈ Th Λ E (j * m)}
  mul_mem' := fun {p q} hp hq j => by
    rw [coeff_mul]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, add_mul]
    exact Th.mul (hp _) (hq _)
  add_mem' := fun {p q} hp hq j => by rw [coeff_add]; exact add_mem (hp j) (hq j)
  algebraMap_mem' := fun c j => by
    rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one]
    refine Submodule.smul_mem _ _ ?_
    split_ifs with hj
    · subst hj; simpa using Th.one
    · exact zero_mem _

theorem mono_mem {j : ℕ} {f} (hf : f ∈ Th Λ E (j * m)) : monomial j f ∈ GradedThetaRing₂ Λ E m := fun i => by
  rw [coeff_monomial]
  split_ifs with hj
  · subst hj; exact hf
  · exact zero_mem _

theorem Sys.good_ev (h : Sys Λ E m s) {p} (hp : p ∈ GradedThetaRing₂ Λ E m) : Good (rel Λ s) (ScaledSectionsMap s) fun y => ev y p := by
  simp only [ev_sum]
  exact Good.sum _ _ fun j => h.good (hp j)
end UnitarySimilitudeShimura.ThetaRingFiniteness
end
section
open Filter Topology Set Complex
namespace UnitarySimilitudeShimura.ThetaRingFiniteness
open ExtensionOfPoints
variable {g k : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ}
  {m : ℕ}

theorem cd2 {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) : ContDiff ℂ 2 f :=
  (contDiffOn_univ.1 (Complex.contDiffOn_infty_of_differentiableOn_pi isOpen_univ
    hf.differentiableOn)).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))

theorem Sys.cd {s : Fin k → (Fin g → ℂ) → ℂ} (h : Sys Λ E m s) : ContDiff ℂ 1 (ScaledSectionsMap s) :=
  contDiff_pi.2 fun i => contDiff_fst.mul (((cd2 (h.th i).1).of_le (by norm_num)).comp contDiff_snd)

theorem Sys.fd {s : Fin k → (Fin g → ℂ) → ℂ} (h : Sys Λ E m s) (y w : ℂ × (Fin g → ℂ)) (i : Fin k) :
    fderiv ℂ (ScaledSectionsMap s) y w i = w.1 * s i y.2 + y.1 * fderiv ℂ (s i) y.2 w.2 := by
  have h1 := (hasFDerivAt_pi'.1 (h.diff y).hasFDerivAt i).fderiv
  have h2 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := y)).mul
    (((h.th i).1 y.2).hasFDerivAt.comp y hasFDerivAt_snd)).fderiv
  have h3 := congrArg (· w) (h1.symm.trans h2)
  simp at h3
  rw [h3]; ring

theorem Sys.step {s : Fin (k + 1) → (Fin g → ℂ) → ℂ} (h : Sys Λ E m s) (hk : g < k) {y}
    (hi : Function.Injective (fderiv ℂ (ScaledSectionsMap s) y)) :
    ∃ s' : Fin k → (Fin g → ℂ) → ℂ, Sys Λ E m s' ∧ Function.Injective (fderiv ℂ (ScaledSectionsMap s') y) := by
  have d1 := (h.cd.restrict_scalars ℝ).dimH_range_le
  have d2 := (((fderiv ℂ (ScaledSectionsMap s) y).contDiff (n := 1)).restrict_scalars ℝ).dimH_range_le
  have d3 : dimH (range (ScaledSectionsMap s) ∪ range (fderiv ℂ (ScaledSectionsMap s) y)) < Module.finrank ℝ (Fin (k + 1) → ℂ) := by
    rw [dimH_union]
    refine (max_le d1 d2).trans_lt ?_
    have : Module.finrank ℝ (ℂ × (Fin g → ℂ)) < Module.finrank ℝ (Fin (k + 1) → ℂ) := by
      simp [Module.finrank_pi_fintype]; omega
    exact_mod_cast this
  obtain ⟨p, hp⟩ := (dense_compl_of_dimH_lt_finrank d3).nonempty
  rw [mem_compl_iff, mem_union, not_or] at hp
  obtain ⟨i₀, h0⟩ : ∃ i, p i ≠ 0 := by
    by_contra! hh
    exact hp.2 ⟨0, by rw [map_zero]; exact (funext hh).symm⟩
  let L : (Fin (k + 1) → ℂ) →L[ℂ] Fin k → ℂ := ContinuousLinearMap.pi fun j =>
    p i₀ • ContinuousLinearMap.proj (i₀.succAbove j) - p (i₀.succAbove j) • ContinuousLinearMap.proj i₀
  have hL : ∀ x, L x = 0 → x = (x i₀ / p i₀) • p := fun x hx => by
    ext i
    refine Fin.succAboveCases i₀ ?_ (fun j => ?_) i
    · simp [h0]
    · have := congrFun hx j
      simp [L] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination this
  have hL' : ∀ x, L x = 0 → x ≠ 0 → ∃ c : ℂ, c • x = p := fun x hx hx0 => by
    have h1 := hL x hx
    have h2 : x i₀ / p i₀ ≠ 0 := fun hh => hx0 (by rw [h1, hh, zero_smul])
    exact ⟨(x i₀ / p i₀)⁻¹, by rw [inv_smul_eq_iff₀ h2]; exact h1⟩
  have hP : ScaledSectionsMap (fun j v => L (fun i => s i v) j) = L ∘ ScaledSectionsMap s := by
    ext z j; simp [ScaledSectionsMap, L]; ring
  refine ⟨fun j v => L (fun i => s i v) j, ⟨h.lat, fun j => ?_, fun v => ?_⟩, ?_⟩
  · exact sub_mem (Submodule.smul_mem _ (p i₀) (h.th (i₀.succAbove j)))
      (Submodule.smul_mem _ (p (i₀.succAbove j)) (h.th i₀))
  · by_contra! hh
    obtain ⟨i, hi⟩ := h.sectionsBasePointFree v
    obtain ⟨c, hc⟩ := hL' _ (funext hh) fun h' => hi (congrFun h' i)
    exact hp.1 ⟨(c, v), hc⟩
  · rw [hP, (L.hasFDerivAt.comp y (h.diff y).hasFDerivAt).fderiv, injective_iff_map_eq_zero]
    intro w hw
    by_contra hw0
    obtain ⟨c, hc⟩ := hL' _ hw fun h' => hw0 ((injective_iff_map_eq_zero _).1 hi w h')
    exact hp.2 ⟨c • w, by rw [map_smul]; exact hc⟩

theorem Sys.proj {y} : ∀ (k : ℕ) (s : Fin k → (Fin g → ℂ) → ℂ), Sys Λ E m s →
    Function.Injective (fderiv ℂ (ScaledSectionsMap s) y) →
    ∃ s' : Fin (g + 1) → (Fin g → ℂ) → ℂ, Sys Λ E m s' ∧ Function.Injective (fderiv ℂ (ScaledSectionsMap s') y)
  | 0, s, h, _ => (h.sectionsBasePointFree 0).choose.elim0
  | k + 1, s, h, hi => by
    rcases lt_trichotomy g k with hk | rfl | hk
    · obtain ⟨s', h1, h2⟩ := h.step hk hi
      exact Sys.proj k s' h1 h2
    · exact ⟨s, h, hi⟩
    · have := LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (ScaledSectionsMap s) y).toLinearMap) hi
      simp at this; omega

noncomputable def ValueDerivativeMatrix (s : Fin (g + 1) → (Fin g → ℂ) → ℂ) (v : Fin g → ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun p i => Fin.cases (motive := fun _ => ℂ) (s i v) (fun j => fderiv ℂ (s i) v (Pi.single j 1)) p

variable {s : Fin (g + 1) → (Fin g → ℂ) → ℂ}

theorem vecMul_wronskianMatrix₂ (v : Fin g → ℂ) (x : Fin (g + 1) → ℂ) (i) :
    Matrix.vecMul x (ValueDerivativeMatrix s v) i = x 0 * s i v + fderiv ℂ (s i) v (fun j => x j.succ) := by
  have : (fun j : Fin g => x j.succ) = ∑ j : Fin g, x j.succ • (Pi.single j 1 : Fin g → ℂ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  rw [this, map_sum]
  simp [Matrix.vecMul, dotProduct, ValueDerivativeMatrix, Fin.sum_univ_succ]

theorem Sys.det_wronskianMatrix_ne_zero₂ (h : Sys Λ E m s) {v} (hi : Function.Injective (fderiv ℂ (ScaledSectionsMap s) (1, v))) :
    (ValueDerivativeMatrix s v).det ≠ 0 := fun h0 => by
  obtain ⟨x, hx, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have := (injective_iff_map_eq_zero _).1 hi (x 0, fun j => x j.succ) (funext fun i => by
    rw [h.fd]; simpa [vecMul_wronskianMatrix₂] using congrFun h1 i)
  refine hx (funext fun i => Fin.cases (congrArg Prod.fst this) (fun j => ?_) i)
  exact congrFun (congrArg Prod.snd this) j

theorem Sys.etale (h : Sys Λ E m s) {y : ℂ × (Fin g → ℂ)} (hy : (ValueDerivativeMatrix s y.2).det * y.1 ^ (g + 1) ≠ 0) :
    ∃ e : (ℂ × (Fin g → ℂ)) ≃L[ℂ] (Fin (g + 1) → ℂ),
      HasStrictFDerivAt (ScaledSectionsMap s) (e : (ℂ × (Fin g → ℂ)) →L[ℂ] (Fin (g + 1) → ℂ)) y := by
  have ht : y.1 ≠ 0 := fun hh => hy (by simp [hh])
  have hi : Function.Injective (fderiv ℂ (ScaledSectionsMap s) y).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have : (Fin.cons w.1 (y.1 • w.2) : Fin (g + 1) → ℂ) = 0 := by
      by_contra hh
      refine left_ne_zero_of_mul hy (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, hh, funext fun i => ?_⟩)
      have := congrFun hw i
      rw [ContinuousLinearMap.coe_coe, h.fd] at this
      rw [vecMul_wronskianMatrix₂]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [show (fun j => (y.1 • w.2) j) = y.1 • w.2 from rfl, map_smul]
      exact this
    refine Prod.ext (congrFun this 0) (funext fun j => ?_)
    simpa [ht] using congrFun this j.succ
  refine ⟨(LinearMap.linearEquivOfInjective _ hi (by simp [add_comm])).toContinuousLinearEquiv, ?_⟩
  exact h.cd.contDiffAt.hasStrictFDerivAt one_ne_zero

theorem Sys.det_wronskianMatrix_mem_thetaFunctionsOfWeight (h : Sys Λ E m s) : (fun v => (ValueDerivativeMatrix s v).det) ∈ Th Λ E ((g + 1) * m) := by
  refine Th.mk' ?_ fun a ha v => ?_
  · simp only [Matrix.det_apply']
    refine Differentiable.fun_sum fun σ _ => Differentiable.const_mul (fun v => dprod fun i _ => ?_) _
    simp only [ValueDerivativeMatrix, Matrix.of_apply]
    refine Fin.cases ((h.th i).1 v) (fun j => ?_) (σ i)
    simp only [Fin.cases_succ]
    exact (((cd2 (h.th i).1).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero v).clm_apply
      (differentiableAt_const _)
  · obtain ⟨L, hL⟩ := fac_deriv (E := E) m a
    have : (ValueDerivativeMatrix s (v + a)).det = (fac E m a v • ValueDerivativeMatrix s v).det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const
        (Fin.cases (motive := fun _ => ℂ) 0 fun j => L (Pi.single j 1)) 0 rfl fun p i => ?_
      refine Fin.cases ?_ (fun j => ?_) p
      · simp [ValueDerivativeMatrix, Th.per (h.th i) ha]
      · have h1 : (fun v => s i (v + a)) = fun v => fac E m a v * s i v := funext (Th.per (h.th i) ha)
        have h2 := ((hL v).mul ((h.th i).1 v).hasFDerivAt).fderiv
        have h3 : fderiv ℂ (s i) (v + a) = fderiv ℂ (fac E m a * s i) v := by
          rw [← fderiv_comp_add_right, h1]; rfl
        simp [ValueDerivativeMatrix, h3, h2]; ring
    rw [this, Matrix.det_smul, fac_mul, Fintype.card_fin]
end UnitarySimilitudeShimura.ThetaRingFiniteness
end
section
open Filter Topology Set Polynomial
namespace UnitarySimilitudeShimura.ThetaRingFiniteness
open ExtensionOfPoints
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ}
  {m : ℕ} {s : Fin (g + 1) → (Fin g → ℂ) → ℂ}

variable (Λ E) in
def Sieg : Prop := ∃ C : ℕ, ∀ m n (θ : Fin n → (Fin g → ℂ) → ℂ), (∀ i, IsTheta Λ E m (θ i)) →
  LinearIndependent ℂ θ → n ≤ C * (m + 1) ^ g

theorem Sys.alg (h : Sys Λ E m s) (hS : Sieg Λ E) {w : ℕ} {F} (hF : F ∈ Th Λ E (w * m)) :
    ∃ Q : (MvPolynomial (Fin (g + 1)) ℂ)[X], Q ≠ 0 ∧
      ∀ y, (Q.map (MvPolynomial.eval (ScaledSectionsMap s y))).eval (F y.2 * y.1 ^ w) = 0 := by
  classical
  obtain ⟨C, hC⟩ := hS
  let r := C * ((g + w) * m + 1) ^ g
  let N := (g + w) * r
  let ι := (Fin g → Fin (r + 1)) × Fin (r + 1)
  let d : ι → Fin (g + 1) → ℕ := fun p => Fin.cons (N - (∑ j, (p.1 j : ℕ) + p.2 * w)) fun j => p.1 j
  have hd : ∀ p, ∑ i, d p i + p.2 * w = N := fun p => by
    have h1 : ∑ j, (p.1 j : ℕ) ≤ g * r := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (p.1 j : ℕ)) r
        fun j _ => Nat.le_of_lt_succ (p.1 j).2
    have h2 : p.2 * w ≤ r * w := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ p.2.2)
    have h3 : ∑ j, (p.1 j : ℕ) + p.2 * w ≤ N := by simp only [N]; nlinarith
    simp only [d, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    omega
  let u : ι → (Fin g → ℂ) → ℂ := fun p => (∏ i, s i ^ d p i) * F ^ (p.2 : ℕ)
  have hu : ∀ p, u p ∈ Th Λ E (N * m) := fun p => by
    have := Th.mul (Th.prod Finset.univ _ _ fun i _ => Th.pow (h.th i) (d p i)) (Th.pow hF p.2)
    rwa [← Finset.sum_mul, ← mul_assoc, ← add_mul, hd p] at this
  have hli : ¬ LinearIndependent ℂ u := fun hl => by
    have h1 := hC _ _ _ (fun i => hu ((Fintype.equivFin ι).symm i))
      (hl.comp _ (Fintype.equivFin ι).symm.injective)
    have h2 : Fintype.card ι = (r + 1) ^ g * (r + 1) := by simp [ι]
    have h3 : N * m + 1 ≤ ((g + w) * m + 1) * (r + 1) := by
      simp only [N]; nlinarith [Nat.zero_le ((g + w) * m), Nat.zero_le r]
    have h4 : C * (N * m + 1) ^ g ≤ r * (r + 1) ^ g := by
      refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 g)).trans (le_of_eq ?_)
      rw [mul_pow, ← mul_assoc]
    have h5 : 0 < (r + 1) ^ g := by positivity
    rw [h2] at h1
    nlinarith
  obtain ⟨l, hl, p₀, hp₀⟩ := Fintype.not_linearIndependent_iff.1 hli
  refine ⟨∑ p : ι, monomial p.2 (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (d p)) (l p)),
    fun h0 => hp₀ ?_, fun y => ?_⟩
  · have := congrArg (fun Q : (MvPolynomial (Fin (g + 1)) ℂ)[X] =>
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (d p₀)) (Q.coeff p₀.2)) h0
    simp only [finsetSum_coeff, MvPolynomial.coeff_sum, coeff_zero, MvPolynomial.coeff_zero] at this
    rw [Finset.sum_eq_single p₀ (fun p _ hp => ?_) (by simp)] at this
    · simpa using this
    · rw [coeff_monomial]
      split_ifs with h1
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro h2
        have h3 := Finsupp.equivFunOnFinite.symm.injective h2
        exact hp (Prod.ext (funext fun j => Fin.ext (congrFun h3 j.succ)) (Fin.ext h1))
      · simp
  · have := congrFun hl y.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Polynomial.map_sum, eval_finsetSum, ← mul_zero (y.1 ^ N), ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Polynomial.map_monomial, eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
      ← hd p]
    simp only [u, ScaledSectionsMap, Finsupp.equivFunOnFinite_symm_apply_apply, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]
    ring

theorem diff_ev {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {k : ℕ} {Φ : Y → Fin k → ℂ}
    {F : Y → ℂ} (hΦ : Differentiable ℂ Φ) (hF : Differentiable ℂ F) (Q : (MvPolynomial (Fin k) ℂ)[X]) :
    Differentiable ℂ fun y => (Q.map (MvPolynomial.eval (Φ y))).eval (F y) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add]; exact hp.add hq
  | monomial n a => 
    simp only [Polynomial.map_monomial, eval_monomial]; exact ((diff_eval a).comp hΦ).mul (hF.pow n)

theorem Sys.fib (h : Sys Λ E m s) (hS : Sieg Λ E) {v}
    (hi : Function.Injective (fderiv ℂ (ScaledSectionsMap s) (1, v))) :
    ∃ (c : MvPolynomial (Fin (g + 1)) ℂ) (n : ℕ) (τ : (Fin (g + 1) → ℂ) → Fin n → ℂ × (Fin g → ℂ)),
      Fib (rel Λ s) (ScaledSectionsMap s) c τ ∧ ∃ y, MvPolynomial.eval (ScaledSectionsMap s y) c ≠ 0 ∧ y.1 ≠ 0 := by
  obtain ⟨Q, hQ, h1⟩ := h.alg hS h.det_wronskianMatrix_mem_thetaFunctionsOfWeight
  obtain ⟨Q', h2, h3⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ 0
  have hJ := (h.good h.det_wronskianMatrix_mem_thetaFunctionsOfWeight).diff
  have hv : (ValueDerivativeMatrix s ((1 : ℂ), v).2).det * ((1 : ℂ), v).1 ^ (g + 1) ≠ 0 := by simpa using h.det_wronskianMatrix_ne_zero₂ hi
  have h4 := ident hJ (diff_ev h.diff hJ Q') hv fun y hy => by
    have := h1 y
    rw [h2, Polynomial.map_mul, eval_mul] at this
    refine (mul_eq_zero.1 this).resolve_left ?_
    simp only [map_zero, sub_zero, Polynomial.map_pow, map_X, eval_pow, eval_X]
    exact pow_ne_zero _ hy
  have hc : Q'.coeff 0 ≠ 0 := by simpa [X_dvd_iff] using h3
  have h5 : ∀ y, MvPolynomial.eval (ScaledSectionsMap s y) (Q'.coeff 0) ≠ 0 →
      (ValueDerivativeMatrix s y.2).det * y.1 ^ (g + 1) ≠ 0 := fun y hy h0 => by
    have := h4 y
    rw [h0, ← coeff_zero_eq_eval_zero, coeff_map] at this
    exact hy this
  obtain ⟨n, τ, h6, h7⟩ := (h.cov {a | MvPolynomial.eval a (Q'.coeff 0) ≠ 0}
    fun y hy => h.etale (h5 y hy)).glob (conn_ne _)
    (isOpen_ne_fun (diff_eval _).continuous continuous_const)
  refine ⟨_, n, τ, ⟨hc, h6, h7⟩, ?_⟩
  obtain ⟨e, he⟩ := h.etale hv
  have : range (ScaledSectionsMap s) ∈ 𝓝 (ScaledSectionsMap s (1, v)) := by rw [← he.map_nhds_eq_of_equiv]; exact range_mem_map
  obtain ⟨_, hb, y, rfl⟩ := (dense_ne _ hc).inter_nhds_nonempty this
  exact ⟨y, hb, fun h0 => h5 y hb (by simp [h0])⟩
end UnitarySimilitudeShimura.ThetaRingFiniteness
end
section
open Filter Topology Set Polynomial
namespace UnitarySimilitudeShimura.ThetaRingFiniteness
open ExtensionOfPoints

theorem fg_of_delta {A P : Type} [CommRing A] [IsNoetherianRing A] [CommRing P] [Algebra A P]
    (B : Submodule A P) (δ b : P) (n : ℕ)
    (h1 : ∀ p ∈ B, ∃ Q : A[X], Q.natDegree ≤ n ∧ δ * p = aeval b Q) (h2 : ∀ p ∈ B, δ * p = 0 → p = 0) :
    B.FG := by
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.mulLeft A δ) ?_ ?_
  · refine Submodule.FG.of_le (Submodule.fg_span (finite_range fun i : Fin (n + 1) => b ^ (i : ℕ))) ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Q, hQ, h⟩ := h1 p hp
    rw [LinearMap.mulLeft_apply, h, aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩)
  · have : B ⊓ LinearMap.ker (LinearMap.mulLeft A δ) = ⊥ :=
      eq_bot_iff.2 fun p hp => h2 p hp.1 hp.2
    rw [this]; exact Submodule.fg_bot

variable {g k : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ}
  {m : ℕ} {s : Fin k → (Fin g → ℂ) → ℂ}

noncomputable def phi (s : Fin k → (Fin g → ℂ) → ℂ) :
    MvPolynomial (Fin k) ℂ →ₐ[ℂ] ((Fin g → ℂ) → ℂ)[X] := MvPolynomial.aeval fun i => monomial 1 (s i)

theorem ev_phi (y : ℂ × (Fin g → ℂ)) (a) : ev y (phi s a) = MvPolynomial.eval (ScaledSectionsMap s y) a := by
  induction a using MvPolynomial.induction_on with
  | C a => simp [phi, ev]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, hp]; simp [phi, ev_monomial, ScaledSectionsMap, mul_comm]

theorem Sys.phi_mem (h : Sys Λ E m s) (a) : phi s a ∈ GradedThetaRing₂ Λ E m := by
  induction a using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.algHom_C]; exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rw [phi, MvPolynomial.aeval_X]
    exact mono_mem (by simpa using h.th j)

theorem ev_eval₂ (y : ℂ × (Fin g → ℂ)) (b) (Q : (MvPolynomial (Fin k) ℂ)[X]) :
    ev y (Q.eval₂ (phi s).toRingHom b) = (Q.map (MvPolynomial.eval (ScaledSectionsMap s y))).eval (ev y b) := by
  rw [hom_eval₂, eval_map]
  congr 1
  exact RingHom.ext (ev_phi y)

theorem Sys.eval₂_mem (h : Sys Λ E m s) {b} (hb : b ∈ GradedThetaRing₂ Λ E m) (Q : (MvPolynomial (Fin k) ℂ)[X]) :
    Q.eval₂ (phi s).toRingHom b ∈ GradedThetaRing₂ Λ E m := by
  rw [eval₂_eq_sum]
  exact sum_mem fun i _ => mul_mem (h.phi_mem _) (pow_mem hb _)

variable (Λ E) in
def Sep : Prop := ∀ v w, v - w ∉ Λ → ∃ m₀, ∀ m ≥ m₀, ∃ θ, IsTheta Λ E m θ ∧ θ v ≠ 0 ∧ θ w = 0

theorem Sys.delta (h : Sys Λ E m s) (hm : 0 < m) (hs : Sep Λ E) {c n}
    {τ : (Fin k → ℂ) → Fin n → ℂ × (Fin g → ℂ)} (hf : Fib (rel Λ s) (ScaledSectionsMap s) c τ) {y₀}
    (h0 : MvPolynomial.eval (ScaledSectionsMap s y₀) c ≠ 0) (ht : y₀.1 ≠ 0) :
    ∃ δ b, (∀ p ∈ GradedThetaRing₂ Λ E m, ∃ Q : (MvPolynomial (Fin k) ℂ)[X], Q.natDegree ≤ n ∧
      δ * p = Q.eval₂ (phi s).toRingHom b) ∧ ∀ p ∈ GradedThetaRing₂ Λ E m, δ * p = 0 → p = 0 := by
  have R := hf.reps _ h0
  obtain ⟨i₀, hi₀⟩ := R.surj y₀ rfl
  have ht' : (τ (ScaledSectionsMap s y₀) i₀).1 ≠ 0 := fun hh => ht (by rw [h.fst hi₀, hh, zero_mul])
  have hb : ∀ j, j ≠ i₀ → ∃ b ∈ GradedThetaRing₂ Λ E m, ev (τ (ScaledSectionsMap s y₀) i₀) b ≠ 0 ∧ ev (τ (ScaledSectionsMap s y₀) j) b = 0 := by
    intro j hj
    obtain ⟨m₀, hm₀⟩ := hs (τ (ScaledSectionsMap s y₀) i₀).2 (τ (ScaledSectionsMap s y₀) j).2 fun hh =>
      hj (R.inj _ _ ⟨hh, (R.fib j).trans (R.fib i₀).symm⟩)
    obtain ⟨θ, h1, h2, h3⟩ := hm₀ (m₀ * m) (Nat.le_mul_of_pos_right _ hm)
    exact ⟨monomial m₀ θ, mono_mem h1, by simp [ev_monomial, h2, ht'], by simp [ev_monomial, h3]⟩
  choose! β b1 b2 b3 using hb
  let b := ∏ j ∈ Finset.univ.erase i₀, β j
  have hb : b ∈ GradedThetaRing₂ Λ E m := prod_mem fun j hj => b1 j (Finset.ne_of_mem_erase hj)
  have gb := h.good_ev hb
  obtain ⟨Q₁, -, hQ₁⟩ := hf.interp (h.good_ev (one_mem _)) gb
  have hδ := h.eval₂_mem hb Q₁
  refine ⟨Q₁.eval₂ (phi s).toRingHom b, b, fun p hp => ?_, fun p hp hp0 => ?_⟩
  · obtain ⟨Q, hn, hQ⟩ := hf.interp (h.good_ev hp) gb
    refine ⟨Q, hn, sub_eq_zero.1 (ev_inj ?_)⟩
    refine ident ((diff_eval c).comp h.diff)
      (h.good_ev (sub_mem (mul_mem hδ hp) (h.eval₂_mem hb Q))).diff h0 fun y hy => ?_
    obtain ⟨i, hi⟩ := (hf.reps _ hy).surj y rfl
    rw [map_sub, map_mul, ev_eval₂, ev_eval₂, gb.inv _ _ hi, (h.good_ev hp).inv _ _ hi, hQ _ hy, hQ₁ _ hy,
      map_one]
    ring
  · refine ev_inj (ident (h.good_ev hδ).diff (h.good_ev hp).diff (p := τ (ScaledSectionsMap s y₀) i₀) ?_ fun y hy => ?_)
    · rw [ev_eval₂, R.fib, hQ₁ _ h0, map_one, one_mul]
      refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
      have : ev (τ (ScaledSectionsMap s y₀) j) b = 0 := by
        rw [map_prod]; exact Finset.prod_eq_zero hj (b3 j (Finset.ne_of_mem_erase hj))
      rw [this, sub_zero, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun j hj => b2 j (Finset.ne_of_mem_erase hj)
    · have := congrArg (ev y) hp0
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hy

theorem Sys.gen (h : Sys Λ E m s) {n : ℕ} {δ b}
    (h1 : ∀ p ∈ GradedThetaRing₂ Λ E m, ∃ Q : (MvPolynomial (Fin k) ℂ)[X], Q.natDegree ≤ n ∧
      δ * p = Q.eval₂ (phi s).toRingHom b) (h2 : ∀ p ∈ GradedThetaRing₂ Λ E m, δ * p = 0 → p = 0) :
    ∃ d, ∀ e ≥ d, Th Λ E ((e + 1) * m) ≤ Th Λ E m * Th Λ E (e * m) := by
  let := (phi s).toRingHom.toAlgebra
  let B : Submodule (MvPolynomial (Fin k) ℂ) ((Fin g → ℂ) → ℂ)[X] :=
    { carrier := GradedThetaRing₂ Λ E m, add_mem' := add_mem, zero_mem' := zero_mem _
      smul_mem' := fun a p hp => mul_mem (h.phi_mem a) hp }
  obtain ⟨G, hG⟩ := fg_of_delta B δ b n h1 h2
  refine ⟨G.sup natDegree, fun e he f hf => ?_⟩
  have key : ∀ p ∈ Submodule.span (MvPolynomial (Fin k) ℂ) (G : Set ((Fin g → ℂ) → ℂ)[X]),
      p.coeff (e + 1) ∈ Th Λ E m * Th Λ E (e * m) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ((Finset.le_sup hp).trans he))]
      exact zero_mem _
    | zero => simp
    | add p q _ _ hp hq => rw [coeff_add]; exact add_mem hp hq
    | smul a p hp ih =>
      rw [hG] at hp
      change (phi s a * p).coeff _ ∈ _
      induction a using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.algHom_C, ← Algebra.smul_def, coeff_smul]; exact Submodule.smul_mem _ _ ih
      | add a a' ha ha' => rw [map_add (phi s), add_mul, coeff_add]; exact add_mem ha ha'
      | mul_X a j _ =>
        have : phi s (MvPolynomial.X j) = C (s j) * X := by simp [phi, C_mul_X_eq_monomial]
        rw [map_mul, this, show phi s a * (C (s j) * X) * p = C (s j) * (X * (phi s a * p)) by ring,
          coeff_C_mul, coeff_X_mul]
        exact Submodule.mul_mem_mul (h.th j) (mul_mem (h.phi_mem a) hp e)
  simpa using key (monomial (e + 1) f) (by rw [hG]; exact mono_mem hf)
end UnitarySimilitudeShimura.ThetaRingFiniteness
end
section
open Filter Topology Set MvPolynomial
namespace UnitarySimilitudeShimura.ThetaRingFiniteness
open ExtensionOfPoints

theorem eval_smul_hom {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {j : ℕ} (hP : P.IsHomogeneous j)
    (t : ℂ) (x : σ → ℂ) : eval (fun i => t * x i) P = t ^ j * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = j := by
    rw [← hP (mem_support_iff.1 hd), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]; rfl
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem eval_zero_of_cone {σ V : Type} [Fintype σ] (θ : σ → V → ℂ) (x : σ → ℂ)
    (hx : ∀ j (P : MvPolynomial σ ℂ), P.IsHomogeneous j → (∀ v, eval (fun i => θ i v) P = 0) → eval x P = 0)
    (P : MvPolynomial σ ℂ) (hP : ∀ t v, eval (fun i => t * θ i v) P = 0) : eval x P = 0 := by
  rw [← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun j hj => hx j _ (homogeneousComponent_isHomogeneous j P) fun v => ?_
  have : ∑ j ∈ Finset.range (P.totalDegree + 1),
      Polynomial.monomial j (eval (fun i => θ i v) (homogeneousComponent j P)) = 0 := by
    refine Polynomial.funext fun t => ?_
    rw [Polynomial.eval_zero, ← hP t v]
    conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, eval_smul_hom (homogeneousComponent_isHomogeneous j P), mul_comm]
  have := congrArg (Polynomial.coeff · j) this
  simpa [Polynomial.coeff_monomial, Finset.mem_range.1 hj, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)] using this

variable {g k : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ}
  {m : ℕ} {s : Fin k → (Fin g → ℂ) → ℂ}

theorem Sys.onto (h : Sys Λ E m s) {c n}
    {τ : (Fin k → ℂ) → Fin n → ℂ × (Fin g → ℂ)} (hf : Fib (rel Λ s) (ScaledSectionsMap s) c τ) {y₀}
    (h0 : eval (ScaledSectionsMap s y₀) c ≠ 0) {M : ℕ} (θ : Fin M → (Fin g → ℂ) → ℂ)
    (hθ : Submodule.span ℂ (range θ) = Th Λ E m) (x : Fin M → ℂ)
    (hx : ∀ j (P : MvPolynomial (Fin M) ℂ), P.IsHomogeneous j → (∀ v, eval (fun i => θ i v) P = 0) →
      eval x P = 0) : ∃ (v : Fin g → ℂ) (c : ℂ), ∀ i, x i = c * θ i v := by
  classical
  have hA : ∀ i, ∃ A : Fin M → ℂ, ∑ l, A l • θ l = s i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hθ ▸ h.th i)
  choose A hA using hA
  let L : (Fin M → ℂ) → Fin k → ℂ := fun z i => ∑ l, A i l * z l
  have hL : ∀ y, L (ScaledSectionsMap θ y) = ScaledSectionsMap s y := fun y => by
    ext i
    simp only [L, ScaledSectionsMap, ← hA i, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let Z := {z | ∃ y, ScaledSectionsMap s y = L x ∧ ScaledSectionsMap θ y = z}
  have key : ∀ ℓ : Fin M → ℂ, ∃ q : Polynomial ℂ, q ≠ 0 ∧ q.eval (∑ l, ℓ l * x l) = 0 ∧
      (∀ z ∈ Z, q.eval (∑ l, ℓ l * z l) = 0) ∧ ∀ t, q.eval t = 0 → ∃ z ∈ Z, ∑ l, ℓ l * z l = t := by
    intro ℓ
    have hF : ∑ l, ℓ l • θ l ∈ Th Λ E (1 * m) := by
      rw [one_mul, ← hθ]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have gF := h.good hF
    have hFy : (fun y : ℂ × (Fin g → ℂ) => (∑ l, ℓ l • θ l) y.2 * y.1 ^ 1) =
        fun y => ∑ l, ℓ l * ScaledSectionsMap θ y l := by
      ext y
      simp only [ScaledSectionsMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hFy] at gF
    obtain ⟨Q, hQ⟩ := hf.norm gF
    have hr := hf.root h.diff.continuous (fun _ _ hr => hr.2) h.prop gF Q hQ (L x)
    have hz : ∀ y, (Q.map (eval (ScaledSectionsMap s y))).eval (∑ l, ℓ l * ScaledSectionsMap θ y l) = 0 :=
      ident ((diff_eval c).comp h.diff) (diff_ev h.diff gF.diff Q) h0 fun y hy => by
        obtain ⟨i, hi⟩ := (hf.reps _ hy).surj y rfl
        rw [hQ _ hy]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.2 (gF.inv _ _ hi))
    refine ⟨Q.map (eval (L x)), fun hq => ?_, ?_, ?_, fun t ht => ?_⟩
    · obtain ⟨C, D, h1, h2⟩ := gF.pg
      obtain ⟨y, hy, hy'⟩ := hr ((C * (1 + ‖L x‖) ^ D + 1 : ℝ) : ℂ) (by simp [hq])
      have := h2 y
      simp only [hy, hy', Complex.norm_real, Real.norm_eq_abs] at this
      linarith [le_abs_self (C * (1 + ‖L x‖) ^ D + 1)]
    · let ψ : MvPolynomial (Fin k) ℂ →+* MvPolynomial (Fin M) ℂ :=
        eval₂Hom C fun i => ∑ l, C (A i l) * X l
      have hP : ∀ z, eval z (Q.eval₂ ψ (∑ l, C (ℓ l) * X l)) = (Q.map (eval (L z))).eval (∑ l, ℓ l * z l) := by
        intro z
        rw [Polynomial.hom_eval₂, Polynomial.eval_map]
        congr 1
        · ext <;> simp [ψ, L]
        · simp
      rw [← hP]
      refine eval_zero_of_cone θ x hx _ fun t v => ?_
      have := hz (t, v)
      rw [← hL, ← hP] at this
      exact this
    · rintro _ ⟨y, hy, rfl⟩
      rw [← hy]; exact hz y
    · obtain ⟨y, hy, hy'⟩ := hr t ht
      exact ⟨_, ⟨y, hy, rfl⟩, hy'⟩
  have hZ : Z.Finite := by
    choose q q0 _ q2 _ using key
    refine (Set.Finite.pi' fun l => (q (Pi.single l 1)).rootSet_finite ℂ).subset fun z hz l => ?_
    have := q2 (Pi.single l 1) z hz
    rw [Polynomial.mem_rootSet_of_ne (q0 _)]
    simpa [Pi.single_apply] using this
  have hxZ : x ∈ Z := by
    by_contra hxZ
    have := hZ.to_subtype
    obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun z : Z => x - z)
      fun z hz => hxZ (sub_eq_zero.1 hz ▸ z.2)
    obtain ⟨q, -, q1, -, q3⟩ := key fun l => f (Pi.single l 1)
    obtain ⟨z, hz, hz'⟩ := q3 _ q1
    have hf' : ∀ w, f w = ∑ l, f (Pi.single l 1) * w l := fun w => by
      rw [LinearMap.pi_apply_eq_sum_univ]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      ext j; simp [Pi.single_apply, eq_comm]
    exact hf ⟨z, hz⟩ (by rw [map_sub, hf' x, hf' z, hz', sub_self])
  obtain ⟨y, -, hy⟩ := hxZ
  exact ⟨y.2, y.1, fun i => (congrFun hy i).symm⟩
end UnitarySimilitudeShimura.ThetaRingFiniteness
end
section
open Filter Topology Set MvPolynomial
namespace UnitarySimilitudeShimura.ThetaRingFiniteness
open ExtensionOfPoints
variable {g : ℕ} {Λ : Submodule ℤ (Fin g → ℂ)} {E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ}

theorem exists_basePointFree_weight (hΛ : IsLat Λ) (h : ∀ v, ∃ j, 0 < j ∧ ∃ θ ∈ Th Λ E j, θ v ≠ 0) :
    ∃ m, 0 < m ∧ ∀ q v, ∃ θ ∈ Th Λ E (q * m), θ v ≠ 0 := by
  choose j hj θ h1 h2 using h
  obtain ⟨R, hR⟩ := lat_red hΛ
  obtain ⟨t, -, ht⟩ := (isCompact_closedBall (0 : Fin g → ℂ) R).elim_nhds_subcover
    (fun v => {w | θ v w ≠ 0}) fun v _ => (h1 v).1.continuous.continuousAt.eventually_ne (h2 v)
  refine ⟨∏ v ∈ t, j v, Finset.prod_pos fun v _ => hj v, fun q v => ?_⟩
  obtain ⟨a, ha, hv⟩ := hR v
  obtain ⟨u, hu, h3⟩ := mem_iUnion₂.1 (ht (show v + a ∈ _ by simpa using hv))
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem j hu
  refine ⟨θ u ^ (q * e), ?_, pow_ne_zero _ ?_⟩
  · rw [he, show q * (j u * e) = q * e * j u by ring]; exact Th.pow (h1 u) _
  · exact right_ne_zero_of_mul (show fac E (j u) a v * θ u v ≠ 0 by rw [← Th.per (h1 u) ha v]; exact h3)

theorem exists_sys (hΛ : IsLat Λ) (hS : Sieg Λ E) {w : ℕ} (hb : ∀ v, ∃ θ ∈ Th Λ E w, θ v ≠ 0)
    (hd : ∀ u : (Fin g → ℂ) →L[ℂ] ℂ, ∃ θ, IsTheta Λ E w θ ∧ θ 0 = 0 ∧ fderiv ℂ θ 0 = u) :
    ∃ (M : ℕ) (θ : Fin (M + 1) → (Fin g → ℂ) → ℂ), Submodule.span ℂ (range θ) = Th Λ E w ∧
      Sys Λ E w θ ∧ ∃ (s : Fin (g + 1) → (Fin g → ℂ) → ℂ) (c : MvPolynomial (Fin (g + 1)) ℂ) (n : ℕ)
      (τ : (Fin (g + 1) → ℂ) → Fin n → ℂ × (Fin g → ℂ)), Sys Λ E w s ∧
      Fib (rel Λ s) (ScaledSectionsMap s) c τ ∧ ∃ y, eval (ScaledSectionsMap s y) c ≠ 0 ∧ y.1 ≠ 0 := by
  obtain ⟨C, hC⟩ := id hS
  obtain ⟨M, θ, hθ⟩ := Th.finite (hC w)
  have h : Sys Λ E w θ := ⟨hΛ, fun i => hθ ▸ Submodule.subset_span ⟨i, rfl⟩, fun v => by
    by_contra! hh
    obtain ⟨f, hf, hv⟩ := hb v
    rw [← hθ] at hf
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hf
    exact hv (by simp [hh])⟩
  have hi : Function.Injective (fderiv ℂ (ScaledSectionsMap θ) (1, 0)) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have key : ∀ f ∈ Th Λ E w, z.1 * f 0 + fderiv ℂ f 0 z.2 = 0 := by
      intro f hf
      rw [← hθ] at hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨i, rfl⟩ := hf
        simpa [h.fd] using congrFun hz i
      | zero => simp
      | add f f' hf hf' h1 h2 =>
        rw [hθ] at hf hf'
        rw [fderiv_add (hf.1 0) (hf'.1 0)]
        simp only [Pi.add_apply, add_apply]
        linear_combination h1 + h2
      | smul a f hf h1 =>
        rw [hθ] at hf
        rw [fderiv_const_smul (hf.1 0)]
        simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
        linear_combination a * h1
    have h2 : z.2 = 0 := funext fun j => by
      obtain ⟨f, hf, h1, h2⟩ := hd (ContinuousLinearMap.proj j)
      simpa [h1, h2] using key f hf
    obtain ⟨f, hf, h1⟩ := hb 0
    exact Prod.ext (by simpa [h1, h2] using key f hf) h2
  obtain ⟨s, hs, hi'⟩ := Sys.proj _ θ h hi
  obtain ⟨c, n, τ, h1, h2⟩ := hs.fib hS hi'
  exact ⟨M, θ, hθ, h, s, c, n, τ, hs, h1, h2⟩

theorem Th.mul_le (m n : ℕ) : Th Λ E m * Th Λ E n ≤ Th Λ E (m + n) :=
  Submodule.mul_le.2 fun _ hf _ hh => Th.mul hf hh

theorem gen_add {m d : ℕ} (h : ∀ e ≥ d, Th Λ E ((e + 1) * m) ≤ Th Λ E m * Th Λ E (e * m)) (e : ℕ)
    (he : d ≤ e) (l : ℕ) : Th Λ E ((e + l) * m) ≤ Th Λ E (l * m) * Th Λ E (e * m) := by
  induction l with
  | zero => intro f hf; simpa using Submodule.mul_mem_mul (Th.one (Λ := Λ) (E := E)) hf
  | succ l ih =>
    refine (h (e + l) (by omega)).trans ((mul_le_mul' le_rfl ih).trans ?_)
    rw [← mul_assoc, show (l + 1) * m = m + l * m by ring]
    exact mul_le_mul' (Th.mul_le _ _) le_rfl

theorem gen_hom (hΛ : IsLat Λ) {w M : ℕ} (θ : Fin M → (Fin g → ℂ) → ℂ)
    (hθ : Submodule.span ℂ (range θ) = Th Λ E w)
    (h : ∀ i, Th Λ E ((i + 1 + 1) * w) ≤ Th Λ E w * Th Λ E ((i + 1) * w)) (j : ℕ) :
    Th Λ E (j * w) ≤ (homogeneousSubmodule (Fin M) ℂ j).map (aeval θ).toLinearMap := by
  have h1 : Th Λ E w ≤ (homogeneousSubmodule (Fin M) ℂ 1).map (aeval θ).toLinearMap := by
    rw [← hθ, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, isHomogeneous_X ℂ i, by simp⟩
  rcases j with _ | j
  · intro f hf
    rw [zero_mul] at hf
    exact ⟨C (f 0), isHomogeneous_C _ _, funext fun v => by simp [Th.const hΛ hf v]⟩
  induction j with
  | zero => simpa using h1
  | succ j ih =>
    refine (h j).trans ((mul_le_mul' h1 ih).trans ?_)
    rw [← Submodule.map_mul, add_comm (j + 1) 1]
    exact Submodule.map_mono (homogeneousSubmodule_mul _ _)

theorem aeval_apply' {V σ : Type} (θ : σ → V → ℂ) (P : MvPolynomial σ ℂ) (v : V) :
    aeval θ P v = eval (fun i => θ i v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]
end UnitarySimilitudeShimura.ThetaRingFiniteness

namespace UnitarySimilitudeShimura
open ThetaRingFiniteness
theorem thetaAlg : ThetaPeak → ThetaAlg := by
  intro H g Λ E hΛ hE
  obtain ⟨hsep, hloc, hS⟩ := H g Λ E hΛ hE
  obtain ⟨m', hm', hb⟩ := exists_basePointFree_weight (E := E) hΛ fun v => by
    obtain ⟨m₀, h⟩ := hloc v
    obtain ⟨θ, h1, h2⟩ := (h (m₀ + 1) (Nat.le_succ _)).1
    exact ⟨m₀ + 1, Nat.succ_pos _, θ, h1, h2⟩
  obtain ⟨m₀, h₀⟩ := hloc 0
  have hm : 0 < (m₀ + 1) * m' := by positivity
  have sys := fun q (hq : 0 < q) => exists_sys hΛ hS (w := q * ((m₀ + 1) * m'))
    (fun v => by rw [← mul_assoc]; exact hb _ v) (h₀ _ (by
      have := Nat.le_mul_of_pos_left ((m₀ + 1) * m') hq
      have := Nat.le_mul_of_pos_right (m₀ + 1) hm'
      omega)).2
  generalize (m₀ + 1) * m' = m at hm sys
  obtain ⟨d, hd⟩ : ∃ d, ∀ e ≥ d, Th Λ E ((e + 1) * m) ≤ Th Λ E m * Th Λ E (e * m) := by
    have := sys 1 one_pos
    rw [one_mul] at this
    obtain ⟨-, -, -, -, s, c, n, τ, hs, hf, y, h1, h2⟩ := this
    obtain ⟨δ, b, h3, h4⟩ := hs.delta hm hsep hf h1 h2
    exact hs.gen h3 h4
  refine ⟨(d + 1) * m, by positivity, fun j hj => ?_⟩
  rw [← mul_assoc]
  have hk : d ≤ j * (d + 1) := by nlinarith
  have hk0 : 0 < j * (d + 1) := by positivity
  generalize j * (d + 1) = k at hk hk0
  obtain ⟨M, θ, hθ, h, s, c, n, τ, hs, hf, y, h1, -⟩ := sys k hk0
  have gen : ∀ j f, IsTheta Λ E (j * (k * m)) f → ∃ P : MvPolynomial (Fin (M + 1)) ℂ,
      P.IsHomogeneous j ∧ ∀ v, f v = eval (fun i => θ i v) P := fun j f hf => by
    obtain ⟨P, hP, rfl⟩ := gen_hom hΛ θ hθ (fun i => by
      have := gen_add hd ((i + 1) * k) (by nlinarith) k
      rwa [show ((i + 1) * k + k) * m = (i + 1 + 1) * (k * m) by ring, mul_assoc] at this) j hf
    exact ⟨P, hP, aeval_apply' θ P⟩
  refine ⟨M, θ, by positivity, h.th, h.sectionsBasePointFree, fun v w a ha => ?_, gen,
    fun x _ hx => hs.onto hf h1 θ hθ x hx⟩
  by_contra hvw
  obtain ⟨m₁, hm₁⟩ := hsep v w hvw
  obtain ⟨f, f1, f2, f3⟩ := hm₁ (m₁ * (k * m)) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨P, hP, hfP⟩ := gen _ f f1
  refine f2 ?_
  rw [hfP v, funext ha, eval_smul_hom hP, ← hfP w, f3, mul_zero]
end UnitarySimilitudeShimura
end
section
namespace UnitarySimilitudeShimura
theorem riemannFormAlgebraisation_neg_one : RiemannFormAlgebraisation (-1) := un2 (thetaAlg thetaPeak)
theorem un : AbelianUniformisation := ⟨-1, Or.inr rfl, un1, riemannFormAlgebraisation_neg_one⟩
end UnitarySimilitudeShimura
end
