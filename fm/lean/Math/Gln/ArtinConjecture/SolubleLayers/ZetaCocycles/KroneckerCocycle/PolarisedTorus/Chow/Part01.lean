import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ExtensionOfPoints
import Gln.ForMathlib.Compatibility.ShortNames
section
open Filter Topology Set
namespace ArtinSoluble.ThetaChow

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
  have hd : Differentiable ℂ fun z => eval (l z) c := (UnitarySimilitudeShimura.ExtensionOfPoints.diff_eval c).comp hl
  have hZ : {z | eval (l z) c = 0}.Countable := by
    have h1 : AnalyticOnNhd ℂ (fun z => eval (l z) c) univ := fun z _ => hd.analyticAt z
    have h2 := h1.preimage_zero_mem_codiscrete (x := 0) (by simpa [l] using ha)
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (by simpa [preimage, compl_ofPred] using (mem_codiscrete'.1 h2).2)
  have hp := hZ.isPathConnected_compl_of_one_lt_rank (by simp)
  refine ⟨l '' {z | eval (l z) c = 0}ᶜ, ?_, ⟨0, by simpa [l] using ha, by simp [l]⟩,
    ⟨1, by simpa [l] using hb, by simp [l]⟩, (hp.image hl.continuous).isConnected.isPreconnected⟩
  rintro _ ⟨z, hz, rfl⟩; exact hz
end ArtinSoluble.ThetaChow
end

section
open Filter Topology Set Polynomial
namespace ArtinSoluble.ThetaChow
open UnitarySimilitudeShimura.ExtensionOfPoints

theorem polynomialGrowth_prod {ι E κ : Type} [SeminormedAddCommGroup E] {π : ι → E} (s : Finset κ) (g : κ → ι → ℝ)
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

theorem lagrange_exists_polynomial_map_eval_eq {k : ℕ} (c : MvPolynomial (Fin k) ℂ) (hc : c ≠ 0) (n : ℕ) (Ψ : (Fin k → ℂ) → ℂ[X])
    (hn : ∀ a, (Ψ a).natDegree ≤ n)
    (hd : ∀ t, DifferentiableOn ℂ (fun a => (Ψ a).eval t) {a | MvPolynomial.eval a c ≠ 0})
    (hg : ∀ t, HasPolynomialGrowth₄ (fun a : {a | MvPolynomial.eval a c ≠ 0} => a.1) fun a => ‖(Ψ a).eval t‖) :
    ∃ Q : (MvPolynomial (Fin k) ℂ)[X], Q.natDegree ≤ n ∧
      ∀ a, MvPolynomial.eval a c ≠ 0 → Q.map (MvPolynomial.eval a) = Ψ a := by
  classical
  have h1 : ∀ t, ∃ q : MvPolynomial (Fin k) ℂ, ∀ a, MvPolynomial.eval a c ≠ 0 →
      (Ψ a).eval t = MvPolynomial.eval a q := fun t => by
    obtain ⟨C, D, -, h⟩ := hg t
    obtain ⟨q, -, hq⟩ := polyGrowth' k D c _ C hc (hd t) fun a ha => h ⟨a, ha⟩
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

theorem Fib.polynomialGrowth_prod_sub (h : Fib r Φ c τ) {F : Y → ℂ} (hF : Good r Φ F) (t : ℂ) (s : Finset (Fin n)) :
    HasPolynomialGrowth₄ (fun a : {a | MvPolynomial.eval a c ≠ 0} => a.1) fun a => ‖∏ i ∈ s, (t - F (τ a i))‖ := by
  simp only [norm_prod]
  exact polynomialGrowth_prod s _ (fun i _ => ((HasPolynomialGrowth₄.const _ ‖t‖).add (h.pg hF i)).mono fun a => norm_sub_le _ _)
    fun _ _ => norm_nonneg _

theorem Fib.norm (h : Fib r Φ c τ) {F : Y → ℂ} (hF : Good r Φ F) :
    ∃ Q : (MvPolynomial (Fin k) ℂ)[X], ∀ a, MvPolynomial.eval a c ≠ 0 → ∀ t,
      (Q.map (MvPolynomial.eval a)).eval t = ∏ i, (t - F (τ a i)) := by
  refine (lagrange_exists_polynomial_map_eval_eq c h.ne n (fun a => ∏ i, (X - C (F (τ a i))))
    (fun a => by rw [natDegree_finsetProd_X_sub_C_eq_card]; simp) (fun t a ha => ?_) (fun t => by
      simpa [eval_prod] using h.polynomialGrowth_prod_sub hF t Finset.univ)).imp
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
  refine (lagrange_exists_polynomial_map_eval_eq c h.ne n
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
    refine (HasPolynomialGrowth₄.sum Finset.univ _ fun i _ => (h.pg hF i).mul (h.polynomialGrowth_prod_sub hb t (Finset.univ.erase i))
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
end ArtinSoluble.ThetaChow
end
