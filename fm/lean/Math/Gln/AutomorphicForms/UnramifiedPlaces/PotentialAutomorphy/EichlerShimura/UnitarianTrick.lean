import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Filter Topology MeasureTheory Matrix
open scoped Classical ComplexConjugate InnerProductSpace

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.BothCore

section
variable {P : Type} [Countable P] {e : P → ℝ → ℂ} {𝒞 : Set (P → Multiset ℂ)}

theorem countable_shifts (fib : ∀ v z, {t | e v t = z}.Countable) (hC : 𝒞.Countable) (c : P → Multiset ℂ) :
    {s | ∃ σ ∈ 𝒞, ∃ v, ∃ β ∈ σ v, ∃ a ∈ c v, e v s = a / β}.Countable := by
  have : (⋃ σ ∈ 𝒞, ⋃ v, ⋃ β ∈ ((σ v).toFinset : Set ℂ), ⋃ a ∈ ((c v).toFinset : Set ℂ), {t | e v t = a / β}).Countable :=
    hC.biUnion fun σ _ => Set.countable_iUnion fun v => (Finset.countable_toSet _).biUnion fun β _ =>
      (Finset.countable_toSet _).biUnion fun a _ => fib v _
  refine this.mono ?_
  rintro s ⟨σ, h1, v, β, h2, a, h3, h4⟩
  simp only [Set.mem_iUnion]
  exact ⟨σ, h1, v, β, by simpa using h2, a, by simpa using h3, h4⟩

theorem pick (add : ∀ v s t, e v (s + t) = e v s * e v t) (fib : ∀ v z, {t | e v t = z}.Countable) (hC : 𝒞.Countable)
    (Ω : P → Prop) (c c' : P → Multiset ℂ) (α : ℝ → P → Multiset ℂ)
    (h1 : ∀ t, ∃ σ ∈ 𝒞, ∃ y, ∀ᶠ v in cofinite, α t v = (σ v).map (· * e v y)) (h0 : ∀ t, ∀ᶠ v in cofinite, ∀ z ∈ α t v, z ≠ 0)
    (h2 : ∀ t, ∀ᶠ v in cofinite, Ω v → ∀ z ∈ α t v, z * e v (-t) ∈ c v ∨ z * e v t ∈ c' v) :
    ∃ t, (∀ᶠ v in cofinite, Ω v → ∀ z ∈ α t v, z * e v (-t) ∈ c v) ∨ ∀ᶠ v in cofinite, Ω v → ∀ z ∈ α t v, z * e v t ∈ c' v := by
  by_contra no
  have cnt := (countable_shifts fib hC c').image2 (countable_shifts fib hC c) fun a b => (a - b) / 2
  refine Cardinal.not_countable_real (cnt.mono fun t _ => ?_)
  obtain ⟨n1, n2⟩ := not_or.1 (not_exists.1 no t)
  obtain ⟨σ, hσ, y, hy⟩ := h1 t
  have key (b : P → Multiset ℂ) (s : ℝ) (v) (e1 : α t v = (σ v).map (· * e v y)) (z) (m : z ∈ α t v) (ne : z ≠ 0) (k : z * e v s ∈ b v) :
      ∃ σ ∈ 𝒞, ∃ v, ∃ β ∈ σ v, ∃ a ∈ b v, e v (y + s) = a / β := by
    rw [e1] at m
    obtain ⟨β, mβ, rfl⟩ := Multiset.mem_map.1 m
    refine ⟨σ, hσ, v, β, mβ, _, k, ?_⟩
    rw [add, mul_assoc, mul_div_cancel_left₀ _ (left_ne_zero_of_mul ne)]
  have all := hy.and ((h0 t).and (h2 t))
  obtain ⟨v, a1, a2, a3, a4⟩ := ((not_eventually.1 n1).and_eventually all).exists
  obtain ⟨w, b1, b2, b3, b4⟩ := ((not_eventually.1 n2).and_eventually all).exists
  push Not at a1 b1
  obtain ⟨a0, z, mz, a1⟩ := a1
  obtain ⟨b0, x, mx, b1⟩ := b1
  exact ⟨y + t, key c' t v a2 z mz (a3 z mz) ((a4 a0 z mz).resolve_left a1), y + -t, key c (-t) w b2 x mx (b3 x mx) ((b4 b0 x mx).resolve_right b1), by ring⟩
end

theorem fibre {l : ℝ} (hl : l ≠ 0) (z : ℂ) : {t : ℝ | Complex.exp (l * -(t * Complex.I)) = z}.Countable := by
  have h := Set.Countable.preimage_cexp (Set.countable_singleton z)
  refine (h.preimage_of_injOn (f := fun t : ℝ => (l : ℂ) * -(t * Complex.I)) fun s _ t _ e => ?_).mono fun t ht => ht
  simpa [hl] using e

theorem norm_tw (a : Multiset ℂ) {w : ℂ} (h : ‖w‖ = 1) : (a.map (· * w)).sum * conj (a.map (· * w)).sum = a.sum * conj a.sum := by
  rw [Multiset.sum_map_mul_right, Multiset.map_id', map_mul, mul_mul_mul_comm, Complex.mul_conj' w, h]; simp

theorem sum_map_conj_mul_conj (a : Multiset ℂ) : (a.map conj).sum * conj (a.map conj).sum = a.sum * conj a.sum := by
  rw [← map_multiset_sum, Complex.conj_conj, mul_comm]

theorem untwist {P : Type} [Countable P] {l : P → ℝ} (hl : ∀ v, l v ≠ 0) {e : P → ℝ → ℂ} (he : ∀ v t, e v t = Complex.exp (l v * -(t * Complex.I)))
    (G : (P → Multiset ℂ) → Prop) (tw : ∀ α t, G α → G fun v => (α v).map (· * e v t)) (cj : ∀ α, G α → G fun v => (α v).map conj)
    (nz : ∀ α, G α → ∀ᶠ v in cofinite, ∀ z ∈ α v, ‖z‖ = 1) {𝒞 : Set (P → Multiset ℂ)} (hC : 𝒞.Countable)
    (few : ∀ α, G α → ∃ σ ∈ 𝒞, ∃ y, ∀ᶠ v in cofinite, α v = (σ v).map (· * e v y)) (Ω : P → Prop) (c : P → Multiset ℂ)
    (h : ∀ t, ∃ α, G α ∧ ∀ᶠ v in cofinite, Ω v → α v ⊆ (c v).map (· * e v t) + ((c v).map (· * e v t)).map conj) :
    ∃ α, G α ∧ ∀ᶠ v in cofinite, Ω v → α v ⊆ c v := by
  choose α g h using h
  have add (v s t) : e v (s + t) = e v s * e v t := by rw [he, he, he, ← Complex.exp_add]; congr 1; push_cast; ring
  have zero (v) : e v 0 = 1 := by simp [he]
  have star (v t) : conj (e v t) = e v (-t) := by rw [he, he, ← Complex.exp_conj]; simp
  obtain ⟨t, k | k⟩ := pick add (fun v z => by simpa only [he] using fibre (hl v) z) hC Ω c (fun v => (c v).map conj) α (fun t => few _ (g t))
    (fun t => (nz _ (g t)).mono fun v a z m => norm_ne_zero_iff.1 (by simp [a z m])) fun t => (h t).mono fun v a o z m => by
      refine (Multiset.mem_add.1 (a o m)).imp (fun b => ?_) fun b => ?_
      · obtain ⟨x, mx, rfl⟩ := Multiset.mem_map.1 b
        rwa [mul_assoc, ← add, add_neg_cancel, zero, mul_one]
      · obtain ⟨_, b', rfl⟩ := Multiset.mem_map.1 b
        obtain ⟨x, mx, rfl⟩ := Multiset.mem_map.1 b'
        rw [map_mul, star, mul_assoc, ← add, neg_add_cancel, zero, mul_one]
        exact Multiset.mem_map_of_mem _ mx
  · refine ⟨_, tw _ (-t) (g t), k.mono fun v a o z m => ?_⟩
    obtain ⟨x, mx, rfl⟩ := Multiset.mem_map.1 m
    exact a o x mx
  · refine ⟨_, cj _ (tw _ t (g t)), k.mono fun v a o z m => ?_⟩
    obtain ⟨_, m', rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨x, mx, rfl⟩ := Multiset.mem_map.1 m'
    obtain ⟨y, my, b⟩ := Multiset.mem_map.1 (a o x mx)
    rwa [← b, Complex.conj_conj]

section
variable {Z : Type} [Group Z]

def rt : Z →* Module.End ℂ (Z → ℂ) where
  toFun y := LinearMap.funLeft ℂ ℂ (· * y)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

@[simp] theorem rightTranslate_apply₆ (y : Z) (f : Z → ℂ) (σ : Z) : rt y f σ = f (σ * y) := rfl

theorem exists_minimal (W : Submodule ℂ (Z → ℂ)) [FiniteDimensional ℂ W] (ne : W ≠ ⊥) (inv : ∀ y, ∀ f ∈ W, rt y f ∈ W) :
    ∃ V ≤ W, V ≠ ⊥ ∧ (∀ y, ∀ f ∈ V, rt y f ∈ V) ∧ ∀ c, (∀ z, c * z = z * c) → ∃ r : ℂ, ∀ f ∈ V, rt c f = r • f := by
  obtain ⟨V, ⟨le, nV, iV⟩, min⟩ := (measure fun V : Submodule ℂ (Z → ℂ) => Module.finrank ℂ V).wf.has_min
    {V | V ≤ W ∧ V ≠ ⊥ ∧ ∀ y, ∀ f ∈ V, rt y f ∈ V} ⟨W, le_rfl, ne, inv⟩
  have := Submodule.finiteDimensional_of_le le
  have := Submodule.nontrivial_iff_ne_bot.2 nV
  refine ⟨V, le, nV, iV, fun c hc => ?_⟩
  obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue ((rt c).restrict (iV c))
  obtain ⟨g, hg⟩ := hr.exists_hasEigenvector
  have eq : V ⊓ Module.End.eigenspace (rt c) r = V := by
    refine Submodule.eq_of_le_of_finrank_le inf_le_left (not_lt.1 (min _ ⟨inf_le_left.trans le, ?_, fun y f m => ⟨iV y f m.1, ?_⟩⟩))
    · refine (Submodule.ne_bot_iff _).2 ⟨g, ⟨g.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hg.apply_eq_smul)⟩, fun z => hg.2 (Subtype.ext z)⟩
    · refine Module.End.mem_eigenspace_iff.2 ?_
      rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply, Module.End.mem_eigenspace_iff.1 m.2, map_smul]
  exact ⟨r, fun f m => Module.End.mem_eigenspace_iff.1 (eq.ge m).2⟩

variable [TopologicalSpace Z]

theorem of_isometry {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (L : Z →* Module.End ℂ H)
    (u : ∀ g x y, ⟪L g x, L g y⟫_ℂ = ⟪x, y⟫_ℂ) (c : ∀ v, Continuous (L · v)) :
    ∃ ρ : URep Z (Module.finrank ℂ H), ∀ z, ∀ β ∈ eig ρ z, (L z).HasEigenvalue β := by
  let e := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ H)
  have k : Continuous fun g => e (L g) := continuous_matrix fun i j => by
    simpa only [e, LinearMap.toMatrixOrthonormal_apply_apply] using continuous_const.inner (c _)
  have s (g) : star (L g) = L g⁻¹ := ((LinearMap.eq_adjoint_iff ..).2 fun x y => by
    rw [← u g, ← Module.End.mul_apply, ← map_mul]; simp).symm
  have m (g) : e (L g) ∈ unitaryGroup (Fin (Module.finrank ℂ H)) ℂ := by
    rw [mem_unitaryGroup_iff', ← map_star, s, ← map_mul, ← map_mul]; simp
  refine ⟨⟨MonoidHom.mk' (fun g => ⟨e (L g), m g⟩) fun a b => Subtype.ext (by simp), k.subtype_mk _⟩, fun z β h => ?_⟩
  have : (e (L z)).charpoly = (L z).charpoly := LinearMap.charpoly_toMatrix (L z) (stdOrthonormalBasis ℂ H).toBasis
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← this]
  exact Polynomial.isRoot_of_mem_roots h

variable [IsTopologicalGroup Z]

theorem exists_unitary (K : Subgroup Z) (hK : IsCompact (K : Set Z)) (W : Submodule ℂ (Z → ℂ)) [FiniteDimensional ℂ W] (ne : W ≠ ⊥) (cont : ∀ f ∈ W, Continuous f)
    (inv : ∀ y, ∀ f ∈ W, rt y f ∈ W) (split : ∀ z, ∃ c, (∀ x, c * x = x * c) ∧ ∃ k ∈ K, z = c * k)
    (un : ∀ f ∈ W, f ≠ 0 → ∀ c (r : ℂ), (∀ σ, f (c * σ) = r * f σ) → ‖r‖ = 1) :
    ∃ d > 0, ∃ ρ : URep Z d, ∀ z, ∀ β ∈ eig ρ z, ∃ f ∈ W, f ≠ 0 ∧ rt z f = β • f := by
  obtain ⟨V, le, nV, iV, sc⟩ := exists_minimal W ne inv
  have := Submodule.finiteDimensional_of_le le
  have := Submodule.nontrivial_iff_ne_bot.2 nV
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have : μ.IsMulRightInvariant := ⟨fun g => by
    have : IsProbabilityMeasure (μ.map (· * g)) := ⟨by rw [Measure.map_apply (measurable_mul_const g) .univ]; simp⟩
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  have sc' (z) : ∃ (r : ℂ) (k : K), ‖r‖ = 1 ∧ ∀ f ∈ V, ∀ σ, f (σ * z) = r * f (σ * k) := by
    obtain ⟨c, hc, k, hk, rfl⟩ := split z
    obtain ⟨r, hr⟩ := sc c hc
    obtain ⟨g, mg, ng⟩ := (Submodule.ne_bot_iff _).1 nV
    refine ⟨r, ⟨k, hk⟩, un g (le mg) ng c r fun σ => ?_, fun f m σ => ?_⟩
    · rw [hc]; exact congrFun (hr g mg) σ
    · rw [hc, ← mul_assoc]; exact congrFun (hr f m) _
  let res : V →ₗ[ℂ] C(K, ℂ) := ⟨⟨fun f => ⟨fun k => f.1 k, (cont _ (le f.2)).comp continuous_subtype_val⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let T : V →ₗ[ℂ] Lp ℂ 2 μ := (ContinuousMap.toLp 2 μ ℂ).toLinearMap ∘ₗ res
  have ires : Function.Injective res := (injective_iff_map_eq_zero _).2 fun f h => Subtype.ext <| funext fun z => by
    obtain ⟨r, k, -, hr⟩ := sc' z
    have a := hr _ f.2 1
    have b : f.1 k = 0 := congr($h k)
    rw [one_mul, one_mul, b, mul_zero] at a
    exact a
  have iT : Function.Injective T := (ContinuousMap.toLp_injective μ).comp ires
  let A : Z →* Module.End ℂ V := Representation.subrepresentation rt V iV
  have ip (x y : V) : ⟪T x, T y⟫_ℂ = ∫ k : K, y.1 k * conj (x.1 k) ∂μ := ContinuousMap.inner_toLp μ (res x) (res y)
  have u (g x y) : ⟪T (A g x), T (A g y)⟫_ℂ = ⟪T x, T y⟫_ℂ := by
    obtain ⟨r, k, nr, hr⟩ := sc' g
    rw [ip, ip, ← integral_mul_right_eq_self (fun k : K => y.1 k * conj (x.1 k)) k]
    refine integral_congr_ae (.of_forall fun j => ?_)
    change y.1 (j * g) * conj (x.1 (j * g)) = y.1 (j * k) * conj (x.1 (j * k))
    rw [hr _ y.2, hr _ x.2, map_mul, mul_mul_mul_comm, Complex.mul_conj', nr]; simp
  have c (x : V) : Continuous fun g => T (A g x) := (ContinuousMap.toLp 2 μ ℂ).continuous.comp <|
    ContinuousMap.continuous_of_continuous_uncurry (fun g => res (A g x)) ((cont _ (le x.2)).comp (f := fun p : Z × K => p.2 * p.1) (by fun_prop))
  let E := LinearEquiv.ofInjective T iT
  have := E.finiteDimensional
  have := E.symm.toEquiv.nontrivial
  let L : Z →* Module.End ℂ (LinearMap.range T) := (E.conjRingEquiv : _ →* _).comp A
  have l (g x) : L g (E x) = E (A g x) := by simp [L]
  obtain ⟨ρ, h⟩ := of_isometry L (fun g => E.surjective.forall₂.2 fun x y => by rw [l, l]; exact u g x y)
    (E.surjective.forall.2 fun x => by simp only [l]; exact (c x).subtype_mk _)
  refine ⟨_, Module.finrank_pos, ρ, fun z β m => ?_⟩
  obtain ⟨w, hw⟩ := (h z β m).exists_hasEigenvector
  obtain ⟨x, rfl⟩ := E.surjective w
  have e1 := hw.apply_eq_smul
  rw [l, ← map_smul] at e1
  exact ⟨x, le x.2, fun z => hw.2 (by rw [show x = 0 from Subtype.ext z, map_zero]), congrArg Subtype.val (E.injective e1)⟩

omit [TopologicalSpace Z] [IsTopologicalGroup Z] in
theorem isRoot {f : Z → ℂ} (ne : f ≠ 0) {z : Z} {β : ℂ} (h : rt z f = β • f) {H : Polynomial ℂ}
    (k : ∀ a b, ∑ j ∈ H.support, H.coeff j * f (a * z ^ j * b) = 0) : H.IsRoot β := by
  obtain ⟨σ, n⟩ := Function.ne_iff.1 ne
  have p (j : ℕ) : f (σ * z ^ j * 1) = β ^ j * f σ := by
    rw [mul_one]
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ← mul_assoc, pow_succ' β, mul_assoc β, ← ih]; exact congrFun h _
  have := k σ 1
  simp only [p, ← mul_assoc, ← Finset.sum_mul] at this
  exact (Polynomial.eval_eq_sum.trans ((mul_eq_zero.1 this).resolve_right n))
end

theorem eventually_all {M P : Type} [AddCommGroup M] [Module ℂ M] (W : Submodule ℂ M) [FiniteDimensional ℂ W] (N : P → Submodule ℂ M)
    (h : ∀ f ∈ W, ∀ᶠ v in cofinite, f ∈ N v) : ∀ᶠ v in cofinite, W ≤ N v := by
  obtain ⟨s, rfl⟩ : W.FG := Module.Finite.iff_fg.1 inferInstance
  exact ((Finset.eventually_all s).2 fun f m => h f (Submodule.subset_span m)).mono fun v k => Submodule.span_le.2 k

theorem eventually_of_subtype {P : Type} {p Q : P → Prop} (h : ∀ᶠ v : {x // p x} in cofinite, Q v.1) : ∀ᶠ v in cofinite, p v → Q v :=
  eventually_cofinite.2 <| ((eventually_cofinite.1 h).image Subtype.val).subset fun v m => ⟨⟨v, (not_imp.1 m).1⟩, (not_imp.1 m).2, rfl⟩

section
variable {Z : Type} [Group Z] [TopologicalSpace Z] {d : ℕ}

theorem eig_conj (ρ : URep Z d) {u u' g : Z} (h : ρ u' = ρ (g * u * g⁻¹)) : eig ρ u' = eig ρ u := by
  rw [eig, eig, h, map_mul, Submonoid.coe_mul, charpoly_mul_comm, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel_left]

theorem eig_ne (ρ : URep Z d) (hd : 0 < d) (u : Z) : eig ρ u ≠ 0 := by
  rw [← Multiset.card_pos, eig, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact hd

theorem exists_param [IsTopologicalGroup Z] (K : Subgroup Z) (hK : IsCompact (K : Set Z)) (W : Submodule ℂ (Z → ℂ)) [FiniteDimensional ℂ W] (ne : W ≠ ⊥)
    (cont : ∀ f ∈ W, Continuous f) (inv : ∀ y, ∀ f ∈ W, (fun σ => f (σ * y)) ∈ W) (split : ∀ z, ∃ c, (∀ x, c * x = x * c) ∧ ∃ k ∈ K, z = c * k)
    (un : ∀ f ∈ W, f ≠ 0 → ∀ c (r : ℂ), (∀ σ, f (c * σ) = r * f σ) → ‖r‖ = 1) {P : Type} (Fr : P → Z) (H : P → Polynomial ℂ)
    (k : ∀ f ∈ W, ∀ᶠ v in cofinite, ∀ a b, ∑ j ∈ (H v).support, (H v).coeff j * f (a * Fr v ^ j * b) = 0) :
    ∃ d > 0, ∃ ρ : URep Z d, ∀ᶠ v in cofinite, ∀ β ∈ eig ρ (Fr v), (H v).IsRoot β := by
  obtain ⟨d, hd, ρ, h⟩ := exists_unitary K hK W ne cont inv split un
  let N (v : P) : Submodule ℂ (Z → ℂ) :=
    { carrier := {f | ∀ a b, ∑ j ∈ (H v).support, (H v).coeff j * f (a * Fr v ^ j * b) = 0}
      zero_mem' := by simp
      add_mem' := fun x y a b => by simp [mul_add, Finset.sum_add_distrib, x a b, y a b]
      smul_mem' := fun c _ x a b => by simp [mul_left_comm _ c, ← Finset.mul_sum, x a b] }
  refine ⟨d, hd, ρ, (eventually_all W N k).mono fun v le β m => ?_⟩
  obtain ⟨f, mf, nf, e⟩ := h _ β m
  exact isRoot nf e (le mf)
end

open Polynomial in
theorem mem_of_isRoot {k : ℕ} {α : Fin k → ℂ} {z : ℂ} (r : ((∏ i, (X - C (α i))).map conj * ∏ i, (X - C (α i))).IsRoot z) :
    z ∈ Finset.univ.val.map α + (Finset.univ.val.map α).map conj := by
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ : (∃ i, z = conj (α i)) ∨ ∃ i, z = α i := by simpa [Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using r
  · exact Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))))
  · exact Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ i)))

theorem exists_member {r : ℕ} {P : Type} [Infinite P] {α : P → Multiset ℂ} {ρ : Fin r → P → Multiset ℂ} (ne : ∀ v, α v ≠ 0) (e : α =ᶠ[cofinite] ∑ t, ρ t) :
    ∃ t, ∀ᶠ v in cofinite, ρ t v ⊆ α v := by
  obtain ⟨v, hv⟩ := e.exists
  obtain ⟨t, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((Finset.sum_apply ..).symm.trans hv.symm).trans_ne (ne v))
  refine ⟨t, e.mono fun w hw z m => ?_⟩
  rw [hw, Finset.sum_apply]
  exact Multiset.mem_sum.2 ⟨t, Finset.mem_univ _, m⟩

end UnramifiedPlaces.PotentialAutomorphy.BothCore
