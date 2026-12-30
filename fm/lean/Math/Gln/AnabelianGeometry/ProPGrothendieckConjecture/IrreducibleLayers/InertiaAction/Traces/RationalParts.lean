import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Traces.SeparatingCharacters

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.CuspidalExtension (KernelConj continuous_kernelConj_apply)
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {O : OpenSubgroup X.F} {W W' W'' : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W'] [AddCommGroup W''] [Module ℂ_[p] W'']
  {S S' : Submodule ℚ_[p] (X.F → ℚ_[p])} {c c' : X.F → W}
theorem eq_of_forall_dual_eq {a b : W} (h : ∀ l : Dual ℂ_[p] W, l a = l b) : a = b := eval_apply_injective ℂ_[p] (LinearMap.ext h)
variable (O S W) in
def cfI : Submodule ℂ_[p] (X.F → W) where
  carrier := {c | HasCoordinatesInSpan O S c}
  zero_mem' l := by simp
  add_mem' {a b} u v l := by
    rw [show l ∘ (a + b) = l ∘ a + l ∘ b from funext fun y => map_add .., Set.indicator_add']
    exact add_mem (u l) (v l)
  smul_mem' r a u l := by
    rw [show l ∘ (r • a) = (r • l) ∘ a from funext fun y => map_smul ..]
    exact u _
theorem In_congr_on (h : HasCoordinatesInSpan O S c) (e : ∀ y ∈ O, c' y = c y) : HasCoordinatesInSpan O S c' := fun l => Set.indicator_congr (s := (O : Set X.F)) (f := l ∘ c) (g := l ∘ c') (fun y m => congrArg l (e y m).symm) ▸ h l
theorem In_linearMap_comp (h : HasCoordinatesInSpan O S c) (φ : W →ₗ[ℂ_[p]] W') : HasCoordinatesInSpan O S (φ ∘ c) := fun l => h (l ∘ₗ φ)
theorem indicator_dual_comp_mem_of_In (h : HasCoordinatesInSpan O S c) (l : Dual ℂ_[p] W) {P : Submodule ℂ_[p] (X.F → ℂ_[p])} (k : ∀ f ∈ S, algebraMap _ _ ∘ f ∈ P) : (O : Set X.F).indicator (l ∘ c) ∈ P :=
  Submodule.span_le.2 (by rintro _ ⟨f, m, rfl⟩; exact k f m) (h l)
theorem eq_of_forall_function_eq_on (h : HasCoordinatesInSpan O S c) {x y : X.F} (a : x ∈ O) (b : y ∈ O) (k : ∀ f ∈ S, f x = f y) : c x = c y := eq_of_forall_dual_eq fun l => by
  simpa [a, b] using indicator_dual_comp_mem_of_In h l (P := LinearMap.eqLocus (.proj x) (.proj y)) fun f m => congrArg (algebraMap ℚ_[p] ℂ_[p]) (k f m)
theorem In_translate_right_left (s : IsStableFunctionSpace₂ O S) (h : HasCoordinatesInSpan O S c) {x : X.F} (a : x ∈ O) : HasCoordinatesInSpan O S (c <| · * x) ∧ HasCoordinatesInSpan O S (c <| x * ·) := by
  classical
  have k : ∀ t : X.F → X.F, (∀ y, t y ∈ O ↔ y ∈ O) → (∀ f ∈ S, f ∘ t ∈ S) → HasCoordinatesInSpan O S (c ∘ t) := fun t u v l => by
    have := indicator_dual_comp_mem_of_In h l (P := Submodule.comap (LinearMap.funLeft _ _ t) (Submodule.span ℂ_[p] ((algebraMap ℚ_[p] ℂ_[p] ∘ ·) '' ((S : Submodule ℚ_[p] (X.F → ℚ_[p])) : Set (X.F → ℚ_[p]))))) fun f m => Submodule.subset_span ⟨_, v f m, rfl⟩
    convert Submodule.mem_comap.1 this using 1
    ext y; simp [Set.indicator, u, LinearMap.funLeft_apply]
  exact ⟨k _ (fun y => O.toSubgroup.mul_mem_cancel_right a) fun f m => ((s.2.1 f m).2.2 x a).2, k _ (fun y => O.toSubgroup.mul_mem_cancel_left a) fun f m => ((s.2.1 f m).2.2 x a).1⟩
theorem openSubgroup_i1 {f : X.F → ℂ_[p]} (o : ∀ y ∉ O, f y = 0) (m : f ∈ Submodule.span ℂ_[p] ((algebraMap _ _ ∘ ·) '' (S : Set (X.F → ℚ_[p])))) : HasCoordinatesInSpan O S f := fun l => by
  rw [Set.indicator_eq_self.2 fun y u => by_contra fun v => u (by simp [o y v]), show l ∘ f = l 1 • f from funext fun y => by simpa [mul_comm] using l.map_smul (f y) 1]
  exact Submodule.smul_mem _ _ m
theorem exists_interpolation_In (s : IsStableFunctionSpace₂ O S) : ∃ (m : ℕ) (t : X.F → Fin m → ℂ_[p]) (q : Fin m → X.F), (∀ i, HasCoordinatesInSpan O S (t · i) ∧ q i ∈ O) ∧ ∀ c : X.F → W, HasCoordinatesInSpan O S c → ∀ y ∈ O, c y = ∑ i, t y i • c (q i) := by
  have := s.1
  obtain ⟨m, t, q, t1, t2, t3⟩ := exists_interpolation_basis_points S
  have a : ∀ i, q i ∈ O := fun i => by_contra fun o => by simpa [t2] using (s.2.1 _ (t1 i)).2.1 _ o
  refine ⟨m, fun y i => algebraMap _ _ (t i y), q, fun i => ⟨openSubgroup_i1 (fun y o => by simp [(s.2.1 _ (t1 i)).2.1 _ o]) (Submodule.subset_span ⟨_, t1 i, rfl⟩), a i⟩, fun c h y o => eq_of_forall_dual_eq (p := p) fun l => ?_⟩
  simpa [a, o, -algebraMap_smul] using indicator_dual_comp_mem_of_In h l (P := LinearMap.eqLocus (.proj y) (∑ i, algebraMap _ ℂ_[p] (t i y) • .proj (q i))) fun f m => by simpa [Algebra.smul_def, mul_comm] using congrArg (algebraMap _ ℂ_[p]) (t3 f m y)
theorem openSubgroup_im [Module.Finite ℂ_[p] W] {d : X.F → W'} (h : HasCoordinatesInSpan O S c) (h' : HasCoordinatesInSpan O S' d) (b : W →ₗ[ℂ_[p]] W' →ₗ[ℂ_[p]] W'') : HasCoordinatesInSpan O (S * S') fun y => b (c y) (d y) := fun l => by
  let e := Module.finBasis ℂ_[p] W
  convert (Submodule.span ℂ_[p] ((algebraMap ℚ_[p] ℂ_[p] ∘ ·) '' ((S * S' : Submodule ℚ_[p] (X.F → ℚ_[p])) : Set (X.F → ℚ_[p])))).sum_mem (t := Finset.univ) fun i _ => ((Submodule.span_mul_span ..).trans_le (Submodule.span_mono ?_))
    (Submodule.mul_mem_mul (h (e.coord i)) (h' (l ∘ₗ b (e i))))
  · ext y
    by_cases o : y ∈ O
    · simp only [Finset.sum_apply, Pi.mul_apply, Set.indicator_of_mem (s := (O : Set X.F)) o, Function.comp_apply]
      conv_lhs => rw [← e.sum_repr (c y)]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rfl
    · simp [o]
  · rintro _ ⟨_, ⟨f, u, rfl⟩, _, ⟨f', v, rfl⟩, rfl⟩
    exact ⟨_, Submodule.mul_mem_mul u v, funext fun y => map_mul ..⟩
theorem stableFunctionSpace_mul (s : IsStableFunctionSpace₂ O S) (s' : IsStableFunctionSpace₂ O S') : IsStableFunctionSpace₂ O (S * S') := by
  have k : ∀ t : X.F → X.F, (∀ f ∈ S, f ∘ t ∈ S) → (∀ f ∈ S', f ∘ t ∈ S') → ∀ f ∈ S * S', f ∘ t ∈ S * S' := fun t a b f m =>
    Submodule.mul_induction_on m (fun u c v d => Submodule.mul_mem_mul (a u c) (b v d)) fun _ _ => add_mem
  refine ⟨Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 s.1).mul (Module.Finite.iff_fg.1 s'.1)), fun f m => ⟨Submodule.mul_induction_on m (fun u c v d => (s.2.1 u c).1.mul (s'.2.1 v d).1) fun _ _ => .add,
    fun y o => Submodule.mul_induction_on (C := fun f => f y = 0) m (fun u c v d => by simp [(s.2.1 u c).2.1 y o]) fun _ _ a b => by simp [a, b], fun x o => ⟨k _ (fun f m => ((s.2.1 f m).2.2 x o).1) (fun f m => ((s'.2.1 f m).2.2 x o).1) f m,
      k _ (fun f m => ((s.2.1 f m).2.2 x o).2) (fun f m => ((s'.2.1 f m).2.2 x o).2) f m⟩⟩, (s.2.2.and s'.2.2).mono fun e h => k _ h.1 h.2⟩
open scoped Classical in
variable (O) in
def cfE : (O.toSubgroup → ℂ_[p]) →ₗ[ℂ_[p]] X.F → ℂ_[p] := .pi fun y => if h : y ∈ O then .proj (⟨y, h⟩ : O.toSubgroup) else 0
theorem extendByZero_apply_of_mem (w : O.toSubgroup → ℂ_[p]) {y} (h : y ∈ O) : cfE O w y = w ⟨y, h⟩ := by simp [cfE, h]
theorem extendByZero_apply_of_not_mem (w : O.toSubgroup → ℂ_[p]) {y} (h : y ∉ O) : cfE O w y = 0 := by simp [cfE, h]
attribute [irreducible] cfE
theorem cfE_isLocallyConstant_and_eventually_invariant {w : O.toSubgroup → ℂ_[p]} (lc : IsLocallyConstant w) : IsLocallyConstant (cfE O w) ∧ ∀ᶠ e in 𝓝 1, ∀ y, cfE O w (KernelConj X.M e y) = cfE O w y := by
  have a : IsLocallyConstant (cfE O w) := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
    by_cases h : y ∈ O
    · rw [← O.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, h⟩, eventually_map]
      exact (lc.eventually_eq ⟨y, h⟩).mono fun z e => (extendByZero_apply_of_mem w z.2).trans (e.trans (extendByZero_apply_of_mem w h).symm)
    · exact (O.isClosed.isOpen_compl.eventually_mem h).mono fun z e => (extendByZero_apply_of_not_mem w e).trans (extendByZero_apply_of_not_mem w h).symm
  refine ⟨a, (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : X.E)) (P := fun e y => cfE O w (KernelConj X.M e y) = cfE O w y) fun y _ => ?_).mono fun e h y => h y trivial⟩
  filter_upwards [(a.comp_continuous (continuous_kernelConj_apply X.M continuous_fst continuous_snd)).eventually_eq (1, y), (a.comp_continuous continuous_snd).eventually_eq ((1 : X.E), y)] with z u v
  exact u.trans (Eq.trans (by simp) v.symm)
variable (ψ : O.toSubgroup →* ℂ_[p])
theorem extendByZero_character_mul (x : O.toSubgroup) (y : X.F) : cfE O ψ (x * y) = ψ x * cfE O ψ y ∧ cfE O ψ (y * x) = ψ x * cfE O ψ y := by
  by_cases h : y ∈ O
  · rw [extendByZero_apply_of_mem _ h, extendByZero_apply_of_mem _ (O.toSubgroup.mul_mem x.2 h), extendByZero_apply_of_mem _ (O.toSubgroup.mul_mem h x.2), ← map_mul]
    exact ⟨rfl, (map_mul ψ ⟨y, h⟩ x).trans ((mul_comm ..).trans (map_mul ..).symm)⟩
  · simp [extendByZero_apply_of_not_mem _ h, extendByZero_apply_of_not_mem _ (mt (O.toSubgroup.mul_mem_cancel_left x.2).1 h), extendByZero_apply_of_not_mem _ (mt (O.toSubgroup.mul_mem_cancel_right x.2).1 h)]
def cfL : Submodule ℚ_[p] (X.F → ℚ_[p]) := LinearMap.range (.pi fun y => Dual.eval ℚ_[p] ℂ_[p] (cfE O ψ y))
variable {ψ}
theorem mem_rationalParts_iff_exists_dual {f} : f ∈ cfL ψ ↔ ∃ l : Dual ℚ_[p] ℂ_[p], l ∘ cfE O ψ = f := Iff.rfl
attribute [irreducible] cfL
theorem rationalParts_spec_of_isLocallyConstant (lc : IsLocallyConstant ψ) : IsStableFunctionSpace₂ O (cfL ψ) ∧ HasCoordinatesInSpan O (cfL ψ) (cfE O ψ) := by
  obtain ⟨a, b⟩ := cfE_isLocallyConstant_and_eventually_invariant lc
  have := a.range_finite.to_subtype
  refine ⟨⟨Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (LinearMap.funLeft ℚ_[p] ℚ_[p] (Set.rangeFactorization (cfE O ψ)))) (fun f m => (mem_rationalParts_iff_exists_dual.1 m).elim fun l e => ⟨fun z => l z, e⟩), ?_,
    b.mono fun e h => fun f m => (mem_rationalParts_iff_exists_dual.1 m).elim fun l k => mem_rationalParts_iff_exists_dual.2 ⟨l, by rw [← k]; exact funext fun y => congrArg l (h y).symm⟩⟩, openSubgroup_i1 (fun y => extendByZero_apply_of_not_mem _) ?_⟩
  · intro f m
    obtain ⟨l, rfl⟩ := mem_rationalParts_iff_exists_dual.1 m
    exact ⟨(a.comp l).continuous, fun y o => (congrArg l (extendByZero_apply_of_not_mem _ o)).trans (map_zero l), fun x o => ⟨mem_rationalParts_iff_exists_dual.2 ⟨l ∘ₗ .mulLeft _ (ψ ⟨x, o⟩), funext fun y => congrArg l (extendByZero_character_mul ψ ⟨x, o⟩ y).1.symm⟩,
      mem_rationalParts_iff_exists_dual.2 ⟨l ∘ₗ .mulLeft _ (ψ ⟨x, o⟩), funext fun y => congrArg l (extendByZero_character_mul ψ ⟨x, o⟩ y).2.symm⟩⟩⟩
  let V := Submodule.span ℚ_[p] (Set.range (cfE O ψ))
  have : FiniteDimensional ℚ_[p] V := .span_of_finite _ a.range_finite
  obtain ⟨π, h⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let e := Module.finBasis ℚ_[p] V
  convert (Submodule.span ℂ_[p] ((algebraMap ℚ_[p] ℂ_[p] ∘ ·) '' ((cfL ψ : Submodule ℚ_[p] (X.F → ℚ_[p])) : Set (X.F → ℚ_[p])))).sum_mem (t := Finset.univ) fun i _ => Submodule.smul_mem _ (e i).1 (Submodule.subset_span ⟨_, mem_rationalParts_iff_exists_dual.2 ⟨e.coord i ∘ₗ π, rfl⟩, rfl⟩)
  ext y
  have := congrArg Subtype.val ((e.sum_repr (π (cfE O ψ y))).trans (LinearMap.congr_fun h ⟨_, Submodule.subset_span ⟨y, rfl⟩⟩))
  rw [Submodule.coe_sum] at this
  rw [Finset.sum_apply]
  exact this.symm.trans (Finset.sum_congr rfl fun i _ => (Algebra.smul_def ..).trans (mul_comm ..))
theorem eventually_eq_zero_of_constant_mem_mul_cfL (s : IsStableFunctionSpace₂ O S) (x : O.toSubgroup) : ∀ᶠ k in atTop, ∀ ψ : O.toSubgroup →* ℂ_[p], IsLocallyConstant ψ → ψ x ^ p ^ (k + 1) = 1 → ψ x ^ p ^ k ≠ 1 → ∀ f ∈ S * cfL ψ, (∀ y ∈ O, f y = f 1) → f = 0 := by
  have := s.1
  let A : End ℚ_[p] S := (LinearMap.funLeft ℚ_[p] ℚ_[p] (x.1 * ·)).restrict fun f m => ((s.2.1 f m).2.2 x x.2).1
  have a : ∀ (j : ℕ) (v : S) y, ((A ^ j) v).1 y = v.1 ((x ^ j).1 * y) := fun j => by
    induction j with
    | zero => simp
    | succ j i => exact fun v y => by rw [pow_succ', pow_succ, Subgroup.coe_mul, mul_assoc, ← i]; rfl
  refine (eventually_fixed_pow_of_fixed_pow_succ p A).mono fun k h ψ lc u v f m o => ?_
  have s₁ := (rationalParts_spec_of_isLocallyConstant lc).1
  have s₂ := stableFunctionSpace_mul s s₁
  have := s₂.1
  have sj := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero (∑ j ∈ Finset.range p, (A ^ p ^ k) ^ j)).2 fun w e => by
    have := LinearMap.congr_fun (mul_geom_sum (A ^ p ^ k) p) w
    rw [End.mul_apply, e, map_zero, ← pow_mul, ← pow_succ, eq_comm, LinearMap.sub_apply, sub_eq_zero] at this
    rw [LinearMap.sum_apply, Finset.sum_congr rfl (g := fun _ => w) fun j _ => (End.pow_apply ..).trans (Function.iterate_fixed (h w this) j), Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℚ_[p]] at e
    exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 hp.out.ne_zero)).1 e)
  rw [pow_succ, pow_mul] at u
  rw [← map_pow] at u v
  simp only [← pow_mul] at sj
  replace a := fun j => a (p ^ k * j)
  simp only [pow_mul x] at a
  generalize x ^ p ^ k = x at *
  let D : End ℚ_[p] (X.F → ℚ_[p]) := LinearMap.funLeft ℚ_[p] ℚ_[p] (x.1 * ·) - 1
  have d : ∀ f ∈ S * cfL ψ, D f ∈ S * cfL ψ := fun f m => sub_mem ((s₂.2.1 f m).2.2 x x.2).1 m
  have b : ∀ (j : ℕ), ∀ f ∈ S * cfL ψ, (f <| (x ^ j).1 * ·) - f ∈ (S * cfL ψ).map D := fun j f m => by
    induction j with
    | zero => simp
    | succ j i =>
      convert add_mem i (Submodule.mem_map_of_mem ((s₂.2.1 f m).2.2 _ (x ^ j).2).1) using 1
      ext y; simp [D, pow_succ, mul_assoc, LinearMap.funLeft_apply]
  have le : S * cfL ψ ≤ (S * cfL ψ).map D := Submodule.mul_le.2 fun r r1 t t1 => by
    obtain ⟨w, e⟩ := sj ⟨r, r1⟩
    convert sum_mem (t := Finset.range p) fun j _ => b j _ (Submodule.mul_mem_mul w.2 ((s₁.2.1 t t1).2.2 _ (x⁻¹ ^ j).2).1)
    obtain ⟨l, rfl⟩ := mem_rationalParts_iff_exists_dual.1 t1
    ext y
    have e1 : r y = ∑ j ∈ Finset.range p, w.1 ((x ^ j).1 * y) := by simpa [a] using (congrArg (fun z : S => z.1 y) e).symm
    have e2 : ∑ j ∈ Finset.range p, l (cfE O ψ ((x⁻¹ ^ j).1 * y)) = 0 := by
      have := mul_geom_sum (ψ x⁻¹) p
      rw [map_inv, inv_pow, u, inv_one, sub_self, mul_eq_zero, sub_eq_zero, inv_eq_one, or_iff_right v] at this
      simp only [(extendByZero_character_mul ψ _ y).1, ← map_sum, ← Finset.sum_mul, map_pow, map_inv, this, zero_mul, map_zero]
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, Function.comp_apply, e2, e1, Finset.sum_mul]
    simp
  refine congrArg Subtype.val ((injective_iff_map_eq_zero (D.restrict d)).1 (LinearMap.injective_iff_surjective.2 fun w => (le w.2).elim fun r e => ⟨⟨r, e.1⟩, Subtype.ext e.2⟩) ⟨f, m⟩ (Subtype.ext (funext fun y => ?_)))
  refine sub_eq_zero.2 (show f (x * y) = f y from ?_)
  by_cases h : y ∈ O
  · rw [o y h, o _ (O.toSubgroup.mul_mem x.2 h)]
  · rw [(s₂.2.1 f m).2.1 y h, (s₂.2.1 f m).2.1 _ (mt (O.toSubgroup.mul_mem_cancel_left x.2).1 h)]
end ProPGrothendieck.IR.J2
