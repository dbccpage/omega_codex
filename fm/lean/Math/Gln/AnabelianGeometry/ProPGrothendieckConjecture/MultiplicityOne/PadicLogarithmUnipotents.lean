import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.InvarianceUnderPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.MultiplicityOne₅
open Filter Topology NormedSpace
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [NormedRing A] [NormedAlgebra ℂ_[p] A]
variable (p) in
def IsPadicLogarithm (u L : A) : Prop := ∃ f : ℂ_[p] → A, (∀ s : ℕ, f s = u ^ s) ∧ HasDerivAt f L 0 ∧ ContinuousOn f (Metric.closedBall 0 1) ∧ ∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → f (a + b) = f a * f b
theorem norm_natCast_padicComplex_le_one₅ (s : ℕ) : ‖(s : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ s
theorem eventually_exists_isPadicLogarithm [CompleteSpace A] : ∀ᶠ u : A in 𝓝 1, ∃ L, IsPadicLogarithm p u L ∧ (∀ x, x * L = 0 → x * u = x) ∧ ∀ x, Commute L x → Commute u x := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have r : 0 < (expSeries ℂ_[p] A).radius := lt_of_lt_of_le (by simpa using hp.out.pos) (FormalMultilinearSeries.le_radius_of_bound _ (max 1 ‖(1 : A)‖) (r := (p : NNReal)⁻¹) fun n => by
    rw [expSeries, norm_smul, mul_right_comm, ← map_natCast (zC p), norm_inv, HyperbolicCurves.e1_iso.norm_map_of_map_zero (map_zero _), PadicInt.norm_def, PadicInt.coe_natCast, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 n.factorial_ne_zero), Padic.valuation_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ContinuousMultilinearMap.norm_mkPiAlgebraFin_le
    simpa [← div_eq_mul_inv, div_le_one (pow_pos p0 n)] using pow_le_pow_right₀ (Nat.one_le_cast.2 hp.out.one_le : (1 : ℝ) ≤ p) (padicValNat_factorial_le p n))
  have := (show HasStrictFDerivAt exp ((ContinuousLinearEquiv.refl ℂ_[p] A : A →L[ℂ_[p]] A)) 0 from hasStrictFDerivAt_exp_zero_of_radius_pos r).map_nhds_eq_of_equiv
  rw [← exp_zero, ← this]
  refine mem_of_superset (image_mem_map (Metric.eball_mem_nhds 0 r)) ?_
  rintro _ ⟨L, m, rfl⟩
  have b (t : ℂ_[p]) (o : ‖t‖ ≤ 1) : t • L ∈ Metric.eball (0 : A) (expSeries ℂ_[p] A).radius := lt_of_le_of_lt (show edist (t • L) 0 ≤ edist L 0 by
    simpa [edist_zero_right, enorm_le_iff_norm_le, norm_smul] using mul_le_of_le_one_left (norm_nonneg L) o) m
  have a (s t : ℂ_[p]) (o : ‖s‖ ≤ 1) (o' : ‖t‖ ≤ 1) : exp ((s + t) • L) = exp (s • L) * exp (t • L) := add_smul s t L ▸ exp_add_of_commute_of_mem_ball (((Commute.refl L).smul_left s).smul_right t) (b s o) (b t o')
  refine ⟨L, ⟨fun t => exp (t • L), fun s => s.rec (by simp) fun s k => by simp only [Nat.cast_succ, a _ _ (norm_natCast_padicComplex_le_one₅ s) norm_one.le, k, one_smul, pow_succ], by simpa using hasDerivAt_exp_smul_const_of_mem_ball L 0 (b 0 (by simp)),
    continuousOn_exp.comp (by fun_prop) fun t o => b t (by simpa using o), a⟩, fun x o => ((expSeries_hasSum_exp_of_mem_ball' L m).mul_left x).unique ?_, fun x => Commute.exp_left⟩
  simpa using hasSum_single (f := fun n : ℕ => x * (n.factorial⁻¹ : ℂ_[p]) • L ^ n) 0 (by rintro (_ | n) <;> simp [pow_succ', ← mul_assoc, o])
theorem isPadicLogarithm_conj {u L : A} (h : IsPadicLogarithm p u L) (g : Aˣ) : IsPadicLogarithm p (g * u * g⁻¹) (g * L * g⁻¹) :=
  let ⟨f, a, b, c, d⟩ := h; ⟨fun t => g * f t * g⁻¹, fun s => by simp only [a, Units.conj_pow], (b.const_mul _).mul_const _, (continuousOn_const.mul c).mul continuousOn_const, fun s t o o' => by simp [d s t o o', mul_assoc]⟩
def IsRepresentationDerivative {B : Type} [Ring B] [Algebra ℂ_[p] B] (π : Aˣ →* B) (d : A →ₗ[ℂ_[p]] B) : Prop := (∀ (f : ℂ_[p] → Aˣ) L, f 0 = 1 → HasDerivAt (fun t => (f t).1) L 0 → HasDerivAt (fun t => (f t)⁻¹.1) (-L) 0 →
  ∀ μ : B →ₗ[ℂ_[p]] ℂ_[p], HasDerivAt (fun t => μ (π (f t))) (μ (d L)) 0) ∧ ∀ (u : Aˣ) η, η * η = 0 → u.1 = 1 + η → let _ := Module.compHom B (algebraMap ℚ ℂ_[p]); IsNilpotent (d η) ∧ π u = IsNilpotent.exp (d η)
theorem exists_bilinear_eq_sum_mul {K B C : Type} [Field K] [AddCommGroup B] [Module K B] [FiniteDimensional K B] [AddCommGroup C] [Module K C] (m : B →ₗ[K] C →ₗ[K] K) : ∃ (n : ℕ) (a : Fin n → B →ₗ[K] K) (b : Fin n → C →ₗ[K] K), ∀ x y, m x y = ∑ i, a i x * b i y :=
  ⟨_, (Module.finBasis K B).coord, fun i => m (Module.finBasis K B i), fun x y => by
    nth_rw 1 [← (Module.finBasis K B).sum_repr x]
    simp [-Module.Basis.sum_repr]⟩
variable (p A) in
def MatrixCoefficientAlgebra : Subalgebra ℂ_[p] (Aˣ → ℂ_[p]) where
  carrier := {P | ∃ (B : Type) (_ : Ring B) (_ : Algebra ℂ_[p] B) (_ : FiniteDimensional ℂ_[p] B) (π : Aˣ →* B) (d : A →ₗ[ℂ_[p]] B) (l : B →ₗ[ℂ_[p]] ℂ_[p]), P = l ∘ π ∧ IsRepresentationDerivative π d}
  algebraMap_mem' c := ⟨ℂ_[p], _, _, inferInstance, 1, 0, c • .id, funext fun _ => by simp, fun _ _ _ _ _ μ => by simpa using hasDerivAt_const _ _, fun _ _ _ _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨B, _, _, _, π, d, l, rfl, a, b⟩ ⟨C, _, _, _, π', d', l', rfl, a', b'⟩
    refine ⟨B × C, _, _, inferInstance, π.prod π', d.prod d', l.coprod l', rfl, fun f L x y z μ => by simpa [← map_add, Pi.add_def] using (a f L x y z (μ ∘ₗ .inl ..)).add (a' f L x y z (μ ∘ₗ .inr ..)), fun u η x y => ?_⟩
    obtain ⟨⟨m, e⟩, v⟩ := b u η x y
    obtain ⟨⟨n, e'⟩, v'⟩ := b' u η x y
    have k : IsNilpotent (d η, d' η) := ⟨m + n, Prod.ext (by simp [pow_add, e]) (by simp [pow_add, e'])⟩
    let _ := Module.compHom B (algebraMap ℚ ℂ_[p])
    let _ := Module.compHom C (algebraMap ℚ ℂ_[p])
    exact ⟨k, Prod.ext (v.trans (k.map_exp (RingHom.fst B C)).symm) (v'.trans (k.map_exp (RingHom.snd B C)).symm)⟩
  mul_mem' := by
    rintro _ _ ⟨B, _, _, _, π, d, l, rfl, a, b⟩ ⟨C, _, _, _, π', d', l', rfl, a', b'⟩
    let i : B →ₐ[ℂ_[p]] B ⊗[ℂ_[p]] C := Algebra.TensorProduct.includeLeft
    let j : C →ₐ[ℂ_[p]] B ⊗[ℂ_[p]] C := Algebra.TensorProduct.includeRight
    refine ⟨B ⊗[ℂ_[p]] C, _, _, inferInstance, ⟨⟨fun u => π u ⊗ₜ π' u, by simp [Algebra.TensorProduct.one_def]⟩, by simp⟩, i.toLinearMap ∘ₗ d + j.toLinearMap ∘ₗ d', .mul' _ _ ∘ₗ TensorProduct.map l l', rfl, fun f L x y z μ => ?_, fun u η x y => ?_⟩
    · obtain ⟨n, s, t, e⟩ := exists_bilinear_eq_sum_mul (TensorProduct.curry μ)
      simp only [TensorProduct.curry_apply, LinearMap.coe_restrictScalars] at e
      show HasDerivAt (fun t => μ (π (f t) ⊗ₜ π' (f t))) _ _
      simpa [i, j, e, x, Finset.sum_add_distrib] using HasDerivAt.fun_sum (u := .univ) fun k _ => (a f L x y z (s k)).mul (a' f L x y z (t k))
    obtain ⟨e, v⟩ := b u η x y
    obtain ⟨e', v'⟩ := b' u η x y
    have k : Commute (i (d η)) (j (d' η)) := by simp [i, j, Commute, SemiconjBy]
    let _ := Module.compHom B (algebraMap ℚ ℂ_[p])
    let _ := Module.compHom C (algebraMap ℚ ℂ_[p])
    intro _
    refine ⟨k.isNilpotent_add (e.map i) (e'.map j), .trans ?_ (IsNilpotent.exp_add_of_commute k (e.map i) (e'.map j)).symm⟩
    rw [← e.map_exp, ← e'.map_exp, ← v, ← v']
    exact .symm (by simp [i, j] : _ = π u ⊗ₜ π' u)
theorem linear_and_inverse_mem_matrixCoefficientAlgebra [FiniteDimensional ℂ_[p] A] (l : A →ₗ[ℂ_[p]] ℂ_[p]) : (fun u => l u.1) ∈ MatrixCoefficientAlgebra p A ∧ (fun u => l u⁻¹.1) ∈ MatrixCoefficientAlgebra p A := by
  have e {B : Type} [Ring B] [Module ℚ B] {η : B} (x : η * η = 0) : IsNilpotent η ∧ 1 + η = IsNilpotent.exp η := ⟨⟨2, (sq η).trans x⟩, by simp [IsNilpotent.exp_eq_sum ((sq η).trans x), Finset.sum_range_succ]⟩
  have c (μ : A →ₗ[ℂ_[p]] ℂ_[p]) {f : ℂ_[p] → A} {L} (y : HasDerivAt f L 0) : HasDerivAt (fun t => μ (f t)) (μ L) 0 := HasFDerivAt.comp_hasDerivAt (l := μ) 0 (LinearMap.toContinuousLinearMap μ).hasFDerivAt y
  let o := (MulOpposite.opLinearEquiv ℂ_[p] (M := A))
  refine ⟨⟨A, _, _, ‹_›, Units.coeHom A, .id, l, rfl, fun f L _ y _ μ => c μ y, fun u η x y => by intro _; exact ⟨(e x).1, y.trans (e x).2⟩⟩,
    Aᵐᵒᵖ, inferInstance, inferInstance, inferInstance, ⟨⟨fun u => .op u⁻¹.1, rfl⟩, by simp⟩, -o.toLinearMap, l ∘ₗ o.symm.toLinearMap, rfl, fun f L _ _ z μ => c (μ ∘ₗ o.toLinearMap) z, fun u η x y => ?_⟩
  intro _
  have := e (η := -MulOpposite.op η) (by simp [← MulOpposite.op_mul, x])
  exact ⟨this.1, .trans (congrArg MulOpposite.op (Units.inv_eq_of_mul_eq_one_right (a := 1 + -η) (by simp [y, add_mul, mul_add, x]))) this.2⟩
variable (p A) in
def MapsWithMatrixCoefficients (C : Type) [Ring C] [Algebra ℂ_[p] C] [FiniteDimensional ℂ_[p] C] : Submonoid (Aˣ → C) where
  carrier := {F | ∀ μ : C →ₗ[ℂ_[p]] ℂ_[p], μ ∘ F ∈ MatrixCoefficientAlgebra p A}
  one_mem' μ := (MatrixCoefficientAlgebra p A).algebraMap_mem (μ 1)
  mul_mem' a b μ := by
    obtain ⟨n, s, t, e⟩ := exists_bilinear_eq_sum_mul ((LinearMap.mul _ C).compr₂ μ)
    convert sum_mem (t := .univ) fun k _ => mul_mem (a (s k)) (b (t k))
    exact funext fun u => (e _ _).trans (by simp)
theorem eq_zero_on_unipotents_of_span_logarithms {H : Type} [Group H] [TopologicalSpace H] [MeasureValuedCocycles.Pf H] (R : H →* Aˣ) {P} (m : P ∈ MatrixCoefficientAlgebra p A) (z : ∀ᶠ h in 𝓝 1, P (R h) = 0) :
    ∀ u ∈ Submonoid.closure {u : Aˣ | ∃ η ∈ Submodule.span ℂ_[p] {L | ∃ h, IsPadicLogarithm p (R h).1 L}, η * η = 0 ∧ u.1 = 1 + η}, P u = 0 := by
  obtain ⟨B, _, _, _, π, d, l, rfl, a, b⟩ := m
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 z)
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  let S := Algebra.adjoin ℂ_[p] (V.toSubmonoid.map (π.comp R) : Set B)
  have k : S.toSubmodule ≤ l.ker := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq, Submodule.span_le]
    rintro _ ⟨h, o, rfl⟩
    exact (interior_subset (v o) :)
  refine fun u o => k ((Submonoid.closure_le (S := S.toSubmonoid.comap π)).2 ?_ o)
  rintro u ⟨η, m, x, y⟩
  obtain ⟨⟨n, e⟩, w⟩ := b u η x y
  have : d η ∈ S := (Submodule.span_le (p := S.toSubmodule.comap d)).2 (by
    rintro L ⟨h, f, f1, f2, -, f3⟩
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S.toSubmodule _).1 fun μ o => by_contra fun q => ?_
    have f0 : f 0 = 1 := by simpa using f1 0
    choose! g g1 g2 using fun t (o : ‖t‖ ≤ 1) => show ∃ u : Aˣ, u.1 = f t ∧ u⁻¹.1 = f (-t) from ⟨⟨f t, f (-t), by rw [← f3 _ _ o (by simpa), add_neg_cancel, f0], by rw [← f3 _ _ (by simpa) o, neg_add_cancel, f0]⟩, rfl, rfl⟩
    have nb : ∀ᶠ t : ℂ_[p] in 𝓝 0, ‖t‖ ≤ 1 := mem_of_superset (Metric.closedBall_mem_nhds (0 : ℂ_[p]) one_pos) fun _ => mem_closedBall_zero_iff.1
    have i0 : V.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    obtain ⟨k, c⟩ := ((tendsto_nhdsWithin_iff.2 ⟨by simpa using HyperbolicCurves.p4_p0.const_mul (V.toSubgroup.index : ℂ_[p]), .of_forall fun k => mul_ne_zero (Nat.cast_ne_zero.2 i0) (HyperbolicCurves.prime_pow_ne_zero_padicComplex k)⟩).eventually
      ((a g L (Units.ext ((g1 0 (by simp)).trans f0)) (f2.congr_of_eventuallyEq (nb.mono g1)) (.congr_of_eventuallyEq (by simpa [Function.comp_def] using HasDerivAt.scomp 0 (by rwa [neg_zero] : HasDerivAt f L (-0)) (hasDerivAt_neg 0)) (nb.mono g2)) μ).eventually_ne (c := 0) q)).exists
    refine c ((Submodule.mem_dualAnnihilator μ).1 o _ (Algebra.subset_adjoin ⟨_, pow_mem (V.toSubgroup.pow_index_mem h) (p ^ k), congrArg π (Units.ext ?_)⟩))
    rw [← Nat.cast_pow, ← Nat.cast_mul, g1 _ (norm_natCast_padicComplex_le_one₅ _), f1, ← pow_mul]
    simp) m
  show π u ∈ S
  let _ := Module.compHom B (algebraMap ℚ ℂ_[p])
  rw [w, IsNilpotent.exp_eq_sum e]
  exact sum_mem fun i _ => S.smul_mem (pow_mem this i) _
end ProPGrothendieck.MultiplicityOne₅
