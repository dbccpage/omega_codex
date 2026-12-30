import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Steps

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open ModelCorollaries.Statement (HasMean Equidistributed Rep Corresponds)
open Subgroup (connectedComponentOfOne)
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.SatoTateComponents.DataA
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ Irr)

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [Group G] [IsTopologicalGroup G] in
theorem pre_comp (e : G ≃ₜ G) (x : G) : e ⁻¹' connectedComponent (e x) = connectedComponent x :=
  Set.Subset.antisymm (fun y h => by simpa using e.symm.continuous.mapsTo_connectedComponent _ h) (e.continuous.mapsTo_connectedComponent x)

theorem open_comp (o : IsOpen (connectedComponent (1 : G))) (x : G) : IsOpen (connectedComponent x) := by
  rw [← pre_comp (.mulLeft x⁻¹) x]
  exact (by simpa using o : IsOpen (connectedComponent (Homeomorph.mulLeft x⁻¹ x))).preimage (Homeomorph.continuous _)

variable [CompactSpace G] [T2Space G] {S : Type} [Group S] [TopologicalSpace S] [DiscreteTopology S] [Finite S]

theorem inl_mem {Γ : Type} [Group Γ] (φ : Γ →* G) (o : Function.Surjective φ) (γ : Γ →* S) [c : CompactSpace (φ.prod γ).range] {y : G}
    (h : y ∈ connectedComponent (1 : G)) : (y, 1) ∈ (φ.prod γ).range := by
  let A := (φ.prod γ).range.comap (MonoidHom.inl G S)
  have : (γ.ker.map φ).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (γ.ker.index_map_dvd o)⟩
  have : A.FiniteIndex := Subgroup.finiteIndex_of_le (H := γ.ker.map φ) (by rintro _ ⟨w, k, rfl⟩; exact ⟨w, Prod.ext rfl k⟩)
  have cl : IsClosed (A : Set G) := (isCompact_iff_compactSpace.2 c).isClosed.preimage (Continuous.prodMk_left 1)
  exact IsClopen.connectedComponent_subset ⟨cl, A.isOpen_of_isClosed_of_finiteIndex cl⟩ A.one_mem h

theorem vanish {K : Type} [Field K] [NumberField K] {g : Pl K → G} (e : Equidistributed g) {F : G → ℝ} (c : Continuous F) (p : ∀ x, 0 ≤ F x)
    (k : ∀ x y, F (x * y * x⁻¹) = F y) (z : ∀ᶠ v in cofinite, F (g v) = 0) (x : G) : F x = 0 := by
  borelize G
  obtain ⟨μ, _, _⟩ := ST.exists_haar G
  have a := ModelCorollaries.Statement.SatoTateLaw₂.mean_congr (b := fun _ => 0) (e.law μ (fun x => F x) (by fun_prop) fun x y => by rw [k]) (z.mono fun v h => by simp [h])
  have b : HasMean (fun _ : Pl K => 0) 0 := by simp [HasMean]
  have := tendsto_nhds_unique a b
  rw [integral_complex_ofReal] at this
  exact ST.eq_zero_of_integral μ c p (by exact_mod_cast this) x

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {F : G → ℂ}

theorem avg_class (k : IsClassFun F) : IsClassFun fun x => ⨍ y in connectedComponent x, F y ∂μ := fun a x => by
  let e : G ≃ₜ G := (Homeomorph.mulLeft a).trans (.mulRight a⁻¹)
  have m : MeasurePreserving e μ μ := (MulAut.conj a).toMonoidHom.measurePreserving e.continuous e.surjective rfl
  show ⨍ y in connectedComponent (e x), F y ∂μ = _
  simp only [setAverage_eq, measureReal_def]
  rw [← m.setIntegral_preimage_emb e.measurableEmbedding, ← m.measure_preimage_emb e.measurableEmbedding, pre_comp]
  exact congr(_ • ∫ y in _, $(funext (k a)) y ∂μ)

theorem avg_cont (o : IsOpen (connectedComponent (1 : G))) : Continuous fun x => ⨍ y in connectedComponent x, F y ∂μ :=
  IsLocallyConstant.continuous <| (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    mem_of_superset ((open_comp o x).mem_nhds mem_connectedComponent) fun y h => by simp only [Set.mem_ofPred, connectedComponent_eq h]

theorem inner (x : G) : ∫ y in connectedComponent 1, (F (x * y) - ⨍ u in connectedComponent (x * y), F u ∂μ) ∂μ = 0 := by
  have := (measurePreserving_mul_left μ x).setIntegral_preimage_emb (measurableEmbedding_mulLeft x) (fun y => F y - ⨍ u in connectedComponent y, F u ∂μ)
    (connectedComponent (Homeomorph.mulLeft x 1))
  rw [← pre_comp (.mulLeft x) 1]
  refine this.trans <| (setIntegral_congr_fun isClosed_connectedComponent.measurableSet fun y h => ?_).trans (setAverage_sub_setAverage (measure_ne_top _ _) F)
  simp only [connectedComponent_eq h]

theorem indep (o : IsOpen (connectedComponent (1 : G))) (H : Subgroup (G × S)) [CompactSpace H] [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    (i : ∀ y ∈ connectedComponent (1 : G), (y, 1) ∈ H) {Ψ : G → ℂ} (c : Continuous Ψ) (k : IsClassFun Ψ) (z : ∀ x, ∫ y in connectedComponent 1, Ψ (x * y) ∂μ = 0) (h : S → ℂ) :
    ∫ w, Ψ w.1.1 * h w.1.2 ∂ν = 0 := by
  have ch : Continuous h := continuous_of_discreteTopology
  have s := integral_integral_swap_of_hasCompactSupport (f := fun (y : G) (w : H) => Ψ (y * w.1.1) * h w.1.2) (by unfold Function.uncurry; fun_prop) (.of_compactSpace _)
    (μ := μ.restrict (connectedComponent 1)) (ν := ν)
  have e (x y : G) : Ψ (y * x) = Ψ (x * y) := by rw [← k x]; simp [mul_assoc]
  rw [setIntegral_congr_fun isClosed_connectedComponent.measurableSet (g := fun _ => ∫ w, Ψ w.1.1 * h w.1.2 ∂ν) fun y m => by
    simpa using integral_mul_left_eq_self (μ := ν) (fun w => Ψ w.1.1 * h w.1.2) ⟨_, i y m⟩] at s
  simp only [integral_mul_const, ← e _ (Prod.fst _), z, zero_mul, integral_zero, setIntegral_const, smul_eq_zero] at s
  exact s.resolve_left (ENNReal.toReal_pos (o.measure_ne_zero μ ⟨1, mem_connectedComponent⟩) (measure_ne_top _ _)).ne'
end

section
variable {d : ℕ}
theorem roots_inv (U : unitaryGroup (Fin d) ℂ) : (U⁻¹).1.charpoly.roots = U.1.charpoly.roots.map (·⁻¹) := by
  obtain ⟨V, x, e⟩ := LanglandsGroupTheory.Forms.exists_diagonal U.2
  have D : (V⁻¹ * U * V).1 = diagonal x := by
    show star V.1 * U.1 * V.1 = _
    rw [e]; simp only [← mul_assoc, V.2.1, one_mul]; rw [mul_assoc, V.2.1, mul_one]
  have u := (V⁻¹ * U * V).2.1
  rw [D, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal] at u
  have : (U⁻¹).1 = V.1 * diagonal (fun i => (x i)⁻¹) * star V.1 := by
    show star U.1 = _
    rw [e, star_mul, star_mul, star_star, ← mul_assoc, star_eq_conjTranspose (diagonal x), diagonal_conjTranspose]
    congr 3; ext i
    exact eq_inv_of_mul_eq_one_left (by simpa using congr($u i i))
  rw [this, e, LanglandsGroupTheory.Forms.roots_conj V.2.1, LanglandsGroupTheory.Forms.roots_conj V.2.1, Multiset.map_map]; rfl

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
theorem trace_mem {A : Subalgebra ℂ (Γ → ℂ)} {M : Γ → Matrix (Fin d) (Fin d) ℂ} (h : ∀ a b, (fun x => M x a b) ∈ A) (j : ℕ) : (fun x => (M x ^ j).trace) ∈ A := by
  have k a b : (fun x => (M x ^ j) a b) ∈ A := by
    induction j generalizing a b with
    | zero => exact A.algebraMap_mem ((1 : Matrix _ _ ℂ) a b)
    | succ j ih => convert A.sum_mem (t := .univ) fun c _ => A.mul_mem (ih a c) (h c b) using 1; ext; simp [pow_succ, mul_apply]
  convert A.sum_mem (t := .univ) fun c _ => k c c using 1; ext; simp [trace]

theorem power_mem (ρ : Rep Γ d) (k : ℤ) : (fun x => ((ρ x).1.charpoly.roots.map (· ^ k)).sum) ∈ coeffs Γ := by
  obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp only [zpow_natCast, uni_pow]
    exact trace_mem (A := coeffs Γ) (M := fun x => (ρ x).1) (fun a b => Algebra.subset_adjoin ⟨d, ρ, a, b, rfl⟩) j
  let τ : Rep Γ d := ⟨⟨⟨fun x => UnitaryGroup.map_star (ρ x), by ext; simp [one_apply]⟩, fun x y => by ext; simp [mul_apply]⟩,
    ((continuous_subtype_val.comp ρ.continuous).matrix_map continuous_star).subtype_mk _⟩
  convert trace_mem (A := coeffs Γ) (M := fun x => ((ρ x)⁻¹).1) (fun a b => Algebra.subset_adjoin ⟨d, τ, b, a, rfl⟩) j using 2 with x
  rw [← SubmonoidClass.coe_pow, ← uni_pow, roots_inv]; simp
end

variable {J : Type} [Fintype J] {n : J → ℕ}
theorem spec_conj (x y : UnitaryGroupProduct₂ n) : spec (x * y * x⁻¹) = spec y := funext fun i => congr($(ST.roots_conj' (y i) (x i)).roots)

theorem ev_mem (G : Subgroup (UnitaryGroupProduct₂ n)) (P) : (fun x : G => ev P (spec x.1)) ∈ coeffs G := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [ev, MvPolynomial.eval_C]; exact (coeffs G).algebraMap_mem a
  | add p q a b => simp only [ev, map_add]; exact add_mem a b
  | mul_X p q a =>
    simp only [ev, map_mul, MvPolynomial.eval_X]
    exact mul_mem a (power_mem ⟨(Pi.evalMonoidHom _ q.1).comp G.subtype, (continuous_apply _).comp continuous_subtype_val⟩ q.2)

def q (x : UnitaryGroupProduct₂ n) : ℝ := ∑ i, ((spec x i).map (‖· - 1‖)).sum
theorem q_cont : Continuous (q (n := n)) := continuous_finsetSum _ fun i _ => Complex.continuous_re.comp <|
  (ModelCorollaries.Statement.SatoTateLaw₂.continuous_roots (Φ := fun m => ((m.map (‖· - 1‖)).sum : ℝ)) (by simp only [Multiset.map_map, ← Finset.sum_eq_multiset_sum, Function.comp]; fun_prop)).comp (continuous_apply i)
theorem le_q {x : UnitaryGroupProduct₂ n} {i z} (h : z ∈ spec x i) : ‖z - 1‖ ≤ q x :=
  (Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem (‖· - 1‖) h)).trans <|
    Finset.single_le_sum (f := fun i => ((spec x i).map (‖· - 1‖)).sum) (fun _ _ => Multiset.sum_nonneg (by simp)) (Finset.mem_univ i)
theorem card_spec (x : UnitaryGroupProduct₂ n) (i) : (spec x i).card = n i := by simpa [spec] using uni_pow (x i) 0
theorem q_le {x : UnitaryGroupProduct₂ n} {ε : ℝ} (h : ∀ i, ∀ z ∈ spec x i, ‖z - 1‖ ≤ ε) : q x ≤ (∑ i, n i : ℝ) * ε := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (Multiset.sum_le_card_nsmul _ ε (by simpa using h i)).trans (by simp [card_spec])
theorem q_one : q (1 : UnitaryGroupProduct₂ n) ≤ 0 := by
  simpa using q_le (x := (1 : UnitaryGroupProduct₂ n)) (ε := 0) fun i z h => by
    have := LanglandsGroupTheory.Forms.roots_conj (V := (1 : Matrix (Fin (n i)) _ ℂ)) (by simp) fun _ => 1
    simp only [diagonal_one, star_one, mul_one] at this
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le this.le h)
    simp
theorem eq_one {x : UnitaryGroupProduct₂ n} (h : q x ≤ 0) : x = 1 := funext fun i => ST.eq_one_of_trace _ <| by
  have : spec x i = .replicate (n i) 1 := Multiset.eq_replicate.2 ⟨card_spec x i, fun z m => by simpa [sub_eq_zero] using (le_q m).trans h⟩
  rw [LFunctionPoles₂.trace_eq_sum, show (x i).1.charpoly.roots = _ from this]; simp

theorem near (G : Subgroup (UnitaryGroupProduct₂ n)) [CompactSpace G] {C : Set G} (o : IsOpen C) (m : 1 ∈ C) : ∃ ε > (0 : ℝ), ∀ x : G, (∀ i, ∀ z ∈ spec x.1 i, ‖z - 1‖ < ε) → x ∈ C := by
  obtain ⟨δ, p, h⟩ := o.isClosed_compl.isCompact.exists_forall_le' (f := fun x : G => q x.1) (a := 0) (q_cont.comp continuous_subtype_val).continuousOn
    fun x k => lt_of_not_ge fun e => k ((Subtype.ext (eq_one e) : x = 1) ▸ m)
  have s : (0 : ℝ) ≤ ∑ i, n i := by positivity
  refine ⟨δ / (∑ i, n i + 1), by positivity, fun x k => by_contra fun c => ((h x c).trans (q_le fun i z m => (k i z m).le)).not_gt ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; push_cast at *; nlinarith

end GeneralLinearForms.Link.SatoTateComponents.DataA
