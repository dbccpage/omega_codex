import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.TensorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
open Filter Topology Function Finset
namespace ArtinSoluble.L.Vec.RationalInterpolation
open C.Rec Loc

theorem lagrange {C M X I : Type} [NormedField C] [IsUltrametricDist C] [AddCommGroup M] [Module C M] [TopologicalSpace X] [Finite I]
    {F : Subfield C} (ev : M →ₗ[C] X → C) (W : Submodule F M) (cont : ∀ m ∈ W, Continuous (ev m)) (rat : ∀ m ∈ W, ∀ k, ev m k ∈ F)
    {U : Set X} (hU : IsCompact U) {f : I → M} (hf : ∀ i, f i ∈ Submodule.span C (W : Set M)) :
    ∃ (n : ℕ) (g : Fin n → X) (e : Fin n → M), (∀ j, g j ∈ U ∧ e j ∈ W ∧ ∀ k ∈ U, ‖ev (e j) k‖ ≤ 1) ∧
      (∀ i j, ev (e i) (g j) = if i = j then 1 else 0) ∧ ∀ m ∈ Submodule.span C (Set.range f), ∀ k ∈ U, ev m k = ∑ j, ev m (g j) * ev (e j) k := by
  classical
  have := Fintype.ofFinite I
  have sm {c : C} {m} (hc : c ∈ F) (hm : m ∈ W) : c • m ∈ W := W.smul_mem ⟨c, hc⟩ hm
  suffices H : ∀ s : Finset M, (∀ m ∈ s, m ∈ W) → ∃ (n : ℕ) (g : Fin n → X) (e : Fin n → M), (∀ j, g j ∈ U ∧ e j ∈ W ∧ ∀ k ∈ U, ‖ev (e j) k‖ ≤ 1) ∧
      (∀ i j, ev (e i) (g j) = if i = j then 1 else 0) ∧ ∀ m ∈ s, ∀ k ∈ U, ev m k = ∑ j, ev m (g j) * ev (e j) k by
    choose s h1 h2 using fun i => Submodule.mem_span_finite_of_mem_span (hf i)
    obtain ⟨n, g, e, a, b, c⟩ := H (univ.biUnion s) fun m hm => (mem_biUnion.1 hm).elim fun i h => h1 i h.2
    refine ⟨n, g, e, a, b, fun m hm k hk => ?_⟩
    have : Submodule.span C (Set.range f) ≤ LinearMap.eqLocus (LinearMap.proj k ∘ₗ ev) (∑ j, (LinearMap.proj (g j) ∘ₗ ev).smulRight (ev (e j) k)) :=
      Submodule.span_le.2 <| Set.range_subset_iff.2 fun i =>
        Submodule.span_le.2 (fun m hm => by simpa using c m (mem_biUnion.2 ⟨i, mem_univ _, hm⟩) k hk) (h2 i)
    simpa using this hm
  intro s hs
  induction s using Finset.induction with
  | empty => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | insert m s _ ih =>
    simp only [forall_mem_insert] at hs ⊢
    obtain ⟨n, g, e, a, b, c⟩ := ih hs.2
    obtain ⟨r, rW, hr⟩ : ∃ r ∈ W, ∀ k, ev r k = ev m k - ∑ j, ev m (g j) * ev (e j) k :=
      ⟨m - ∑ j, ev m (g j) • e j, sub_mem hs.1 (sum_mem fun j _ => sm (rat _ hs.1 _) (a j).2.1), by simp⟩
    by_cases! z : ∀ k ∈ U, ev r k = 0
    · exact ⟨n, g, e, a, b, by simpa only [hr, sub_eq_zero] using z, c⟩
    obtain ⟨y, yU, y0⟩ := z
    obtain ⟨x, xU, mx⟩ := hU.exists_isMaxOn ⟨y, yU⟩ (cont r rW).norm.continuousOn
    have x0 : ev r x ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 y0).trans_le (mx yU))
    have rg j : ev r (g j) = 0 := by simp [hr, b]
    obtain ⟨u, uW, hu⟩ : ∃ u ∈ W, ∀ k, ev u k = ev r k / ev r x := ⟨_, sm (inv_mem (rat r rW x)) rW, by simp [div_eq_inv_mul]⟩
    have u1 k (hk : k ∈ U) : ‖ev u k‖ ≤ 1 := by rw [hu, norm_div]; exact div_le_one_of_le₀ (mx hk) (norm_nonneg _)
    refine ⟨n + 1, Fin.cons x g, Fin.cons u fun j => e j - ev (e j) x • u,
      Fin.cases ⟨xU, uW, u1⟩ fun j => ⟨(a j).1, W.sub_mem (a j).2.1 (sm (rat _ (a j).2.1 _) uW), fun k hk => ?_⟩, ?_, ?_⟩
    rotate_right
    · rw [Fin.cons_succ, sub_eq_add_neg, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((a j).2.2 k hk)
        (by simpa using mul_le_one₀ ((a j).2.2 x xU) (norm_nonneg _) (u1 k hk)))
    · simp [Fin.forall_fin_succ, hu, rg, x0, b, (Fin.succ_ne_zero _).symm]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      sum_sub_distrib, ← mul_assoc, ← sum_mul]
    exact ⟨fun k _ => by linear_combination ev u k * hr x - hr k - (eq_div_iff x0).1 (hu k),
      fun v hv k hk => by rw [← c v hv k hk, ← c v hv x xU]; ring⟩

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}

theorem exists_subgroup : ∃ U : Subgroup (GL (Fin N) K), U = cpt K N ∧ IsOpen (cpt K N) ∧ IsCompact (cpt K N) := by
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨O, hO⟩ : ∃ O : Subring K, ∀ x, x ∈ O ↔ ‖x‖ ≤ 1 := ⟨(NormedField.valuation (K := K)).integer, fun _ => Iff.rfl⟩
  have ball : (O : Set K) = Metric.closedBall 0 1 := Set.ext fun x => (hO x).trans mem_closedBall_zero_iff.symm
  have int (A : Mat K N) (h : ∀ r c, A r c ∈ O) : ‖A.det‖ ≤ 1 ∧ ∀ r c, A.adjugate r c ∈ O := by
    obtain ⟨B, rfl⟩ : ∃ B, O.subtype.mapMatrix B = A := ⟨.of fun r c => ⟨_, h r c⟩, rfl⟩
    rw [← RingHom.map_det, ← RingHom.map_adjugate]
    exact ⟨(hO _).1 B.det.2, fun r c => (B.adjugate r c).2⟩
  have e : ((O.matrix (n := Fin N)).toSubmonoid.units : Set (GL (Fin N) K)) = cpt K N := by
    refine Set.ext fun g => ⟨fun h => ⟨fun r c => (hO _).1 (h.1 r c), (int g.1 h.1).1.antisymm ?_⟩, fun h => ?_⟩
    · rw [← norm_one (α := K), ← Matrix.det_one (n := Fin N), ← g.mul_inv, Matrix.det_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (int g⁻¹.1 h.2).1
    · have h1 r c := (hO _).2 (h.1 r c)
      refine ⟨h1, fun r c => show g⁻¹.1 r c ∈ O from ?_⟩
      rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]
      exact O.mul_mem ((hO _).2 (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.2.ge)) ((int _ h1).2 r c)
  exact ⟨_, e, e ▸ Submonoid.isOpen_units (IsOpen.matrix (S := (O : Set K)) (ball ▸ IsUltrametricDist.isOpen_closedBall _ one_ne_zero)),
    e ▸ Submonoid.units_isCompact (IsCompact.matrix (S := (O : Set K)) (ball ▸ isCompact_closedBall _ _))⟩

theorem isCompact_cpt : IsCompact (cpt K N) := exists_subgroup.choose_spec.2.2
theorem isClopen_cpt : IsClopen (cpt K N) := ⟨isCompact_cpt.isClosed, exists_subgroup.choose_spec.2.1⟩
theorem one_mem_cpt : 1 ∈ cpt K N := exists_subgroup.choose_spec.1.le (Subgroup.one_mem _)

variable (𝒱 : Weight N) {U : Set (GL (Fin N) K)} {A B : 𝒱.End K ℂ_[p]}

local notation "V" => 𝒱.loc (1 : Kˣ →ₜ* ℂ_[p]ˣ)

def cf : 𝒱.End K ℂ_[p] →ₗ[ℂ_[p]] GL (Fin N) K → ℂ_[p] where
  toFun C := coef 𝒱 fun _ => C
  map_add' _ _ := by ext; simp [coef, add_mul]
  map_smul' _ _ := by ext; simp [coef]

theorem matrixCoeff_apply (A : 𝒱.End K ℂ_[p]) (k) : cf 𝒱 A k = (A * V k⁻¹).trace := rfl

theorem continuous_coef {Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]} (h : Continuous Φ) : Continuous (coef 𝒱 Φ) :=
  (h.matrix_mul ((𝒱.continuous_loc _).comp continuous_inv)).matrix_trace

theorem ext (ho : IsOpen U) (hne : U.Nonempty) (h : ∀ k ∈ U, cf 𝒱 A k = cf 𝒱 B k) : A = B := by
  let t (A : 𝒱.End K ℂ_[p]) := Matrix.traceLinearMap _ ℂ_[p] ℂ_[p] ∘ₗ LinearMap.mulLeft ℂ_[p] A
  have : t A = t B := LinearMap.ext_on (𝒱.span_loc 1 ho.inv hne.inv) (Set.forall_mem_image.2 fun k hk => by simpa [matrixCoeff_apply, t] using h k⁻¹ hk)
  exact Matrix.ext_iff_trace_mul_right.2 (LinearMap.congr_fun this)

variable (p) in
def F2 : Subfield ℂ_[p] := (unramifiedQuadraticInclusion (p := p)).toRingHom.fieldRange

theorem exists_inc {x : ℂ_[p]} (h : x ∈ F2 p) (h1 : ‖x‖ ≤ 1) : ∃ z : Z2 p, inc z = x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨⟨y, y.2, (norm_algebraMap' ℂ_[p] y.1).ge.trans h1⟩, rfl⟩

variable (K) in
def rationalEndomorphisms₂ : Submodule (F2 p) (𝒱.End K ℂ_[p]) where
  carrier := {C | ∀ k, cf 𝒱 C k ∈ F2 p}
  zero_mem' := by simp
  add_mem' a b k := by rw [map_add]; exact add_mem (a k) (b k)
  smul_mem' c C a k := by rw [Subfield.smul_def, map_smul]; exact mul_mem c.2 (a k)

theorem loc_mem (g) : V g ∈ rationalEndomorphisms₂ K 𝒱 := fun k => by
  rw [matrixCoeff_apply, ← map_mul]
  generalize g * k⁻¹ = g
  have nm (x : K) : ∏ σ : Emb p K, embIn ℂ_[p] σ x ∈ F2 p := ⟨algebraMap _ _ (Algebra.norm ℚ_[p] x),
    (congrArg (algebraMap _ ℂ_[p]) (Algebra.norm_eq_prod_embeddings ℚ_[p] (PadicAlgCl p) x)).trans (map_prod _ _ _)⟩
  rw [Highest.twist_eq, Matrix.trace_smul, Units.smul_def, Units.val_mul]
  refine mul_mem (mul_mem (one_mem _) ?_) ?_
  · simpa [Matrix.GeneralLinearGroup.map_det] using nm (g.1.det ^ 𝒱.shift)
  · simpa [Matrix.trace, Highest.apply_ρ, prod_univ_sum, Weight.tens] using nm (𝒱.ρ g.1).trace

theorem mem_span {W : Set (𝒱.End K ℂ_[p])} (h : ∀ g, V g ∈ W) (A) : A ∈ Submodule.span ℂ_[p] W :=
  Submodule.span_mono (Set.image_subset_iff.2 fun g _ => h g) ((𝒱.span_loc 1 isOpen_univ Set.univ_nonempty).ge Submodule.mem_top)

theorem exists_basis {W} (hW : W ≤ rationalEndomorphisms₂ K 𝒱) (hV : ∀ g, V g ∈ W) (ho : IsOpen U) (hc : IsCompact U) (hne : U.Nonempty) :
    ∃ (n : ℕ) (g : Fin n → GL (Fin N) K) (C : Fin n → 𝒱.End K ℂ_[p]), (∀ i, g i ∈ U ∧ C i ∈ W) ∧
      (∀ i, ∀ k ∈ U, cf 𝒱 (C i) k ∈ W2 p) ∧ (∀ i j, cf 𝒱 (C i) (g j) = if i = j then 1 else 0) ∧ ∀ A, A = ∑ i, cf 𝒱 A (g i) • C i := by
  obtain ⟨n, g, C, a, b, c⟩ := lagrange (cf 𝒱) W (fun _ _ => continuous_coef 𝒱 continuous_const) (fun _ h => hW h) hc
    fun i => mem_span 𝒱 hV (Module.finBasis ℂ_[p] _ i)
  refine ⟨n, g, C, fun i => ⟨(a i).1, (a i).2.1⟩, fun i k hk => ?_, b,
    fun A => ext 𝒱 ho hne fun k hk => by simpa using c A (Module.Basis.mem_span _ _) k hk⟩
  obtain ⟨z, hz⟩ := exists_inc (hW (a i).2.1 k) ((a i).2.2 k hk)
  exact ⟨z, z.2, hz⟩

theorem mul_mem_rationalEndomorphisms (hA : A ∈ rationalEndomorphisms₂ K 𝒱) (hB : B ∈ rationalEndomorphisms₂ K 𝒱) : A * B ∈ rationalEndomorphisms₂ K 𝒱 := by
  obtain ⟨n, g, C, a, -, -, c⟩ := exists_basis 𝒱 (inf_le_left (b := (rationalEndomorphisms₂ K 𝒱).comap (LinearMap.mulLeft _ A)))
    (fun g => ⟨loc_mem 𝒱 g, fun k => by simpa [matrixCoeff_apply, mul_assoc] using hA (k * g⁻¹)⟩) isClopen_cpt.2 isCompact_cpt ⟨1, one_mem_cpt⟩
  rw [c B, mul_sum]
  exact sum_mem fun i _ => by rw [mul_smul_comm]; exact (rationalEndomorphisms₂ K 𝒱).smul_mem ⟨_, hB _⟩ (a i).2.2

theorem exists_conj (hA : A ∈ rationalEndomorphisms₂ K 𝒱) (hB : B ∈ rationalEndomorphisms₂ K 𝒱) :
    ∃ (n : ℕ) (g : Fin n → GL (Fin N) K) (C : Fin n → 𝒱.End K ℂ_[p]), (∀ i, g i ∈ cpt K N ∧ C i ∈ rationalEndomorphisms₂ K 𝒱) ∧
      ∀ k k', cf 𝒱 A k * cf 𝒱 B k' = ∑ i, cf 𝒱 (C i) (k * (g i * k' * (g i)⁻¹)) := by
  obtain ⟨n, g, C, a, -, -, c⟩ := exists_basis (K := K) 𝒱 le_rfl (loc_mem 𝒱) isClopen_cpt.2 isCompact_cpt ⟨1, one_mem_cpt⟩
  refine ⟨n, g, fun i => A * C i * B * V (g i)⁻¹,
    fun i => ⟨(a i).1, mul_mem_rationalEndomorphisms 𝒱 (mul_mem_rationalEndomorphisms 𝒱 (mul_mem_rationalEndomorphisms 𝒱 hA (a i).2) hB) (loc_mem 𝒱 _)⟩, fun k k' => ?_⟩
  have key (X : 𝒱.End K ℂ_[p]) : ∑ i, C i * X * V (g i)⁻¹ = X.trace • 1 := by
    ext u v
    have e a b : ∑ i, C i u a * X a b * V (g i)⁻¹ b v = Matrix.single v b (X a b) u a := by
      rw [c (.single _ _ _), Matrix.sum_apply]
      exact sum_congr rfl fun i _ => by simp [matrixCoeff_apply, Matrix.trace_single_mul]; ring
    simp only [Matrix.sum_apply, Matrix.mul_apply, sum_mul, sum_comm (γ := Fin n), e]
    simp [Matrix.single_apply, ite_and, Matrix.one_apply, Matrix.trace, eq_comm (a := v)]
  trans (A * (∑ i, C i * (B * V k'⁻¹) * V (g i)⁻¹) * V k⁻¹).trace
  · rw [key]; simp [matrixCoeff_apply, mul_comm]
  · simp only [mul_sum, sum_mul, Matrix.trace_sum, matrixCoeff_apply, mul_assoc, ← map_mul V, mul_inv_rev, inv_inv, inv_mul_cancel_left]

theorem isCoef_indicator (hU : IsClopen U) (h : U ⊆ cpt K N) {Φ} (hΦ : IsLocallyConstant Φ) : IsCoef 𝒱 (U.indicator (coef 𝒱 Φ)) :=
  ⟨Set.support_indicator_subset.trans h, U.indicator Φ,
    ⟨((LocallyConstant.mk Φ hΦ).indicator hU).2, .of_support_subset_isCompact isCompact_cpt (Set.support_indicator_subset.trans h)⟩,
    funext fun k => by by_cases h : k ∈ U <;> simp [h, coef]⟩

variable (K) in
def coefs : Submodule ℂ_[p] (GL (Fin N) K → ℂ_[p]) where
  carrier := {f | IsCoef 𝒱 f}
  zero_mem' := ⟨by simp, 0, ⟨.const _, .zero⟩, by ext; simp [coef]⟩
  add_mem' := by
    rintro _ _ ⟨a, Φ, h, rfl⟩ ⟨b, Ψ, k, rfl⟩
    exact ⟨(support_add _ _).trans (Set.union_subset a b), Φ + Ψ, ⟨h.1.add k.1, h.2.add k.2⟩, by ext; simp [coef, add_mul]⟩
  smul_mem' := by
    rintro c _ ⟨a, Φ, h, rfl⟩
    exact ⟨(support_const_smul_subset _ _).trans a, (c • ·) ∘ Φ, ⟨h.1.comp _, h.2.comp_left (smul_zero c)⟩, by ext; simp [coef]⟩

theorem exists_interpolation {I : Type} [Finite I] {f : I → GL (Fin N) K → ℂ_[p]} (hf : ∀ i, IsCoef 𝒱 (f i)) :
    ∃ (n : ℕ) (g : Fin n → GL (Fin N) K) (e : Fin n → GL (Fin N) K → Z2 p), (∀ j, IsCoef 𝒱 fun k => inc (e j k)) ∧
      ∀ i k, f i k = ∑ j, f i (g j) * inc (e j k) := by
  classical
  let W : Submodule (F2 p) (GL (Fin N) K → ℂ_[p]) :=
    { carrier := {f | f ∈ coefs K 𝒱 ∧ ∀ k, f k ∈ F2 p}
      zero_mem' := by simp
      add_mem' a b := ⟨add_mem a.1 b.1, fun k => add_mem (a.2 k) (b.2 k)⟩
      smul_mem' c _ a := ⟨(coefs K 𝒱).smul_mem c.1 a.1, fun k => mul_mem c.2 (a.2 k)⟩ }
  obtain ⟨n, g, e, a, -, c⟩ := lagrange .id W (by rintro _ ⟨⟨-, Φ, h, rfl⟩, -⟩; exact continuous_coef 𝒱 h.1.continuous)
    (fun _ h => h.2) isCompact_cpt (f := f) fun i => by
      obtain ⟨s, Φ, h, e⟩ := hf i
      have := isCompact_iff_compactSpace.1 (isCompact_cpt (K := K) (N := N))
      have fin := (h.1.comp_continuous (continuous_subtype_val (p := (· ∈ cpt K N)))).range_finite
      have key U (hU : IsClopen U) (h : U ⊆ cpt K N) A : U.indicator (cf 𝒱 A) ∈ Submodule.span ℂ_[p] (W : Set (GL (Fin N) K → ℂ_[p])) := by
        have e A : U.indicator (cf 𝒱 A) = (LinearMap.mulLeft ℂ_[p] (U.indicator 1) ∘ₗ cf 𝒱) A := by ext; simp [Set.indicator_apply]
        rw [e, ← Submodule.mem_comap]
        refine Submodule.span_le.2 (fun B hB => Submodule.mem_comap.2 (Submodule.subset_span ?_)) (mem_span 𝒱 (W := rationalEndomorphisms₂ K 𝒱) (loc_mem 𝒱) A)
        rw [← e]
        exact ⟨isCoef_indicator 𝒱 hU h (.const B), fun k => by by_cases h : k ∈ U <;> simp [h, hB k]⟩
      rw [show f i = ∑ A ∈ fin.toFinset, (cpt K N ∩ {k | Φ k = A}).indicator (cf 𝒱 A) from funext fun k => ?_]
      · exact sum_mem fun A _ => key _ (isClopen_cpt.inter (h.1.isClopen_fiber A)) Set.inter_subset_left A
      by_cases hk : k ∈ cpt K N
      · rw [Finset.sum_apply, sum_eq_single_of_mem (Φ k) (fin.mem_toFinset.2 ⟨⟨k, hk⟩, rfl⟩) fun A _ h => by simp [h.symm]]
        simp [hk, e, coef, matrixCoeff_apply]
      · simp [hk, support_subset_iff'.1 s k hk]
  have z j := support_subset_iff'.1 (a j).2.1.1.1
  choose b hb using fun j k => exists_inc ((a j).2.1.2 k) (by_cases ((a j).2.2 k) fun h => by simp [z j k h])
  refine ⟨n, g, b, fun j => by simp only [hb]; exact (a j).2.1.1, fun i k => ?_⟩
  simp only [hb]
  exact by_cases (c _ (Submodule.subset_span ⟨i, rfl⟩) k) fun h => by simp [z _ k h, support_subset_iff'.1 (hf i).1 k h]

end ArtinSoluble.L.Vec.RationalInterpolation
