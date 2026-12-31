import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Function Module IntermediateField ProPGrothendieck.AbsoluteGenusZero Filter Topology Cardinal Submodule
theorem cardinalMk_padicComplex_eq_continuum (p : ℕ) [Fact p.Prime] : #ℂ_[p] = 𝔠 := by
  have u : #ℚ_[p] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))
  have v := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans (max_le u aleph0_le_continuum)
  refine ((mk_le_of_surjective (f := fun s : ℕ → PadicAlgCl p => limUnder atTop fun n => (s n : ℂ_[p])) fun z => ?_).trans (by simpa using power_le_power_right (c := ℵ₀) v)).antisymm (continuum_le_cardinal_of_nontriviallyNormedField _)
  obtain ⟨s, a, b⟩ := mem_closure_iff_seq_limit.1 (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p) z)
  choose t e using a
  exact ⟨t, (b.congr fun n => (e n).symm).limUnder_eq⟩
section
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] {S S' Γ : Set G} (μ : ℂ_[p] ≃+* ℂ_[l])
theorem hasTopPowerWeightCofinally_of_mem_span (v : span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p S)) : v.1 ∈ AbsoluteGenusZero.PadicComplexHoms p S := span_induction (fun _ => id) ⟨continuous_zero, by simp, by simp⟩ (fun _ _ _ _ a b => ⟨a.1.add b.1, by simp [a.2.1, b.2.1, add_add_add_comm], fun x o => by simp [a.2.2 x o, b.2.2 x o]⟩)
  (fun c _ _ a => ⟨a.1.const_smul c, by simp [a.2.1, mul_add], fun x o => by simp [a.2.2 x o]⟩) v.2
theorem span_hasTopPowerWeightCofinally_ext_dense (d : Dense Γ) {v w : span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p S)} (h : ∀ u ∈ Γ, v.1 u = w.1 u) : v = w := Subtype.ext ((hasTopPowerWeightCofinally_of_mem_span v).1.ext_on d (hasTopPowerWeightCofinally_of_mem_span w).1 h)
theorem span_hasTopPowerWeightCofinally_conj (v : span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p S)) (o x : G) : v.1 (o * x * o⁻¹) = v.1 x := add_right_cancel (b := v.1 o) (by rw [← (hasTopPowerWeightCofinally_of_mem_span v).2.1, inv_mul_cancel_right, (hasTopPowerWeightCofinally_of_mem_span v).2.1, add_comm])
variable {A B A' B' : Type} [AddCommGroup A] [Module ℂ_[p] A] [AddCommGroup B] [Module ℂ_[p] B] [AddCommGroup A'] [Module ℂ_[l] A'] [AddCommGroup B'] [Module ℂ_[l] B']
def IsSemilinearAlong₂ (Φ : A ≃+ A') : Prop := ∀ (c : ℂ_[p]) a, Φ (c • a) = μ c • Φ a
theorem exists_semilinear_equiv_span_between_primes (d : Dense Γ) (h : ∀ v ∈ AbsoluteGenusZero.PadicComplexHoms p S, ∃ w ∈ AbsoluteGenusZero.PadicComplexHoms l S', ∀ u ∈ Γ, w u = μ (v u)) (h' : ∀ v ∈ AbsoluteGenusZero.PadicComplexHoms l S', ∃ w ∈ AbsoluteGenusZero.PadicComplexHoms p S, ∀ u ∈ Γ, w u = μ.symm (v u)) :
    ∃ Φ : span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p S) ≃+ span ℂ_[l] (AbsoluteGenusZero.PadicComplexHoms l S'), IsSemilinearAlong₂ μ Φ ∧ ∀ v, ∀ u ∈ Γ, (Φ v).1 u = μ (v.1 u) := by
  choose f f1 f2 using fun v => h _ (hasTopPowerWeightCofinally_of_mem_span v)
  choose g g1 g2 using fun v => h' _ (hasTopPowerWeightCofinally_of_mem_span v)
  exact ⟨⟨⟨fun v => ⟨_, subset_span (f1 v)⟩, fun v => ⟨_, subset_span (g1 v)⟩, fun v => span_hasTopPowerWeightCofinally_ext_dense d fun u o => by simp [g2 _ u o, f2 _ u o], fun v => span_hasTopPowerWeightCofinally_ext_dense d fun u o => by simp [g2 _ u o, f2 _ u o]⟩,
    fun v w => span_hasTopPowerWeightCofinally_ext_dense d fun u o => by simp [f2 _ u o]⟩, fun c v => span_hasTopPowerWeightCofinally_ext_dense d fun u o => by simp [f2 _ u o], f2⟩
variable {μ}
theorem exists_linearMap_conj_of_Sl {Φ : A ≃+ A'} {Ψ : B ≃+ B'} (a : IsSemilinearAlong₂ μ Φ) (b : IsSemilinearAlong₂ μ Ψ) (f : A →ₗ[ℂ_[p]] B) : ∃ f' : A' →ₗ[ℂ_[l]] B', ∀ x, f' (Φ x) = Ψ (f x) :=
  ⟨⟨⟨fun x => Ψ (f (Φ.symm x)), by simp⟩, μ.surjective.forall.2 fun c => Φ.surjective.forall.2 fun x => by simp [← a c, b c]⟩, by simp⟩
end
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {ι : k →+* ℂ} {C C' : IntermediateField k F}
variable (ι C) in
def GeometricLoops : Set (Ge C) := {u | ∃ P, PathJoinedEmbeddings ι P (P ∘ u.1)}
theorem pathJoinedEmbeddings_comp {b : RingAut F} {g : k →+* k} (h : ∀ c, b (algebraMap _ _ c) = algebraMap _ _ (g c)) {P Q} (j : PathJoinedEmbeddings ι P Q) : PathJoinedEmbeddings (ι.comp g) (P ∘ b) (Q ∘ b) :=
  (j.map (f := (· ∘ b)) (by fun_prop)).mono (by rintro _ ⟨_, ⟨φ, rfl, rfl⟩, rfl⟩; exact ⟨φ.comp b.toRingHom, rfl, RingHom.ext fun c => congrArg φ (h c)⟩)
theorem mem_loops_comp_of_intertwining {b : RingAut F} {g : k →+* k} (h : ∀ c, b (algebraMap _ _ c) = algebraMap _ _ (g c)) {u : Ge C} {u' : Ge C'} (e : ∀ z, u.1 (b z) = b (u'.1 z)) : u ∈ GeometricLoops ι C → u' ∈ GeometricLoops (ι.comp g) C' :=
  fun ⟨P, j⟩ => ⟨_, (funext fun z => congrArg P (e z) : (P ∘ u.1) ∘ b = (P ∘ b) ∘ u'.1) ▸ pathJoinedEmbeddings_comp h j⟩
theorem continuous_galois_of_intertwining {X : Type} [TopologicalSpace X] (cv : Cv C ∅) {u : X → Ge C} {u' : X → Ge C'} (c : Continuous u) (b : RingAut F) (e : ∀ x z, (u' x).1 (b z) = b ((u x).1 z)) : Continuous u' :=
  have := cv.2.2.2.1; continuous_induced_rng.2 (CurveTowers.e1_cont _ fun x => b.surjective.forall.2 fun z => (((CurveTowers.e1_gal z).comp_continuous (continuous_subtype_val.comp c)).eventually_eq x).mono fun y o => (e ..).trans ((congrArg b o).trans (e ..).symm))
variable [IsAlgClosed k] [IsAlgClosed F]
theorem dense_loops_of_complexCurvesConnected [Countable k] (dn : ComplexCurvesConnected) (cv : Cv C ∅) : Dense (GeometricLoops ι C) := fun u => mem_closure_iff_nhds.2 fun s o => by
  obtain ⟨⟨P, j⟩, h⟩ := dn k F ι C cv
  obtain ⟨t, a, b⟩ := (mem_nhds_induced ..).1 ((continuous_const_mul u).tendsto' 1 u (mul_one u) o)
  obtain ⟨E, _, d⟩ := (krullTopology_mem_nhds_one_iff C F t).1 a
  obtain ⟨w, m, q⟩ := h _ P ⟨E.fixingSubgroup.comap (Ge C).subtype, E.fixingSubgroup_isOpen.preimage continuous_subtype_val⟩ (pathJoinedEmbeddings_comp (b := u.1.toRingEquiv) (g := .id k) (u.1.restrictScalars k).commutes j) j
  exact ⟨u * w, b (d m), P, q⟩
theorem correspondence_realization_unique [CharZero k] {r l : ℕ} [Fact l.Prime] {C : Fin r → IntermediateField k F} (cv : ∀ i, Cv (C i) ∅) {x : G.PrimeFreeCorrespondence C →₀ ℚ} {ε ε' : End ℂ_[l] (CurveHomProduct l C)} : G.RealizesCorrespondenceSum x ε → G.RealizesCorrespondenceSum x ε' → ε = ε' := by
  rintro ⟨B, rfl, h⟩ ⟨B', rfl, h'⟩
  refine Finsupp.sum_congr fun c o => congrArg _ (LinearMap.ext fun v => funext fun i => (eq_or_ne i c.j).elim (· ▸ Subtype.ext (funext fun u => ?_)) fun n => ((h c o v).1 i n).trans ((h' c o v).1 i n).symm)
  have := (cv c.j).2.2.2.1
  have := compactSpace_Ge (C c.j)
  have := c.N.toSubgroup.quotient_finite_of_isOpen c.N.isOpen
  have pw : ∀ (w : CurveHomProduct l C) (n : ℕ), (w c.j).1 (u ^ n) = n * (w c.j).1 u := fun w n => n.rec (by simpa using (hasTopPowerWeightCofinally_of_mem_span _).2.2 _ (one_mem _)) fun n e => by rw [pow_succ, (hasTopPowerWeightCofinally_of_mem_span _).2.1, e]; simp [add_mul]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 c.N.toSubgroup.index_ne_zero_of_finite) ((pw ..).symm.trans ((((h c o v).2 ⟨_, c.N.toSubgroup.pow_index_mem u⟩).trans ((h' c o v).2 _).symm).trans (pw ..)))
end
theorem exists_transfer_eq_on_subgroup_between_primes (xt : ClassesExtendFromDenseGroup) {P : Type} [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P] {g n} {a b : Fin g → P} {x : Fin n → P} (pa : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b x) : ∃ D : Subgroup P, Dense (D : Set P) ∧ ∀ (O : OpenSubgroup P) (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (μ : ℂ_[p] ≃+* ℂ_[l]), ∀ v ∈ AbsoluteGenusZero.PadicComplexHoms p (∅ : Set O), ∃ w ∈ AbsoluteGenusZero.PadicComplexHoms l (∅ : Set O), ∀ u ∈ Subtype.val ⁻¹' (D : Set P), w u = μ (v u) := by
  let s := Sum.elim (Sum.elim a b) x
  have m : ∀ i, s i ∈ Subgroup.closure (Set.range s) := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  have d := T1.sq_dn pa _ (Subgroup.isClosed_topologicalClosure _) (fun i => subset_closure (m (.inl (.inl i)))) (fun i => subset_closure (m (.inl (.inr i)))) fun i => subset_closure (m (.inr i))
  refine ⟨_, d, fun O p l _ _ μ v h => ?_⟩
  have e : ∀ y : O, Subtype.val.extend (μ ∘ v) 0 y.1 = μ (v y) := Subtype.val_injective.extend_apply _ _
  refine (xt P _ O l (Subtype.val.extend (μ ∘ v) 0) ((Subgroup.fg_iff _).2 ⟨_, rfl, Set.finite_range s⟩) d (fun Q _ _ φ => ?_) fun y a z b => (e (⟨y, a.2⟩ * ⟨z, b.2⟩)).trans (by rw [h.2.1, map_add, ← e, ← e])).imp fun w => .imp_right fun k u o => (k u o).trans (e u)
  obtain ⟨t, ⟨t0, t1, t2, t3⟩, -⟩ := pa.2 Q _ _ _ ((T1.sq_rel φ (fun i => ⟨_, m (.inl (.inl i))⟩) (fun i => ⟨_, m (.inl (.inr i))⟩) fun i => ⟨_, m (.inr i)⟩).trans ((congrArg φ (Subtype.ext ((T1.sq_rel (Subgroup.subtype _) ..).symm.trans pa.1))).trans (map_one φ)))
  exact ⟨t, t0, DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense (f := t.comp (Subgroup.subtype _)) Subgroup.closure_closure_coe_preimage (by rintro ⟨_, _⟩ ⟨(i | i) | i, rfl⟩; exacts [t1 i, t2 i, t3 i]))⟩
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
