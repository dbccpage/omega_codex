import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.SplitInAllDirections

noncomputable section
namespace ProPGrothendieck.IR
open Module Submodule
variable {P K V U I : Type} [CommRing P] [IsDomain P] [TopologicalSpace P] [IsTopologicalRing P] [Field K] [Algebra P K] [IsFractionRing P K] [Group V] [TopologicalSpace V] [Group U] [TopologicalSpace U]
  [Fintype I] {j : U →* V} (cj : Continuous j) (nj : j.range.Normal) {χ : I → V →* P} {θ : U →* P} (hθ : ∀ i y, χ i (j y) = θ y) {y0 : U} (h0 : θ y0 ≠ 1) {ρ : ℕ}
include nj hθ
omit [IsDomain P] in
include cj in
theorem exists_block_basis_commutatorValues (n : χ.Injective) (d : ∀ i, FiniteDimensional K ((cocycleImageSpan (algebraMap P K) (χ i)).map (commutatorValues K j)) ∧ finrank K ((cocycleImageSpan (algebraMap P K) (χ i)).map (commutatorValues K j)) = ρ)
    (sh : ∀ c ∈ ContinuousTwistedCocycles θ, ∃ b : I → V → P, (∀ i, b i ∈ ContinuousTwistedCocycles (χ i)) ∧ ∃ a, ∀ y, c y = ∑ i, b i (j y) + a * (θ y - 1)) : ∃ b : Fin ρ × I → V → K, (∀ q, b q ∈ cocycleImageSpan (algebraMap P K) (χ q.2)) ∧
      LinearIndependent K (fun q => commutatorValues K j (b q)) ∧ (∀ i, (cocycleImageSpan (algebraMap P K) (χ i)).map (commutatorValues K j) = span K (Set.range fun a => commutatorValues K j (b (a, i)))) ∧
      (cocycleImageSpan (algebraMap P K) θ).map (commutatorValues K (.id U)) = span K (Set.range fun q => commutatorValues K j (b q)) := by
  set A := algebraMap P K
  have i0 := IsFractionRing.injective P K
  let B := fun i => have := (d i).1; finBasisOfFinrankEq K _ (d i).2
  choose b b1 b2 using fun q : Fin ρ × I => (B q.2 q.1).2
  have s : ∀ i, (cocycleImageSpan A (χ i)).map (commutatorValues K j) = span K (Set.range fun a => commutatorValues K j (b (a, i))) := fun i => by
    have := congrArg (map (Submodule.subtype _)) (B i).span_eq
    rw [map_span, map_subtype_top, ← Set.range_comp] at this
    simpa only [b2, Function.comp_def, subtype_apply] using this.symm
  have t : ∀ u v, θ (u * v * u⁻¹ * v⁻¹) = 1 := fun u v => by rw [map_mul, map_mul, map_mul, mul_comm (θ u), ← map_mul, ← map_mul, ← map_mul]; simp
  refine ⟨b, b1, Fintype.linearIndependent_iff.2 fun g z q => ?_, s, le_antisymm (map_le_iff_le_comap.2 (span_le.2 ?_)) (span_le.2 ?_)⟩
  · have m : ∀ i, ∑ a, g (a, i) • b (a, i) ∈ cocycleImageSpan A (χ i) := fun i => sum_mem fun a _ => smul_mem _ _ (b1 (a, i))
    have z' : ∑ i, commutatorValues K j (∑ a, g (a, i) • b (a, i)) = 0 := by simpa [Fintype.sum_prod_type_right] using z
    refine Fintype.linearIndependent_iff.1 (B q.2).linearIndependent (fun a => g (a, q.2)) (Subtype.ext ?_) q.1
    have : commutatorValues K j (∑ a, g (a, q.2) • b (a, q.2)) = 0 := funext fun w => Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom V K).comp (fun i => A.toMonoidHom.comp (χ i))
      fun i l e => n (MonoidHom.ext fun y => i0 (DFunLike.congr_fun e y))) (fun i => commutatorValues K j (∑ a, g (a, i) • b (a, i)) w) (funext fun y => by
        obtain ⟨u, hu⟩ := nj.conj_mem _ ⟨w.1, rfl⟩ y
        obtain ⟨v, hv⟩ := nj.conj_mem _ ⟨w.2, rfl⟩ y
        refine Eq.trans ?_ (congrFun z' (u, v))
        simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        generalize ∑ a, g (a, i) • b (a, i) = f, m i = k
        change f (j _) * _ = f (j (u * v * u⁻¹ * v⁻¹))
        rw [show j (u * v * u⁻¹ * v⁻¹) = y * j (w.1 * w.2 * w.1⁻¹ * w.2⁻¹) * y⁻¹ by simp only [map_mul, map_inv, hu, hv]; group, twisted_cocycle_conj (twisted_cocycle_of_mem_cocycleImageSpan k)]
        simp [hθ, t, mul_comm, -map_mul]) q.2
    simpa [b2] using this
  · rintro _ ⟨c, m, rfl⟩
    obtain ⟨f, f1, a, f2⟩ := sh c m
    have : commutatorValues K (.id U) (A ∘ c) = ∑ i, commutatorValues K j (A ∘ f i) := funext fun w => by
      change A (c (w.1 * w.2 * w.1⁻¹ * w.2⁻¹)) = _
      rw [f2, t, Finset.sum_apply]
      simp [-map_mul]
      rfl
    exact mem_comap.2 (this ▸ sum_mem fun i _ => span_mono (Set.range_comp_subset_range (·, i) _) ((s i).le ⟨_, subset_span ⟨_, f1 i, rfl⟩, rfl⟩))
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, comp_mem_cocycleImageSpan j cj (hθ q.2) (b1 q), rfl⟩
variable {b : Fin ρ × I → V → K} (b1 : ∀ q, b q ∈ cocycleImageSpan (algebraMap P K) (χ q.2)) (li : LinearIndependent K fun q => commutatorValues K j (b q))
  (b2 : ∀ i, (cocycleImageSpan (algebraMap P K) (χ i)).map (commutatorValues K j) = span K (Set.range fun a => commutatorValues K j (b (a, i))))
include h0 b1 li b2
omit [Fintype I] in
theorem mem_splitDirections_of_basis (cθ : Continuous θ) {v : U → P} (cv : Continuous v) (hv : ∀ x y, v (x * y) = v x + v y) (i : I) {C D} (s : Fin ρ → U → K)
    (s1 : ∀ a, s a ∈ continuousWithDenominator P K U ∧ g3p ((algebraMap P K).toMonoidHom.comp θ) ((algebraMap P K).toMonoidHom.comp θ) (algebraMap P K ∘ v) (b (a, i) ∘ j) (s a))
    (s2 : ∀ π ∈ D, ∃ σ : Matrix _ _ K, ∀ a, π (commutatorValues K j (b (a, i))) = ∑ c, σ a c • commutatorValues K j (b (c, i)) ∧ π (commutatorValues K (.id U) (s a)) - ∑ c, σ a c • commutatorValues K (.id U) (s c) ∈ C) :
    algebraMap P K ∘ v ∈ splitDirections P j ((algebraMap P K).toMonoidHom.comp θ) (cocycleImageSpan (algebraMap P K) (χ i)) C D := by
  set A := algebraMap P K
  have l := li.comp (·, i) (Prod.mk_left_injective i)
  obtain ⟨T, t⟩ := (Finsupp.linearCombination K (fun a => commutatorValues K (.id U) (s a)) ∘ₗ l.repr).exists_extend
  have t' : ∀ a, T (commutatorValues K j (b (a, i))) = commutatorValues K (.id U) (s a) := fun a => by
    refine (LinearMap.congr_fun t ⟨_, subset_span ⟨a, rfl⟩⟩).trans ?_
    rw [LinearMap.comp_apply, l.repr_eq_single a _ rfl, Finsupp.linearCombination_single, one_smul]
  have k := fun c m => (mem_span_range_iff_exists_fun K).1 ((b2 i).le ⟨c, m, rfl⟩)
  refine ⟨T, fun c m => ?_, fun π n c m => ?_⟩
  · obtain ⟨g, e⟩ := k c m
    obtain ⟨q, z⟩ := (commutatorValues_eq_zero_iff_coboundary (twisted_cocycle_of_mem_cocycleImageSpan (sub_mem m (sum_mem fun a (_ : a ∈ Finset.univ) => smul_mem _ (g a) (b1 (a, i))))) nj (y := y0)
      fun z => h0 (IsFractionRing.injective P K (by rw [map_one, ← hθ i]; exact z))).1 (by simp [e])
    refine ⟨∑ a, g a • s a + q • A ∘ (v * ⇑θ), add_mem (sum_mem fun a _ => smul_mem _ _ (s1 a).1) (smul_mem _ _ (algebraMap_comp_mem_continuousWithDenominator (cv.mul cθ))), fun x y => ?_, ?_⟩
    · have : ∑ a, g a * s a (x * y) = ∑ a, g a * s a x + A (θ x) * ∑ a, g a * s a y + A (v x) * A (θ x) * ∑ a, g a * b (a, i) (j y) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by simp [(s1 _).2 x y]; ring
      simp [eq_add_of_sub_eq z, this, hv, hθ]
      ring
    · have : commutatorValues K (.id U) (A ∘ (v * θ)) = 0 := funext fun w => by
        change A (v (_ * _ * _ * _) * _) = 0
        rw [twisted_cocycle_commutator (χ := 1) (f := v) fun x y => by simp [hv]]
        simp
      simp only [← e, t', this, map_add, map_sum, map_smul, smul_zero, add_zero]
  · obtain ⟨g, e⟩ := k c m
    obtain ⟨σ, w⟩ := s2 π n
    convert neg_mem (sum_mem fun a (_ : a ∈ Finset.univ) => smul_mem _ (g a) (w a).2) using 1
    simp [← e, t', (w _).1, smul_sub]
omit [Fintype I] in
include cj in
theorem hasInvariantCupProductPrimitives_of_basis {Γ : Type} [Group Γ] (N : Subgroup Γ) [N.Normal] (a : Γ →* MulAut V) (a' : Γ →* MulAut U) (e : ∀ g y, j (a' g y) = a g (j y)) (ca : ∀ g, Continuous (a g)) (ca' : ∀ g, Continuous (a' g))
    (b3 : (cocycleImageSpan (algebraMap P K) θ).map (commutatorValues K (.id U)) = span K (Set.range fun q => commutatorValues K j (b q))) {i l : I} (n : i ≠ l) {ψ : V →* P} (cχ : Continuous (χ i)) (cψ : Continuous ψ) (hψ : ∀ y, ψ (j y) = 1)
    (il : ψ * χ i = χ l) (aχ : ∀ i g y, χ i (a g y) = χ i y) (aψ : ∀ g y, ψ (a g y) = ψ y) [Module.Finite P (ContinuousTwistedCocycles (χ i))] [Module.Finite P (ContinuousTwistedCocycles ψ)] (σ : N → I → Matrix (Fin ρ) (Fin ρ) K)
    (σ1 : ∀ (u : N) i c, g3π K (a' u) (commutatorValues K j (b (c, i))) = ∑ d, σ u i c d • commutatorValues K j (b (d, i))) (σ2 : span K (Set.range σ) = ⊤)
    (pr : ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles (χ i), ∃ d : P, d ≠ 0 ∧ ∃ b, Continuous b ∧ g3p (ψ * χ i) (χ i) (d • v) c b)
    (sp : ∀ v ∈ ContinuousTwistedCocycles ψ, (algebraMap P K ∘ v) ∘ j ∈ splitDirections P j ((algebraMap P K).toMonoidHom.comp θ) (cocycleImageSpan (algebraMap P K) (χ i)) (span K ((fun q => commutatorValues K j (b q)) '' {q | q.2 ≠ l})) ((fun g => g3π K (a' g)) '' N))
    {M : Set (V → V)} (hM : ∀ k ∈ M, ∃ g, k = a g) : HasInvariantCupProductPrimitives (χ i) ψ M := by
  classical
  have k := fun i c m => (mem_span_range_iff_exists_fun K).1 ((b2 i).le ⟨c, m, rfl⟩)
  refine hasInvariantCupProductPrimitives_of_split N a a' cj nj e ca ca' cχ cψ (hθ i) hψ (aχ i) aψ h0 _ (fun g f m => (span_le (p := comap (g3π K (a' g)) _)).2 ?_ m) (fun s m => ?_) (fun c m z => ?_) _ rfl ?_ pr sp hM
  · rintro _ ⟨q, m, rfl⟩
    exact span_mono (by rintro _ ⟨c, rfl⟩; exact ⟨(c, q.2), m, rfl⟩) ((b2 q.2).le ⟨_, comp_mem_cocycleImageSpan (a g).toMonoidHom (ca g) (aχ _ g) (b1 q), (action_commutatorValues _ (e g) _).symm⟩)
  · have : commutatorValues K (.id U) s ∈ (cocycleImageSpan (algebraMap P K) (χ l)).map (commutatorValues K j) ⊔ span K ((fun q => commutatorValues K j (b q)) '' {q | q.2 ≠ l}) := span_le.2 (by
      rintro _ ⟨q, rfl⟩
      by_cases t : q.2 = l
      · exact mem_sup_left ⟨_, t ▸ b1 q, rfl⟩
      · exact mem_sup_right (subset_span ⟨q, t, rfl⟩)) (b3.le ⟨s, m, rfl⟩)
    obtain ⟨_, ⟨c, u, rfl⟩, w, v, t⟩ := mem_sup.1 this
    exact ⟨c, il ▸ u, by rwa [← t, add_sub_cancel_left]⟩
  · refine disjoint_def.1 (li.disjoint_span_image (s := {q | q.2 = l}) disjoint_compl_right) _ (span_mono ?_ ((b2 l).le ⟨c, il ▸ m, rfl⟩)) z
    rintro _ ⟨c, rfl⟩
    exact ⟨(c, l), rfl, rfl⟩
  · have : ∀ E ∈ span K (Set.range σ), ∃ η ∈ span K ((fun g => g3π K (a' g)) '' N), ∀ i c, η (commutatorValues K j (b (c, i))) = ∑ d, E i c d • commutatorValues K j (b (d, i)) := fun E m => by
      induction m using span_induction with
      | mem _ t => obtain ⟨u, rfl⟩ := t; exact ⟨_, subset_span ⟨u, u.2, rfl⟩, σ1 u⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add _ _ _ _ s t =>
        obtain ⟨η, s1, s2⟩ := s
        obtain ⟨η', t1, t2⟩ := t
        exact ⟨η + η', add_mem s1 t1, by simp [s2, t2, add_smul, Finset.sum_add_distrib]⟩
      | smul q _ _ s =>
        obtain ⟨η, s1, s2⟩ := s
        exact ⟨q • η, smul_mem _ _ s1, by simp [s2, mul_smul, Finset.smul_sum]⟩
    obtain ⟨η, s, t⟩ := this (Pi.single i 1) (σ2.ge trivial)
    refine ⟨η, s, fun c m => ?_, fun c m => ?_⟩
    · obtain ⟨g, w⟩ := k i c m
      simp [← w, t, Matrix.one_apply]
    · obtain ⟨g, w⟩ := k l c (il ▸ m)
      simp [← w, t, n.symm]
end ProPGrothendieck.IR
