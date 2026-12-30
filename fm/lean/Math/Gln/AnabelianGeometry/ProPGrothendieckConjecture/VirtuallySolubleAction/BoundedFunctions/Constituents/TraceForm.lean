import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.ClassCutBySections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.ImagesSpannedBySections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Function MonoidAlgebra
open scoped Classical
theorem c0_qr {C B E : Type} [Field C] [Ring B] [Algebra C B] [AddCommGroup E] [Module C E] (ρ : B →ₐ[C] End C E) {S' S : Submodule C E} (h' : ∀ b, ∀ c ∈ S', ρ b c ∈ S') (h : ∀ b, ∀ c ∈ S, ρ b c ∈ S) :
    ∃ π : B →ₐ[C] End C (S ⧸ S'.submoduleOf S), ∀ b (c : S), π b (Submodule.Quotient.mk c) = Submodule.Quotient.mk ⟨ρ b c, h b c c.2⟩ :=
  ⟨{ toFun := fun b => mapQ _ _ ((ρ b).restrict (h b)) fun c o => h' b c o
     map_one' := linearMap_qext _ (LinearMap.ext fun c => congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (map_one ρ) c)))
     map_mul' := fun a b => linearMap_qext _ (LinearMap.ext fun c => congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (map_mul ρ a b) c)))
     map_zero' := linearMap_qext _ (LinearMap.ext fun c => congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (map_zero ρ) c)))
     map_add' := fun a b => linearMap_qext _ (LinearMap.ext fun c => congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (map_add ρ a b) c)))
     commutes' := fun a => linearMap_qext _ (LinearMap.ext fun c => congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.congr_fun (ρ.commutes a) c))) }, fun _ _ => rfl⟩
theorem c0_r2 {C Λ Z : Type} [Field C] [Fintype Λ] {D : Λ → Z → C} (h : ∀ j k z w, D j z * D k w = D k z * D j w) (l m : Λ → C) : ∃ a b : C, (∀ z, ∑ j, (a * l j + b * m j) * D j z = 0) ∧ ¬ (a = 0 ∧ b = 0) := by
  by_cases o : ∀ z, ∑ j, l j * D j z = 0
  · exact ⟨1, 0, by simpa using o, by simp⟩
  obtain ⟨w, o⟩ := not_forall.1 o
  refine ⟨-∑ j, m j * D j w, _, fun z => ?_, fun e => o e.2⟩
  simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, neg_add_eq_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by linear_combination m j * l k * h j k w z
variable {p : ℕ} [Fact p.Prime] {V Γ : Type} [Group V] [TopologicalSpace V] [Monoid Γ] (n : Γ → V → V) {ψ : Pt p V} {S S' T T' : Submodule ℂ_[p] (V → ℂ_[p])}
def c0M : MonoidAlgebra ℂ_[p] Γ →ₗ[ℂ_[p]] (V → V) →₀ ℂ_[p] := Finsupp.lmapDomain _ _ n ∘ₗ (coeffLinearEquiv _).toLinearMap
def compatibleAlgebraSubmodule (S' S : Submodule ℂ_[p] (V → ℂ_[p])) : Submodule ℂ_[p] (MonoidAlgebra ℂ_[p] Γ) := (S.compatibleMaps S').comap (combinationAction ∘ₗ c0M n)
def constituentAnnihilators (ψ : Pt p V) : Set (Submodule ℂ_[p] (MonoidAlgebra ℂ_[p] Γ)) := {P | ∃ S' S, IsSimpleStep₃ (Set.range n) ψ S' S ∧ P = compatibleAlgebraSubmodule n S' S}
variable {n}
section
omit [Group V] [TopologicalSpace V] [Monoid Γ]
theorem support_subset_range_iff_exists_monoidRing {b : (V → V) →₀ ℂ_[p]} : ↑b.support ⊆ Set.range n ↔ ∃ a, c0M n a = b := by
  rw [← Set.image_univ, ← Finsupp.mem_supported ℂ_[p], ← Finsupp.lmapDomain_supported, Finsupp.supported_univ]
  exact ⟨fun ⟨a, _, e⟩ => ⟨ofCoeff a, e⟩, fun ⟨a, e⟩ => ⟨a.coeff, trivial, e⟩⟩
theorem c0_mp {b} : b ∈ compatibleAlgebraSubmodule n S' S ↔ c0M n b ∈ an (Set.range n) S' S := .trans (forall₂_congr fun c _ => by rw [← c0_ac]; rfl) (and_iff_right (support_subset_range_iff_exists_monoidRing.2 ⟨b, rfl⟩)).symm
theorem compatibleAlgebraSubmodule_eq_iff_annihilator_eq : compatibleAlgebraSubmodule n T' T = compatibleAlgebraSubmodule n S' S ↔ an (Set.range n) T' T = an (Set.range n) S' S :=
  ⟨fun e => Set.ext fun b => (em _).elim (fun m => by obtain ⟨a, rfl⟩ := support_subset_range_iff_exists_monoidRing.1 m; rw [← c0_mp, ← c0_mp, e]) fun m => iff_of_false (m ·.1) (m ·.1), fun e => Submodule.ext fun b => by rw [c0_mp, c0_mp, e]⟩
theorem monoidRingMap_single_one (g) : c0M n (single g (1 : ℂ_[p])) = .single (n g) 1 := Finsupp.mapDomain_single
end
variable (n1 : n 1 = id) (nm : ∀ g k, n (g * k) = n k ∘ n g)
include nm
theorem killsDirection_iff_vanishes_on_memOtherKernels {l : V → ℂ_[p]} {θ : V →* DualNumber ℂ_[p]} (t : ∀ y, θ y = ⟨ψ y, ψ y * l y⟩) {d : Γ → ℂ_[p]} (h : ∀ g, ∃ A, IsActionOnCohomology θ (n g) A ∧ (LinearMap.trace _ _ A).snd = d g) : (∀ g k, d (g * k) = d (k * g)) ∧
    (Kw (Set.range n) ψ S' S l ↔ ∀ a b, memOtherKernels (constituentAnnihilators n ψ) (compatibleAlgebraSubmodule n S' S) a → memOtherKernels (constituentAnnihilators n ψ) (compatibleAlgebraSubmodule n S' S) b → c0L d (a * b) = 0) := by
  have k g g' A A' (u : IsActionOnCohomology θ (n g) A) (v : IsActionOnCohomology θ (n g') A') : (LinearMap.trace _ _ (A * A')).snd = d (g * g') := let ⟨B, w, e⟩ := h (g * g'); (show B = A * A' from induced_cohomology_map_unique w (nm g g' ▸ induced_cohomology_map_comp v u)) ▸ e
  have i a : memOtherKernels (constituentAnnihilators n ψ) (compatibleAlgebraSubmodule n S' S) a ↔ ∀ T' T, IsSimpleStep₃ (Set.range n) ψ T' T → an (Set.range n) T' T ≠ an (Set.range n) S' S → c0M n a ∈ an (Set.range n) T' T :=
    ⟨fun o T' T s m => c0_mp.1 (o _ ⟨T', T, s, rfl⟩ (mt compatibleAlgebraSubmodule_eq_iff_annihilator_eq.1 m)), by rintro o _ ⟨T', T, s, rfl⟩ m; exact c0_mp.2 (o T' T s (mt compatibleAlgebraSubmodule_eq_iff_annihilator_eq.2 m))⟩
  have e0 (φ : (V → V) → (V → V) → ℂ_[p]) (o : ∀ g g', φ (n g) (n g') = d (g * g')) a b : ((c0M n a).sum fun k a => (c0M n b).sum fun k' a' => a * a' * φ k k') = c0L d (a * b) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_assoc] using LinearMap.congr_fun₂ (LinearMap.ext_on_range c0_s1 (f := (Finsupp.linearCombination ℂ_[p] fun k => Finsupp.linearCombination ℂ_[p] (φ k)).compl₁₂
      (c0M n) (c0M n)) (g := (LinearMap.mul _ _).compr₂ (c0L d)) fun g => LinearMap.ext_on_range c0_s1 fun g' => by simp [monoidRingMap_single_one, single_mul_single, linearExtension_single_eq_mul, o]) a b
  have e (A : (V → V) → _) (o : ∀ k ∈ Set.range n, IsActionOnCohomology θ k (A k)) := e0 (fun k k' => (LinearMap.trace _ _ (A k * A k')).snd) fun g g' => k g g' _ _ (o _ ⟨g, rfl⟩) (o _ ⟨g', rfl⟩)
  refine ⟨fun g g' => let ⟨A, u, _⟩ := h g; let ⟨B, v, _⟩ := h g'; by rw [← k g g' A B u v, ← k g' g B A v u, LinearMap.trace_mul_comm], fun w a b u v => ?_, fun w θ' A a b t' o u v => ?_⟩
  · have : ∀ k ∈ Set.range n, ∃ A, IsActionOnCohomology θ k A := by rintro _ ⟨g, rfl⟩; exact (h g).imp fun _ => And.left
    choose! A o using this
    exact (e A o a b).symm.trans (w θ A _ _ t o (Set.union_subset (support_subset_range_iff_exists_monoidRing.2 ⟨a, rfl⟩) (support_subset_range_iff_exists_monoidRing.2 ⟨b, rfl⟩)) fun T' T s m => ⟨(i a).1 u T' T s m, (i b).1 v T' T s m⟩)
  · obtain rfl : θ = θ' := MonoidHom.ext fun y => (t y).trans (t' y).symm
    obtain ⟨a, rfl⟩ := support_subset_range_iff_exists_monoidRing.1 (Set.subset_union_left.trans u)
    obtain ⟨b, rfl⟩ := support_subset_range_iff_exists_monoidRing.1 (Set.subset_union_right.trans u)
    exact (e A o a b).trans (w a b ((i a).2 fun T' T s m => (v T' T s m).1) ((i b).2 fun T' T s m => (v T' T s m).2))
omit nm
section
variable {ρ : MonoidAlgebra ℂ_[p] Γ →ₐ[ℂ_[p]] End ℂ_[p] (V → ℂ_[p])} (r : combinationAction ∘ₗ c0M n = ρ.toLinearMap)
include r
theorem apply_mem_of_stable_range (s : IsStableCocycleSubmodule (Set.range n) ψ S) (b c) (o : c ∈ S) : ρ b c ∈ S := (LinearMap.congr_fun r b : _ = ρ b) ▸ c0_as s (support_subset_range_iff_exists_monoidRing.2 ⟨b, rfl⟩) o
theorem c0_q (s' : IsStableCocycleSubmodule (Set.range n) ψ S') (s : IsStableCocycleSubmodule (Set.range n) ψ S) : ∃ π : _ →ₐ[ℂ_[p]] End ℂ_[p] (S ⧸ S'.submoduleOf S), (∀ b (c : S), π b (Submodule.Quotient.mk c) = Submodule.Quotient.mk ⟨ρ b c, apply_mem_of_stable_range r s b c c.2⟩) ∧ ∀ b, b ∈ compatibleAlgebraSubmodule n S' S ↔ π b = 0 :=
    (c0_qr ρ (apply_mem_of_stable_range r s') (apply_mem_of_stable_range r s)).imp fun π e => ⟨e, fun b => by
      rw [compatibleAlgebraSubmodule, r]
      exact ⟨fun o => linearMap_qext _ (LinearMap.ext fun c => (e b c).trans ((Submodule.Quotient.mk_eq_zero _).2 (o c.2))), fun o c m => (Submodule.Quotient.mk_eq_zero (S'.submoduleOf S)).1 ((e b ⟨c, m⟩).symm.trans (LinearMap.congr_fun o _))⟩⟩
variable [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)]
theorem isMatrixRingKernel_of_mem_constituentAnnihilators (r1 : ∀ g, ρ (single g 1) = LinearMap.funLeft _ _ (n g)) : ∀ P ∈ constituentAnnihilators n ψ, isMatrixRingKernel P := by
  rintro _ ⟨S', S, s, rfl⟩
  obtain ⟨π, e, k⟩ := c0_q r s.1 s.2.1
  have := finiteDimensional_of_le s.2.1.2.1
  refine ⟨_, _, _, inferInstance, Submodule.Quotient.nontrivial_iff.2 fun o => s.2.2.1.not_ge fun c m => (o.ge trivial : (⟨c, m⟩ : S) ∈ S'.submoduleOf S), π,
    (AlgHom.range_eq_top _).1 (auxiliaryStatement_holds₃ p ℂ_[p] Unit _ 1 π.range (fun _ => ⟨0, rfl⟩) (by simp) fun W w => ?_), k⟩
  have l : S' ≤ (W.comap (mkQ _)).map S.subtype := fun c m => ⟨⟨c, s.2.2.1.le m⟩, mem_comap.2 (Set.mem_of_eq_of_mem ((Submodule.Quotient.mk_eq_zero (S'.submoduleOf S)).2 m) W.zero_mem), rfl⟩
  refine l.eq_or_lt.imp (fun o => eq_bot_iff.2 ?_) fun o => eq_top_iff.2 ?_
  · rintro ⟨c⟩ m
    exact (Submodule.Quotient.mk_eq_zero (S'.submoduleOf S)).2 (o.ge ⟨c, m, rfl⟩)
  · rintro ⟨c⟩ -
    obtain ⟨d, m, u⟩ := (s.2.2.2 _ ⟨s.1.1.trans l, (map_subtype_le _ _).trans s.2.1.2.1, by
      rintro _ ⟨g, rfl⟩ _ ⟨c, m, rfl⟩
      exact ⟨⟨_, apply_mem_of_stable_range r s.2.1 (single g 1) c c.2⟩, mem_comap.2 (Set.mem_of_eq_of_mem (e (single g 1) c).symm ((w _ m).1 _ ⟨_, rfl⟩)), LinearMap.congr_fun (r1 g) c⟩⟩ o (map_subtype_le _ _)).ge c.2
    exact Subtype.ext u ▸ m
theorem exists_pow_mem_compatibleAlgebraSubmodule (h : isPointPreservingMonoid p (Set.range n)) (c : Continuous ψ) {b} (o : ∀ P ∈ constituentAnnihilators n ψ, b ∈ P) : ∃ j, b ^ j ∈ compatibleAlgebraSubmodule n (TwistedCoboundaries ψ) (ContinuousTwistedCocycles ψ) := by
  have := (exists_stable_image_minimal (β := fun _ : Unit => c0M n b) h c (fun _ => support_subset_range_iff_exists_monoidRing.2 ⟨b, rfl⟩) (stable_coboundaries_and_cocycles h c).2 le_rfl rfl).2.2 _ (stable_coboundaries_and_cocycles h c).2.1 (stable_coboundaries_and_cocycles h c).1 fun S' S _ _ s _ => c0_mp.1 (o _ ⟨S', S, s, rfl⟩)
  generalize finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = j at this
  refine ⟨j, fun d m => this ?_⟩
  rw [r]
  clear this
  induction j with
  | zero => simpa using m
  | succ j i =>
    rw [iterate_succ_apply', pow_succ']
    exact Set.mem_of_eq_of_mem ((LinearMap.congr_fun (map_mul ρ b _) d).trans (LinearMap.congr_fun₂ r b _).symm) (combinationAction_comp_mem_imageSpan (β := fun _ : Unit => c0M n b) () h.1 i)
end
include nm n1
theorem c0_pt [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] (h : isPointPreservingMonoid p (Set.range n)) (c : Continuous ψ) {t : Γ → ℂ_[p]} (ht : ∀ g, ∃ A, IsActionOnCohomology ψ (n g) A ∧ LinearMap.trace _ _ A = t g) :
    (∃ π : _ →ₐ[ℂ_[p]] End ℂ_[p] (IR.TwistedFirstCohomology ψ), ∀ b, c0L t b = LinearMap.trace _ _ (π b)) ∧ (∀ P ∈ constituentAnnihilators n ψ, isMatrixRingKernel P) ∧ ∀ b, (∀ x, c0L t (b * x) = 0) ↔ ∀ P ∈ constituentAnnihilators n ψ, b ∈ P := by
  obtain ⟨ρ, r1⟩ : ∃ ρ : MonoidAlgebra ℂ_[p] Γ →ₐ[ℂ_[p]] End ℂ_[p] (V → ℂ_[p]), ∀ g, ρ (single g 1) = LinearMap.funLeft _ _ (n g) :=
    ⟨lift _ _ Γ ⟨⟨fun g => LinearMap.funLeft _ _ (n g), congrArg (LinearMap.funLeft _ _) n1⟩, fun g k => congrArg (LinearMap.funLeft _ _) (nm g k)⟩, fun _ => lift_of ..⟩
  have r : combinationAction ∘ₗ c0M n = ρ.toLinearMap := LinearMap.ext_on_range c0_s1 fun g => by simp [r1, monoidRingMap_single_one, combinationAction]
  have gd := isMatrixRingKernel_of_mem_constituentAnnihilators (ψ := ψ) r r1
  obtain ⟨π, e, k⟩ := c0_q r (stable_coboundaries_and_cocycles h c).1 (stable_coboundaries_and_cocycles h c).2
  have tr := LinearMap.congr_fun (LinearMap.ext_on_range c0_s1 (f := c0L t) (g := LinearMap.trace _ _ ∘ₗ π.toLinearMap) fun g => by
    obtain ⟨A, u, v⟩ := ht g
    rw [linearExtension_single_eq_mul, one_mul, ← v, induced_cohomology_map_unique u (B := π (single g 1)) fun c => ⟨_, LinearMap.congr_fun (r1 g) c, e _ c⟩]
    rfl)
  refine ⟨⟨π, tr⟩, gd, fun b => ⟨fun o P m => by_contra fun z => ?_, fun o x => (tr _).trans (LinearMap.isNilpotent_trace_of_isNilpotent ?_).eq_zero⟩⟩
  · obtain ⟨W, _, _, _, _, σ, s, u⟩ := gd P m
    obtain ⟨_, x, y, v⟩ := c0_one s (mt (u b).2 z)
    obtain ⟨j, w⟩ := isNilpotent_of_trace_mul_adjoin_eq_zero (x := π (∑ i, x i * b * y i)) fun a m => by
      obtain ⟨a, rfl⟩ := Algebra.adjoin_le (S := π.range) (by rintro _ rfl; exact ⟨_, rfl⟩) m
      rw [map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => .trans ?_ ((tr _).symm.trans (o (y i * a * x i)))
      show LinearMap.trace _ _ (_ * π a) = LinearMap.trace _ _ (π _)
      rw [← map_mul π, mul_assoc, mul_assoc, map_mul π, LinearMap.trace_mul_comm, ← map_mul π, mul_assoc]
    obtain ⟨S', S, s, rfl⟩ := m
    rw [← map_pow, ← k] at w
    simpa [v] using (u ((∑ i, x i * b * y i) ^ j)).1 fun c m => s.1.1 (w (s.2.1.2.1 m))
  · exact (exists_pow_mem_compatibleAlgebraSubmodule r h c fun P m => (c0_tw (gd P m) (o P m) x).2).imp fun j m => (map_pow π _ j).symm.trans ((k _).1 m)
end ProPGrothendieck.VirtuallySolubleAction
