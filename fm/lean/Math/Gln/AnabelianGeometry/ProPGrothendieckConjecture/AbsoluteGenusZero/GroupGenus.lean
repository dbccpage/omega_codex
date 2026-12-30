import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CompleteCurveSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Cofinality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CompleteCurveCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.ConstantsTransport

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField
variable {p : ℕ} [Fact p.Prime]
theorem bijOn_continuous_additive_comp_generators {G E R : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [NormedField R] [IsUltrametricDist R] [NormedAlgebra ℚ_[p] R]
    {n : ℕ} {α β : Fin n → E} {c : Fin 0 → E} (h : Pre p α β c) (hP : ProP p E) {π : G →* E} (hc : Continuous π) (hs : Function.Surjective π) {S : Set G} (hS : ∀ γ, γ ∈ S ↔ π γ = 1)
    {x : Fin n ⊕ Fin n → G} (hx : ∀ j, π (x j) = Sum.elim α β j) : Set.BijOn (· ∘ x) {l : G → R | Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ ∀ x ∈ S, l x = 0} Set.univ := by
  classical
  refine ⟨fun _ _ => trivial, fun l ⟨a, b, d⟩ m ⟨a', b', d'⟩ e => ?_, fun v _ => ?_⟩
  · obtain ⟨q, q1, q2⟩ := as_lift π (.mk' (fun y => Multiplicative.ofAdd (l y - m y)) fun y z => by rw [← ofAdd_add, b, b']; congr 1; ring) hc hs (continuous_ofAdd.comp (a.sub a'))
      fun γ o => by simp [d γ ((hS γ).2 o), d' γ ((hS γ).2 o)]
    refine funext fun y => sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e0 => ?_))
    let B := IsUltrametricDist.ball_openAddSubgroup R e0
    let N := (AddSubgroup.toSubgroup B.toAddSubgroup).comap q
    have o : IsOpen (N : Set E) := B.isOpen.preimage q1
    obtain ⟨i, hi⟩ := hP N o inferInstance
    have : Finite (E ⧸ N) := Nat.finite_of_card_ne_zero (hi.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
    have g : ∀ j, QuotientGroup.mk' N (Sum.elim α β j) = 1 := fun j => (QuotientGroup.eq_one_iff _).2 (by
      show q _ ∈ Metric.ball (0 : R) ε
      rw [← hx, q2]
      show l (x j) - m (x j) ∈ Metric.ball (0 : R) ε
      rw [show l (x j) = m (x j) from congrFun e j, sub_self]
      exact Metric.mem_ball_self e0)
    have := QuotientGroup.discreteTopology o
    have u := (h.2 _ (.of_card hi) 1 1 1 (by rw [ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators]; simp)).unique ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, fun j => g (.inl j), fun j => g (.inr j), fun j => j.elim0⟩
      (y₂ := 1) ⟨IsLocallyConstant.const _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    have w : q (π y) ∈ Metric.ball (0 : R) ε := (QuotientGroup.eq_one_iff (N := N) _).1 (DFunLike.congr_fun u (π y))
    rw [q2] at w
    exact (mem_ball_zero_iff.1 w).le.trans (zero_add _).ge
  · choose l hl hv using fun i => exists_isHom_of_isAbelianPPowerBasis p (V := ⊤) (e := fun j => ⟨Sum.elim α β j, trivial⟩) (fun i w => by
      obtain ⟨t, ⟨a, b, c, -⟩, u⟩ := h.2 _ (isPGroup_multiplicative_zmod_pow₃ p i) (fun j => .ofAdd (w (.inl j))) (fun j => .ofAdd (w (.inr j))) Fin.elim0 (by rw [ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators]; simp)
      refine ⟨t.comp (⊤ : Subgroup E).subtype, ⟨a.comp_continuous continuous_subtype_val, fun j => j.casesOn b c⟩, fun s o => ?_⟩
      rw [← u (s.comp ((MonoidHom.id E).codRestrict ⊤ fun _ => trivial)) ⟨o.1.comp_continuous (continuous_id.subtype_mk _), fun j => o.2 (.inl j), fun j => o.2 (.inr j), fun j => j.elim0⟩]
      rfl) (Pi.single i 1)
    have z : ∀ i, l i 1 = 0 := fun i => by simpa using (hl i).2 1 trivial 1 trivial
    refine ⟨fun y => ∑ i, (l i (π y) : ℚ_[p]) • v i, ⟨continuous_finsetSum _ fun i _ => (continuous_subtype_val.comp ((continuousOn_univ.1 (hl i).1).comp hc)).smul continuous_const,
      fun y y' => ?_, fun y o => by simp [(hS y).1 o, z]⟩, funext fun j => ?_⟩
    · simp [(hl _).2 _ trivial _ trivial, add_smul, Finset.sum_add_distrib]
    · have : ∀ i, l i (π (x j)) = (Pi.single i 1 : _ → ℤ_[p]) j := fun i => hx j ▸ hv i j
      exact (Finset.sum_eq_single j (fun i _ n => by simp [this, Pi.single_eq_of_ne n.symm]) (by simp)).trans (by simp [this])
theorem h1_mem {G : Type} [Group G] [TopologicalSpace G] {S : Set G} {l : G → ℚ_[p]} : l ∈ H1 p S ↔ Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ ∀ x ∈ S, l x = 0 :=
  ⟨fun h => Submodule.span_induction (fun _ h => h) ⟨continuous_const, by simp, by simp⟩ (fun _ _ _ _ a b => ⟨a.1.add b.1, fun x y => by simp [a.2.1, b.2.1, add_add_add_comm], fun x o => by simp [a.2.2 x o, b.2.2 x o]⟩)
    (fun c _ _ a => ⟨a.1.const_smul c, fun x y => by simp [a.2.1, mul_add], fun x o => by simp [a.2.2 x o]⟩) h, fun h => Submodule.subset_span h⟩
theorem hc_mem {G : Type} [Group G] [TopologicalSpace G] {S : Set G} {l : G → ℂ_[p]} : l ∈ Submodule.span ℂ_[p] (PadicComplexHoms p S) ↔ l ∈ PadicComplexHoms p S :=
  ⟨fun h => Submodule.span_induction (fun _ h => h) ⟨continuous_const, by simp, by simp⟩ (fun _ _ _ _ a b => ⟨a.1.add b.1, fun x y => by simp [a.2.1, b.2.1, add_add_add_comm], fun x o => by simp [a.2.2 x o, b.2.2 x o]⟩)
    (fun c _ _ a => ⟨a.1.const_smul c, fun x y => by simp [a.2.1, mul_add], fun x o => by simp [a.2.2 x o]⟩) h, fun h => Submodule.subset_span h⟩
theorem gn_of_gn_algebraicClosure {K Ω : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] (L : IntermediateField K Ω) {g : ℕ}
    (gn : IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) g) : IsFunctionFieldOfGenus K L g := by
  have s := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := algebraicClosure K Ω)
  have m : CurvesBelowTowersStatements.GeometricFunctionField L ≤ L.toSubfield.toIntermediateField fun c => by
    obtain ⟨c, rfl⟩ := s.2 c
    exact L.algebraMap_mem c := adjoin_le_iff.2 fun _ h => h
  have b : Function.Bijective (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L) := ⟨(CurvesBelowTowersStatements.geometricFunctionFieldInclusion L).injective, fun z => ⟨⟨z.1, m z.2⟩, Subtype.ext rfl⟩⟩
  exact TowerLevels₃.genus_transport_constants (RingEquiv.ofBijective _ s).symm (RingEquiv.ofBijective _ b).symm (TowerLevels₃.symm_algebraMap_of_semilinear_equiv _ _ fun _ => Subtype.ext rfl) gn
theorem completeCurveMapsFreeValues_holds : CompleteCurveMapsFreeValues := by
  intro p _ K Ω _ _ _ _ _ _ L ⟨ι⟩ hC
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have := hC.2.2.2.1
  have := compactSpace_Ge L
  have ι' : Nonempty (algebraicClosure K Ω →+* PadicAlgCl p) := ⟨ι.comp (RingEquiv.ofBijective _ (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := algebraicClosure K Ω))).symm.toRingHom⟩
  obtain ⟨⟨g, gn⟩, ha, -, -, ψ, S, -, c1, -, s1, s2⟩ := geometricGroup_comparison p K Ω L ∅ hC
  obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun V o => (s1 V).1 o
  have g2 := gn_of_gn_algebraicClosure L gn
  obtain ⟨_, _, _, rfl⟩ := gn
  have := cof_cl _ Ω ha
  obtain ⟨-, ⟨E, _, _, _, _, _, _, π, hπ⟩, hP⟩ := curveGroupExists_holds p (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) Ω ∅
  obtain ⟨α, β, c, w⟩ := pk p _ _ Ω E _ ∅ ι' hπ
  obtain ⟨ρ, r1, s, k⟩ : ∃ ρ : Ge L →* E, Continuous ρ ∧ Function.Surjective ρ ∧ ∀ γ, γ ∈ (MaxProPUnramifiedKernel L ∅ p : Set (Ge L)) ↔ ρ γ = 1 :=
    ⟨π.comp ψ.symm.toMonoidHom, hπ.1.comp c1, hπ.2.1.comp ψ.symm.surjective, fun γ => by
      obtain ⟨γ, rfl⟩ := ψ.surjective γ
      exact (s2 γ).trans ((hπ.2.2 γ).symm.trans (Eq.congr_left (congrArg π (ψ.symm_apply_apply γ).symm)))⟩
  choose x hx using fun j => s (Sum.elim α β j)
  have q := bijOn_continuous_additive_comp_generators (R := ℚ_[p]) (c := c) w (hP E π hπ).1 r1 s k hx
  have q' := bijOn_continuous_additive_comp_generators (R := ℂ_[p]) (c := c) w (hP E π hπ).1 r1 s k hx
  refine ⟨_, x, g2, ⟨fun l m e => Subtype.ext (q.injOn (h1_mem.1 l.2) (h1_mem.1 m.2) e), fun v => ?_⟩, q'⟩
  obtain ⟨l, a, e⟩ := q.surjOn (Set.mem_univ v)
  exact ⟨⟨l, h1_mem.2 a⟩, e⟩
end ProPGrothendieck.AbsoluteGenusZero
