import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.InertiaElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.FiniteBranchPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FiniteStabilizer.FaithfulAction

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Classical
theorem exists_cyclic_generator_of_fixes_place {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k} (P : M.FunctionFieldPlace) {G : Type} [Group G] (ψ : G →* RingAut M.F)
    (o : ∀ g, LiesOverFixingCoordinate (RingEquiv.refl k) (ψ g)) (m : ∀ g, MapsPlace (ψ g) P P) : ∃ y, ∀ g, ∃ n : ℤ, ψ (y ^ n) = ψ g := by
  let F := IntermediateField.fixedField (⊤ : Subgroup (M.F ≃ₐ[RatFunc k] M.F))
  have : IsGalois F M.F := IsGalois.of_fixed_field M.F (⊤ : Subgroup (M.F ≃ₐ[RatFunc k] M.F))
  let φ : G →* (M.F ≃ₐ[F] M.F) := MonoidHom.mk' (fun g => AlgEquiv.ofRingEquiv (f := ψ g) fun z =>
    (IntermediateField.mem_fixedField_iff _ _).1 z.2 (AlgEquiv.ofRingEquiv (f := ψ g) (map_algebraMap_of_isSemilinearCoordEquiv_refl ⟨(o g).1, (o g).2⟩)) trivial) fun a b => by
      ext z; exact congrArg (· z) (map_mul ψ a b)
  have : IsScalarTower k F M.F := ⟨fun a b c => smul_mul_assoc a (b : M.F) c⟩
  obtain ⟨u, hu⟩ := exists_isUnif_thm P
  have hD : ∀ a : φ.range, stabilisesPlace P a.1 := by
    rintro ⟨_, g, rfl⟩ z
    exact (m g z).symm
  choose c c0 hc using fun a : φ.range => exists_hasValueAt_uniformizer_ratio (hD a) hu
  let f : φ.range →* kˣ := MonoidHom.mk' (fun a => Units.mk0 (c a) (c0 a)) fun a b => Units.ext (by
    simpa [mul_comm] using hasValueAt_unique (hc (a * b)) (hasValueAt_ratio_mul (hD a) hu.1 (hc a) (hc b)))
  have hf : Function.Injective f := (injective_iff_map_eq_one f).2 fun a e => Subtype.ext (eq_one_of_hasValueAt_ratio_one hu _ (hD a) (by
    have : c a = 1 := congrArg Units.val e
    exact this ▸ hc a))
  have := isCyclic_of_injective_ringHom ((Units.coeHom k).comp f) (Units.val_injective.comp hf)
  obtain ⟨⟨_, y, rfl⟩, hy⟩ := IsCyclic.exists_generator (α := φ.range)
  refine ⟨y, fun g => ?_⟩
  obtain ⟨n, hn⟩ := hy ⟨φ g, g, rfl⟩
  have e : φ (y ^ n) = φ g := by rw [map_zpow]; simpa using congrArg Subtype.val hn
  exact ⟨n, RingEquiv.ext fun z => congrArg (· z) e⟩
theorem procyclic_of_isClosed_of_cyclic_images {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (S : Subgroup Q) (hS : IsClosed (S : Set Q))
    (h : ∀ N : OpenNormalSubgroup Q, ∃ y ∈ S, ∀ s ∈ S, ∃ n : ℤ, s⁻¹ * y ^ n ∈ N) : ∃ y ∈ S, ∀ s ∈ S, s ∈ Cyc y := by
  have : Nonempty (OpenNormalSubgroup Q) := ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩⟩
  have cl : ∀ N : OpenNormalSubgroup Q, IsClosed {y | y ∈ S ∧ ∀ s ∈ S, ∃ n : ℤ, s⁻¹ * y ^ n ∈ N} := fun N => by
    have : DiscreteTopology (Q ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen'
    have := (isClosed_discrete {a : Q ⧸ N.toSubgroup | ∀ s ∈ S, ∃ n : ℤ, (s : Q ⧸ N.toSubgroup) = a ^ n}).preimage QuotientGroup.continuous_mk
    refine hS.inter (s₂ := {y | ∀ s ∈ S, ∃ n : ℤ, s⁻¹ * y ^ n ∈ N}) (by
      convert this using 1
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← QuotientGroup.mk_zpow, QuotientGroup.eq]
      rfl)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun N : OpenNormalSubgroup Q => {y | y ∈ S ∧ ∀ s ∈ S, ∃ n : ℤ, s⁻¹ * y ^ n ∈ N}) (fun N N' => ⟨N ⊓ N',
    fun y a => ⟨a.1, fun s hs => (a.2 s hs).imp fun _ b => b.1⟩, fun y a => ⟨a.1, fun s hs => (a.2 s hs).imp fun _ b => b.2⟩⟩) h (fun N => (cl N).isCompact) cl
  rw [Set.mem_iInter] at hy
  refine ⟨y, (hy (Classical.arbitrary _)).1, fun s hs => mem_closure_iff.2 fun U hU hsU => ?_⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hU.preimage (continuous_const_mul s)) (by simpa using hsU)
  obtain ⟨n, hn⟩ := (hy N).2 s hs
  exact ⟨y ^ n, by simpa using hN hn, n, rfl⟩
theorem exists_ringAut_restrict_of_range_stable₂ {A L : Type} [Field A] [Field L] (i : A →+* L) (τ : RingAut L) (h : ∀ z, τ z ∈ i.range ↔ z ∈ i.range) : ∃ θ : RingAut A, ∀ f, i (θ f) = τ (i f) := by
  choose g hg using fun f => (h (i f)).2 ⟨f, rfl⟩
  have hj := i.injective
  let γ : A →+* A := { toFun := g, map_one' := hj (by simp [hg]), map_zero' := hj (by simp [hg]), map_mul' := fun a b => hj (by simp [hg]), map_add' := fun a b => hj (by simp [hg]) }
  refine ⟨RingEquiv.ofBijective γ ⟨γ.injective, fun a => ?_⟩, hg⟩
  obtain ⟨f, hf⟩ := (h (τ.symm (i a))).1 ⟨a, by simp⟩
  exact ⟨f, hj ((hg f).trans (by rw [hf]; simp))⟩
section
variable {K k L : Type} [Field K] [Field k] [Field L] [Algebra K L] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {M : CoordinatisedFunctionField K} {Φ : Fa O π M T.c T.ρ} {R W : ValuationSubring L}
omit [Algebra K L] in
theorem md_self_of_kp {i : M.F → L} {δ : Φ.GaussFamilyDirection} (a : LiesOverDirection Φ i R W δ) {θ : RingAut M.F} {τ : L → L} (e : ∀ f, i (θ f) = τ (i f)) (hR : PreservesValuationSubring₃ τ R) (hW : PreservesValuationSubring₃ τ W) : MapsDirection θ δ δ := by
  have m : ∀ f, θ f ∈ Φ.R δ.1 ↔ f ∈ Φ.R δ.1 := fun f => by rw [← (a _).1, ← (a _).1, e, hR]
  refine ⟨⟨rfl, m⟩, fun f hf => ?_⟩
  have := (a (θ f)).2
  rw [e, hW, (a f).2, m] at this
  simpa [hf] using this.symm
variable [CharZero k] [IsAlgClosed k]
theorem direction_eq_some_iff_inv_not_mem (hπ : IsResidueMap₂ O π) {i : M.F →ₐ[K] L} {δ : Φ.GaussFamilyDirection} (h : LiesOverDirection Φ i R W δ) (ξ : k) : CoordinatisedFunctionField.xp δ.2 = some ξ ↔
    ∃ a ∈ O, π a = ξ ∧ ((i M.x - algebraMap K L (T.c (Φ.i δ.1))) / algebraMap K L (T.ρ (Φ.i δ.1)) - algebraMap K L a)⁻¹ ∉ W := by
  have key : ∀ a ∈ O, CoordinatisedFunctionField.xp δ.2 = some (π a) ↔ ((i M.x - algebraMap K L (T.c (Φ.i δ.1))) / algebraMap K L (T.ρ (Φ.i δ.1)) - algebraMap K L a)⁻¹ ∉ W := fun a ha => by
    have v := (Φ.ga δ.1).2 a ha
    have v0 := (Φ.ga δ.1).2 0 O.zero_mem
    rw [map_zero, sub_zero] at v0
    have m := ((Φ.R δ.1).valuation_le_one_iff _).1 v.le
    have d := (Φ.rs δ.1).div (Φ.R δ.1).one_mem m (((Φ.rs δ.1).ne_zero_iff m).2 v)
    rw [one_div, (Φ.rs δ.1).one, one_div, (Φ.rs δ.1).sub (((Φ.R δ.1).valuation_le_one_iff _).1 v0.le) (((Φ.ga δ.1).1 a).2 ha), Φ.tx, Φ.cs _ a ha] at d
    rw [xp_eq_some_iff_mem_and_ev_eq, ← valuation_sub_const_lt_one_iff_ev, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← i.commutes, ← i.commutes, ← i.commutes, ← map_sub, ← map_div₀, ← map_sub, ← map_inv₀, (h _).2, d.2]
    simp only [d.1, true_and, x_sub_const_ne_zero, false_or]
  refine ⟨fun e => ?_, fun ⟨a, ha, e, b⟩ => e ▸ (key a ha).2 b⟩
  obtain ⟨a, ha, rfl⟩ := hπ.sur ξ
  exact ⟨a, ha, rfl, (key a ha).1 e⟩
theorem finite_directions_over_point (Φ : Fa O π M T.c T.ρ) (ξ : Option k) : {δ : Φ.GaussFamilyDirection | CoordinatisedFunctionField.xp δ.2 = ξ}.Finite :=
  (Set.finite_iUnion fun v => (finite_places_over_point (M := Φ.F v) ξ).image (Sigma.mk v)).subset fun δ h => Set.mem_iUnion.2 ⟨δ.1, δ.2, h, rfl⟩
end
theorem exists_fixed_place_of_fixed_direction_off_annuli (g : SurfaceActionWeightCriterion.G0) {K k : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field k] [CharZero k] [IsAlgClosed k] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {B : Finset K} {M : CoordinatisedFunctionField K}
    {Φ : Fa O π M T.c T.ρ} (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : M.IsEtaleOutside B) {θ : RingAut M.F} (o : LiesOverFixingCoordinate (RingEquiv.refl K) θ) {δ : Φ.GaussFamilyDirection} (d : MapsDirection θ δ δ) (h : ¬ IsAnnulusDirection π T (Φ.dw δ)) : ∃ P, MapsPlace θ P P := by
  obtain ⟨-, -, -, -, reg, chr, cnt, -⟩ := g
  obtain ⟨x, hx⟩ := ((reg K k O π hπ T B hT).2 _).2.1 h
  obtain ⟨c1, -, c3⟩ := chr K k O π hπ T B M Φ hT hE
  obtain ⟨n1, n2, -⟩ := cnt K k O π hπ T B M Φ hT hE
  have s : NodalCurveReduction.PreservesTreeAndInducesResidue O π T (RingEquiv.refl K) (RingEquiv.refl k) := sg_refl_of_ine_of_fx hπ hT (σ := RingEquiv.refl K) (fun f _ => by simp) fun j => ⟨rfl, rfl⟩
  obtain ⟨P, rfl, hP⟩ : ∃ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ := by
    by_contra hn
    have e := (c3 δ).2 x hx.2.1
    have e1 : ∀ ε : Φ.GaussFamilyDirection, (Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ) ↔ ε = δ := fun ε => ⟨fun a => n1 _ _ a.1 a.2, by rintro rfl; exact ⟨rfl, rfl, fun _ _ => rfl⟩⟩
    have e2 : ∀ P : M.FunctionFieldPlace, (CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ) ↔ False := fun P => ⟨fun a => hn ⟨P, a⟩, False.elim⟩
    simp only [e1, e2, finsum_false, finsum_zero, finsum_cond_eq_left] at e
    have := one_le_ramificationIndex δ.2
    omega
  obtain ⟨Q, m, -⟩ := o.pl P
  obtain rfl := n2 δ P Q hx (by simpa using o.xp m) hP (sp_of_md_of_mp hπ s o (fun f hf => (c1 _ f hf).1 P hP.1) d m hP)
  exact ⟨P, m⟩
end ProPGrothendieck.CurveFamilyReduction
