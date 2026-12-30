import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.DerivedGroupClosure
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.BackgroundStatement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower

variable {p : ℕ} [Fact p.Prime]

namespace Library
variable {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {M : IntermediateField (PadicAlgCl p) X.Ω} {h : ProPGrothendieck.Ge M →* Y.Q}
  {A : Cu X Y.Q} (G : ProPGrothendieck.HyperbolicCurves.IsProPCurveGroup p ∅ h) (J : A.J = X.PointwiseFixingSubgroup M) (I : ProPGrothendieck.HyperbolicCurves.InducesGroupMap A.J A.π .refl h)
include G J I

theorem exists_character (S₀ : NodalCurveWithGroup p Y.Q Y.g) (hg : 6 ≤ Y.g)
    (nh : ¬ IsHyperelliptic (PadicAlgCl p) M) {S : Set X.Ω} (hS : S.Finite) {N : Set (MulAut Y.Q)}
    (hN : ∀ s ∈ X.PointwiseFixingSubgroup S, ∀ κ, A.IsCompatibleAutomorphismPair s κ → (∀ y, FixesClass κ y) → κ ∈ N) :
    ∃ ψ : Y.Q →* ℂ_[p], IsLocallyConstant ψ ∧ ψ ≠ 1 ∧
      (∀ y, (∀ m, A.HasWeight₂ ⊤ 1 m → m y = 0) → ψ y = 1) ∧ SpansAdjoint ψ N := by
  obtain ⟨x, hx⟩ := exists_Sy_top Y
  have char : SubgroupLayerCondition (⊤ : Subgroup Y.Q) := fun _ _ _ => Iff.rfl
  have curve : A.IsProPGroupOfCurve₂ := ⟨M, ∅, h, G, J, I⟩
  have complete := dualBasis_not_Cs A G J I
  have unique := (galoisActionAndLayers_holds p X Y.odd _ A curve).2.1
  have same : IsInjectiveLinearOnHoms A A id := ⟨fun _ z => ⟨z, id, fun _ _ _ => rfl⟩, ∅, Set.finite_empty,
    fun s _ _ _ hμ hκ _ _ => by obtain rfl := unique s _ _ hμ hκ; exact ⟨rfl, rfl⟩⟩
  have cite : ∀ {T}, A2' T → T p X Y Y A A id _ x := fun H => H p Y S₀ ⊤ _ x hx char X A curve complete
    rfl Y S₀ A _ curve complete (Nh_of_finrank_ne_two A G J I (not_exists.1 nh)) hg same
  have nonscalar : ¬ ScalarActionNearOne A A := fun scalar =>
    cite (subdiscScalars_of_twistedCanonicalSystems subdiscAnalyticVanishing_holds (d4_of nonhyperellipticGenusSixCondition_holds d2p_holds) (f9_of subdiscAnalyticVanishing_holds b9_holds) twistedCanonical_holds)
      (cite (scalarOnFormsGeneral_of_existsOtherParameter nonhyperellipticGenusSixCondition_holds d2p_holds g3_holds (g6_of rowDerivativeAnalytic_holds d2p_holds) parameter_independence_holds) scalar) scalar
  obtain ⟨i, hi⟩ : ∃ i ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x i) ≠ 1 := by
    by_contra! n
    refine nonscalar ⟨∅, Set.finite_empty, fun s _ κ ⟨hκ, μ, hμ, tor⟩ ψ hψ =>
      ⟨1, fun c hc => ⟨0, fun y hy => ?_⟩⟩⟩
    obtain rfl := unique s _ _ hκ hμ
    rw [show ψ.1 = 1 from funext fun _ => (((systemsCocyclesSecondHomology_holds p Y ⊤).2 _ x hx).2.2.1 _ _ _ _ hc (d1_zero ⊤)
      (funext fun i => n i ψ hψ)).1 trivial] at hc
    simp [tor.2 c hc y hy]
  obtain ⟨r, e, he⟩ := exists_enumeratesComplementOfPair i
  obtain ⟨E, _, _, _, _, _, κ, -, hκ, T, finite, hT⟩ := bd_grp curve curve same hS
  obtain ⟨δ, hδ, ⟨ψ, hψ, δψ⟩, big⟩ := cite j_bd nonscalar r i e T he finite hi
  obtain ⟨ζ, torsion, hζ, δζ⟩ : ∃ ζ, Tr ζ ∧ A.KillsWeightOneKernel ζ ∧ δ ζ ≠ 0 := by
    by_contra! n
    exact δψ ((subdiscAnalyticVanishing_holds p Y S₀ _ _ x hx char X A curve complete rfl δ hδ).2.1 n ψ hψ)
  obtain ⟨ne, big⟩ := big ζ hζ δζ
  have frame := analyticCocycleFamilyData_of_analytic_koszulCocycle S₀ characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hx char
    (fun i j => (koszulCocycleRows_holds p Y S₀ _ _ x hx char X A i j).1) i
  have basis := bd_h frame he (sub_ne_zero.2 ne)
  have fix (n) : κ n ∈ characterStabilizer₇ ζ := ⟨(hκ n).1.1, character_comp_eq_of_tv frame (hκ n).1 ζ⟩
  have mul (ξ : ProPGrothendieck.HyperbolicCurves.CharacterSpace₂ p (⊤ : Subgroup Y.Q)) (u v) : ξ.1 (u * v) = ξ.1 u * ξ.1 v :=
    (ξ.2.1.2.2.2 u trivial v trivial).1
  refine ⟨⟨⟨ζ.1, ζ.2.1.2.2.1⟩, mul ζ⟩, isLocallyConstant_of_torsion_character torsion, fun one => ne (DFunLike.congr_fun one (x i)),
    fun y hy => hζ y ⟨trivial, fun m hm _ => hy m hm⟩, r, fun k => kc ⊤ x i ζ.1 (e k),
    cocycle_iff_existsUnique_sum_add_coboundary basis ne, hasMaximalConjugationSpan_of_smul ?_ big⟩
  rintro _ ⟨_, ⟨⟨s, hs, hsκ⟩, -⟩, rfl⟩
  obtain ⟨n, rfl⟩ := (hT s hs _ hsκ.1).1 hsκ
  obtain ⟨tor, s', hs', hs'κ, -⟩ := hκ n⁻¹
  refine ⟨_, _, ⟨κ n⁻¹, hN s' hs' _ hs'κ fun y => mem_closure_commutator_of_characters_eq_one (p := p) fun ξ => ?_, fun j => ?_⟩,
    (smul_inv_smul₀ basis.ne _).symm⟩
  · rw [mul, show ξ.1 (κ n⁻¹ y) = ξ.1 y from congrFun (character_comp_eq_of_tv frame tor ξ) y, ← mul, mul_inv_cancel,
      ξ.2.1.2.2.1]
  obtain ⟨b, hb⟩ := cocycle_eq_sum_add_coboundary basis (twisted_cocycle_comp_aut basis (fix n⁻¹) (basis.zb j))
  refine ⟨b, fun y => (hb y).trans (congrArg (· + _) (Finset.sum_congr rfl fun k _ =>
    congrArg (· * _) ?_))⟩
  beta_reduce
  rw [Matrix.smul_apply, smul_eq_mul, my, (fix n).2, map_inv]
  rfl

theorem twistsTo {m : Y.Q → ℂ_[p]} (hm : A.HasWeight₂ ⊤ 1 m) : ∃ S : Set X.Ω, S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup S,
    ∀ κ : MulAut Y.Q, (∀ u : ProPGrothendieck.Ge M, ∃ v : ProPGrothendieck.Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) →
      ∀ y, TwistsTo (X.res s).toRingEquiv (m y) (m (κ y)) := by
  obtain ⟨S, hS, weight⟩ := hm.2
  obtain ⟨T, hT, acts⟩ := ((galoisActionAndLayers_holds p X Y.odd _ A ⟨M, ∅, h, G, J, I⟩).2.2.1 ⊤).1
  refine ⟨S ∪ T, hS.union hT, fun s hs κ hκ y τ cont hτ => ?_⟩
  obtain ⟨μ, hμ, -⟩ := acts s (mem_Fx_iff_forall_apply_eq.2 fun x hx => mem_Fx_iff_forall_apply_eq.1 hs x (.inr hx))
  have eq : κ y = μ y := by
    obtain ⟨u, rfl⟩ := G.2.2.1 y
    obtain ⟨v, hv, e⟩ := hκ u
    obtain ⟨w, hw, e'⟩ := exists_conjugate_lift_of_Ga J I hμ u
    rw [← e, ← e', Subtype.ext (AlgEquiv.ext (s.surjective.forall.2 fun x => (hv x).trans (hw x).symm))]
  have : ⇑τ = AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.galoisExtendCompletion (X.res s) := UniformSpace.Completion.ext cont
    (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.galoisExtendCompletion_continuous _) fun z => (hτ z).trans (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.galoisExtendCompletion_coe _ z).symm
  rw [eq, weight s (mem_Fx_iff_forall_apply_eq.2 fun x hx => mem_Fx_iff_forall_apply_eq.1 hs x (.inl hx)) μ hμ y trivial, pow_one, this]
  rfl

end Library

theorem localDensity (hp : p ≠ 2) : LocalDensity p := by
  intro P _ _ _ _ C h S hS hh nh ⟨l, independent, hl⟩
  let _ : Algebra ℚ_[p] C.Ω := ((algebraMap (PadicAlgCl p) C.Ω).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) C.Ω := .of_algebraMap_eq' rfl
  obtain ⟨ε, hε⟩ := exists_compatible_primitiveRoots_prime_pow p
  have dim : Algebra.trdeg (PadicAlgCl p) C.Ω = 1 := by
    have : FaithfulSMul (PadicAlgCl p) C.F :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (PadicAlgCl p) C.F).injective
    rw [← trdeg_add_eq _ C.F (A := C.Ω), C.trdeg, trdeg_eq_zero (R := C.F), add_zero]
  let X : ClosedCurveField p := { Ω := C.Ω, dim := dim, ζ := ε, ep := hε }
  have G : ProPGrothendieck.HyperbolicCurves.IsProPCurveGroup p (M := C.F) ∅ h := by
    refine ⟨⟨C.fg, C.trdeg, C.constants, C.algebraic, Set.finite_empty⟩, hh.continuous, hh.surjective,
      Subgroup.ext fun s => (hh.eq_one_iff s).trans (Iff.trans ?_ Subgroup.mem_sInf.symm)⟩
    exact ⟨fun H N hN => H ⟨⟨N, hN.2.1⟩, hN.1⟩ hN.2.2.1 fun V hV => hN.2.2.2 V hV id,
      fun H N index hN => H N.toSubgroup ⟨N.isNormal', N.isOpen', index, fun V hV _ => hN V hV⟩⟩
  obtain ⟨_, _, g, a, b, pro, surface, ⟨S₀⟩, hg⟩ :=
    exists_surface_group_six_le_genus hp (X := X) G l independent (fun i => (hl i).1) fun i => (hl i).2
  let Y : ClosedProPSurfaceGroup p := { Q := P, g := g, a := a, b := b, odd := hp, pro := pro, sf := surface }
  obtain ⟨A, J, I⟩ := exists_Cu_of_Gh hp (X := X) G
  have res (s : Gal(C.Ω/ℚ_[p])) (c : PadicAlgCl p) :
      s (algebraMap _ C.Ω c) = algebraMap _ C.Ω (X.res s c) := (s.restrictNormal_commutes _ c).symm
  obtain ⟨ψ, hψ, ne, kills, big⟩ := Library.exists_character (X := X) (Y := Y) G J I S₀ hg nh hS
    (N := {κ | (∃ σ, InducesFixing h S σ κ) ∧ ∀ y, FixesClass κ y})
    fun s hs κ hκ tor => ⟨⟨X.res s, s.toRingEquiv, mem_Fx_iff_forall_apply_eq.1 hs, res s, exists_conjugate_lift_of_Ga J I hκ⟩, tor⟩
  refine ⟨ψ, hψ, ne, fun y hy => kills y fun m hm => hy m ?_, big⟩
  obtain ⟨T, hT, twists⟩ := Library.twistsTo (X := X) (Y := Y) G J I hm
  have add (x y : P) : m (x * y) = m x + m y :=
    (hm.1.2.2.2 x trivial y trivial).2.trans (congrArg (m x + ·) (one_mul (m y)))
  refine ⟨continuousOn_univ.1 hm.1.2.1, add, T, hT, ?_⟩
  rintro σ κ ⟨s, fix, hσ, hκ⟩
  let s' : Gal(C.Ω/ℚ_[p]) := .ofRingEquiv (f := s) fun c => (hσ _).trans (congrArg _ (σ.commutes c))
  have : X.res s' = σ :=
    AlgEquiv.ext fun c => (algebraMap _ C.Ω).injective ((res s' c).symm.trans (hσ c))
  rw [← this]
  exact twists s' (mem_Fx_iff_forall_apply_eq.2 fix) κ hκ

end MainClauses.AnabelianReciprocity.ProP.Density
