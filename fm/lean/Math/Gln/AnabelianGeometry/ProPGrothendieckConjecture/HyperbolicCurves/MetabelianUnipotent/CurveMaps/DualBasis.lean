import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.TwistedCanonical
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem finrank_riemannRoch_le_one_of_nonhyperelliptic {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
    [IsScalarTower k (RatFunc k) F] (nh : ∀ t : F, Module.finrank (IntermediateField.adjoin k {t}) F ≠ 2) {E : FunctionFieldAdelesRiemannRoch.Dv k F} (l : 0 ≤ E) (d : deg E ≤ 2) : dm k (LL E) ≤ 1 := by
  by_contra! o
  obtain ⟨u, u1, u2⟩ := SetLike.not_le_iff_exists.1 fun e : RiemannRochSubspace₄ E ≤ RiemannRochSubspace₄ (0 : FunctionFieldAdelesRiemannRoch.Dv k F) => by
    have := riemannRochSpace_finiteDimensional (0 : FunctionFieldAdelesRiemannRoch.Dv k F)
    have := Submodule.finrank_mono e
    rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace, dim_riemannRoch_zero] at this
    omega
  have tr : Transcendental k u := fun a => (const_of_algebraic a).elim fun c e => u2 ((mem_riemannRochSpace_iff₆ _ _).2 (.inr fun P => by simp [e, ord_const]))
  have le : poleDivisor₆ k u ≤ E := fun P => by
    have := ((mem_riemannRochSpace_iff₆ _ _).1 u1).resolve_left (ne_zero_of_transcendental₃ tr) P
    have : 0 ≤ E P := l P
    rw [poleDivisor_apply₄]
    omega
  have a := deg_mono le
  obtain ⟨_, b⟩ := finrank_eq_deg_poleDivisor tr
  have c := (finrank_eq_deg_poleDivisor (tr.pow two_pos)).2
  rw [show poleDivisor₆ k (u ^ 2) = (2 : ℤ) • poleDivisor₆ k u from Finsupp.ext fun P => by
    rw [Finsupp.smul_apply, poleDivisor_apply₄, poleDivisor_apply₄, ord_pow, smul_eq_mul]; omega, deg_smul] at c
  have := nh u
  have := nh (u ^ 2)
  have : 0 < Module.finrank (IntermediateField.adjoin k {u}) F := Module.finrank_pos
  omega
theorem continuous_additive_mem_Po {k Q : Type} [Field k] [TopologicalSpace k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {m : Q → k} (c : Continuous m) (a : ∀ x y, m (x * y) = m x + m y) :
    m ∈ MetabelianPolynomialFunctions k Q := by
  refine Algebra.subset_adjoin ⟨c, ⟨2, fun l e => ?_⟩, fun u o x => ?_⟩
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 e
    funext z
    simp [a]
  · have : m u = 0 := Abelianization.commutator_subset_ker (MonoidHom.mk' (fun x => Multiplicative.ofAdd (m x)) a) (Subgroup.commutator_mono le_top le_top o)
    rw [a, this, add_zero]
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem exists_dual_basis_additive {h : ℕ} {x : Ix h → Y.Q} (hs : Y.IsSurfaceSystemOf ⊤ x) : ∃ l : Ix h → MetabelianPolynomialFunctions (Qb p) Y.Q, (∀ i, Ad' (l i)) ∧ (∀ i j, (l i).1 (x j) = if i = j then 1 else 0) ∧
    ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 m → ∀ u, m u = ∑ i, ((l i).1 u : ℂ_[p]) * m (x i) := by
  obtain ⟨n, n0, -, n2, n3, -, n5⟩ := exists_abelianization_coordinates hs
  have a : ∀ i x y, algebraMap ℚ_[p] (Qb p) (n (x * y) i) = algebraMap ℚ_[p] (Qb p) (n x i) + algebraMap ℚ_[p] (Qb p) (n y i) := fun i x y => by
    simp [n2 x trivial y trivial]
  refine ⟨fun i => ⟨fun u => algebraMap ℚ_[p] (Qb p) (n u i), continuous_additive_mem_Po ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp ((continuous_apply i).comp
    (continuousOn_univ.1 n0)))) (a i)⟩, a, fun i j => ?_, fun m z u => n5 u trivial m z⟩
  by_cases e : i = j <;> simp [n3, e]
theorem Zc_of_continuous_additive {Q : Type} [Group Q] [TopologicalSpace Q] {m : Q → Qb p} (c : Continuous m) (a : ∀ x y, m (x * y) = m x + m y) : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 fun u => (m u : ℂ_[p]) :=
  ⟨continuousOn_const, ((UniformSpace.Completion.continuous_coe _).comp c).continuousOn, rfl, fun x _ y _ => ⟨by simp, by simp [a, PadicComplex.coe_eq]⟩⟩
variable {X : ClosedCurveField p} (A : Cu X Y.Q) {M : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* Y.Q} (G : IsProPCurveGroup p ∅ k) (hJ : A.J = X.PointwiseFixingSubgroup M) (i : InducesGroupMap A.J A.π .refl k)
include G hJ i
theorem dualBasis_not_Cs : ∀ V, ¬ A.IsCuspPlace V := fun _ c =>
  have := G.1.2.2.2.1
  mk_inc hJ i G c
omit i in
theorem coe_field_eq_fibreSums_openTop : (M : Set X.Ω) = A.LayerFunctionSet (⊤ : OpenSubgroup Y.Q).toSubgroup := by
  have := G.1.2.2.2.1
  exact Set.ext fun z => ⟨fun m s o => mem_Fx_iff_forall_apply_eq.1 (hJ ▸ o.1) z m, fun m => th_fix fun u => m (restrictScalarsAut₂ u) ⟨hJ ▸ mem_Fx_iff_forall_apply_eq.2 fun x o => u.1.commutes ⟨x, o⟩, trivial⟩⟩
theorem nonhyperelliptic_and_basePointFree (nh : ∀ t : M, Module.finrank (IntermediateField.adjoin (Qb p) {t}) M ≠ 2) : A.NonhyperellipticSeparation ∧ ∀ V : A.P, ∃ G, A.Lw ⊤ G ∧ X.ev V G ≠ 0 := by
  classical
  have := G.1.2.2.2.1
  have hp := Y.odd
  have hL := coe_field_eq_fibreSums_openTop A G hJ
  obtain ⟨_, _, _, _, -⟩ := exists_genus_of_curve G.1
  have tL : A.t ∈ M := hL.ge fun s hs => mem_Fx_singleton_iff.1 (A.mp.ft hs.1)
  obtain ⟨ht, k2⟩ := eigenvector_mul_regular_iff_mem_differentials hp (dualBasis_not_Cs A G hJ i) hL (M := 0) one_ne_zero (h := 1) (D := 0) (by simp) (by simp [ord_one]) tL
  have rc : IsUnramifiedContinuousRep X (⟨A.t, tL⟩ : M).1 A.B (X.PointwiseFixingSubgroup M) (n := 0) 1 := hJ ▸ A.mp.rc
  choose pl hpl using fun V : A.P => (pl_iff_exists_place_comap_eq₂ (L := M) V.1).1 V.2.1
  have lw : ∀ ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M), ∃ f : M, A.Lw ⊤ f ∧ ∀ V : A.P, X.ev V f = 0 ↔ ω ∈ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (Finsupp.single (pl V) 1 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M) := fun ω w => by
    obtain ⟨f, rfl⟩ : ∃ f, ω = f * dx (Qb p) M ⟨A.t, tL⟩ := ⟨ω / _, (div_mul_cancel₀ _ ht).symm⟩
    refine ⟨f, ⟨hL.le f.2, by have := (k2 f).2 w; rwa [one_mul] at this⟩, fun V => ?_⟩
    have v := V.2.1
    rcases eq_or_ne f 0 with rfl | f0
    · simp [place_ev_zero v]
    have ur := basePoints_aux (hpl V) hp rc V.2
    simp only [mem_formSubspaceOfDivisor_iff, or_iff_right (mul_ne_zero f0 ht), ordw_mul_eq_ord_add_ordw _ f0 ht] at w ⊢
    have wP := w (pl V)
    rw [Finsupp.zero_apply] at wP
    rw [ev_eq_zero_iff_valuation_lt_one v ((i4_mem (hpl V) f).2 (by omega)), i4_lt (hpl V), or_iff_right f0]
    refine ⟨fun o R => ?_, fun o => ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs with c
      · subst c
        omega
      · exact w R
    · have := o (pl V)
      rw [Finsupp.single_eq_same] at this
      omega
  have st : ∀ (D : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M) (P), 0 ≤ D → deg D ≤ 1 → ¬ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D ≤ FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (D + Finsupp.single P 1) := fun D P l d e => by
    have := finiteDimensional_WS (D + Finsupp.single P 1)
    have e := Submodule.finrank_mono e
    have a := riemann_roch₂ D
    have b := riemann_roch₂ (D + Finsupp.single P 1)
    have c := finrank_riemannRoch_le_one_of_nonhyperelliptic nh (add_nonneg l (zero_le_single_place P)) (by rw [deg_add, deg_single]; omega)
    have := dim_riemannRoch_mono l
    rw [dim_riemannRoch_zero] at this
    rw [dm_WW_eq_finrank_WS] at a b
    rw [deg_add, deg_single] at b
    omega
  refine ⟨fun V W h => ?_, fun V => ?_⟩
  · obtain ⟨s, a, b⟩ := (comap_eq_comap_iff_exists_smul_eq (L := M) V.1 W.1).1 (by
      rw [hpl, hpl]
      refine congrArg _ (by_contra fun n => st _ (pl W) (zero_le_single_place (pl V)) (deg_single _ _).le fun ω w => ?_)
      obtain ⟨f, f1, f2⟩ := lw ω (differentials_anti (zero_le_single_place _) w)
      have w' := (f2 W).1 (h f f1 ((f2 V).2 w))
      rw [mem_formSubspaceOfDivisor_iff] at w w' ⊢
      refine or_iff_not_imp_left.2 fun o R => ?_
      have a := w.resolve_left o R
      have b := w'.resolve_left o R
      rw [Finsupp.add_apply]
      by_cases c : R = pl W
      · rwa [Finsupp.single_eq_of_ne (c ▸ n), zero_add]
      · rwa [Finsupp.single_eq_of_ne c, add_zero])
    exact ⟨s, ⟨hJ ▸ a, trivial⟩, b⟩
  · by_contra! h
    refine st 0 (pl V) le_rfl (by rw [deg_zero]; omega) fun ω w => ?_
    obtain ⟨f, f1, f2⟩ := lw ω w
    rw [zero_add]
    exact (f2 V).1 (h f f1)
theorem Nh_of_finrank_ne_two (nh : ∀ t : M, Module.finrank (IntermediateField.adjoin (Qb p) {t}) M ≠ 2) : A.NonhyperellipticSeparation := (nonhyperelliptic_and_basePointFree A G hJ i nh).1
theorem exists_Lw_ev_ne_zero_of_finrank_ne_two (nh : ∀ t : M, Module.finrank (IntermediateField.adjoin (Qb p) {t}) M ≠ 2) : ∀ V : A.P, ∃ G, A.Lw ⊤ G ∧ X.ev V G ≠ 0 := (nonhyperelliptic_and_basePointFree A G hJ i nh).2
theorem Do_of_cyclotomic_equivariant (st : NodalCurveWithGroup p Y.Q Y.g) (w : ∀ (x : Y.Q) (l : MetabelianPolynomialFunctions (PadicAlgCl p) Y.Q), Ad' l → l.1 x ≠ 0 → ∃ (m : Y.Q → ℂ_[p]) (S : Finset X.Ω), Continuous m ∧ (∀ a b, m (a * b) = m a + m b) ∧ m x ≠ 0 ∧
      ∀ (s : X.Ω ≃ₐ[ℚ_[p]] X.Ω) (σ : ℂ_[p] →+* ℂ_[p]), (∀ y ∈ S, s y = y) → Continuous σ →
        (∀ c d : PadicAlgCl p, s (algebraMap _ X.Ω c) = algebraMap _ X.Ω d → σ c = d) → ∀ u v : ProPGrothendieck.Ge M, (∀ y, v.1 (s y) = s (u.1 y)) →
          m (k v) = algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter X.Ω p s.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) * σ (m (k u))) : ∀ ψ, A.KillsWeightOneKernel ψ := by
  intro ψ a ha
  obtain ⟨h, x, hs⟩ := (weightCriterion_sy_holds p Y ⊤).1 isOpen_univ
  have ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q) := fun _ _ _ => Iff.rfl
  obtain ⟨l, l1, -, l3⟩ := exists_dual_basis_additive hs
  have z : ∀ j, (l j).1 a = 0 := fun j => by_contra fun n => by
    obtain ⟨m, S, c, d, e, f⟩ := w a _ (l1 j) n
    have zc : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 m := ⟨continuousOn_const, c.continuousOn, rfl, fun x _ y _ => ⟨by simp, by simp [d]⟩⟩
    refine e (ha.2 m ⟨zc, S, S.finite_toSet, fun s o κ ga => G.2.2.1.forall.2 fun u _ => ?_⟩ zc)
    obtain ⟨g1, g2⟩ := mk_pi hJ i (s := restrictScalarsAut₂ u) (u := u) fun _ => rfl
    obtain ⟨g3, -, g4⟩ := ga.2 _ g1
    obtain ⟨v, v1, v2⟩ := i _ g3
    rw [← g2, ← g4, ← v2, g2, f s (galoisExtendCompletion (X.res s)) (mem_Fx_iff_forall_apply_eq.1 o) (galoisExtendCompletion_continuous _)
      (fun x y e => (padicAbsGalois_smul_coe _ x).trans (congrArg _ (X.c.injective ((c_res_eq_apply_c _ x).trans e)))) u v
      (fun y => (v1 _).symm.trans (congrArg (fun z => s (u.1 z)) (s.symm_apply_apply y))), cyclotomicCharacter_eq_chi₂, pow_one]
    rfl
  have h0 : 0 < h := by have := ((weightCriterion_sy_holds p Y ⊤).2 h x hs).1; omega
  exact (analyticCocycleFamilyData_of_analytic_koszulCocycle st characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j => (koszulCocycleRows_holds p Y st ⊤ h x hs ch X A i j).1) (.inl ⟨0, h0⟩)).T a trivial (fun m o => by simp [l3 m o a, z]) ψ
end ProPGrothendieck.HyperbolicCurves
