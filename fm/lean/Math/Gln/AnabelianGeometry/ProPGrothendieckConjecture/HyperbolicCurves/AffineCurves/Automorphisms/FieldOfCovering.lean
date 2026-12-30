import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DecompositionGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lemmas.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem mk_rk {m n : ℕ} {x : Fin m → Q} {y : Fin n → Q} (h : Fr p O x) (h' : Fr p O y) : m = n := by
  have e : ∀ {m : ℕ} {x : Fin m → Q}, Fr p O x → Nat.card {t : O →* Multiplicative (ZMod p) // IsLocallyConstant t} = p ^ m := by
    rintro m x ⟨-, -, z, -, h⟩
    have b : Function.Bijective fun t : {t : O →* Multiplicative (ZMod p) // IsLocallyConstant t} => t.1 ∘ z :=
      (Function.bijective_iff_existsUnique _).2 fun a => by
        obtain ⟨t, ⟨t1, t2⟩, u⟩ := h _ CurveSurfaceGroup.as_zmodp a
        exact ⟨⟨t, t1⟩, t2, fun s e => Subtype.ext (u _ ⟨s.2, e⟩)⟩
    rw [Nat.card_eq_of_bijective _ b]
    simp
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le ((e h).symm.trans (e h'))
theorem mk_pre [IsTopologicalGroup Q] (o : IsOpen (O : Set Q)) (hQ : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {g n : ℕ} {a b : Fin g → O} {y : Fin (n + 1) → O}
    (h : CurveSurfaceGroup.Pre p a b y) : IsSurfaceMarking p O (fun i => (a i).1) (fun i => (b i).1) fun i => (y i).1 := by
  refine ⟨⟨o, hQ, Fin.append (Fin.append a b) (y ∘ .succ), fun i => ?_, fun P _ _ hP c => ?_⟩, ?_⟩
  · refine Fin.addCases (Fin.addCases (fun i => ?_) fun i => ?_) (fun i => ?_) i <;> simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
  · obtain ⟨t, ⟨t1, t2, t3, t4⟩, -⟩ := h.2 P hP (fun i => c (.castAdd n (.castAdd g i))) (fun i => c (.castAdd n (.natAdd g i)))
      (Fin.cons ((ProPGrothendieck.rel (fun i => c (.castAdd n (.castAdd g i))) fun i => c (.castAdd n (.natAdd g i)))⁻¹ * (List.ofFn fun i => c (.natAdd _ i)).prod⁻¹) fun i => c (.natAdd _ i))
      (by simp [CuspedSurfaceGroupWeights.rel, ProPGrothendieck.rel, List.ofFn_succ])
    have ht : t ∘ Fin.append (Fin.append a b) (y ∘ .succ) = c := funext fun i => by
      refine Fin.addCases (Fin.addCases (fun i => ?_) fun i => ?_) (fun i => ?_) i <;> simp only [Function.comp_apply, Fin.append_left, Fin.append_right, t2, t3, t4, Fin.cons_succ]
    refine ⟨t, ⟨t1, ht⟩, fun s ⟨s1, s2⟩ => ?_⟩
    have e := congrFun (s2.trans ht.symm)
    have e1 : ∀ i, a i ∈ s.eqLocus t := fun i => show s _ = t _ by simpa using e (.castAdd n (.castAdd g i))
    have e2 : ∀ i, b i ∈ s.eqLocus t := fun i => show s _ = t _ by simpa [-Fin.natAdd_eq_addNat] using e (.castAdd n (.natAdd g i))
    have e3 : ∀ i : Fin n, y i.succ ∈ s.eqLocus t := fun i => show s _ = t _ by simpa using e (.natAdd _ i)
    refine ClosedSurfaceTowers.Cv.locallyConstant_hom_ext_of_generators h hP s t s1 t1 e1 e2 (Fin.cases ?_ e3)
    have r := h.1
    rw [CuspedSurfaceGroupWeights.rel, List.ofFn_succ, List.prod_cons] at r
    have m := (s.eqLocus t).one_mem
    rwa [← r, Subgroup.mul_mem_cancel_left, Subgroup.mul_mem_cancel_right] at m
    · exact list_prod_mem (List.forall_mem_ofFn_iff.2 e3)
    · exact list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => mul_mem (mul_mem (mul_mem (e1 i) (e2 i)) (inv_mem (e1 i))) (inv_mem (e2 i)))
  · have := congrArg O.subtype h.1
    rwa [CuspedSurfaceGroupWeights.rel, map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn] at this
variable {X : ClosedCurveField p} {M L : IntermediateField (Qb p) X.Ω} {C : Set (ValuationSubring M)}
theorem mk_fin [Algebra.IsAlgebraic M X.Ω] (l : M ≤ L) {n : ℕ} (h : IsFunctionFieldOfGenus (Qb p) L n) (f : C.Finite) :
    {b : Place (Qb p) L | ∃ V : X.ValuationRings, V.comap (algebraMap L _) = b.1 ∧ V.comap (algebraMap M _) ∈ C}.Finite := by
  let _ : Algebra M L := (inclusion l).toAlgebra
  have : IsScalarTower M L X.Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic M L := .tower_bot M L X.Ω
  refine (finite_places_comap_mem h C f).subset ?_
  rintro ⟨b, hb⟩ ⟨V, rfl, m⟩
  exact m
theorem mk_gen [Algebra.IsAlgebraic M X.Ω] (l : M ≤ L) {m n : ℕ} (h : IsFunctionFieldOfGenus (Qb p) M m) (h' : IsFunctionFieldOfGenus (Qb p) L n) (m2 : 2 ≤ m) : 3 ≤ n ∨ L ≤ M := by
  let _ : Algebra M L := (inclusion l).toAlgebra
  have : IsScalarTower M L X.Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (Qb p) M L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic M L := .tower_bot M L X.Ω
  have : Algebra.EssFiniteType (Qb p) L := essFiniteType_iff.2 (fg_of_gn h')
  have : Algebra.EssFiniteType M L := .of_comp (Qb p) _ _
  have : FiniteDimensional M L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨a, b⟩ := genus_le_of_finite_extension h' h
  refine or_iff_not_imp_left.2 fun c z hz => ?_
  have := Module.Free.of_divisionRing M L
  obtain ⟨w, e⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 (b m2 (by omega))).2 ⟨z, hz⟩
  obtain rfl : w.1 = z := congrArg Subtype.val e
  exact w.2
theorem exists_genus_of_curve (v : Cv M C) : ∃ n, IsFunctionFieldOfGenus (Qb p) M n := by
  obtain ⟨⟨s, hs⟩, d, -⟩ := v
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (d ▸ one_ne_zero)).transcendental
  replace ht : Transcendental (Qb p) (t : X.Ω) := (transcendental_algebraMap_iff (algebraMap M X.Ω).injective).2 ht
  have := isAlgebraic_adjoin_transcendental ht
  exact exists_genus_of_adjoin_finset _ ht s M hs t.2
theorem mk_nu {b : Place (Qb p) L} {V : X.ValuationRings} {γ : X.Ω ≃ₐ[L] X.Ω} (h : CurveSurfaceGroup.NuO p X.ζ b V γ) (η : X.Ω ≃ₐ[L] X.Ω) :
    CurveSurfaceGroup.NuO p X.ζ b ((algEquivMulEquivFixing X L η).1 • V) (η * γ * η⁻¹) := by
  refine ⟨⟨?_, fun z => mem_smul_valuationSubring_iff_inv_apply_mem.trans ((h.1.2 _).trans apply_mem_smul_valuationSubring_iff.symm)⟩, fun t e r u hr => ?_⟩
  · rw [← h.1.1]
    ext z
    rw [ValuationSubring.mem_comap, ← η.commutes]
    exact apply_mem_smul_valuationSubring_iff
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h.2 t e (η⁻¹ r) u (by rw [← map_pow, hr, AlgEquiv.commutes]), map_mul, AlgEquiv.commutes,
      ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
variable {A : Cu X Q} {k : ProPGrothendieck.Ge M →* Q}
theorem mk_one : A.π 1 = 1 := by simpa using A.mp.mul 1 (one_mem _) 1 (one_mem _)
theorem mk_inv {s : X.Au} (m : s ∈ A.J) : A.π s⁻¹ = (A.π s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← A.mp.mul _ (inv_mem m) _ m, inv_mul_cancel, mk_one])
theorem mk_cs {V : X.ValuationRings} (c : A.IsCuspPlace V) {g : X.Au} (m : g ∈ A.J) : A.IsCuspPlace (g • V) := by
  obtain ⟨v, s, a, e, n⟩ := c
  refine ⟨Pl_smul_valuationSubring v g, g * s * g⁻¹, mul_mem (mul_mem m a) (inv_mem m), by rw [mul_smul, mul_smul, inv_smul_smul, e], fun h => n ?_⟩
  rw [A.mp.mul _ (mul_mem m a) _ (inv_mem m), A.mp.mul _ m _ a, mk_inv m] at h
  simpa using h
variable (hJ : A.J = X.PointwiseFixingSubgroup M) (hI : InducesGroupMap A.J A.π .refl k)
include hJ hI
theorem mk_pi {s : X.Au} {u : ProPGrothendieck.Ge M} (e : ∀ z, s z = u.1 z) : s ∈ A.J ∧ A.π s = k u := by
  have m : s ∈ A.J := hJ ▸ mem_Fx_iff_forall_apply_eq.2 fun z a => (e z).trans (u.1.commutes ⟨z, a⟩)
  obtain ⟨v, h, h'⟩ := hI s m
  exact ⟨m, by rw [← h', show v = u from Subtype.ext (AlgEquiv.ext fun z => (h z).symm.trans (e z))]⟩
theorem mk_fld (G : IsProPCurveGroup p C k) (o : IsOpen (O : Set Q)) : ∃ L, M ≤ L ∧ Cv L ∅ ∧ (∀ u : ProPGrothendieck.Ge M, k u ∈ O ↔ ∀ z ∈ L, u.1 z = z) ∧
    (∀ s, s ∈ A.LayerAutomorphismSet O ↔ s ∈ X.PointwiseFixingSubgroup L) ∧ (L : Set X.Ω) = A.LayerFunctionSet O := by
  obtain ⟨L, l, c, h⟩ := exists_curve_field_of_open_subgroup G.1 (O.comap k) (o.preimage G.2.1)
  have e : ∀ s, s ∈ A.LayerAutomorphismSet O ↔ s ∈ X.PointwiseFixingSubgroup L := fun s => by
    refine ⟨fun m => ?_, fun m => ?_⟩
    · obtain ⟨u, a, b⟩ := hI s m.1
      exact mem_Fx_iff_forall_apply_eq.2 fun z hz => (a z).trans ((h u).1 (show k u ∈ O from b ▸ m.2) z hz)
    · have m' : s ∈ A.J := hJ ▸ Fx_le_Fx_of_subset l m
      obtain ⟨u, a, b⟩ := hI s m'
      exact ⟨m', b ▸ (h u).2 fun z hz => (a z).symm.trans (mem_Fx_iff_forall_apply_eq.1 m z hz)⟩
  refine ⟨L, l, c, h, e, Set.ext fun z => ⟨fun hz s m => mem_Fx_iff_forall_apply_eq.1 ((e s).1 m) z hz, fun hz => ?_⟩⟩
  have := c.2.2.2.1
  have := isGalois_of_isAlgebraic_ambient (L := L)
  obtain ⟨w, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) z).2 fun γ => hz _ ((e _).2 (algEquivMulEquivFixing X L γ).2)
  exact w.2
theorem not_cusp_iff_stabilizer_trivial {W : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] W) : ¬ A.IsCuspPlace W ↔ ∀ δ : ProPGrothendieck.Ge M, (∀ z, z ∈ W ↔ δ.1 z ∈ W) → k δ = 1 := by
  refine ⟨fun n δ h => by_contra fun e => ?_, fun h ⟨_, s, m, e, n⟩ => ?_⟩
  · have := mk_pi hJ hI (s := (algEquivMulEquivFixing X M δ.1).1) (u := δ) fun _ => rfl
    exact n ⟨v, _, this.1, smul_valuationSubring_eq_iff₂.2 fun z => (h z).symm, this.2 ▸ e⟩
  · obtain ⟨u, a, b⟩ := hI s m
    exact n (b ▸ h u fun z => (smul_valuationSubring_eq_iff₂.1 e z).symm.trans (by rw [show s z = u.1 z from a z]))
theorem mk_inc (G : IsProPCurveGroup p C k) {W : X.ValuationRings} (c : A.IsCuspPlace W) : W.comap (algebraMap M _) ∈ C := by_contra fun m =>
  (not_cusp_iff_stabilizer_trivial hJ hI c.1).2 (fun δ h => G.2.2.2.ge (Subgroup.mem_sInf.2 fun _ hU => hU.2.2.2 W (Pl_Qb_iff_Pl_padic.2 c.1) m δ ((inertia_iff_decomposition c.1 δ.1).2 h))) c
end ProPGrothendieck.HyperbolicCurves
