import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.UnitaryGroupDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.CoefficientTransport
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalEulerProduct.GoodReduction
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FiniteRankTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.CocompactLattices.UnitaryLattice
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.SplitPlaceLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.AscentDescent
section

open scoped Matrix Classical NumberField Topology UnitaryBaseChange SimpleTraceFormula LocalHarmonicAnalysis
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (rationalUnitaryInclusion)
open TameTaylorWilesSystems.UnitaryDatumConstruction₂ (trM cjH)
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.U
namespace DefiniteUnitaryDeepLevel
variable {l : ℕ} [Fact l.Prime]

theorem exists_congruenceSubgroup_norm_sub_one_lt_one {E : Fld} [NumberField E] [IsCMField E] {I : Type} [Fintype I] {N d : ℕ} (w : I → TameTaylorWilesSystems.Pl E)
    (T : (∀ i, GL (Fin N) ((w i).adicCompletion E)) →* Matrix (Fin d) (Fin d) (Ql l))
    (hc : ∀ a b, Continuous fun h => T h a b) (X : GL (Fin d) (Ql l)) :
    ∃ m, ∀ h : ∀ i, GL (Fin N) ((w i).adicCompletion E), (∀ i, h i ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ (w i) N m ∨
      ∃ h' ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ (cP (w i)) N m, h i = OrbitalEulerProduct.ConjugateTransposeInverse (AutomorphyLiftingStatement.cPl_cPl (w i)) h') →
      ∀ a b, ‖(cjH X (T h) - 1) a b‖ < 1 := by
  obtain ⟨t, ht, hh⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.ex_near (G := fun i => GL (Fin N) ((w i).adicCompletion E)) T hc X
  have : ∀ i, ∃ m, (∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL (w i) (Fin N) m, k ∈ t i) ∧
      ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL (cP (w i)) (Fin N) m, OrbitalEulerProduct.ConjugateTransposeInverse (AutomorphyLiftingStatement.cPl_cPl (w i)) k ∈ t i := fun i => by
    obtain ⟨a, ha⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (ht i)
    have j1 : (OrbitalEulerProduct.ConjugateTransposeInverse (N := N) (AutomorphyLiftingStatement.cPl_cPl (w i))) ⁻¹' t i ∈ 𝓝 1 :=
      (OrbitalEulerProduct.continuous_conjugateTransposeInverse _).continuousAt.preimage_mem_nhds (by rw [map_one]; exact ht i)
    obtain ⟨b, hb⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL j1
    exact ⟨max a b, fun k hk => ha k (SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_left _ _) hk),
      fun k hk => hb k (SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_right _ _) hk)⟩
  choose m hm using this
  refine ⟨Finset.univ.sup m, fun h h' => hh h fun i => ?_⟩
  have hl : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
  rcases h' i with a | ⟨k, a, e⟩
  · exact (hm i).1 _ (SymplecticTransfer.principalCongruenceSubgroupGL_anti hl (TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_principalCongruenceGL _ a))
  · rw [e]; exact (hm i).2 _ (SymplecticTransfer.principalCongruenceSubgroupGL_anti hl (TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_principalCongruenceGL _ a))
end DefiniteUnitaryDeepLevel
open DefiniteUnitaryDeepLevel

theorem coef (h0 : UnitaryTraceFormula.LocalInputs₃) : T.Coef := by
  intro l _ K _ _ n ι lw D _
  have SA : UnitaryBaseChange.SoftAt (A0 K n) := h0.2.2.2.2.1 K (StandardMatrixAlgebra K (n + 1)) (n + 1) (A0 K n) n.succ_pos
  have hK : IsCompact (U1 D.q : Set (FiniteAdelicUnitaryGroup K n)) := UnitaryTraceFormula.UnitaryOrbitalIntegral.U1_cpt D.q SA
  obtain ⟨pl, ext, c1, c2, -, c4⟩ := (DefiniteUnitaryGroup.tEmb K).1 l
  let t : (A0 K n).I → (K →+* Ql l) := fun i => ι.symm.toRingHom.comp ((A0 K n).φ i)
  let w : (A0 K n).I → TameTaylorWilesSystems.Pl K := fun i => pl (t i)
  let α : ∀ i, GL (Fin (n + 1)) ((w i).adicCompletion K) →* GL (Fin (n + 1)) (Ql l) :=
    fun i => Matrix.GeneralLinearGroup.map (ext (t i))
  let p : FiniteAdelicUnitaryGroup K n →* ∀ i, GL (Fin (n + 1)) ((w i).adicCompletion K) := MonoidHom.pi fun i => pG D.q (w i)
  let e := (Fintype.equivFin (∀ i, Fin (lw.d i))).symm
  let P := TameTaylorWilesSystems.UnitaryDatumConstruction₂.phi ι lw.ξ α
  let S := (trM ι e).comp P
  have hw : ∀ i, ∃ a, DefiniteUnitaryGroup.IsHighestWeightRep a (lw.ξ i) := fun i => ⟨_, lw.hw i⟩
  have hS : ∀ a b, Continuous fun h => S h a b := TameTaylorWilesSystems.UnitaryDatumConstruction₂.cont_T ι lw.ξ α
    (fun i => (Units.continuous_val).matrix_map (c1 _)) hw e
  have hp : Continuous p := continuous_pi fun i =>
    (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ _).comp (D.q.e.continuous.comp continuous_subtype_val)
  obtain ⟨L, fd, hL⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.ex_fin ι lw.ξ α hw e (fun i => t i '' Set.range (Module.finBasis ℚ K))
    (fun i => (Set.finite_range _).image _) fun L fd hQ i x a b =>
      TameTaylorWilesSystems.UnitaryDatumConstruction₂.ext_mem L fd (ext (t i)) (c1 _) (fun y => by
        rw [c2]
        exact TameTaylorWilesSystems.UnitaryDatumConstruction₂.range_sub _ L (fun z hz => hQ i _ ⟨z, hz, rfl⟩) y) _
  obtain ⟨X, hX⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.ex_lat hK (S.comp p) (fun a b => (hS a b).comp hp) L fd fun g a b => hL _ a b
  obtain ⟨m, hm⟩ := exists_congruenceSubgroup_norm_sub_one_lt_one w S hS X
  let τ := P.comp p
  have hr : ∀ γ, τ (rationalUnitaryInclusion γ) = lw.ρ γ := fun γ => by
    ext x y
    refine Finset.prod_congr rfl fun i _ => congrFun (congrFun (congrArg (lw.ξ i) ?_) _) _
    ext u v
    have : (D.q.e (rationalUnitaryInclusion γ).1).val = γ.1.val.map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := by
      rw [D.qe]; exact UnitaryTraceFormula.MatrixAlgebraLatticeDatum.e0_rat γ.1
    show ι (ext (t i) (AutomorphicRepresentationsGL.ev _ ((D.q.e (rationalUnitaryInclusion γ).1).val u v))) = (A0 K n).φ i (γ.1.val u v)
    rw [this]
    exact (congrArg ι (c2 (t i) (γ.1.val u v))).trans (ι.apply_symm_apply _)
  have ne' : ∀ i, Nonempty (Fin (lw.d i)) := fun i => by
    obtain ⟨-, -, v, v0, -⟩ := lw.hw i
    by_contra hc
    exact v0 (funext fun j => (hc ⟨j⟩).elim)
  have ne : Nonempty (∀ i, Fin (lw.d i)) := ⟨fun i => (ne' i).some⟩
  refine ⟨{ d := _, pos := Fintype.card_pos, ξ := xi ι e τ X, zero := fun h => ?_, ξ1 := fun g hg => ?_,
            int := ⟨L, fd, hX⟩, deep := ⟨m, fun u _ hu i j => hm (p u) (fun k => ?_) i j⟩,
            T := Tm ι e τ X D.i, inj := transportMap_injective D.af.1, eqv := Tm_equivariant D.af.2.2,
            rng := mem_range_Tm_iff rationalUnitaryInclusion lw.ρ hr D.af.2.1 }⟩
  · have hd : ∀ i, lw.d i = 1 ∧ ∀ g, lw.ξ i g = 1 := fun i =>
      UnitaryTraceComparison.Wt.trivial_of_highestWeight_zero _ _ _ (by have := lw.hw i; rw [h] at this; exact this)
    have hu : ∀ a b : ∀ i, Fin (lw.d i), a = b := fun a b => funext fun i => Fin.ext (by
      have := (hd i).1; have := (a i).2; have := (b i).2; omega)
    have h1 : ∀ g, τ g = 1 := fun g => by
      ext a b
      rw [hu a b, Matrix.one_apply_eq]
      refine Finset.prod_eq_one fun i _ => ?_
      change lw.ξ i _ _ _ = 1
      rw [(hd i).2]
      exact Matrix.one_apply_eq _
    refine ⟨Fintype.card_eq_one_iff.2 ⟨ne.some, fun y => hu _ _⟩, MonoidHom.ext fun g => ?_⟩
    rw [xi_apply, h1, map_one, mul_one, Units.mul_inv, MonoidHom.one_apply]
  · have h1 : p g = 1 := funext fun i => hg _ ((c4 _).2 ⟨_, rfl⟩)
    have h2 : τ g = 1 := by
      change P (p g) = 1
      rw [h1, map_one]
    rw [xi_apply, h2, map_one, mul_one, Units.mul_inv]
  · rcases hu (w k) ((c4 _).2 ⟨_, rfl⟩) with a | a
    · exact .inl a
    · exact .inr ⟨_, a, OrbitalEulerProduct.mem_finiteAdelicUnitary_iff_localComponent.1 (UnitaryTraceFormula.SplitPlaceFrame.e_mem D.q u) _ _ (AutomorphyLiftingStatement.cPl_cPl _)⟩
end AutomorphyLifting.U
end
end
section
open scoped Matrix Classical NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG FixesSphericalVector)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (IsIrreducibleSubrepresentation rationalUnitaryInclusion)
open scoped UnitaryBaseChange SimpleTraceFormula TR LocalHarmonicAnalysis
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.U
open _root_.TameTaylorWilesSystems hiding Aut

theorem span : T.Span := by
  intro K _ _ n lw D S c y hy hs
  obtain ⟨s, p, d⟩ := UnitaryTraceFormula.FiniteRankTraceDecomposition.ex_dec (UnitaryBaseChange.UnitaryDescentAscent.ss UnitaryBaseChange.Sf.locallyProfinite_finAdelicUnitary D.tr.1)
  obtain ⟨t, -, ts⟩ := d.sum y
  refine ⟨(t.filter fun i => p i y ≠ 0).image Subtype.val,
    fun Y => if h : Y ∈ s then p ⟨Y, h⟩ y else 0, ?_, ?_⟩
  · rw [Finset.sum_image fun a _ b _ e => Subtype.ext e]
    have : ∀ i : s, (if h : i.1 ∈ s then p ⟨i.1, h⟩ y else 0) = p i y := fun i => dif_pos i.2
    simp only [this]
    rw [Finset.sum_filter_ne_zero, ts]
  · intro Y hY
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hY
    have e : (if h : i.1 ∈ s then p ⟨i.1, h⟩ y else 0) = p i y := dif_pos i.2
    have ev : ∀ g ∈ S, D.M.π g (p i y) = c g • p i y := fun g hg => by
      rw [← d.eqv i g y, hy g hg, map_smul]
    beta_reduce
    rw [e]
    refine ⟨d.irr i, ⟨p i y, d.mem i y, (Finset.mem_filter.1 hi).2, fun g hg => ?_⟩, d.mem i y, ev⟩
    have := hs g hg
    rw [ev g this.1, this.2, one_smul]

theorem span_top {Γ G V : Type} [Group Γ] [Group G] [AddCommGroup V] [Module ℂ V] {M : Rp Γ}
    {Y : Submodule ℂ M.Y} (hY : IsIrreducibleSubrepresentation M Y) (r : Representation ℂ G V) (j1 : G →* Γ) (p : Γ →* G)
    (pj : ∀ a, p (j1 a) = a) (cm : ∀ a b, p b = 1 → j1 a * b = b * j1 a) (j : V →ₗ[ℂ] M.Y) (j0 : j ≠ 0)
    (jN : ∀ z, j z ∈ Y) (jh : ∀ h z, j (r h z) = M.π (j1 h) (j z)) :
    Y ≤ Submodule.span ℂ {y | ∃ φ : V →ₗ[ℂ] M.Y, (∀ z, φ z ∈ Y) ∧
      (∀ h z, φ (r h z) = M.π (j1 h) (φ z)) ∧ ∃ z, y = φ z} := by
  have hZ : Submodule.span ℂ {y | ∃ φ : V →ₗ[ℂ] M.Y, (∀ z, φ z ∈ Y) ∧
      (∀ h z, φ (r h z) = M.π (j1 h) (φ z)) ∧ ∃ z, y = φ z} ≤ Y :=
    Submodule.span_le.2 fun _ ⟨φ, a, _, z, e⟩ => e ▸ a z
  refine ((hY.2.2 _ hZ fun g y hy => ?_).resolve_left fun h => j0 ?_).ge
  · induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    | mem x hx =>
      obtain ⟨φ, a, b, z, rfl⟩ := hx
      obtain ⟨u, ue⟩ : ∃ u, u = (j1 (p g))⁻¹ * g := ⟨_, rfl⟩
      have hu : p u = 1 := by simp [ue, map_mul, pj]
      have c2 : ∀ h y, M.π u (M.π (j1 h) y) = M.π (j1 h) (M.π u y) := fun h y => by
        have := congrArg M.π (cm h u hu)
        rw [map_mul, map_mul] at this
        exact (LinearMap.congr_fun this y).symm
      refine Submodule.subset_span ⟨M.π u ∘ₗ φ, fun z => hY.2.1 _ _ (a z), fun h z => ?_, r (p g) z, ?_⟩
      · show M.π u (φ (r h z)) = M.π (j1 h) (M.π u (φ z))
        rw [b, c2]
      · show _ = M.π u (φ (r (p g) z))
        rw [b, c2, ← Module.End.mul_apply, ← map_mul]
        simp [ue]
  · refine LinearMap.ext fun z => ?_
    have : j z ∈ (⊥ : Submodule ℂ M.Y) := h ▸ Submodule.subset_span ⟨j, jN, jh, z, rfl⟩
    exact (Submodule.mem_bot _).1 this

theorem loc : T.Loc := by
  intro K _ _ n lw D Y w hY hw
  refine ⟨?_, fun ρ hρ => ?_⟩
  · obtain ⟨y, yY, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY.1
    obtain ⟨ρ, h, -⟩ := UnitaryTraceFormula.SmallMatrixCongruences.exists_local_eigenvector D.q hw D.tr.1 hY yY y0 ⊥ (fun _ => 1) fun k hk => by
      rw [Subgroup.mem_bot.1 hk]; simp
    exact ⟨ρ, h⟩
  have e : iV D.q w = jG D.q hw := dif_pos hw
  have sp := UnitaryTraceFormula.SplitPlaceFrame.spl D.q hw
  obtain ⟨-, -, j, j0, jN, jh⟩ := (UnitaryTraceFormula.SmallMatrixCongruences.localComponent_iff_occurs D.q hw).1 hρ
  rw [e]
  exact span_top hY ρ.π _ _ sp.pj sp.comm j j0 jN jh
end AutomorphyLifting.U
end
end
section
end
section

open scoped Matrix Classical NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace AutomorphyLifting.U.OpenTorsionFreeLevel
theorem rel_le (K : Fld) [NumberField K] (m : K[X]) (m0 : m ≠ 0) {p : ℕ} (hp : p.Prime) {ζ : Qb}
    (hζ : aeval ζ m = 0) (z1 : ζ ^ p = 1) (z2 : ζ ≠ 1) : (Gal (cyc p)).relIndex (Gal K) ≤ m.natDegree := by
  have := Fact.mk hp
  have pr : IsPrimitiveRoot ζ p := (orderOf_eq_prime z1 z2) ▸ IsPrimitiveRoot.orderOf ζ
  have fix : ∀ g : G, g ζ = ζ → g ∈ Gal (cyc p) := fun g hg => by
    have : cyc p ≤ IntermediateField.fixedField (Subgroup.zpowers g) := IntermediateField.adjoin_le_iff.2
      fun z hz => by
        have := NeZero.mk hp.ne_zero
        obtain ⟨i, -, rfl⟩ := pr.eq_pow_of_pow_eq_one hz
        refine pow_mem ((IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_) i
        exact (Subgroup.zpowers_le (H := MulAction.stabilizer G ζ)).2 hg hf
    exact fun x => (IntermediateField.mem_fixedField_iff _ _).1 (this x.2) g (Subgroup.mem_zpowers g)
  have rt : ∀ g : Gal K, g.1 ζ ∈ (m.aroots Qb).toFinset := fun g => by
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨m0, ?_⟩
    let f : Qb →ₐ[K] Qb := { g.1.toRingEquiv.toRingHom with commutes' := fun x => g.2 x }
    exact (aeval_algHom_apply f ζ m).trans (by rw [hζ, map_zero])
  let F : Gal K ⧸ (Gal (cyc p)).subgroupOf (Gal K) → (m.aroots Qb).toFinset := fun c => ⟨_, rt c.out⟩
  have Fi : Function.Injective F := fun c c' h => by
    rw [← c.out_eq, ← c'.out_eq]
    refine Quotient.sound (QuotientGroup.leftRel_apply.2 (Subgroup.mem_subgroupOf.2 (fix _ ?_)))
    have h' : (c.out : G) ζ = (c'.out : G) ζ := congrArg Subtype.val h
    simp [← h']
  calc _ ≤ Nat.card (m.aroots Qb).toFinset := Nat.card_le_card_of_injective F Fi
    _ ≤ m.natDegree := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

theorem tors_mat (K : Fld) [NumberField K] (N : ℕ) (β : Matrix (Fin N) (Fin N) K) {p : ℕ} (hp : p.Prime)
    (b1 : β ^ p = 1) (b2 : β ≠ 1) : (Gal (cyc p)).relIndex (Gal K) ≤ N := by
  have : Nonempty (Fin N) := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · exact absurd (Subsingleton.elim _ _) b2
    · exact ⟨⟨0, h⟩⟩
  have hi : IsIntegral K β := Algebra.IsIntegral.isIntegral _
  set m := minpoly K β with hm
  have md : m.natDegree ≤ N := by
    have := natDegree_le_of_dvd (minpoly.dvd K β (Matrix.aeval_self_charpoly β)) (Matrix.charpoly_monic β).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have mm : m.Monic := minpoly.monic hi
  have dv : m ∣ X ^ p - 1 := minpoly.dvd K β (by simp [b1])
  have sp : (X ^ p - 1 : K[X]).Separable := by
    have := separable_X_pow_sub_C (n := p) (1 : K) (by exact_mod_cast hp.ne_zero) one_ne_zero
    simpa using this
  have ms : (m.map (algebraMap K Qb)).Separable := (sp.of_dvd dv).map
  have nd : (m.map (algebraMap K Qb)).roots.Nodup := nodup_roots ms
  have cr : Multiset.card (m.map (algebraMap K Qb)).roots = m.natDegree := by
    rw [← natDegree_map (p := m) (algebraMap K Qb)]
    exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
  have dp : 0 < m.natDegree := minpoly.natDegree_pos hi
  obtain ⟨ζ, h1, h2⟩ : ∃ ζ ∈ (m.map (algebraMap K Qb)).roots, ζ ≠ 1 := by
    by_contra hc
    push Not at hc
    have c1 : m.natDegree ≤ 1 := by
      rw [← cr, ← Multiset.toFinset_card_of_nodup nd]
      exact Finset.card_le_one.2 fun a ha b hb => by
        rw [hc a (Multiset.mem_toFinset.1 ha), hc b (Multiset.mem_toFinset.1 hb)]
    have c2 : m.natDegree = 1 := le_antisymm c1 dp
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (cr.symm ▸ dp)
    have hz1 := hc z hz
    subst hz1
    have e := mm.eq_X_add_C c2
    have r1 := (mem_roots'.1 hz).2
    rw [e] at r1
    have r2 : (1 : Qb) + algebraMap K Qb (m.coeff 0) = 0 := by
      simpa [IsRoot] using r1
    have a1 : m.coeff 0 = -1 := (algebraMap K Qb).injective (by
      rw [map_neg, map_one]; linear_combination r2)
    have := minpoly.aeval K β
    rw [← hm, e, a1] at this
    rw [map_add, aeval_X, aeval_C, map_neg, map_one] at this
    exact b2 (add_neg_eq_zero.1 this)
  have r := (mem_roots'.1 h1).2
  have hζ : aeval ζ m = 0 := by
    rwa [IsRoot, eval_map_algebraMap] at r
  have z1 : ζ ^ p = 1 := by
    have := aeval_eq_zero_of_dvd_aeval_eq_zero dv hζ
    simpa [sub_eq_zero] using this
  exact (rel_le K m mm.ne_zero hp hζ z1 h2).trans md
end AutomorphyLifting.U.OpenTorsionFreeLevel
end
end
section

open scoped Matrix Classical NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG FixesSphericalVector)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (IsIrreducibleSubrepresentation rationalUnitaryInclusion)
open scoped UnitaryBaseChange SimpleTraceFormula TR LocalHarmonicAnalysis
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.U.OpenTorsionFreeLevel
open _root_.TameTaylorWilesSystems hiding Aut
variable {K : Fld} [NumberField K] [IsCMField K] {n : ℕ}

theorem goodPlace_iff_conj_ne (hd : PolarisedDeformation.Fd K) (w : TameTaylorWilesSystems.Pl K) : TameTaylorWilesSystems.Gd (PolarisedDeformation.kp K) ∅ w ↔ cP w ≠ w := by
  obtain ⟨-, -, ex, -, sp, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict K hd
  constructor
  · intro h
    obtain ⟨P, o⟩ := ex w
    exact (sp w P o).1 (h P o).2
  · intro h P o
    exact ⟨fun _ hP => absurd hP (Finset.notMem_empty _), (sp w P o).2 h⟩

theorem ap_iff (hd : PolarisedDeformation.Fd K) (w w' : TameTaylorWilesSystems.Pl K) : Apart (PolarisedDeformation.kp K) w w' ↔ w' ≠ w ∧ w' ≠ cP w := by
  obtain ⟨-, -, ex, sm, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict K hd
  constructor
  · intro h
    obtain ⟨P, o⟩ := ex w
    obtain ⟨P', o'⟩ := ex w'
    have := h P P' o o'
    rw [sm w w' P P' o o'] at this
    exact not_or.1 this
  · intro h P P' o o' e
    exact ((sm w w' P P' o o').1 e).elim h.1 h.2

variable (q : HermitianMatrixFrame (A0 K n))
theorem localInclusion_eq_of_split {w : TameTaylorWilesSystems.Pl K} (hw : cP w ≠ w) : iV q w = jG q hw := dif_pos hw

theorem continuous_localProjection (w : TameTaylorWilesSystems.Pl K) : Continuous (pG q w) :=
  (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ _).comp (q.e.continuous.comp continuous_subtype_val)

theorem rationalUnitary_isLattice : UnitaryBaseChange.CocompactLatticeForms.Lat (rationalUnitaryInclusion (E := K) (𝔅 := StandardMatrixAlgebra K (n + 1))) :=
  UnitaryBaseChange.CocompactLatticeForms.lat (A0 K n) n.succ_pos fun _ _ => rfl

theorem exists_finite_doubleCoset_representatives (SA : UnitaryBaseChange.SoftAt (A0 K n)) : ∃ X : Finset (FiniteAdelicUnitaryGroup K n), ∀ x, ∃ δ ∈ RationalUnitarySubgroup K n, ∃ y ∈ X, ∃ u ∈ U1 q, x = δ * y * u := by
  let s := UnitaryBaseChange.CocompactLatticeForms.dcS (rationalUnitaryInclusion (E := K) (𝔅 := StandardMatrixAlgebra K (n + 1))) (U1 q)
  have F : Finite (Quotient s) := (rationalUnitary_isLattice (K := K) (n := n)).finite_doubleCoset_quotient (UnitaryTraceFormula.UnitaryOrbitalIntegral.U1_open q SA)
  have := Fintype.ofFinite (Quotient s)
  refine ⟨Finset.univ.image fun c : Quotient s => Quotient.out c, fun x => ?_⟩
  obtain ⟨γ, u, hu, e⟩ : s.r (Quotient.mk s x).out x := Quotient.exact (Quotient.out_eq (Quotient.mk s x))
  exact ⟨rationalUnitaryInclusion γ, ⟨γ, rfl⟩, _, Finset.mem_image_of_mem _ (Finset.mem_univ (Quotient.mk s x)), u, hu, e⟩

theorem fin_gen {H Γ : Type} [Group H] [Group Γ] (j : Γ →* H) (U : Subgroup H) (x : H)
    (F : Finite {γ : Γ // x⁻¹⁻¹ * j γ * x⁻¹ ∈ U}) : Finite ↥(U ⊓ j.range.map (MulAut.conj x).toMonoidHom) := by
  have e : ∀ γ, (MulAut.conj x).toMonoidHom (j γ) = x⁻¹⁻¹ * j γ * x⁻¹ := fun γ => by
    rw [inv_inv]; rfl
  refine Finite.of_surjective (fun γ : {γ : Γ // x⁻¹⁻¹ * j γ * x⁻¹ ∈ U} => (⟨x⁻¹⁻¹ * j γ.1 * x⁻¹,
    Subgroup.mem_inf.2 ⟨γ.2, Subgroup.mem_map.2 ⟨j γ.1, ⟨γ.1, rfl⟩, e _⟩⟩⟩ :
    ↥(U ⊓ j.range.map (MulAut.conj x).toMonoidHom))) ?_
  rintro ⟨y, hy⟩
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hy
  obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := Subgroup.mem_map.1 h2
  rw [e] at h1
  exact ⟨⟨γ, h1⟩, Subtype.ext (e γ).symm⟩

theorem fin0 (SA : UnitaryBaseChange.SoftAt (A0 K n)) (x : FiniteAdelicUnitaryGroup K n) : Finite ↥(U1 q ⊓ (RationalUnitarySubgroup K n).map (MulAut.conj x).toMonoidHom) :=
  fin_gen _ _ x ((rationalUnitary_isLattice (K := K) (n := n)).stab (UnitaryTraceFormula.UnitaryOrbitalIntegral.U1_cpt q SA) x⁻¹)

theorem relIndex_cyclotomic_le_of_orderOf_prime (δ : FiniteAdelicUnitaryGroup K n) (hδ : δ ∈ RationalUnitarySubgroup K n) (p : ℕ) (hp : p.Prime) (ho : orderOf δ = p) :
    (Gal (cyc p)).relIndex (Gal K) ≤ n + 1 := by
  obtain ⟨γ, rfl⟩ := hδ
  rw [orderOf_injective _ (rationalUnitary_isLattice (K := K) (n := n)).inj] at ho
  refine tors_mat K (n + 1) γ.1.val hp ?_ fun e => ?_
  · have : γ ^ p = 1 := ho ▸ pow_orderOf_eq_one γ
    have := congrArg (fun y : UnitaryBaseChange.UnitarySubgroupOfUnits (StandardMatrixAlgebra K (n + 1)) => y.1.val) this
    simpa using this
  · have : γ = 1 := Subtype.ext (Units.ext e)
    rw [this, orderOf_one] at ho
    exact hp.one_lt.ne ho

theorem isOpen_level_inf_congruence (Q : Finset (TameTaylorWilesSystems.Pl K)) (m : TameTaylorWilesSystems.Pl K → ℕ) (SA : UnitaryBaseChange.SoftAt (A0 K n)) :
    IsOpen ((U1 q ⊓ ⨅ w ∈ Q, (PrincipalCongruenceSubgroup₅ w (n + 1) (m w)).comap (pV q w) : Subgroup (FiniteAdelicUnitaryGroup K n)) : Set (FiniteAdelicUnitaryGroup K n)) := by
  have e : ((U1 q ⊓ ⨅ w ∈ Q, (PrincipalCongruenceSubgroup₅ w (n + 1) (m w)).comap (pV q w) : Subgroup (FiniteAdelicUnitaryGroup K n)) : Set (FiniteAdelicUnitaryGroup K n)) =
      (U1 q : Set (FiniteAdelicUnitaryGroup K n)) ∩ ⋂ w ∈ Q, (pV q w) ⁻¹' (PrincipalCongruenceSubgroup₅ w (n + 1) (m w) : Set _) := by
    ext g
    simp
  rw [e]
  exact (UnitaryTraceFormula.UnitaryOrbitalIntegral.U1_open q SA).inter (isOpen_biInter_finset fun w _ =>
    (TameTaylorWilesSystems.UnitaryDatumConstruction₂.isOpen_principalCongruenceSubgroup₂ w (n + 1) (m w)).preimage (continuous_localProjection q w))
end AutomorphyLifting.U.OpenTorsionFreeLevel

namespace AutomorphyLifting.U
open _root_.TameTaylorWilesSystems hiding Aut
open OpenTorsionFreeLevel
theorem soft (h0 : UnitaryTraceFormula.LocalInputs₃) : T.Soft := fun K _ _ n q hd qe => by
  have SA : UnitaryBaseChange.SoftAt (A0 K n) := h0.2.2.2.2.1 K (StandardMatrixAlgebra K (n + 1)) (n + 1) (A0 K n) n.succ_pos
  have G := goodPlace_iff_conj_ne (K := K) hd
  refine ⟨G, ap_iff hd, fun w h a => ?_, fun w w' h _ ha a => ?_, fun w h g a e => ?_, fun w _ u hu => ?_,
    fun w h a ha => ?_, exists_finite_doubleCoset_representatives q SA, fin0 q SA, fun w δ hδ e => ?_, fun δ hδ p hp ho => relIndex_cyclotomic_le_of_orderOf_prime δ hδ p hp ho,
    fun Q m => isOpen_level_inf_congruence q Q m SA, fun g hg => ⟨UnitaryTraceFormula.SmallMatrixCongruences.sph_U1 q hg, fun w hw => UnitaryTraceFormula.SmallMatrixCongruences.sph_one q hg hw⟩⟩
  · rw [localInclusion_eq_of_split q ((G w).1 h)]; exact (UnitaryTraceFormula.SplitPlaceFrame.spl q ((G w).1 h)).pj a
  · obtain ⟨e1, e2⟩ := (ap_iff hd w w').1 ha
    rw [localInclusion_eq_of_split q ((G w).1 h)]; exact UnitaryTraceFormula.SmallMatrixCongruences.pG_jG_eq_one_of_ne q _ e1 e2 a
  · rw [localInclusion_eq_of_split q ((G w).1 h)]; exact ((UnitaryTraceFormula.SplitPlaceFrame.spl q ((G w).1 h)).comm a g e).symm
  · rw [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact (UnitaryTraceFormula.UnitaryOrbitalIntegral.mem_U1 q).1 hu w
  · rw [localInclusion_eq_of_split q ((G w).1 h)]; rw [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃] at ha; exact UnitaryTraceFormula.SmallMatrixCongruences.jG_mem_U1 q _ ha
  · obtain ⟨b, rfl⟩ := hδ
    rw [UnitaryTraceFormula.SmallMatrixCongruences.rat_inj q qe w b e, map_one]

theorem weightsAndFormSpacesExist_of_inputs (h0 : UnitaryTraceFormula.LocalInputs₃) (fr : UnitaryTraceFormula.StandardFrameExistence) (gd : UnitaryTraceFormula.DefiniteGroupStatement) : T.WeightsAndFormSpacesExist := fun K _ _ n => by
  obtain ⟨-, q, qe, -⟩ := fr.1 K n
  refine ⟨q, qe, fun wt hw => ?_⟩
  obtain ⟨lw, hl⟩ := fr.2 K (StandardMatrixAlgebra K (n + 1)) (n + 1) (A0 K n) n.succ_pos (fun i => wt (AutomorphicRepresentationsGL.coE i)) fun i => (hw _).1
  have hl' : ∀ i, lw.a (AutomorphicRepresentationsGL.coE i) = wt (AutomorphicRepresentationsGL.coE i) := fun i => congrFun hl i
  have ha : lw.a = wt := by
    funext τ
    have cx : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
    rcases InfinitePlace.embedding_mk_eq τ with e | e
    · have := hl' ⟨_, cx⟩
      rwa [show AutomorphicRepresentationsGL.coE (⟨_, cx⟩ : AutomorphicRepresentationsGL.CP K) = τ from e] at this
    · have := hl' ⟨_, cx⟩
      rw [show AutomorphicRepresentationsGL.coE (⟨_, cx⟩ : AutomorphicRepresentationsGL.CP K) = ComplexEmbedding.conjugate τ from e] at this
      funext j
      have c1 := lw.cj (ComplexEmbedding.conjugate τ) j
      have c2 := (hw (ComplexEmbedding.conjugate τ)).2 j
      have cc : ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := star_star τ
      rw [cc] at c1 c2
      rw [c1, c2, this]
  obtain ⟨M, i, af, tr⟩ := gd h0 K (n + 1) (StandardMatrixAlgebra K (n + 1)) (A0 K n) q n.succ_pos (fun _ _ => rfl) lw
  exact ⟨lw, ⟨q, qe, M, i, af, tr⟩, ha, rfl⟩
end AutomorphyLifting.U
end
end
section
open scoped Matrix Classical NumberField Topology
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG FixesSphericalVector)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (IsIrreducibleSubrepresentation rationalUnitaryInclusion)
open scoped UnitaryBaseChange SimpleTraceFormula TR LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.U
open _root_.TameTaylorWilesSystems hiding Aut
namespace LocalAveragingEigenvector
variable {K : Fld} [NumberField K] [IsCMField K] {n : ℕ} (q : HermitianMatrixFrame (A0 K n))
theorem localInclusion_eq_of_conj_ne {w : TameTaylorWilesSystems.Pl K} (hw : cP w ≠ w) : iV q w = jG q hw := dif_pos hw
theorem isOpen_of_congruenceSubgroup_le {w : TameTaylorWilesSystems.Pl K} {J : Subgroup (Gv w (n + 1))} {m} (hm : PrincipalCongruenceSubgroup₅ w (n + 1) m ≤ J) : IsOpen (J : Set (Gv w (n + 1))) :=
  Subgroup.isOpen_mono ((A2.principalCongruenceSubgroupGL_le m).trans hm) (SymplecticTransfer.principalCongruenceSubgroupGL_open m)
theorem jc (os : UnitaryTraceFormula.LocalOrbitalIntegralBasics) {w : TameTaylorWilesSystems.Pl K} {J : Subgroup (Gv w (n + 1))} (hJ : J ≤ Kx w (n + 1)) {m}
    (hm : PrincipalCongruenceSubgroup₅ w (n + 1) m ≤ J) : IsCompact (J : Set (Gv w (n + 1))) :=
  IsCompact.of_isClosed_subset (os K w (n + 1)).2.2.1 (Subgroup.isClosed_of_isOpen _ (isOpen_of_congruenceSubgroup_le hm))
    (hJ.trans UnitaryFormTowers.maximalCompact_eq_integralGL₃.le)
theorem isOpen_congruenceSubgroup₈ {w : TameTaylorWilesSystems.Pl K} {m} : IsOpen (PrincipalCongruenceSubgroup₅ w (n + 1) m : Set (Gv w (n + 1))) := isOpen_of_congruenceSubgroup_le le_rfl
variable {M : Rp (FiniteAdelicUnitaryGroup K n)}
theorem lv {Y : Submodule ℂ M.Y} {w : TameTaylorWilesSystems.Pl K} (c : cP w ≠ w) {ρ : Rp (GLv (Fin (n + 1)) w)} (hL : IsSplitLocalComponent q M Y w ρ)
    {J : Subgroup (Gv w (n + 1))} {ψ : Gv w (n + 1) → ℂ} (h : TameTaylorWilesSystems.Iso ρ.π J ψ ≠ ⊥) :
    ∃ v ∈ Y, v ≠ 0 ∧ ∀ k ∈ J, M.π (jG q c k) v = ψ k • v := by
  obtain ⟨x, xI, x0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨-, ir, j, j0, jN, jh⟩ := (UnitaryTraceFormula.SmallMatrixCongruences.localComponent_iff_occurs q c).1 hL
  refine ⟨j x, jN x, fun e => x0 (AutomorphicRepresentationsGL.Loc.inj_of ir j0 (fun g y e => by rw [jh, e, map_zero]) (e.trans (map_zero j).symm)),
    fun k hk => ?_⟩
  have e : ρ.π k x = ψ k • x := by
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 xI k) hk
    simpa [sub_eq_zero] using this
  rw [← jh, e, map_smul]
variable {Y : Submodule ℂ M.Y} {Q : Finset (TameTaylorWilesSystems.Pl K)}
  {J : ∀ w : TameTaylorWilesSystems.Pl K, Subgroup (Gv w (n + 1))} {c : ∀ w : TameTaylorWilesSystems.Pl K, Gv w (n + 1) → ℂ}
theorem st1 (hM : UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M) (hY : IsIrreducibleSubrepresentation M Y) (os : UnitaryTraceFormula.LocalOrbitalIntegralBasics) (hQ : ∀ w ∈ Q, cP w ≠ w) (ap : ∀ w ∈ Q, ∀ w' ∈ Q, w' ≠ w → w' ≠ w ∧ w' ≠ cP w)
    (hc : ∀ w ∈ Q, J w ≤ Kx w (n + 1) ∧ c w 1 = 1 ∧ (∀ x ∈ J w, ∀ y ∈ J w, c w (x * y) = c w x * c w y) ∧
      ∃ m, PrincipalCongruenceSubgroup₅ w (n + 1) m ≤ J w ∧ ∀ x ∈ PrincipalCongruenceSubgroup₅ w (n + 1) m, c w x = 1)
    (hv : ∀ w ∈ Q, ∃ v ∈ Y, v ≠ 0 ∧ ∀ k ∈ J w, M.π (iV q w k) v = c w k • v)
    {y₀} (yY : y₀ ∈ Y) (y0 : y₀ ≠ 0) (P : Set (FiniteAdelicUnitaryGroup K n)) (hP : ∀ g ∈ P, ∀ w ∈ Q, pG q w g = 1)
    (hy : ∀ g ∈ P, M.π g y₀ = y₀) (T : Finset (TameTaylorWilesSystems.Pl K)) (hT : T ⊆ Q) :
    ∃ y ∈ Y, y ≠ 0 ∧ (∀ g ∈ P, M.π g y = y) ∧ ∀ w ∈ T, ∀ k ∈ J w, M.π (iV q w k) y = c w k • y := by
  induction T using Finset.induction_on with
  | empty => exact ⟨y₀, yY, y0, hy, by simp⟩
  | insert w T hw ih =>
    have wQ : w ∈ Q := hT (Finset.mem_insert_self _ _)
    obtain ⟨y, yY, y0, h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hT)
    have cw := hQ w wQ
    obtain ⟨hK, e1, em, m, hm, hk⟩ := hc w wQ
    obtain ⟨v, vY, v0, hv⟩ := hv w wQ
    rw [localInclusion_eq_of_conj_ne q cw] at hv
    obtain ⟨z, zY, z0, z1, z2⟩ := exists_eigenvector_of_level (UnitaryTraceFormula.SplitPlaceFrame.spl q cw) hM hY (jc os hK hm) (c := c w) e1 em
      (by
        filter_upwards [isOpen_congruenceSubgroup₈.mem_nhds (one_mem (PrincipalCongruenceSubgroup₅ w (n + 1) m))] with x hx
        exact hk x hx) vY v0 hv yY y0
    refine ⟨z, zY, z0, fun g hg => ?_, fun w' hw' k hk' => ?_⟩
    · simpa using z2 g 1 (hP g hg w wQ) (by simpa using h1 g hg)
    · by_cases e : w' = w
      · subst e
        rw [localInclusion_eq_of_conj_ne q cw]
        exact z1 k hk'
      · have hT' := Finset.mem_of_mem_insert_of_ne hw' e
        have w'Q : w' ∈ Q := hT (Finset.mem_insert_of_mem hT')
        have a := ap w' w'Q w wQ (Ne.symm e)
        refine z2 _ _ ?_ (h2 w' hT' k hk')
        rw [localInclusion_eq_of_conj_ne q (hQ w' w'Q)]
        exact UnitaryTraceFormula.SmallMatrixCongruences.pG_jG_eq_one_of_ne q _ a.1 a.2 _
theorem st2 (hQ : ∀ w ∈ Q, cP w ≠ w) (ap : ∀ w ∈ Q, ∀ w' ∈ Q, w' ≠ w → w' ≠ w ∧ w' ≠ cP w)
    (hK : ∀ w ∈ Q, J w ≤ Kx w (n + 1)) {y : M.Y} (h1 : ∀ u ∈ U1 q, (∀ w ∈ Q, pG q w u = 1) → M.π u y = y)
    (h2 : ∀ w ∈ Q, ∀ k ∈ J w, M.π (iV q w k) y = c w k • y) (T : Finset (TameTaylorWilesSystems.Pl K)) (hT : T ⊆ Q) :
    ∀ u ∈ U1 q, (∀ w ∈ T, pG q w u ∈ J w) → (∀ w ∈ Q, w ∉ T → pG q w u = 1) →
      M.π u y = (∏ w ∈ T, c w (pG q w u)) • y := by
  induction T using Finset.induction_on with
  | empty =>
    intro u hu _ h
    simpa using h1 u hu fun w a => h w a (by simp)
  | insert w T hw ih =>
    intro u hu hJ h
    have wQ : w ∈ Q := hT (Finset.mem_insert_self _ _)
    have cw := hQ w wQ
    have kJ := hJ w (Finset.mem_insert_self _ _)
    generalize hkd : pG q w u = k at kJ
    have i1 : iV q w k ∈ U1 q := by
      rw [localInclusion_eq_of_conj_ne q cw]
      exact UnitaryTraceFormula.SmallMatrixCongruences.jG_mem_U1 q cw (UnitaryFormTowers.maximalCompact_eq_integralGL₃.le (hK w wQ kJ))
    have pn : ∀ w' ∈ Q, w' ≠ w → pG q w' ((iV q w k)⁻¹ * u) = pG q w' u := fun w' b e => by
      have a := ap w wQ w' b e
      rw [map_mul, map_inv, localInclusion_eq_of_conj_ne q cw, UnitaryTraceFormula.SmallMatrixCongruences.pG_jG_eq_one_of_ne q cw a.1 a.2, inv_one, one_mul]
    have pw : pG q w ((iV q w k)⁻¹ * u) = 1 := by
      rw [map_mul, map_inv, localInclusion_eq_of_conj_ne q cw, (UnitaryTraceFormula.SplitPlaceFrame.spl q cw).pj, hkd, inv_mul_cancel]
    have nT : ∀ w' ∈ T, w' ≠ w := fun w' a e => hw (e ▸ a)
    have e := ih ((Finset.subset_insert _ _).trans hT) _ (mul_mem (inv_mem i1) hu)
      (fun w' a => by
        rw [pn w' (hT (Finset.mem_insert_of_mem a)) (nT w' a)]
        exact hJ w' (Finset.mem_insert_of_mem a))
      (fun w' a b => by
        by_cases e : w' = w
        · rw [e]; exact pw
        · rw [pn w' a e]
          exact h w' a (by simp [e, b]))
    rw [Finset.prod_congr rfl fun w' a => by rw [pn w' (hT (Finset.mem_insert_of_mem a)) (nT w' a)]] at e
    have e3 : M.π (iV q w k) y = c w k • y := h2 w wQ k kJ
    have e4 : u = iV q w k * ((iV q w k)⁻¹ * u) := (mul_inv_cancel_left _ _).symm
    rw [Finset.prod_insert hw, hkd]
    calc M.π u y = M.π (iV q w k) (M.π ((iV q w k)⁻¹ * u) y) := by
          rw [← Module.End.mul_apply, ← map_mul, ← e4]
      _ = _ := by rw [e, map_smul, e3, smul_smul, mul_comm]
end LocalAveragingEigenvector
open LocalAveragingEigenvector in
theorem glob (h0 : UnitaryTraceFormula.LocalInputs₃) : T.Glob := by
  intro l _ K _ _ n ι lw D Y σ Q J η hS hY sY hL hA hI hO
  have os := h0.2.2.1
  have hQ : ∀ w ∈ Q, cP w ≠ w := fun w h => (hS.gd w).1 (hA.1 w h).1
  have ap : ∀ w ∈ Q, ∀ w' ∈ Q, w' ≠ w → w' ≠ w ∧ w' ≠ cP w := fun w a w' b e => (hS.ap w w').1 (hA.2 w a w' b e.symm)
  have Sc : ∀ w ∈ Q ∪ Q.image cP, cP w ∈ Q ∪ Q.image cP := fun w h => by
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      rw [UnitaryTraceFormula.SplitPlaceFrame.conjPlace_conjPlace_eq_self]
      exact Finset.mem_union_left _ hu
  obtain ⟨y₀, yY, y0, hy⟩ := UnitaryTraceFormula.SmallMatrixCongruences.glob D.q os D.tr.1 hY sY (Q ∪ Q.image cP) Sc fun w a b =>
    ⟨σ w, hL w b, hO w b (fun h => a (Finset.mem_union_left _ h)) fun h => a (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨_, h, UnitaryTraceFormula.SplitPlaceFrame.conjPlace_conjPlace_eq_self w⟩))⟩
  obtain ⟨y, yY, y0, h1, h2⟩ := st1 D.q D.tr.1 hY (J := J) (c := fun w g => ι (η w g)) os hQ ap
    (fun w h => by
      obtain ⟨-, hK, e1, em, m, hm, hk⟩ := hA.1 w h
      exact ⟨hK, by simp [e1], fun x hx y hy => by simp [em x hx y hy], m, hm, fun x hx => by simp [hk x hx]⟩)
    (fun w h => by
      rw [localInclusion_eq_of_conj_ne D.q (hQ w h)]
      exact lv D.q (hQ w h) (hL w (hQ w h)) (hI w h)) yY y0 (UnitaryTraceFormula.SmallMatrixCongruences.SphericalVectorFixers D.q ((Q ∪ Q.image cP : Finset _) : Set _))
    (fun g hg w h => hg.elim (fun a => a.2 w (by simp [h])) fun a => UnitaryTraceFormula.SmallMatrixCongruences.sph_one D.q a (hQ w h)) hy Q subset_rfl
  refine ⟨y, yY, y0, fun u hu hJ => ?_⟩
  have := st2 D.q (J := J) (c := fun w g => ι (η w g)) hQ ap (fun w h => (hA.1 w h).2.1) (y := y) (fun u hu h => h1 u (.inl ⟨hu, fun w hw => by
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hw) with a | a
    · exact h w a
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 a
      exact UnitaryTraceFormula.SplitPlaceFrame.component_conjPlace_eq_one₂ D.q (h b hb)⟩)) h2 Q subset_rfl u hu hJ fun w a b => absurd a b
  rw [this, map_prod]
end AutomorphyLifting.U
end
end
section

namespace AutomorphyLifting
theorem unitaryFormsExistOddRank_of_ascent_descent (g0 : GaloisRepresentationExistsOddRank) (I : UnitaryTraceFormula.SpectralInputs) (hS : UnitaryTraceFormula.Seed) (hU : UnitaryTraceFormula.Up) (hD : UnitaryTraceFormula.Down) (hI : UnitaryTraceFormula.UpIrr)
    (hG : UnitaryTraceFormula.GaloisDefiniteAllForms) : UnitaryFormsExistOddRank := by
  obtain ⟨h0, hl, -, -, -, -, -, lr, -, -, fr, -, gd, -⟩ := I
  exact U.asm (U.ne (U.weightsAndFormSpacesExist_of_inputs h0 fr gd) hS hU) (U.soft h0) (U.coef h0) U.span U.loc (U.glob h0)
    (U.gal g0 hD hG hI U.loc lr h0 hl) U.sphericalHeckeEigenvalueIsotypic_holds (U.weightsAndFormSpacesExist_of_inputs h0 fr gd)
end AutomorphyLifting
end
