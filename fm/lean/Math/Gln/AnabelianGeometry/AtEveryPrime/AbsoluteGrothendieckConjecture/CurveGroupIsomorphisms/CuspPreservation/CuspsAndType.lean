import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CuspPreservation.CuspsAndType
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CuspPreservation.CuspGroupClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CuspPreservation
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsOpenOuterEquivariant PreservesCuspClasses IsCurveW)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ1 : G1 →* MulAut F} {g n : ℕ} {x : Fin n → F}
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {b : Fin n → Place (Qb p) M}
  {S : Finset (Place (Qb p) M)} {π : GaM M →* F} {a : G1 →* RingAut M} {ε : ℕ → Qb p}

theorem proP_and_exists_surfacePresentation_atEveryPrime (hp : 2 ≤ p) (hX : IsCurveW p ρ1 x g M b S π a ε) (h3 : 3 ≤ 2 * g + n) :
    ProP p F ∧ ∃ (α β : Fin g → F) (y : Fin n → F), (∀ c : Fin n, IsConj (x c) (y c)) ∧ CurveSurfaceGroup.Pre p α β y ∧
      (1 ≤ n → MarkSys p α β y) := by
  obtain ⟨k1, k2, k3⟩ := ProPCurveIsomorphisms.ProPIsomorphismAssembly.grp_eps_cus_of_isCurveW hX
  obtain rfl := hX.1
  obtain ⟨hP, α, β, y, k4, k5, k6⟩ := CurveSurfaceGroup.curveGroupMarkedType_holds_atEveryPrime p hp M (AlgebraicClosure M) F π S ε n b x k1 k2 k3
  exact ⟨hP, α, β, y, k4, k5, fun h => k6 h h3⟩

theorem exists_stable_maximalProcyclic_conj_cusp_atEveryPrime (hp : 2 ≤ p) (hX : IsCurveW p ρ1 x g M b S π a ε) (ho : IsOpen (G1 : Set (padicAbsGaloisGroup p)))
    (h3 : 3 ≤ 2 * g + n) (c : Fin n) : ∃ (y : F) (G3 : Subgroup (padicAbsGaloisGroup p)), IsConj (x c) y ∧ MaxCyc y ∧
      IsOpen (G3 : Set (padicAbsGaloisGroup p)) ∧ G3 ≤ G1 ∧ ∀ τ : G1, (τ : padicAbsGaloisGroup p) ∈ G3 → ConjCyc y (ρ1 τ y) := by
  obtain ⟨G3, H0, ρ3, ρ, α, β, y, s, a1, a2, a3, -, a5, -, -, -, -, -, -, -, a13⟩ :=
    ProPCurveIsomorphisms.cuspSectionOpenSubgroup_holds_atEveryPrime p hp G1 F ρ1 g n x M b S π a ε c hX ho h3
  refine ⟨y c, G3, a2 c, grp_cusp_max_atEveryPrime p hp a3.1.2.2.1 a3.2.1 c, a5.1, a1, fun τ hτ => ?_⟩
  obtain ⟨e, e1, e2, e3⟩ := a5.2.2.2.2 c
  obtain ⟨t, ht⟩ := e3 ⟨τ, hτ⟩
  obtain ⟨-, u, hu⟩ := a13 ⟨τ, hτ⟩ τ rfl
  have k := cyc_conj_eq_cyc_conj (u⁻¹ * t) (MarkedGraphOfGroups.cyc_eq_of_padicPower_unit (u := padicCyclotomicChar (τ : padicAbsGaloisGroup p)) ⟨e, e1, e2, rfl⟩)
  refine ⟨u⁻¹ * t, Eq.trans (congrArg Cyc ?_) k⟩
  rw [hu] at ht
  rw [mul_inv_rev, inv_inv, mul_assoc u⁻¹, mul_assoc u⁻¹, ← mul_assoc _ t⁻¹, ← ht]
  group

theorem exists_cusp_conj_image_of_noNode_atEveryPrime (hp : 2 ≤ p) (hX : IsCurveW p ρ1 x g M b S π a ε) (ho : IsOpen (G1 : Set (padicAbsGaloisGroup p)))
    (h3 : 3 ≤ 2 * g + n) {G1' : Subgroup (padicAbsGaloisGroup p)} {F' : Type} [Group F'] [TopologicalSpace F']
    [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] {ρ1' : G1' →* MulAut F'}
    {n' : ℕ} {x' : Fin n' → F'} {σ : padicAbsGaloisGroup p} {φ : F ≃* F'} (hφ : Continuous φ) (h : IsOpenOuterEquivariant p σ ρ1 ρ1' φ)
    (hN : L0.NoStableNoncuspidalProcyclic p ρ1' x') (c : Fin n) : ∃ (c' : Fin n') (t : F'), Cyc (φ (x c)) = Cyc (t * x' c' * t⁻¹) := by
  obtain ⟨y, G3, k1, k2, k3, k4, k5⟩ := exists_stable_maximalProcyclic_conj_cusp_atEveryPrime hp hX ho h3 c
  obtain ⟨c', t, ht⟩ := exists_cusp_conj_of_stable_procyclic hφ h hN k2 k3 k4 k5
  obtain ⟨s, rfl⟩ := isConj_iff.1 k1
  refine ⟨c', (φ s)⁻¹ * t, ?_⟩
  simpa [mul_assoc] using cyc_conj_eq_cyc_conj (φ s)⁻¹ ht

end
variable (p)

theorem isoPreservesCuspClasses_holds_atEveryPrime : IsoPreservesCuspClassesAtEveryPrime p := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε G1' F' _ _ _ _ _ _ ρ1' g' n' x' M' _ _ _ _ _ b' S' π' a' ε'
    σ φ hX hX' ho ho' h3 h3' hφ hG
  have hψ := MarkedGraphOfGroups.as_symm_cont φ hφ
  obtain ⟨hP, α, β, y, k1, k2, k3⟩ := proP_and_exists_surfacePresentation_atEveryPrime hp hX h3
  obtain ⟨hP', α', β', y', k1', k2', k3'⟩ := proP_and_exists_surfacePresentation_atEveryPrime hp hX' h3'
  have hc := card_characters_eq_of_continuous_mulEquiv (p := p) φ hφ hψ
  have hp1 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases n with _ | n <;> rcases n' with _ | n'
  · rw [card_characters_surfaceGroup k2, card_characters_surfaceGroup k2'] at hc
    have := Nat.pow_right_injective hp1 hc
    exact ⟨⟨fun c => c.elim0, fun c => c.elim0⟩, rfl, by omega⟩
  · exact (closedSurfaceGroup_not_freeProP k2 (by omega) (CrossedProductExtension.InertiaSection.freeP_top_of_markSys p (k3' (by omega))) φ hψ).elim
  · exact (closedSurfaceGroup_not_freeProP k2' (by omega) (CrossedProductExtension.InertiaSection.freeP_top_of_markSys p (k3 (by omega))) φ.symm hφ).elim
  · have hN := SmoothCurveNoNode.smoothCurveGroupNoNode_holds_atEveryPrime p (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂_atEveryPrime p) hp
    have n1 := hN G1 F ρ1 g _ x ho (by omega) h3
      ((ProPCurveIsomorphisms.isCurve1_iff p ρ1 x g).2 ⟨M, _, _, _, _, _, b, S, π, a, ε, hX⟩)
    have n2 := hN G1' F' ρ1' g' _ x' ho' (by omega) h3'
      ((ProPCurveIsomorphisms.isCurve1_iff p ρ1' x' g').2 ⟨M', _, _, _, _, _, b', S', π', a', ε', hX'⟩)
    have q := exists_cusp_conj_image_of_noNode_atEveryPrime hp hX ho h3 hφ hG n2
    have q' := exists_cusp_conj_image_of_noNode_atEveryPrime hp hX' ho' h3' hψ (germMorphism_symm hG) n1
    have e := le_antisymm (cusp_count_le_of_cusp_groups_conj_atEveryPrime hp hP (k3 (by omega)) k1 hφ q) (cusp_count_le_of_cusp_groups_conj_atEveryPrime hp hP' (k3' (by omega)) k1' hψ q')
    rw [gr_mark_count p α β y (k3 (by omega)), gr_mark_count p α' β' y' (k3' (by omega))] at hc
    have := Nat.pow_right_injective hp1 hc
    exact ⟨keepsCuspClasses_of_both_directions hφ q q', e, by omega⟩

end

end AbsoluteGrothendieck.CurveGroupIsomorphisms.CuspPreservation
