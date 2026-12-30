import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.NodalTheorems.ProfiniteSurfaceGroupLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GluingAndThickness

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up largest_proL_quotient_holds Quo IsOpenNormalInExtension)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain (as_cpt)
open AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient (exists_proP_quotient_extension WE_of_proP_quotient isOpen_map_of_continuous_surjective padicComplex_hom_eq_zero_of_mem_proPResidual)
open AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem (tp)
open AbsoluteGrothendieck.ClosedProfiniteNodalTheorem (IsClosedSurfaceGroupExtension₂)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}
  {Γ1 : Subgroup (padicAbsGaloisGroup p)} {E1 : Type} [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1]
  [CompactSpace E1] [T2Space E1] [TotallyDisconnectedSpace E1] {π1 : E1 →* Γ1} {N : Subgroup π.ker} {EU : Subgroup E}
  {Q : EU →* E1} {q : N →* π1.ker}

theorem ex_down (hπ : Continuous π) (hN : IsOpenNormalInExtension p π N) (hQ : Quo p π N EU π1 Q q) {V : Subgroup π.ker}
    (hle : N ≤ V) {ψ : V → ℂ_[p]} {U : Subgroup E} (hU : IsOpen (U : Set E)) (h0 : ψ ≠ 0) (h1 : isContinuousHomToCp p V ψ)
    (h2 : ∀ e ∈ U, ∀ (u : V) (y : π.ker), (y : E) = e * ((u : π.ker) : E) * e⁻¹ →
      ∃ hy : y ∈ V, ψ ⟨y, hy⟩ = L0.chi p (π e) * (π e : padicAbsGaloisGroup p) • ψ u) : W1E p π1 := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := id hQ
  have := as_cpt p hπ
  have := as_cpt p q4
  have : CompactSpace EU := isCompact_iff_compactSpace.1 (EU.isClosed_of_isOpen q1).isCompact
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN.1).isCompact
  let φ : N → ℂ_[p] := fun u => ψ (Subgroup.inclusion hle u)
  have p1 : isContinuousHomToCp p N φ := ⟨h1.1.comp (continuous_subtype_val.subtype_mk _), fun u v => by
    simp only [φ, map_mul, h1.2]⟩
  have hs := q10.2.1
  have e0 : ∀ v w : N, q v = q w → φ v = φ w := fun v w h => by
    have k := padicComplex_hom_eq_zero_of_mem_proPResidual p (N.isClosed_of_isOpen hN.1) hN.1 0 (fun g hg => by simpa using hg) φ p1 (w⁻¹ * v)
      ((mem_proPResidual_iff_map_eq_one q10 (w⁻¹ * v)).2 (by rw [map_mul, map_inv, h, inv_mul_cancel]))
    rw [← mul_inv_cancel_left w v, p1.2, k, add_zero]
  have e1 : ∀ v : N, φ (Function.surjInv hs (q v)) = φ v := fun v => e0 _ _ (Function.surjInv_eq hs _)
  have c1 : Continuous (φ ∘ Function.surjInv hs) := by
    rw [(q10.1.isClosedMap.isQuotientMap q10.1 hs).continuous_iff]
    exact p1.1.congr fun v => (e1 v).symm
  refine ⟨⊤, fun z => φ (Function.surjInv hs z), (U.subgroupOf EU).map Q, isOpen_univ,
    isOpen_map_of_continuous_surjective Q q6 q7 (hU.preimage continuous_subtype_val), fun h => h0 (funext fun v => ?_),
    ⟨c1.comp continuous_subtype_val, fun u v => ?_⟩, ?_⟩
  · have : Finite (π.ker ⧸ N) := N.quotient_finite_of_isOpen hN.1
    have : N.Normal := ⟨fun n hn f => hN.2 f n hn⟩
    let χ : V →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun v => Multiplicative.ofAdd (ψ v)) fun a b => by
      rw [h1.2]; rfl
    have k1 : ψ (v ^ N.index) = N.index • ψ v := map_pow χ _ _
    have k2 : ψ (v ^ N.index) = 0 := (e1 ⟨(v : π.ker) ^ N.index, N.pow_index_mem _⟩).symm.trans
      (congrFun h ⟨q _, Subgroup.mem_top _⟩)
    rw [k2, nsmul_eq_mul, eq_comm, mul_eq_zero] at k1
    exact k1.resolve_left (Nat.cast_ne_zero.2 N.index_ne_zero_of_finite)
  · obtain ⟨u', hu⟩ := hs u
    obtain ⟨v', hv⟩ := hs v
    simp only [Subgroup.coe_mul, ← hu, ← hv, ← map_mul, e1, p1.2]
  · rintro _ ⟨e, he, rfl⟩ u y hy
    obtain ⟨u', hu⟩ := hs u
    obtain ⟨t1, t2⟩ := h2 e he (Subgroup.inclusion hle u') (MulAut.conjNormal (e : E) (u' : π.ker)) rfl
    have e2 : q ⟨_, hN.2 e u' u'.2⟩ = y := by
      rw [PuncturedLineGroup.Cv.quotient_map_conjNormal hQ e u' _ rfl, hu]
      exact Subtype.ext hy.symm
    refine ⟨Subgroup.mem_top _, ?_⟩
    rw [q8]
    simp only [← e2, ← hu, e1]
    exact t2

theorem exists_profinite_quotient_level (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π) (hs : Function.Surjective π)
    {N : Subgroup π.ker} (hN : IsOpen (N : Set π.ker)) :
    ∃ (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1)
      (_ : IsTopologicalGroup E1) (_ : CompactSpace E1) (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1)
      (π1 : E1 →* Γ1) (Q : EU →* E1) (q : N →* π1.ker), Quo p π N EU π1 Q q := by
  obtain ⟨Ω, hΩ, eΩ⟩ := isOpen_induced_iff.1 hN
  obtain ⟨W0, hW0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hΩ (by
      change (1 : π.ker) ∈ Subtype.val ⁻¹' Ω
      rw [eΩ]; exact N.one_mem)
  have := W0.isNormal'
  obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, -, hQ, -⟩ := exists_proP_quotient_extension p hΓ hπ hs hN W0.toSubgroup W0.isOpen
    fun f hf => by
      change f ∈ (N : Set π.ker)
      rw [← eΩ]; exact hW0 hf
  exact ⟨EU, Γ1, E1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, π1, Q, q, hQ⟩
end

theorem ex_h2a (hI : InertiaChiOnH2Iff p) : ProfiniteInertiaChiOnH2Iff p := by
  intro hp Γ E _ _ _ _ _ _ π g α β hB hW
  obtain ⟨hΓ, hπ, hs, -, -⟩ := id hB
  refine ⟨fun ⟨V, ψ, U, hV, hU, h0, h1, h2⟩ => ?_, fun h => ?_⟩
  · obtain ⟨N, hle, hN⟩ := ClosedProfiniteNodalTheorem.exists_le_nml_of_isOpen (π := π) hV
    obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ⟩ := exists_profinite_quotient_level hΓ hπ hs hN.1
    obtain ⟨g1, a, b, k1, k2⟩ := ex_lev hB hW hN hQ
    exact k2.2 ((hI hp Γ1 E1 π1 g1 a b k1).1.1 (ex_down hπ hN hQ hle hU h0 h1 h2))
  · obtain ⟨N, -, hN⟩ := ClosedProfiniteNodalTheorem.exists_le_nml_of_isOpen (π := π) (N := ⊤) isOpen_univ
    obtain ⟨EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ⟩ := exists_profinite_quotient_level hΓ hπ hs hN.1
    obtain ⟨g1, a, b, k1, k2⟩ := ex_lev hB hW hN hQ
    exact ex_up hπ hN.1 hQ ((hI hp Γ1 E1 π1 g1 a b k1).1.2 (k2.1 h))

theorem h2ConditionFromCircles_of_circle_weight (hC : CircleGivesWeightCondition p) : H2ConditionFromCircles p := by
  intro hp Γ E _ _ _ _ _ _ π g α β
  refine ⟨fun ⟨hB, hW, h⟩ => ⟨hB, hW, ?_, h⟩, fun ⟨hB, hW, _, h⟩ => ⟨hB, hW, h⟩⟩
  obtain ⟨N, -, hN, EU, Γ1, E1, _, _, _, _, _, _, π1, Q, q, hQ, hc⟩ := h ⊤ isOpen_univ
  obtain ⟨g1, a, b, k1, k2⟩ := ex_lev hB hW hN hQ
  exact k2.2 (hC hp Γ1 E1 π1 g1 a b k1 hc).2.2.2.2.2.2.1

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.NodalTheorems
