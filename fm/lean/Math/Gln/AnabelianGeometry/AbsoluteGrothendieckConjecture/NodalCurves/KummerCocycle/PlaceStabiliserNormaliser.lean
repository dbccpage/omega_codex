import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.CuspPlace

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ℤ_[p]ˣ} {g : ℕ}

theorem place_stabiliser_iff_mem_normalizer (hI : C.IsCurveGaloisGroup ε ι pr y h g) (hr : ι.range = pr.ker) (c : J)
    (hN : ∀ d : F, Cyc (d * y c * d⁻¹) = Cyc (y c) → d ∈ Cyc (y c)) {O : ValuationSubring (Fx C.π)}
    (hO : C.IsPlaceWithCyclicStabiliser ι c (y c) O) (e : E) :
    C.KeepsValuationSubring O e ↔ e ∈ Subgroup.normalizer ((Cyc (y c)).map ι : Set E) := by
  have hmem : ∀ x : E, x ∈ (Cyc (y c)).map ι ↔ x ∈ pr.ker ∧ stabilizesValuationSubring C.Φ O x := by
    intro x
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨hr ▸ ⟨d, rfl⟩, (hO.2 d).2 hd⟩
    · rintro ⟨h1, h2⟩
      rw [← hr] at h1
      obtain ⟨d, rfl⟩ := h1
      exact ⟨d, (hO.2 d).1 h2, rfl⟩
  have hker : ∀ x : E, e * x * e⁻¹ ∈ pr.ker ↔ x ∈ pr.ker := fun x =>
    (MonoidHom.normal_ker pr).mem_comm_iff.trans (by simp)
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro he x
    have h1 := stabilizesValuationSubring_conj_iff C.Φ (O1 := O) (O2 := O) he (e * x * e⁻¹)
    rw [show e⁻¹ * (e * x * e⁻¹) * e = x by group] at h1
    rw [hmem, hmem, hker, h1]
  · intro he
    have hP : C.IsPlaceWithCyclicStabiliser ι c (y c) (movedValuationSubring C.Φ O e) := by
      refine ⟨?_, fun d => ?_⟩
      · ext m
        rw [ValuationSubring.mem_comap, mem_movedValuationSubring_iff, hI.2.2.2.2.2.2.2.2.1, ← ValuationSubring.mem_comap, hO.1]
        exact ((hI.2.2.2.2.1 e).2 c m).symm
      · have h0 : ι d ∈ pr.ker := hr ▸ ⟨d, rfl⟩
        have h1 := he (ι d)
        rw [hmem (e * ι d * e⁻¹), hker, and_iff_right h0, Subgroup.mem_map_iff_mem (curveTower_inclusion_injective hI)] at h1
        exact (mv_st C.Φ O e (ι d)).trans h1.symm
    intro z
    have := cusp_place_unique hI c hN hO hP
    exact (SetLike.ext_iff.1 this z).trans (mem_movedValuationSubring_iff C.Φ O e z)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
