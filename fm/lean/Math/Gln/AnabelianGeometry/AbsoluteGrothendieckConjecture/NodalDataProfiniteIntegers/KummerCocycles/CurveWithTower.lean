import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.ProfinitePowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.PlaceStabiliserNormaliser

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃ NuA)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ+ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ProfiniteInt₂ˣ} {g : ℕ}

theorem tower_acts_of_maximalUnramifiedTower (hI : IsMaximalUnramifiedTower C ε ι pr y h g) : AbsoluteGrothendieck.ProPCurveIsomorphisms.Acts C.π (C.Φ.comp ι) := hI.2.2.2.2.2.2.2.1

theorem injective_of_maximalUnramifiedTower (hI : IsMaximalUnramifiedTower C ε ι pr y h g) : Function.Injective ι := by
  have := charZero_curve_functionField (C := C)
  obtain ⟨hc, hs, -⟩ := hI.2.2.2.1
  refine (injective_iff_map_eq_one ι).2 fun d hd => ?_
  obtain ⟨γ, rfl⟩ := hs d
  exact AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers.map_eq_one_of_fixes_kernel_field hc fun z => by
    rw [← tower_acts_of_maximalUnramifiedTower hI γ z]
    simp [hd]

theorem geometric_act_functionField_eq_self (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (d : F) (z : C.M) : C.a (ι d) z = z := by
  obtain ⟨-, hs, -⟩ := hI.2.2.2.1
  obtain ⟨γ, rfl⟩ := hs d
  apply (algebraMap C.M (Fx C.π)).injective
  rw [← hI.2.2.2.2.2.2.2.2.1 (ι (C.π γ)) z]
  apply Subtype.ext
  exact (tower_acts_of_maximalUnramifiedTower hI γ _).trans (γ.commutes z)

theorem tower_act_algebraMap_const (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (e : E) (c : Qb p) :
    C.Φ e (algebraMap (Qb p) (Fx C.π) c) = algebraMap (Qb p) (Fx C.π) (pr e c) := by
  rw [algebraMap_tower_const_eq, algebraMap_tower_const_eq, hI.2.2.2.2.2.2.2.2.1, (hI.2.2.2.2.1 e).1 c]

theorem geometric_tower_act_comp_algebraMap (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (d : F) (m : C.M) :
    (C.Φ.comp ι) d (algebraMap C.M (Fx C.π) m) = algebraMap C.M (Fx C.π) m := by
  rw [MonoidHom.comp_apply, hI.2.2.2.2.2.2.2.2.1, geometric_act_functionField_eq_self hI]

theorem stabilizes_comap_iff_exists_lift (hI : IsMaximalUnramifiedTower C ε ι pr y h g) {O1 : ValuationSubring (AlgebraicClosure C.M)} (d : F) :
    stabilizesValuationSubring (C.Φ.comp ι) (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) d ↔
      ∃ δ : GaM C.M, (∀ z, z ∈ O1 ↔ δ z ∈ O1) ∧ C.π δ = d := by
  have := charZero_curve_functionField (C := C)
  obtain ⟨hc, hs, -⟩ := hI.2.2.2.1
  exact stabilises_iff_exists_lift_stabilises hc hs (tower_acts_of_maximalUnramifiedTower hI) rfl d

theorem place_valuationSubring_unique (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (c : J)
    (hN : ∀ d : F, Cyc (d * y c * d⁻¹) = Cyc (y c) → d ∈ Cyc (y c)) {O1 O2 : ValuationSubring (Fx C.π)}
    (h1 : C.IsPlaceWithCyclicStabiliser ι c (y c) O1) (h2 : C.IsPlaceWithCyclicStabiliser ι c (y c) O2) : O1 = O2 := by
  have := charZero_curve_functionField (C := C)
  obtain ⟨hc, -, -⟩ := hI.2.2.2.1
  set ac := C.Φ.comp ι
  obtain ⟨d, hd⟩ := exists_conj_valuationSubring_of_comap_eq hc (tower_acts_of_maximalUnramifiedTower hI) O1 O2 (h1.1.trans h2.1.symm)
  have hcyc : Cyc (d * y c * d⁻¹) = Cyc (y c) := by
    ext z
    rw [mem_cyc_conj_iff₄, ← h1.2, ← h2.2]
    exact (stabilizesValuationSubring_conj_iff ac hd z).symm
  have hd1 : stabilizesValuationSubring ac O1 d := (h1.2 d).2 (hN d hcyc)
  ext z
  obtain ⟨z0, rfl⟩ := (ac d).surjective z
  rw [← hd z0, ← hd1 z0]

theorem normality_property (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (hr : ι.range = pr.ker) (c : J)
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
        rw [hmem (e * ι d * e⁻¹), hker, and_iff_right h0, Subgroup.mem_map_iff_mem (injective_of_maximalUnramifiedTower hI)] at h1
        exact (mv_st C.Φ O e (ι d)).trans h1.symm
    intro z
    have := place_valuationSubring_unique hI c hN hO hP
    exact (SetLike.ext_iff.1 this z).trans (mem_movedValuationSubring_iff C.Φ O e z)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
