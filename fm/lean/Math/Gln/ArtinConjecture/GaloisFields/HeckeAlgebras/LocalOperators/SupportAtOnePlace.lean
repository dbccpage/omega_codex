import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.LocalLevels
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.TraceFormula
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.GlobalRepresentatives
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.HeckeOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalHeckeFunction
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

def h0f (hh : RamifiedHeckeFunction D c W0) (w : RamanujanSelberg.Pl D.K) : GL (Fin D.N) (w.adicCompletion D.K) → c.O :=
  fun y => hh.h (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y)

theorem local_component_of_mem_Ucg {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) {u : GL (Fin D.N) (w.adicCompletion D.K)}
    (hu : u ∈ Ucg (D := D) w) : ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N u ∈ LocalLevelProductSet D := by
  intro w'
  rcases eq_or_ne w' w with rfl | h
  · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self]; exact ⟨fun _ => hu, fun h => absurd hw h⟩
  · rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h]; exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup, fun _ => rfl⟩

theorem isH0_h0f {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (hh : RamifiedHeckeFunction D c W0) : IsLocalHeckeFunction D c w (h0f hh w) := by
  refine ⟨fun g u u' hu hu' => ?_, ?_⟩
  · unfold h0f
    rw [map_mul, map_mul]
    exact hh.binv _ _ _ (local_component_of_mem_Ucg hw hu) (local_component_of_mem_Ucg hw hu')
  · obtain ⟨R0, hR0⟩ := hh.cpt
    refine ⟨R0.image (atW D w), fun g hg => ?_⟩
    obtain ⟨x, hx, u, hu, u', hu', he⟩ := hR0 _ hg
    refine ⟨atW D w x, Finset.mem_image_of_mem _ hx, atW D w u, (hu w).1 hw, atW D w u', (hu' w).1 hw, ?_⟩
    have h := congrArg (atW D w) he
    rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, map_mul, map_mul] at h
    exact h

theorem cond_of {w : RamanujanSelberg.Pl D.K} {hh : RamifiedHeckeFunction D c W0} (hA : IsSupportedAtPlace₂ hh w) {g : FiniteAdelicGL₁₁ D} (hg : hh.h g ≠ 0) :
    ∀ w', w' ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g ∈ Ucg (D := D) w') ∧
      (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g = 1) :=
  fun w' h' => ⟨fun hin => hA g hg w' h' hin, fun hin => hh.supp g hg w' hin⟩

theorem isLift {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (hh : RamifiedHeckeFunction D c W0) (hA : IsSupportedAtPlace₂ hh w) :
    IsLift w (h0f hh w) hh := by
  intro g
  split_ifs with hc
  · have hu : (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w g))⁻¹ * g ∈ LocalLevelProductSet D := by
      intro w'
      rcases eq_or_ne w' w with rfl | h
      · rw [map_mul, map_inv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self, inv_mul_cancel]
        exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup, fun h => absurd hw h⟩
      · rw [map_mul, map_inv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h, inv_one, one_mul]; exact hc w' h
    have h1 : (1 : FiniteAdelicGL₁₁ D) ∈ LocalLevelProductSet D := one_mem (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D)
    have := hh.binv (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (atW D w g)) 1 _ h1 hu
    rw [one_mul, mul_inv_cancel_left] at this
    exact this
  · by_contra hne
    exact hc (cond_of hA hne)

theorem inv_mul_mem_level_of_local_mem {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) {x g : FiniteAdelicGL₁₁ D}
    (hx : ∀ w', w' ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' x ∈ Ucg (D := D) w') ∧
      (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' x = 1))
    (hg : ∀ w', w' ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g ∈ Ucg (D := D) w') ∧
      (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' g = 1))
    (h : (atW D w x)⁻¹ * atW D w g ∈ Ucg (D := D) w) : x⁻¹ * g ∈ LocalLevelProductSet D := by
  intro w'
  rw [map_mul, map_inv]
  rcases eq_or_ne w' w with rfl | h'
  · exact ⟨fun _ => h, fun h => absurd hw h⟩
  · refine ⟨fun hin => ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_mul_mem₂ (ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_inv_mem₂ ((hx w' h').1 hin)) ((hg w' h').1 hin),
      fun hin => ?_⟩
    rw [(hx w' h').2 hin, (hg w' h').2 hin, inv_one, one_mul]

theorem loc_cond (w : RamanujanSelberg.Pl D.K) (y : GL (Fin D.N) (w.adicCompletion D.K)) :
    ∀ w', w' ≠ w → (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y) ∈ Ucg (D := D) w') ∧
      (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w' → atW D w' (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y) = 1) := fun w' h' => by
  rw [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne h']; exact ⟨fun _ => ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup, fun _ => rfl⟩

theorem loc_scalar {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (hh : RamifiedHeckeFunction D c W0) (hA : IsSupportedAtPlace₂ hh w)
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (K : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (hK : (K : Set (GL (Fin D.N) (w.adicCompletion D.K))) = Ucg (D := D) w) (a : Ql B.p)
    (hact : ActsByH hh w σ a) (T : ArtinGalois.CohomologicalHeckeSystems.Fix σ K →ₗ[ℂ] ArtinGalois.CohomologicalHeckeSystems.Fix σ K)
    (hT : ∀ Rs : Finset (GL (Fin D.N) (w.adicCompletion D.K)), (∀ x ∈ Rs, h0f hh w x ≠ 0) →
        (∀ y, h0f hh w y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ Ucg (D := D) w) →
        ∀ v, (T v : σ.V) = ∑ x ∈ Rs, B.iC ((h0f hh w x : c.O) : Ql B.p) • σ.π x (v : σ.V)) :
    T = algebraMap ℂ (Module.End ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix σ K)) (B.iC a) := by
  obtain ⟨Rs, hRs1, hRs2⟩ := ArtinGaloisProofs.CosetRepsScalarAction.reps_exists 0 0 hh
  have hlift := isLift hw hh hA
  have hval : ∀ x ∈ Rs, hh.h x = h0f hh w (atW D w x) := fun x hx => by
    rw [hlift x, if_pos (cond_of hA (hRs1 x hx))]
  have hinj : Set.InjOn (atW D w) (Rs : Set (FiniteAdelicGL₁₁ D)) := by
    intro x hx x' hx' he
    have hx'' : x⁻¹ * x' ∈ LocalLevelProductSet D := inv_mul_mem_level_of_local_mem hw (cond_of hA (hRs1 x hx)) (cond_of hA (hRs1 x' hx'))
      (by rw [he, inv_mul_cancel]; exact ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup)
    have h1 : x'⁻¹ * x' ∈ LocalLevelProductSet D := by rw [inv_mul_cancel]; exact one_mem (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D)
    exact (hRs2 x' (hRs1 x' hx')).unique ⟨hx, hx''⟩ ⟨hx', h1⟩
  have hR1 : ∀ x ∈ Rs.image (atW D w), h0f hh w x ≠ 0 := by
    intro x hx
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    rw [← hval x0 hx0]; exact hRs1 x0 hx0
  have hR2 : ∀ y, h0f hh w y ≠ 0 → ∃! x, x ∈ Rs.image (atW D w) ∧ x⁻¹ * y ∈ Ucg (D := D) w := by
    intro y hy
    obtain ⟨x0, ⟨hx0, hu⟩, huniq⟩ := hRs2 (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y) hy
    refine ⟨atW D w x0, ⟨Finset.mem_image_of_mem _ hx0, ?_⟩, ?_⟩
    · have := (hu w).1 hw
      rwa [map_mul, map_inv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at this
    · rintro x ⟨hx, hxu⟩
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hx
      have : x1⁻¹ * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y ∈ LocalLevelProductSet D :=
        inv_mul_mem_level_of_local_mem hw (cond_of hA (hRs1 x1 hx1)) (loc_cond w y) (by rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self])
      rw [huniq x1 ⟨hx1, this⟩]
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [hT _ hR1 hR2 v, Finset.sum_image hinj]
  have hv : (v : σ.V) ∈ FixedVectorsOfSet σ (Ucg (D := D) w) := (ArtinGaloisProofs.ProductLevelLocalAction.fixEq σ K _ hK v).2
  have := hact Rs ⟨hRs1, hRs2⟩ (v : σ.V) hv
  rw [Module.algebraMap_end_apply, Submodule.coe_smul, ← this]
  exact Finset.sum_congr rfl fun x hx => by rw [hval x hx]
end ArtinGaloisProofs.LocalHeckeFunction
