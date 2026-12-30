import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualSystems.PowerCoordinates
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)
namespace DualSystemBaseCase
section S
variable {l : ℕ} {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem exists_isDualBasisOfMaps_with_property (hT0 : T0) (hT1 : T1) (hE2 : E2) (hE3 : E3) (hTB : ArtinSchreierPicard.PicardTorsionBasisExists) (hEQ : JacobianPrimaryTorsionStatement.PrimaryTorsionContainsPrufer)
    (hXt : IsConstantFieldExtension₄ l κ F κ F) {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (C : PtL a F → Prop)
    (hmod : ∀ w : PtL a F, IsNonconstantPoint a w → ∃ (w' : PtL a F) (c : ℤ), IsNonconstantPoint a w' ∧ C w' ∧ ∀ y ∈ P0 κ F, pu a w' y = c • pu a w y) :
    ∃ (n : ℕ) (u u' : Fin n → PtL a F) (N : ℕ), IsDualBasisOfMaps a Set.univ Set.univ u u' N ∧ ∀ i, C (u i) := by
  obtain ⟨-, -, hκ, hFb, -, hF, -, -, -⟩ := id hXt
  have := hκ
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  have h2 : ((2 : ℕ) : κ) ≠ 0 := by exact_mod_cast hS.1.1
  obtain ⟨B, hB⟩ := exists_bound_dualSystem_size hTB hEQ hFb hF 2 h2 hS.1
  have hrt : ∀ v : PtL a F, HasCoordsIn₂ Set.univ v := fun _ _ _ _ => ⟨trivial, trivial⟩
  have key : ∀ k, (∃ (n : ℕ) (u u' : Fin n → PtL a F) (N : ℕ), IsDualBasisOfMaps a Set.univ Set.univ u u' N ∧ ∀ i, C (u i)) ∨
      hasPartialDualSystem a C k := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨Fin.elim0, Fin.elim0, 1, one_pos, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      rcases ih with h | ⟨u, u', N, hN, hu, hd⟩
      · exact Or.inl h
      · rcases complete_or_hasPartialDualSystem_succ hT0 hT1 hE2 hE3 hXt hS C hmod u u' N hN hu hd with hall | hps
        · exact Or.inl ⟨k, u, u', N, ⟨hN, fun i => ⟨hrt _, hrt _, (hu i).1, hd i⟩, fun v _ x hx => hall v x hx⟩,
            fun i => (hu i).2⟩
        · exact Or.inr hps
  rcases key (B + 1) with h | ⟨u, u', N, hN, -, hd⟩
  · exact h
  · exact absurd (hB _ u u' N hN hd) (by omega)

end S
end DualSystemBaseCase

theorem B1_of (hT0 : T0) (hT1 : T1) (hE2 : E2) (hE3 : E3) (hTB : ArtinSchreierPicard.PicardTorsionBasisExists) (hX2 : X2) (hEQ : JacobianPrimaryTorsionStatement.PrimaryTorsionContainsPrufer) : B1 := by
  intro l κ F K L _ _ _ _ _ _ _ _ hXt a ε hS T m hT
  obtain ⟨hl, hch, hκ, hFb, hK, hF, hL, hE, hx⟩ := id hXt
  have := hκ; have := hch
  have hXtκ := DualSystemBaseCase.isConstantFieldExtension_base hXt
  let down : ∀ W ∈ T, HPlace κ F := fun W hW => ⟨W.1.comap (algebraMap F L), fun c => by
    rw [ValuationSubring.mem_comap, hx]; exact W.2.1 _, hT W hW⟩
  let T0 : Finset (HPlace κ F) := T.attach.image (fun W => down W.1 W.2)
  have hmem : ∀ W (hW : W ∈ T), down W hW ∈ T0 := fun W hW =>
    Finset.mem_image.mpr ⟨⟨W, hW⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨n, u, u', N, hDb, hC⟩ := DualSystemBaseCase.exists_isDualBasisOfMaps_with_property hT0 hT1 hE2 hE3 hTB hEQ hXtκ hS
    (fun u : PtL a F => ∃ x y : F, HasAffineCoordinates₂ u (x ^ l ^ m) (y ^ l ^ m) ∧ ∀ W ∈ T0, Val W x 0 ∧ Val W y 0)
    (fun w hw => DualSystemBaseCase.exists_point_with_pow_coords_vanishing hE2 hE3 hEQ hl hFb hF hS T0 m w hw)
  have hDbL := hX2 l κ F K L a ε n N u u' (im _ (fun x x' => algebraMap F L x = x')) hXt hS (fun v => rfl) hDb
  refine ⟨n, _, _, N, hDbL, fun i => ?_⟩
  obtain ⟨x, y, ⟨hh, hxy⟩, hv⟩ := hC i
  obtain ⟨h1, e1⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap F L) (hx a) hh
  refine ⟨algebraMap F L x, algebraMap F L y, ?_, ⟨x, rfl⟩, ⟨y, rfl⟩, fun W hW => ?_⟩
  · show HasAffineCoordinates₂ (im _ (fun x x' => algebraMap F L x = x') (u i)) _ _
    rw [hxy, e1]
    obtain ⟨h2, e2⟩ := DualSystemBaseCase.exists_point_some_eq_of_coords_eq h1 (map_pow (algebraMap F L) x _) (map_pow (algebraMap F L) y _)
    exact ⟨h2, e2⟩
  · obtain ⟨s1, s2⟩ := hv _ (hmem W hW)
    have t1 := ConstantExtensionPoints.val_algebraMap_of_comap_eq hx (W := down W hW) (W' := W) rfl s1
    have t2 := ConstantExtensionPoints.val_algebraMap_of_comap_eq hx (W := down W hW) (W' := W) rfl s2
    rw [map_zero] at t1 t2
    exact ⟨t1, t2⟩

end PadicSections.G.LocalCurveModels
