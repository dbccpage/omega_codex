import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueIsomorphism.Statements

noncomputable section

namespace PadicSections
namespace G

open B

set_option maxHeartbeats 1000000 in
theorem layerResidueFieldIso_of_galois_of_averaging (hGal : GaloisLayerResidueSurjective) (hAvg : ResidueAveraging)
    (hCore : OpenNormalCore) : LayerResidueFieldIso := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfg S hC hG O hO hIn W hW hSt
  intro Sb hCb hin ρ hρc hρs hcomp X hX h
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  let _ : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  set N := IntermediateField.fixedField X with hNdef
  set w := W.comap N.val.toRingHom with hwdef
  let ψ₀ : IsLocalRing.ResidueField w →+* IsLocalRing.ResidueField W :=
    grdOneResHom N.val.toRingHom w W (fun _ => Iff.rfl)
  let ψ : IsLocalRing.ResidueField w →+* AlgebraicClosure (IsLocalRing.ResidueField W) :=
    (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp ψ₀
  have hψ : ∀ a : w, ψ (IsLocalRing.residue w a) = grdOneRed W ⟨N.val a, a.2⟩ := by
    intro a
    show algebraMap _ _ (ψ₀ (IsLocalRing.residue w a)) = _
    have := grdOneLoc_isLocalHom N.val.toRingHom w W (fun _ => Iff.rfl)
    unfold ψ₀ grdOneResHom
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  have hmemT : ∀ x : IsLocalRing.ResidueField w, ψ x ∈ twT (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l
      (Set.range Sb) := by
    intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    rw [hψ]
    exact hin ⟨N.val a, a.2⟩
  let ψT := ψ.codRestrict (twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
    (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) hmemT
  have hψT : ∀ a : w, ψT (IsLocalRing.residue w a) = ⟨_, hin ⟨N.val a, a.2⟩⟩ := by
    intro a
    exact Subtype.ext (hψ a)
  have hfix : ∀ x, ψT x ∈ IntermediateField.fixedField (X.comap ρ) := by
    intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have haN : ∀ σ ∈ X, σ (N.val a) = N.val a := (IntermediateField.mem_fixedField_iff _ _).1 (a : N).2
    have e1 : ρ τ (N.val a) = N.val a := haN (ρ τ) hτ
    have hh : ρ τ (N.val a) ∈ W := by rw [e1]; exact a.2
    have hc := hcomp τ ⟨N.val a, a.2⟩ hh
    rw [hψT]
    apply Subtype.ext
    rw [hc]
    show grdOneRed W ⟨ρ τ (N.val a), hh⟩ = grdOneRed W ⟨N.val a, a.2⟩
    congr 2
  let ψF := ψT.codRestrict (IntermediateField.fixedField (X.comap ρ)) hfix
  have hinj : Function.Injective ψF := ψF.injective
  have hsurj : Function.Surjective ψF := by
    intro yb
    obtain ⟨H, hHo, hHn, hHX⟩ := hCore k₁ L A l (Set.range S) X hX
    have hyH : (yb : twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
        (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) ∈
        IntermediateField.fixedField (H.comap ρ) :=
      IntermediateField.fixedField_antitone (Subgroup.comap_mono hHX) yb.2
    obtain ⟨a, haH, hared⟩ := hGal hTr hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn W hW hSt Sb
      hCb hin ρ hρc hρs hcomp H hHo hHn _ hyH
    obtain ⟨a', ha'X, ha'red⟩ := hAvg hTr hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn W hW hSt
      Sb hCb hin ρ hρc hρs hcomp X H hX hHo hHn hHX a haH (by rw [hared]; exact yb.2)
    let a'' : w := ⟨⟨a', ha'X⟩, a'.2⟩
    refine ⟨IsLocalRing.residue w a'', Subtype.ext (Subtype.ext ?_)⟩
    show ψ (IsLocalRing.residue w a'') = _
    rw [hψ]
    have e2 : grdOneRed W ⟨N.val (a'' : N), a''.2⟩ = grdOneRed W a' := rfl
    rw [e2, ha'red]
    exact congrArg Subtype.val hared
  let _ := (grdOneResHom (grdOneIota (k₁ := k₁) N) O w h).toAlgebra
  let _ := (grdOneIota (k₁ := IsLocalRing.ResidueField O)
    (IntermediateField.fixedField (X.comap ρ))).toAlgebra
  let f : IsLocalRing.ResidueField w →ₐ[IsLocalRing.ResidueField O]
      IntermediateField.fixedField (X.comap ρ) :=
    { toRingHom := ψF
      commutes' := by
        intro r
        obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
        apply Subtype.ext
        apply Subtype.ext
        have h1 : grdOneResHom (grdOneIota (k₁ := k₁) N) O w h (IsLocalRing.residue O c) =
            IsLocalRing.residue w (grdOneLoc _ O w h c) := by
          unfold grdOneResHom
          have := grdOneLoc_isLocalHom (grdOneIota (k₁ := k₁) N) O w h
          exact IsLocalRing.ResidueField.map_residue _ _
        have h2 : constantResidueToBaseResidue hW (IsLocalRing.residue O c) = IsLocalRing.residue (towerRingComapBase W)
            (grdOneLoc (algebraMap k₁ L) O (towerRingComapBase W) (valuationLiesOverAlong_towerRingComapBase hW) c) := by
          unfold constantResidueToBaseResidue grdOneResHom
          have := grdOneLoc_isLocalHom (algebraMap k₁ L) O (towerRingComapBase W) (valuationLiesOverAlong_towerRingComapBase hW)
          exact IsLocalRing.ResidueField.map_residue _ _
        have h3 : ∀ y, grdOneLM W (IsLocalRing.residue (towerRingComapBase W) y) = IsLocalRing.residue W
            (grdOneLoc (algebraMap L (twT k₁ L A l (Set.range S))) (towerRingComapBase W) W (fun _ => Iff.rfl) y) := by
          intro y
          unfold grdOneLM grdOneResHom
          have := grdOneLoc_isLocalHom (algebraMap L (twT k₁ L A l (Set.range S))) (towerRingComapBase W) W
            (fun _ => Iff.rfl)
          exact IsLocalRing.ResidueField.map_residue _ _
        show ψ (grdOneResHom (grdOneIota (k₁ := k₁) N) O w h (IsLocalRing.residue O c)) =
          baseResidueToAlgebraicClosure W (constantResidueToBaseResidue hW (IsLocalRing.residue O c))
        rw [h1, hψ]
        unfold baseResidueToAlgebraicClosure
        rw [RingHom.comp_apply, h2, h3]
        rfl }
  exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

end G
end PadicSections
