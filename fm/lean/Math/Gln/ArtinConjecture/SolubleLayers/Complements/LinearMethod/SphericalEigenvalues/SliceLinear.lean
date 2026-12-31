import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.SliceTower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.TowerHypothesis
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.SlicedTower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.GenericPoint
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.SliceLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.SliceInterpolation
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Tower
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies
open Fam
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p}

theorem SliceLimitForms.exists_layers (M : Model G B) {b} (S : ArtinGalois.Fam.Slice G.axis b) : ∃ X : Z.Family B.toZ M.S.K S.Λ,
    G.IsPushedForwardFamily (S := M.S) X S.s {x | S.IsFiniteOrderSlicePoint x} ∧ IsLayer (D := M.setting) X X ∧ ∀ L, Z.Reached M.S L → ∃ Y, IsLayer (D := M.setting) (L := L) X Y := by
  have : IsIso B := M.isIso
  obtain ⟨cyc, N, fits, eK, eS, -, inv⟩ := ArtinGalois.ReachedChainsBrauerSetting.brSetC_holds M.toMain
  obtain ⟨T⟩ := Partner.towC J _ c _ _ _ _ G.axis b S B.toZ G.seed cyc ⟨_, G.isOmega₂⟩ N fits
  have sl := Partner.slicedC J _ c _ _ _ _ G.axis b S B.toZ G.seed cyc ⟨_, G.isOmega₂⟩ N fits T
  obtain ⟨X, rank, lv, pts, π, H, pol, sl₀⟩ : ∃ X : Z.Family B.toZ M.S.K S.Λ, X.N = J.p ∧ X.S₀ = M.S.pR ∧ X.pts = T.X0.pts ∧ X.π = T.X0.π ∧
      X.H = T.X0.H ∧ X.Polarised M.S.c ∧ ArtinGalois.ZZ.Sliced X := by
    rw [eK, eS]; exact ⟨T.X0, T.base.rank, T.base.level, rfl, rfl, rfl, T.polarised0 _ inv, sl.1⟩
  have up (L) (h : Z.Reached M.S L) : ∃ Y, IsLayer (D := M.setting) (L := L) X Y := by
    obtain ⟨R, rfl⟩ := ArtinGalois.ReachedChainsBrauerSetting.reachedChainsCompare_holds M.toMain L h
    obtain ⟨⟨d, hd, e⟩, bc, rank, lv, roots⟩ := T.isBaseChangeFamily_fam R
    rw [← pts] at e
    rw [← π] at bc
    rw [← H, ← eS, ← (Subgroup.ext M.fits.K : M.S.K.toSubgroup = ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D)] at roots
    exact ⟨T.fam R, rank, lv.trans eS.symm, fun x h => ((e x).1 h).1, ⟨d, hd, fun x m n => ⟨(e x).2 ⟨m, n⟩, bc x ((e x).2 ⟨m, n⟩)⟩⟩, roots,
      fun a b => T.polarised R _ ⟨inv, a, b⟩, interpolates_of_sliced (B := B) Partner.z82 (sl.2 R)⟩
  obtain ⟨d, hd, bc⟩ := (up _ (Z.reached_K _)).choose_spec.bc
  refine ⟨X, ⟨rank, lv, pts ▸ T.base.pts, pts ▸ π ▸ T.base.forms, fun v w n => H ▸ T.base.H v w (by rwa [T.base.level, ← eS])⟩,
    ⟨rank, lv, subset_rfl, ⟨d, hd, fun x m n => ⟨m, (bc x m n).2.mono fun _ h => ⟨le_rfl, h.frob.mono fun v ⟨a, e, _⟩ => ⟨a, e, ?_⟩⟩⟩⟩,
      fun w _ k _ j a e => ?_, fun _ _ => pol, interpolates_of_sliced (B := B) Partner.z82 sl₀⟩, up⟩
  · rw [Nat.div_self (Nat.pos_of_ne_zero (Nat.div_ne_zero_iff.1 (h.deg_ne_zero v)).1)]; simpa using e
  · rw [Nat.div_self (w.resDeg_pos _)]; simpa using e

variable (B) in
theorem sliceLin (hF : Main.FamilyTheorems) (Δ : Main.Data J) (c) (G : Main.Ground Δ c) (M : Model G B) : ∃ h : G.fam.HeckeRingScalarExtension, h ≠ 0 ∧
    ∀ b (S : ArtinGalois.Fam.Slice G.axis b), S.s h ≠ 0 → ∃ Sl : ArtinGalois.Fam.Slice G.axis b, (∀ t, Sl.s t = 0 → S.s t = 0) ∧ ∀ [IsLocalRing Sl.Λ],
      ∃ T : Tower M.setting Sl.Λ, G.IsPushedForwardFamily (S := M.S) (T.fam _ (Z.reached_K _)) Sl.s {x | Sl.IsFiniteOrderSlicePoint x} := by
  obtain ⟨h, h0, gen⟩ := exists_generic hF M
  refine ⟨h, h0, fun b S₀ ne => ?_⟩
  obtain ⟨S, sm, ker⟩ := exists_small hF Partner.moreF S₀
  refine ⟨S, ker, @fun _ => ?_⟩
  obtain ⟨X, fake, base, up⟩ := SliceLimitForms.exists_layers M S
  have l := SliceLimitForms.lims M hF sm fake
  refine (SliceLimitForms.exists_tower (D := M.setting) X base up l fun f hf => ?_).imp fun T e => by subst e; exact fake
  obtain ⟨a, ha, l⟩ := l
  obtain ⟨d, hd, g⟩ := gen b S (mt (ker h) ne) X fake f hf
  refine ⟨_, mul_mem ha (mem_nonZeroDivisors_of_ne_zero hd), fun x m n => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at n
  obtain ⟨y, -, l⟩ := l x m n.1
  exact g x m n.2 y.C (fake.level ▸ l)

end ArtinSoluble.L.PatchedFamilies
