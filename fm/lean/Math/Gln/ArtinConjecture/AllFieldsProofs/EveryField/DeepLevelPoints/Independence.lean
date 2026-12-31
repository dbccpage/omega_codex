import Gln.ArtinConjecture.AllFields.GaloisPoints.ContributingFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EntryCoboundaryIndependence
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)}

theorem indep_entry (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans) {i l : Fin (n + 1)} (ne : i ≠ l) {β x : z.k}
    (H : ∀ g, β * z.pt.entry i l g + x * (z.pt.ratio i l g - 1) = 0) : β = 0 ∧ x = 0 := by
  let φ : Matrix (Fin (n + 1)) (Fin (n + 1)) z.k →ₗ[z.k] z.k :=
    { toFun := fun M => β * M i l + x * (M i i - M l l)
      map_add' := fun M N => by simp; ring
      map_smul' := fun c M => by simp; ring }
  have hφ : φ = 0 := LinearMap.ext_on hs (by
    rintro _ ⟨g, -, rfl⟩
    have e := ArtinAllFieldsProofs.TripleLevelChange.χ_inv h0 l g
    have h := H g
    simp only [GPt.entry, GPt.ratio, GPt.χ] at h e
    show β * (z.pt.x g).y i l + x * ((z.pt.x g).y i i - (z.pt.x g).y l l) = 0
    linear_combination (z.pt.x g).y l l * h - (β * (z.pt.x g).y i l + x * (z.pt.x g).y i i) * e)
  have h1 := LinearMap.congr_fun hφ (Matrix.single i l 1)
  have h2 := LinearMap.congr_fun hφ (Matrix.single i i 1)
  simp [φ, Matrix.single, ne, ne.symm] at h1 h2
  exact ⟨h1, h2⟩

theorem linearIndependent_entry (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans) {i l : Fin (n + 1)} (ne : i ≠ l)
    (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) :
    LinearIndependent z.k ![(⟨_, entry_mem_arrows h0 h⟩ : z.arrows i l), ⟨_, cobd_mem_arrows h0 i l⟩] := by
  refine LinearIndependent.pair_iff.2 fun β x e => indep_entry h0 hs ne fun g => ?_
  simpa using congrArg (fun y : z.arrows i l => (y : (F.G → z.k) × (F.Prime → z.k)).1 g) e

theorem finite_arrows (h0 : I0 n b S ≤ z.ker) (i l : Fin (n + 1)) : FiniteDimensional z.k (z.arrows i l) := by
  have h := (isLocPt_universalPoint n b S).toIsPt.toIsFlagged
  have H := finite_arrowsOf (S := S) (ℓ := (upt n b S).ratio i l) p_mem_I0
    (by simp [ArtinAllFieldsProofs.YArrows1.ratio_one h]) (ArtinAllFieldsProofs.YArrows1.ratio_mul_sub i l) (ArtinAllFieldsProofs.YArrows1.ratio_cont h i l)
    (fun g hg => by simp [ArtinAllFieldsProofs.YArrows1.ratio_unr h i l hg]) ((upt n b S).slope b i l) (decide (l < i))
    (fun _ g => (upt n b S).ratio i l g - 1) h0
  have e : z.arrows i l = arrowsOf S ((upt n b S).ratio i l) ((upt n b S).slope b i l) (decide (l < i))
      (fun _ g => (upt n b S).ratio i l g - 1) z.f := by
    simp only [Point.arrows, Point.arrowsWith, arrowsOf, Point.pt, ArtinAllFieldsProofs.YArrows1.map_ratio, ArtinAllFieldsProofs.YArrows1.map_slope,
      Function.comp_def, map_sub, map_one]
  rw [e]; exact H

theorem corank_pos (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans) {i l : Fin (n + 1)} (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) :
    0 < z.corank i l := by
  have ne : i ≠ l := fun e => by subst e; omega
  have := finite_arrows h0 i l
  have h2 := (linearIndependent_entry h0 hs ne h).fintype_card_le_finrank
  simp at h2
  show 0 < finrank z.k (z.arrows i l) - 1
  omega

end ArtinAllFieldsProofs.EntryCoboundaryIndependence
