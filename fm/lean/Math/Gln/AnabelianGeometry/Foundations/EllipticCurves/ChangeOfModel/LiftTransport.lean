import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChangeOfModel.PlacesInDiscs
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val)

theorem exists_ringHom_factor_of_surjective {A K1 K2 : Type} [CommRing A] [Field K1] [Field K2] (R1 : A →+* K1) (R2 : A →+* K2)
    (h1 : Function.Surjective R1) (hk : ∀ a, R1 a = 0 → R2 a = 0) : ∃ φ : K1 →+* K2, ∀ a, φ (R1 a) = R2 a := by
  have hker : RingHom.ker R1 ≤ RingHom.ker R2 := fun a ha => hk a ha
  refine ⟨(RingHom.liftOfRightInverse R1 (Function.surjInv h1) (Function.rightInverse_surjInv h1)) ⟨R2, hker⟩, fun a => ?_⟩
  exact RingHom.liftOfRightInverse_comp_apply R1 (Function.surjInv h1) (Function.rightInverse_surjInv h1) ⟨R2, hker⟩ a

theorem co_im_of_co {K1 K2 : Type} [Field K1] [Field K2] (φ : K1 →+* K2) {a1 : K1} {a2 : K2} (ha : φ a1 = a2)
    {P : Pt a1} {x y : K1} (h : HasAffineCoordinates₂ P x y) : HasAffineCoordinates₂ (im a2 (fun x x' => φ x = x') P) (φ x) (φ y) := by
  obtain ⟨hn, rfl⟩ := h
  obtain ⟨hn', e⟩ := LtL_existsEquivariantCorrespondence_im_some φ ha hn
  exact ⟨hn', e⟩

theorem co_of_co_im {K1 K2 : Type} [Field K1] [Field K2] (φ : K1 →+* K2) {a1 : K1} {a2 : K2} (ha : φ a1 = a2)
    {P : Pt a1} {x y : K1} (h : HasAffineCoordinates₂ (im a2 (fun x x' => φ x = x') P) (φ x) (φ y)) : HasAffineCoordinates₂ P x y := by
  obtain ⟨hn, e⟩ := h
  cases P with
  | zero =>
    change im a2 (fun x x' => φ x = x') (0 : Pt a1) = _ at e
    rw [LtL_existsEquivariantCorrespondence_im_zero] at e; exact absurd e (by simp)
  | some x1 y1 h1 =>
    obtain ⟨hn', e'⟩ := LtL_existsEquivariantCorrespondence_im_some φ ha h1
    rw [e'] at e
    simp only [WeierstrassCurve.Affine.Point.some.injEq] at e
    have ex : x1 = x := φ.injective e.1
    have ey : y1 = y := φ.injective e.2
    subst ex; subst ey
    exact ⟨h1, rfl⟩

theorem point_eq_of_co_of_co₂ {K : Type} [Field K] {a : K} {P P' : Pt a} {x y : K} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P' x y) : P = P' := by
  obtain ⟨_, rfl⟩ := h; obtain ⟨_, rfl⟩ := h'; rfl

section CHRs
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M M' : GaussModel b F}

theorem exists_residue_ringHom_of_valuation_eq (i : Fin M.n) (i' : Fin M'.n) (hV : M.V i = M'.V i') : ∃ φ : M.Fb i →+* M'.Fb i',
    (∀ a, a ∈ M.V i → φ (M.red i a) = M'.red i' a) ∧ ∀ c : κ, φ (algebraMap κ _ c) = algebraMap κ _ c := by
  let e : M.V i →+* M'.V i' :=
    { toFun := fun v => ⟨v.1, hV ▸ v.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hloc' := (M'.rd i').2.1
  have hk : ∀ v, M.R i v = 0 → ((M'.R i').comp e) v = 0 := by
    intro v hv
    by_contra hne
    have hu : IsUnit ((M'.R i') (e v)) := (isUnit_iff_ne_zero).2 hne
    have hu2 : IsUnit (e v) := hloc'.map_nonunit _ hu
    obtain ⟨w, hw⟩ := hu2.exists_right_inv
    have hw' : (w : F) ∈ M.V i := by rw [hV]; exact w.2
    have hvu : IsUnit v := by
      refine IsUnit.of_mul_eq_one ⟨w.1, hw'⟩ ?_
      apply Subtype.ext
      have := congrArg Subtype.val hw
      exact this
    have := hvu.map (M.R i)
    rw [hv] at this
    exact not_isUnit_zero this
  obtain ⟨φ, hφ⟩ := exists_ringHom_factor_of_surjective (M.R i) ((M'.R i').comp e) (M.rd i).2.2.1 hk
  refine ⟨φ, fun a ha => ?_, fun c => ?_⟩
  · have ha' : a ∈ M'.V i' := hV ▸ ha
    unfold GaussModel.red
    rw [dif_pos ha, dif_pos ha', hφ]
    rfl
  · obtain ⟨c0, rfl⟩ := b.ok.2.1 c
    have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
    have hm : algebraMap Ω F c0 ∈ M.V i := (hG.1 c0).2 c0.2
    have hm' : algebraMap Ω F c0 ∈ M'.V i' := hV ▸ hm
    rw [← (M.rd i).2.2.2 c0 hm, ← (M'.rd i').2.2.2 c0 hm', hφ]
    rfl

theorem im_ct_eq_ct {K1 K2 : Type} [Field K1] [Field K2] [Algebra κ K1] [Algebra κ K2] (φ : K1 →+* K2)
    (hφ : ∀ c : κ, φ (algebraMap κ _ c) = algebraMap κ _ c) (a : κ) (c : Pt a) :
    im (algebraMap κ K2 a) (fun x x' => φ x = x') (ct a c : PtL a K1) = (ct a c : PtL a K2) := by
  cases c with
  | zero =>
    change im _ _ (ct a (0 : Pt a) : PtL a K1) = (ct a (0 : Pt a) : PtL a K2)
    unfold ct
    rw [LtL_existsEquivariantCorrespondence_im_zero, LtL_existsEquivariantCorrespondence_im_zero, LtL_existsEquivariantCorrespondence_im_zero]
  | some x y h =>
    unfold ct
    obtain ⟨h1, e1⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ K1) rfl h
    obtain ⟨h2, e2⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap κ K2) rfl h
    rw [e1, e2]
    obtain ⟨h3, e3⟩ := LtL_existsEquivariantCorrespondence_im_some φ (hφ a) h1
    rw [e3]
    simp only [hφ]

theorem co_add_ct_red_of_co (i : Fin M.n) (i' : Fin M'.n) (hV : M.V i = M'.V i') {a : κ} {u : PtL a (M.Fb i)} {u' : PtL a (M'.Fb i')}
    {x₀ y₀ x y : F} (h0 : M.LiftsAffineCoordinates a i u x₀ y₀) (h0' : M'.LiftsAffineCoordinates a i' u' x₀ y₀) (c : Pt a)
    (hx : x ∈ M.V i) (hy : y ∈ M.V i) (h : HasAffineCoordinates₂ (u' + ct a c) (M'.red i' x) (M'.red i' y)) :
    HasAffineCoordinates₂ (u + ct a c) (M.red i x) (M.red i y) := by
  obtain ⟨φ, hr, hκ⟩ := exists_residue_ringHom_of_valuation_eq i i' hV
  have ha : φ (algebraMap κ _ a) = algebraMap κ _ a := hκ a
  have hu : im (algebraMap κ (M'.Fb i') a) (fun x x' => φ x = x') u = u' := by
    have := co_im_of_co φ ha h0.2.2
    rw [hr _ h0.1, hr _ h0.2.1] at this
    exact point_eq_of_co_of_co₂ this h0'.2.2
  apply co_of_co_im φ ha
  rw [LtL_existsEquivariantCorrespondence_im_add φ ha, hu, im_ct_eq_ct φ hκ a c, hr _ hx, hr _ hy]
  exact h
end CHRs
end PadicSections.G.LocalCurveModels
