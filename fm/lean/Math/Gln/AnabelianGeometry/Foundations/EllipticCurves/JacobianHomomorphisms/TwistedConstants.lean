import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.AutomorphismOnPoints
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.FinitelyManyConstants
noncomputable section
open Classical
namespace PadicSections.G.JacobianTwistedConstants
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.AutomorphismOnCurvePoints
open PadicSections.G.ArtinSchreierPicard (Val)

section L
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] {a : κ}

theorem const_val_one (V : HPlace κ L) {c : κ} (hc : c ≠ 0) : V.1.valuation (algebraMap κ L c) = 1 := by
  have h1 : V.1.valuation (algebraMap κ L c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap κ L c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h3 : V.1.valuation (algebraMap κ L c) * V.1.valuation (algebraMap κ L c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  by_contra hne
  have h4 : V.1.valuation (algebraMap κ L c) < 1 := lt_of_le_of_ne h1 hne
  have := mul_lt_one_of_lt_of_le h4 h2
  rw [h3] at this; exact lt_irrefl _ this

theorem val_fun (V : HPlace κ L) (f : L) : ∀ c1 c2 : κ, Val V f c1 → Val V f c2 → c1 = c2 := by
  intro c1 c2 h1 h2
  by_contra hne
  have h3 : V.1.valuation (algebraMap κ L (c2 - c1)) < 1 := by
    have : algebraMap κ L (c2 - c1) = (f - algebraMap κ L c1) - (f - algebraMap κ L c2) := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  rw [const_val_one V (sub_ne_zero.2 (Ne.symm hne))] at h3
  exact lt_irrefl _ h3

theorem val_push (σ : ConstantPreservingAut₃ κ L) (g : κ ≃+* κ) (hσc : ∀ c, σ.σ (algebraMap κ L c) = algebraMap κ L (g c))
    (Q : HPlace κ L) (f : L) (hf : σ.σ f = f) (c : κ) : Val (HPlace.push σ Q) f c ↔ Val Q f (g.symm c) := by
  have hsymm : ∀ c, σ.σ.symm (algebraMap κ L c) = algebraMap κ L (g.symm c) := by
    intro c; rw [RingEquiv.symm_apply_eq, hσc, RingEquiv.apply_symm_apply]
  have hfs : σ.σ.symm f = f := by rw [RingEquiv.symm_apply_eq, hf]
  change (HPlace.push σ Q).1.valuation (f - algebraMap κ L c) < 1 ↔ Q.1.valuation (f - algebraMap κ L (g.symm c)) < 1
  have := HPlace.push_lt_iff σ Q (f - algebraMap κ L c) 1
  rw [show σ.σ.symm (f - algebraMap κ L c) = f - algebraMap κ L (g.symm c) by rw [map_sub, hfs, hsymm]] at this
  simp only [map_one] at this
  exact this

variable (u0 : PtL a L) (X Y : L)

theorem vp_push_eq_im_vp (hCo : HasAffineCoordinates₂ u0 X Y) (σ : ConstantPreservingAut₃ κ L) (g : κ ≃+* κ) (hga : g a = a)
    (hσc : ∀ c, σ.σ (algebraMap κ L c) = algebraMap κ L (g c)) (hX : σ.σ X = X) (hY : σ.σ Y = Y) (Q : HPlace κ L) :
    vp a u0 (HPlace.push σ Q) = im a (fun c c' => g c = c') (vp a u0 Q) := by
  have hgs : g.symm a = a := by rw [RingEquiv.symm_apply_eq, hga]
  have hgf : ∀ x x1 x2 : κ, g x = x1 → g x = x2 → x1 = x2 := fun _ _ _ h1 h2 => h1.symm.trans h2
  by_cases hQ : ∃ P'' : Pt a, ∃ x y x' y', HasAffineCoordinates₂ u0 x y ∧ Val Q x x' ∧ Val Q y y' ∧ HasAffineCoordinates₂ P'' x' y'
  · obtain ⟨P'', x, y, x', y', h1, h2, h3, h4⟩ := hQ
    have e1 := (co_unique h1 hCo).1.symm
    have e2 := (co_unique h1 hCo).2.symm
    subst e1; subst e2
    have hv : vp a u0 Q = P'' := im_eq a (Val Q) (val_fun Q) hCo h4 h2 h3
    obtain ⟨hns, -⟩ := id h4
    have hns' := nonsingular_map_of_fixed g hga hns
    have hP3 : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some _ _ hns' : Pt a) (g x') (g y') := ⟨hns', rfl⟩
    rw [hv, im_eq a (fun c c' => g c = c') hgf h4 hP3 rfl rfl]
    refine im_eq a (Val (HPlace.push σ Q)) (val_fun _) hCo hP3 ?_ ?_
    · rw [val_push σ g hσc Q X hX, RingEquiv.symm_apply_apply]; exact h2
    · rw [val_push σ g hσc Q Y hY, RingEquiv.symm_apply_apply]; exact h3
  · have hv : vp a u0 Q = 0 := im_of_not a (Val Q) hQ
    rw [hv, im_zero]
    apply im_of_not
    rintro ⟨P'', x, y, x', y', h1, h2, h3, h4⟩
    have e1 := (co_unique h1 hCo).1.symm
    have e2 := (co_unique h1 hCo).2.symm
    subst e1; subst e2
    apply hQ
    obtain ⟨hns, -⟩ := id h4
    have hns' := nonsingular_map_of_fixed g.symm hgs hns
    refine ⟨_, X, Y, g.symm x', g.symm y', hCo, ?_, ?_, ⟨hns', rfl⟩⟩
    · exact (val_push σ g hσc Q X hX x').1 h2
    · exact (val_push σ g hσc Q Y hY y').1 h3


theorem picard_push_point_class (hCo : HasAffineCoordinates₂ u0 X Y) (hbij : Function.Bijective (vp a u0))
    (hpl : ∀ P, pl a u0 P = QuotientAddGroup.mk (Finsupp.single ((Equiv.ofBijective _ hbij).symm P) 1 -
      Finsupp.single ((Equiv.ofBijective _ hbij).symm 0) 1))
    (σ : ConstantPreservingAut₃ κ L) (g : κ ≃+* κ) (hga : g a = a)
    (hσc : ∀ c, σ.σ (algebraMap κ L c) = algebraMap κ L (g c)) (hX : σ.σ X = X) (hY : σ.σ Y = Y) (P : Pt a) :
    Pic.push σ (pl a u0 P) = pl a u0 (im a (fun c c' => g c = c') P) := by
  set eV := Equiv.ofBijective _ hbij
  have hQ : ∀ P', HPlace.push σ (eV.symm P') = eV.symm (im a (fun c c' => g c = c') P') := by
    intro P'
    apply eV.injective
    rw [Equiv.apply_symm_apply]
    change vp a u0 (HPlace.push σ (eV.symm P')) = _
    rw [vp_push_eq_im_vp u0 X Y hCo σ g hga hσc hX hY]
    congr 1
    exact eV.apply_symm_apply P'
  rw [hpl, hpl]
  change QuotientAddGroup.mk (HDiv.push σ _) = _
  rw [map_sub]
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  rw [hQ, hQ, im_zero]

theorem frob_im {l : ℕ} {ε : ℤˣ} (hSs : IsSupersingularParameter l ε a) (g : κ ≃+* κ) (m : ℕ) (P : Pt a)
    (hg : ∀ x y, HasAffineCoordinates₂ P x y → g x = x ^ (l ^ (2 * m)) ∧ g y = y ^ (l ^ (2 * m))) :
    im a (fun c c' => g c = c') P = (((ε : ℤ) * l) ^ m) • P := by
  cases P with
  | zero => exact (im_zero (a := a) a _).trans (smul_zero _).symm
  | some x y h =>
    have hCo : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y h : Pt a) x y := ⟨h, rfl⟩
    obtain ⟨h1, h2⟩ := hg x y hCo
    exact im_eq a _ (fun _ _ _ e1 e2 => e1.symm.trans e2) hCo (supersingular_smul_pow_coords_eq_frobenius hSs m _ x y hCo) h1 h2

end L

def TwistedConstantsField₂ (κ L : Type) [Field κ] [Field L] [Algebra κ L] (_g : κ ≃+* κ) : Type := L

instance (κ L : Type) [Field κ] [Field L] [Algebra κ L] (g : κ ≃+* κ) : Field (TwistedConstantsField₂ κ L g) :=
  inferInstanceAs (Field L)

instance (κ L : Type) [Field κ] [Field L] [Algebra κ L] (g : κ ≃+* κ) : Algebra κ (TwistedConstantsField₂ κ L g) :=
  RingHom.toAlgebra (((algebraMap κ L).comp g.toRingHom : κ →+* L) : κ →+* TwistedConstantsField₂ κ L g)

section L2
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] {a : κ}
variable (u0 : PtL a L) (X Y : L)

theorem twist_lift (hUP : ∀ (L' : Type) [Field L'] [Algebra κ L'] (v : PtL a L'), IsNonconstantPoint a v → ∃ e : L →ₐ[κ] L', H.mp a e u0 = v)
    (hCo : HasAffineCoordinates₂ u0 X Y) (hXc : X ∉ Set.range (algebraMap κ L))
    (hgen : IntermediateField.adjoin κ ({X, Y} : Set L) = ⊤) (g : κ ≃+* κ) (hga : g a = a) :
    ∃ σ : ConstantPreservingAut₃ κ L, (∀ c, σ.σ (algebraMap κ L c) = algebraMap κ L (g c)) ∧ σ.σ X = X ∧ σ.σ Y = Y := by
  have hAT : ∀ c, algebraMap κ (TwistedConstantsField₂ κ L g) c = (algebraMap κ L (g c) : L) := fun c => rfl
  obtain ⟨hns0, hu0⟩ := id hCo
  have hns : (LegendreAffineCurve (algebraMap κ (TwistedConstantsField₂ κ L g) a)).Nonsingular (X : TwistedConstantsField₂ κ L g) (Y : TwistedConstantsField₂ κ L g) := by
    rw [hAT, hga]; exact hns0
  let v : PtL a (TwistedConstantsField₂ κ L g) := WeierstrassCurve.Affine.Point.some _ _ hns
  have hNc : IsNonconstantPoint a v := by
    rintro ⟨P, hP⟩
    cases P with
    | zero => exact WeierstrassCurve.Affine.Point.some_ne_zero hns (hP.symm.trans (im_zero _ _))
    | some x y h =>
      obtain ⟨x0, y0, -, hx, -⟩ := im_coords _ _ (fun _ _ _ h1 h2 => h1.symm.trans h2) hP ⟨hns, rfl⟩
      exact hXc ⟨g x0, by rw [← hAT]; exact hx⟩
  obtain ⟨e, he⟩ := hUP (TwistedConstantsField₂ κ L g) v hNc
  obtain ⟨x0, y0, hC, hx, hy⟩ := im_coords _ _ (fun _ _ _ h1 h2 => h1.symm.trans h2) he ⟨hns, rfl⟩
  obtain ⟨e1, e2⟩ := co_unique hC hCo
  subst e1; subst e2
  have hec : ∀ c, e (algebraMap κ L c) = algebraMap κ L (g c) := fun c => by
    have := e.commutes c
    exact this
  let f : L →+* L := (e.toRingHom : L →+* TwistedConstantsField₂ κ L g)
  have hf : ∀ z, f z = e z := fun z => rfl
  have hsurj : Function.Surjective f := by
    intro z
    have hz : z ∈ (IntermediateField.adjoin κ ({x0, y0} : Set L)).toSubfield := by rw [hgen]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hz
    have hle : Subfield.closure (Set.range (algebraMap κ L) ∪ ({x0, y0} : Set L)) ≤ f.fieldRange := by
      rw [Subfield.closure_le]
      rintro w (⟨c, rfl⟩ | hw)
      · exact ⟨algebraMap κ L (g.symm c), by rw [hf, hec, RingEquiv.apply_symm_apply]⟩
      · rcases hw with rfl | rfl
        · exact ⟨_, (hf _).trans hx⟩
        · exact ⟨_, (hf _).trans hy⟩
    obtain ⟨w, hw⟩ := hle hz
    exact ⟨w, hw⟩
  let σ' : L ≃+* L := RingEquiv.ofBijective f ⟨f.injective, hsurj⟩
  have hσ' : ∀ z, σ' z = e z := fun z => rfl
  refine ⟨⟨σ', fun c => ⟨g c, by rw [hσ', hec]⟩, fun c => ⟨g.symm c, ?_⟩⟩, fun c => by rw [hσ', hec], by rw [hσ']; exact hx,
    by rw [hσ']; exact hy⟩
  rw [RingEquiv.symm_apply_eq, hσ', hec, RingEquiv.apply_symm_apply]

end L2

section KfL
variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] {a : κ}

theorem kf_L (K : Subfield κ) (haK : a ∈ K) (u0 : PtL a L) (X Y : L)
    (hUP : ∀ (L' : Type) [Field L'] [Algebra κ L'] (v : PtL a L'), IsNonconstantPoint a v → ∃ e : L →ₐ[κ] L', H.mp a e u0 = v)
    (hCo : HasAffineCoordinates₂ u0 X Y) (hXc : X ∉ Set.range (algebraMap κ L))
    (hgen : IntermediateField.adjoin κ ({X, Y} : Set L) = ⊤) :
    ZarhinThetaJacobians.Kf (k := κ) K (Subfield.closure (Set.range (ZarhinThetaJacobians.cK (k := κ) : K → L) ∪ ({X, Y} : Set L))) := by
  set L₀ := Subfield.closure (Set.range (ZarhinThetaJacobians.cK (k := κ) : K → L) ∪ ({X, Y} : Set L))
  have hclos : Subfield.closure (Set.range (algebraMap κ L) ∪ ({X, Y} : Set L)) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubfield, hgen]; rfl
  refine ⟨⟨fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩), {X, Y}, by simp [L₀]⟩, ?_, fun d => ?_⟩
  · rw [eq_top_iff, ← hclos]
    apply Subfield.closure_mono
    apply Set.union_subset_union_right
    intro z hz; exact Subfield.subset_closure (Or.inr hz)
  · have hga : d.toRingEquiv a = a := d.commutes ⟨a, haK⟩
    obtain ⟨σ, hσc, hX, hY⟩ := twist_lift u0 X Y hUP hCo hXc hgen d.toRingEquiv hga
    refine ⟨σ, ?_, hσc⟩
    intro x hx
    have := PadicSections.G.JacobianFinitelyManyConstants.agree_closure σ.σ.toRingHom (RingHom.id L) _ ?_ x hx
    · exact this
    rintro z (⟨c, rfl⟩ | hz)
    · change σ.σ (algebraMap κ L (c : κ)) = algebraMap κ L (c : κ)
      rw [hσc]; congr 1; exact d.commutes c
    · rcases hz with rfl | rfl
      · exact hX
      · exact hY

end KfL

end PadicSections.G.JacobianTwistedConstants
