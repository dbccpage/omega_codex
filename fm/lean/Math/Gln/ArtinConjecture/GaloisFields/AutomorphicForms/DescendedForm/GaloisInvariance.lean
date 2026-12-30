import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.AlmostEverywhereUniqueness

set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescentDualInvariance
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
open ArtinGalois.Fam

theorem satAt_unique [CanP] (hI : AutomorphicInputs) {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G K n → ℂ} (c : IsAlmostSphericalCuspForm φ)
    {w : RamanujanSelberg.Pl K} {a b : Multiset ℂ} (ha : SatAt w φ a) (hb : SatAt w φ b) : a = b := by
  obtain ⟨-, -, ψ, -, cψ, h⟩ := hI.smo K n φ hn c
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique cψ.1.ne (h w a ha) (h w b hb)

theorem main [CanP] (hI : AutomorphicInputs) (hd : DescentsExistUnique) (B : Base) (D : Datum B) (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ}
    (hη : A.Ari η) {K : Fld} [NumberField K] (hK : A.Mid K) {φ : RamanujanSelberg.G K D.N → ℂ} (h : A.IsDescE η K φ)
    {g : AbsGaloisRat} (hgF : g ∈ Gal D.F) (hg : PreservesSubfield K g) :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ w' a, Lies (A := K) (g • (ArtinGaloisProofs.DescentsExistUnique.exists_lies w).choose) w' → SatAt w φ a →
      SatAt w' φ (if g ∈ Gal B.E then a else a.map (·⁻¹)) := by
  have c := ArtinGaloisProofs.DescentsExistUnique.of_descE A h
  have hN : 0 < D.N := Nat.pos_of_ne_zero (ArtinGaloisProofs.DescentsExistUnique.p_ne B)
  obtain ⟨-, hcj, -⟩ := hI.tw K D.N φ c
  obtain ⟨φ₁, c₁, r₁⟩ := hcj g hg.1
  have key : ∃ φ₂ : RamanujanSelberg.G K D.N → ℂ, IsAlmostSphericalCuspForm φ₂ ∧ ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, ∀ P w' a, Lies (A := K) P w → Lies (g • P) w' → RamanujanSelberg.Sat w φ a →
      RamanujanSelberg.Sat w' φ₂ (if g ∈ Gal B.E then a else a.map (·⁻¹)) := by
    by_cases hE : g ∈ Gal B.E
    · refine ⟨φ₁, c₁, ?_⟩
      simp only [if_pos hE]
      exact r₁
    · obtain ⟨-, -, ⟨φ₂, c₂, r₂⟩, -⟩ := hI.tw K D.N φ₁ c₁
      refine ⟨φ₂, c₂, ?_⟩
      filter_upwards [r₁, hg.inv.ev_mv r₂] with w u1 u2 P w' a hP hP' ha
      rw [if_neg hE]
      exact u2 P hP w' (by rwa [inv_inv]) a (u1 P w' a hP hP' ha)
  obtain ⟨φ₂, c₂, r⟩ := key
  have eq := uniq_ae A hI hd hη hK c c₂ h.2.2 (ae_twist A hη hK hgF hg c c₂ h.2.2 r)
  filter_upwards [r, hg.inv.ev_mv eq, hg.inv.ev_mv c.2, c.2] with w u e s s0 w' a hw' ha
  obtain ⟨a0, ha0⟩ := (show ∃ a, RamanujanSelberg.Sat w φ a from s0)
  have hP := (ArtinGaloisProofs.DescentsExistUnique.exists_lies w).choose_spec
  have hl : Lies (g⁻¹⁻¹ • (ArtinGaloisProofs.DescentsExistUnique.exists_lies w).choose) w' := by rwa [inv_inv]
  obtain ⟨a1, ha1⟩ := (show ∃ a, RamanujanSelberg.Sat w' φ a from s _ hP w' hl)
  have t := u _ w' a0 hP hw' ha0
  have e1 := e _ hP w' hl a1 _ ha1 t
  rw [satAt_unique hI hN c ha (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat c ha0), ← e1]
  exact ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat c ha1

end ArtinGaloisProofs.DescentDualInvariance

theorem ArtinGalois.Fam.DescentsToralLevelZero.pInv_holds : ArtinGalois.Fam.DescentsToralLevelZero.DescentGaloisInvariant := by
  unfold ArtinGalois.Fam.DescentsToralLevelZero.DescentGaloisInvariant
  intro _ hI _ _ hd B D A η hη _ _ K _ hK φ h hgal g hgK
  have hgF : g ∈ DworkFamily.St.Gal D.F := hgK.1
  have hg : ArtinGaloisProofs.DescentDualInvariance.PreservesSubfield K g := ⟨hgK.2, hgal g⁻¹ (inv_mem hgF)⟩
  filter_upwards [ArtinGaloisProofs.DescentDualInvariance.main hI hd B D A hη hK h hgF hg] with w u w' a hmv ha
  obtain ⟨P, hPm, hP, hP'⟩ := hmv
  have l := hg.mv_lies (P := P) (w := w) ⟨hPm, hP⟩
  have l' := hg.mv_lies (ArtinGaloisProofs.DescentsExistUnique.exists_lies w).choose_spec
  have e : w' = hg.mv w := ArtinGaloisProofs.DescentsExistUnique.lies_unique ⟨ArtinGaloisProofs.DescentDualInvariance.max_smul g hPm, hP'⟩ l
  exact u w' a (e ▸ l') ha
