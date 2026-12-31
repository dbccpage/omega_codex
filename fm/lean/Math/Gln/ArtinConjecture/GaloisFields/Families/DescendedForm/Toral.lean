import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.Unramified
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescendedForm
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescendedFormExistence ArtinGalois.Fam.DescendedForm
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine)
open LocalCorrespondence (lf)

theorem tor_down (hI : AutomorphicInputs) {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h : K1 ≤ K2) {l : ℕ}
    (hc : ArtinGalois.Data.CycExt l K1 K2) (hl : l.Prime) {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G K1 n → ℂ} {Φ : RamanujanSelberg.G K2 n → ℂ}
    (hb : IsCuspidalBaseChange₃ φ Φ) (w : RamanujanSelberg.Pl K1) (hdec : ∀ P : Ideal Zb, Lies P w → DecompositionGroupAt P ⊓ Gal K1 ≤ Gal K2)
    (ht : ∀ w' : RamanujanSelberg.Pl K2, PlaceLiesAbove w' w → Toral w' Φ) : Toral w φ := by
  obtain ⟨w', hw'⟩ := exists_above h w
  have ht' := ht w' hw'
  obtain ⟨P, hP, hP2, hP1⟩ := hw'
  haveI := hP
  have hd := hdec P ⟨hP, hP1⟩
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K1 K2 Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (𝓞 K1) (𝓞 K2) Zb := IsScalarTower.of_algebraMap_eq fun x => RingOfIntegers.ext rfl
  obtain rfl : w'.under (𝓞 K1) = w := HeightOneSpectrum.ext (by
    show w'.asIdeal.under (𝓞 K1) = w.asIdeal
    rw [← hP2, ← hP1, Ideal.under_under])
  obtain ⟨e, he⟩ := hI.llc.2.1.2.2 K1 K2 w'
  have hd1 : e.deg = 1 := (ArtinGaloisProofs.F8f_blk.deg1 h P hP2 hP1 hd e he).1
  obtain ⟨fd, gal, fr⟩ := ArtinGaloisProofs.F8T_tower.step_gal hc
  obtain ⟨t1, -⟩ := hI.l3a K1 K2 h n hn φ Φ hb.1 hb.2.1 fd gal (by rw [fr]; exact hl)
    (ArtinGaloisProofs.QuadraticDescentOffP.weak_baseChange_of_baseChange h hn hb) w' e he
  have tF := t1.2 ⟨hI.tor K2 n Φ w' ⟨hb.2.1, hb.2.2.2.1⟩ ht', fun a ε r hL V hV => by
    obtain ⟨U, hU⟩ := ht' a ε r hL V hV
    refine ⟨U, hU, fun j => ?_⟩
    obtain ⟨R, hR⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex (ArtinGaloisProofs.DescentAtP.extInv e hd1) (U j)
    exact ⟨R, ArtinGaloisProofs.DescentAtP.isRes_of_inv e hd1 hR⟩⟩
  intro a ε r hL V hV
  obtain ⟨U, hU, -⟩ := tF a ε r hL V hV
  exact ⟨U, hU⟩

variable {B : Base} {D : Datum B} {n : ℕ}

theorem tor_P {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) (v : D.P) (w : RamanujanSelberg.Pl D.K)
    (hov : PlaceLiesAbove w v.1) : Toral w φ := by
  obtain ⟨-, -, -, -, -, hord, -⟩ := h
  intro ar ε r hL V hV
  by_cases hA : D.AbP w
  · obtain ⟨U, hUs, -⟩ := hord v w hov ar ε r hL V V hV (fun _ => rfl) (fun k => absurd hA k)
    exact ⟨U, hUs⟩
  · obtain ⟨U, hUs, -⟩ := hord v w hov ar ε r hL V (ArtinGaloisProofs.WeilDeligneToral.dual V) hV (fun k => absurd k hA)
      (fun _ => ArtinGaloisProofs.WeilDeligneToral.dual_is V)
    exact ⟨_, ArtinGaloisProofs.WeilDeligneToral.sum_of_dual (ArtinGaloisProofs.WeilDeligneToral.dual_is V) hUs⟩

theorem tor_R {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) (i : Fin D.r) (hn : n ≠ 0)
    (w : RamanujanSelberg.Pl D.K) (hov : PlaceLiesAbove w (D.q i n)) : Toral w φ := by
  obtain ⟨-, -, -, -, -, -, hblk⟩ := h
  intro ar ε r hL V hV
  by_cases hA : PlaceLiesAbove w (D.qt i n)
  · obtain ⟨U, hUs, -⟩ := hblk i w hn hov ar ε r hL V V hV (fun _ => rfl) (fun k => absurd hA k)
    exact ⟨U, hUs⟩
  · obtain ⟨U, hUs, -⟩ := hblk i w hn hov ar ε r hL V (ArtinGaloisProofs.WeilDeligneToral.dual V) hV (fun k => absurd k hA)
      (fun _ => ArtinGaloisProofs.WeilDeligneToral.dual_is V)
    exact ⟨_, ArtinGaloisProofs.WeilDeligneToral.sum_of_dual (ArtinGaloisProofs.WeilDeligneToral.dual_is V) hUs⟩

end ArtinGaloisProofs.DescendedForm
