import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.FrobeniusProductFormula
import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.ConjugateCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.HeckeFrobeniusValues
open ArtinGalois.Fam ArtinGalois.Fam.FrobeniusPowerValuation ArtinGalois.Fam.BlockValuations ArtinGalois.Fam.HeckeFrobeniusValues
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Ine)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam.GaloisReciprocityTransfer (compositeField)

set_option linter.unusedSectionVars false
section place
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)
  (F : WeilDeligneTheory.Ab (Gal (compositeField A)) →* (Ql B.p)ˣ)

lemma mem_gal_of_mem_weil {P : Ideal Zb} (hP : P.IsMaximal) {g : AbsGaloisRat} (hg : g ∈ WeilDeligneTheory.WW (compositeField A) P) : g ∈ Gal (compositeField A) := by
  have := hP; exact (WeilDeligneTheory.weilGroup_le_loc hg).2

lemma nu_rec (hcont : Continuous (chi A η))
    (hF2 : ∀ a, WeilDeligneTheory.hecke (compositeField A) (chi A η) a = (F (WeilDeligneTheory.globalArtinMap₂ (compositeField A) a))⁻¹)
    (w : RamanujanSelberg.Pl (compositeField A)) (P : Ideal Zb) (hP : P.IsMaximal) (hw : P.under (𝓞 (compositeField A)) = w.asIdeal)
    (g : AbsGaloisRat) (hg : g ∈ WeilDeligneTheory.WW (compositeField A) P) :
    ArtinGaloisProofs.UnramifiedZpCharacter.nu F (WeilDeligneTheory.F.atI w (WeilDeligneTheory.weilReciprocityMap ⟨compositeField A, inferInstance, w, P, hP, hw⟩ ⟨g, hg⟩)) =
      (chi A η ⟨g, mem_gal_of_mem_weil A hP hg⟩)⁻¹ := by
  have h := WeilDeligneTheory.F.hecke_loc ClassFieldsTheory.classFieldTheory_of_reciprocity hcont w P hP hw ⟨g, hg⟩ ⟨g, mem_gal_of_mem_weil A hP hg⟩ _ rfl
    (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele w _)
  rw [hF2, inv_eq_iff_eq_inv] at h
  exact h

end place
section place2
variable {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ)
  (F : WeilDeligneTheory.Ab (Gal (compositeField A)) →* (Ql B.p)ˣ)

lemma fin_inv {ζ : Ql B.p} (h : IsOfFinOrder ζ) : IsOfFinOrder ζ⁻¹ := by
  obtain ⟨n, hn, e⟩ := (isOfFinOrder_iff_pow_eq_one).1 h
  exact (isOfFinOrder_iff_pow_eq_one).2 ⟨n, hn, by rw [inv_pow, e, inv_one]⟩

theorem place_val (hcont : Continuous (chi A η))
    (hF1 : ∀ g, F (WeilDeligneTheory.toAb g) = chi A η g)
    (hF2 : ∀ a, WeilDeligneTheory.hecke (compositeField A) (chi A η) a = (F (WeilDeligneTheory.globalArtinMap₂ (compositeField A) a))⁻¹)
    (cc : compositeField A ≃+* compositeField A) (hcc : ∀ x : compositeField A, ((cc x : compositeField A) : Qb) = A.c0 (x : Qb))
    (hGv : ∀ x ∈ A.Gv, A.c0 x ∈ A.Gv) (hsq : A.c0 * A.c0 = 1)
    (hdist : ∀ P P' : Ideal Zb, LieOverSamePlace A.Gv P A.Pv → LieOverSamePlace A.Gv P' (A.c0 • A.Pv) →
      P.under (𝓞 (compositeField A)) ≠ P'.under (𝓞 (compositeField A)))
    (σ : Qb →+* Ql B.p) (P0 : Ideal Zb) (hs0 : LieOverSamePlace A.Gv P0 A.Pv)
    (hV : ∀ (P : Ideal Zb) (hP : P.IsMaximal) (w : RamanujanSelberg.Pl (compositeField A)) (hw : P.under (𝓞 (compositeField A)) = w.asIdeal),
      LieOverSamePlace A.Gv P A.Pv → ∀ (g : AbsGaloisRat) (hg : g ∈ WeilDeligneTheory.WW (compositeField A) P) (y : 𝓞 (CompositumField₂ A)),
      Valued.v (((y : compositeField A) : w.adicCompletion (compositeField A))) = 1 →
      (WeilDeligneTheory.weilReciprocityMap ⟨compositeField A, inferInstance, w, P, hP, hw⟩ ⟨g, hg⟩ : w.adicCompletion (compositeField A)) =
        ((y : compositeField A) : w.adicCompletion (compositeField A)) →
      ∃ ζ : Ql B.p, IsOfFinOrder ζ ∧
        (η (A.xi g) : Ql B.p) = ζ * (if w.asIdeal = P0.under (𝓞 (compositeField A)) then (σ ((y : compositeField A) : Qb))⁻¹ else 1))
    (w : RamanujanSelberg.Pl (compositeField A)) (α : 𝓞 (compositeField A)) (b : (w.adicCompletion (compositeField A))ˣ)
    (hb : (b : w.adicCompletion (compositeField A)) = ((α : compositeField A) : w.adicCompletion (compositeField A)))
    (hv : Valued.v ((α : compositeField A) : w.adicCompletion (compositeField A)) = 1) :
    ∃ ζ : Ql B.p, IsOfFinOrder ζ ∧ ((ArtinGaloisProofs.UnramifiedZpCharacter.nu F (WeilDeligneTheory.F.atI w b) : (Ql B.p)ˣ) : Ql B.p) =
      ζ * (if w.asIdeal = P0.under (𝓞 (compositeField A)) then σ ((α : compositeField A) : Qb) else 1) *
        (if w.asIdeal = (A.c0 • P0).under (𝓞 (compositeField A)) then (σ (A.c0 ((α : compositeField A) : Qb)))⁻¹ else 1) := by
  obtain ⟨P, hP, hw⟩ := WeilDeligneTheory.exists_over (compositeField A) w
  have hinv : A.c0⁻¹ = A.c0 := inv_eq_of_mul_eq_one_right hsq
  have hstab' : ∀ x ∈ compositeField A, A.c0⁻¹ x ∈ compositeField A := by
    rw [hinv]; exact fun x hx => ArtinGaloisProofs.CMFieldArtinMap.stab A le_rfl hx
  have hGv' : ∀ x ∈ A.Gv, A.c0⁻¹ x ∈ A.Gv := by rw [hinv]; exact hGv
  have hcc2 : ∀ X : Ideal Zb, A.c0 • A.c0 • X = X := fun X => by rw [smul_smul, hsq, one_smul]
  have hGk : A.Gv ≤ compositeField A := A.hGv.2
  have hc0 : LieOverSamePlace A.Gv (A.c0 • P0) (A.c0 • A.Pv) := under_smul_congr A.c0 hGv' hs0
  let x : WeilDeligneTheory.Pt := ⟨compositeField A, inferInstance, w, P, hP, hw⟩
  obtain ⟨g, hg⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x b
  by_cases h1 : LieOverSamePlace A.Gv P A.Pv
  · obtain ⟨ζ, hζ, e⟩ := hV P hP w hw h1 g.1 g.2 α hv (by rw [← hb, ← hg])
    refine ⟨ζ⁻¹, fin_inv hζ, ?_⟩
    have hne : ¬ w.asIdeal = (A.c0 • P0).under (𝓞 (compositeField A)) := fun e => hdist P _ h1 hc0 (hw.trans e)
    rw [← hg, nu_rec A η F hcont hF2 w P hP hw g.1 g.2, if_neg hne, mul_one, Units.val_inv_eq_inv_val,
      chi_apply]
    rw [e]
    split_ifs <;> simp [mul_comm]
  · by_cases h2 : LieOverSamePlace A.Gv P (A.c0 • A.Pv)
    · have hP' : (A.c0 • P).IsMaximal := ArtinGaloisProofs.F8k_fwd.max_smul' hP A.c0
      let w' : RamanujanSelberg.Pl (compositeField A) := AutomorphyLifting.SplitPrimesAndLiftingRestatement.plP (compositeField A) (A.c0 • P) hP'
      let x' : WeilDeligneTheory.Pt := ⟨compositeField A, inferInstance, w', A.c0 • P, hP', rfl⟩
      obtain ⟨E, hE⟩ := WeilDeligneTheory.A.exists_localTransport (x := x) (x' := x') (s := A.c0) (σ := cc) hcc rfl
      obtain ⟨g', hg'1, hg'2⟩ := hE.rc ClassFieldsTheory.classFieldTheory_of_reciprocity g
      let y' : 𝓞 (compositeField A) := RingOfIntegers.mapRingEquiv cc α
      have hy' : ((y' : compositeField A)) = cc (α : compositeField A) := rfl
      have hex := hE.ex.2 (α : compositeField A)
      have hrec : (WeilDeligneTheory.weilReciprocityMap x' g' : w'.adicCompletion (compositeField A)) = ((y' : compositeField A) : w'.adicCompletion (compositeField A)) := by
        rw [hg'2, hg]
        show E (b : w.adicCompletion (compositeField A)) = _
        rw [hb, hy']; exact hex
      have hval' : Valued.v (((y' : compositeField A)) : w'.adicCompletion (compositeField A)) = 1 := by
        have h4 : ((cc (α : compositeField A) : compositeField A) : w'.adicCompletion (compositeField A)) =
            E ((α : compositeField A) : w.adicCompletion (compositeField A)) := hex.symm
        rw [hy', h4]; exact (hE.val _).trans hv
      have hsm : LieOverSamePlace A.Gv (A.c0 • P) A.Pv := by
        have := under_smul_congr A.c0 hGv' h2
        rwa [hcc2] at this
      obtain ⟨ζ, hζ, e⟩ := hV (A.c0 • P) hP' w' rfl hsm g'.1 g'.2 y' hval' hrec
      refine ⟨ζ, hζ, ?_⟩
      have hne0 : ¬ w.asIdeal = P0.under (𝓞 (compositeField A)) := fun e => hdist P0 P hs0 h2 (hw.trans e).symm
      rw [if_neg hne0, mul_one, ← hg, nu_rec A η F hcont hF2 w P hP hw g.1 g.2]
      have hcj := chi_conj A η ⟨g.1, mem_gal_of_mem_weil A hP g.2⟩ ⟨g'.1, mem_gal_of_mem_weil A hP' g'.2⟩ hg'1
      rw [← hcj, chi_apply]
      rw [e]
      have hiff : (w'.asIdeal = P0.under (𝓞 (compositeField A))) ↔ (w.asIdeal = (A.c0 • P0).under (𝓞 (compositeField A))) := by
        constructor
        · intro e1
          have := under_smul_congr A.c0 hstab' e1
          rw [hcc2] at this; exact hw.symm.trans this
        · intro e1
          have := under_smul_congr A.c0 hstab' (hw.trans e1)
          rw [hcc2] at this; exact this
      simp only [hiff, hy', hcc]
    · refine ⟨1, (isOfFinOrder_iff_pow_eq_one).2 ⟨1, one_pos, one_pow 1⟩, ?_⟩
      have hne0 : ¬ w.asIdeal = P0.under (𝓞 (compositeField A)) :=
        fun e => h1 ((under_congr hGk (hw.trans e)).trans hs0)
      have hne1 : ¬ w.asIdeal = (A.c0 • P0).under (𝓞 (compositeField A)) :=
        fun e => h2 ((under_congr hGk (hw.trans e)).trans hc0)
      rw [if_neg hne0, if_neg hne1, ArtinGaloisProofs.HeckeFrobeniusValues.nu_unit' F w ?_ b (by rw [hb]; exact hv)]
      · simp
      intro P' hP' hw' g0 hg0
      have e' : P'.under (𝓞 (compositeField A)) = P.under (𝓞 (compositeField A)) := hw'.trans hw.symm
      exact (hF1 g0).trans (chi_unr A η P' hP' (fun h => h1 ((under_congr hGk e').symm.trans h))
        (fun h => h2 ((under_congr hGk e').symm.trans h)) g0 hg0)
end place2

end ArtinGaloisProofs.HeckeFrobeniusValues
