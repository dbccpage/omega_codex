import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.PoitouTateTame.FrobeniusElements
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Newton
open scoped Pointwise NumberField
noncomputable section
namespace ArtinGaloisProofs.TamePoitouTateDuality
open ArtinSoluble ArtinSoluble.PoitouTate₃

abbrev Orb (F : Fld) : Type := MulAction.orbitRel.Quotient (Gal F) QPlace
def PlacesOfResidueChar (p : ℕ) (F : Fld) : Type := {o : Orb F // o.out.char = p}

theorem finite_placesAboveP (p : ℕ) [hp : Fact p.Prime] (F : Fld) [FiniteDimensional ℚ F] : Finite (PlacesOfResidueChar p F) := by
  have := (Gal F).quotient_finite_of_isOpen (ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal F)
  obtain ⟨w0, hw0⟩ := QPlace.exists_char_eq hp.out
  have fin : {o : Orb F | o.out.char = p}.Finite :=
    (Set.finite_range fun x : G ⧸ Gal F => (⟦x.out⁻¹ • w0⟧ : Orb F)).subset fun o ho => by
      obtain ⟨g, e⟩ := QPlace.exists_smul_eq (v := o.out) (w := w0) (ho.trans hw0.symm)
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (Gal F) g
      refine ⟨(g : G ⧸ Gal F), ?_⟩
      simp only
      rw [hu, mul_inv_rev, mul_smul, ← e, inv_smul_smul]
      have e2 : (⟦(u : G)⁻¹ • o.out⟧ : Orb F) = ⟦o.out⟧ := Quotient.sound ⟨⟨(u : G)⁻¹, (Gal F).inv_mem u.2⟩, rfl⟩
      exact e2.trans o.out_eq
  exact fin.to_subtype

def vv {p : ℕ} {F : Fld} {ι : Type} (Q : FrobeniusTameData ι) (hP : ∀ i, (Q.P i).IsMaximal) : PlacesOfResidueChar p F ⊕ ι → QPlace :=
  Sum.elim (fun o => o.1.out) (fun j => ⟨Q.P j, hP j⟩)

variable {p : ℕ} [hp : Fact p.Prime] {F : Fld} {ι : Type} (Q : FrobeniusTameData ι) (hP : ∀ i, (Q.P i).IsMaximal)

omit hp in
theorem char_p_mem {w : QPlace} (h : w.char = p) : (p : CharactersWithLocalConditions.Zb) ∈ w.ideal := h ▸ w.char_mem

theorem isLevel_of_primes_injective [FiniteDimensional ℚ F] (hpP : ∀ i, (p : CharactersWithLocalConditions.Zb) ∉ Q.P i) (hinj : ∀ i j, Same F (Q.P i) (Q.P j) → i = j) :
    NumberFieldLevel p (Gal F) (vv (p := p) (F := F) Q hP) where
  isOpen := ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal F
  inj := by
    rintro (o | i) (o' | j) g hg e
    · exact congrArg Sum.inl (Subtype.ext (o.1.out_eq.symm.trans
        ((Quotient.sound ⟨⟨g, hg⟩, e⟩ : (⟦o'.1.out⟧ : Orb F) = ⟦o.1.out⟧).symm.trans o'.1.out_eq)))
    · exfalso
      have h := congrArg QPlace.char e
      simp only [vv, Sum.elim_inl, Sum.elim_inr, QPlace.char_smul] at h
      exact hpP j (char_p_mem (show (QPlace.mk (Q.P j) (hP j)).char = p from h.symm.trans o.2))
    · exfalso
      have h := congrArg QPlace.char e
      simp only [vv, Sum.elim_inl, Sum.elim_inr, QPlace.char_smul] at h
      exact hpP i (char_p_mem (show (QPlace.mk (Q.P i) (hP i)).char = p from h.trans o'.2))
    · exact congrArg Sum.inr (hinj i j ⟨g, hg, (congrArg QPlace.ideal e).symm⟩)
  over_p := fun w hw => by
    obtain ⟨g, e⟩ := Quotient.exact (Quotient.out_eq (⟦w⟧ : Orb F))
    obtain ⟨g', e'⟩ := Quotient.exact (Quotient.out_eq (⟦w⟧ : Orb F)).symm
    refine ⟨Sum.inl ⟨⟦w⟧, ?_⟩, g', g'.2, e'⟩
    rw [← e]
    exact (QPlace.char_smul (g : G) w).trans hw

theorem S_vv_holds (i : PlacesOfResidueChar p F ⊕ ι) : Q.S p F (vv (p := p) (F := F) Q hP i).ideal := by
  rcases i with o | j
  · exact Or.inl (char_p_mem o.2)
  · exact Or.inr ⟨j, 1, (Gal F).one_mem, by simp [vv]⟩

theorem smul_S (i : PlacesOfResidueChar p F ⊕ ι) {g : G} (hg : g ∈ Gal F) {w : QPlace} (e : g • vv (p := p) (F := F) Q hP i = w) :
    Q.S p F w.ideal := by
  rcases i with o | j
  · have h := congrArg QPlace.char e
    simp only [vv, Sum.elim_inl, QPlace.char_smul] at h
    exact Or.inl (char_p_mem (h.symm.trans o.2))
  · exact Or.inr ⟨j, g, hg, (congrArg QPlace.ideal e).symm⟩

omit hp in
theorem conj_mem_outsideInertia₂ {U : Subgroup GQ} {κ : Type} {v : κ → QPlace} {g : G} (hg : g ∈ U) {t : G} (ht : t ∈ InertiaOutsidePlaces U v) :
    g * t * g⁻¹ ∈ InertiaOutsidePlaces U v := by
  obtain ⟨htU, w, hw, hI⟩ := ht
  refine ⟨U.mul_mem (U.mul_mem hg htU) (U.inv_mem hg), g • w, fun i u hu e => hw i (g⁻¹ * u)
    (U.mul_mem (U.inv_mem hg) hu) (by rw [mul_smul, e, inv_smul_smul]), ?_⟩
  rw [QPlace.mem_I_smul]
  simpa [mul_assoc] using hI

theorem inertia_subset_outsideInertia {P : Ideal CharactersWithLocalConditions.Zb} (hPm : P.IsMaximal) (hS : ¬ Q.S p F P) :
    ((Ine P ⊓ Gal F : Subgroup G) : Set G) ⊆ InertiaOutsidePlaces (Gal F) (vv (p := p) (F := F) Q hP) := fun x hx =>
  ⟨hx.2, ⟨P, hPm⟩, fun i g hg e => hS (smul_S Q hP i hg e), hx.1⟩

theorem exists_inertia_of_mem_outsideInertia {U : Subgroup GQ} {κ : Type} {v : κ → QPlace} (hv : NumberFieldLevel p U v) {t : G} (ht : t ∈ InertiaOutsidePlaces U v) :
    ∃ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal ∧ (p : CharactersWithLocalConditions.Zb) ∉ P ∧ t ∈ Ine P ∧ t ∈ U := by
  obtain ⟨htU, w, hw, hI⟩ := ht
  refine ⟨w.ideal, w.isMaximal, fun h => ?_, hI, htU⟩
  obtain ⟨i, g, hg, e⟩ := hv.over_p w (QPlace.char_eq_of_mem hp.out h)
  exact hw i g hg e

end ArtinGaloisProofs.TamePoitouTateDuality
