import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SmallExtensionLift.AuxiliaryPlaces
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements ArtinGalois.Data
open scoped Matrix Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.QuadraticCharacterAdjoint

lemma smulMax (u : G) {P : Ideal Zb} (hP : P.IsMaximal) : (u • P).IsMaximal := by
  have := hP; exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb u)

lemma samePl_same {F : Fld} {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal) (h : LieOverSamePlace F P P') :
    Same F P P' := by
  have := hP.isPrime; have := hP'.isPrime
  exact trans_primes F P P' h

lemma same_iff {F : Fld} {P P' : Ideal Zb} (h : Same F P P') (n : ℕ) : (n : Zb) ∈ P ↔ (n : Zb) ∈ P' :=
  ⟨fun e => h.nat e, fun e => h.symm.nat e⟩

section
variable {p : ℕ} [hp : Fact p.Prime] {δ s : Qb} {F : Fld} {A : Type} [CommRing A] {J : Ideal A} {T : Finset ℕ}
  {F₀ : Fld} {V : Finset (Ideal Zb)} {D : Type} [CommRing D] {ρl : Ideal Zb → G → GL (Fin p) D} {f : D →+* A}
  {r : G → GL (Fin p) (A ⧸ J)}

def Kf (δ s : Qb) (F : Fld) (p : ℕ) : Fld :=
  ((F ⊔ IntermediateField.adjoin ℚ {δ}) ⊔ IntermediateField.adjoin ℚ {s}) ⊔ cyc p

lemma mem_Kf {g : G} (hg : g ∈ Gal (Kf δ s F p)) : g ∈ Gal F ∧ g δ = δ ∧ g s = s := by
  have h1 := (mem_Gal_sup (k := (F ⊔ IntermediateField.adjoin ℚ {δ}) ⊔ IntermediateField.adjoin ℚ {s})
    (k' := cyc p)).1 hg
  have h2 := (mem_Gal_sup (k := F ⊔ IntermediateField.adjoin ℚ {δ}) (k' := IntermediateField.adjoin ℚ {s})).1 h1.1
  have h3 := (mem_Gal_sup (k := F) (k' := IntermediateField.adjoin ℚ {δ})).1 h2.1
  exact ⟨h3.1, mem_Gal_adjoin.1 h3.2, mem_Gal_adjoin.1 h2.2⟩

lemma Kf_fd (hF : FiniteDimensional ℚ F) : FiniteDimensional ℚ (Kf δ s F p) :=
  fd_sup (fd_sup (fd_sup hF (fd_adjoin δ)) (fd_adjoin s)) (fd_cyc hp.out.pos)

lemma le_Kf : F ≤ Kf δ s F p := le_sup_left.trans (le_sup_left.trans le_sup_left)
lemma cyc_le_Kf : cyc p ≤ Kf δ s F p := le_sup_right

lemma exists_localData_above_p (h : Hyp p δ s F A J T F₀ V D ρl f r) (hDC : LiftsDifferByCocycle) {ρ₁ : Rep p A} (h1 : IsLift δ s F ρ₁)
    (h3 : Over (Gal F) J ρ₁ r) {P : Ideal Zb} (hAP : ∃ P₀ ∈ V, ∃ g ∈ Gal (kF δ F₀), P = g • P₀) :
    ∃ (σ' : Rep p A) (z : G → Matrix (Fin p) (Fin p) J), LocHom δ (AutomorphyLiftingStatement.loc F P) σ' ∧ Over (AutomorphyLiftingStatement.loc F P) J σ' r ∧
      Z1 (AutomorphyLiftingStatement.loc F P) (fun g => actAddMonoidHom δ s g) z ∧ IsLocallyConstantOnSubgroup (AutomorphyLiftingStatement.loc F P) z ∧
      (∀ g ∈ AutomorphyLiftingStatement.loc F P, σ' g = opU J h.jj (z g) * ρ₁ g) ∧ ∃ P₀ ∈ V, ∃ g ∈ Gal (kF δ F₀), P = g • P₀ ∧
      ∃ R : GL (Fin p) A, ∀ x ∈ AutomorphyLiftingStatement.loc F P, σ' x = R * push f (ρl P₀) (g⁻¹ * x * g) * R⁻¹ := by
  obtain ⟨P₀, hP₀, g, hg, rfl⟩ := hAP
  obtain ⟨R, hl, ho⟩ := std_lift h hP₀ hg
  obtain ⟨z, hz, hzs, hzr⟩ := loc_data h hDC h1 h3 inf_le_right hl ho
  exact ⟨_, z, hl, ho, hz, hzs, hzr, P₀, hP₀, g, hg, rfl, R, fun x _ => by simp only [th1]⟩

lemma exists_localData_away_from_p (h : Hyp p δ s F A J T F₀ V D ρl f r) (hDC : LiftsDifferByCocycle) (hLU : LocUnr) {ρ₁ : Rep p A}
    (h1 : IsLift δ s F ρ₁) (h3 : Over (Gal F) J ρ₁ r) {P : Ideal Zb} (hP : P.IsMaximal) (hpP : (p : Zb) ∉ P) :
    ∃ (σ' : Rep p A) (z : G → Matrix (Fin p) (Fin p) J), LocHom δ (AutomorphyLiftingStatement.loc F P) σ' ∧ Over (AutomorphyLiftingStatement.loc F P) J σ' r ∧
      Z1 (AutomorphyLiftingStatement.loc F P) (fun g => actAddMonoidHom δ s g) z ∧ IsLocallyConstantOnSubgroup (AutomorphyLiftingStatement.loc F P) z ∧
      (∀ g ∈ AutomorphyLiftingStatement.loc F P, σ' g = opU J h.jj (z g) * ρ₁ g) ∧ ∀ g ∈ Ine P ⊓ Gal F, σ' g = 1 := by
  obtain ⟨σ', hl, ho, hu⟩ := hLU p δ s F A J h.p7 h.ok h.complete₅ h.fin h.jj r P h.lift hP (h.unr P hP hpP)
  obtain ⟨z, hz, hzs, hzr⟩ := loc_data h hDC h1 h3 inf_le_right hl ho
  exact ⟨σ', z, hl, ho, hz, hzs, hzr, hu⟩
end
end ArtinGaloisProofs.QuadraticCharacterAdjoint
