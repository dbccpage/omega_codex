import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ConjugateFormLevel
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem smul_max (g : AbsGaloisRat) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb g)

theorem exists_place_under_isMaximal (K : Fld) [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) : ∃ w : RamanujanSelberg.Pl K, Lies P w := by
  have := hP
  have hm : (P.under (𝓞 K)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact ⟨⟨P.under (𝓞 K), hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩,
    hP, rfl⟩

variable {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} [CanP] (Y : Cyc A A' f)

theorem fixF : Y.γ⁻¹ ∈ Gal D.F := inv_mem (ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le D.hFK Y.hγ.1)

theorem place_below_eq_of_conjugate_ideal {P : Ideal Zb} {v v' : RamanujanSelberg.Pl D'.F} (hv : Lies P v) (hv' : Lies (Y.γ⁻¹ • P) v') :
    AutomorphicTensorProduct.und Y.L.hF v = AutomorphicTensorProduct.und Y.L.hF v' := by
  refine HeightOneSpectrum.ext ?_
  rw [← AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := Y.L.hF) hv.2, ← AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := Y.L.hF) hv'.2]
  exact (ArtinGaloisProofs.InducedHodgeTateWeightStep.same_smul (fixF Y) P).symm

theorem mem_P (v : RamanujanSelberg.Pl D'.F) : v ∈ D'.P ↔ AutomorphicTensorProduct.und Y.L.hF v ∈ D.P :=
  ⟨fun h => by
    obtain ⟨u, hu, huv⟩ := (Y.L.hP v).1 h
    exact ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver Y.L.hF huv ▸ hu,
   fun h => (Y.L.hP v).2 ⟨_, h, ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow Y.L.hF v⟩⟩

theorem mem_S0 (h0 : D'.S0p) (v : RamanujanSelberg.Pl D'.F) :
    v ∈ D'.S0 ↔ (B.p : 𝓞 D.F) ∈ (AutomorphicTensorProduct.und Y.L.hF v).asIdeal := by
  rw [h0 v, AutomorphicTensorProduct.placeBelow_asIdeal_eq, Ideal.mem_comap, map_natCast]

theorem in_iff (Z : Set (RamanujanSelberg.Pl D'.F)) (hZ : ∀ v v', AutomorphicTensorProduct.und Y.L.hF v = AutomorphicTensorProduct.und Y.L.hF v' → (v ∈ Z → v' ∈ Z))
    {P : Ideal Zb} {w w' : RamanujanSelberg.Pl D'.K} (hw : Lies P w) (hw' : Lies (Y.γ⁻¹ • P) w') : D'.LiesAbovePlaceSet₂ Z w ↔ D'.LiesAbovePlaceSet₂ Z w' := by
  have hv : Lies P (AutomorphicTensorProduct.und D'.hFK w) := ⟨hw.1, AutomorphicTensorProduct.under_eq_placeUnder_of_under hw.2⟩
  have hv' : Lies (Y.γ⁻¹ • P) (AutomorphicTensorProduct.und D'.hFK w') := ⟨hw'.1, AutomorphicTensorProduct.under_eq_placeUnder_of_under hw'.2⟩
  have hu := place_below_eq_of_conjugate_ideal Y hv hv'
  constructor
  · rintro ⟨v, hvZ, hov⟩
    rw [ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver D'.hFK hov] at hvZ
    exact ⟨_, hZ _ _ hu hvZ, ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow _ _⟩
  · rintro ⟨v, hvZ, hov⟩
    rw [ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver D'.hFK hov] at hvZ
    exact ⟨_, hZ _ _ hu.symm hvZ, ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow _ _⟩

theorem in_sdiff_iff_of_conjugate (h0 : D'.S0p) {P : Ideal Zb} {w w' : RamanujanSelberg.Pl D'.K} (hw : Lies P w) (hw' : Lies (Y.γ⁻¹ • P) w') :
    D'.LiesAbovePlaceSet₂ (↑D'.S0 \ D'.P) w ↔ D'.LiesAbovePlaceSet₂ (↑D'.S0 \ D'.P) w' := by
  refine in_iff Y _ (fun v v' e h => ?_) hw hw'
  obtain ⟨h1, h2⟩ := h
  refine ⟨(mem_S0 Y h0 v').2 (e ▸ (mem_S0 Y h0 v).1 h1), fun h3 => h2 ((mem_P Y v).2 (e ▸ (mem_P Y v').1 h3))⟩

theorem in_union_iff_of_conjugate (h0 : D'.S0p) {n : ℕ} (h1 : ∀ i', PlaceLiesAbove (D'.q i' n) (D.q (Y.L.ρ i') n))
    (h2 : ∀ i v', PlaceLiesAbove v' (D.q i n) → ∃ i', v' = D'.q i' n) {P : Ideal Zb} {w w' : RamanujanSelberg.Pl D'.K} (hw : Lies P w)
    (hw' : Lies (Y.γ⁻¹ • P) w') : D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w ↔ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w' := by
  refine in_iff Y _ (fun v v' e h => ?_) hw hw'
  rcases h with h | h
  · exact Or.inl ((mem_S0 Y h0 v').2 (e ▸ (mem_S0 Y h0 v).1 h))
  · right
    by_cases hn : n = 0
    · simp [Datum.AuxiliaryPlaceSet₂, hn] at h
    · simp only [Datum.AuxiliaryPlaceSet₂, hn, if_false, Set.mem_range] at h ⊢
      obtain ⟨i, rfl⟩ := h
      have he := (ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver Y.L.hF (h1 i)).trans e
      obtain ⟨i', hi'⟩ := h2 _ v' (he ▸ ArtinGaloisProofs.F8T_form.place_liesOver_placeBelow Y.L.hF v')
      exact ⟨i', hi'.symm⟩

end ArtinGaloisProofs.ConjugateFormLevel
