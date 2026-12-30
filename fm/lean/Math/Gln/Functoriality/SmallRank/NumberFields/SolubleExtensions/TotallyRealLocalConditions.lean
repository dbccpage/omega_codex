import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SolubleExtension
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields.AuxiliaryFieldExistence
open EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces TotallyRealModularity.FrobeniusRootsBaseChange
variable {F X Y : Fld} [NumberField F]

theorem exists_soluble_three_local_conditions (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) (hF : TR F) (fX : FiniteDimensional ℚ X) (gX : GalOver F X)
    (fY : FiniteDimensional ℚ Y) (gY : GalOver F Y) (U V : Set (Ideal Zb)) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (hU : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U) (hV : ∀ P ∈ V, ∀ g ∈ Gal F, g • P ∈ V) :
    ∃ K : Fld, SolStep F K ∧ TR K ∧ ∀ (P : Ideal Zb) (hP : P.IsMaximal), ¬ Off B P →
      (P ∈ U → loc K P = loc X P) ∧ (P ∉ U → P ∈ V → loc K P = loc Y P) ∧
      (P ∉ U → P ∉ V → loc K P = loc F P) := by
  choose Pv hPv ho using WeilDeligneTheory.exists_over F
  obtain ⟨S, hS⟩ := exists_places F B hB
  let M : HeightOneSpectrum (𝓞 F) → Fld := fun v => if Pv v ∈ U then X else if Pv v ∈ V then Y else F
  have gF : GalOver F F := ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  have gM : ∀ v, GalOver F (M v) ∧ FiniteDimensional ℚ (M v) := fun v => by
    by_cases h : Pv v ∈ U
    · have e : M v = X := by simp only [M, if_pos h]
      rw [e]; exact ⟨gX, fX⟩
    · by_cases c : Pv v ∈ V
      · have e : M v = Y := by simp only [M, if_neg h, if_pos c]
        rw [e]; exact ⟨gY, fY⟩
      · have e : M v = F := by simp only [M, if_neg h, if_neg c]
        rw [e]; exact ⟨gF, hF.1⟩
  obtain ⟨K, s, -, lK, rK⟩ := h21 F F inferInstance gF S Finset.univ Pv M (fun _ => True) fun v _ =>
    ⟨hPv v, ho v, (gM v).1.1, (gM v).2, fun g hg x hx =>
      ⟨(CharactersWithLocalConditions.Dec _).mul_mem ((CharactersWithLocalConditions.Dec _).mul_mem hg.1 hx.1) ((CharactersWithLocalConditions.Dec _).inv_mem hg.1), (gM v).1.2 g hg.2 x hx.2⟩⟩
  have gK := WeilDeligneTheory.SolStep.galOver s
  refine ⟨K, s, ⟨s.2.1, ⟨fun v => ?_⟩⟩, fun P hP off => ?_⟩
  · have := s.2.1
    have := CharactersWithLocalConditions.nf K
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    obtain ⟨φ, hφ⟩ := exists_ext K v.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    have h4 := (rK _ (Finset.mem_univ _) (hF.2.isReal _) c ⟨φ, rfl, hc⟩).2 trivial
    ext x
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← hφ, ← hc, mem_Gal.1 h4 x x.2]
  · have : ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal := by
      simp only [Off, not_forall, not_not] at off
      obtain ⟨p, hp, hp', hpP⟩ := off
      have := hP
      exact ⟨placeUnderMaximalIdeal₃ F P, (hS _).2 ⟨p, hp, (nat_mem_under F P p).2 hpP⟩, rfl⟩
    obtain ⟨v, hv, hv'⟩ := this
    have := hPv v
    have := hP
    obtain ⟨g, hg, rfl⟩ := trans_primes F (Pv v) P ((ho v).trans hv'.symm)
    have e : loc K (g • Pv v) = loc (M v) (g • Pv v) := by
      ext x
      rw [loc_smul gK hg, loc_smul (gM v).1 hg, lK v hv]
    have e' : g • Pv v ∈ U ↔ Pv v ∈ U := ⟨fun h => by
      simpa using hU _ h g⁻¹ (inv_mem hg), fun h => hU _ h g hg⟩
    have e'' : g • Pv v ∈ V ↔ Pv v ∈ V := ⟨fun h => by
      simpa using hV _ h g⁻¹ (inv_mem hg), fun h => hV _ h g hg⟩
    refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_⟩
    · rw [e, show M v = X by simp only [M, if_pos (e'.1 h)]]
    · rw [e, show M v = Y by simp only [M, if_neg (fun z => h (e'.2 z)), if_pos (e''.1 h')]]
    · rw [e, show M v = F by simp only [M, if_neg (fun z => h (e'.2 z)), if_neg (fun z => h' (e''.2 z))]]

end ModularityOverCMFields.AuxiliaryFieldExistence
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields.GaloisClosureCompletion
open EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces TotallyRealModularity.FrobeniusRootsBaseChange ModularityOverCMFields.AuxiliaryFieldExistence
variable {F X Y L : Fld} [NumberField F]

theorem exists_soluble_four_local_conditions (h21 : WeilDeligneTheory.SolvableExtPrescribedCompletions) (hF : TR F) (fX : FiniteDimensional ℚ X) (gX : GalOver F X)
    (fY : FiniteDimensional ℚ Y) (gY : GalOver F Y) (fL : FiniteDimensional ℚ L) (gL : GalOver F L)
    (U V W : Set (Ideal Zb)) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (hU : ∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U) (hV : ∀ P ∈ V, ∀ g ∈ Gal F, g • P ∈ V)
    (hW : ∀ P ∈ W, ∀ g ∈ Gal F, g • P ∈ W) :
    ∃ K : Fld, SolStep F K ∧ TR K ∧ ∀ (P : Ideal Zb) (hP : P.IsMaximal), ¬ Off B P →
      (P ∈ U → loc K P = loc X P) ∧ (P ∉ U → P ∈ V → loc K P = loc Y P) ∧
      (P ∉ U → P ∉ V → P ∈ W → loc K P = loc L P) ∧ (P ∉ U → P ∉ V → P ∉ W → loc K P = loc F P) := by
  choose Pv hPv ho using WeilDeligneTheory.exists_over F
  obtain ⟨S, hS⟩ := exists_places F B hB
  let M : HeightOneSpectrum (𝓞 F) → Fld := fun v => if Pv v ∈ U then X else if Pv v ∈ V then Y else if Pv v ∈ W then L else F
  have gF : GalOver F F := ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  have gM : ∀ v, GalOver F (M v) ∧ FiniteDimensional ℚ (M v) := fun v => by
    by_cases h : Pv v ∈ U
    · have e : M v = X := by simp only [M, if_pos h]
      rw [e]; exact ⟨gX, fX⟩
    · by_cases c : Pv v ∈ V
      · have e : M v = Y := by simp only [M, if_neg h, if_pos c]
        rw [e]; exact ⟨gY, fY⟩
      · by_cases w : Pv v ∈ W
        · have e : M v = L := by simp only [M, if_neg h, if_neg c, if_pos w]
          rw [e]; exact ⟨gL, fL⟩
        · have e : M v = F := by simp only [M, if_neg h, if_neg c, if_neg w]
          rw [e]; exact ⟨gF, hF.1⟩
  obtain ⟨K, s, -, lK, rK⟩ := h21 F F inferInstance gF S Finset.univ Pv M (fun _ => True) fun v _ =>
    ⟨hPv v, ho v, (gM v).1.1, (gM v).2, fun g hg x hx =>
      ⟨(CharactersWithLocalConditions.Dec _).mul_mem ((CharactersWithLocalConditions.Dec _).mul_mem hg.1 hx.1) ((CharactersWithLocalConditions.Dec _).inv_mem hg.1), (gM v).1.2 g hg.2 x hx.2⟩⟩
  have gK := WeilDeligneTheory.SolStep.galOver s
  refine ⟨K, s, ⟨s.2.1, ⟨fun v => ?_⟩⟩, fun P hP off => ?_⟩
  · have := s.2.1
    have := CharactersWithLocalConditions.nf K
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    obtain ⟨φ, hφ⟩ := exists_ext K v.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    have h4 := (rK _ (Finset.mem_univ _) (hF.2.isReal _) c ⟨φ, rfl, hc⟩).2 trivial
    ext x
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← hφ, ← hc, mem_Gal.1 h4 x x.2]
  · have : ∃ v ∈ S, P.under (𝓞 F) = v.asIdeal := by
      simp only [Off, not_forall, not_not] at off
      obtain ⟨p, hp, hp', hpP⟩ := off
      have := hP
      exact ⟨placeUnderMaximalIdeal₃ F P, (hS _).2 ⟨p, hp, (nat_mem_under F P p).2 hpP⟩, rfl⟩
    obtain ⟨v, hv, hv'⟩ := this
    have := hPv v
    have := hP
    obtain ⟨g, hg, rfl⟩ := trans_primes F (Pv v) P ((ho v).trans hv'.symm)
    have e : loc K (g • Pv v) = loc (M v) (g • Pv v) := by
      ext x
      rw [loc_smul gK hg, loc_smul (gM v).1 hg, lK v hv]
    have e' : g • Pv v ∈ U ↔ Pv v ∈ U := ⟨fun h => by
      simpa using hU _ h g⁻¹ (inv_mem hg), fun h => hU _ h g hg⟩
    have e'' : g • Pv v ∈ V ↔ Pv v ∈ V := ⟨fun h => by
      simpa using hV _ h g⁻¹ (inv_mem hg), fun h => hV _ h g hg⟩
    have e3 : g • Pv v ∈ W ↔ Pv v ∈ W := ⟨fun h => by
      simpa using hW _ h g⁻¹ (inv_mem hg), fun h => hW _ h g hg⟩
    refine ⟨fun h => ?_, fun h h' => ?_, fun h h' w => ?_, fun h h' w => ?_⟩
    · rw [e, show M v = X by simp only [M, if_pos (e'.1 h)]]
    · rw [e, show M v = Y by simp only [M, if_neg (fun z => h (e'.2 z)), if_pos (e''.1 h')]]
    · rw [e, show M v = L by
        simp only [M, if_neg (fun z => h (e'.2 z)), if_neg (fun z => h' (e''.2 z)), if_pos (e3.1 w)]]
    · rw [e, show M v = F by
        simp only [M, if_neg (fun z => h (e'.2 z)), if_neg (fun z => h' (e''.2 z)), if_neg (fun z => w (e3.2 z))]]

end ModularityOverCMFields.GaloisClosureCompletion
end
end
