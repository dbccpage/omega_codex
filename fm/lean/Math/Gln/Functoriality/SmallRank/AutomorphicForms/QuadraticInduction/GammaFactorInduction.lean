import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.Main
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.CharacterGammaInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.QuadraticCharacterInduction BaseChangeAndInduction.SupportCharacterSeparation
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem localCharacter_one₂ (w : AutomorphicTensorProduct.Pl k) : lch (Hecke.one k) w = 1 :=
  show (Hecke.one k).loc w = 1 from MonoidHom.ext fun a => by rw [Hecke.loc_apply]; rfl
theorem not_bad_one (C : CycExt k k' 2 s σ η) (v : AutomorphicTensorProduct.Pl k) : ¬ Bad C (Hecke.one k') v := fun ⟨_, w, _, h⟩ =>
  h ⟨0, by rw [localCharacter_one₂, nu_zero]⟩
theorem dat_one (P : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (v : AutomorphicTensorProduct.Pl k) :
    Dat C (Hecke.one k') v = {ch 1, ch (lch η v)} := by
  by_cases hv : SplitIn C.le v
  · have e : lch η v = 1 := (splitIn_iff_loc_eq_one P C v).1 hv
    have h : ∀ w ∈ (ov C.le v).val, dS C (Hecke.one k') v w = ch 1 := fun w hw => by
      obtain ⟨e, -, h⟩ := exists_SplE_dS_eq_of_splitIn (χ := Hecke.one k') P hv hw
      rw [h, localCharacter_one₂]; congr 1
    rw [Dat, if_pos hv, Multiset.map_congr rfl h, Multiset.map_const', Finset.card_val, card_placesAbove_of_split C hv, e]
    rfl
  · obtain ⟨hφc, hφN⟩ := φN_spec (χ := Hecke.one k') P hv (not_bad_one C v)
    obtain ⟨w, hw⟩ := (not_splitIn_iff_exists_ov_eq_singleton P C v).1 hv
    have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
    obtain ⟨-, hker, -, -⟩ := quadratic_place_above_properties P C (mem_placesOver₆.1 wm)
    obtain ⟨i, hi0⟩ := (hker _ hφc).1 ((hφN w wm).trans (localCharacter_one₂ w))
    have hi : φN C (Hecke.one k') v = lch η v ^ i := hi0
    have hsq : lch η v ^ 2 = 1 := quadraticCharacter_loc_sq P C v
    rw [Dat, if_neg hv, hi]
    rcases pow_two_cases hsq i with e | e
    · rw [show lch η v ^ i = 1 from e, one_mul (lch η v)]
    · rw [show lch η v ^ i = lch η v from e, show lch η v * lch η v = 1 from (pow_two (lch η v)).symm.trans hsq]
      exact Multiset.pair_comm _ _
def pi2 (η : Hecke k) : Fin 2 → CF k := ![o1 k, cf η.cusp one_pos]
theorem sph_hecke (G : Glob) {ξ : Hecke k} {v : AutomorphicTensorProduct.Pl k} {z : ℂ} (h : lch ξ v = nu _ z) : ((cf ξ.cusp one_pos).f.loc v).Sph :=
  (sat_hecke G ξ v h).1
theorem weakInduction_one (P : AutomorphicTensorProduct.Places) (G : Glob) (C : CycExt k k' 2 s σ η) :
    IsWeakAutomorphicInduction C.le {o1 k'} (Finset.univ.val.map (pi2 η)) := by
  have hA : Finset.univ.val.map (pi2 η) = {o1 k, cf η.cusp one_pos} := by
    rfl
  rw [hA]
  refine isWeakInduction_of_support_eq (χ := Hecke.one k') P G ∅ (fun v h => absurd h (not_bad_one C v)) _ fun v _ => ⟨?_, fun hu => ?_⟩
  · rw [bind_support_of_characters (datum_mem_continuous_character P (not_bad_one C v)), dat_one P C]
    have a1 : supp (localComponentClass (o1 k).f v) = {ch 1} := by rw [localComponent_o1_eq_trivial_character]; exact (cuspidal_charClass continuous_const).supp
    have a2 : supp (localComponentClass (cf η.cusp one_pos).f v) = {ch (lch η v)} := supp_hecke η v
    simp only [isobaricSupport, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, a1, a2]
    rfl
  · intro π hm
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact sph_hecke G (ξ := Hecke.one k) (z := 0) (by rw [localCharacter_one₂, nu_zero])
    · obtain ⟨z, hz⟩ := hu (ch (lch η v)) (by rw [dat_one P C]; simp)
      exact sph_hecke G (charClass_injective hz)
theorem gamInd (L : GammaComparisonOverExtensions) (G : Glob) (P : AutomorphicTensorProduct.Places) : GamInd := by
  intro k k' _ _ s σ η C
  have uη : UH η := isUnitaryHeckeCharacter_of_cyclic_prime C Nat.prime_two
  obtain ⟨c, c0, c1, c2, -⟩ := finprod_const_mul_archimedean_gamma_eq L G C.le (o1 k') (pi2 η) o1_u (fun j => by
    fin_cases j
    · exact o1_u
    · exact (Hecke.unitary_iff _).2 uη) (weakInduction_one P G C)
  refine ⟨c, c0, c1, fun v φ hφ => (MeromorphicEq.of_eq fun s => ?_).trans ((c2 v φ hφ).trans (MeromorphicEq.of_eq fun s => ?_))⟩
  · exact Finset.prod_congr rfl fun w _ => by rw [localComponent_o1_eq_trivial_character]
  · have g : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
    have cη : Continuous (lch η v) := Hecke.loc_cont η v
    rw [Fin.prod_univ_two]
    have e1 : localComponentClass (pi2 η 0).f v = ch 1 := localComponent_o1_eq_trivial_character
    have e2 : localComponentClass (pi2 η 1).f v = tw (lch η v) (ch 1) := by
      rw [twist_charClass, mul_one (lch η v)]; exact localComponentClass_hecke₂ η v
    rw [e1, e2, gam_tw_move g cη (by rw [dim_charClass continuous_const]; exact one_pos) (cuspidal_charClass hφ).pos
      (generic_chr g continuous_const) (generic_chr g hφ), twist_charClass, mul_comm (lch η v) φ, mul_assoc]
end BaseChangeAndInduction.CharacterGammaInduction
