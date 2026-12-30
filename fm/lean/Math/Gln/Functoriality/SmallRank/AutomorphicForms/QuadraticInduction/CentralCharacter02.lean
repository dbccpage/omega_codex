import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.CountingPlaces
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.CharacterGammaInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction.QuadraticCharacterInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
abbrev rs (h : k ≤ k') (χ : Hecke k') : Hecke k := letI := (incl h).toAlgebra; res χ
theorem restriction_local_component (h : k ≤ k') (χ : Hecke k') (v : AutomorphicTensorProduct.Pl k) (b : (ptV k v).Kˣ) (g : AutomorphicTensorProduct.Pl k' → ℂˣ)
    (H : ∀ w (hw : w ∈ WeilDeligneTheory.F.PlacesOverHom (incl h) v), χ.loc w (Units.map (WeilDeligneTheory.F.exT (c := incl h) ⟨w, hw⟩).toMonoidHom b) = g w) :
    lch (rs h χ) v b = ∏ w ∈ ov h v, g w := by
  let _ := (incl h).toAlgebra
  have e1 := res_loc χ v b
  rw [← AutomorphicTensorProduct.Tv_incl_eq_ov]
  refine e1.trans ((Fintype.prod_congr _ (fun w : WeilDeligneTheory.F.PlacesOverHom (incl h) v => g w.1) fun w => H w.1 w.2).trans ?_)
  exact Finset.prod_coe_sort _ g
theorem norm_f {A B : Type} [Field A] [Field B] (f : A →+* B) (x : A) {n : ℕ}
    (hr : (letI := f.toAlgebra; Module.finrank A B) = n) : (letI := f.toAlgebra; Algebra.norm A (f x)) = x ^ n := by
  let _ := f.toAlgebra
  exact (Algebra.norm_algebraMap (S := B) x).trans (by rw [hr])
theorem norm_square_aux (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {f : (ptV k v).K →+* (ptV k' w).K} (hf : WeilDeligneTheory.F.Ex (incl h) f)
    (hr : (letI := f.toAlgebra; Module.finrank (ptV k v).K (ptV k' w).K) = 2) (b : (ptV k v).Kˣ) :
    LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV k' w) h (Units.map f.toMonoidHom b) = b ^ 2 := by
  let _ := (incl h).toAlgebra
  refine Units.ext ?_
  refine (DFunLike.congr_fun (AutomorphicRepresentationsGL.localNorm_eq (K := k) (L := k') (v := v) (w := w) (f := f) hf) (f b)).trans ?_
  exact norm_f f _ hr
theorem omgFin (P : AutomorphicTensorProduct.Places) : CentralCharacterFinitePlace := by
  intro k k' _ _ s σ η C χ v hb
  rw [bind_support_of_characters (datum_mem_continuous_character P hb)]
  have e0 : lch (inducedCentralCharacter C χ) v = lch (rs C.le χ) v * lch η v := localCharacter_mul _ _ v
  rw [e0]
  by_cases hv : SplitIn C.le v
  · have η1 : lch η v = 1 := (splitIn_iff_loc_eq_one P C v).1 hv
    rw [η1, mul_one (lch (rs C.le χ) v), Dat, if_pos hv]
    have e1 : ccM ((ov C.le v).val.map (dS C χ v)) = ∏ w ∈ ov C.le v, cc (dS C χ v w) := by
      simp only [ccM, Multiset.map_map]; rfl
    rw [e1]
    refine MonoidHom.ext fun b => ?_
    rw [MonoidHom.finsetProd_apply]
    refine restriction_local_component C.le χ v b _ fun w hw => ?_
    have wm : w ∈ ov C.le v := by rw [← AutomorphicTensorProduct.Tv_incl_eq_ov]; exact hw
    obtain ⟨e, he, h⟩ := exists_SplE_dS_eq_of_splitIn (χ := χ) P hv wm
    rw [h, centralChar_charClass (cont_comp e he.1 (continuous_heckeChar_localChar χ w))]
    have u := (WeilDeligneTheory.F.isContinuousExtension_placesOverHom (c := incl C.le) ⟨w, hw⟩).uniq he
    rw [u]; rfl
  · obtain ⟨w, hw⟩ := (not_splitIn_iff_exists_ov_eq_singleton P C v).1 hv
    have wm : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
    obtain ⟨hφc, hφN⟩ := φN_spec (χ := χ) P hv hb
    have hcard := AutomorphicTensorProduct.card_mul C Nat.prime_two v
    rw [hw, Finset.card_singleton, one_mul] at hcard
    have cη : Continuous (lch η v) := Hecke.loc_cont η v
    rw [Dat, if_neg hv, Multiset.insert_eq_cons, multisetCentralChar_cons, multisetCentralChar_singleton, centralChar_charClass hφc, centralChar_charClass (cont_mul hφc cη)]
    have key : lch (rs C.le χ) v = φN C χ v * φN C χ v := by
      refine MonoidHom.ext fun b => ?_
      have := restriction_local_component C.le χ v b (fun _ => φN C χ v b * φN C χ v b) fun w' hw' => by
        have wm' : w' ∈ ov C.le v := by rw [← AutomorphicTensorProduct.Tv_incl_eq_ov]; exact hw'
        rw [hw, Finset.mem_singleton] at wm'
        subst wm'
        have e3 := hφN w' wm
        have e4 : (lch χ w') (Units.map (WeilDeligneTheory.F.exT (c := incl C.le) ⟨w', hw'⟩).toMonoidHom b) = φN C χ v (b ^ 2) := by
          rw [← e3, characterCompNorm_apply]
          refine congrArg (φN C χ v) (norm_square_aux C.le (f := WeilDeligneTheory.F.exT (c := incl C.le) ⟨w', hw'⟩) (WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨w', hw'⟩) ?_ b)
          exact (AutomorphicTensorProduct.local_degree_eq_index_ker C Nat.prime_two v w' (mem_placesOver₆.1 wm) _ (WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨w', hw'⟩)).trans hcard
        refine e4.trans ?_
        rw [map_pow, sq]
      rw [this, hw, Finset.prod_singleton]; rfl
    rw [key, mul_assoc (φN C χ v) (φN C χ v) (lch η v)]
end BaseChangeAndInduction.CharacterGammaInduction
