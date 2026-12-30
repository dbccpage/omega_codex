import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.TopCase
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.Parameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.TotallyComplexExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.TotallyComplexField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Weight
import Gln.ArtinConjecture.GaloisFields.RealGroups.LocalParameters.ArchimedeanPlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.VectorExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.ZetaTower.Step
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Wigner
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open LocallySymmetricDeRham (IsIsotypicVector OpenLev latticeImage)
open ArtinGalois.RCt ArtinGalois.ArchimedeanStandardDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {P Q : AutomorphicRepresentationsGL.Cusp E (Fin N)}

theorem parD : ParDAll := ArtinGaloisProofs.ParameterInduction.parDAll_of hWD_holds step_holds
  (topOfOf_holds ⟨hWD_holds, gNEx_holds, cuspN_holds, cohN_holds, wtN_holds, archN_holds, vecN_holds, zStep_holds⟩ wignerLemmaHarmonicForms_holds psiN_holds)

theorem exists_mem_isobaric_of_satake_eq (pos : 0 < N) {B : AutomorphicTensorProduct.Isob E} (rk : AutomorphicTensorProduct.rank B = N)
    (h : ∀ᶠ v in cofinite, ∀ j ∈ Finset.Icc 1 N, UnitaryTraceFormula.ev v N j (RamanujanSelberg.satR P v) = UnitaryTraceFormula.ev v N j (AutomorphicTensorProduct.satI B v)) : ∃ π ∈ B, π.1 = ⟨N, P⟩ := by
  classical
  let π : AutomorphicTensorProduct.CF E := ⟨⟨N, P⟩, pos⟩
  have sph (B : AutomorphicTensorProduct.Isob E) : ∀ᶠ v in cofinite, AutomorphicTensorProduct.SphI B v :=
    ((eventually_all_finset B.toFinset).2 fun π _ => AutomorphicTensorProduct.glob_sph CyclicBaseChange.Top.inn π).mono fun _ h π m => h π (Multiset.mem_toFinset.2 m)
  obtain ⟨_, a, b⟩ := AutomorphicTensorProduct.exists_common_member_of_satake_eq CyclicBaseChange.Top.inn {π} B (by
    filter_upwards [h, sph B, sph {π}] with v h b a
    refine UnitaryTraceFormula.ExpansionSeparation.multiset_eq_of_esymm_eq₄ (N := N) (AutomorphicTensorProduct.card_isobaricSatake_of_spherical CyclicBaseChange.Top.inn a) ((AutomorphicTensorProduct.card_isobaricSatake_of_spherical CyclicBaseChange.Top.inn b).trans rk) fun j l => ?_
    obtain rfl | p := j.eq_zero_or_pos
    · simp [Multiset.esymm]
    rw [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    exact mul_left_cancel₀ (by simp [(SymplecticTransfer.residueCard_pos₃ v).ne']) (h j (Finset.mem_Icc.2 ⟨p, l⟩))) (by simp)
  exact ⟨π, Multiset.mem_singleton.1 a ▸ b, rfl⟩

theorem eq_of_ev (pos : 0 < N) (h : ∀ᶠ v in cofinite, ∀ j ∈ Finset.Icc 1 N, UnitaryTraceFormula.ev v N j (RamanujanSelberg.satR P v) = UnitaryTraceFormula.ev v N j (RamanujanSelberg.satR Q v)) : P = Q := by
  let π : AutomorphicTensorProduct.CF E := ⟨⟨N, Q⟩, pos⟩
  obtain ⟨_, m, e⟩ := exists_mem_isobaric_of_satake_eq (P := P) pos (B := {π}) rfl (by simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]; exact h)
  rw [Multiset.mem_singleton.1 m] at e
  exact (eq_of_heq (Sigma.mk.inj e).2).symm

theorem not_isobaricSum_of_satake (pos : 0 < N) {S : Finset (Pl E)} {c : Pl E → ℕ → ℂ} (h : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j (RamanujanSelberg.satR P v)) : ¬ IsIsobaricSystem N 2 S c := by
  rintro ⟨B, two, rk, -, e⟩
  obtain ⟨π, m, eq⟩ := exists_mem_isobaric_of_satake_eq pos rk (S.eventually_cofinite_notMem.mono fun v n j m => (h v n j m).symm.trans ((e v n).2 j m))
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem m
  induction B using Multiset.induction with
  | empty => simp at two
  | cons ρ B =>
    have : π.rk = N := congrArg Sigma.fst eq
    have : 0 < ρ.rk := ρ.2
    simp only [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons] at rk; omega

theorem dbl_eq {v} {z : (P.loc v).Y} (z0 : z ≠ 0) (h : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), (P.loc v).π k z = z) {j} (l : j ≤ N) :
    (P.loc v).π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N j)) z = UnitaryTraceFormula.ev v N j (RamanujanSelberg.satR P v) • z :=
  (AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 E v _ (UnitaryTraceFormula.tk v _ j)).1 z).trans (UnitaryTraceFormula.LocalRepresentationTraces.hk_tk_eq_ev_sat_smul (LocalCoefficients.locF_holds _ _ P v).1.1 ⟨z, z0, h⟩ l h)

theorem level_mono_places {L : Level ℂ (GLa E N)} {S S'} (h : IsLevelOutsideGL L S) (le : S ⊆ S') : IsLevelOutsideGL L S' :=
  ⟨h.prod.imp fun _ h => ⟨h.1, h.2.1, fun w n => h.2.2 w (mt (@le w) n)⟩, h.ker.imp fun _ h => ⟨h.1, fun w n => h.2.1 w (mt (@le w) n), h.2.2⟩⟩

end ArtinSoluble.X.CuspidalCohomology
