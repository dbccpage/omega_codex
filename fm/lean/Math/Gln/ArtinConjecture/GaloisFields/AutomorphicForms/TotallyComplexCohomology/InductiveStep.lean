import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.HighestWeightData
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.SatakeIsobaricSum
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.PrincipalLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.Levi
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Smoothing
set_option autoImplicit false
open scoped NumberField Matrix Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.t5_step
open AutomorphicCohomology AutomorphicCohomology.ProductLevelAction AutomorphicCohomology.ParabolicPrincipalLevel
variable {E : CharactersWithLocalConditions.Fld} [NumberField E]
theorem principalLevel_isLevel_all_ranks (m : Pl E → ℕ) (S : Finset (Pl E)) (hm : ∀ v ∉ S, m v = 0) (N : ℕ) : IsProductLevelGL (principalLevel₂ (E := E) N m) S := by
  have h0 : ∀ w ∉ S, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) = SymplecticTransfer.IntegralGLSubgroup w (Fin N) := fun w hw => by
    rw [hm w hw]; exact (UnitaryTraceFormula.os0 E w N).2.2.2.2.1
  have hJ : IsLev fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) :=
    ⟨fun w => ⟨((UnitaryTraceFormula.os0 E w N).2.2.2.2.2.1 (m w)).1, fun g hg => (((UnitaryTraceFormula.os0 E w N).2.2.2.2.2.1 (m w)).2.2.1 g |>.1 hg).1⟩,
      S.finite_toSet.subset fun w hw => by
        by_contra h
        exact hw (h0 w h)⟩
  exact ⟨⟨_, hJ, rfl, h0⟩, ⟨_, hJ, h0, fun x _ => rfl⟩⟩
theorem satIsSat (S : Finset (Pl E)) (a b : ℕ) : IsSat (parabolicSatakeMap S a b) := fun v k => by
  rw [parabolicSatakeMap, MvPolynomial.aeval_X]
theorem step_core (hCoh : CohIso) (hPartsDef24 : ProdKill) (hLy : ModuleLyingOver₂) (hPol : PolRes)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (IHa : ∀ σ, ParabolicCohomologyVanishing E a 1 σ) (IHb : ∀ σ, ParabolicCohomologyVanishing E b 1 σ) (σ' : Finset ℕ) :
    ParabolicCohomologyVanishing E (a + b) 2 (insert a (σ'.image (a + ·))) := by
  intro S m A δ _ _ W θ n hm hA hW hθ
  obtain ⟨aA, hAs⟩ := PrincipalLevelLocalComponents.sph_act (principalLevel₂ a m) S (principalLevel_isLevel_all_ranks m S hm a)
  obtain ⟨aB, hBs⟩ := PrincipalLevelLocalComponents.sph_act (principalLevel₂ b m) S (principalLevel_isLevel_all_ranks m S hm b)
  obtain ⟨B, hB1, hB2⟩ := exists_act (K := (principalLevel₂ (E := E) a m).K) (K' := (principalLevel₂ (E := E) b m).K) (V := {v : Pl E // v ∉ S})
    (α := Fin a) (β := Fin b) aA aB
  have hφ := satIsSat (E := E) S a b
  have hInt := SatakeIsobaricSum.sat_integral (parabolicSatakeMap (E := E) S a b) hφ
  have hIso := SatakeIsobaricSum.sat_iso (parabolicSatakeMap (E := E) S a b) hφ
  have hinl : ∀ v i, B.op (MvPolynomial.X (v, .inl i)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
      (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin a)) (UnitaryTraceFormula.tk v.1 a (i.val + 1))) ∈
        (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal := fun v i => by
    have h := hB1 (MvPolynomial.X (v, i))
    rw [MvPolynomial.rename_X] at h
    have h2 := inl_ideal (K' := (principalLevel₂ (E := E) b m).K) (hAs (v, i))
    rw [map_sub] at h2
    have := add_mem h h2
    rwa [show MonoidAlgebra.mapDomain (MonoidHom.inl (GLa E a) (GLa E b)) (aA.op (MvPolynomial.X (v, i))) =
      monoidAlgebraInl _ _ (aA.op (MvPolynomial.X (v, i))) from rfl, sub_add_sub_cancel] at this
  have hinr : ∀ v i, B.op (MvPolynomial.X (v, .inr i)) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
      (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin b)) (UnitaryTraceFormula.tk v.1 b (i.val + 1))) ∈
        (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal := fun v i => by
    have h := hB2 (MvPolynomial.X (v, i))
    rw [MvPolynomial.rename_X] at h
    have h2 := inr_ideal (K := (principalLevel₂ (E := E) a m).K) (hBs (v, i))
    rw [map_sub] at h2
    have := add_mem h h2
    rwa [show MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) (GLa E b)) (aB.op (MvPolynomial.X (v, i))) =
      monoidAlgebraInr _ _ (aB.op (MvPolynomial.X (v, i))) from rfl, sub_add_sub_cancel] at this
  obtain ⟨δ', _, _, W', hW1, hW2, hK⟩ := levi hCoh hPol E S m a b σ' (parabolicSatakeMap S a b) A B δ W hm hφ hA hW hinl hinr
  obtain ⟨t, ht, hk⟩ := hLy (TS S (a + b)) (MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ)
    (∀ j : Fin (n + 1), coefficientCohomology B (matRep (W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ').subtype)))
      ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype)) j.val) (parabolicSatakeMap S a b) θ hInt (fun θ' hθ' => by
    by_cases h1 : IsIsobaricEigensystem a 1 S (heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inl))))
    · have h2 : ¬ IsIsobaricEigensystem b 1 S (heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inr)))) := fun h2 =>
        hθ (by have := hIso θ' h1 h2; rwa [hθ'] at this)
      have hd := fun j => IHb σ' S m aB δ' (W'.comp (MonoidHom.inr _ _)) _ j hm hBs hW2 h2
      obtain ⟨s, hs, hk⟩ := exists_annihilator_of_dies _ _ hd n
      refine dies_pi_of_pow_smul_eq_zero θ' n _ (MvPolynomial.rename cR s) hs fun j x =>
        (hPartsDef24 _ _ _ _ _ _ _ _ _ (rationalToAdelicGL₅ E a) ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype) _ B j.val).2 aB s _ (hB2 s) ?_ x
      rw [rep_inr]
      exact fun k hle y => hk k (by have := j.2; omega) y
    · have hd : ∀ j, LocalisationVanishes (RingHom.ker (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inl))))
          (coefficientCohomology aA (matRep (W'.comp (MonoidHom.inl _ _))) (rationalToAdelicGL₅ E a) j) := fun j => by
        obtain ⟨s, hs, hk⟩ := IHa ∅ S m aA δ' (W'.comp (MonoidHom.inl _ _)) _ j hm hAs hW1 h1
        exact ⟨s, hs, coh_top hCoh aA _ _ _ (parS_empty_eq_top E a) j s hk⟩
      obtain ⟨s, hs, hk⟩ := exists_annihilator_of_dies _ _ hd n
      refine dies_pi_of_pow_smul_eq_zero θ' n _ (MvPolynomial.rename cL s) hs fun j x =>
        (hPartsDef24 _ _ _ _ _ _ _ _ _ (rationalToAdelicGL₅ E a) ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype) _ B j.val).1 aA s _ (hB1 s) ?_ x
      rw [rep_inl]
      exact fun k hle y => hk k (by have := j.2; omega) y)
  refine ⟨t ^ (n + 1), fun h0 => ht ?_, hK t n fun k hle x => ?_⟩
  · have := RingHom.mem_ker.1 h0
    rw [map_pow] at this
    exact pow_eq_zero_iff (by omega) |>.1 this
  · have := congrFun (hk (Pi.single ⟨k, by omega⟩ x)) ⟨k, by omega⟩
    rw [Pi.smul_apply, Pi.single_eq_same] at this
    exact this
end ArtinGaloisProofs.t5_step
open AutomorphicCohomology
theorem ArtinGalois.RCt.step_holds : ArtinGalois.RCt.Step := by
  intro E _ _ N IH σ hσ
  obtain ⟨a, haσ, ha0, haN, hmin⟩ : ∃ a ∈ σ, 0 < a ∧ a < N ∧ ∀ x ∈ σ, 0 < x → x < N → a ≤ x := by
    have hne : (σ.filter fun x => 0 < x ∧ x < N).Nonempty := by
      obtain ⟨j, hj, h0, h1⟩ := hσ
      exact ⟨j, Finset.mem_filter.2 ⟨hj, h0, h1⟩⟩
    have h := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at h
    exact ⟨_, h.1, h.2.1, h.2.2, fun x h1 h2 h3 => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨h1, h2, h3⟩)⟩
  obtain ⟨b, rfl⟩ : ∃ b, N = a + b := ⟨N - a, by omega⟩
  have hb : 0 < b := by omega
  intro S m A δ _ _ W θ n hm hA hW hθ
  rw [ParabolicPrincipalLevel.parS_eq_insert_image_of_min E haσ hmin]
  exact ArtinGaloisProofs.t5_step.step_core cohIso_holds prodKill_holds moduleLyingOver_holds polRes_holds ha0 hb (IH a (by omega) ha0) (IH b (by omega) hb) _ S m A δ W θ n hm hA hW hθ
