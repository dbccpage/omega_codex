import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalHeckeTrace.LocalEndomorphisms
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.ComparisonMap.NormalisingTranslations
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelLocalAction
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs
open DworkFamily.St (Ql)
open ArtinGaloisProofs.DoubleCosetLeftReps (loc localComponent_loc_self localComponent_loc_of_ne)
variable {B : Base} {D : Datum B} {M : Type} [AddCommGroup M] [Module ℂ M] {σ : Representation ℂ (GL (Fin D.N) D.K) M}
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {hS : S.Finite} {σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N}

theorem cohomologyEnd_add (a b : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (i : ℕ) :
    CohomologyEndomorphism₂ D U σ (a + b) i = CohomologyEndomorphism₂ D U σ a i + CohomologyEndomorphism₂ D U σ b i := by
  have h1 : (groupCohomology.cochainsFunctor ℂ (GL (Fin D.N) D.K)).map (a + b) =
      (groupCohomology.cochainsFunctor ℂ (GL (Fin D.N) D.K)).map a +
        (groupCohomology.cochainsFunctor ℂ (GL (Fin D.N) D.K)).map b := by
    ext n v
    rfl
  show (HomologicalComplex.homologyMap ((groupCohomology.cochainsFunctor ℂ (GL (Fin D.N) D.K)).map (a + b)) i).hom = _
  rw [h1, HomologicalComplex.homologyMap_add]
  rfl

theorem cohomologyEnd_map_smul (a : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (r : ℂ) (i : ℕ) :
    CohomologyEndomorphism₂ D U σ (r • a) i = r • CohomologyEndomorphism₂ D U σ a i :=
  LinearMap.ext fun x => ArtinGaloisProofs.CoefficientComparisonOperators.groupCohomology_map_smul_apply a r i x

abbrev Cst (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (w : RamanujanSelberg.Pl D.K) : Type :=
  GL (Fin D.N) (w.adicCompletion D.K) ⧸ Uw w

theorem loc_mem_U (hP : IsProd D U Uw) (w : RamanujanSelberg.Pl D.K) {a : GL (Fin D.N) (w.adicCompletion D.K)} (ha : a ∈ Uw w) :
    loc w D.N a ∈ U := by
  rw [ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hP]
  intro w'
  rcases eq_or_ne w' w with rfl | h
  · rwa [localComponent_loc_self]
  · rw [localComponent_loc_of_ne h]; exact one_mem _

theorem Fv_out_of_isProd (hP : IsProd D U Uw) (w : RamanujanSelberg.Pl D.K) (F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) (g : FiniteAdelicGL₁₁ D)
    (x : GL (Fin D.N) (w.adicCompletion D.K)) :
    (F : FiniteAdelicGL₁₁ D → M) (g * loc w D.N (x : Cst Uw w).out) = (F : FiniteAdelicGL₁₁ D → M) (g * loc w D.N x) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (Uw w) x
  rw [show (x : Cst Uw w).out = x * (k : GL (Fin D.N) (w.adicCompletion D.K)) from hk, map_mul, ← mul_assoc]
  exact F.2 _ (loc_mem_U hP w k.2) _

theorem orbit_map (hP : IsProd D U Uw) (w : RamanujanSelberg.Pl D.K) (x : GL (Fin D.N) (w.adicCompletion D.K)) :
    Set.BijOn (fun q : Cst Uw w => ((loc w D.N q.out : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U))
      (MulAction.orbit (Uw w) (x : Cst Uw w)) (MulAction.orbit U ((loc w D.N x : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)) := by
  have hmk : ∀ a : GL (Fin D.N) (w.adicCompletion D.K),
      ((loc w D.N (a : Cst Uw w).out : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = ((loc w D.N a : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) := by
    intro a
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (Uw w) a
    rw [show (a : Cst Uw w).out = a * (k : GL (Fin D.N) (w.adicCompletion D.K)) from hk, map_mul, QuotientGroup.eq]
    simpa using U.inv_mem (loc_mem_U hP w k.2)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨⟨loc w D.N k.1, loc_mem_U hP w k.2⟩, ?_⟩
    show ((loc w D.N k.1 * loc w D.N x : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = ((loc w D.N ((k.1 * x : GL (Fin D.N) _) : Cst Uw w).out : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)
    rw [hmk, map_mul]
  · intro a _ b _ h
    have h' := (ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hP _).1 (QuotientGroup.eq.1 h) w
    rw [map_mul, map_inv, localComponent_loc_self, localComponent_loc_self] at h'
    have := QuotientGroup.eq.2 h'
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  · rintro _ ⟨u, rfl⟩
    refine ⟨(⟨atW D w u.1, (ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hP _).1 u.2 w⟩ : Uw w) • (x : Cst Uw w), ⟨_, rfl⟩, ?_⟩
    show ((loc w D.N ((atW D w u.1 * x : GL (Fin D.N) _) : Cst Uw w).out : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) =
      ((u.1 * loc w D.N x : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)
    rw [hmk, QuotientGroup.eq, ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hP]
    intro w'
    simp only [map_mul, map_inv]
    rcases eq_or_ne w' w with rfl | h
    · rw [localComponent_loc_self, localComponent_loc_self, inv_mul_cancel]; exact one_mem _
    · rw [localComponent_loc_of_ne h, localComponent_loc_of_ne h, one_mul, inv_one, one_mul, mul_one]; exact (ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hP _).1 u.2 w'

variable (e : GeneralisedHeckeEigenspace₂ D U σ S A D.β ≃ₗ[ℂ] Tens hS σw Uw)

theorem sum_op (hL : Lev D U Uw S) (he : IntertwinesLocalHecke e) (w : hS.toFinset) (a : Cst Uw w.1 → ℂ)
    (ha : ∀ (k : Uw w.1) q, a (k • q) = a q) :
    ∀ (n : ℕ) (C : Finset (Cst Uw w.1)), C.card = n → (∀ (k : Uw w.1), ∀ q ∈ C, k • q ∈ C) →
      ∃ (ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ))
        (T : Fix (σw w) (Uw w) →ₗ[ℂ] Fix (σw w) (Uw w)),
        (∀ (F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) (g : FiniteAdelicGL₁₁ D),
          ((ψ.hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) : FiniteAdelicGL₁₁ D → M) g =
            ∑ q ∈ C, a q • (F : FiniteAdelicGL₁₁ D → M) (g * loc w.1 D.N q.out)) ∧
        (∀ v, (T v : (σw w).V) = ∑ q ∈ C, a q • (σw w).π q.out (v : (σw w).V)) ∧
        ∀ y : GeneralisedHeckeEigenspace₂ D U σ S A D.β, CohomologyEndomorphism₂ D U σ ψ D.β (y : HcV D U σ D.β) = (phi e w T y : HcV D U σ D.β) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hn hC
    rcases C.eq_empty_or_nonempty with rfl | ⟨q0, hq0⟩
    · refine ⟨0, 0, fun F g => by simp, fun v => by simp, fun y => ?_⟩
      have h := cohomologyEnd_map_smul (0 : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (0 : ℂ) D.β
      rw [zero_smul, zero_smul] at h
      rw [h, map_zero, LinearMap.zero_apply]
      rfl
    · have hf := ArtinGaloisProofs.LocalIrreducibility.orb_fin (x := LocalCorrespondence.lf w.1) (Uw w.1) (hL.2.2.2.1 w).1 (hL.2.2.2.1 w).2 q0
      let O := hf.toFinset
      have hO : ∀ q, q ∈ O ↔ q ∈ MulAction.orbit (Uw w.1) q0 := fun q => hf.mem_toFinset
      have hsub : O ⊆ C := by
        intro q hq
        obtain ⟨k, rfl⟩ := (hO q).1 hq
        exact hC k q0 hq0
      obtain ⟨φ, hφ⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U Uw S hL (loc w.1 D.N q0.out)
      obtain ⟨Tw, hTw⟩ := ArtinGaloisProofs.LocalIrreducibility.exists_isLocalHeckeOperator (σw w) (Uw w) (hL.2.2.2.1 w).1 (hL.2.2.2.1 w).2 q0.out
      have hlt : (C \ O).card < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.2 ⟨q0, hq0, fun h => ?_⟩)
        exact (Finset.mem_sdiff.1 h).2 ((hO q0).2 (MulAction.mem_orbit_self _))
      obtain ⟨ψ, T, h1, h2, h3⟩ := ih _ hlt (C \ O) rfl fun k q hq => by
        rw [Finset.mem_sdiff] at hq ⊢
        refine ⟨hC k q hq.1, fun h => hq.2 ?_⟩
        rw [hO] at h ⊢
        simpa using MulAction.mem_orbit_of_mem_orbit k⁻¹ h
      have hconst : ∀ q ∈ O, a q = a q0 := by
        intro q hq
        obtain ⟨k, rfl⟩ := (hO q).1 hq
        exact ha k q0
      refine ⟨ψ + a q0 • φ, T + a q0 • Tw, fun F g => ?_, fun v => ?_, fun y => ?_⟩
      · show ((ψ.hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) : FiniteAdelicGL₁₁ D → M) g +
          a q0 • ((φ.hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := M) U) : FiniteAdelicGL₁₁ D → M) g = _
        have hb := orbit_map hL.1 w.1 q0.out
        rw [QuotientGroup.out_eq'] at hb
        rw [h1, hφ F g, ← finsum_mem_eq_of_bijOn _ hb
          (f := fun q : Cst Uw w.1 => (F : FiniteAdelicGL₁₁ D → M) (g * loc w.1 D.N q.out)) fun q _ => ?_,
          finsum_mem_eq_finite_toFinset_sum _ hf, Finset.smul_sum, ← Finset.sum_sdiff hsub]
        · congr 1
          exact Finset.sum_congr rfl fun q hq => by rw [hconst q hq]
        · obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (loc w.1 D.N q.out)
          rw [show Quotient.out ((loc w.1 D.N q.out : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = loc w.1 D.N q.out * (u : FiniteAdelicGL₁₁ D) from hu,
            ← mul_assoc]
          exact (F.2 u u.2 _).symm
      · show (T v : (σw w).V) + a q0 • (Tw v : (σw w).V) = _
        rw [h2, hTw v, QuotientGroup.out_eq', finsum_mem_eq_finite_toFinset_sum _ hf, Finset.smul_sum,
          ← Finset.sum_sdiff hsub]
        congr 1
        exact Finset.sum_congr rfl fun q hq => by rw [hconst q hq]
      · rw [cohomologyEnd_add, cohomologyEnd_map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h3,
          cohomologyEnd_eq_localOperator e he w (fun w' hw' => by rw [ArtinGaloisProofs.GlobalHeckeOperator.comp_eq, localComponent_loc_of_ne hw', Units.val_one]) hφ
            (Tw := Tw) (by rw [localComponent_loc_self]; exact hTw) y]
        rfl

end ArtinGaloisProofs.ProductLevelLocalAction
