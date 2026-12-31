import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.QuotientComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Twist
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicCochains.UnconjugatedCoordinate
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.ProductIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.KFiniteVectors
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CochainRepresentationModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}

def entry (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (F : ArtinGalois.HarmonicCochainModel.Frm' M) (p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l)
    (x : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1))) : ℂ :=
  (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet x) : ℂ) ^ (-((M.l.ex : ℂ) / 2)) * F (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n x) p

theorem eH_fst_apply₂ (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) (z : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1))) (i : AutomorphicRepresentationsGL.CP D.K) :
    (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n z).1 i = z.1.2 i := by
  show ArtinGalois.ArchimedeanStandardDatum.eI (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) 1 z.1 i = _
  have hw : ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) i = i := Subtype.ext (InfinitePlace.mk_embedding i.1)
  refine (ArtinGalois.ArchimedeanStandardDatum.archimedeanConjugation_apply (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) 1 z.1 i).trans ?_
  have : ArtinGalois.ArchimedeanStandardDatum.conjAtIndex (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) i = MonoidHom.id _ := by
    unfold ArtinGalois.ArchimedeanStandardDatum.conjAtIndex
    exact if_pos (congrArg AutomorphicRepresentationsGL.coE hw).symm
  rw [this]
  show (1 : GL (Fin (M.n + 1)) ℂ) * z.1.2 (ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n) i) * (1 : GL (Fin (M.n + 1)) ℂ)⁻¹ = _
  rw [one_mul, inv_one, mul_one]
  exact congrArg z.1.2 hw

theorem entry_mem {hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M} (hH : AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr) {i : ℕ} {y : M.u.M.Y}
    (hy : y ∈ ArtinGalois.HarmonicCochainModel.X3 M i) (p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) :
    entry M (hr y) p ∈ M.Pi.1 := by
  obtain ⟨hT, hZ⟩ := M.cor
  have hm : M.u.i y p ∈ M.Zs := (Submodule.mem_inf.1 (Submodule.mem_inf.1 hy).1).1 p (Set.mem_univ p)
  obtain ⟨φ, hφ, hφx⟩ := hH.rep y p
  have hc : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  haveI := M.u.d.cnt
  haveI := M.u.d.uh
  haveI := M.u.d.hS.lgA
  have hr0 := SimpleTraceFormula.CuspidalSpectrum.of_triv M.u.d.hS hc (M.u.d.hD M.u.d.μ) hT
  have hmem : φ.1 ∈ (M.Pi.twAbs ((M.l.ex : ℂ) / 2)).1 := by
    refine (SimpleTraceFormula.CuspidalSpectrum.mem_fwd (M.u.d.hD M.u.d.μ) hr0.1 φ).1 ?_
    rw [hZ] at hm
    exact hφ.symm ▸ hm
  have e : (M.Pi.twAbs ((M.l.ex : ℂ) / 2)).twAbs (-((M.l.ex : ℂ) / 2)) = M.Pi := by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, add_neg_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]
  rw [← e, AutomorphicRepresentationsGL.Cusp.twAbs_val]
  refine ⟨φ.1, hmem, funext fun x => ?_⟩
  show _ * φ.1 x = _
  rw [hφx]
  rfl

theorem exists_level_KS_subset_ker_character : ∃ (S' : Finset (AdelicSymplecticBasics.Pl D.K)) (m : S' → ℕ), ∀ k ∈ UnitaryWhittaker.AdelicProductDensity.FiniteAdelicLevelAtS S' (M.n + 1) m,
    ∃ hk : k ∈ M.L.K, M.L.χ ⟨k, hk⟩ = 1 := by
  obtain ⟨J1, hJ1, hK, h1⟩ := M.hLev.prod
  obtain ⟨J2, hJ2, h2, hχ⟩ := M.hLev.ker
  have hm : ∀ v : M.S0, ∃ m, ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v.1 (Fin (M.n + 1)) m, k ∈ (J1 v.1 ⊓ J2 v.1 : Subgroup _) :=
    fun v => SymplecticTransfer.exists_principalCongruenceSubgroupGL (((hJ1.1 v.1).1.inter (hJ2.1 v.1).1).mem_nhds ⟨one_mem _, one_mem _⟩)
  choose m hm using hm
  refine ⟨M.S0, m, fun k hk => ?_⟩
  have key : ∀ w, ArithmeticGroupCohomology.localComponentGL w k ∈ J1 w ∧ ArithmeticGroupCohomology.localComponentGL w k ∈ J2 w := fun w => by
    by_cases hw : w ∈ M.S0
    · exact hm ⟨w, hw⟩ _ ((Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hk).2) ⟨w, hw⟩)
    · rw [h1 w hw, h2 w hw]
      exact ⟨AutomorphicRepresentationsGL.Loc.mem_Kf.1 (Subgroup.mem_inf.1 hk).1 w, AutomorphicRepresentationsGL.Loc.mem_Kf.1 (Subgroup.mem_inf.1 hk).1 w⟩
  exact ⟨hK ▸ Subgroup.mem_iInf.2 fun w => (key w).1, hχ ⟨k, _⟩ (Subgroup.mem_iInf.2 fun w => (key w).2)⟩

theorem entry_fin {hr : M.u.M.Y →ₗ[ℂ] ArtinGalois.HarmonicCochainModel.Frm' M} (hH : AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr) {i : ℕ} {y : M.u.M.Y}
    (hy : y ∈ ArtinGalois.HarmonicCochainModel.X3 M i) (p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) :
    entry M (hr y) p ∈ M.Pi.fin := by
  refine ⟨entry_mem hH hy p, ?_⟩
  obtain ⟨S', m, hKS⟩ := exists_level_KS_subset_ker_character (M := M)
  refine UnitaryWhittaker.AdelicProductDensity.finU_of_archimedean_of_level_invariant (S := S') (m := m) ?_ fun k hk => ?_
  · haveI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun q => entry M (hr y) q)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ (Set.range fun q => entry M (hr y) q)) (Submodule.span_le.2 ?_)
    rintro _ ⟨c, hc, rfl⟩
    have hcA := AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 hc.1
    have hc2 : c.2 = 1 := hc.2
    set k := (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n c).1 with hk
    have hkf : (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n c).2 = 1 := by
      show (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm c.2 = 1
      rw [hc2, map_one]
    have hkK : k⁻¹ ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K := inv_mem ((UnitaryBaseChange.Sym.pi_mem_K _ _ _ _).2 fun w => by
      rw [hk, eH_fst_apply₂ M c w]
      exact hcA.2.1 w)
    set Mx := LocallySymmetricDeRham.complexify₂ (UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k⁻¹)) ⊗ₖ M.u.w.W k⁻¹ with hMx
    have hmv : ∀ x, hr y (x.1 * k, x.2) = Mx *ᵥ hr y x := fun x => by
      have := hH.eqK y k⁻¹ hkK (x.1 * k, x.2)
      simp only [mul_inv_cancel_right] at this
      exact this.symm
    have he : SymplecticTransfer.rt c (entry M (hr y) p) =
        ∑ q, ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet c) : ℂ) ^ (-((M.l.ex : ℂ) / 2)) * Mx p q) • entry M (hr y) q := by
      funext x
      rw [Finset.sum_apply]
      show entry M (hr y) p (x * c) = _
      unfold entry
      rw [map_mul (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n), show ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n x * ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n c =
        ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n x).1 * k, (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n x).2) from Prod.ext rfl (by rw [Prod.snd_mul, hkf, mul_one]),
        hmv, Matrix.mulVec, dotProduct, Finset.mul_sum, AutomorphicRepresentationsGL.adelicDet_mul, DeterminantTwistForms.ideleNorm_mul₂,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le]
      refine Finset.sum_congr rfl fun q _ => ?_
      show _ = _ * ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet x) : ℂ) ^ (-((M.l.ex : ℂ) / 2)) * _)
      ring
    show SymplecticTransfer.rt c (entry M (hr y) p) ∈ _
    rw [he]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  · obtain ⟨hkL, hχ⟩ := hKS k hk
    funext x
    show entry M (hr y) p (x * ((1, k) : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1)))) = entry M (hr y) p x
    have hu : UnitaryTraceFormula.e0 D.K (M.n + 1) ((UnitaryTraceFormula.e0 D.K (M.n + 1)).symm k) ∈ M.L.K := by
      rw [ContinuousMulEquiv.apply_symm_apply]; exact hkL
    have hu' : (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm k ∈ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K := hu
    have h3 := Submodule.mem_iInf _ |>.1 (Submodule.mem_inf.1 hy).2 ⟨(UnitaryTraceFormula.e0 D.K (M.n + 1)).symm k, hu'⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, LinearMap.id_apply] at h3
    have hχ' : ((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ ⟨(UnitaryTraceFormula.e0 D.K (M.n + 1)).symm k, hu'⟩ : ℂ) = 1 := by
      have e1 : (AutomorphicCohomology.eN D.K M.n).subgroupComap M.L.K ⟨(UnitaryTraceFormula.e0 D.K (M.n + 1)).symm k, hu'⟩ = ⟨k, hkL⟩ :=
        Subtype.ext (ContinuousMulEquiv.apply_symm_apply _ k)
      show ((M.L.χ ((AutomorphicCohomology.eN D.K M.n).subgroupComap M.L.K ⟨_, hu'⟩) : ℂˣ) : ℂ) = 1
      exact (congrArg (fun z => ((M.L.χ z : ℂˣ) : ℂ)) e1).trans (by simp [hχ])
    rw [hχ', one_smul] at h3
    have hev := hH.eqv ((UnitaryTraceFormula.e0 D.K (M.n + 1)).symm k) y (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n x)
    rw [h3] at hev
    have h1 : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, k) : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1)))) = 1 := (AutomorphicRepresentationsGL.Loc.mem_normOneSubgroup₂ AutomorphicRepresentationsGL.heckeAbs).1 (AutomorphicRepresentationsGL.Loc.KA_le_G1 AutomorphicRepresentationsGL.heckeAbs (LocalHarmonicAnalysis.NumberFieldFlath.mem_KA'.2 ⟨one_mem _, (Subgroup.mem_inf.1 hk).1⟩))
    unfold entry
    rw [map_mul (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n), show ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n x * ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n (1, k) =
      ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n x).1, (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n x).2 * (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm k) from
        Prod.ext (by rw [Prod.fst_mul]; show _ * ArtinGalois.ArchimedeanStandardDatum.eI _ 1 1 = _; rw [map_one, mul_one]) rfl,
      ← hev, AutomorphicRepresentationsGL.adelicDet_mul, DeterminantTwistForms.ideleNorm_mul₂, h1, mul_one]

end ArtinGaloisProofs.CochainRepresentationModel
