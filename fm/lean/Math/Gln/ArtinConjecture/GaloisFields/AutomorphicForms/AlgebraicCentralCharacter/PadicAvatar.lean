import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.RegularAlgebraicForm
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.WeilRecurrence
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.LocalGlobalAtP02
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain Filter
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.SumAlgebraicCentralCharacter

variable {l : ℕ} [Fact l.Prime] {K : DworkFamily.St.Fld} [NumberField K]

def rankOneRepOfCharacter (ν : DworkFamily.St.AbsGaloisRat → (AutomorphyLiftingStatement.Ol l)ˣ) : DworkFamily.St.Rep l 1 := fun g =>
  Units.map (Matrix.scalar (Fin 1) : DworkFamily.St.Ql l →+* Matrix (Fin 1) (Fin 1) (DworkFamily.St.Ql l)).toMonoidHom
    ((Units.map (Subring.subtype _).toMonoidHom) (ν g))

theorem rankOneRepOfCharacter_val (ν : DworkFamily.St.AbsGaloisRat → (AutomorphyLiftingStatement.Ol l)ˣ) (g : DworkFamily.St.AbsGaloisRat) : (rankOneRepOfCharacter ν g).val 0 0 = ((ν g : AutomorphyLiftingStatement.Ol l) : DworkFamily.St.Ql l) := by
  simp [rankOneRepOfCharacter]
  rfl

theorem rankOneRepOfCharacter_isRep {ι : DworkFamily.St.Ql l ≃+* ℂ} {η : AutomorphicRepresentationsGL.Hecke K} {a} {ν : DworkFamily.St.AbsGaloisRat → (AutomorphyLiftingStatement.Ol l)ˣ}
    (hν : LocalCoefficients.IsRChar ι η a ν) : DworkFamily.St.IsRep K (rankOneRepOfCharacter ν) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · simp only [rankOneRepOfCharacter, hν.ch.1 x hx y hy, map_mul]
  · exact (continuous_matrix fun i j => by
      simp only [Matrix.diagonal_apply]; split_ifs <;> fun_prop : Continuous fun z : DworkFamily.St.Ql l =>
        Matrix.diagonal (fun _ : Fin 1 => z)).comp_continuousOn hν.rc.1.2.2

theorem ae_off (B : Finset ℕ) : ∀ᶠ w in (cofinite : Filter (Pl K)), ∀ P : Ideal DworkFamily.St.Zb,
    P.under (𝓞 K) = w.asIdeal → ∀ p ∈ B, p.Prime → (p : DworkFamily.St.Zb) ∉ P := by
  have h : (⋃ p ∈ B, {w : Pl K | p.Prime ∧ (p : 𝓞 K) ∈ w.asIdeal}).Finite := Set.Finite.biUnion B.finite_toSet fun p _ => by
    by_cases hp : p.Prime
    · exact (NormFunctor.SphericalLevelExistence.fin_over (L := K) p hp).subset fun w hw => hw.2
    · simp [hp]
  filter_upwards [h.eventually_cofinite_notMem] with w hw P hu p hp hpp hm
  refine hw (Set.mem_iUnion₂.2 ⟨p, hp, hpp, ?_⟩)
  rw [← hu, Ideal.mem_comap, map_natCast]
  exact hm

theorem tw_loc' (χ : AutomorphicRepresentationsGL.Hecke K) (z : ℂ) (v : Pl K) (x : (Fv K v)ˣ) :
    ((χ.mul (AutomorphicRepresentationsGL.Hecke.abs K z)).loc v x : ℂ) = (χ.loc v x : ℂ) * ((‖x.val‖ : ℝ) : ℂ) ^ z := by
  rw [← RegularReciprocity.RankOneCompatibilityAtP.abs_val, AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply]
  rfl

theorem cen_rep (ι : DworkFamily.St.Ql l ≃+* ℂ) {n : ℕ} (hn : 0 < n) (P : AutomorphicRepresentationsGL.Cusp K (Fin n)) (hR : P.IsRegularAlgebraic) (e : ℤ) :
    ∃ ρ : DworkFamily.St.Rep l 1, DworkFamily.St.IsRep K ρ ∧ ∀ᶠ w in cofinite, ∀ (Q : Ideal DworkFamily.St.Zb) f, Q.IsMaximal →
      Q.under (𝓞 K) = w.asIdeal → DworkFamily.St.IsFrob K Q f →
        ι ((ρ f⁻¹).val 0 0) = (AutomorphicTensorProduct.sat (P.loc w)).prod * ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ e := by
  obtain ⟨wt, hwt⟩ := hR
  obtain ⟨ω, hω⟩ := P.exists_cc
  have hA := PolarisedDeformation.quotientKrullDim.alg_mul (LocalCoefficients.Det.alg_cc hwt hω) (-e)
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar _ _ hA ι
  refine ⟨rankOneRepOfCharacter ν, rankOneRepOfCharacter_isRep hν, ?_⟩
  filter_upwards [ae_off (K := K) {l}, BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P] with w hoff hs Q f hQ hu hf
  obtain ⟨cs, ce⟩ := CyclicBaseChange.A.UnitaryCuspFormDual.sph_cc BaseChangeAndInduction.Main.glob hn hω w hs
  obtain ⟨hunit, hsat⟩ := RegularReciprocity.RankOneCompatibilityAtP.deep.sph ω w cs
  have hw : (AutomorphicRepresentationsGL.ptk K Q hQ).v = w := HeightOneSpectrum.ext hu
  have hunr : (ω.mul (AutomorphicRepresentationsGL.Hecke.abs K ((-e : ℤ) : ℂ))).Unr w := fun x hx => Units.ext (by
    rw [tw_loc', hunit x hx, hx]
    simp)
  have hl : (l : DworkFamily.St.Zb) ∉ Q := hoff Q hu l (Finset.mem_singleton_self l) (Fact.out)
  have hF : CharactersWithLocalConditions.IsFrob K Q f := hf
  have m : f⁻¹ ∈ (AutomorphicRepresentationsGL.ptk K Q hQ).W := inv_mem (mem_weilGroup_of_isFrob hF)
  have dg : WeilDeligneTheory.deg K Q f⁻¹ = -1 := by rw [WeilDeligneTheory.deg_inv (mem_weilGroup_of_isFrob hF), deg_frob hF]
  have key : ι ((ν f⁻¹ : AutomorphyLiftingStatement.Ol l) : DworkFamily.St.Ql l) =
      ((ω.mul (AutomorphicRepresentationsGL.Hecke.abs K ((-e : ℤ) : ℂ))).loc w (SymplecticTransfer.unif w) : ℂ) :=
    (hν.rc.2 Q hQ hl ⟨_, m⟩).trans (congrArg (fun x : ℂˣ => (x : ℂ))
      (RegularReciprocity.RankOneCompatibilityAtP.deep.frob _ Q hQ w hw.symm hunr ⟨_, m⟩ dg))
  rw [rankOneRepOfCharacter_val, key]
  rw [tw_loc', Multiset.singleton_inj.1 (hsat.symm.trans ce), SymplecticTransfer.norm_unif, Complex.cpow_intCast, Complex.ofReal_inv, inv_zpow,
    zpow_neg, inv_inv]

end ArtinGaloisProofs.SumAlgebraicCentralCharacter
