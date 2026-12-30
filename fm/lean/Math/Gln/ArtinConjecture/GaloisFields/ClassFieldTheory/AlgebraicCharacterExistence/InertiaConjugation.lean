import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ConjugateSelfDualCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.Defs

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AlgebraicCharacterExistence₂

theorem coe_units_inv_integers {l : ℕ} [Fact l.Prime] (u : (AutomorphyLiftingStatement.Ol l)ˣ) :
    (((u⁻¹ : (AutomorphyLiftingStatement.Ol l)ˣ) : AutomorphyLiftingStatement.Ol l) : Ql l) = ((u : AutomorphyLiftingStatement.Ol l) : Ql l)⁻¹ :=
  map_units_inv (algebraMap (AutomorphyLiftingStatement.Ol l) (Ql l)) u

theorem weilCharacter_pow_eq_one_on_inertia (x : WeilDeligneTheory.Pt) (χ : x.Kˣ →* ℂˣ) (n : ℕ) (hn : ∀ u ∈ WeilDeligneTheory.F.CompletionUnits x.v, χ u ^ n = 1) :
    ∀ g ∈ CharactersWithLocalConditions.Ine x.P ⊓ CharactersWithLocalConditions.Gal x.k, WeilDeligneTheory.chQ x (χ ^ n) g = 1 :=
  (PolarisedDeformation.kb.chQ_inertia_trivial_iff_units x (χ ^ n)).2 fun u hu => by
    rw [MonoidHom.pow_apply]
    refine hn u (WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 ?_)
    have h := LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := x) u
    rw [hu] at h
    have q1 : (1 : ℝ) < SymplecticTransfer.qv x.v := by exact_mod_cast SymplecticTransfer.one_lt_residueCard₇ _
    by_contra hne
    have := zpow_right_injective₀ (by linarith) q1.ne' (h.symm.trans (zpow_zero _).symm)
    exact hne (by simpa using this)

theorem weilCharacter_pow_eq_one (x : WeilDeligneTheory.Pt) (χ : x.Kˣ →* ℂˣ) (n : ℕ) (g : CharactersWithLocalConditions.G) (h : WeilDeligneTheory.chQ x (χ ^ n) g = 1) :
    (WeilDeligneTheory.chQ x χ g) ^ n = 1 := by
  unfold WeilDeligneTheory.chQ WeilDeligneTheory.subgroupExtendByZero₃ at h ⊢
  split_ifs at h ⊢ with hW
  · rw [← h]; simp [MonoidHom.pow_apply]
  · exact absurd h zero_ne_one

theorem inertP : InertP := by
  intro l _ K _ ι θ a ν hν P hP hl n hn g hg
  have e := PolarisedDeformation.quotientKrullDim.galoisChar_eq_reciprocityChar_on_inertia hν.rc hP hl hg
  have h1 := weilCharacter_pow_eq_one (AutomorphicRepresentationsGL.ptk K P hP) (θ.loc (AutomorphicRepresentationsGL.ptk K P hP).v) n g
    (weilCharacter_pow_eq_one_on_inertia (AutomorphicRepresentationsGL.ptk K P hP) (θ.loc (AutomorphicRepresentationsGL.ptk K P hP).v) n hn g hg)
  change WeilDeligneTheory.chQ (AutomorphicRepresentationsGL.ptk K P hP) (θ.loc (AutomorphicRepresentationsGL.ptk K P hP).v) g = ι ((ν g : AutomorphyLiftingStatement.Ol l) : Ql l) at e
  rw [e, ← map_pow, ← map_one ι] at h1
  have h3 := ι.injective h1
  refine Units.ext (Subtype.ext ?_)
  simpa using h3

theorem characterConjugationInverse_holds : CharacterConjugationInverse := by
  intro l _ K _ _ ι θ a ν hν _ hcj c hc g hg
  have c2 : c * c = 1 := AutomorphicRepresentationsGL.La.complexConjugation_sq hc
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right c2
  have e : ∀ x : K, ((AutomorphicRepresentationsGL.cc0 K x : K) : Qb) = c x := AutomorphicRepresentationsGL.La.cc_eq hc
  have nn : ∀ g ∈ CharactersWithLocalConditions.Gal K, c * g * c⁻¹ ∈ CharactersWithLocalConditions.Gal K := by
    intro g hg
    rw [ci]
    change g ∈ K.fixingSubgroup at hg
    change c * g * c ∈ K.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    intro x hx
    have h1 : c x ∈ K := by rw [← e ⟨x, hx⟩]; exact SetLike.coe_mem _
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg _ h1, ← AlgEquiv.mul_apply, c2, AlgEquiv.one_apply]
  have r1 := LocalCoefficients.Lift.isRC_conj hν.rc (s := c) (σ := AutomorphicRepresentationsGL.cc0 K) e nn
  have hh : AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj θ (AutomorphicRepresentationsGL.cc0 K) = θ.pow (-1) :=
    AutomorphicRepresentationsGL.Hecke.ext' fun x => by simp [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.heckeConj_apply, hcj, AutomorphicRepresentationsGL.Hecke.pow]
  rw [hh] at r1
  have := LocalCoefficients.Gal.rc_uniq r1 (LocalCoefficients.Lift.rc_inv hν.rc) g hg
  rw [ci] at this
  refine Units.ext (Subtype.ext ?_)
  change ((ν (c * g * c) : AutomorphyLiftingStatement.Ol l) : Ql l) = (((ν g)⁻¹ : (AutomorphyLiftingStatement.Ol l)ˣ) : AutomorphyLiftingStatement.Ol l)
  rw [coe_units_inv_integers]
  exact this

end ArtinGaloisProofs.AlgebraicCharacterExistence₂
