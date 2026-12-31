import Gln.Functoriality.SmallRank.AutomorphicForms.IwahoriCongruences.AbstractCongruence
import Gln.Functoriality.SmallRank.AutomorphicForms.IwahoriCongruences.CharacterVectors
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FrobeniusElements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.MainTheorem
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphyLiftingStatement (Ql Ol)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
open UnitaryTraceFormula UnitaryTraceFormula.MatrixAlgebraLatticeDatum OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral UnitaryBaseChange.CocompactLatticeForms UnitaryTraceFormula.SplitPlaceFrame UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace ModularityOverCMFields
namespace RootOfUnityCongruence₂
theorem ac_sum {A X : Type} [AddCommMonoid A] (ψ : AddChar A ℂ) (s : Finset X) (f : X → A) : ψ (∑ x ∈ s, f x) = ∏ x ∈ s, ψ (f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, ih]
theorem mem_iso {F : CharactersWithLocalConditions.Fld} [NumberField F] {w : Pl F} {a : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (TameTaylorWilesSystems.Gv w a) V} {U ψ y} : y ∈ TameTaylorWilesSystems.Iso π U ψ ↔ ∀ u ∈ U, π u y = ψ u • y := by
  simp [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, sub_eq_zero]
end RootOfUnityCongruence₂
open RootOfUnityCongruence₂ AttachedGaloisRepresentation in
theorem fsI (I : SpectralInputs) (car : SupercuspidalForcingCharacters) (hU : Up) (hD : Down) : LocalGlobalTorsion.T.FsI := by
  intro p _ ι k _ _ Pi w χ a κ S bs _ spl' coh sph hw wp tc _ iso κm _ κ1 wS Sc pS off'
  have os := localOrbitalIntegralBasics_holds I
  have hl := heckePreservesSpherical_holds I
  have lr := i_lr I
  have hB : IsLargeCMField k (3 + 1) := baseFieldCondition_pred bs
  obtain ⟨l, hl'⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := 3) 0 fun i a b _ => le_rfl
  obtain ⟨D⟩ := ex_df I l
  have a0 : l.a = 0 := a_eq l.cj (fun _ _ => by simp) fun i => congrFun hl' i
  obtain ⟨Y, hY, sY, bc⟩ := hD k 3 hB l D Pi (a0 ▸ coh) sph
  obtain ⟨w₀, h₀⟩ := exists_mem_placesOver (k := k) (p := p)
  have SA : SoftAt (A0 k 3) := I.1.2.2.2.2.1 k (StandardMatrixAlgebra k (3 + 1)) (3 + 1) (A0 k 3) (Nat.succ_pos 3)
  have hs : ∀ i a, (A0 k 3).sg i a = 1 := fun _ _ => rfl
  have off : ∀ v ∉ (S : Set (Pl k)), cP v ≠ v → ∃ ρ, IsSplitLocalComponent D.q D.M Y v ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = AutomorphicTensorProduct.sat (Pi.loc v) :=
    fun v h1 h2 => ⟨_, bc.2.2 v h2, off' v h1, rfl⟩
  obtain ⟨y, yY, y0, hy⟩ := glob D.q os D.tr.1 hY sY S Sc fun w a b => (off w a b).imp fun ρ h => ⟨h.1, h.2.1⟩
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 iso
  obtain ⟨z, zY, z0, z1, z2⟩ := exists_character_vector_keeping_invariance (spl D.q hw) hY ((localComponent_iff_occurs D.q hw).1 (bc.2.2 w hw))
    (lr os hl k (3 + 1) w (Nat.succ_pos 3) _ (bc.2.2 w hw).1).1 (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) _ u0 (mem_iso.1 hu) yY y0
  have hz : ∀ g ∈ SphericalVectorFixers D.q S, D.M.π g z = z := fun g hg =>
    z2 g (hg.elim (fun h => h.2 _ wS) fun h => sph_one D.q h hw) (hy g hg)
  have hk := hecke_eigenvalue_eq_satake₂ D.q Sc os hl lr D.af hY zY hz off
  have r1 : l.ρ = 1 := MonoidHom.ext fun γ => by
    rw [MonoidHom.one_apply, ← map_one l.ρ]
    ext x y
    refine Finset.prod_congr rfl fun i _ => ?_
    have := l.hw i
    rw [a0] at this
    simp only [MonoidHom.comp_apply, xi_one this]
  have hc := (lat (A0 k 3) (Nat.succ_pos 3) hs).cpt
  have fo : IsEquivariantSmoothForm rationalUnitaryInclusion l.ρ (D.i z) := (D.af.2.1 _).1 ⟨z, rfl⟩
  have F0 : D.i z ≠ 0 := fun e => z0 (D.af.1 (e.trans (map_zero _).symm))
  have t1 : ∀ i, TameTaylorWilesSystems.IsTameChar w fun z => ι (χ i z) := fun i =>
    ⟨by simp [(tc i).1], fun x y h h' => by simp [(tc i).2.1 x y h h'], fun x h => by simp [(tc i).2.2 x h]⟩
  have t2 : ∀ i, TameTaylorWilesSystems.IsTameChar w fun z => ZMod.stdAddChar ((a i : ZMod p) * κ z) := fun i =>
    ⟨by simp [κ1 1 (by simp)], fun x y h h' => by simp [κm x y h h', mul_add, AddChar.map_add_eq_mul],
      fun x h => by simp [κ1 x h]⟩
  let e : TameTaylorWilesSystems.Gv w 4 → ZMod p := fun g => ∑ i : Fin 4, (a i : ZMod p) * κ (TameTaylorWilesSystems.blockDet w (fun i => i.val) i g)
  have he : ∀ g, ZMod.stdAddChar (e g) = TameTaylorWilesSystems.chB w (fun i => i.val) (fun i z => ZMod.stdAddChar ((a i : ZMod p) * κ z)) g :=
    fun g => ac_sum _ _ _
  have fi := (TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx k w 4 (fun i => i.val) (fun i => i.val) 1).2.2 ℂ 4
  obtain ⟨U, χ', c, u1, u2, u3, u4⟩ := RootOfUnityCongruence₂.lev D.q Sc os hl lr car SA hs (rat_inj D.q D.qe) D.af D.tr.1 Fact.out h₀ (spl' _ h₀) (pS h₀)
    hw wS (fun e => wp (e ▸ h₀)) (fun e => wp (e ▸ conjPlace_mem_placesOver₆ h₀)) (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1)
    ((TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _).trans (TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃ (v := w) (a := 4)).le) TameTaylorWilesSystems.P1.principalCongruenceSubgroupGL_le_iwahori (SymplecticTransfer.principalCongruenceSubgroupGL_open 1) _ e
    (fun g hg => ⟨TameTaylorWilesSystems.P1.blockCharacter_eq_one_of_mem_principalCongruence t1 hg, ZMod.injective_stdAddChar (by rw [he, TameTaylorWilesSystems.P1.blockCharacter_eq_one_of_mem_principalCongruence t2 hg]; simp)⟩) (fi _ t1).2.1
    (fun x hx y hy => ZMod.injective_stdAddChar (by rw [AddChar.map_add_eq_mul, he, he, he, (fi _ t2).2.1 x hx y hy])) z z1 hz
  rw [r1] at u4 fo
  obtain ⟨α, a1, J, fJ, ψ, Z, b, b1, b2⟩ := RootOfUnityCongruence₂.core (ι := ι) hc fo F0 (HeckeCosetImages D.q S) _ (fun x => (hk x).2) _ U χ' c u1 u2 u3
    fun ψ h Φ h1 => u4 ψ h Φ (by simpa using h1)
  choose P' hP using fun j => (hU k 3 hB l D (Z j).1 (b1 j).2.1.1 (b1 j).2.1.2.1).2
    ((b1 j).2.1.2.2.1.elim fun ρ h => ⟨w₀, ρ, spl' _ h₀, h⟩)
  refine ⟨J, fJ, P', fun j => rt ι (ψ j), b, α, fun x => ⟨(hk x).1, a1 x⟩, fun j => ?_, b2⟩
  obtain ⟨h1, ⟨p1, -, -, p4, p5⟩, ρ, q1, v, v0, hv⟩ := b1 j
  have ob := fun v h h' => spherical_and_eq_satake_of_split I D p1 (hP j) (S := S) p4 (w := v) h h'
  refine ⟨a0 ▸ (hP j).1, (hP j).2.1, fun v h => ?_, fun x => ?_, rootOfUnity_pow_prime_eq_one _, rootOfUnity_ne_one h1, ?_⟩
  · by_cases c : cP v = v
    exacts [(hP j).2.1 v c, (ob v h c).1]
  · have := p5 x
    rwa [(ob _ x.1.2.1 x.1.2.2).2] at this
  · obtain ⟨f, hf⟩ := uniq I D p1 hw q1 ((hP j).2.2 w hw)
    refine (Submodule.ne_bot_iff _).2 ⟨f v, mem_iso.2 fun g hg => ?_, by simpa using v0⟩
    rw [← hf, hv g hg, map_smul]
    congr 1
    simp only [TameTaylorWilesSystems.chB, e, ac_sum, ← Finset.prod_mul_distrib, map_mul, rootOfUnity_pow_eq_addChar, Nat.cast_mul, ZMod.natCast_zmod_val]
end ModularityOverCMFields
