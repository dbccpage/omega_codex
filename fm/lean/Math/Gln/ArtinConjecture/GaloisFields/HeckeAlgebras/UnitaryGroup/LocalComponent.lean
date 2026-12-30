import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroup.SplitPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SystemOfLevels
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open scoped Matrix Classical Topology DefiniteUnitaryGroup UnitaryBaseChange ComplexConjugate
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG splitPlaceProjection act)
open AutomorphyLiftingStatement (conjPlace)
open UnitarySimilitudeShimura.AdelicSimilitudeGroup UnitarySimilitudeShimura.Hk TameTaylorWilesSystems.UnitaryFormsExistence
noncomputable section
namespace ArtinGaloisProofs.SplitPlaceHeckeEigenvalues
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)} {A : UnitaryTraceComparison.Arch N (E := k) B}

def AlgebraicFormsRep (tg : IsTopologicalGroup (FiniteAdelicUnitaryGroup₄ B C)) (l : UnitaryBaseChange.HighestWeightDatum A) : Rp (FiniteAdelicUnitaryGroup₄ B C) where
  Y := UnitaryBaseChange.AlgebraicAutomorphicForms C l
  π := TameTaylorWilesSystems.UnitaryFormsExistence.finiteAdelicAction tg l

theorem smooth_rV (tg : IsTopologicalGroup (FiniteAdelicUnitaryGroup₄ B C)) (l : UnitaryBaseChange.HighestWeightDatum A) : SymplecticTransfer.Smooth (TameTaylorWilesSystems.UnitaryFormsExistence.finiteAdelicAction tg l) := fun ξ => by
  obtain ⟨-, U, hU, hUf⟩ := TameTaylorWilesSystems.UnitaryFormsExistence.equivariant_and_smooth_of_mem_SFa l ξ.2
  let St : Subgroup (FiniteAdelicUnitaryGroup₄ B C) :=
    { carrier := {h | TameTaylorWilesSystems.UnitaryFormsExistence.finiteAdelicAction tg l h ξ = ξ}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at *
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul]; simp }
  exact Subgroup.isOpen_mono (H₁ := U) (H₂ := St) (fun u hu => Subtype.ext (hUf u hu)) hU

theorem admissible_Mr (tg : IsTopologicalGroup (FiniteAdelicUnitaryGroup₄ B C)) (l : UnitaryBaseChange.HighestWeightDatum A) (hpos : 0 < Module.finrank k B) :
    SymplecticTransfer.Admis (AlgebraicFormsRep tg l).π := by
  refine ⟨smooth_rV tg l, fun J hJ => ?_⟩
  have := TameTaylorWilesSystems.UnitaryFormsExistence.finiteDimensional_fixedAlgebraicForms l J hJ hpos
  refine ⟨(TameTaylorWilesSystems.UnitaryFormsExistence.FixedAlgebraicForms C l J).comap (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype, ?_, fun ξ hξ => ?_⟩
  · let φ : ((TameTaylorWilesSystems.UnitaryFormsExistence.FixedAlgebraicForms C l J).comap (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype) →ₗ[ℂ] TameTaylorWilesSystems.UnitaryFormsExistence.FixedAlgebraicForms C l J :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective φ fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : TameTaylorWilesSystems.UnitaryFormsExistence.FixedAlgebraicForms C l J => (z : FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) h))
  · exact ⟨ξ.2, fun u hu => congrArg Subtype.val (hξ u hu)⟩

theorem unitz_Mr (hN : 0 < N) (hD : DefiniteUnitaryGroup.Datum B N C S) (F : DefiniteUnitaryGroup.Frame N B C S) (tg : IsTopologicalGroup (FiniteAdelicUnitaryGroup₄ B C))
    (l : UnitaryBaseChange.HighestWeightDatum A) : LocalHarmonicAnalysis.IsUnitarizableSmooth (AlgebraicFormsRep tg l).π := by
  let c := TameTaylorWilesSystems.UnitaryFormsExistence.coreS hN hD F l
  let f : UnitaryBaseChange.AlgebraicAutomorphicForms C l → UnitaryBaseChange.AlgebraicAutomorphicForms C l → ℂ := fun x y => I (DefiniteUnitaryGroup.RationalPoints B C) (TameTaylorWilesSystems.UnitaryFormsExistence.OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C)) (fS l x y)
  have cs : ∀ x y, f y x = conj (f x y) := fun x y => (c.conj_inner_symm y x).symm
  have al : ∀ x x' y, f (x + x') y = f x y + f x' y := fun x x' y => c.add_left x x' y
  have sl : ∀ (r : ℂ) x y, f (r • x) y = conj r * f x y := fun r x y => c.smul_left x y r
  have ar : ∀ x y y', f x (y + y') = f x y + f x y' := fun x y y' => by
    rw [← RCLike.conj_conj (f x (y + y')), ← cs, al, map_add, cs y, cs y']
  have sr : ∀ (r : ℂ) x y, f x (r • y) = r * f x y := fun r x y => by
    rw [← RCLike.conj_conj (f x (r • y)), ← cs, sl, map_mul, cs y, RCLike.conj_conj]
  refine ⟨LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) f al (fun r x y => sl r x y) ar (fun r x y => sr r x y),
    fun x hx => ?_, fun x y => cs x y, fun g x y => ?_⟩
  · obtain ⟨R, h1, h2, h3⟩ := TameTaylorWilesSystems.UnitaryFormsExistence.fS_real hN hD F l x
    show 0 < (f x x).re
    have e : f x x = R := h2
    rw [e, Complex.ofReal_re]
    exact lt_of_le_of_ne h1 fun h => hx (h3 h.symm)
  · revert x y
    show ∀ x y : UnitaryBaseChange.AlgebraicAutomorphicForms C l, f (TameTaylorWilesSystems.UnitaryFormsExistence.finiteAdelicAction tg l g x) (TameTaylorWilesSystems.UnitaryFormsExistence.finiteAdelicAction tg l g y) = f x y
    intro x y
    have e : fS l (TameTaylorWilesSystems.UnitaryFormsExistence.finiteAdelicAction tg l g x) (TameTaylorWilesSystems.UnitaryFormsExistence.finiteAdelicAction tg l g y) = fun z => fS l x y (z * g) := funext fun z => by
      simp only [fS, coe_rep_apply_eq_act, act_trivial_apply]
    show I (DefiniteUnitaryGroup.RationalPoints B C) (TameTaylorWilesSystems.UnitaryFormsExistence.OpenCompactSubgroups (FiniteAdelicUnitaryGroup₄ B C)) (fS l (TameTaylorWilesSystems.UnitaryFormsExistence.finiteAdelicAction tg l g x) (TameTaylorWilesSystems.UnitaryFormsExistence.finiteAdelicAction tg l g y)) = _
    rw [e]
    exact invariantIntegral_rightTranslation (openCompact_levelSystem hN hD F) g (fS_mem hN hD F l x y)

theorem hm_Mr_of_frame (hN : 0 < N) (hD : DefiniteUnitaryGroup.Datum B N C S) (F : DefiniteUnitaryGroup.Frame N B C S) (tg : IsTopologicalGroup (FiniteAdelicUnitaryGroup₄ B C))
    (l : UnitaryBaseChange.HighestWeightDatum A) : UnitaryBaseChange.IsSmoothAdmissibleUnitarisable (AlgebraicFormsRep tg l) := by
  have hpos : 0 < Module.finrank k B := by rw [hD.dim]; positivity
  exact ⟨smooth_rV tg l, admissible_Mr tg l hpos, unitz_Mr hN hD F tg l⟩

theorem irrS_Mr_comap_of_constA (tg : IsTopologicalGroup (FiniteAdelicUnitaryGroup₄ B C)) (l : UnitaryBaseChange.HighestWeightDatum A) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)}
    (hπ : UnitaryBaseChange.ConstA l π) : UnitaryBaseChange.IsIrreducibleSubrepresentation (AlgebraicFormsRep tg l) (π.comap (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype) := by
  refine ⟨?_, fun g y hy => hπ.2.2.1 g _ hy, fun N' hN' hinv => ?_⟩
  · intro h
    have hle : π ≤ UnitaryBaseChange.AlgebraicAutomorphicForms C l := hπ.1
    apply hπ.2.1
    rw [eq_bot_iff]
    intro f hf
    have := (Submodule.eq_bot_iff _).1 h ⟨f, hle hf⟩ hf
    rw [Submodule.mem_bot]
    exact congrArg Subtype.val this
  · let π' := N'.map (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype
    have h1 : π' ≤ π := by rintro _ ⟨x, hx, rfl⟩; exact hN' hx
    have h2 : ∀ g, ∀ f ∈ π', act UnitaryBaseChange.t1 g f ∈ π' := by
      rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hinv g x hx, rfl⟩
    rcases hπ.2.2.2 π' h1 h2 with e | e
    · left
      rw [eq_bot_iff]
      intro x hx
      have : x.1 ∈ π' := ⟨x, hx, rfl⟩
      rw [e, Submodule.mem_bot] at this
      rw [Submodule.mem_bot]
      exact Subtype.ext this
    · right
      refine le_antisymm hN' fun x hx => ?_
      have : x.1 ∈ π' := e ▸ hx
      obtain ⟨y, hy, hxy⟩ := this
      rwa [show x = y from Subtype.ext hxy.symm]

theorem comp_ex (hD : DefiniteUnitaryGroup.Datum B N C S) (hN : 1 < N) (F : DefiniteUnitaryGroup.Frame N B C S) (l : UnitaryBaseChange.HighestWeightDatum A)
    {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)} (hπ : UnitaryBaseChange.ConstA l π) {w : Pl k} (hw : w ∉ S) (hc : conjPlace k w ≠ w) :
    ∃ σ : Rp (GLv (Fin N) w), DefiniteUnitaryGroup.Comp UnitaryBaseChange.t1 π (F.ψ w hw) σ := by
  have FF := DefiniteUnitaryGroup.tFacts N k B C S F
  haveI := FF.top
  haveI := FF.t2
  obtain ⟨⟨ρ, ⟨hs, hi, j, j0, jN, jh⟩, -⟩, -⟩ := UnitaryBaseChange.LocA.occ (AlgebraicFormsRep FF.top l) _ (irrS_Mr_comap_of_constA FF.top l hπ)
    (spl_w F hw hc) (hm_Mr_of_frame (by omega) hD F FF.top l)
  refine ⟨ρ, ⟨hs, hi⟩, (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype ∘ₗ j, fun h => j0 ?_, jN, fun g hg y => ?_⟩
  · ext y : 1
    exact Subtype.ext (LinearMap.congr_fun h y)
  · show (UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype (j (ρ.π (splitPlaceProjection C (F.ψ w hw) g) y)) = act UnitaryBaseChange.t1 g ((UnitaryBaseChange.AlgebraicAutomorphicForms C l).subtype (j y))
    rw [jh, jw_iw_of_mem_Gv F hw hc hg]
    rfl
end ArtinGaloisProofs.SplitPlaceHeckeEigenvalues
