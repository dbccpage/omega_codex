import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertIntegrandSplitting.LocalComponent
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain Topology Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertIntegrandFactorisation
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicHeckeAnalysis.GlobalOrbitalAtOnePlace
section F
variable {k : Fld} [NumberField k] [IsCMField k]

def SuperdiagonalSum₅ (g : GlobalChoices k) (N r : ℕ) (b : KernelCoordinateDomain g N r) : RamanujanSelberg.Ad k :=
  ∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then (uH g N r b).val i j else 0

def Rest (g : GlobalChoices k) (w0 : RamanujanSelberg.Pl k) (N r : ℕ) (b : KernelCoordinateDomain g N r) : RamanujanSelberg.Ad k :=
  SuperdiagonalSum₅ g N r b - sg w0 ((SuperdiagonalSum₅ g N r b).2 w0)

theorem character_adelicUnipotent_eq_superdiagonalSum (g : GlobalChoices k) (N r : ℕ) (b : KernelCoordinateDomain g N r) :
    (g.Z N).χ (uH g N r b) = ((g.ψ (SuperdiagonalSum₅ g N r b) : Circle) : ℂ) := by
  unfold Fix.χ SuperdiagonalSum₅; rw [(g.hψ).1 N]

theorem chi_split (g : GlobalChoices k) (w0 : RamanujanSelberg.Pl k) (N r : ℕ) (b : KernelCoordinateDomain g N r) :
    (g.Z N).χ (uH g N r b) = ((g.ψ (sg w0 ((SuperdiagonalSum₅ g N r b).2 w0)) : Circle) : ℂ) * ((g.ψ (Rest g w0 N r b) : Circle) : ℂ) := by
  rw [character_adelicUnipotent_eq_superdiagonalSum, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, Rest, add_sub_cancel]

theorem inertLocalCharacter_eq_superdiagonalSum (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v) {N r : ℕ} (b : KernelCoordinateDomain g N r) :
    (g.Qi v h).inertSuperdiagonalCharacter (inertLocalYElement (g.Qi v h) N r (prI g v h b).1 (prI g v h b).2) =
      ((g.ψ (sg (g.Qi v h).w ((SuperdiagonalSum₅ g N r b).2 (g.Qi v h).w)) : Circle) : ℂ) := by
  have e : (∑ i : Fin N, ∑ j : Fin N, if i.val + 1 = j.val then (cpt (g.Qi v h).w (uH g N r b)).val i j else 0) =
      (SuperdiagonalSum₅ g N r b).2 (g.Qi v h).w := by
    rw [← evalFinitePlace_apply, SuperdiagonalSum₅, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  rw [← inertComponent_adelicUnipotent g v h b]
  unfold QL.inertSuperdiagonalCharacter
  rw [(g.hi v h).2.2.2, e]
  rfl

variable {w0 : RamanujanSelberg.Pl k}

def evI : RamanujanSelberg.Ad k →+ InfiniteAdeleRing k :=
  { toFun := fun x => x.1, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem adelesAgreeOffPlace_sum {ι : Type} (s : Finset ι) (f f' : ι → RamanujanSelberg.Ad k) (h : ∀ i, AdelesAgreeOffPlace w0 (f i) (f' i)) :
    AdelesAgreeOffPlace w0 (∑ i ∈ s, f i) (∑ i ∈ s, f' i) :=
  ⟨by
    show evI (∑ i ∈ s, f i) = evI (∑ i ∈ s, f' i)
    rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ => (h i).1,
   fun w hw => by
    rw [← evalFinitePlace_apply, ← evalFinitePlace_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).2 w hw⟩

theorem adelesAgreeOffPlace_ite (c : Prop) [Decidable c] {x x' : RamanujanSelberg.Ad k} (h : AdelesAgreeOffPlace w0 x x') :
    AdelesAgreeOffPlace w0 (if c then x else 0) (if c then x' else 0) := by
  split_ifs
  · exact h
  · exact AdelesAgreeOffPlace.refl 0

theorem rest_eq (g : GlobalChoices k) {N r : ℕ} (b b' : KernelCoordinateDomain g N r)
    (h1 : ∀ p, AdelesAgreeOffPlace w0 (b.1 p).1 (b'.1 p).1) (h2 : ∀ p, AdelesAgreeOffPlace w0 (b.2 p) (b'.2 p)) :
    Rest g w0 N r b = Rest g w0 N r b' := by
  have hU := groupAgreeOffPlace_adelicUnipotent g b b' h1 h2
  have hS : AdelesAgreeOffPlace w0 (SuperdiagonalSum₅ g N r b) (SuperdiagonalSum₅ g N r b') :=
    adelesAgreeOffPlace_sum _ _ _ fun i => adelesAgreeOffPlace_sum _ _ _ fun j => adelesAgreeOffPlace_ite _ (hU.entries i j)
  unfold Rest
  refine Prod.ext ?_ ?_
  · show (SuperdiagonalSum₅ g N r b).1 - (sg w0 _).1 = (SuperdiagonalSum₅ g N r b').1 - (sg w0 _).1
    rw [hS.1]; rfl
  · refine RestrictedProduct.ext _ _ fun w => ?_
    show (SuperdiagonalSum₅ g N r b).2 w - (sg w0 ((SuperdiagonalSum₅ g N r b).2 w0)).2 w =
      (SuperdiagonalSum₅ g N r b').2 w - (sg w0 ((SuperdiagonalSum₅ g N r b').2 w0)).2 w
    by_cases hw : w = w0
    · subst hw; rw [singleAdele_snd_self₂, singleAdele_snd_self₂, sub_self, sub_self]
    · rw [singleAdele_apply_of_ne₂ hw, singleAdele_apply_of_ne₂ hw, hS.2 w hw]

end F
end ArtinGaloisProofs.InertIntegrandFactorisation
