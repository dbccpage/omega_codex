import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.ColumnGroupHomology
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Shapiro.DoubleCosets
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DoubleCosets.Finiteness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DoubleCosets.IwasawaDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DoubleCosets.ParabolicClassNumber
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HochschildSerre.Extensions
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HochschildSerre.SecondPageFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HochschildSerre.DoubleComplex
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.GroupHomology.FiniteGroups
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.GroupHomology.InfiniteCyclic
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.UnipotentRadicalNormal
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.UnipotentPart
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Levi.Finiteness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.GroupHomology.NeatArithmeticGroups
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finHom_lvl {R : Type} [CommRing R] [IsNoetherianRing R] {S : Set (Pl K)} (lev : IsLev p S)
    {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) (g : GA K N) :
    FinHom R (lvl X S J (flagStabilizer σ) g) := by
  have := unip_normal X (S := S) J σ g
  exact finHom_of_ext (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
    (by rw [QuotientGroup.ker_mk']; exact finHom_unip X lev h ch g)
    (finHom_levi X lev h ch g _ (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _))

theorem finite_parab {R : Type} [CommRing R] [IsNoetherianRing R] {S : Set (Pl K)} (lev : IsLev p S) {J : Subgroup (GA K N)}
    (h : IsCompactOpenSubgroupAt S J) (neat : IsNeatAtPlaces X S J) (W : Rep.{0} R J) [Module.Finite R W] {σ : Set (CoordSubspace K N)}
    (ch : IsChain (· ≤ ·) σ) (ne : σ.Nonempty) (pr : ∀ F ∈ σ, F ≠ ⊥ ∧ F ≠ ⊤) (i : ℤ) :
    Module.Finite R ((valid_col X S (typedJ S J W) σ).isDifferentialGraded₂.cx.homology i) := by
  obtain ⟨T, cov⟩ := finite_cosets X lev h ch
  refine col_of_group X S (typedJ S J W) ch (fun n => ?_) i
  exact group_of_cosets X lev h W (flagStabilizer σ) T cov (fun g _ => finHom_lvl X lev h ch g) n

end ArtinAllFieldsProofs.NeatLevelResolution
