import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.PrescribedCompletion
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.GlobalizingLocalExtensions
open WeilDeligneTheory WeilDeligneTheory.B CharactersWithLocalConditions AutomorphyLiftingStatement
theorem globL : N.LocalExtensionGlobalisation := by
  intro F _ P hP y hle
  have hFy : F ≤ y.k := hle.1
  have eP : P = y.P := hle.2
  have : FiniteDimensional ℚ y.k := y.fd
  obtain ⟨L, fL, hyL, gn⟩ := exists_normal y.k
  obtain ⟨E, sE, -, lE, -⟩ := WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂ F F inferInstance
    ⟨le_rfl, fun _ hg _ hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩ {(PolarisedDeformation.pt F P hP).v} ∅ (fun _ => P) (fun _ => L) (fun _ => True)
    (fun w hw => by
      obtain rfl := Finset.mem_singleton.1 hw
      refine ⟨hP, (PolarisedDeformation.pt F P hP).ov, hFy.trans hyL, fL, fun g hg h hh => ?_⟩
      obtain ⟨gD, -⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨hD, hG⟩ := Subgroup.mem_inf.1 hh
      exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem gD hD) (inv_mem gD), gn g h hG⟩)
  have lE' : AutomorphyLiftingStatement.loc E P = AutomorphyLiftingStatement.loc L P := lE _ (Finset.mem_singleton_self _)
  obtain ⟨hFE, fE, nE, sv⟩ := sE
  have hDF : y.D ≤ Gal F := inf_le_right.trans (Gal_anti hFy)
  have hEF : Gal E ≤ Gal F := Gal_anti hFE
  let H : Subgroup G := (y.D.subgroupOf (Gal F) ⊔ (Gal E).subgroupOf (Gal F)).map (Gal F).subtype
  have hDH : y.D ≤ H := fun g hg => ⟨⟨g, hDF hg⟩, Subgroup.mem_sup_left hg, rfl⟩
  have hEH : Gal E ≤ H := fun g hg => ⟨⟨g, hEF hg⟩, Subgroup.mem_sup_right hg, rfl⟩
  have hHF : H ≤ Gal F := by
    rintro _ ⟨g, -, rfl⟩
    exact g.2
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono hEH (isOpen_Gal E)
  have e : Gal (IntermediateField.fixedField H) = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  refine ⟨IntermediateField.fixedField H, E, fun x hx => ?_, fun x hx => ?_, ⟨hFE, fE, nE, sv⟩, ?_⟩
  · exact (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_Gal.1 (hHF hg) x hx
  · exact mem_of_fixed fun g hg => (IntermediateField.mem_fixedField_iff _ _).1 hx g (hEH hg)
  · show Dec P ⊓ Gal (IntermediateField.fixedField H) = y.D
    rw [e]
    refine le_antisymm ?_ (le_inf (eP ▸ inf_le_left) hDH)
    rintro g ⟨gD, ⟨g', hg', rfl⟩⟩
    have := Subgroup.mul_normal (y.D.subgroupOf (Gal F)) ((Gal E).subgroupOf (Gal F))
    have h2 : g' ∈ ((y.D.subgroupOf (Gal F) ⊔ (Gal E).subgroupOf (Gal F) : Subgroup _) : Set (Gal F)) := hg'
    rw [this] at h2
    obtain ⟨d, hd, u, hu, rfl⟩ := Set.mem_mul.1 h2
    have dy : (d : G) ∈ y.D := hd
    have dD : (d : G) ∈ Dec P := by rw [eP]; exact dy.1
    have uD0 : (u : G) ∈ Dec P := by
      have : (u : G) = (d : G)⁻¹ * ((d * u : Gal F) : G) := by simp
      rw [this]
      exact (Dec P).mul_mem ((Dec P).inv_mem dD) gD
    have uD : (u : G) ∈ AutomorphyLiftingStatement.loc E P := ⟨uD0, hu⟩
    rw [lE'] at uD
    have uy : (u : G) ∈ y.D := by
      have : (u : G) ∈ AutomorphyLiftingStatement.loc L P := uD
      rw [eP] at this
      exact ⟨this.1, Gal_anti hyL this.2⟩
    exact mul_mem dy uy
end SolubleTowers.GlobalizingLocalExtensions
