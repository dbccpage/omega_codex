import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.CommonVector
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.OpenStabilisers
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Components
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Adeles.Basic
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelFormInClassProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SphericalVectors GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc

theorem bas : AdelicAnalysis.St_bas := GeneralLinearForms.Proofs₂.AdeleNormBasics.main GeneralLinearForms.Proofs₂.PlaceNormsFirst.main
theorem cmp : AdelicAnalysis.St_cmp := GeneralLinearForms.Proofs₂.AdelicGroupComponents.main bas

def stab {H G' : Type} [Group H] [Group G'] (j : H →* G') (Φ : G' → ℂ) : Subgroup H where
  carrier := {x | ∀ g, Φ (g * j x) = Φ g}
  one_mem' := fun g => by rw [map_one, mul_one]
  mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
  inv_mem' := fun {a} ha g => by
    have := ha (g * j a⁻¹)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    exact this.symm

theorem stab_nhd {H G' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G'] (j : H →* G') (Φ : G' → ℂ) (U : Set H)
    (hU : IsOpen U) (h1 : (1 : H) ∈ U) (h : ∀ x ∈ U, ∀ g, Φ (g * j x) = Φ g) : IsOpen {x | ∀ g, Φ (g * j x) = Φ g} :=
  (stab j Φ).isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (hU.mem_nhds h1) h)

theorem act_dif {H : Type} [Group H] (y : H) (φ : H → ℂ) (g : H) :
    act (Finsupp.single y 1 - Finsupp.single 1 1) φ g = φ (g * y) - φ g := by
  unfold act
  rw [Finsupp.sum_sub_index (fun a b c => by ring), Finsupp.sum_single_index (by ring), Finsupp.sum_single_index (by ring)]
  simp

theorem main : RecurrencesAndSeparation.St_lvl → ClassHasFormOfLevel := by
  intro lvl k _ _ _ _ v g hE hL
  have Bs := bas k
  have C := cmp k g.n
  have hOn : ∀ y : GL (Fin g.n) (v.adicCompletion k), IsTrivialOffPlaces {v} (finitePlaceEmbedding v y : G k g.n) :=
    fun y => ⟨(C.jF v y).1, fun w hw => (C.jF v y).2.2 w (by simpa using hw)⟩
  have hO : IsOpen {x | ∀ y, g.φ (y * finitePlaceEmbedding v x) = g.φ y} := by
    rcases hL with ⟨a, ha⟩ | ⟨ε, hε, hl⟩
    · exact stab_nhd (finitePlaceEmbedding v) g.φ _ (isOpen_integralGL₇ Bs C v) (one_mem _) ha.2.1
    · refine stab_nhd (finitePlaceEmbedding v) g.φ ((KO v g.n : Set _) ∩ ⋂ a, ⋂ b, {y | ‖(y.val - 1) a b‖ < ε}) ?_ ?_ ?_
      · refine (isOpen_integralGL₇ Bs C v).inter (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_)
        have c1 : Continuous fun y : GL (Fin g.n) (v.adicCompletion k) => (y.val - 1) a b :=
          (Units.continuous_val.sub continuous_const).matrix_elem a b
        exact isOpen_lt (continuous_norm.comp c1) continuous_const
      · refine ⟨one_mem _, ?_⟩
        simp only [Set.mem_iInter]
        intro a b
        simpa using hε
      · rintro x ⟨hx, hx'⟩
        simp only [Set.mem_iInter] at hx'
        exact hl v (Finset.mem_singleton_self v) x hx fun a b => (hx' a b).le
  obtain ⟨φ', hCl, hrel, hSat, -⟩ := lvl k v g hE hO
  refine ⟨φ', hCl, hSat, ?_⟩
  intro ε hl u hu x hx hn y
  obtain rfl := Finset.mem_singleton.1 hu
  have h0 : act (Finsupp.single (finitePlaceEmbedding u x) 1 - Finsupp.single 1 1) g.φ = 0 := by
    funext z
    rw [act_dif, hl u hu x hx hn z, sub_self]; rfl
  have h1 := hrel _ (fun z hz => ?_) h0
  · have := congrFun h1 y
    rw [act_dif] at this
    exact sub_eq_zero.1 this
  · have := Finsupp.support_sub hz
    rcases Finset.mem_union.1 this with h | h
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]; exact hOn x
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h), ← map_one (finitePlaceEmbedding u)]; exact hOn 1

end GeneralLinearForms.Proofs₂.LevelFormInClassProof
