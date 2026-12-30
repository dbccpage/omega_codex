import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.InertiaFixesRoots
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueNorm.InertiaConjugation

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open HE

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem mem_subfieldWithFiniteConstants_of_mem (F : IntermediateField K (HE.Cl K)) (a : ℕ) :
    ∀ x ∈ F, x ∈ SubfieldWithFiniteConstants p (F : Set (HE.Cl K)) a := fun x hx => Subfield.subset_closure (Or.inl hx)

def constantExtField (F : IntermediateField K (HE.Cl K)) (a : ℕ) : IntermediateField K (HE.Cl K) :=
  (SubfieldWithFiniteConstants p (F : Set (HE.Cl K)) a).toIntermediateField fun x => mem_subfieldWithFiniteConstants_of_mem p F a _ (F.algebraMap_mem x)

theorem constantExtField_sub (F : IntermediateField K (HE.Cl K)) (a : ℕ) :
    (constantExtField p F a).toSubfield = SubfieldWithFiniteConstants p (F : Set (HE.Cl K)) a := rfl

theorem constantExtField_le (F : IntermediateField K (HE.Cl K)) (a : ℕ) : F ≤ constantExtField p F a :=
  fun x hx => mem_subfieldWithFiniteConstants_of_mem p F a x hx

def constantExtExcludedPlaces (X : Cv K) (a : ℕ) : Set (ValuationSubring (constantExtField p X.F a)) :=
  {v | v.comap (IntermediateField.inclusion (constantExtField_le p X.F a)).toRingHom ∈ X.S}

def constantExtCurve (X : Cv K) (a : ℕ) : Cv K := ⟨constantExtField p X.F a, constantExtExcludedPlaces p X a⟩

theorem gd_constantExtCurve_iff (X : Cv K) (a : ℕ) (w : ValuationSubring (HE.Cl K)) :
    Gd (constantExtCurve p X a).F (constantExtCurve p X a).S w ↔ Gd X.F X.S w := Iff.rfl


set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem constantExtCurve_group_le (X : Cv K) (a : ℕ) : (constantExtCurve p X a).G ≤ X.G := by
  intro g hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  exact fun x hx => hg x (constantExtField_le p X.F a hx)

theorem mem_constantExtCurve_group (X : Cv K) {a : ℕ} (ha : 1 ≤ a) {g : HE.GK K} (hg : g ∈ X.G)
    (hc : ∀ c ∈ HE.kSet (K := K) p, g c = c) : g ∈ (constantExtCurve p X a).G := by
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  have hle : SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ≤
      RingHom.eqLocusField (g : HE.Cl K →+* HE.Cl K) (RingHom.id _) := by
    refine Subfield.closure_le.2 ?_
    rintro y (hy | hy)
    · exact hg y hy
    · exact hc y ⟨a, ha, hy⟩
  exact hle (show x ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a from hx)

theorem inertia_mem_constantExtCurve_group (X : Cv K) {a : ℕ} (ha : 1 ≤ a) {i : HE.GK K} (hi : i ∈ X.G)
    {w : ValuationSubring (HE.Cl K)} (h : HE.InertAt i w) : i ∈ (constantExtCurve p X a).G := by
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  exact mem_constantExtCurve_group p X ha hi fun c hc => InertiaFixesTameRoots.inert_const p h hc

theorem geometricPart_constantExtCurve (X : Cv K) {a : ℕ} (ha : 1 ≤ a) :
    HE.barPart (K := K) p (constantExtCurve p X a).G = HE.barPart (K := K) p X.G := by
  ext g
  exact ⟨fun h => ⟨constantExtCurve_group_le p X a h.1, h.2⟩, fun h => ⟨mem_constantExtCurve_group p X ha h.1 h.2, h.2⟩⟩

theorem symm_apply_eq_of_mem_group (X : Cv K) {h : HE.GK K} (hh : h ∈ X.G) (x : X.F) :
    h.symm (x : HE.Cl K) = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff] at hh
  rw [AlgEquiv.symm_apply_eq]; exact (hh x x.2).symm

theorem gd_act_iff (X : Cv K) {h : HE.GK K} (hh : h ∈ X.G) (w : ValuationSubring (HE.Cl K)) :
    Gd X.F X.S (HE.act h w) ↔ Gd X.F X.S w := by
  have e : (HE.act h w).comap (algebraMap X.F (HE.Cl K)) = w.comap (algebraMap X.F (HE.Cl K)) := by
    ext x
    change h.symm (x : HE.Cl K) ∈ w ↔ (x : HE.Cl K) ∈ w
    rw [symm_apply_eq_of_mem_group X hh x]
  have t : HE.act h w = ⊤ ↔ w = ⊤ := by
    constructor
    · intro e1
      rw [eq_top_iff]
      intro y _
      have : h y ∈ HE.act h w := by rw [e1]; exact ValuationSubring.mem_top _
      change h.symm (h y) ∈ w at this
      simpa using this
    · intro e1
      rw [e1, eq_top_iff]
      intro y _
      change h.symm y ∈ (⊤ : ValuationSubring (HE.Cl K))
      exact ValuationSubring.mem_top _
  unfold Gd
  rw [e, Ne, Ne, t]

end AffineCurveCorrespondences
end G
end PadicSections
