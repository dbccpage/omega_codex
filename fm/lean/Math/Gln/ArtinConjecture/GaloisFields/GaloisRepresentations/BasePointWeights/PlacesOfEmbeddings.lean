import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Existence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.DecompositionGroups
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets stepWeights IsCMSubfield UnrIn I1 I2 I3 I4 I5 I6 I7 I8)
open ArtinGaloisProofs.InducedHodgeTateWeightStep ArtinGaloisProofs.InducedRepresentationBreaks
noncomputable section
namespace ArtinGaloisProofs.VertexLabelsAndWeights

def CompositumIsCMField : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6), IsCMSubfield d7.frakKCompositumM
def UnrAll : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6), UnrIn d7.frakKCompositumM p
def CosAll : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6), ∃ s : Fin p → AbsGaloisRat, Cosets d7.kk d7.frakKCompositumM s
def TwoAll : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6), ∀ u : Ideal Zb, Over p u → ∃ m ∈ DecompositionGroupAt u, m ∉ Gal d7.kk

section gen
variable {p : ℕ} [Fact p.Prime]

theorem ind_uniq' {j : Qb →+* Ql p} {P Q : Ideal Zb} (h : Ind j P) (h' : Ind j Q) : P = Q :=
  Ideal.ext fun x => (h x).trans (h' x).symm

theorem ind_comp' {j : Qb →+* Ql p} {P : Ideal Zb} (h : Ind j P) (s : AbsGaloisRat) :
    Ind (j.comp (s : Qb →+* Qb)) (s⁻¹ • P) := fun x => by
  rw [Ideal.mem_inv_pointwise_smul_iff, h]; rfl

def prI (σ : Qb →+* Ql p) : Ideal Zb := if h : ∃ Q, Ind σ Q then h.choose else ⊥

theorem inducedPrime_spec (σ : Qb →+* Ql p) : Ind σ (prI σ) := by
  obtain ⟨Q, -, -, hQ⟩ := (PadicHodge.trans p).ind σ
  have ex : ∃ Q, Ind σ Q := ⟨Q, hQ⟩
  unfold prI
  rw [dif_pos ex]
  exact ex.choose_spec

theorem inducedPrime_eq {σ : Qb →+* Ql p} {Q : Ideal Zb} (h : Ind σ Q) : prI σ = Q := ind_uniq' (inducedPrime_spec σ) h

theorem over_inducedPrime (σ : Qb →+* Ql p) : Over p (prI σ) := by
  obtain ⟨Q, m, q, hQ⟩ := (PadicHodge.trans p).ind σ
  rw [inducedPrime_eq hQ]
  exact ⟨m, q⟩

theorem inducedPrime_comp (σ : Qb →+* Ql p) (g : AbsGaloisRat) : prI (σ.comp (g : Qb →+* Qb)) = g⁻¹ • prI σ :=
  inducedPrime_eq (ind_comp' (inducedPrime_spec σ) g)

theorem under_agree {F : Fld} {σ σ' : Qb →+* Ql p} (h : ∀ x ∈ F, σ x = σ' x) :
    (prI σ).under (𝓞 F) = (prI σ').under (𝓞 F) := by
  ext x
  rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, inducedPrime_spec σ, inducedPrime_spec σ']
  have hx : ((algebraMap (𝓞 F) Zb x : Zb) : Qb) ∈ F := (x : F).2
  rw [h _ hx]

end gen
end ArtinGaloisProofs.VertexLabelsAndWeights
