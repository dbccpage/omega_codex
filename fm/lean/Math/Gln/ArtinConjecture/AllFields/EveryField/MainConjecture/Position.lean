import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.GeneratorsLemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Functional
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Rows
import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K K' : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K'] [HasQuad K] [HasQuad K']
  {ι ι' σ Λ Λ' A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype σ] [DecidableEq σ]
  [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A']
  {t : Bool} {j : Unr p →+* Λ} {f : Λ →+* A} {f' : Λ' →+* A'} {r : MatRep K.fixingSubgroup ι Λ} {r' : MatRep K.fixingSubgroup ι' Λ}
  {c : σ → Form K.fixingSubgroup ι A} {d : Form K.fixingSubgroup ι A}

theorem AtEdge.regular [PComplete p Λ] (h : AtEdge f r) : Regular f r fun g => padicIntHom p Λ (fixingCyclotomicCharacter g) := CohomologyPosition.CocycleGenerators.regular h _

variable (t j σ) in
theorem AtEdge.exists_pos (h : AtEdge f r) (hp : p ≠ 2) (e : 2 * Fintype.card σ = Module.finrank ℚ_[p] K * Fintype.card ι) :
    ∃ c : σ → _, IsPos t j f r c := CohomologyPosition.GeneratorProjection.exists_pos t j σ h hp e

theorem IsPos.isForm_iff (k : IsPos t j f r c) (hp : p ≠ 2) (h : AtEdge f r) : IsForm t j f r d ↔ Spanned f r c d :=
  CohomologyPosition.GeneratorProjection.isForm_iff (j := j) (r := r) (f := f) (.id Λ) h hp k

theorem IsPos.compl (k : IsPos t j f r c) {c' : σ → _} (k' : IsPos (!t) j f r c') (hp : p ≠ 2) (h : AtEdge f r) :
    IsCond f r (Sum.elim c c') := CohomologyPosition.GeneratorProjection.compl (j := j) (r := r) (f := f) (.id Λ) h hp k k'

theorem IsCond.spanned (k : IsCond f r c) (hp : p ≠ 2) (j : Unr p →+* Λ) (h : AtEdge f r) (e : Fintype.card σ = Module.finrank ℚ_[p] K * Fintype.card ι)
    (cyc : ∀ v, d.val (fun g => (r g).map f *ᵥ v - v) = 0) : Spanned f r c d := CohomologyPosition.GeneratorProjection.spanned k hp j h e cyc

theorem IsPos.map (k : IsPos t j f r c) (hp : p ≠ 2) (h : AtEdge f r) (φ : Λ →+* Λ') [IsLocalHom φ] (a : A →+* A') [IsLocalHom a]
    (e : a.comp f = f'.comp φ) (h' : AtEdge f' (r.map φ)) : IsPos t (φ.comp j) f' (r.map φ) fun i => (c i).map a :=
  ⟨CohomologyPosition.Fn.cond_map φ a e k.1, k.card, fun i => CohomologyPosition.Fn.form_map φ a e (k.form i)⟩

theorem IsForm.comp (k : IsForm t j f r d) (hp : p ≠ 2) (h : AtEdge f r) (h' : AtEdge f r') {X : Matrix ι ι' Λ}
    (e : ∀ g, r g * X = X * r' g) : IsForm t j f r' (d.comp (X.map f)) := CohomologyPosition.Fn.form_comp k h'.cont (CohomologyPosition.exists_par h').choose_spec e

theorem IsForm.push {φ : K'.fixingSubgroup →* K.fixingSubgroup} {s : Weil p} {d} (k : IsForm (t ^^ (deg s).bodd) j f (r.pull φ) d)
    (hp : p ≠ 2) (h : AtEdge f r) (e : ∀ g, (φ g).1 = (gal s)⁻¹ * g * gal s) : IsForm t j f r (Form.push φ d) := CohomologyPosition.Fn.form_push k h e

theorem AtEdge.pull (h : AtEdge f r) {φ : K'.fixingSubgroup →* K.fixingSubgroup} {s : PadicAbsoluteGaloisGroup₂ p} (e : ∀ g, (φ g).1 = s⁻¹ * g * s) :
    AtEdge f (r.pull φ) := CohomologyPosition.Fn.edge_pull e h

end ArtinAllFields.EF.MC
