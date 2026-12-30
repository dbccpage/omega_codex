import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Position
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Rows
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K]
  {ι ι' σ Λ Λ' A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype σ] [DecidableEq σ]
  [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A']
  {t : Bool} {j : Unr p →+* Λ} {f : Λ →+* A} {f' : Λ' →+* A'} {r : MatRep K.fixingSubgroup ι Λ} {r' : MatRep K.fixingSubgroup ι' Λ}
  {c : σ → Form K.fixingSubgroup ι A} {d : Form K.fixingSubgroup ι A}

variable (j f r) in
def FromEdge : Prop := ∃ (Λ₀ : Type) (_ : CommRing Λ₀) (_ : IsCNL Λ₀) (φ : Λ₀ →+* Λ) (_ : IsLocalHom φ) (j₀ : Unr p →+* Λ₀)
  (r₀ : MatRep K.fixingSubgroup ι Λ₀), φ.comp j₀ = j ∧ r₀.map φ = r ∧ AtEdge (f.comp φ) r₀

variable (j) in
theorem AtEdge.fromEdge (h : AtEdge f r) : FromEdge j f r := ⟨Λ, _, ‹_›, .id Λ, inferInstance, j, r, rfl, rfl, h⟩

theorem FromEdge.map (h : FromEdge j f r) (φ : Λ →+* Λ') [IsLocalHom φ] (a : A →+* A') [IsLocalHom a] (e : a.comp f = f'.comp φ) :
    FromEdge (φ.comp j) f' (r.map φ) := by
  obtain ⟨Λ₀, _, _, ψ, _, j, r, rfl, rfl, h⟩ := h
  exact ⟨Λ₀, _, ‹_›, φ.comp ψ, inferInstance, j, r, rfl, rfl, by rw [← RingHom.comp_assoc, ← e]; exact CohomologyPosition.Fn.edge_comp h a⟩

theorem IsPos.mapLocal (k : IsPos t j f r c) (φ : Λ →+* Λ') [IsLocalHom φ] (a : A →+* A') [IsLocalHom a] (e : a.comp f = f'.comp φ) :
    IsPos t (φ.comp j) f' (r.map φ) fun i => (c i).map a :=
  ⟨CohomologyPosition.Fn.cond_map φ a e k.1, k.card, fun i => CohomologyPosition.Fn.form_map φ a e (k.form i)⟩

theorem FromEdge.regular [PComplete p Λ] (h : FromEdge j f r) : Regular f r fun g => padicIntHom p Λ (fixingCyclotomicCharacter g) := by
  obtain ⟨Λ₀, _, _, ψ, _, j, r, -, rfl, h⟩ := h
  have z : ℤ_[p] →+* Λ₀ := j.comp ((algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict (Unr p) (Subalgebra.algebraMap_mem _))
  rw [← padicIntHom_unique (ψ.comp z)]
  exact ⟨(CohomologyPosition.CocycleGenerators.regular h z).1, (CohomologyPosition.CocycleGenerators.regular h z).2⟩

variable (h : FromEdge j f r) (hp : p ≠ 2)
include h hp

variable (t σ) in
theorem FromEdge.exists_pos (e : 2 * Fintype.card σ = Module.finrank ℚ_[p] K * Fintype.card ι) : ∃ c : σ → _, IsPos t j f r c := by
  obtain ⟨_, _, _, φ, _, j, r, rfl, rfl, h⟩ := h
  obtain ⟨c, k⟩ := h.exists_pos σ t j hp e
  exact ⟨_, k.mapLocal φ (.id A) rfl⟩

theorem FromEdge.isForm_iff (k : IsPos t j f r c) : IsForm t j f r d ↔ Spanned f r c d := by
  obtain ⟨_, _, _, φ, _, j, r, rfl, rfl, h⟩ := h
  exact CohomologyPosition.GeneratorProjection.isForm_iff φ h hp k

theorem FromEdge.compl (k : IsPos t j f r c) {c' : σ → _} (k' : IsPos (!t) j f r c') : IsCond f r (Sum.elim c c') := by
  obtain ⟨_, _, _, φ, _, j, r, rfl, rfl, h⟩ := h
  exact CohomologyPosition.GeneratorProjection.compl φ h hp k k'

theorem FromEdge.comp (h' : FromEdge j f r') (k : IsForm t j f r d) {X : Matrix ι ι' Λ} (e : ∀ g, r g * X = X * r' g) :
    IsForm t j f r' (d.comp (X.map f)) := by
  obtain ⟨Λ₀, _, _, ψ, _, _, r', -, rfl, h'⟩ := h'
  exact CohomologyPosition.Fn.form_comp k (h'.cont.localHom ψ) (CohomologyPosition.Fn.par_map ψ (.id A) (RingHom.id_comp _) (CohomologyPosition.exists_par h').choose_spec) e

end ArtinAllFields.EF.MC
