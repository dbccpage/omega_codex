import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Main
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.LatticeIndependence
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.LeviTriple
import Gln.GaussianModel.ArthurParameters.DualGroup.DualLieAlgebra

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArthurParameters
open Matrix
variable {ι ι' n n' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {C : Cartan ι} {C' : Cartan ι'}

variable (ι) in
def Cartan.edges : Cartan (ι ⊕ ι) where
  A := 1 + fromBlocks 1 (-1) (-1) 1
  finite.diag := by simp
  finite.offDiag_nonpos := by rintro (i | i) (j | j) <;> by_cases e : i = j <;> simp [e]
  finite.zero_comm := by rintro (i | i) (j | j) <;> by_cases e : i = j <;> simp [e, Ne.symm]
  finite.exists_posDef := ⟨fun _ => 1, by simp, by
    simpa [fromBlocks_transpose, fromBlocks_multiply] using
      PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self (fromBlocks 1 (-1) 0 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ))⟩

theorem Cartan.exists_embedding (C : Cartan ι) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (D : Cartan κ) (_ : C.Embedding D), ∀ i, ∃ j ≠ i, D.A i j ≠ 0 := by
  let p (i) := ∃ j ≠ i, C.A i j ≠ 0
  have zero {i j} (h : ¬p i) (ne : j ≠ i) : C.A i j = 0 := by_contra fun e => h ⟨j, ne, e⟩
  refine ⟨_, _, _, (C.restrict p).times (edges ι), ⟨fun i => if h : p i then .inl ⟨i, h⟩ else .inr (.inl i), fun i j => ?_, fun i j => ?_⟩, ?_⟩
  · beta_reduce
    split_ifs <;> simp
  · by_cases e : i = j
    · simp [e]
    split_ifs with a b b
    exacts [rfl, ((C.finite.zero_comm _ _).1 (zero b e)).symm, (zero a (.symm e)).symm, by simp [times, edges, e, zero a (.symm e)]]
  rintro (⟨i, j, ne, e⟩ | i | i)
  · exact ⟨.inl ⟨j, i, ne.symm, mt (C.finite.zero_comm _ _).1 e⟩, by simpa, e⟩
  · exact ⟨.inr (.inr i), by simp [times, edges]⟩
  · exact ⟨.inr (.inl i), by simp [times, edges]⟩

namespace Chevalley

theorem Arthur.levi {G : Chevalley C n} (h : G.Arthur) (σ : C'.Embedding C) (G' : Chevalley C' n') : G'.Arthur := by
  intro E _ _ v g' s L' _ _ _ H' b' A'
  obtain ⟨L, _, _, _, H, b, A⟩ := DualLieAlgebra.exists_dual C
  obtain ⟨g, c, rfl, log, general⟩ := Spectrum.Induce.exists_twist σ g' (Set.toFinite {(v.asIdeal.absNorm : ℂ), (v.asIdeal.absNorm : ℂ)⁻¹}).countable
  exact Spectrum.Induce.hasArthurForm_comp σ A A' (NumberField.HeightOneSpectrum.one_lt_absNorm v) log general
    (h E v g ((s.congr (G.levi σ)).induce c log) L H b A)

theorem arthur_of_higher_rank (h : ∀ {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n),
    (∀ i, ∃ j ≠ i, C.A i j ≠ 0) → G.Arthur) (G : Chevalley C n) : G.Arthur :=
  let ⟨_, _, _, D, σ, p⟩ := C.exists_embedding
  (h D.standard p).levi σ G

end Chevalley
end ArthurParameters
