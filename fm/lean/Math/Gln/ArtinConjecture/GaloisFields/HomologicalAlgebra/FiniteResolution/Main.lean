import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FiniteResolution.BarToCells
import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.FiniteCellComplex
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix NumberField
open scoped Classical
namespace ArtinGaloisProofs.CellResolutionFiniteness
open ArtinGalois.ArithmeticFiniteResolution ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open ArtinGalois.ArithmeticCellResolution (CellRes)

variable {G : Type} [Group G]

theorem finEndo_of_cellRes (q : ℕ) (h : CellRes G q) : FinEndo G q := by
  obtain ⟨C, _, dim, B, d, hfree, hdim, hfin, hdeq0, hdd, hd2, haug, ⟨c0, hc0⟩, hac0, hac⟩ := h
  have hdeq : ∀ (γ : G) (c : C), d (γ • c) = trC γ (d c) := hdeq0
  let f : List G → (List G →₀ ℂ) := fun σ =>
    if σ = [] then Finsupp.single [] 1 else Finsupp.linearCombination ℂ (ph (G := G) d dim) (ps d dim c0 σ)
  have fne : ∀ σ : List G, σ ≠ [] → f σ = Finsupp.linearCombination ℂ (ph (G := G) d dim) (ps d dim c0 σ) :=
    fun σ h => if_neg h
  refine ⟨B.biUnion (fun b => (ph (G := G) d dim (rep G b)).support), f, if_pos rfl, ?_, ?_, ?_⟩
  · intro γ v
    by_cases hv : v = []
    · subst hv; simp [f, Finsupp.mapDomain_single]
    · have hv' : v.map (γ * ·) ≠ [] := by simpa using hv
      rw [fne _ hv', fne _ hv, ps_smul, linearCombination_cellToBar_translate hfree hdim]; rfl
  · intro σ hσ u hu
    have hne : σ ≠ [] := by rintro rfl; simp at hσ
    rw [fne _ hne, Finsupp.linearCombination_apply] at hu
    obtain ⟨c, hc, hcu⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hu)
    have hu' := Finsupp.support_smul hcu
    have hdc := ps_dim hdim hc0 σ c hc
    obtain ⟨γ, b, hb, hcb⟩ := hfin c (by omega)
    have hrep : rep G c = rep G b := by rw [hcb, rep_smul]
    have e : ph (G := G) d dim c = tr (gg c) (ph d dim (rep G b)) := by
      rw [← hrep, ← cellToBar_smul hfree hdim, gg_cell_spec]
    rw [e, tr_apply] at hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hu')
    exact ⟨gg c, v, Finset.mem_biUnion.2 ⟨b, hb, hv⟩, rfl⟩
  · intro σ hσ
    match σ, hσ with
    | [], _ => simp [f, bdL]
    | [x], _ =>
      have h0 : dim (x • c0) = 0 := by rw [hdim, hc0]
      have e1 : Finsupp.linearCombination ℂ bdL (f [x]) = Finsupp.single [] 1 := by
        rw [fne _ (by simp), ps_one, Finsupp.linearCombination_single, one_smul]
        exact bd_ph_of_dim_eq_zero _ h0
      rw [e1, listBoundary_cons]
      simp [bdL, f]
    | x :: y :: s, hσ =>
      have hs : s.length ≤ q := by simp at hσ; omega
      show bd (f (x :: y :: s)) = _
      rw [fne _ (by simp), map_linearCombination_eq,
        linearCombination_congr_support _ (fun c => Finsupp.linearCombination ℂ (ph (G := G) d dim) (d c)) _ (fun c hc =>
          bd_ph_of_dim_eq_succ hfree hdim hdeq hdd hd2 haug s.length c (by have := ps_dim hdim hc0 _ c hc; simp at this; omega)),
        ← map_linearCombination_eq, ps_chain q hdim hc0 hdeq hac0 hac s.length hs _ (by simp), map_linearCombination_eq]
      apply linearCombination_congr_support
      intro u hu
      have := length_of_mem_support_listBoundary _ u hu
      have hne : u ≠ [] := by rintro rfl; simp at this
      rw [fne _ hne]

theorem finRes_of_cellRes (q : ℕ) (h : CellRes G q) : FinRes G q :=
  finRes_of_finEndo q (finEndo_of_cellRes q h)

end ArtinGaloisProofs.CellResolutionFiniteness

theorem ArtinGalois.ArithmeticCellResolution.arithCellsJ_holds : ArtinGalois.ArithmeticCellResolution.ArithCellsJ := by
  unfold ArtinGalois.ArithmeticCellResolution.ArithCellsJ ArtinGalois.ArithmeticFiniteResolution.ArithRes
  intro h K _ _ N X hX a q
  exact ArtinGaloisProofs.CellResolutionFiniteness.finRes_of_cellRes q (h K N X hX a q)
