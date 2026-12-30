import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.EvaluationAlongEmbedding

namespace PadicSections.G.LtL_X1_C2e

open PadicSections.B PadicSections.G.LtL_X1_C2a

variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L]

theorem ev_sub (ι : F →ₐ[κ] K) (z : F) :
    ev (L := L) (MonoidAlgebra.single z 1 - MonoidAlgebra.single 1 (ι z)) =
      algebraMap F L z - algebraMap K L (ι z) := by
  rw [map_sub, ev_single, ev_single]; simp

theorem cst_sub (ι : F →ₐ[κ] K) (z : F) :
    cst ι (MonoidAlgebra.single z 1 - MonoidAlgebra.single 1 (ι z)) = 0 := by
  rw [map_sub, cst_single, cst_single]; simp

theorem exists_place (hE : PadicSections.V.IsConstantFieldExtension κ F K L)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    (hF : IsFunField κ F) (ι : F →ₐ[κ] K) :
    ∃ Q : HPlace K L, ∀ z, PadicSections.G.ArtinSchreierPicard.Val Q (algebraMap F L z) (ι z) := by
  classical
  let A : Subring L := (ev (K := K) (F := F) (L := L)).range.toSubring
  let I : Ideal A := Ideal.span {x : A | ∃ z : F, (x : L) = algebraMap F L z - algebraMap K L (ι z)}
  have hImem : ∀ x ∈ I, ∃ q : MonoidAlgebra K F, ev q = (x : L) ∧ cst ι q = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨z, hz⟩ := h
      exact ⟨_, by rw [ev_sub, hz], cst_sub ι z⟩
    | zero => exact ⟨0, by simp, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, hp0⟩ := hx
      obtain ⟨q, hq, hq0⟩ := hy
      exact ⟨p + q, by rw [map_add, hp, hq]; rfl, by rw [map_add, hp0, hq0, add_zero]⟩
    | smul a x _ hx =>
      obtain ⟨q, hq, hq0⟩ := hx
      obtain ⟨p, hp⟩ : ∃ p, ev p = (a : L) := a.2
      exact ⟨p * q, by rw [map_mul, hp, hq]; rfl, by rw [map_mul, hq0, mul_zero]⟩
  have hI : I ≠ ⊤ := by
    intro htop
    obtain ⟨q, hq, hq0⟩ := hImem 1 (htop ▸ Submodule.mem_top)
    have h1 : ev (L := L) (q - 1) = 0 := by rw [map_sub, hq, map_one]; simp
    have h2 := cst_of_ev hE hc ι _ h1
    rw [map_sub, hq0, map_one, zero_sub, neg_eq_zero] at h2
    exact one_ne_zero h2
  obtain ⟨B, hAB, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hmemA : ∀ z : F, algebraMap F L z - algebraMap K L (ι z) ∈ B.nonunits := by
    intro z
    apply hnon
    refine ⟨⟨_, MonoidAlgebra.single z 1 - MonoidAlgebra.single 1 (ι z), ev_sub ι z⟩, ?_, rfl⟩
    exact Ideal.subset_span ⟨z, rfl⟩
  have hK : ∀ c : K, algebraMap K L c ∈ B := by
    intro c
    apply hAB
    exact ⟨MonoidAlgebra.single 1 c, by show ev (MonoidAlgebra.single 1 c) = _; rw [ev_single]; simp⟩
  have hne : B ≠ ⊤ := by
    obtain ⟨x, hxt, -⟩ := hF.2.1
    have htr := PadicSections.G.ConstantExtensionFunctionField₂.trans_map hE x hxt
    intro htop
    have h := hmemA x
    rw [htop] at h
    have h0 : algebraMap F L x - algebraMap K L (ι x) = 0 := by
      rcases (ValuationSubring.mem_nonunits_iff_or (A := (⊤ : ValuationSubring L))).mp h with h0 | h0
      · exact h0
      · exact absurd (ValuationSubring.mem_top _) h0
    apply htr
    exact ⟨Polynomial.X - Polynomial.C (ι x), Polynomial.X_sub_C_ne_zero _, by
      simp [sub_eq_zero.mp h0]⟩
  exact ⟨⟨B, hK, hne⟩, fun z => hmemA z⟩

end PadicSections.G.LtL_X1_C2e
