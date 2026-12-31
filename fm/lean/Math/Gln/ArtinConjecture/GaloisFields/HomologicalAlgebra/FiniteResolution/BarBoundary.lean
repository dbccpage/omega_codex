import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.FiniteFreeResolution
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.CellResolutionFiniteness
open ArtinGalois.ArithmeticFiniteResolution

variable {G : Type} [Group G]

def bd : (List G →₀ ℂ) →ₗ[ℂ] (List G →₀ ℂ) := Finsupp.linearCombination ℂ bdL
def tr (γ : G) : (List G →₀ ℂ) →ₗ[ℂ] (List G →₀ ℂ) := Finsupp.lmapDomain ℂ ℂ (List.map (γ * ·))
def cn (x : G) : (List G →₀ ℂ) →ₗ[ℂ] (List G →₀ ℂ) := Finsupp.lmapDomain ℂ ℂ (x :: ·)

lemma tr_apply (γ : G) (z : List G →₀ ℂ) : tr γ z = z.mapDomain (List.map (γ * ·)) := rfl
lemma consChain_apply (x : G) (z : List G →₀ ℂ) : cn x z = z.mapDomain (x :: ·) := rfl

lemma listBoundary_cons (x : G) (s : List G) : bdL (x :: s) = Finsupp.single s 1 - cn x (bdL s) := rfl

lemma bd_single (s : List G) (c : ℂ) : bd (Finsupp.single s c) = c • bdL s := by
  simp [bd]

lemma boundary_consChain₂ (x : G) (z : List G →₀ ℂ) : bd (cn x z) = z - cn x (bd z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]; abel
  | single s c =>
    rw [consChain_apply, Finsupp.mapDomain_single, bd_single, bd_single, listBoundary_cons, map_smul, smul_sub,
      Finsupp.smul_single, smul_eq_mul, mul_one]

lemma boundary_listBoundary (s : List G) : bd (bdL s) = 0 := by
  induction s with
  | nil => simp [bdL]
  | cons x s ih => rw [listBoundary_cons, map_sub, boundary_consChain₂, ih, bd_single, one_smul, map_zero, sub_zero, sub_self]

lemma tr_mul (γ δ : G) (z : List G →₀ ℂ) : tr (γ * δ) z = tr γ (tr δ z) := by
  rw [tr_apply, tr_apply, tr_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext l
  simp [Function.comp_def, List.map_map, mul_assoc]

lemma tr_single (γ : G) (s : List G) (c : ℂ) : tr γ (Finsupp.single s c) = Finsupp.single (s.map (γ * ·)) c := by
  rw [tr_apply, Finsupp.mapDomain_single]

lemma listBoundary_map_mul (γ : G) (s : List G) : bdL (s.map (γ * ·)) = tr γ (bdL s) := by
  induction s with
  | nil => simp [bdL]
  | cons x s ih =>
    rw [List.map_cons, listBoundary_cons, listBoundary_cons, ih, map_sub, tr_single, consChain_apply, consChain_apply, tr_apply, tr_apply,
      ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 2

lemma bd_tr (γ : G) (z : List G →₀ ℂ) : bd (tr γ z) = tr γ (bd z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c => rw [tr_single, bd_single, bd_single, listBoundary_map_mul, map_smul]

lemma lc_tr (v : List G → (List G →₀ ℂ)) (γ : G) (hv : ∀ u, v (u.map (γ * ·)) = tr γ (v u)) (w : List G →₀ ℂ) :
    Finsupp.linearCombination ℂ v (tr γ w) = tr γ (Finsupp.linearCombination ℂ v w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c => rw [tr_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single, hv, map_smul]

lemma length_of_mem_support_listBoundary (s : List G) : ∀ u ∈ (bdL s).support, u.length + 1 = s.length := by
  induction s with
  | nil => simp [bdL]
  | cons x s ih =>
    intro u hu
    rw [listBoundary_cons] at hu
    have h1 := Finsupp.support_sub hu
    rcases Finset.mem_union.1 h1 with h | h
    · have := Finsupp.support_single_subset h
      rw [Finset.mem_singleton] at this
      subst this; simp
    · rw [consChain_apply] at h
      have h2 := Finsupp.mapDomain_support h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h2
      have := ih v hv
      simp [this]

end ArtinGaloisProofs.CellResolutionFiniteness
