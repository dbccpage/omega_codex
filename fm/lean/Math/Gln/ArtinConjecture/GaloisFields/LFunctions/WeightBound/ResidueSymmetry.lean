import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightBound.Assembly
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Complex
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_wt
open ArtinGalois.AW ArtinGalois.AW.Places

section bar
variable {B : Places}
theorem bar_bar (p : B.P) : bar (bar p) = p := by
  apply Subtype.ext
  by_cases h : B.split p.1.1 <;> simp [bar, h]
theorem place_bar₅ (p : B.P) : pl (bar p) = pl p := by
  by_cases h : B.split p.1.1 <;> simp [bar, pl, h]
theorem deg_bar (p : B.P) : deg (bar p) = deg p := by
  by_cases h : B.split p.1.1 <;> simp [bar, deg, h]
theorem nm_bar_eq (p : B.P) : nm (bar p) = nm p := by
  unfold nm; rw [place_bar₅, deg_bar]
theorem mu_bar (p : B.P) : mu (bar p) = mu p := by
  unfold mu; rw [place_bar₅, deg_bar]
def barEquiv₅ (B : Places) : B.P ≃ B.P := ⟨bar, bar, bar_bar, bar_bar⟩
theorem st_st (a : B.P → ℂ) : st (st a) = a := by
  funext p; simp [st, bar_bar]
theorem off_st (S : Finset B.V) (a : B.P → ℂ) : off S (st a) = st (off S a) := by
  funext p; by_cases h : pl p ∈ S <;> simp [off, st, place_bar₅, h]
theorem tsum_bar (f : B.P → ℂ) : ∑' p, f (bar p) = ∑' p, f p := Equiv.tsum_eq (barEquiv₅ B) f
theorem pair_shift_star (b : B.P → ℂ) (z : ℂ) : pr (sh (st b) z) (st (st b)) = pr (sh b z) (st b) := by
  rw [st_st]
  unfold pr sh st
  rw [← tsum_bar (fun q => b q * (nm q : ℂ) ^ (-z) * conj (b (bar (bar q))))]
  congr 1; funext p
  simp only [nm_bar_eq, bar_bar]; ring
theorem pr_sh_off_st_eq (S : Finset B.V) (a : B.P → ℂ) (z : ℂ) :
    pr (sh (off S (st a)) z) (st (off S (st a))) = pr (sh (off S a) z) (st (off S a)) := by
  rw [off_st, pair_shift_star]
end bar

open scoped Classical in
theorem dite_ex_congr {α β : Type} {P Q : α → Prop} (h : P = Q) (f : α → β) (d : β) :
    (if h : ∃ G, P G then f h.choose else d) = (if h : ∃ G, Q G then f h.choose else d) := by
  subst h; rfl

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW in
theorem resSym : ArtinGaloisProofs.a12_wt.ResSym := by
  intro ht hc hb hct hcd he1 he2 has hl1 k _ _ k' L K _ _ hS T gc hk Tw n π
  obtain ⟨h1, hrk, hcd', hdat⟩ := (hb k k' L K hS T gc hk).2 π
  show ‖DDc (base T) (PlacesOfRealSubfield Tw) (conjugateDualForm π) (conjugateDualForm π) 0‖ = ‖DDc (base T) (PlacesOfRealSubfield Tw) π π 0‖
  congr 1
  have key : ∀ z, pr (sh (off (PlacesOfRealSubfield Tw) ((base T).dat (conjugateDualForm π))) z) (st (off (PlacesOfRealSubfield Tw) ((base T).dat (conjugateDualForm π)))) =
      pr (sh (off (PlacesOfRealSubfield Tw) ((base T).dat π)) z) (st (off (PlacesOfRealSubfield Tw) ((base T).dat π))) := by
    intro z; rw [hdat]; exact pr_sh_off_st_eq _ _ z
  unfold DDc
  simp only [Places.D]
  refine dite_ex_congr ?_ (fun G : ℂ → ℂ => G 0) 0
  funext G
  simp only [hrk]
  apply propext
  refine and_congr_right' (forall_congr' fun z => imp_congr_right fun _ => ?_)
  have e := congrArg (fun x => z / (z + 1) * cexp x) (key z)
  split_ifs with i1 i2 i2
  · exact ⟨fun h => h.trans e, fun h => h.trans e.symm⟩
  · exact absurd rfl i2
  · exact absurd rfl i1
  · exact absurd rfl i1
end ArtinGaloisProofs.a12_wt
