import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.LocalDuality
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Residue
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.Disc
variable {p : ℕ} [Fact p.Prime] {ι κ X Y : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R : Subring ℂ_[p]} {D : Disc p ι X} {g g' : X → ℂ_[p]} {P f : ι → X → ℂ_[p]} {α β : M p ι}

theorem IsSys.exists_rem [IsRingOfIntegersOfClosed R] (h : D.IsSys P) (hP : ∀ i, P i ∈ D.holIn R) (hg : g ∈ D.hol)
    (hR : ∀ a, ∃ n : ℕ, p ^ n * D.coeff g a ∈ R) :
    ∃ (n : ℕ), ∃ r ∈ D.holIn R, (p : ℂ_[p]) ^ n • g - r ∈ D.ideal P := Div.exists_rem h hP hg hR
theorem IsSys.mem_span_int (h : D.IsSys P) (hg : g ∈ D.int) (h' : g ∈ D.ideal P) :
    g ∈ Submodule.span D.int (Set.range P) := Div.mem_span_int h hg h'
theorem IsSys.exists_rem_int (h : D.IsSys P) :
    ∃ ρ < 1, ∃ ε > 0, ∀ g ∈ D.hol, (∀ x, D.rad x ≤ ρ → ‖g x‖ ≤ ε) → ∃ r ∈ D.int, g - r ∈ D.ideal P := Div.exists_rem_int h
theorem IsSys.norm_le_iff (h : D.IsSys P) (hg : g ∈ D.hol) (c : ℂ_[p]) :
    ‖D.mul g (D.inv P)‖ ≤ ‖c‖ ↔ ∃ r ∈ D.int, g - c • r ∈ D.ideal P := Div.isometry h hg c

theorem IsSys.isFin (h : D.IsSys P) : D.IsFin (D.inv P) := ⟨P, h, h.mul_inv⟩
theorem IsFin.add (h : D.IsFin α) (h' : D.IsFin β) : D.IsFin (α + β) := Div.fin_add h h'
theorem IsFin.mul (h : D.IsFin α) (hg : g ∈ D.hol) : D.IsFin (D.mul g α) := Div.fin_mul h hg
theorem IsFin.mul_add (h : D.IsFin α) (h' : D.IsFin β) (hg : g ∈ D.hol) : D.mul g (α + β) = D.mul g α + D.mul g β := 
  (Div.dec h).mul_add (Div.dec h') hg
theorem IsFin.add_mul (h : D.IsFin α) (hg : g ∈ D.hol) (hg' : g' ∈ D.hol) : D.mul (g + g') α = D.mul g α + D.mul g' α := 
  (Div.dec h).add_mul hg hg'
theorem IsFin.mul_mul (h : D.IsFin α) (hg : g ∈ D.hol) (hg' : g' ∈ D.hol) : D.mul (g * g') α = D.mul g (D.mul g' α) := 
  (Div.dec h).mul_mul hg hg'
theorem IsFin.norm_mul_le (h : D.IsFin α) :
    ∃ ρ < 1, ∃ B, ∀ g ∈ D.hol, ∀ ε, (∀ x, D.rad x ≤ ρ → ‖g x‖ ≤ ε) → ‖D.mul g α‖ ≤ B * ε := (Div.dec h).norm_mul_le
theorem IsFin.pull {E : Disc p ι Y} {φ : Y → X} (h : D.IsFin α) (hφ : E.IsAdic D φ) : E.IsFin (E.pull D φ α) := Div.fin_pull h hφ
theorem IsFin.pull_mul {E : Disc p ι Y} {φ : Y → X} (h : D.IsFin α) (hφ : E.IsAdic D φ) (hg : g ∈ D.hol) :
    E.pull D φ (D.mul g α) = E.mul (g ∘ φ) (E.pull D φ α) := Div.pull_mul h hφ hg

theorem IsSys.isRes (h : D.IsSys P) (hg : g ∈ D.hol) : D.IsRes P g (D.mul g (D.inv P)) := Div.res_sys h hg
theorem IsRes.unique (h : D.IsRes f g α) (h' : D.IsRes f g β) : α = β := Div.res_uniq h h'
theorem IsRes.isFin (h : D.IsRes f g α) : D.IsFin α := Div.res_fin h
theorem IsRes.congr (h : D.IsRes f g α) (e : g' - g ∈ D.ideal f) : D.IsRes f g' α := Div.res_congr h e
theorem IsRes.add (h : D.IsRes f g α) (h' : D.IsRes f g' β) (hγ : ∃ γ, D.IsRes f (g + g') γ) :
    D.IsRes f (g + g') (α + β) := Div.res_add h h' hγ
theorem IsRes.mul (h : D.IsRes f g α) (hg' : g' ∈ D.hol) : D.IsRes f (g' * g) (D.mul g' α) := Div.res_mul h hg'
theorem IsRes.eq_of_det {A : Matrix ι ι (X → ℂ_[p])} (hA : ∀ i j, A i j ∈ D.hol) (h : D.IsRes f g α)
    (h' : D.IsRes (A.mulVec f) (A.det * g) β) (hγ : ∃ γ, D.IsRes (A.mulVec f) g γ) : α = β := Div.res_det hA h h' hγ
theorem IsRes.pull {E : Disc p ι Y} {φ : Y → X} (h : D.IsRes f g α) (hφ : E.IsAdic D φ) :
    E.IsRes (f · ∘ φ) (g ∘ φ) (E.pull D φ α) := Div.res_pull h hφ
theorem IsRes.prod {E : Disc p κ Y} {f' : κ → Y → ℂ_[p]} {g' : Y → ℂ_[p]} {β : M p κ} (h : D.IsRes f g α)
    (h' : E.IsRes f' g' β) :
    (D.prod E).IsRes (Sum.elim (f · ∘ Prod.fst) (f' · ∘ Prod.snd)) (fun x => g x.1 * g' x.2) (α.tmul β) := Div.res_prod h h'

end ArtinSoluble.C.Rec.Disc
