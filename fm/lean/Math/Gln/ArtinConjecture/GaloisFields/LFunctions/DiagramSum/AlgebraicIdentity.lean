import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramSum.FiniteSumsIntegrals
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Expansion
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ExpansionCollapse
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {m r n : ℕ}

def IncreasingIndexPairs (m : ℕ) : Finset (Fin m × Fin m) := Finset.univ.filter fun e => e.1 < e.2

def LongLegCarriers (s : Finset (Fin r)) (g : Fin m → Option (Fin r)) : Finset (Fin r → Fin m) :=
  Fintype.piFinset fun l => if l ∈ s then Finset.univ.filter (fun a => g a = some l) else Finset.univ

theorem prod_lt_eq (f : Fin m → Fin m → ℂ) :
    (∏ a, ∏ b, if a < b then f a b else 1) = ∏ p ∈ IncreasingIndexPairs m, f p.1 p.2 := by
  rw [IncreasingIndexPairs, Finset.prod_filter, Fintype.prod_prod_type]

theorem sum_subsets {J : Type} [DecidableEq J] (P : Finset J) (X Y : J → ℂ) :
    ∑ t ∈ P.powerset, ∏ p ∈ P, (if p ∈ t then X p else Y p) = ∏ p ∈ P, (X p + Y p) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_powerset.1 ht
  rw [Finset.prod_ite]
  congr 1
  · congr 1; ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨ht' h, h⟩⟩
  · congr 1; ext p; simp [Finset.mem_sdiff]

theorem sh_zero (a : B.P → ℂ) : sh a 0 = a := by
  funext p; simp [sh]

theorem sum_sum_sum_sum_mul {A B' C D' : Type} (SA : Finset A) (SB : Finset B') (SC : Finset C) (SD : Finset D')
    (f : A → ℂ) (g : B' → ℂ) (h : C → ℂ) (k : D' → ℂ) (R : ℂ) :
    ∑ x ∈ SA, ∑ y ∈ SB, ∑ z ∈ SC, ∑ u ∈ SD, f x * (g y * (h z * (k u * R))) =
      (∑ x ∈ SA, f x) * ((∑ y ∈ SB, g y) * ((∑ z ∈ SC, h z) * ((∑ u ∈ SD, k u) * R))) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]; simp only [Finset.mul_sum]

theorem sum_tint_eq_Psi (e₁ : ℝ) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ)
    (s : Finset (Fin r)) (g : Fin m → Option (Fin r)) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) :
    ∑ cL ∈ LongLegCarriers s g, ∑ cM : Fin n → Fin m, ∑ Ed ∈ (IncreasingIndexPairs m).powerset, ∑ Se : Finset (Fin m),
      diagramIntegrand W c i e₁ a₀ med lg (⟨s, g, cL, cM, Ed, Se⟩ : Dg m r n) ξ α = ExpansionCollapseAssembly.Psi W c i a₀ med lg s g ξ α := by
  set Xp : Fin m × Fin m → ℂ := fun p => pfG W (if g p.1 = g p.2 then 0 else α p.1 + α p.2) (ξ p.1) (ξ p.2) -
    regularPairFactor W (W.T i ^ e₁) (if g p.1 = g p.2 then 0 else α p.1 + α p.2) (ξ p.1) (ξ p.2)
  set Yp : Fin m × Fin m → ℂ := fun p => regularPairFactor W (W.T i ^ e₁) (if g p.1 = g p.2 then 0 else α p.1 + α p.2) (ξ p.1) (ξ p.2)
  set Xs : Fin m → ℂ := fun a => src W a₀ (α a) (ξ a) - srcReg W (W.T i ^ e₁) a₀ (α a) (ξ a)
  set Ys : Fin m → ℂ := fun a => srcReg W (W.T i ^ e₁) a₀ (α a) (ξ a)
  set fl : Fin r → Fin m → ℂ := fun l a => pr (lg l) (sh (chG W (ξ a)) (if l ∈ s then 0 else α a))
  set fm : Fin n → Fin m → ℂ := fun k a => pr (med k) (sh (chG W (ξ a)) (α a))
  set R : ℂ := (∏ a, wt W c i (ξ a)) * W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (ξ a)) (α a)) *
    ∫ o, ∏ a, W.Γs i (α a) (kindPointMembers (ξ a)) o ∂W.μΩ i
  have ht : ∀ cL cM Ed Se, diagramIntegrand W c i e₁ a₀ med lg (⟨s, g, cL, cM, Ed, Se⟩ : Dg m r n) ξ α =
      (∏ l, fl l (cL l)) * ((∏ k, fm k (cM k)) * ((∏ p ∈ IncreasingIndexPairs m, if p ∈ Ed then Xp p else Yp p) *
        ((∏ a ∈ Finset.univ, if a ∈ Se then Xs a else Ys a) * R))) := by
    intro cL cM Ed Se
    have hp : (∏ a, ∏ b, if a < b then
        (if (a, b) ∈ Ed then Xp (a, b) else Yp (a, b)) else 1) =
        ∏ p ∈ IncreasingIndexPairs m, if p ∈ Ed then Xp p else Yp p := prod_lt_eq (fun a b => if (a, b) ∈ Ed then Xp (a, b) else Yp (a, b))
    simp only [diagramIntegrand]
    rw [← hp]
    ring
  simp only [ht]
  rw [sum_sum_sum_sum_mul]
  rw [sum_subsets, ← Finset.powerset_univ, sum_subsets]
  rw [LongLegCarriers, ← Finset.prod_univ_sum, ← Fintype.prod_sum]
  have e1 : ∏ p ∈ IncreasingIndexPairs m, (Xp p + Yp p) = ∏ a, ∏ b, if a < b then
      pfG W (if g a = g b then 0 else α a + α b) (ξ a) (ξ b) else 1 := by
    rw [prod_lt_eq]; simp [Xp, Yp]
  have e2 : ∏ a, (Xs a + Ys a) = ∏ a, src W a₀ (α a) (ξ a) := by simp [Xs, Ys]
  have e3 : ∀ l, ∑ a ∈ (if l ∈ s then Finset.univ.filter (fun a => g a = some l) else Finset.univ), fl l a =
      ∑ a, if l ∈ s then (if g a = some l then pr (lg l) (chG W (ξ a)) else 0)
        else pr (lg l) (sh (chG W (ξ a)) (α a)) := by
    intro l
    by_cases hl : l ∈ s
    · simp only [hl, if_true, Finset.sum_filter, fl, sh_zero]
    · simp only [hl, if_false, fl]
  rw [e1, e2]
  simp only [e3]
  unfold ExpansionCollapseAssembly.Psi
  simp only [R, fm]
  ring

end ArtinGaloisProofs.ExpansionCollapse
