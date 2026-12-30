import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.FunctionSubalgebraClosure
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA

section Fn
variable {Ω C Λ : Type} [CommRing C] [CommRing Λ] {S : Subalgebra C (Ω → C)}

theorem sum_fn_mem {α : Type} (s : Finset α) {f : α → Ω → C} (h : ∀ a ∈ s, f a ∈ S) : (fun w => ∑ a ∈ s, f a w) ∈ S := by
  simpa only [← Finset.sum_fn] using S.sum_mem h

theorem prod_fn_mem {α : Type} (s : Finset α) {f : α → Ω → C} (h : ∀ a ∈ s, f a ∈ S) : (fun w => ∏ a ∈ s, f a w) ∈ S := by
  simpa only [← Finset.prod_fn] using S.prod_mem h

theorem det_fn_mem {n : Type} [Fintype n] [DecidableEq n] {M : Ω → Matrix n n C} (h : ∀ i j, (fun w => M w i j) ∈ S) :
    (fun w => (M w).det) ∈ S := by
  simp only [Matrix.det_apply']
  exact sum_fn_mem _ fun σ _ => S.mul_mem (S.algebraMap_mem _) (prod_fn_mem _ fun i _ => h _ _)

variable {φ : Ω → Λ →+* C} (hφ : ∀ a, (fun w => φ w a) ∈ S)
include hφ

theorem val_map_mem {G ι : Type} (c : Form G ι Λ) {z : Ω → G → ι → C} (hz : ∀ g i, (z · g i) ∈ S) :
    (fun w => (c.map (φ w)).val (z w)) ∈ S := by
  have e : (fun w => (c.map (φ w)).val (z w)) = fun w => ∑ a ∈ c.support, φ w (c a) * z w a.1 a.2 :=
    funext fun w => (Finsupp.sum_mapRange_index fun _ => zero_mul _).trans rfl
  rw [e]
  exact sum_fn_mem _ fun a _ => S.mul_mem (hφ _) (hz _ _)

theorem app_map_mem {G ι : Type} [Fintype ι] [DecidableEq ι] (Δ : (ι → G) → Λ) (c : ι → G →₀ Λ) :
    (fun w => ArtinSoluble.C.Gal.app (φ w ∘ Δ) fun i => (c i).mapRange (φ w) (φ w).map_zero) ∈ S := by
  have e : (fun w => ArtinSoluble.C.Gal.app (φ w ∘ Δ) fun i => (c i).mapRange (φ w) (φ w).map_zero) =
      fun w => ∑ g ∈ Fintype.piFinset fun i => (c i).support, (∏ i, φ w (c i (g i))) * φ w (Δ g) :=
    funext fun w => ArtinSoluble.C.Gal.app_eq_sum _ _ fun i => Finsupp.support_mapRange
  rw [e]
  exact sum_fn_mem _ fun g _ => S.mul_mem (prod_fn_mem _ fun i _ => hφ _) (hφ _)

end Fn

theorem glue_map {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {ι A A' : Type} [CommRing A] [CommRing A']
    (a : A →+* A') (c : Conds B F ι A) (i : Idx B F ι) : (c.map a).glue i = (c.glue i).mapRange a a.map_zero :=
  Finsupp.mapDomain_mapRange _ _ _ _ a.map_add

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X T : F.Lev} {j : ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p u.K →+* R}
  {Ω C : Type} [CommRing C] {S : Subalgebra C (Ω → C)}

omit [Fact (7 ≤ p)] [B.Over F.G] in
theorem retr_xi_mem {φ : Ω → Iwasawa (𝕆 R) 𝒯.G →+* C} (hφ : ∀ a, (fun w => φ w a) ∈ S) (x : MatRep F.G Unit R) (r : Retr 𝒯 X T)
    (c : Half u × Unit → Form u.K.fixingSubgroup Unit (Iwasawa (𝕆 R) 𝒯.G)) :
    (fun w => r.xi t j x (φ w) fun i => (c i).map (φ w)) ∈ S := by
  set c₀ : Conds B F Unit (Iwasawa (𝕆 R) 𝒯.G) := Function.update ((Companions₂.away t j x).map (algebraMap (𝕆 R) _)) u c with hc₀
  have hu : ∀ w, Function.update ((Companions₂.away t j x).map ((φ w).comp (algebraMap _ _))) u (fun i => (c i).map (φ w)) = c₀.map (φ w) := by
    intro w
    funext v i
    by_cases h : v = u
    · subst h
      simp [hc₀, Conds.map]
    · simp only [hc₀, Conds.map, Function.update_of_ne h]
      ext a
      rfl
  have e : (fun w => r.xi t j x (φ w) fun i => (c i).map (φ w)) = fun w =>
      ArtinSoluble.C.Gal.app (φ w ∘ (inc R _ ∘ Classical.epsilon (IsGal (B := B) (r.rep x) T))) fun i => (c₀.glue i).mapRange (φ w) (φ w).map_zero := by
    funext w
    simp only [Retr.xi, MC.xi, hu w]
    rw [show (c₀.map (φ w)).glue = fun i => (c₀.glue i).mapRange (φ w) (φ w).map_zero from funext (glue_map _ _)]
    rfl
  rw [e]
  exact app_map_mem hφ _ _

end ArtinAllFieldsProofs.FunctionSubalgebraClosure
