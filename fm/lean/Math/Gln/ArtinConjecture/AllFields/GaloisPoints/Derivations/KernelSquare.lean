import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.AlgebraDerivations
import Gln.ArtinConjecture.AllFields.GaloisPoints.Properties
import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
noncomputable section
namespace ArtinAllFields.Gal.GaloisPointDerivations
open ArtinSoluble ArtinSoluble.CA Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {A k : Type} [CommRing A] [Field k] [Algebra A k]
  {P : GPt F n k} {i l : Fin (n + 1)}

def lin {X : Type} [AddCommGroup X] [Module k X] (f : F.G → X) : MonoidAlgebra k F.ε.ker →ₗ[k] X :=
  Finsupp.linearCombination k (fun g : F.ε.ker => f g) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
@[simp] theorem lin_single {X : Type} [AddCommGroup X] [Module k X] (f : F.G → X) (g) (c : k) : lin f (.single g c) = c • f g :=
  Finsupp.linearCombination_single ..

theorem lin_mul (f : F.G → k) (u v : MonoidAlgebra k F.ε.ker) :
    lin f (u * v) = u.coeff.sum fun g c => v.coeff.sum fun g' c' => c * c' * f (g * g') := by
  simp [MonoidAlgebra.mul_def, map_finsuppSum]

theorem lin_sep {α : Type} [Fintype α] (f : F.G → k) (a b : α → F.G → k) (h : ∀ g g', f (g * g') = ∑ j, a j g * b j g')
    (u v : MonoidAlgebra k F.ε.ker) : lin f (u * v) = ∑ j, lin (a j) u * lin (b j) v := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp [add_mul, a, b, Finset.sum_add_distrib]
  | single g c => induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp [mul_add, a, b, Finset.sum_add_distrib]
    | single g' c' => simp [h, Finset.mul_sum, mul_mul_mul_comm c c']

theorem lin_sum {α : Type} [Fintype α] (a : α → k) (f : α → F.G → k) (u : MonoidAlgebra k F.ε.ker) :
    lin (fun g => ∑ s, a s * f s g) u = ∑ s, a s * lin (f s) u := by
  induction u using MonoidAlgebra.induction_linear <;> simp [*, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

def pr (P : GPt F n k) : MonoidAlgebra k F.ε.ker →ₗ[k] Mat n k := lin fun g => (P.x g).y
theorem groupAlgebraMap_apply (u i l) : pr P u i l = lin (fun g => (P.x g).y i l) u := by
  unfold pr; induction u using MonoidAlgebra.induction_linear <;> simp [*]
theorem lin_χ (u i) : lin (P.χ i) u = pr P u i i := (groupAlgebraMap_apply ..).symm
theorem pr_surjective₄ (hs : P.Spans) : Function.Surjective (pr P) :=
  LinearMap.range_eq_top.1 <| top_unique <| hs.ge.trans <| Submodule.span_le.2 <| by
    rintro _ ⟨g, hg, rfl⟩; exact ⟨.single ⟨g, hg⟩ 1, by simp [pr]⟩
theorem exists_χ_ne (hs : P.Spans) (ne : i ≠ l) : ∃ g, F.ε g = 1 ∧ P.χ i g ≠ P.χ l g := by
  by_contra! h
  have : entryLinearMap k k i i = entryLinearMap k k l l := LinearMap.ext_on hs (by rintro _ ⟨g, hg, rfl⟩; exact h g hg)
  simpa [ne] using congr($this (single i i 1))

def own (P : GPt F n k) (i l : Fin (n + 1)) : Submodule k (F.G → k) :=
  .span k {h | (h = fun g => P.ratio i l g - 1) ∨ (i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) ∧ h = P.entry i l}
def Coc (P : GPt F n k) (i l : Fin (n + 1)) (β : F.G → k) : Prop := ∀ g h, β (g * h) = β g + P.ratio i l g * β h
def ent (P : GPt F n k) (l : Fin (n + 1)) (β : F.G → k) (g : F.G) : k := β g * P.χ l g
def th (P : GPt F n k) (i l : Fin (n + 1)) (β γ e : F.G → k) (g : F.G) : k := (P.χ i g - P.χ l g) * e g + P.χ i g * γ g * β g

variable (hP : IsFlagged S A P)
include hP
theorem χ_one (i) : P.χ i 1 = 1 := by simp [GPt.χ, hP.one]
theorem χ_unr {g} (hg : g ∈ inertiaOff F.G S.set) (i) : P.χ i g = 1 := by simp [GPt.χ, hP.unr g hg]
variable (ht : P.t = 0)
include ht
theorem χ_mul (i g h) : P.χ i (g * h) = P.χ i g * P.χ i h := by simp [GPt.χ, hP.mul, ht, triangularAlgebraMul_zero_apply_self]
theorem χ_mul_inv (i g) : P.χ i g * P.χ i g⁻¹ = 1 := by rw [← χ_mul hP ht, mul_inv_cancel, χ_one hP]
theorem χ_ne (i g) : P.χ i g ≠ 0 := left_ne_zero_of_mul_eq_one (χ_mul_inv hP ht i g)
theorem χ_inv (i g) : P.χ i g⁻¹ = (P.χ i g)⁻¹ := eq_inv_of_mul_eq_one_right (χ_mul_inv hP ht i g)

theorem groupAlgebraMap_mul (u v) : pr P (u * v) = triangularAlgebraMul 0 (pr P u) (pr P v) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp [add_mul, a, b, add_orderMul]
  | single g c => induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp [mul_add, a, b, orderMul_add]
    | single g' c' => simp [pr, hP.mul, ht, smul_orderMul, orderMul_smul, smul_smul, mul_comm]

variable {β γ e : F.G → k}
theorem Coc.inv (hγ : Coc P l i γ) (g) : γ g⁻¹ = -(P.χ i g / P.χ l g * γ g) := by
  have h1 := hγ 1 1
  have h2 := hγ g⁻¹ g
  simp only [GPt.ratio, χ_inv hP ht, χ_one hP, inv_inv, inv_mul_cancel, mul_one] at h1 h2
  linear_combination -h1 - h2

theorem Coc.der (hβ : Coc P i l β) : DerAt (pr P) i l (lin (ent P l β)) := fun u v => by
  simpa [lin_χ] using lin_sep (ent P l β) ![P.χ i, ent P l β] ![ent P l β, P.χ l] (fun g h => by
    have := χ_ne hP ht l g
    simp [ent, hβ g h, χ_mul hP ht, GPt.ratio, χ_inv hP ht]; field) u v

theorem Coc.mem_own_of_vanishing_on_ker (hβ : Coc P i l β) (hs : P.Spans) (ne : i ≠ l) (h : ∀ u, pr P u = 0 → lin (ent P l β) u = 0) : β ∈ own P i l := by
  obtain ⟨a, c, hc, H⟩ := (hβ.der hP ht).own (groupAlgebraMap_mul hP ht) (pr_surjective₄ hs) ne h
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = a • (fun g => P.ratio i l g - 1) + c • P.entry i l := ⟨_, rfl⟩
  have C : Coc P i l δ := fun g h => by
    have := χ_ne hP ht l g
    have := χ_ne hP ht l h
    simp only [hδ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, GPt.ratio, GPt.entry, χ_inv hP ht, χ_mul hP ht]
    rcases hc with rfl | hc
    · field
    · rw [hP.mul, groupMul_y_eq_algebraMul, ht, triangularAlgebraMul_zero_of_adjacent _ _ hc, ← GPt.χ, ← GPt.χ]; field
  have Z (g) (hg : F.ε g = 1) : β g = δ g := by
    have : β g * P.χ l g = a * (P.χ i g - P.χ l g) + c * (P.x g).y i l := by simpa [pr, ent, GPt.χ] using H (.single ⟨g, hg⟩ 1)
    simp only [hδ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, GPt.ratio, GPt.entry]
    linear_combination P.χ l g⁻¹ * this - (β g + a) * χ_mul_inv hP ht l g
  obtain ⟨x, ε, hx⟩ := exists_χ_ne hs ne
  have r : P.ratio i l x - 1 ≠ 0 := by rwa [Ne, sub_eq_zero, GPt.ratio, χ_inv hP ht, mul_inv_eq_one₀ (χ_ne hP ht _ _)]
  have : β = δ := funext fun g => mul_left_cancel₀ r <| by
    have h1 := hβ g (g⁻¹ * (x * g))
    have h2 := C g (g⁻¹ * (x * g))
    rw [mul_inv_cancel_left] at h1 h2
    linear_combination h1 - h2 - hβ x g + C x g - Z x ε + P.ratio i l g * Z (g⁻¹ * (x * g)) (by simp [ε])
  rw [this, hδ]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))) ?_
  rcases hc with rfl | hc
  · simp
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨hc, rfl⟩))

theorem th_mul (hβ : Coc P i l β) (hγ : Coc P l i γ) (he : ∀ g h, e (g * h) = e g + e h + γ g⁻¹ * β h) :
    ∃ a c : F.G → k, ∀ g h, th P i l β γ e (g * h) = ent P i γ g * ent P l β h + ent P l β g * ent P i γ h +
      P.χ i g * a h + a g * P.χ i h + P.χ l g * c h + c g * P.χ l h := by
  refine ⟨fun g => P.χ i g * (e g + γ g * β g), fun g => -P.χ l g * e g, fun g h => ?_⟩
  have := χ_ne hP ht l g
  have := χ_ne hP ht i g
  simp only [th, ent, hβ g h, hγ g h, he, hγ.inv hP ht, GPt.ratio, χ_inv hP ht, χ_mul hP ht]
  field

theorem th_indep (hs : P.Spans) {r : Type} [Fintype r] {i l : r → Fin (n + 1)} {side : Bool} (hside : ∀ s, Out side (i s) (l s))
    {β γ e : r → F.G → k} (hβ : ∀ s, Coc P (i s) (l s) (β s)) (hγ : ∀ s, Coc P (l s) (i s) (γ s))
    (he : ∀ s g h, e s (g * h) = e s g + e s h + γ s g⁻¹ * β s h)
    (βi : ∀ (s : r) (a : r → k), (fun g => ∑ s' with i s' = i s ∧ l s' = l s, a s' * β s' g) ∈ own P (i s) (l s) → a s = 0)
    (γi : ∀ s, γ s ∉ own P (l s) (i s)) (a : r → k)
    (H : ∀ u u' : F.ε.ker →₀ k, (u.sum fun g c => c • (P.x g).y) = 0 → (u'.sum fun g c => c • (P.x g).y) = 0 →
      (u.sum fun g c => u'.sum fun g' c' => c * c' * ∑ s, a s * th P (i s) (l s) (β s) (γ s) (e s) (g * g')) = 0) : a = 0 := by
  ext s
  have opp (s') : ¬ (i s' = l s ∧ l s' = i s) := by
    have h1 := hside s; have h2 := hside s'
    cases side <;> simp [Out] at h1 h2 <;> omega
  have ne : i s ≠ l s := fun h => opp s ⟨h, h.symm⟩
  by_contra ha
  refine γi s ((hγ s).mem_own_of_vanishing_on_ker hP ht hs ne.symm fun u hu => (mul_eq_zero.1 ?_).resolve_left ha)
  refine βi s (fun s => a s * lin (ent P (i s) (γ s)) u) (Coc.mem_own_of_vanishing_on_ker hP ht (fun g h => ?_) hs ne fun v hv => ?_)
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s' m => ?_
    obtain ⟨-, x, y⟩ := Finset.mem_filter.1 m
    rw [hβ s', x, y]; ring
  obtain ⟨w, hw, W⟩ := isolate (groupAlgebraMap_mul hP ht) (pr_surjective₄ hs) hu (l s) (i s)
  refine .trans ?_ ((lin_mul (fun g => ∑ s, a s * th P (i s) (l s) (β s) (γ s) (e s) g) w v).trans (H w.coeff v.coeff hw hv))
  trans lin (fun g => ∑ s', a s' * lin (ent P (i s') (γ s')) w * ent P (l s') (β s') g) v
  · refine congrArg (lin · v) (funext fun g => ?_)
    rw [ent, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp only [W _ _ _ ((hγ s').der hP ht), and_comm (a := l s' = l s)]
    split_ifs with h
    · rw [ent, h.2]; ring
    · simp
  rw [lin_sum, lin_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  obtain ⟨x, y, h⟩ := th_mul hP ht (hβ s') (hγ s') (he s')
  rw [lin_sep _ ![ent P (i s') (γ s'), ent P (l s') (β s'), P.χ (i s'), x, P.χ (l s'), y]
    ![ent P (l s') (β s'), ent P (i s') (γ s'), x, P.χ (i s'), y, P.χ (l s')] fun g g' => by simp [Fin.sum_univ_six, h]]
  simp [Fin.sum_univ_six, lin_χ, hw, hv, W _ _ _ ((hβ s').der hP ht), opp s', mul_assoc]

end ArtinAllFields.Gal.GaloisPointDerivations
