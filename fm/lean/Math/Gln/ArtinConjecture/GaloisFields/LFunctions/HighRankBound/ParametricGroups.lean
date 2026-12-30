import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.Integrand
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base}

structure ParametricGroup (B : Base) (Z : Type) where
  m : ℕ
  α : Z → ℂ
  π : Fin m → B.Form
  s : Z → Fin m → ℂ

namespace ParametricGroup
variable {Z Z' : Type}
def ev (G : ParametricGroup B Z) (z : Z) : Grp B := (G.α z, List.ofFn fun a => (G.π a, G.s z a))
def comp (G : ParametricGroup B Z) (f : Z' → Z) : ParametricGroup B Z' := ⟨G.m, G.α ∘ f, G.π, G.s ∘ f⟩
lemma ev_comp (G : ParametricGroup B Z) (f : Z' → Z) (z : Z') : (G.comp f).ev z = G.ev (f z) := rfl
end ParametricGroup

structure IsClosedUnderEntireCalculus {Z : Type} (Gd : (Z → ℂ) → Prop) : Prop where
  const : ∀ a : ℂ, Gd fun _ => a
  add : ∀ f g, Gd f → Gd g → Gd fun z => f z + g z
  mul : ∀ f g, Gd f → Gd g → Gd fun z => f z * g z
  ent : ∀ F : ℂ → ℂ, Differentiable ℂ F → ∀ f, Gd f → Gd fun z => F (f z)

namespace IsClosedUnderEntireCalculus
variable {Z : Type} {Gd : (Z → ℂ) → Prop} (h : IsClosedUnderEntireCalculus Gd)
include h

lemma list_prod {ι : Type*} (l : List ι) (f : ι → Z → ℂ) (hf : ∀ j ∈ l, Gd (f j)) :
    Gd fun z => (l.map fun j => f j z).prod := by
  induction l with
  | nil => simpa using h.const 1
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact h.mul _ _ (hf j (List.mem_cons_self ..)) (ih fun j' hj' => hf j' (List.mem_cons_of_mem _ hj'))

lemma list_sum {ι : Type*} (l : List ι) (f : ι → Z → ℂ) (hf : ∀ j ∈ l, Gd (f j)) :
    Gd fun z => (l.map fun j => f j z).sum := by
  induction l with
  | nil => simpa using h.const 0
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact h.add _ _ (hf j (List.mem_cons_self ..)) (ih fun j' hj' => hf j' (List.mem_cons_of_mem _ hj'))

lemma fin_sum {ι : Type*} (s : Finset ι) (f : ι → Z → ℂ) (hf : ∀ j, Gd (f j)) :
    Gd fun z => ∑ j ∈ s, f j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.const 0
  | insert j s hj ih => simp only [Finset.sum_insert hj]; exact h.add _ _ (hf j) ih

lemma fin_prod {n : ℕ} (f : Fin n → Z → ℂ) (hf : ∀ j, Gd (f j)) : Gd fun z => ∏ j, f j z := by
  have := h.list_prod (List.ofFn id) (fun j => f j) fun j _ => hf j
  simpa [List.map_ofFn, List.prod_ofFn] using this

lemma neg (f : Z → ℂ) (hf : Gd f) : Gd fun z => -f z :=
  h.ent (fun w => -w) (by fun_prop) f hf

lemma cpow (q : ℕ) (hq : q ≠ 0) (f : Z → ℂ) (hf : Gd f) : Gd fun z => ((q : ℂ)) ^ (f z) :=
  h.ent (fun w => (q : ℂ) ^ w)
    (fun w => (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hq)))) f hf

end IsClosedUnderEntireCalculus

variable {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

lemma lsum_apply (l : List (B.P → ℂ)) (q : B.P) : l.sum q = (l.map fun f => f q).sum := by
  induction l with
  | nil => simp
  | cons f l ih => simp [ih]

lemma cast_nm_ne_zero_of_ax (hB : B.toPlaces.HasBoundedNormMultiplicity) (q : B.P) : (nm q : ℂ) ≠ 0 := by
  have := ArtinGaloisProofs.IdlePieceBound.cast_nm_pos_of_ax hB q
  exact_mod_cast this.ne'

section good
variable {Z : Type} {Gd : (Z → ℂ) → Prop} (hC : IsClosedUnderEntireCalculus Gd) (hB : B.toPlaces.HasBoundedNormMultiplicity)
include hC hB

lemma good_chg (π : B.Form) (f : Z → ℂ) (hf : Gd f) (q : B.P) : Gd fun z => W.chg (π, f z) q := by
  have e : (fun z => W.chg (π, f z) q) = fun z =>
      W.dat (B.star π) q * (nm q : ℂ) ^ (f z) + (-W.dat π q) * (nm q : ℂ) ^ (-f z) := by
    funext z; simp [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, sh]; ring
  rw [e]
  have hq : nm q ≠ 0 := by exact_mod_cast cast_nm_ne_zero_of_ax hB q
  exact hC.add _ _ (hC.mul _ _ (hC.const _) (hC.cpow _ hq _ hf))
    (hC.mul _ _ (hC.const _) (hC.cpow _ hq _ (hC.neg _ hf)))

lemma good_J {m : ℕ} (π : Fin m → B.Form) (s : Z → Fin m → ℂ) (hs : ∀ a, Gd fun z => s z a) (q : B.P) :
    Gd fun z => W.J (List.ofFn fun a => (π a, s z a)) q := by
  have e : (fun z => W.J (List.ofFn fun a => (π a, s z a)) q) = fun z => ∑ a, W.chg (π a, s z a) q := by
    funext z; simp [TowerWithFamilies.J, lsum_apply, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [e]
  exact hC.fin_sum _ _ fun a => good_chg hC hB (π a) _ (hs a) q

lemma good_shift_J_ev (G : ParametricGroup B Z) (hα : Gd G.α) (hs : ∀ a, Gd fun z => G.s z a) (q : B.P) :
    Gd fun z => sh (W.J (G.ev z).2) (G.ev z).1 q := by
  have hq : nm q ≠ 0 := by exact_mod_cast cast_nm_ne_zero_of_ax hB q
  simp only [sh, ParametricGroup.ev]
  exact hC.mul _ _ (good_J hC hB G.π G.s hs q) (hC.cpow _ hq _ (hC.neg _ hα))

lemma good_TotalGroupData (L : List (ParametricGroup B Z)) (hL : ∀ G ∈ L, Gd G.α ∧ ∀ a, Gd fun z => G.s z a) (q : B.P) :
    Gd fun z => TotalGroupData W (L.map (·.ev z)) q := by
  have e : (fun z => TotalGroupData W (L.map (·.ev z)) q) =
      fun z => (L.map fun G => sh (W.J (G.ev z).2) (G.ev z).1 q).sum := by
    funext z; simp [TotalGroupData, lsum_apply, List.map_map, Function.comp_def]
  rw [e]
  exact hC.list_sum L _ fun G hG => good_shift_J_ev hC hB G (hL G hG).1 (hL G hG).2 q

lemma good_pairing_shift_left {F : Finset B.P} {a : B.P → ℂ} (ha : ∀ p ∉ F, a p = 0) (b : Z → B.P → ℂ)
    (hb : ∀ q, Gd fun z => b z q) (u : Z → ℂ) (hu : Gd u) : Gd fun z => pr (sh a (u z)) (b z) := by
  have ha' : ∀ z, ∀ p ∉ F, sh a (u z) p = 0 := fun z p hp => by simp [sh, ha p hp]
  have e : (fun z => pr (sh a (u z)) (b z)) = fun z => ∑ p ∈ F, a p * (nm p : ℂ) ^ (-u z) * b z (bar p) := by
    funext z; rw [prF (ha' z)]; rfl
  rw [e]
  refine hC.fin_sum _ _ fun p => hC.mul _ _ (hC.mul _ _ (hC.const _) ?_) (hb _)
  exact hC.cpow _ (by exact_mod_cast cast_nm_ne_zero_of_ax hB p) _ (hC.neg _ hu)

end good

end ArtinGaloisProofs.A6High
