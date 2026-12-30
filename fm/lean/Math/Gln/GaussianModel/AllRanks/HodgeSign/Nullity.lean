import Gln.GaussianModel.AllRanks.HodgeSign.Defs

noncomputable section
namespace Grand.Sign
open Chow (of)
open Set Filter
variable {U V : Type} [AddCommGroup U] [AddCommGroup V] {Z Z' W : Set (Val U)} {D D' : Val U → ℝ} {ζ Θ : Chow U} {ι : Type*}

@[fun_prop] theorem isPolytope_poles (u : U) : IsPolytope (poles u) := by unfold poles; fun_prop

@[fun_prop] theorem isToric_poles (u : U) : IsToric (poles u) := (isPolytope_poles u).toric

theorem poles_nonneg (u : U) : 0 ≤ poles u := fun _ => le_max_right ..

@[simp] theorem fibre_neg (u : U) : fibre (-u) = fibre u := by
  rw [fibre, fibre, ← Chow.of_sub_unit (isToric_poles u) u]
  congr 1
  ext G
  simp [poles, ← max_sub_sub_right, max_comm]

@[simp] theorem map_fibre (f : U →+ V) (u : U) : Chow.map f (fibre u) = fibre (f u) := Chow.map_of f (isToric_poles u)

theorem IsEffective.comp (h : IsEffective D) (f : U →+ V) : IsEffective fun G : Val V => D (G.comp f) := ⟨h.toric.comp f, fun _ => h.nonneg _⟩

theorem IsEffective.add (a : IsEffective D) (b : IsEffective D') : IsEffective (D + D') := ⟨a.toric.add b.toric, add_nonneg a.nonneg b.nonneg⟩

theorem IsEffective.inf (a : IsEffective D) (b : IsEffective D') : IsEffective (D ⊓ D') := ⟨a.toric.inf b.toric, le_inf a.nonneg b.nonneg⟩

theorem IsEffective.posPart (a : IsToric D) : IsEffective D⁺ := ⟨a.posPart, posPart_nonneg D⟩

theorem isEffective_poles (u : U) : IsEffective (poles u) := ⟨isToric_poles u, poles_nonneg u⟩

def IsBasic (Z : Set (Val U)) : Prop := Z = univ ∨ ∃ D, IsEffective D ∧ Z = {G | 0 < D G}

namespace IsBasic

protected theorem univ : IsBasic (univ : Set (Val U)) := .inl rfl

theorem lt (a : IsToric D) (b : IsToric D') : IsBasic {G | D G < D' G} := .inr ⟨_, .posPart (b.sub a), by simp⟩

theorem ne (a : IsToric D) (b : IsToric D') : IsBasic {G | D G ≠ D' G} := .inr ⟨_, ⟨(a.sub b).abs, abs_nonneg _⟩, by simp [sub_eq_zero]⟩

theorem inter (a : IsBasic Z) (b : IsBasic Z') : IsBasic (Z ∩ Z') := by
  obtain rfl | ⟨D, x, rfl⟩ := id a
  · simpa
  obtain rfl | ⟨D', y, rfl⟩ := b
  · simpa
  exact .inr ⟨_, x.inf y, by ext; simp⟩

theorem all {Z : ι → Set (Val U)} (s : Finset ι) (h : ∀ i, IsBasic (Z i)) : IsBasic {G | ∀ i ∈ s, G ∈ Z i} := by
  induction s using Finset.cons_induction with
  | empty => exact .inl (by simp)
  | cons i s _ ih => convert (h i).inter ih; ext; simp

theorem preimage (a : IsBasic Z) (f : U →+ V) : IsBasic {G : Val V | G.comp f ∈ Z} := by
  obtain rfl | ⟨D, x, rfl⟩ := a
  exacts [.univ, .inr ⟨_, x.comp f, rfl⟩]

end IsBasic

variable (U) in
def parameters : Submonoid (Chow U) := .closure (range fibre)

theorem fibre_mem (u : U) : fibre u ∈ parameters U := Submonoid.subset_closure ⟨u, rfl⟩

theorem map_mem_parameters (f : U →+ V) (m : Θ ∈ parameters U) : Chow.map f Θ ∈ parameters V :=
  Submonoid.closure_le (S := (parameters V).comap (Chow.map f)).2 (by simp [range_subset_iff, fibre_mem]) m

variable (U) in
structure Nullity where
  null : Set (Val U) → Ideal (Chow U)
  zero : Submodule ℝ (Chow U)
  mem_zero {ζ : Chow U} : ζ ∈ null univ → ζ ∈ zero
  empty : 1 ∈ null ∅
  union {ζ : Chow U} {Z Z' W : Set (Val U)} : ζ ∈ null Z → ζ ∈ null Z' → W ⊆ Z ∪ Z' → ζ ∈ null W
  mul {ζ : Chow U} {Z : Set (Val U)} {D : Val U → ℝ} : IsBasic Z → ζ ∈ null (Z ∩ {G | D G ≠ 0}) → of D * ζ ∈ null Z
  lefschetz {Θ φ q : Chow U} {ϖ : U} {D D' : Val U → ℝ} : Θ ∈ parameters U → IsEffective D → IsEffective D' → D + D' = poles ϖ →
    Θ * (fibre ϖ * φ) ∈ null univ → Θ * q ∈ null {G | 0 < D G ∧ 0 < D' G} → Θ * (of D * q * φ) ∈ zero

namespace Nullity
variable (N : Nullity U)

theorem mono (h : ζ ∈ N.null Z) (s : W ⊆ Z) : ζ ∈ N.null W := N.union h h (by simpa)

def places : Filter (Val U) := comk (fun Z => 1 ∈ N.null Z) N.empty (fun _ h _ => N.mono h) fun _ a _ b => N.union a b le_rfl

theorem eventually_iff {p : Val U → Prop} : (∀ᶠ G in N.places, p G) ↔ 1 ∈ N.null {G | ¬p G} := .rfl

theorem subset (h : ζ ∈ N.null Z) (s : ∀ᶠ G in N.places, G ∈ W → G ∈ Z) : ζ ∈ N.null W :=
  N.union h (Ideal.mem_of_dvd _ (one_dvd ζ) (N.eventually_iff.1 s)) fun G m => by simp [m, em]

theorem congr (b : IsBasic Z) (x : IsToric D) (y : IsToric D') (h : ζ ∈ N.null W) (e : ∀ᶠ G in N.places, G ∈ Z → G ∉ W → D G = D' G) :
    of D * ζ - of D' * ζ ∈ N.null Z := by
  rw [← sub_mul, ← Chow.of_sub x y]
  exact N.mul b (N.subset h (e.mono fun G e m => by_contra fun n => m.2 (sub_eq_zero.2 (e m.1 n))))

theorem mem_empty (ζ) : ζ ∈ N.null ∅ := Ideal.mem_of_dvd _ (one_dvd ζ) N.empty

def IsLine (y g : U) : Prop := ∀ᶠ G : Val U in N.places, G g ≤ max 0 (G y) ∧ G y ≤ max 0 (G g) ∧ 0 ≤ max (G y) (G g)

def limit (l : Filter ι) {V : ι → Type} [∀ i, AddCommGroup (V i)] (N : ∀ i, Nullity (V i)) (π : ∀ i, U →+ V i) : Nullity U where
  null Z :=
    { carrier := {ζ | ∀ᶠ i in l, Chow.map (π i) ζ ∈ (N i).null {G | G.comp (π i) ∈ Z}}
      zero_mem' := by simp
      add_mem' a b := (a.and b).mono fun _ h => by simpa only [map_add] using add_mem h.1 h.2
      smul_mem' c _ a := a.mono fun _ h => by simpa only [smul_eq_mul, map_mul] using Ideal.mul_mem_left _ _ h }
  zero :=
    { carrier := {ζ | ∀ᶠ i in l, Chow.map (π i) ζ ∈ (N i).zero}
      zero_mem' := by simp
      add_mem' a b := (a.and b).mono fun _ h => by simpa only [map_add] using add_mem h.1 h.2
      smul_mem' c _ a := a.mono fun _ h => by simpa only [map_smul] using Submodule.smul_mem _ c h }
  mem_zero h := Eventually.mono h fun i => (N i).mem_zero
  empty := Eventually.of_forall fun i => (N i).mem_empty _
  union a b s := (Eventually.and a b).mono fun i h => (N i).union h.1 h.2 fun _ m => s m
  mul {ζ Z D} b h := Eventually.mono h fun i h => by
    by_cases t : IsToric D
    · rw [map_mul, Chow.map_of _ t]
      exact (N i).mul (b.preimage _) h
    · simp [Chow.of_eq_zero_of_not_isToric t]
  lefschetz {Θ φ q ϖ D D'} m x y e a b := (Eventually.and a b).mono fun i h => by
    simp only [map_mul, map_fibre, Chow.map_of _ x.toric] at h ⊢
    exact (N i).lefschetz (map_mem_parameters _ m) (x.comp _) (y.comp _) (funext fun G => congrFun e (G.comp (π i))) h.1 h.2

theorem eventually_limit {l : Filter ι} {V : ι → Type} [∀ i, AddCommGroup (V i)] {N : ∀ i, Nullity (V i)} {π : ∀ i, U →+ V i} {p : Val U → Prop}
    (h : ∀ i, ∀ᶠ G : Val (V i) in (N i).places, p (G.comp (π i))) : ∀ᶠ G in (limit l N π).places, p G :=
  (eventually_iff _).2 (Eventually.of_forall fun i => by rw [map_one]; exact h i)

def generic (N : Finset ι → Nullity U) (Θ₀ : parameters U) (τ : ι → U) : Nullity U where
  null Z :=
    { carrier := {ζ | ∀ᶠ s in atTop, ∀ t, Θ₀ * (∏ j ∈ s, fibre (τ j)) * ζ ∈ (N t).null Z}
      zero_mem' := Eventually.of_forall (by simp)
      add_mem' a b := (a.and b).mono fun _ h t => by simpa only [mul_add] using add_mem (h.1 t) (h.2 t)
      smul_mem' c _ a := a.mono fun _ h t => by simpa only [mul_smul_comm] using Submodule.smul_mem _ c (h t) }
  zero :=
    { carrier := {ζ | ∀ᶠ s in atTop, Θ₀ * (∏ j ∈ s, fibre (τ j)) * ζ ∈ (N s).zero}
      zero_mem' := Eventually.of_forall (by simp)
      add_mem' a b := (a.and b).mono fun _ h => by simpa only [mul_add] using add_mem h.1 h.2
      smul_mem' c _ a := a.mono fun _ h => by simpa only [mul_smul_comm] using Submodule.smul_mem _ c h }
  mem_zero h := Eventually.mono h fun s h => (N s).mem_zero (h s)
  empty := Eventually.of_forall fun _ t => (N t).mem_empty _
  union a b s := (Eventually.and a b).mono fun _ h t => (N t).union (h.1 t) (h.2 t) s
  mul b h := Eventually.mono h fun _ h t => by rw [mul_left_comm]; exact (N t).mul b (h t)
  lefschetz {Θ φ q ϖ D D'} m x y e a b := (Eventually.and a b).mono fun s h => by
    simp only [← mul_assoc _ Θ] at h ⊢
    exact (N s).lefschetz (mul_mem (mul_mem Θ₀.2 (prod_mem fun _ _ => fibre_mem _)) m) x y e (h.1 s) (h.2 s)

theorem mem_generic {N : Finset ι → Nullity U} {Θ₀ : parameters U} {τ : ι → U} :
    ζ ∈ (generic N Θ₀ τ).null Z ↔ ∃ s : Finset ι, ∀ t, Θ₀ * (∏ j ∈ s, fibre (τ j)) * ζ ∈ (N t).null Z :=
  ⟨fun h => Eventually.exists h, fun ⟨s, h⟩ => (eventually_ge_atTop s).mono fun _ l t =>
    Ideal.mem_of_dvd _ (mul_dvd_mul_right (mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ l)) _) (h t)⟩

def pinned (ζ : Chow U) : AddSubgroup U where
  carrier := {u | ζ ∈ N.null {G | G u ≠ 0}}
  zero_mem' := by simpa using N.mem_empty ζ
  add_mem' a b := N.union a b fun G => by simp only [mem_union, mem_ofPred_eq, map_add]; grind
  neg_mem' := by simp

theorem mem_pinned (u : U) : u ∈ N.pinned (fibre u) := by
  have half (u : U) : fibre u ∈ N.null {G | G u < 0} := mul_one (fibre u) ▸
    N.mul (.lt (isToric_unit u) .zero) (N.mono N.empty fun G m => m.2 (max_eq_right (le_of_lt m.1)))
  exact N.union (half u) (fibre_neg u ▸ half (-u)) fun G => by simp

theorem pinned_mono (h : Θ ∣ ζ) : N.pinned Θ ≤ N.pinned ζ := fun _ => Ideal.mem_of_dvd _ h

theorem null_of_pinned {f : V →+ U} (h : ∀ v, f v ∈ N.pinned ζ) {D : Val V → ℝ} (t : IsToric D) : ζ ∈ N.null {G | D (G.comp f) ≠ 0} := by
  have all (s : Finset V) : ζ ∈ N.null {G | ∃ v ∈ s, G (f v) ≠ 0} := by
    induction s using Finset.cons_induction with
    | empty => simpa using N.mem_empty ζ
    | cons v s _ ih => exact N.union (h v) ih fun G => by simp
  obtain ⟨s, e⟩ := t.exists_finset
  exact N.mono (all s) fun G n => by_contra fun z => n ((e _ 0 (by simpa using z)).trans t.map_zero)

end Nullity
end Grand.Sign
