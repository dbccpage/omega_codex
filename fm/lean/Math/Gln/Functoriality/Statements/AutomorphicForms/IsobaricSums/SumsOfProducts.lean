import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.Prods
open AutomorphicRepresentation (prods)

theorem dual_eval {Y : Type} (V : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ V] :
    ∃ (m : ℕ) (e : Fin m → Y → ℂ) (c : Fin m → Y →₀ ℂ), (∀ j, e j ∈ V) ∧
      ∀ f ∈ V, f = ∑ j, ((c j).sum fun y a => a * f y) • e j := by
  let B := Module.finBasis ℂ V
  have hc : ∀ j, ∃ c : Y →₀ ℂ, ∀ f : V, B.coord j f = c.sum fun y a => a * f.1 y := fun j => by
    have := FiniteDimensional.mem_span_of_iInf_ker_le_ker
      (L := fun y : Y => (LinearMap.proj y : (Y → ℂ) →ₗ[ℂ] ℂ).comp V.subtype) (K := B.coord j)
      fun f hf => by
        have : f = 0 := Subtype.ext (funext fun y => (Submodule.mem_iInf _).1 hf y)
        simp [this]
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 this
    exact ⟨c, fun f => by rw [← hc, Finsupp.sum, LinearMap.sum_apply]; rfl⟩
  choose c hc using hc
  refine ⟨_, fun j => (B j).1, c, fun j => (B j).2, fun f hf => ?_⟩
  have := congrArg Subtype.val (B.sum_repr ⟨f, hf⟩)
  rw [Submodule.coe_sum] at this
  refine this.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [← hc j ⟨f, hf⟩]; rfl

theorem two_var {X Y : Type} (W : Submodule ℂ (X → ℂ)) (V : Submodule ℂ (Y → ℂ))
    [FiniteDimensional ℂ V] (Φ : X → Y → ℂ) (h1 : ∀ x, Φ x ∈ V)
    (h2 : ∀ y, (fun x => Φ x y) ∈ W) :
    ∃ (m : ℕ) (a : Fin m → X → ℂ) (b : Fin m → Y → ℂ), (∀ j, a j ∈ W) ∧ (∀ j, b j ∈ V) ∧
      ∀ x y, Φ x y = ∑ j, a j x * b j y := by
  obtain ⟨m, e, c, he, hf⟩ := dual_eval V
  refine ⟨m, fun j x => (c j).sum fun y t => t * Φ x y, e, fun j => ?_, he, fun x y => ?_⟩
  · have : (fun x => (c j).sum fun y t => t * Φ x y) = (c j).sum fun y t => t • (fun x => Φ x y) := by
      ext x; simp [Finsupp.sum, Finset.sum_apply]
    show (fun x => (c j).sum fun y t => t * Φ x y) ∈ W
    rw [this]; exact Submodule.sum_mem _ fun y _ => W.smul_mem _ (h2 y)
  · have := congrFun (hf _ (h1 x)) y
    simpa [Finset.sum_apply] using this

def glue {r : ℕ} (H : Fin (r + 1) → Type) :
    (H 0 → ℂ) →ₗ[ℂ] ((∀ i : Fin r, H i.succ) → ℂ) →ₗ[ℂ] ((∀ i, H i) → ℂ) :=
  LinearMap.mk₂ ℂ (fun a b y => a (y 0) * b (Fin.tail y))
    (fun a a' b => by ext y; simp [add_mul])
    (fun t a b => by ext y; simp [mul_assoc])
    (fun a b b' => by ext y; simp [mul_add])
    (fun t a b => by ext y; simp [mul_left_comm])

theorem glue_apply {r : ℕ} (H : Fin (r + 1) → Type) (a : H 0 → ℂ)
    (b : (∀ i : Fin r, H i.succ) → ℂ) (y : ∀ i, H i) :
    glue H a b y = a (y 0) * b (Fin.tail y) := rfl

theorem glue_mem {r : ℕ} {H : Fin (r + 1) → Type} (W : ∀ i, Submodule ℂ (H i → ℂ))
    {a : H 0 → ℂ} (ha : a ∈ W 0) {b : (∀ i : Fin r, H i.succ) → ℂ}
    (hb : b ∈ prods fun i : Fin r => (W i.succ : Set (H i.succ → ℂ))) :
    glue H a b ∈ prods fun i => (W i : Set (H i → ℂ)) := by
  have : prods (fun i : Fin r => (W i.succ : Set (H i.succ → ℂ))) ≤
      (prods fun i => (W i : Set (H i → ℂ))).comap (glue H a) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩
    refine Submodule.subset_span ⟨Fin.cons a φ, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using ha
      · simpa using hφ i
    · ext y
      rw [glue_apply, Fin.prod_univ_succ]
      simp [Fin.tail]
  exact this hb

theorem prods_le {r : ℕ} {H : Fin (r + 1) → Type} (W : ∀ i, Submodule ℂ (H i → ℂ)) :
    prods (fun i => (W i : Set (H i → ℂ))) ≤ LinearMap.range (TensorProduct.lift
      ((glue H).domRestrict₁₂ (W 0) (prods fun i : Fin r => (W i.succ : Set (H i.succ → ℂ))))) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨φ, hφ, rfl⟩
  have hm : (fun y : ∀ i : Fin r, H i.succ => ∏ i, φ i.succ (y i)) ∈
      prods fun i : Fin r => (W i.succ : Set (H i.succ → ℂ)) :=
    Submodule.subset_span ⟨fun i => φ i.succ, fun i => hφ i.succ, rfl⟩
  refine ⟨(⟨φ 0, hφ 0⟩ : W 0) ⊗ₜ[ℂ] (⟨_, hm⟩ : prods _), ?_⟩
  ext y
  rw [TensorProduct.lift.tmul]
  simp only [LinearMap.domRestrict₁₂_apply, glue_apply, Fin.prod_univ_succ]
  simp [Fin.tail]

theorem main_aux : ∀ (r : ℕ) (H : Fin r → Type) (W : ∀ i, Submodule ℂ (H i → ℂ)),
    (∀ i, FiniteDimensional ℂ (W i)) →
    FiniteDimensional ℂ (prods fun i => (W i : Set (H i → ℂ))) ∧ ∀ Φ : (∀ i, H i) → ℂ,
      (∀ i y, (fun h => Φ (Function.update y i h)) ∈ W i) →
        Φ ∈ prods fun i => (W i : Set (H i → ℂ)) := by
  intro r
  induction r with
  | zero =>
    intro H W _
    refine ⟨inferInstance, fun Φ _ => ?_⟩
    have h1 : (fun y : ∀ i, H i => ∏ i, (Fin.elim0 i : H i → ℂ) (y i)) ∈
        prods fun i => (W i : Set (H i → ℂ)) :=
      Submodule.subset_span ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl⟩
    have h2 : Φ = Φ default • (fun y : ∀ i, H i => ∏ i, (Fin.elim0 i : H i → ℂ) (y i)) := by
      ext y
      simp [Subsingleton.elim y default]
    rw [h2]
    exact Submodule.smul_mem _ _ h1
  | succ r ih =>
    intro H W hW
    obtain ⟨hfd, hmem⟩ := ih (fun i => H i.succ) (fun i => W i.succ) fun i => hW i.succ
    have h0 := hW 0
    refine ⟨Submodule.finiteDimensional_of_le (prods_le W), fun Φ hΦ => ?_⟩
    obtain ⟨m, a, b, ha, hb, hab⟩ := two_var (W 0)
      (prods fun i : Fin r => (W i.succ : Set (H i.succ → ℂ)))
      (fun x y => Φ (Fin.cons x y))
      (fun x => hmem _ fun i y => by
        have := hΦ i.succ (Fin.cons x y)
        simpa [Fin.cons_update] using this)
      (fun y => by
        rcases isEmpty_or_nonempty (H 0) with he | ⟨⟨x⟩⟩
        · have : (fun x => Φ (Fin.cons x y)) = (0 : H 0 → ℂ) := funext fun x => isEmptyElim x
          rw [this]; exact Submodule.zero_mem _
        · have := hΦ 0 (Fin.cons x y)
          simpa using this)
    have : Φ = ∑ j, glue H (a j) (b j) := by
      ext y
      rw [Finset.sum_apply]
      simpa [glue_apply, Fin.cons_self_tail] using hab (y 0) (Fin.tail y)
    rw [this]
    exact Submodule.sum_mem _ fun j _ => glue_mem W (ha j) (hb j)

end IsobaricSumTheory.Prods

namespace IsobaricSumTheory

theorem prods_main : Prods := fun r H W hW => IsobaricSumTheory.Prods.main_aux r H W hW

end IsobaricSumTheory
end
