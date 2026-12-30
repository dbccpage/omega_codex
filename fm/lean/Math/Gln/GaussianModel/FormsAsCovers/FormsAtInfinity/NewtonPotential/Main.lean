import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.InfinitesimalCharacterExtension
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Main

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Filter Topology
open Capelli (Mat Weights HasCharacter NonResonant leafForms)
open scoped MatrixGroups

variable {n N d : ℕ} {ht : Mat n → ℝ} {μ : Bool → Fin n → ℂ} {f : Weights n} {A : Weights n →ₗ[ℂ] Forms n}

def Fixes (γ : SL(n, ℂ)) (f : Weights n) : Prop := ∀ g, f (times g fun i j => γ i j) = f g

lemma Fixes.right {γ} (h : Fixes γ f) (a : Thom.IsNice d A) : right γ (A f) = A f :=
  a.equivariant γ (Thom.right_toForm γ fun x _ => (h x.1).symm)

lemma BoundedBy.nice (b : BoundedBy ht f) (m : IsModerate N ht) (a : Thom.IsNice d A) :
    Thom.Bdd (dom n) (fun γ : SL(n, ℂ) => ht fun i j => γ i j) fun γ => ⇑(right γ (A f)) := by
  have s := b.bdd m
  let t (γ : SL(n, ℂ)) : Weights n := .of _ (s.base.smooth γ)
  refine (a.bdd (f := t) (s.congr fun γ g h => Weights.of_apply h)).1.congr fun γ x _ => ?_
  rw [a.equivariant γ (f' := t γ) (Thom.right_toForm γ fun x hx => Weights.of_apply hx.2)]

theorem isInput_W [NeZero n] (m : IsModerate N ht) (c : HasCharacter μ f) (b : BoundedBy ht f) :
    IsInput ht μ (2 * (n - 1)) (Thom.W f) :=
  ⟨Thom.W_nice.leaf f, Thom.W_eigen c, Thom.W_nice.within f, b.nice m Thom.W_nice⟩

structure IsPotential (ht : Mat n → ℝ) (f : Weights n) (η : Forms n) : Prop where
  leaf : η ∈ leafForms n (2 * (n - 2))
  within : ∃ r, η ∈ within n r
  tame : (fun _ => η) ∈ tame (fun x : Point n => ht x.1) Unit
  right (γ) : Fixes γ f → right γ η = η

theorem exists_potential (two : 2 ≤ n) (m : IsModerate N ht) (c : HasCharacter μ f) (l : BoundedBy ht f) {k}
    (res : ∀ e, NonResonant (μ e) (k + 2 * n ^ 2)) {b : ℂ} (z : b ≠ 0) :
    ∃ η, IsPotential ht f η ∧ ∀ j, Z j (seed μ k b (Thom.W f)) - (Thom.W f + d₁ (d₂ η)) ∈ ideal n b 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨η, (a : Thom.IsNice _ η), e⟩ := Capelli.Q_graph Thom.W (Thom.nice n (2 * (n - 2)))
    (fun e i j _ a => Thom.IsNice.leftD e i j a) (fun e i j _ a => Thom.IsNice.leftF e i j a)
    (fun e i j => Thom.W_left e i j two) res
  have v := isInput_W m c l
  have s := v.seed_leaf k z
  obtain ⟨r₁, w₁⟩ := a.within f; obtain ⟨_, w⟩ := v.seed_within k; obtain ⟨r₂, w₂⟩ := made_within (K_made 1) (w b z)
  have t := made_tame m.isWeight (K_made 1) (v.ready m (isCompact_singleton (x := b)) (by simpa) k).tame
  rw [show 2 * (n - 1) = 2 * (n - 2) + 2 by omega] at s
  refine ⟨η f - K 1 (seed μ k b (Thom.W f)), ⟨sub_mem (a.leaf f) ⟨made_isLeafForm (K_made 1) s.1, IsDegree.K s.2 1⟩,
    ⟨_, sub_mem (within_mono (le_max_left r₁ r₂) w₁) (within_mono (le_max_right _ _) w₂)⟩,
    (tame _ Unit).sub_mem (m.tame (fun _ => w₁) ((l.nice m a).reindex Prod.snd))
      fun B o M => (t B o M).imp fun _ h _ => h ⟨b, rfl⟩, fun γ h => ?_⟩,
    Z_graph (Thom.W_closed f z).1 (Thom.W_closed f z).2 (e f c b z)⟩
  have := congr($(((right_made γ (K_made 1)).mul_right (right_seed γ μ k b)).eq) (Thom.W f))
  simp only [Module.End.mul_apply, h.right Thom.W_nice] at this
  rw [map_sub, h.right a, this]

theorem closed_forms (two : 2 ≤ n) (N r κ : ℕ) : ∃ k, ∀ {ht : Mat n → ℝ} {μ f}, IsModerate N ht → HasCharacter μ f →
    BoundedBy ht f → (∀ e, NonResonant (μ e) k) → ∃ F, IsClosedFamily ht (2 * (n - 1)) r κ F ∧ ∀ b ≠ 0,
      (∀ γ, Fixes γ f → ∀ x, rightF γ (F b (rightAt γ x)) = F b x) ∧
      ∃ η, IsPotential ht f η ∧ AgreeOn b (F b) ⇑(Thom.W f + d₁ (d₂ η)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨k, h⟩ := (closed_family n N (2 * (n - 1)) r κ).exists
  refine ⟨k + 2 * n ^ 2, fun {ht μ f} m c l res => ?_⟩
  obtain ⟨F, t⟩ := h m (isInput_W m c l)
  refine ⟨_, F, fun b z => ⟨fun γ h => limit_right (t b z) ?_,
    (exists_potential two m c l res z).imp fun η p => ⟨p.1, limit_agree (t b z) p.2⟩⟩⟩
  rw [← Module.End.mul_apply, (right_seed γ μ k b).eq, Module.End.mul_apply, h.right Thom.W_nice]

end FormsAsCovers.Infinity.Newton
