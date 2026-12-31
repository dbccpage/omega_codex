import Gln.AnabelianGeometry.CoveringTowers.Action.CrowellSequence
import Gln.AnabelianGeometry.CoveringTowers.Action.GroupRingCohomology

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Action

open Function

namespace LowCohomologyVanishes

variable {F Λ ι : Type} [Group F] [Ring Λ] {σ : F →* Λ} (H : LowCohomologyVanishes fun x a => σ x * a)
  {r : ι → Λ} (hr : ∀ a : Λ, a • r = 0 → a = 0)

private theorem exists_smul_eq {v : ι → Λ} (h : (Λ ∙ r).mkQ v = 0) : ∃ a : Λ, a • r = v :=
  Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h)

private theorem mkQ_relation : (Λ ∙ r).mkQ r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self r)

include H hr

theorem quotient_zero (c : (ι → Λ) ⧸ Λ ∙ r) (hc : ∀ x, σ x • c = c) : c = 0 := by
  obtain ⟨C, rfl⟩ := (Λ ∙ r).mkQ_surjective c
  choose a ha using fun x => exists_smul_eq (r := r) (v := σ x • C - C)
    (by rw [map_sub, map_smul, hc, sub_self])
  obtain ⟨s, hs⟩ := H.one a fun x y => hr _ <| by
    simp only [add_smul, sub_smul, mul_smul, ha, smul_sub, map_mul]
    abel
  have key (x : F) : σ x • (C - s • r) = C - s • r := by
    have := ha x
    simp only [hs, sub_smul, mul_smul, smul_sub] at this ⊢
    linear_combination (norm := abel) -this
  have : C - s • r = 0 := funext fun i => H.zero _ fun x => congrFun (key x) i
  rw [sub_eq_zero.1 this, map_smul, mkQ_relation, smul_zero]

theorem quotient_one (c : F → (ι → Λ) ⧸ Λ ∙ r) (hc : ∀ x y, σ x • c y - c (x * y) + c x = 0) :
    ∃ b, ∀ x, c x = σ x • b - b := by
  choose C hC using fun x => (Λ ∙ r).mkQ_surjective (c x)
  choose a ha using fun x y => exists_smul_eq (r := r) (v := σ x • C y - C (x * y) + C x)
    (by simp only [map_add, map_sub, map_smul, hC, hc])
  obtain ⟨s, hs⟩ := H.two a fun x y z => hr _ <| by
    simp only [add_smul, sub_smul, mul_smul, ha, smul_add, smul_sub, map_mul, mul_assoc]
    abel
  let D (x : F) := C x - s x • r
  have key (x y : F) : σ x • D y - D (x * y) + D x = 0 := by
    have := ha x y
    simp only [D, hs, add_smul, sub_smul, mul_smul, smul_sub] at this ⊢
    linear_combination (norm := abel) -this
  choose b hb using fun i => H.one (D · i) fun x y => congrFun (key x y) i
  refine ⟨(Λ ∙ r).mkQ b, fun x => ?_⟩
  have : D x = σ x • b - b := funext (hb · x)
  simpa only [D, map_sub, map_smul, mkQ_relation, smul_zero, sub_zero, hC] using congrArg (Λ ∙ r).mkQ this

theorem quotient_two (c : F → F → (ι → Λ) ⧸ Λ ∙ r)
    (hc : ∀ x y z, σ x • c y z - c (x * y) z + c x (y * z) - c x y = 0) :
    ∃ b : F → (ι → Λ) ⧸ Λ ∙ r, ∀ x y, c x y = σ x • b y - b (x * y) + b x := by
  choose C hC using fun x y => (Λ ∙ r).mkQ_surjective (c x y)
  choose a ha using fun x y z => exists_smul_eq (r := r)
    (v := σ x • C y z - C (x * y) z + C x (y * z) - C x y)
    (by simp only [map_add, map_sub, map_smul, hC, hc])
  obtain ⟨s, hs⟩ := H.three a fun x y z w => hr _ <| by
    simp only [add_smul, sub_smul, mul_smul, ha, smul_add, smul_sub, map_mul, mul_assoc]
    abel
  let D (x y : F) := C x y - s x y • r
  have key (x y z : F) : σ x • D y z - D (x * y) z + D x (y * z) - D x y = 0 := by
    have := ha x y z
    simp only [D, hs, add_smul, sub_smul, mul_smul, smul_sub] at this ⊢
    linear_combination (norm := abel) -this
  choose b hb using fun i => H.two (D · · i) fun x y z => congrFun (key x y z) i
  refine ⟨fun x => (Λ ∙ r).mkQ (b · x), fun x y => ?_⟩
  have : D x y = σ x • (b · y) - (b · (x * y)) + (b · x) := funext (hb · x y)
  simpa only [D, map_add, map_sub, map_smul, mkQ_relation, smul_zero, sub_zero, hC]
    using congrArg (Λ ∙ r).mkQ this

end LowCohomologyVanishes

namespace CrowellSequence

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

theorem exists_comp_toDeck {A : Type} (f : X.kernel → A)
    (hf : ∀ x v : X.kernel, v.1 ∈ lastTerm X → f (x * v) = f x) :
    ∃ f' : deck X → A, ∀ x, f' (toDeck X x) = f x :=
  ⟨fun y => f (surjInv (toDeck_surjective X) y), fun x => by
    simpa using hf x (x⁻¹ * surjInv (toDeck_surjective X) (toDeck X x))
      ((toDeck_eq_one_iff X _).1 (by simp [surjInv_eq]))⟩

variable (h : Standing ρ X) (hk : 2 ≤ k)

include h hk

theorem lowCohomologyVanishes :
    LowCohomologyVanishes fun (x : deck X) (a : Iwasawa p (deck X)) => Iwasawa.of p x * a :=
  groupRing_lowCohomologyVanishes h hk (toDeck X) (toDeck_surjective X) (toDeck_eq_one_iff X)

theorem relation_regular (a : Iwasawa p (deck X)) : a • fox (deckWord X) (relator p g) = 0 → a = 0 :=
  have : Infinite (deck X) := .of_not_fintype fun _ => by
    have := (lowCohomologyVanishes h hk).zero (∑ y, Iwasawa.of p y) fun x => by
      simpa [Finset.mul_sum] using Equiv.sum_comp (.mulLeft x) (Iwasawa.of p)
    simpa using congrArg (Iwasawa.augmentation p _) this
  eq_zero_of_smul_fox_relator (deckWord_surjective X)

theorem invariant (v : Layer (lastTerm X)) (hv : ∀ x ∈ X.kernel, move (lastTerm X) (lastTerm X) x v = v) :
    v = 1 := by
  apply embedding_injective h.depth
  rw [embedding_one h.depth]
  exact (lowCohomologyVanishes h hk).quotient_zero (relation_regular h hk) _ <|
    (toDeck_surjective X).forall.2 fun x => by rw [← embedding_move h.depth, hv x x.2]

theorem oneCocycle (u : X.group → Layer (lastTerm X))
    (hu : ∀ x ∈ X.kernel, ∀ y ∈ X.kernel, u (x * y) = u x * move (lastTerm X) (lastTerm X) x (u y))
    (hlast : ∀ v ∈ lastTerm X, u v = 1) :
    ∃ b, ∀ x ∈ X.kernel, u x * b = move (lastTerm X) (lastTerm X) x b := by
  have H := lowCohomologyVanishes h hk
  obtain ⟨U, hU⟩ := exists_comp_toDeck (X := X) (u ·) fun x v hv => by simp [hu x x.2 v v.2, hlast v hv]
  obtain ⟨ω, hω⟩ := H.quotient_one (relation_regular h hk) (fun x => embedding (U x)) <|
    (toDeck_surjective X).forall₂.2 fun x y => by
      simp only [← map_mul, hU, Subgroup.coe_mul, hu x x.2 y y.2, embedding_mul h.depth,
        embedding_move h.depth]
      abel
  obtain ⟨b, rfl⟩ := exists_embedding_eq h.depth <| H.zero (boundary X ω) fun x => by
    rw [← sub_eq_zero, ← smul_eq_mul, ← map_smul, ← map_sub, ← hω, boundary_embedding]
  refine ⟨b, fun x hx => embedding_injective h.depth ?_⟩
  rw [embedding_mul h.depth, embedding_move h.depth ⟨x, hx⟩, ← hU ⟨x, hx⟩, hω, sub_add_cancel]

theorem twoCocycle (c : X.group → X.group → Layer (lastTerm X))
    (hc : ∀ e e' e'', c e e' * c (e * e') e'' =
      move (lastTerm X) (lastTerm X) e (c e' e'') * c e (e' * e''))
    (hlast : ∀ v ∈ lastTerm X, ∀ e, c v e = 1 ∧ c e v = 1) :
    ∃ (m : ℤ_[p]) (b : X.group → Layer (lastTerm X)),
      (∀ x ∈ X.kernel, ∀ y ∈ X.kernel, b x * move (lastTerm X) (lastTerm X) x (b y) * c x y = b (x * y)) ∧
      ∀ v : lastTerm X, b v = padicPow (Layer.mk _ v) m := by
  have H := lowCohomologyVanishes h hk
  have right (x y v) (hv : v ∈ lastTerm X) : c x (y * v) = c x y := by
    simpa [hlast v hv] using (hc x y v).symm
  obtain ⟨C, hC⟩ : ∃ C : deck X → deck X → _, ∀ x y, C (toDeck X x) (toDeck X y) = c x y := by
    choose C' hC' using fun x => exists_comp_toDeck (X := X) (c x ·) fun y v => right x y v
    obtain ⟨C, hC⟩ := exists_comp_toDeck (X := X) (C' ·) fun x v hv =>
      funext <| (toDeck_surjective X).forall.2 fun y => by
        rw [hC', hC', ← right x y _ (Subgroup.Normal.conj_mem' inferInstance _ hv y.1)]
        simpa [hlast v hv, mul_assoc] using hc x v y
    exact ⟨C, fun x y => by rw [hC, hC']⟩
  obtain ⟨β, hβ⟩ := H.quotient_two (relation_regular h hk) (fun x y => embedding (C x y)) <|
    (toDeck_surjective X).forall₃.2 fun x y z => by
      have := congrArg embedding (hc x y z)
      simp only [← map_mul, hC, Subgroup.coe_mul, embedding_mul h.depth, embedding_move h.depth] at this ⊢
      linear_combination (norm := abel) -this
  obtain ⟨a, ha⟩ := H.one (fun x => boundary X (β x)) fun x y => by
    rw [← smul_eq_mul, ← map_smul, ← map_sub, ← map_add, ← hβ, boundary_embedding]
  obtain ⟨ω, hω⟩ := exists_boundary_eq (Iwasawa.sub_augmentation_mem a)
  generalize Iwasawa.augmentation p _ a = m at hω
  obtain ⟨b, hb⟩ : ∃ b : X.group → Layer (lastTerm X), ∀ x : X.kernel,
      embedding (b x) = m • derivation x + (Iwasawa.of p (toDeck X x) • ω - ω) - β (toDeck X x) := by
    choose b hb using fun x => exists_embedding_eq h.depth
      (ω := m • derivation x + (Iwasawa.of p (toDeck X x) • ω - ω) - β (toDeck X x)) <| by
        simp only [map_sub, map_add, LinearMap.map_smul_of_tower, boundary_derivation, ha, hω, smul_eq_mul,
          Algebra.algebraMap_eq_smul_one, mul_sub, smul_sub, mul_smul_one]
        abel
    exact ⟨extend Subtype.val b 1, fun x => by rw [Subtype.val_injective.extend_apply, hb]⟩
  refine ⟨m, b, fun x hx y hy => embedding_injective h.depth ?_, fun v => embedding_injective h.depth ?_⟩
  · lift x to X.kernel using hx
    lift y to X.kernel using hy
    simp only [← Subgroup.coe_mul, embedding_mul h.depth, embedding_move h.depth, hb, ← hC, hβ,
      derivation_mul h.depth, map_mul, mul_smul, smul_add, smul_sub, smul_comm m (Iwasawa.of p _)]
    abel
  · have hβ₁ := hβ (toDeck X 1) (toDeck X 1)
    rw [hC, Subgroup.coe_one, (hlast 1 (one_mem _) 1).1, embedding_one h.depth] at hβ₁
    simp only [map_one, one_smul, mul_one, sub_self, zero_add] at hβ₁
    refine (hb (Subgroup.inclusion (lastTerm_le_kernel X) v)).trans ?_
    simp [embedding_padicPow h.depth, embedding_mk h.depth, ← hβ₁]

end CrowellSequence

end MainClauses.AnabelianReciprocity.Tower.Action
