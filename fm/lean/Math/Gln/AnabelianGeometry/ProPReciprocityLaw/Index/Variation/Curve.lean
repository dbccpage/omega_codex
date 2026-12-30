import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Algebraic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.LevelGroup

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Continuation
open Set Polynomial Family Specialise

variable {K : Type} [Field K] [Algebra K ℂ] {Z G : Finset ℂ} {Q : K[X][X]} {z₀ : ℂ}

theorem exists_curve (hQ : ∀ z ∉ Z, (equationAt Q z).Separable ∧ (equationAt Q z).natDegree = Q.natDegree)
    (hz : z₀ ∉ Z) (hG : ∀ c ∈ G, (equationAt Q z₀).eval c = 0) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ConnectedSpace Y) (p : Y → ℂ) (e : G → Y → ℂ) (y₀ : Y),
      IsUnbranched Z p ∧ (∀ z, {y | p y = z}.encard ≤ (Q.natDegree ^ G.card : ℕ)) ∧
      (∀ c, e c ∈ algebraicFunctions K p) ∧ ∀ y, y = y₀ ↔ p y = z₀ ∧ ∀ c, e c y = c := by
  let A (z : {z // z ∉ Z}) : Set (G → ℂ) := {a | ∀ c, a c ∈ (equationAt Q z).roots.toFinset}
  have hA : IsMultivalued Subtype.val A := .pi fun _ => isMultivalued_roots continuous_subtype_val fun z => hQ _ z.2
  let q : {z // z ∉ Z} × (G → ℂ) := (⟨z₀, hz⟩, Subtype.val)
  have hq : q.2 ∈ A q.1 := fun c => Multiset.mem_toFinset.2 (mem_roots'.2 ⟨(hQ _ hz).1.ne_zero, hG c c.2⟩)
  refine ⟨surface A q, inferInstance, inferInstance, connectedSpace_surface hq, _, fun c y => y.1.2 c,
    ⟨q, mem_surface hq⟩, hA.isUnbranched (isUnbranched_val Z)
      (fun z => (finite_singleton z).preimage Subtype.val_injective.injOn) q, fun z => ?_,
    fun c => ⟨(hA.isHolomorphic q).apply c, fun y => mem_closureAt_of_root (fun i => ?_)
      (Multiset.mem_toFinset.1 (snd_mem y c))⟩, fun y => ?_⟩
  · refine (encard_le_encard_of_injOn (f := fun y : surface A q => y.1.2)
      (t := Fintype.piFinset fun _ : G => (equationAt Q z).roots.toFinset) ?_
      fun _ h _ k e => Subtype.ext (Prod.ext (Subtype.ext (h.out.trans k.out.symm)) e)).trans ?_
    · rintro y rfl
      exact Fintype.mem_piFinset.2 (snd_mem y)
    rw [encard_coe_eq_coe_finsetCard, Nat.cast_le]
    simpa using Nat.pow_le_pow_left (card_roots_equationAt Q z) G.card
  · rw [equationAt, coeff_map]
    exact aeval_mem_closureAt _
  · simp only [Subtype.ext_iff, Prod.ext_iff, funext_iff, q]

variable [Countable K] [CharZero K] {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → ℂ}
  {y₀ : Y} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem IsUnbranched.exists_nulls (hp : IsUnbranched Z p) (hy : Transcendental K (p y₀)) (hΩ : IsPeriodMatrix Ω)
    (h : ∀ c ∈ moduli Ω, ∃ f ∈ algebraicFunctions K p, f y₀ = c) :
    ∃ (v : Y → Quarter g → ℂ) (β₀ : Quarter g), (∀ β, (v · β) ∈ algebraicFunctions K p) ∧ (∀ y, v y β₀ = 1) ∧
      Ω ∈ periodSet (v y₀) ∧ ∀ y, v y ∈ nullCone g := by
  choose f hf e using fun β β' => h _ ⟨β, β', rfl⟩
  obtain ⟨β₀, h0⟩ : ∃ β₀, null Ω β₀ ≠ 0 := Function.ne_iff.1 (Varieties.null_ne_zero hΩ)
  have mem : Ω ∈ periodSet (f · β₀ y₀) := ⟨hΩ, (null Ω β₀)⁻¹, funext fun β => (e β β₀).trans (div_eq_inv_mul ..)⟩
  refine ⟨fun y β => f β β₀ y, β₀, fun β => hf β β₀,
    hp.eq_of_transcendental (hf β₀ β₀) (one_mem _) hy (by simp [e, h0]), mem,
    fun y => mem_nullCone_of_relations (fun P hP => ?_) fun β => ?_⟩
  · refine hp.eq_zero_of_transcendental (f := fun y => MvPolynomial.aeval (f · β₀ y) P) ?_ hy (hP _ ⟨Ω, mem⟩) y
    clear hP
    induction P using MvPolynomial.induction_on with
    | C c => simpa using const_mem_algebraicFunctions ((mem_algebraicClosure_iff.1 c.2).tower_top K)
    | add P P' h k => simpa using! add_mem h k
    | mul_X P β h => simpa using! mul_mem h (hf β β₀)
  obtain ⟨δ, hδ⟩ : ∃ δ, null Ω (β + δ + δ) ≠ 0 := exists_coord_ne_zero hΩ 0 β
  exact ⟨δ, left_ne_zero_of_mul_eq_one (hp.eq_of_transcendental (mul_mem (hf (β + δ + δ) β₀) (hf β₀ (β + δ + δ)))
    (one_mem _) hy (by simp [e, h0, hδ]) y)⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Continuation
