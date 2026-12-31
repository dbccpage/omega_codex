import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.ProjectiveBundle
namespace ArtinAllFields.ComplexKTheory
open Matrix

variable {X A : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace A] [CompactSpace A]

theorem extend_zero (i : C(A, X)) (hi : Function.Injective i) {B : Set X} (hB : IsClosed B) (hX : ∀ x ∉ B, ∃ a, i a = x) (α : K A)
    (h : pull (⟨Subtype.val, continuous_subtype_val⟩ : C({a // i a ∈ B}, A)) α = 0) :
    ∃ ξ, pull i ξ = α ∧ pull (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) ξ = 0 := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have : CompactSpace {a // i a ∈ B} := isCompact_iff_compactSpace.1 (hB.preimage i.continuous).isCompact
  have : T2Space A := .of_injective_continuous hi i.continuous
  refine IsGlue.exists_pull (f := (⟨Subtype.val, continuous_subtype_val⟩ : C({a // i a ∈ B}, A)))
    (g := ⟨fun a => ⟨i a.1, a.2⟩, by fun_prop⟩) ⟨fun _ => rfl, Subtype.val_injective, Subtype.val_injective, fun x => ?_,
      fun a b hab => ⟨⟨a, by rw [hab]; exact b.2⟩, rfl⟩, hi.injOn⟩ α 0 (by rw [h, _root_.map_zero])
  by_cases hx : x ∈ B
  exacts [.inr ⟨⟨x, hx⟩, rfl⟩, .inl (hX x hx)]

open GysinRankTwoProjectiveBundle in
theorem gysin {ι : Type} [Fintype ι] (e : C(X, ComplexProjectiveSpace ι)) (ξ : K X)
    (h : pull (⟨fun s => s.1.1, by fun_prop⟩ : C({s : X × (ι → ℂ) // (e s.1).1 = vecMulVec s.2 (star s.2)}, X)) ξ = 0) :
    pull e (hopf ι) - 1 ∣ ξ := by
  classical
  have hc i j : Continuous fun z : PB (plus e) => z.1.2.1 i j := continuous_subtype_val.snd.subtype_val.matrix_elem i j
  let t (z : PB (plus e)) : ℝ := (z.1.2.1 (.inr ()) (.inr ())).re
  have ht : Continuous t := Complex.continuous_re.comp (hc _ _)
  have : CompactSpace {z // t z ≤ 1 / 2} := isCompact_iff_compactSpace.1 (isClosed_le ht continuous_const).isCompact
  let i : C({z // t z ≤ 1 / 2}, PB (plus e)) := ⟨Subtype.val, continuous_subtype_val⟩
  let B := {z | 1 / 2 ≤ t z}
  let r : C({a // i a ∈ B}, {s : X × (ι → ℂ) // (e s.1).1 = vecMulVec s.2 (star s.2)}) :=
    ⟨fun a => ⟨(a.1.1.1.1, fun k => a.1.1.1.2.1 (.inl k) (.inr ()) * 2), equator_mapsTo_circleBundle e a.1.1 (le_antisymm a.1.2 a.2)⟩,
      (Continuous.prodMk (by fun_prop)
        (continuous_pi fun k => ((hc _ _).comp continuous_subtype_val.subtype_val).mul continuous_const)).subtype_mk _⟩
  obtain ⟨η, h0, h1⟩ := extend_zero i Subtype.val_injective (B := B) (isClosed_le continuous_const ht)
    (fun z hz => ⟨⟨z, le_of_not_ge hz⟩, rfl⟩) (pull i (pull (base _) ξ)) (by
      have := congrArg (pull r) h
      simp only [pull_pull, _root_.map_zero] at this ⊢
      exact this)
  obtain ⟨σ, s1, s2, s3⟩ := exists_pole (plus e) e (fromRows 1 0)
    (by simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows])
    fun x => by simp [plus, fromBlocks_mul_fromRows, (e x).2.1]
  obtain ⟨τ, t1, t2, t3⟩ := exists_pole (plus e) (.const X (⟨1, by simp⟩ : ComplexProjectiveSpace Unit)) (fromRows 0 1)
    (by simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows])
    fun x => by simp [plus, fromBlocks_mul_fromRows]
  have hσ : pull σ η = pull σ (pull (base _) ξ) := by
    have hm x : t (σ x) ≤ 1 / 2 := by simp [t, s3]
    have := congrArg (pull ⟨_, σ.continuous.subtype_mk (p := fun z => t z ≤ 1 / 2) hm⟩) h0
    rw [pull_pull, pull_pull] at this
    exact this
  have hτ : pull τ η = 0 := by
    have hm x : τ x ∈ B := by norm_num [B, t, t3]
    have := congrArg (pull ⟨_, τ.continuous.subtype_mk hm⟩) h1
    rw [pull_pull, _root_.map_zero] at this
    exact this
  obtain ⟨a, rfl⟩ := (isFreeOn_plus e).2 η
  have h2 : a 0 = 0 := by simpa [t1, t2, GysinRankTwoProjectiveBundle.hopf_unit] using hτ
  exact Dvd.intro_left (a 1) (by simpa [s1, s2, h2] using hσ)

end ArtinAllFields.ComplexKTheory
