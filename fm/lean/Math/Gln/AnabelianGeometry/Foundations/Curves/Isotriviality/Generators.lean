import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.Defs

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

theorem ringAut_pow_succ_apply₂ {A : Type} [Field A] (T : RingAut A) (m : ℕ) (z : A) :
    (T ^ (m + 1)) z = T ((T ^ m) z) := by
  rw [pow_succ']; rfl

theorem exists_pow_fixes_stable_finset {A : Type} [Field A] (T : RingAut A) (R : Finset A)
    (hR : ∀ z ∈ R, T z ∈ R) : ∃ n : ℕ, 1 ≤ n ∧ ∀ z ∈ R, (T ^ n) z = z := by
  let f : R → R := fun z => ⟨T z, hR z z.2⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (T.injective (congrArg Subtype.val h))
  let π : Equiv.Perm R := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  have hπ : ∀ (m : ℕ) (z : R), ((π ^ m) z : A) = (T ^ m) z := by
    intro m
    induction m with
    | zero => intro z; rfl
    | succ m ih =>
      intro z
      rw [ringAut_pow_succ_apply₂, pow_succ', Equiv.Perm.mul_apply, ← ih]
      rfl
  refine ⟨orderOf π, orderOf_pos π, fun z hz => ?_⟩
  have := hπ (orderOf π) ⟨z, hz⟩
  rw [pow_orderOf_eq_one] at this
  exact this.symm

theorem exists_generators_algebraic_over_transcendental {k F : Type} [Field k] [Field F] [Algebra k F] (hF : IsFunField k F)
    (hM : ¬ IsNonIsotrivial k F) :
    ∃ J : Finset F, Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) = ⊤ ∧
      ∃ x₀ ∈ J, Transcendental k x₀ ∧
        ∀ y ∈ J, IsAlgebraic (Algebra.adjoin (⊥ : Subfield F) ({x₀} : Set F)) y := by
  unfold IsNonIsotrivial at hM
  push Not at hM
  obtain ⟨J, hJ, hdep⟩ := hM
  refine ⟨J, hJ, ?_⟩
  have hex : ∃ x₀ ∈ J, x₀ ∉ Set.range (algebraMap k F) := by
    by_contra hno
    push Not at hno
    obtain ⟨t, ht, -⟩ := hF.2.1
    have hle : Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) ≤
        (algebraMap k F).fieldRange := by
      rw [Subfield.closure_le]
      rintro z (hz | hz)
      · exact hz
      · exact hno z hz
    rw [hJ] at hle
    obtain ⟨c, hc⟩ := hle (Subfield.mem_top t)
    exact ht (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨x₀, hx₀J, hx₀⟩ := hex
  have htk : Transcendental k x₀ := fun h => hx₀ (hF.2.2 x₀ h)
  refine ⟨x₀, hx₀J, htk, fun y hy => ?_⟩
  have htb : Transcendental (⊥ : Subfield F) x₀ := by
    rintro ⟨q, hq0, hq⟩
    apply htk
    have hl : q.map (⊥ : Subfield F).subtype ∈ Polynomial.lifts (algebraMap k F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      have := (bot_le : (⊥ : Subfield F) ≤ (algebraMap k F).fieldRange) (q.coeff n).2
      obtain ⟨c, hc⟩ := this
      exact ⟨c, hc⟩
    obtain ⟨q', hq'⟩ := hl
    rw [Polynomial.coe_mapRingHom] at hq'
    refine ⟨q', ?_, ?_⟩
    · rintro rfl
      apply hq0
      rw [Polynomial.map_zero] at hq'
      exact Polynomial.map_injective _ (Subfield.subtype_injective _) (by rw [← hq', Polynomial.map_zero])
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq', Polynomial.eval_map]
      rw [Polynomial.aeval_def] at hq
      exact hq
  by_contra hy'
  apply hdep x₀ hx₀J y hy
  have h1 : AlgebraicIndependent (⊥ : Subfield F) (fun _ : Unit => x₀) :=
    algebraicIndependent_unique_type_iff.2 htb
  have h2 : AlgebraicIndependent (⊥ : Subfield F) (fun o : Option Unit => o.elim y (fun _ => x₀)) :=
    AlgebraicIndependent.option_iff.2 ⟨h1, by rw [Set.range_const]; exact hy'⟩
  let v : Fin 2 → Option Unit := ![some (), none]
  have hv : Function.Injective v := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [v]
  have h3 := h2.comp v hv
  convert h3 using 1
  funext i
  fin_cases i <;> rfl

end PadicSections.G.Mv
