import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.Generators

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

theorem exists_polynomial_roots_stable {F A : Type} [Field F] [Field A] (ι : F →+* A) (T : RingAut A) {x₀ y : F}
    (hT : T (ι x₀) = ι x₀)
    (hy : IsAlgebraic (Algebra.adjoin (⊥ : Subfield F) ({x₀} : Set F)) y) :
    ∃ q : Polynomial A, q ≠ 0 ∧ q.eval (ι y) = 0 ∧ ∀ z, q.eval z = 0 → q.eval (T z) = 0 := by
  set S₀ := Algebra.adjoin (⊥ : Subfield F) ({x₀} : Set F) with hS₀
  have hfix : ∀ a ∈ S₀, T (ι a) = ι a := by
    intro a ha
    let E := RingHom.eqLocusField ((T : A →+* A).comp ι) ι
    have hE : a ∈ E := by
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.1 hx]
        exact hT
      | algebraMap r => exact (bot_le : (⊥ : Subfield F) ≤ E) r.2
      | add x y _ _ hx hy => exact E.add_mem hx hy
      | mul x y _ _ hx hy => exact E.mul_mem hx hy
    exact hE
  obtain ⟨q, hq0, hq⟩ := hy
  let j : S₀ →+* A := ι.comp (algebraMap S₀ F)
  have hj : (T : A →+* A).comp j = j := RingHom.ext fun a => hfix a.1 a.2
  refine ⟨q.map j, (Polynomial.map_ne_zero_iff (f := j) (ι.injective.comp Subtype.val_injective)).2 hq0, ?_, ?_⟩
  · rw [Polynomial.eval_map]
    change Polynomial.eval₂ (ι.comp (algebraMap S₀ F)) (ι y) q = 0
    rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hq, map_zero]
  · intro z hz
    rw [Polynomial.eval_map] at hz ⊢
    rw [← hj]
    have := Polynomial.hom_eval₂ q j (T : A →+* A) z
    rw [hz, map_zero] at this
    exact this.symm

theorem exists_aut_restrict_frobenius {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A]
    (hk : IsAlgClosed k) (ι : F →+* A) (U : RingAut A) (J : Finset F) (Q : ℕ) (hQ : 0 < Q)
    (hJ : Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) = ⊤)
    (hUJ : ∀ y ∈ J, U (ι y) = ι y)
    (hUc : ∀ c : k, U (ι (algebraMap k F c)) = ι (algebraMap k F (c ^ Q))) :
    ∃ s : ConstantPreservingAut₃ k F, ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (c ^ Q) := by
  have hroot : ∀ c : k, ∃ c' : k, c' ^ Q = c := fun c => IsAlgClosed.exists_pow_nat_eq c hQ
  have hUc' : ∀ c : k, ∃ c' : k, U.symm (ι (algebraMap k F c)) = ι (algebraMap k F c') := by
    intro c
    obtain ⟨c', hc'⟩ := hroot c
    refine ⟨c', U.symm_apply_eq.2 ?_⟩
    rw [hUc, hc']
  have hUJ' : ∀ y ∈ J, U.symm (ι y) = ι y := fun y hy => U.symm_apply_eq.2 (hUJ y hy).symm
  have h1 : ∀ a : F, ∃ b, U (ι a) = ι b := by
    have : Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) ≤
        Subfield.comap ((U : A →+* A).comp ι) ι.fieldRange := by
      rw [Subfield.closure_le]
      rintro z (⟨c, rfl⟩ | hz)
      · exact ⟨_, (hUc c).symm⟩
      · exact ⟨z, (hUJ z hz).symm⟩
    rw [hJ] at this
    intro a
    obtain ⟨b, hb⟩ := this (Subfield.mem_top a)
    exact ⟨b, hb.symm⟩
  have h2 : ∀ b : F, ∃ a, U.symm (ι b) = ι a := by
    have : Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) ≤
        Subfield.comap ((U.symm : A →+* A).comp ι) ι.fieldRange := by
      rw [Subfield.closure_le]
      rintro z (⟨c, rfl⟩ | hz)
      · obtain ⟨c', hc'⟩ := hUc' c
        exact ⟨_, hc'.symm⟩
      · exact ⟨z, (hUJ' z hz).symm⟩
    rw [hJ] at this
    intro a
    obtain ⟨b, hb⟩ := this (Subfield.mem_top a)
    exact ⟨b, hb.symm⟩
  choose σf hσf using h1
  choose τf hτf using h2
  let σ : F ≃+* F :=
    { toFun := σf
      invFun := τf
      left_inv := fun a => ι.injective (by rw [← hτf, ← hσf, RingEquiv.symm_apply_apply])
      right_inv := fun b => ι.injective (by rw [← hσf, ← hτf, RingEquiv.apply_symm_apply])
      map_mul' := fun a b => ι.injective (by rw [← hσf, map_mul, map_mul, map_mul, hσf, hσf])
      map_add' := fun a b => ι.injective (by rw [← hσf, map_add, map_add, map_add, hσf, hσf]) }
  have hσc : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (c ^ Q) := fun c =>
    ι.injective (by change ι (σf _) = _; rw [← hσf, hUc])
  have hσs : ∀ c : k, ∃ c' : k, σ.symm (algebraMap k F c) = algebraMap k F c' := by
    intro c
    obtain ⟨c', hc'⟩ := hroot c
    refine ⟨c', σ.symm_apply_eq.2 ?_⟩
    rw [hσc, hc']
  exact ⟨⟨σ, fun c => ⟨c ^ Q, hσc c⟩, hσs⟩, hσc⟩

end PadicSections.G.Mv
