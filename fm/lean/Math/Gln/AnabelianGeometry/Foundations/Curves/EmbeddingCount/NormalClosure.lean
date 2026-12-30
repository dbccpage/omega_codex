import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.Statements
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.FunctionFieldMapFinite

noncomputable section

open Classical

namespace PadicSections.G.NormalExtensionCount

open PadicSections.B PadicSections.V PadicSections.G.ZarhinThetaJacobians PadicSections.G.Statements₇

theorem count_N {k F E Ω : Type} [Field k] [Field F] [Field E] [Field Ω] [Algebra k F] [Algebra k E]
    [Algebra k Ω] [Algebra F E] [Algebra F Ω] [IsScalarTower k F E] [IsScalarTower k F Ω]
    [IsAlgClosed k] [IsAlgClosed Ω] (hF : IsFunField k F) [FiniteDimensional F E]
    (q : HPlace k F) (s : ValuationSubring Ω) (hs : s.comap (algebraMap F Ω) = q.1)
    (W : HPlace k E) (e : ℕ) (hW : LiesOverWithRamificationIndex W q e) :
    Field.finInsepDegree F E * Nat.card {τ : E →ₐ[F] Ω // s.comap τ.toRingHom = W.1} = e := by
  let A := algebraicClosure F Ω
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed F
  have : Normal F A := IsAlgClosure.normal F A
  let τ₀ : E →ₐ[F] A := IsAlgClosed.lift
  letI : Algebra E A := τ₀.toRingHom.toAlgebra
  have : IsScalarTower F E A := IsScalarTower.of_algebraMap_eq (fun x => (τ₀.commutes x).symm)
  let N := IntermediateField.normalClosure F E A
  have : FiniteDimensional F N := inferInstance
  have : IsScalarTower k E N := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply k F E, ← IsScalarTower.algebraMap_apply F E N,
      ← IsScalarTower.algebraMap_apply k F N])
  let ν : N →ₐ[F] Ω := A.val.comp (IntermediateField.val N)
  let U₀ : ValuationSubring N := s.comap ν.toRingHom
  have h0 : U₀.comap (algebraMap F N) = q.1 := by
    rw [← hs]; ext x
    show ν (algebraMap F N x) ∈ s ↔ algebraMap F Ω x ∈ s
    rw [ν.commutes]
  have hc := PadicSections.G.PlacesOverTower.core hF q U₀ h0 W e hW
  rw [← hc]
  congr 1
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun τ' => (⟨ν.comp τ'.1, by
      rw [show s.comap (ν.comp τ'.1).toRingHom = U₀.comap τ'.1.toRingHom from by ext; rfl]
      exact τ'.2⟩ : {τ : E →ₐ[F] Ω // s.comap τ.toRingHom = W.1})) ⟨?_, ?_⟩)
  · intro τ₁ τ₂ h
    apply Subtype.ext
    ext x
    have h1 := congrArg (fun φ : {τ : E →ₐ[F] Ω // s.comap τ.toRingHom = W.1} => φ.1 x) h
    exact h1
  · intro τ
    have hmem : ∀ x, τ.1 x ∈ A.toSubalgebra := fun x =>
      mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom τ.1)
    let τA : E →ₐ[F] A := τ.1.codRestrict A.toSubalgebra hmem
    let τN : E →ₐ[F] N := τA.codRestrict N.toSubalgebra
      (fun x => τA.fieldRange_le_normalClosure ⟨x, rfl⟩)
    have hτ : ν.comp τN = τ.1 := by ext x; rfl
    refine ⟨⟨τN, ?_⟩, Subtype.ext hτ⟩
    show s.comap (ν.comp τN).toRingHom = W.1
    rw [hτ]; exact τ.2

theorem coF_holds : CoF := by
  intro p k F E Ω _ _ _ _ _ _ _ hp hck hk hΩ hF hE a ι₀
  letI : Algebra F E := a.toRingHom.toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (a.commutes c).symm)
  letI : Algebra F Ω := ι₀.toRingHom.toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq (fun c => (ι₀.commutes c).symm)
  have hfin : FiniteDimensional F E := PadicSections.G.FunctionFieldMapFinite.fin_of hF hE
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar F p := ExpChar.prime hp
  obtain ⟨κ, hκ⟩ := finInsepDegree_eq_pow F E p
  refine ⟨κ, fun q s hs => ?_⟩
  have hs' : s.comap (algebraMap F Ω) = q.1 := hs
  obtain ⟨S, e, hS, he, -⟩ := (PadicSections.G.sum_ramificationIdx_places_eq_finrank k F E hF hfin).2 q
  have hD : ∀ W, (∑ V ∈ S, Finsupp.single V (e V : ℤ)) W = if W ∈ S then (e W : ℤ) else 0 := by
    intro W
    rw [Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply]
  refine ⟨∑ V ∈ S, Finsupp.single V (e V : ℤ), ?_, fun W => ?_⟩
  · intro W V t u hWV ht hu
    by_cases hVq : V = q
    · subst hVq
      have hW : W ∈ S := (hS W).2 hWV
      rw [hD, if_pos hW, Finsupp.single_eq_same, zpow_one, zpow_natCast]
      exact (he W hW).2.2 t u ht hu
    · have hW : W ∉ S := by
        intro hW
        apply hVq
        apply Subtype.ext
        rw [← hWV]
        exact (hS W).1 hW
      rw [hD, if_neg hW, Finsupp.single_apply, if_neg (Ne.symm hVq), zpow_zero, zpow_zero]
  · have hcard : Nat.card {τ : E →ₐ[k] Ω // τ.comp a = ι₀ ∧ s.comap τ.toRingHom = W.1} =
        Nat.card {τ : E →ₐ[F] Ω // s.comap τ.toRingHom = W.1} := by
      apply Nat.card_congr
      exact
        { toFun := fun τ => ⟨{ τ.1 with
              commutes' := fun x => by
                have := congrArg (fun φ : F →ₐ[k] Ω => φ x) τ.2.1
                simp only [AlgHom.comp_apply] at this
                exact this }, τ.2.2⟩
          invFun := fun τ => ⟨τ.1.restrictScalars k, by
              ext x
              exact τ.1.commutes x, τ.2⟩
          left_inv := fun τ => by ext; rfl
          right_inv := fun τ => by ext; rfl }
    rw [hcard, hD]
    by_cases hW : W ∈ S
    · rw [if_pos hW, ← hκ, PadicSections.G.NormalExtensionCount.count_N hF q s hs' W (e W) (he W hW).2]
    · rw [if_neg hW]
      have : IsEmpty {τ : E →ₐ[F] Ω // s.comap τ.toRingHom = W.1} := by
        refine ⟨fun τ => hW ((hS W).2 ?_)⟩
        show W.1.comap (algebraMap F E) = q.1
        rw [← τ.2, ← hs']
        ext x
        simp
      rw [Nat.card_of_isEmpty]
      simp

end PadicSections.G.NormalExtensionCount
