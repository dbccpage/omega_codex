import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.FundamentalEquality

noncomputable section

open Classical

namespace PadicSections.G.EmbeddingLiftCount

open PadicSections.B PadicSections.V

theorem card_of_fibers {A B : Type} [Finite A] (f : A → B) (hf : Function.Surjective f) (c : ℕ)
    (hc : ∀ b, Nat.card {a // f a = b} = c) : Nat.card A = Nat.card B * c := by
  have : Finite B := Finite.of_surjective f hf
  have := Fintype.ofFinite B
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

theorem card_aut (F N : Type) [Field F] [Field N] [Algebra F N] [Normal F N] [FiniteDimensional F N] :
    Nat.card (N ≃ₐ[F] N) = Field.finSepDegree F N := by
  rw [Field.finSepDegree_eq_of_isAlgClosed F N (AlgebraicClosure N)]
  exact (Nat.card_congr (Normal.algHomEquivAut F (AlgebraicClosure N) N)).symm

theorem ram_uniq {k F N : Type} [Field k] [Field F] [Field N] [Algebra k F] [Algebra k N]
    [Algebra F N] {q : HPlace k F} {V : HPlace k N} (hq : ∃ t : F, IsUnif q t)
    (hV : ∃ t : N, IsUnif V t) {a b : ℕ} (ha : LiesOverWithRamificationIndex V q a) (hb : LiesOverWithRamificationIndex V q b) : a = b := by
  obtain ⟨t, ht⟩ := hq
  obtain ⟨π, hπ⟩ := hV
  have h1 := ha.2 t π ht hπ
  rw [hb.2 t π ht hπ] at h1
  have := PadicSections.G.PlaceRestriction₂.exp_inj hπ (n := (b : ℤ)) (n' := (a : ℤ))
    (by rw [zpow_natCast, zpow_natCast]; exact h1)
  exact_mod_cast this.symm

variable {F E N : Type} [Field F] [Field E] [Field N] [Algebra F E] [Algebra F N] [Algebra E N]
  [IsScalarTower F E N]

theorem lift_emb [Normal F N] [FiniteDimensional F N] (τ : E →ₐ[F] N) :
    ∃ g : N ≃ₐ[F] N, (g : N →ₐ[F] N).comp (IsScalarTower.toAlgHom F E N) = τ := by
  let σ : N →ₐ[F] N := τ.liftNormal N
  refine ⟨AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ), ?_⟩
  ext x
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  exact AlgHom.liftNormal_commutes τ N x

theorem card_lift [Normal F N] [FiniteDimensional F N] (τ : E →ₐ[F] N) :
    Nat.card {g : N ≃ₐ[F] N // (g : N →ₐ[F] N).comp (IsScalarTower.toAlgHom F E N) = τ} =
      Nat.card (N ≃ₐ[E] N) := by
  obtain ⟨g₀, hg₀⟩ := lift_emb τ
  have hg₀x : ∀ x : E, g₀ (algebraMap E N x) = τ x := fun x => by
    rw [← hg₀]; rfl
  symm
  apply Nat.card_congr
  refine
    { toFun := fun h => ⟨g₀ * h.restrictScalars F, ?_⟩
      invFun := fun g => AlgEquiv.ofRingEquiv (f := ((g₀⁻¹ * g.1 : N ≃ₐ[F] N) : N ≃+* N)) ?_
      left_inv := fun h => by ext x; simp
      right_inv := fun g => by ext x; simp }
  · ext x
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom,
      AlgEquiv.mul_apply, AlgEquiv.coe_restrictScalars, AlgEquiv.commutes]
    exact hg₀x x
  · intro x
    have h1 : g.1 (algebraMap E N x) = τ x := by
      have := congrArg (fun φ : E →ₐ[F] N => φ x) g.2
      simpa using this
    simp only [AlgEquiv.coe_ringEquiv, AlgEquiv.mul_apply, h1]
    rw [← hg₀x]
    exact g₀.symm_apply_apply _

end PadicSections.G.EmbeddingLiftCount
