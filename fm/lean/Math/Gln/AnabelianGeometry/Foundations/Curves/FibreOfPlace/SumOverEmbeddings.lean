import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreOfPlace.FixedFieldPowers
import Gln.AnabelianGeometry.Foundations.Curves.FibreOfPlace.Multiplicity

noncomputable section

open Classical

namespace PadicSections.G.FibreSumOverEmbeddings

open PadicSections.B PadicSections.V

variable {K F L N : Type} [Field K] [Field F] [Field L] [Field N] [Algebra K F] [Algebra K L]
  [Algebra K N] [Algebra F L] [Algebra F N] [Algebra L N] [IsScalarTower K F L] [IsScalarTower K F N]
  [IsScalarTower K L N] [IsScalarTower F L N]

theorem count_aux {α : Type} [Fintype α] (P : α → Prop) (d : ℕ) :
    ((d * Nat.card {a // P a} : ℕ) : ℤ) = ∑ p : α × Fin d, if P p.1 then (1 : ℤ) else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  have h : ∀ x : α, (∑ _y : Fin d, if P x then (1 : ℤ) else 0) = if P x then (d : ℤ) else 0 := by
    intro x
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]

theorem fibre_sum_over_embeddings_tower [IsAlgClosed K] (hF : IsFunField K F) [FiniteDimensional F L] [FiniteDimensional F N]
    [Normal F N] :
    ∃ (n r : ℕ) (σ : Fin n → L →ₐ[K] N), IsFunField K N ∧
      (∀ i, (σ i).comp (IsScalarTower.toAlgHom K F L) = IsScalarTower.toAlgHom K F N) ∧
      (∀ g : N ≃ₐ[K] N, (∀ z, g (IsScalarTower.toAlgHom K F N z) = IsScalarTower.toAlgHom K F N z) →
        ∃ π : Equiv.Perm (Fin n), ∀ i z, g (σ i z) = σ (π i) z) ∧
      (∀ z : N, (∀ g : N ≃ₐ[K] N, (∀ y, g (IsScalarTower.toAlgHom K F N y) = IsScalarTower.toAlgHom K F N y) →
        g z = z) → z ^ ringExpChar K ^ r ∈ (IsScalarTower.toAlgHom K F N).range) ∧
      ∀ (U : HPlace K N) (V : HPlace K F) (D : HDiv K L) (Q : Fin n → HPlace K L),
        U.1.comap (IsScalarTower.toAlgHom K F N).toRingHom = V.1 →
        ZarhinThetaJacobians.IsDivisorPullback₂ (IsScalarTower.toAlgHom K F L) (Finsupp.single V 1) D →
        (∀ i, U.1.comap (σ i).toRingHom = (Q i).1) → D = ∑ i, Finsupp.single (Q i) 1 := by
  let Hm := L →ₐ[F] N
  have : Finite Hm := inferInstance
  let _ : Fintype Hm := Fintype.ofFinite Hm
  let d := Field.finInsepDegree F L
  let φ : Fin (Nat.card Hm * d) ≃ Hm × Fin d :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Finite.equivFin Hm).symm (Equiv.refl _))
  let σ : Fin (Nat.card Hm * d) → L →ₐ[K] N := fun i => (φ i).1.restrictScalars K
  have hN : IsFunField K N := (PadicSections.G.sum_ramificationIdx_places_eq_finrank K F N hF inferInstance).1
  have : ExpChar K (ringExpChar K) := inferInstance
  have : ExpChar F (ringExpChar K) := expChar_of_injective_algebraMap (algebraMap K F).injective _
  obtain ⟨r, hr⟩ := PadicSections.G.FibreFixedFieldPowers.fix_pow (F := F) (N := N) (ringExpChar K)
  refine ⟨Nat.card Hm * d, r, σ, hN, ?_, ?_, ?_, ?_⟩
  · intro i
    ext x
    exact (φ i).1.commutes x
  · intro g hg
    let gF : N ≃ₐ[F] N := { g.toRingEquiv with commutes' := fun c => hg c }
    let gp : Hm ≃ Hm :=
      { toFun := fun τ => gF.toAlgHom.comp τ
        invFun := fun τ => gF.symm.toAlgHom.comp τ
        left_inv := fun τ => by ext x; simp
        right_inv := fun τ => by ext x; simp }
    refine ⟨φ.trans ((Equiv.prodCongr gp (Equiv.refl _)).trans φ.symm), fun i z => ?_⟩
    simp [σ, gp, gF]
  · intro z hz
    have hz' : ∀ g : N ≃ₐ[F] N, g z = z := fun g =>
      hz (g.restrictScalars K) (fun y => g.commutes y)
    obtain ⟨c, hc⟩ := hr z hz'
    exact ⟨c, hc⟩
  · intro U V D Q hUV hD hQ
    ext W
    rw [PadicSections.G.FibrePlaceMultiplicity.multiplicity_eq_finInsepDegree_mul_card hF U V hUV D hD W, Finsupp.finsetSum_apply]
    have hterm : ∀ i, (Finsupp.single (Q i) (1 : ℤ)) W =
        if U.1.comap (φ i).1.toRingHom = W.1 then 1 else 0 := by
      intro i
      rw [Finsupp.single_apply]
      have : (Q i = W) ↔ U.1.comap (φ i).1.toRingHom = W.1 := by
        constructor
        · intro h
          rw [← h]
          exact hQ i
        · intro h
          exact Subtype.ext ((hQ i).symm.trans h)
      simp only [this]
    simp_rw [hterm]
    rw [Fintype.sum_equiv φ _ (fun p => if U.1.comap p.1.toRingHom = W.1 then (1 : ℤ) else 0)
      (fun i => rfl)]
    exact count_aux (fun τ : Hm => U.1.comap τ.toRingHom = W.1) d

end PadicSections.G.FibreSumOverEmbeddings
