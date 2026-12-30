import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.AdelicCoordinates
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.KroneckerKernel.CyclicPower
noncomputable section
open Function Matrix
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.K
open Kron ArtinAllFields.Cx
variable {p d d₀ : ℕ} [Fact p.Prime] {E K L G : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Field L] [NumberField L] [Group G]
  [MulSemiringAction G L] {σ : G}

theorem exists_normal [Algebra K L] (o : orderOf σ = p) (h : IsFixed (algebraMap K L) (Subgroup.zpowers σ)) :
    ∃ β : L ≃ₗ[K] (ZMod p → K), (∀ x k, β (σ • x) (k + 1) = β x k) ∧ β 1 = 1 ∧ ∀ x, Algebra.trace K L x = ∑ k, β x k := by
  have : Finite (Subgroup.zpowers σ) := Nat.finite_of_card_ne_zero (by simp [Nat.card_zpowers, o, NeZero.ne p])
  have g : IsGaloisGroup (Subgroup.zpowers σ) K L :=
    ⟨h.faithful, ⟨fun τ a x => by rw [Algebra.smul_def, Algebra.smul_def, smul_mul', (h.range _).1 ⟨a, rfl⟩]⟩, ⟨fun x => (h.range x).2⟩⟩
  have := g.isGalois
  obtain ⟨m, m1⟩ : ∃ m : Multiplicative (ZMod p) ≃* Gal(L/K), ∀ x, m (.ofAdd 1) x = σ • x :=
    ⟨(zmodMulEquivOfGenerator (g := (⟨σ, Subgroup.mem_zpowers σ⟩ : Subgroup.zpowers σ)) (by rintro ⟨_, n, rfl⟩; exact ⟨n, rfl⟩)
      ((Nat.card_zpowers σ).trans o)).trans (IsGaloisGroup.mulEquivAlgEquiv _ K L), by simp⟩
  obtain ⟨B, hB⟩ : ∃ B : Module.Basis (ZMod p) K L, ∀ k, B k = m (.ofAdd k) (IsGalois.normalBasis K L 1) :=
    ⟨(IsGalois.normalBasis K L).reindex (Multiplicative.ofAdd.trans m.toEquiv).symm, fun k => (Module.Basis.reindex_apply ..).trans (IsGalois.normalBasis_apply _)⟩
  generalize IsGalois.normalBasis K L 1 = θ at hB
  have tr (k) : Algebra.trace K L (B k) = Algebra.trace K L θ := by rw [hB, Algebra.trace_eq_of_algEquiv]
  have ne : Algebra.trace K L θ ≠ 0 := fun z => Algebra.trace_ne_zero K L (B.ext fun k => (tr k).trans z)
  obtain ⟨C, hC⟩ : ∃ C : Module.Basis (ZMod p) K L, ∀ k, C k = (Algebra.trace K L θ)⁻¹ • B k :=
    ⟨B.unitsSMul fun _ => (Units.mk0 _ ne)⁻¹, fun _ => Module.Basis.unitsSMul_apply _⟩
  have sh (k) : m (.ofAdd 1) (C k) = C (k + 1) := by rw [add_comm]; simp [hC, hB, ofAdd_add, Algebra.smul_def]
  refine ⟨C.equivFun, fun x k => ?_, C.equivFun.eq_symm_apply.1 ?_, fun x => ?_⟩
  · rw [← m1]
    exact LinearMap.congr_fun (C.ext (f₁ := C.coord (k + 1) ∘ₗ (m (.ofAdd 1)).toLinearMap) (f₂ := C.coord k) fun l => by simp [sh, Finsupp.single_apply]) x
  · have : ∑ k, B k = algebraMap K L (Algebra.trace K L θ) := by
      rw [trace_eq_sum_automorphisms]; exact Fintype.sum_equiv (Multiplicative.ofAdd.trans m.toEquiv) _ _ hB
    simp [hC, ← Finset.smul_sum, this, Algebra.algebraMap_eq_smul_one, ne]
  · nth_rw 1 [← C.sum_equivFun x]; simp only [map_sum, hC, _root_.map_smul, tr, smul_eq_mul, inv_mul_cancel₀ ne, mul_one]

theorem exists_frame [Algebra E K] [Algebra E L] [SMulCommClass G E L] {i : K →+* L} (hi : ∀ x, i (algebraMap E K x) = algebraMap E L x)
    (o : orderOf σ = p) (h : IsFixed i (Subgroup.zpowers σ)) (b : Module.Basis (Fin d) E L) (b₀ : Module.Basis (Fin d₀) E K) (P : Set (Pl E))
    (J : Type) [Fintype J] [DecidableEq J] : ∃ (e : (J × Fin d₀) × ZMod p ≃ J × Fin d) (ψ : GL (J × Fin d) E), ψ * galoisMatrix b J σ = tau E e * ψ ∧
      (∀ γ, ψ * restrictScalarsGL₂ b (GeneralLinearGroup.map i γ) = dg e (restrictScalarsGL₂ b₀ γ) * ψ) ∧
      ∀ y : J → Af K, act P ψ (RestrictionOfScalars.hom b P fun j => finiteAdeleEmbeddingMap i (y j)) = dl e (RestrictionOfScalars.hom b₀ P y) := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra K L, algebraMap K L = i := ⟨i.toAlgebra, rfl⟩
  have : IsScalarTower E K L := .of_algebraMap_eq fun x => (hi x).symm
  obtain ⟨β, sh, one, tr⟩ := exists_normal o h
  have dd : d = p * d₀ := by
    simpa [Module.finrank_pi_fintype, Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis b₀] using (β.restrictScalars E).finrank_eq
  have e : (J × Fin d₀) × ZMod p ≃ J × Fin d := Fintype.equivOfCardEq (by simp [dd]; ring)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : GL (J × Fin d) E, ∀ k l, sl e k (ψ.val *ᵥ RestrictionOfScalars.co b l) = RestrictionOfScalars.co b₀ fun j => β (l j) k := by
    let f : (J → L) →ₗ[E] J × Fin d → E := .pi fun a =>
      b₀.coord (e.symm a).1.2 ∘ₗ .proj (e.symm a).2 ∘ₗ (β.restrictScalars E).toLinearMap ∘ₗ .proj (e.symm a).1.1
    obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ E, ∀ k l, sl e k (A *ᵥ RestrictionOfScalars.co b l) = RestrictionOfScalars.co b₀ fun j => β (l j) k :=
      ⟨LinearMap.toMatrix' (f ∘ₗ (RestrictionOfScalars.co b).symm.toLinearMap), fun k l => by rw [LinearMap.toMatrix'_mulVec]; funext a; simp [sl, f, RestrictionOfScalars.co_apply]⟩
    refine ⟨((mulVec_injective_iff_isUnit (A := A)).1 ((RestrictionOfScalars.co b).surjective.forall₂.2 fun l l' q => ?_)).unit, hA⟩
    exact congrArg _ (funext fun j => β.injective (funext fun k => congrFun ((RestrictionOfScalars.co b₀).injective ((hA k l).symm.trans (q ▸ hA k l'))) j))
  refine ⟨e, ψ, inv_mul_eq_iff_eq_mul.1 (co_ext b fun l => sl_ext e fun k => ?_), fun γ => co_ext b fun l => sl_ext e fun k => ?_,
    RestrictionOfScalars.eq_of_pt (above K P) (fun t => ?_) (by fun_prop) (continuous_pi fun _ => (continuous_apply _).comp (RestrictionOfScalars.continuous_hom b₀ P))⟩
  · simp only [Units.val_mul, ← mulVec_mulVec, sl_tau, galoisMatrix_mulVec_coordinates, hψ, Pi.smul_apply, sh]
  · simp only [Units.val_mul, ← mulVec_mulVec, sl_mulVec, RestrictionOfScalars.restrictScalarsGL_mulVec_coord, hψ]
    exact congrArg _ (funext fun j => by simp [mulVec, dotProduct, ← Algebra.smul_def])
  · rw [finiteAdeleEmbeddingMap_pt P hi, RestrictionOfScalars.hom_pt, RestrictionOfScalars.hom_pt, act_pt, RestrictionOfScalars.resRat_eq b₀, actRat_res b (t' := (dl e (RestrictionOfScalars.co b₀.traceDual t.1), dl e (RestrictionOfScalars.co b₀ t.2)))]
    · rfl
    · intro l
      rw [dot_sl e, ← Algebra.trace_trace (R := E) (S := K), tr, map_sum]
      simp only [slice_diagonal, hψ, RestrictionOfScalars.co_dot]; simp [dotProduct, ← Algebra.smul_def]
    · exact sl_ext e fun k => by simp [hψ, Algebra.algebraMap_eq_smul_one, one]

end ArtinAllFields.SphereSpectrum.BrauerQuotient.K
