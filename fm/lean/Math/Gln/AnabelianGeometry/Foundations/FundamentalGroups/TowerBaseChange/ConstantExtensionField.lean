import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.BaseExtension

noncomputable section

namespace PadicSections.G
namespace GenBCConsA

open TensorProduct

theorem linearIndependent_pow_iff_transcendental {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) :
    LinearIndependent R (fun i : ℕ => x ^ i) ↔ Transcendental R x := by
  rw [transcendental_iff_injective]
  constructor
  · intro h
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [Polynomial.aeval_eq_sum_range] at hp
    have hz := linearIndependent_iff'.1 h _ _ hp
    ext i
    rw [Polynomial.coeff_zero]
    by_cases hi : i ≤ p.natDegree
    · exact hz i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)
  · intro h
    have := (Polynomial.basisMonomials R).linearIndependent.map'
      (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 h)
    have e : (fun i : ℕ => x ^ i) = (Polynomial.aeval x).toLinearMap ∘ Polynomial.basisMonomials R := by
      funext i
      simp [Polynomial.coe_basisMonomials, Polynomial.aeval_monomial]
    rw [e]
    exact this

theorem transc_map {k Om L F : Type} [Field k] [Field Om] [Field L] [Algebra k L] [Field F]
    [Algebra Om F] [Algebra L F]
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i)))
    {x : L} (hx : Transcendental k x) : Transcendental Om (algebraMap L F x) := by
  rw [← linearIndependent_pow_iff_transcendental] at hx ⊢
  simpa [map_pow] using hli ℕ _ hx

theorem consField (ka Lb A' : Type) [Field ka] [Field Lb] [Algebra ka Lb] [Field A'] [Algebra ka A']
    (hk : IsAlgClosed ka) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra A' F) (_ : Algebra Lb F),
      (∀ c : ka, algebraMap A' F (algebraMap ka A' c) = algebraMap Lb F (algebraMap ka Lb c)) ∧
      (∀ (ι : Type) (b : ι → Lb), LinearIndependent ka b →
        LinearIndependent A' (fun i => algebraMap Lb F (b i))) ∧
      IntermediateField.adjoin A' (Set.range (algebraMap Lb F)) = ⊤ := by
  haveI := hk
  haveI : IsDomain (A' ⊗[ka] Lb) := isDomain_tensorProduct_of_isAlgClosed₂ ka A' Lb
  let F := FractionRing (A' ⊗[ka] Lb)
  let iF : A' ⊗[ka] Lb →+* F := algebraMap _ F
  letI iA : Algebra A' F := inferInstance
  letI iL : Algebra Lb F := RingHom.toAlgebra (iF.comp
    (Algebra.TensorProduct.includeRight : Lb →ₐ[ka] A' ⊗[ka] Lb).toRingHom)
  have hLF : ∀ x : Lb, algebraMap Lb F x = iF ((1 : A') ⊗ₜ x) := fun x => rfl
  have hAF : ∀ a : A', algebraMap A' F a = iF (a ⊗ₜ (1 : Lb)) := fun a => by
    rw [IsScalarTower.algebraMap_apply A' (A' ⊗[ka] Lb) F]; rfl
  refine ⟨F, inferInstance, iA, iL, ?_, ?_, ?_⟩
  · intro c
    rw [hAF, hLF]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  · intro ι b hb
    have h1 : LinearIndependent A' (fun i => (1 : A') ⊗ₜ[ka] b i) :=
      Module.Flat.linearIndependent_one_tmul hb
    exact h1.map' (IsScalarTower.toAlgHom A' (A' ⊗[ka] Lb) F).toLinearMap
      (LinearMap.ker_eq_bot.2 (IsFractionRing.injective (A' ⊗[ka] Lb) F))
  · rw [eq_top_iff]
    intro x _
    obtain ⟨y, z, -, rfl⟩ := IsFractionRing.div_surjective (A := A' ⊗[ka] Lb) x
    have key : ∀ y : A' ⊗[ka] Lb, iF y ∈ IntermediateField.adjoin A' (Set.range (algebraMap Lb F)) := by
      intro y
      induction y with
      | zero => simp
      | tmul a l =>
        have : iF (a ⊗ₜ l) = algebraMap A' F a * algebraMap Lb F l := by
          rw [hAF, hLF, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [this]
        exact mul_mem (IntermediateField.algebraMap_mem _ a)
          (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
      | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'
    exact div_mem (key y) (key z)

end GenBCConsA
end PadicSections.G
