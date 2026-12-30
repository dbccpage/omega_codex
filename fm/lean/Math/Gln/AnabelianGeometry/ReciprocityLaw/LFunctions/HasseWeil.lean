import Gln.AnabelianGeometry.ReciprocityLaw.EntirenessStatement
import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.FiniteProducts
import Gln.AnabelianGeometry.ReciprocityLaw.ProofDefs
import Gln.Results.Clauses.EllipticCurves.Modularity.IrreducibilityLemmas
import Gln.Results.Clauses.AbelianVarieties.AbstractNumberField.Statement
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.LocalFactors

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions

variable {L : Type} [Field L] [NumberField L] {ℓ N : ℕ} [Fact ℓ.Prime]

namespace HasseWeil

def IsEntireCompletion (D : ArithmeticGeometry.Field.Factors L) (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧ ∀ s : ℂ, 3 / 2 < s.re →
    ∃ z, HasProd (fun v : Place L => (D.linv v s)⁻¹) z ∧ Λ s = D.gamma 1 s * z

theorem exists_hasProd {D : ArithmeticGeometry.Field.Factors L}
    (h : ArithmeticGeometry.Field.IsAnalytic (fun v z => D.linv v (z + (1 : ℤ) / 2)) 0 N) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : Place L => (D.linv v s)⁻¹) (f s) := by
  obtain ⟨f, hf, -, -, -, h, -⟩ := h.finite
  refine ⟨fun s => f (s - 1 / 2), hf.comp (differentiable_id.sub_const _), fun s hs => ?_⟩
  simpa only [Int.cast_one, sub_add_cancel, pow_zero, div_one]
    using h (s - 1 / 2) (by simp; linarith)

theorem conductor_ne_zero {D : ArithmeticGeometry.Field.Factors L} {C : ℝ} {η : ℂ} {Λ : ℂ → ℂ}
    (h : ArithmeticGeometry.Field.IsCompleted D 1 0 C η Λ) {z : ℂ} (hΛ : Λ 2 = (C : ℂ) ^ ((2 - 1 / 2) / 2 : ℂ) * z) :
    (C : ℂ) ≠ 0 := fun hC => by
  have := h.zeros 2 (by rw [hΛ, hC, Complex.zero_cpow (by norm_num), zero_mul])
  norm_num at this

theorem exists_isEntireCompletion {k : CharactersWithLocalConditions.Fld} [NumberField k] (e : k ≃+* L)
    {D : ArithmeticGeometry.Field.Factors L} {C : ℝ} {η : ℂ} {Λ : ℂ → ℂ} {m : ℕ} (symm : D.Symmetric 1)
    (h : ArithmeticGeometry.Field.IsCompleted D 1 0 C η Λ) (gamma : ∀ s, D.gamma 1 s = Complex.Gammaℂ s ^ m)
    (analytic : ArithmeticGeometry.Field.IsAnalytic (fun v z => D.linv v (z + (1 : ℤ) / 2)) 0 N) :
    ∃ Λ', IsEntireCompletion D Λ' := by
  obtain ⟨f, hf, hprod⟩ := exists_hasProd analytic
  obtain ⟨hΛ, heq⟩ := ArithmeticGeometry.Elliptic.completed_eq (n := m)
    ((ArithmeticGeometry.Field.LocalFactorTransport.along_isCompleted e D 1 symm 0 C η Λ).2 h)
    (by rwa [ArithmeticGeometry.Field.LocalFactorTransport.along_gamma e D 1 symm]) hf
    fun s hs => (Equiv.hasProd_iff (AutomorphicRepresentationsGL.plE e).symm).2 (hprod s hs)
  have hC := conductor_ne_zero h ((heq 2 (by norm_num)).trans (mul_assoc _ _ _))
  have hpow (s : ℂ) : (C : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.2 (.inl hC)
  refine ⟨fun s => Λ s / (C : ℂ) ^ ((s - 1 / 2) / 2),
    hΛ.div (((differentiable_id.sub_const _).div_const _).const_cpow (.inl hC)) fun _ => hpow _,
    fun s hs => ⟨f s, hprod s hs, (div_eq_iff (hpow _)).2 ?_⟩⟩
  rw [heq s (by linarith), gamma]
  ring

theorem exists_factors (item : ArithmeticGeometry.Field.AbelianVarieties) (published : AbelianCuspForms.CitedAbelianVarietyFacts)
    (ι : PadicAlgCl ℓ ≃+* ℂ) {P : AbelianCuspForms.Pair L (PadicAlgCl ℓ)} {d : ℕ} {t : AbelianCuspForms.Rep L ℓ N}
    (ht : AbelianCuspForms.Constituent P.A P.φ d t) :
    ArithmeticGeometry.IsIrreducible (ArithmeticGeometry.dual t.toMonoidHom) ∧ ∃ D,
      ArithmeticGeometry.Field.IsSerreFactors ι (ArithmeticGeometry.dual t.toMonoidHom) D 1 ∧
      (∃ C η Λ, ArithmeticGeometry.Field.IsCompleted D 1 0 C η Λ) ∧ ∃ Λ, IsEntireCompletion D Λ := by
  have localLanglands : LocalCorrespondence.LLC := item.1.1.1.2.1
  obtain ⟨a, ε, r, datum⟩ := localLanglands.2.2.1
  obtain ⟨k, _, ⟨e⟩⟩ := (item.1.2.2 a ε r datum L).1.1
  let P' : AbelianCuspForms.Pair L ℂ := ArithmeticGeometry.AbelianModularity.conjugate P (ι.toRingHom.comp P.E.subtype)
  have ht' : AbelianCuspForms.Constituent P'.A (fun x => ι.symm (P'.φ x)) d t := by
    change AbelianCuspForms.Constituent P.A (fun x => ι.symm (ι (P.φ x))) d t
    simpa only [RingEquiv.symm_apply_apply] using ht
  obtain ⟨-, n, ψ, ⟨cuspidal, D, hD, hP⟩, -⟩ := (item.2.2 a ε r datum L).2.2.1 published P'
  obtain ⟨d', -, unique, galois⟩ := hP ℓ ι
  obtain ⟨rfl, rfl⟩ := unique N d t ht'
  have factors := ((galois t ht').factors D).2 rfl
  obtain ⟨C, η, Λ, completed⟩ := hD.main.completed
  obtain ⟨m, -, gamma⟩ := hD.gamma
  exact ⟨(galois t ht').cuspidal.2 cuspidal, D, factors, ⟨C, η, Λ, completed⟩,
    exists_isEntireCompletion e factors.1.symm completed gamma hD.main.analytic⟩

theorem charpoly_dual (t : AbelianCuspForms.Rep L ℓ N) (σ : GaloisGroup L) :
    (ArithmeticGeometry.dual t.toMonoidHom σ⁻¹).val.charpoly = (t σ).val.charpoly := by
  change ((t σ⁻¹)⁻¹).val.transpose.charpoly = _
  rw [map_inv, inv_inv, Matrix.charpoly_transpose]

end HasseWeil

open HasseWeil in
theorem satisfiesHasseWeil_of (item : ArithmeticGeometry.Field.AbelianVarieties) (published : AbelianCuspForms.CitedAbelianVarietyFacts)
    {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]} (h : IsAbelian ρ) (ι : PadicAlgCl ℓ ≃+* ℂ) :
    SatisfiesHasseWeil ρ ι := by
  obtain ⟨r, P, n, d, t, ht, hρ⟩ := h
  have key (i) := exists_factors item published ι (ht i)
  choose D factors completed using fun i => (key i).2
  obtain ⟨Λ, hΛ⟩ := exists_entire_prod (c := 3 / 2) (fun i v s => ((D i).linv v s)⁻¹)
    (fun i => (D i).gamma 1) fun i => (completed i).2
  exact ⟨{ r, n, D, factors
           R := fun i => ArithmeticGeometry.dual (t i).toMonoidHom
           w := fun _ => 1
           irreducible := fun i => (key i).1
           charpoly := fun σ =>
             (hρ σ).trans (Finset.prod_congr rfl fun i _ => (charpoly_dual (t i) σ).symm) },
    ⟨Λ, 3 / 2, hΛ⟩, fun i => ⟨rfl, (completed i).1⟩⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
