import Gln.AnabelianGeometry.ReciprocityLaw.EntirenessStatement
import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal
import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.PartialLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
open NumberField Filter

variable {L : Type} [Field L] [NumberField L] {ℓ N : ℕ} [Fact ℓ.Prime]
  {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[ℓ]} {ι : PadicAlgCl ℓ ≃+* ℂ}

namespace Partial

open Classical in
theorem isInverseFactor_weilDeligne (x : WeilDeligneTheory.Pt) {n : ℕ} (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) :
    IsInverseFactor V.InverseLFactor₂ := by
  have h (a : WeilDeligneTheory.IrrF x) : IsInverseFactor ((WeilDeligneTheory.locOf x).Linv a) := by
    change IsInverseFactor fun s =>
      if WeilDeligneTheory.IsUnramifiedIrreducible a.1 then 1 - a.1.1 (WeilDeligneTheory.Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 : ℂ) / 2)) else 1
    split_ifs
    exacts [(IsInverseFactor.one_sub_mul_cpow (WeilDeligneTheory.weil.phi x).2.2.1 _).comp_add _, .one]
  rw [← funext (WeilDeligneTheory.P.par_L V)]
  exact IsInverseFactor.multiset_prod V.par fun a => (h a.1).comp_add a.2

theorem isInverseFactor_linv {n : ℕ} {R : GaloisGroup L →* GL (Fin n) (PadicAlgCl ℓ)}
    {D : ArithmeticGeometry.Field.Factors L} {w : ℤ} (h : ArithmeticGeometry.Field.IsSerreFactors ι R D w) (v : Place L) :
    IsInverseFactor (D.linv v) := by
  obtain ⟨k, _, σ, θ, hθ⟩ := exists_subfield L CharactersWithLocalConditions.Qb (AlgebraicClosure.isAlgebraic ℚ)
  obtain ⟨⟨V, hV⟩, hD⟩ := h.2 k σ θ hθ v
  rw [(hD V hV).1]
  exact isInverseFactor_weilDeligne (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)) _

theorem isInverseFactor_gamma (D : ArithmeticGeometry.Field.Factors L) (w : ℤ) :
    IsInverseFactor fun s => (D.gamma w s)⁻¹ := by
  simp only [ArithmeticGeometry.Field.Factors.gamma, mul_inv, ← Finset.prod_inv_distrib, ← Multiset.prod_map_inv,
    ← inv_pow]
  have real := IsInverseFactor.gammaℝ
  have complex := IsInverseFactor.gammaℂ
  exact .mul (.prod _ fun _ => .mul (((real.comp_sub _).pow _).mul
    (((real.comp_add 1).comp_sub _).pow _)) (.multiset_prod _ fun _ => complex.comp_sub _))
    (.prod _ fun _ => .multiset_prod _ fun _ => complex.comp_sub _)

theorem constituent_eq_one (F : SerreFactors ρ ι) {τ : GaloisGroup L} (hτ : ρ τ = 1) (i : Fin F.r) :
    F.R i τ = 1 := by
  have h (σ) := F.charpoly σ⁻¹
  simp only [inv_inv] at h
  refine eq_one_of_charpoly (R := F.R) (fun g => ?_) (F.irreducible i)
  rw [← h, ← h]
  simp only [matrixOver, map_inv, map_mul, hτ, mul_one]

theorem exists_eulerPolynomial (F : SerreFactors ρ ι) {v : Place L} (hv : UnramifiedAt ρ v)
    (hℓ : (ℓ : 𝓞 L) ∉ v.asIdeal) :
    ∃ Q, HasEulerPolynomial ρ v Q ∧ ∀ s, eulerFactor ι v Q s = (∏ i, (F.D i).linv v s)⁻¹ := by
  obtain ⟨σ, hσ⟩ := Galois.exists_isFrobenius v
  refine ⟨_, hasEulerPolynomial hv hσ, fun s => ?_⟩
  obtain ⟨𝔓, prime, above, hσ⟩ := hσ
  rw [eulerFactor_eq ι v (F.charpoly σ), inv_inj]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨Q, hQ, hD⟩ := (F.factors i).1.away v hℓ
  obtain ⟨keeps, rfl⟩ := hQ 𝔓 (.of_liesOver_isMaximal 𝔓 v.asIdeal) above σ hσ
  rw [hD, charpoly_restrict_of_eq_top _ keeps]
  refine Submodule.eq_top_iff'.2 fun x τ hτ => ?_
  rw [constituent_eq_one F (hv τ ⟨𝔓, prime, above, hτ⟩), Units.val_one, Matrix.one_mulVec]

end Partial

open Partial in
theorem hasEntirePartialLFunction (hρ : ∀ᶠ v in cofinite, UnramifiedAt ρ v)
    (h : HasEntireLFunction ρ ι) : HasEntirePartialLFunction ρ ι := by
  obtain ⟨F, Λ, c, hΛ, h⟩ := h
  simp only [Finset.prod_inv_distrib] at h
  refine hasEntirePartialLFunction_of ι (P := fun v s => ∏ i, (F.D i).linv v s)
    (Γ := fun s => ∏ i, (F.D i).gamma (F.w i) s)
    (fun v => .prod _ fun i => isInverseFactor_linv (F.factors i) v) ?_ hΛ h ?_
  · simp only [← Finset.prod_inv_distrib]
    exact .prod _ fun i => isInverseFactor_gamma _ _
  · filter_upwards [hρ, eventually_natCast_notMem L ℓ] with v using exists_eulerPolynomial F

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
