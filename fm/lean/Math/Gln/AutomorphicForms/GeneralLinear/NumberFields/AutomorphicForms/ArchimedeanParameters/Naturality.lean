import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.CharacterRestriction
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Exponents

open NumberField Filter Complex RamanujanSelberg Matrix
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
namespace ArchimedeanNaturality
variable {M : Model} {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

theorem ae (h : AsaiModelHypotheses M) {γ δ : Sys K} (a : IsWeaklyAutomorphic γ) (b : IsWeaklyAutomorphic δ) (e : ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, M.fam t γ g = M.fam t δ g) : γ =ᶠ[cofinite] δ := by
  obtain ⟨Y, hY, s⟩ := h.sph K γ a
  obtain ⟨Y', hY', -⟩ := (h.rules K).1.full δ b
  filter_upwards [hY.2, hY'.2] with v c c'
  obtain ⟨p, t, ht⟩ := (h.named K).1 v
  have l := ((h.rules K).1.sat Y γ hY).2 v
  exact (l _ c).symm.trans (l _ ((s p t v ht _).2 fun g hg j d => (e p t g hg).trans (h.good K Y' δ hY' p t v _ ht c' g hg j d)))

theorem base (h : AsaiModelHypotheses M) [Algebra K E] {φ} {γ : Sys K} (tφ : M.Tr φ γ) (y : M.Z) (hy : ∀ a, M.gal y (M.ε K a) = M.ε E (algebraMap K E a)) :
    ∃ ψ, M.Tr ψ (res E γ) ∧ ∀ u ∈ M.H E, extend ψ u = extend φ (y⁻¹ * u * y) := by
  obtain ⟨d, c⟩ := tφ.1
  have wa := (M.aut K γ).2 ⟨φ, tφ⟩
  have m : ∀ u ∈ M.H E, y⁻¹ * u * y ∈ M.H K := fun u hu => (M.mem K _).2 fun a => by
    simp only [map_mul, AlgEquiv.mul_apply, hy, (M.mem E u).1 hu]
    simp [← hy]
  have c' : Automorphic.IsChar d fun u : M.H E => φ ⟨_, m u u.2⟩ := c.comp (((MulAut.conj y).symm.toMonoidHom.comp (M.H E).subtype).codRestrict _ fun u => m u u.2)
    (Continuous.subtype_mk (show Continuous fun u : M.H E => y⁻¹ * u * y by fun_prop) _)
  obtain ⟨δ, tδ⟩ := M.sys E ⟨_, c'.continuous⟩ d c'
  have e : ∀ u ∈ M.H E, extend (⟨_, c'.continuous⟩ : C(M.H E, ℂ)) u = extend φ (y⁻¹ * u * y) := fun u hu => by
    simp only [extend, hu, m _ hu, dite_true, ContinuousMap.coe_mk]
  refine ⟨_, ((h.rules E).2.2.1.congr _ _ _ tδ).2 (ae h ((M.aut E δ).2 ⟨_, tδ⟩) (h.base K E γ wa).1 fun p t g hg => ?_), e⟩
  obtain ⟨x, hx⟩ := Rules.ex M E p t
  rw [(h.base K E γ wa).2 p t g hg, h.well E _ _ tδ, h.well K _ _ tφ, Rules.eq hx c'.map_conj, Rules.eq (x := x * y) (fun a => by simpa [hy] using hx _) c.map_conj,
    e _ ((Rules.mem hx g).2 hg)]
  congr 1; group

theorem mem_of {H : Subgroup M.Z} {φ : H → ℂ} {u z ζ} (e : extend φ u = ex z ζ) : u ∈ H := by
  by_contra n
  simpa [← e, extend, n] using s_ex.norm z ζ

end ArchimedeanNaturality
open ArchimedeanNaturality

theorem s_nat : St_nat := fun wl M P h => by
  refine ⟨fun K E _ _ _ _ g x y e => ?_, fun K _ _ x w => ?_⟩
  · obtain ⟨s, κ, inj, -, c, l, l'⟩ := wl.2.2 K E
    obtain ⟨χ, t, -⟩ := (h.rules K).2.2.1.chr κ c
    let := g.toAlgebra
    obtain ⟨ψ, t', eψ⟩ := base (E := E) h t (x⁻¹ * y) fun a => by
      rw [map_mul, AlgEquiv.mul_apply, ← e, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    refine inj (s_ex.inj (funext fun ζ => ?_))
    have a := P.named K χ _ _ t l y ζ
    have b := P.named E ψ _ _ t' (l' g) x ζ
    simp only [tx, Multiset.map_singleton, Multiset.sum_singleton] at a b
    rw [← a, ← b, eψ _ (mem_of b)]
    congr 1; group
  · obtain ⟨s, κ, inj, cj, c, l, -⟩ := wl.2.2 K K
    obtain ⟨χ, t, -⟩ := (h.rules K).2.2.1.chr κ c
    have a := P.named K χ _ _ t l
    simp only [tx, Multiset.map_singleton, Multiset.sum_singleton] at a
    unfold ac
    split_ifs with o
    · refine inj (s_ex.inj (funext fun ζ => ?_))
      rw [← a, show (P.ι w * x)⁻¹ * P.ι (eW ζ) * (P.ι w * x) = x⁻¹ * P.ι (w⁻¹ * eW ζ * w) * x by simp [mul_assoc], (wl.2.1 w ζ o).2.1, a]
      refine Eq.trans ?_ (congrArg (ex · ζ) (cj _).symm)
      simp [ex]
    · obtain ⟨ζ, rfl⟩ := (wl.1 w).1 o
      exact congrArg _ (QuotientGroup.eq.2 (mul_assoc _ _ x ▸ mem_of (a x ζ))).symm

end GeneralLinearForms.Twisted
