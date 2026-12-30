import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLifts.LocalBaseChange

open NumberField Filter Complex RamanujanSelberg Matrix
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
namespace InfinitePlacesNaturality
variable {M : Model} {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

theorem base (h : GoodFieldModelHypotheses M) [Algebra K E] {φ} {γ : Sys K} (tφ : M.Tr φ γ) (o : RankOne γ) (y : M.Z) (hy : ∀ a, M.gal y (M.ε K a) = M.ε E (algebraMap K E a)) :
    ∃ ψ, M.Tr ψ (res E γ) ∧ ∀ u ∈ M.H E, extend ψ u = extend φ (y⁻¹ * u * y) := by
  have c := (h.rules K).2.2.1.rank φ γ tφ o
  have ⟨⟨wr, ok⟩, fin⟩ := h.base K E γ ((M.aut K γ).2 ⟨φ, tφ⟩).1 (.inr o) (.inr o)
  have m : ∀ u ∈ M.H E, y⁻¹ * u * y ∈ M.H K := fun u hu => (M.mem K _).2 fun a => by
    simp only [map_mul, AlgEquiv.mul_apply, hy, (M.mem E u).1 hu]
    simp [← hy]
  have c' : Automorphic.IsChar 1 fun u : M.H E => φ ⟨_, m u u.2⟩ := c.comp (((MulAut.conj y).symm.toMonoidHom.comp (M.H E).subtype).codRestrict _ fun u => m u u.2)
    (Continuous.subtype_mk (show Continuous fun u : M.H E => y⁻¹ * u * y by fun_prop) _)
  obtain ⟨δ, tδ⟩ := M.sys E ⟨_, c'.continuous⟩ 1 c' (.inr rfl)
  have e : ∀ u ∈ M.H E, extend (⟨_, c'.continuous⟩ : C(M.H E, ℂ)) u = extend φ (y⁻¹ * u * y) := fun u hu => by
    simp only [extend, hu, m _ hu, dite_true, ContinuousMap.coe_mk]
  refine ⟨_, ((h.rules E).2.2.1.congr _ _ _ tδ).2 (ae_of_fam M h ((M.aut E δ).2 ⟨_, tδ⟩).1 wr tδ.2.2 ok fun p t g hg => ?_), e⟩
  obtain ⟨x, hx⟩ := ((h.rules E).2.2.2 p).1.ex t
  rw [fin p t g hg, h.well E _ _ tδ, h.well K _ _ tφ, ((h.rules E).2.2.2 p).1.eq x t _ g hx tδ.1.choose_spec.map_conj, ((h.rules K).2.2.2 p).1.eq (x * y) _ _ g (fun a => by simpa [hy] using hx _) c.map_conj,
    e _ ((((h.rules E).2.2.2 p).1.mem x t g hx).2 hg)]
  congr 1; group

theorem mem_of {H : Subgroup M.Z} {φ : H → ℂ} {u z ζ} (e : extend φ u = ex z ζ) : u ∈ H := by
  by_contra n
  simpa [← e, extend, n] using s_ex.norm z ζ

end InfinitePlacesNaturality
open GeneralLinearForms.GoodFieldModel.InfinitePlacesNaturality

theorem s_nat (M : Model) (P : RealPlace M) (h : GoodFieldModelHypotheses M) : P.Natural := by
  have wl := s_weil
  refine ⟨fun K E _ _ _ _ g x y e => ?_, fun K _ _ x w => ?_⟩
  · obtain ⟨s, κ, inj, -, c, l, l'⟩ := wl.2.2 K E
    obtain ⟨χ, t, -⟩ := (h.rules K).2.2.1.chr κ c
    let := g.toAlgebra
    obtain ⟨ψ, t', eψ⟩ := base (E := E) h t (.of_forall fun _ => rfl) (x⁻¹ * y) fun a => by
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

end GeneralLinearForms.GoodFieldModel
