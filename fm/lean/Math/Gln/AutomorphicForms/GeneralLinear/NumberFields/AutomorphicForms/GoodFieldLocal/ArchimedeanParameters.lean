import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.InfinitePlacesNaturality

open NumberField Filter Complex RamanujanSelberg
open Automorphic (ind)
open Automorphic.Curve (extend)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top

namespace Arch
theorem mem {M : Model} {P : RealPlace M} (n : P.Natural) (K : Type) [Field K] [NumberField K] (x : M.Z) (w : RealWeilGroup) :
    x⁻¹ * P.ι w * x ∈ M.H K ↔ (Outer w → ComplexEmbedding.IsReal (P.b K x)) := by
  rw [mul_assoc, ← QuotientGroup.eq, ← (P.b K).apply_eq_iff_eq, n.act, ac, eq_comm]
  split_ifs with h
  · simp only [h, true_imp_iff]; rfl
  · simp [h]
end Arch

theorem s_arch : St_arch := fun M P f => by
  have sh := s_shifts
  have n := s_nat M P f
  have key (K : Type) [Field K] [NumberField K] (φ ψ) (γ : Sys K) (hφ : M.Tr φ γ) (hψ : M.Tr ψ γ) (c : M.Z ⧸ M.H K) (w) :
      extend φ (c.out⁻¹ * P.ι w * c.out) = extend ψ (c.out⁻¹ * P.ι w * c.out) := by
    have := Automorphic.Curve.finite_cosets (M.isOpen K)
    let := Fintype.ofFinite (M.Z ⧸ M.H K)
    have T := (f.rules K).2.2.1
    obtain ⟨μ, hμ, cμ⟩ := P.gamma K _ _ (T.mul _ _ _ _ hφ (T.star _ _ hφ))
    have four (a b) (ha : M.Tr a γ) (hb : M.Tr b γ) : ∑ c : M.Z ⧸ M.H K, extend a (c.out⁻¹ * P.ι w * c.out) * star (extend b (c.out⁻¹ * P.ι w * c.out)) = ind (φ * star φ) (P.ι w) := by
      obtain ⟨ν, hν, cν⟩ := P.gamma K _ _ (T.mul _ _ _ _ ha (T.star _ _ hb))
      obtain rfl := (sh K _ _).1 _ cμ cν
      refine Eq.trans ?_ (congrFun (hν.unique hμ) w)
      rw [Automorphic.Curve.ind_eq]
      exact Finset.sum_congr rfl fun c _ => by unfold extend; split_ifs <;> simp
    have z : ∑ c : M.Z ⧸ M.H K, normSq (extend φ (c.out⁻¹ * P.ι w * c.out) - extend ψ (c.out⁻¹ * P.ι w * c.out)) = 0 := by
      rw [← ofReal_eq_zero, ofReal_sum]
      simp only [← mul_conj, starRingEnd_apply, star_sub, mul_sub, sub_mul, Finset.sum_sub_distrib, four, hφ, hψ, sub_self]
    exact sub_eq_zero.1 (normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg _).1 z c (Finset.mem_univ c)))
  let A : ArchFamily := fun {K} _ _ τ γ w => if h : ∃ φ, M.Tr φ γ then extend h.choose (((P.b K).symm τ).out⁻¹ * P.ι w * ((P.b K).symm τ).out) else 0
  have g : P.Gives A := fun K _ _ φ γ hφ x w => by
    have ex : ∃ φ, M.Tr φ γ := ⟨φ, hφ⟩
    simp only [A, dite_eq_left ex, Equiv.symm_apply_apply]
    exact (key K _ _ γ ex.choose_spec hφ _ w).trans (Twisted.Arch.coset hφ.1.choose_spec.map_conj (Quotient.out_eq _) _)
  clear_value A
  have on {K : Type} [Field K] [NumberField K] (τ) : ∃ x : M.Z, P.b K x = τ := ⟨((P.b K).symm τ).out, by simp⟩
  have ok : IsArchOnAdmissible A := fun K _ _ γ τ wa o => by
    obtain ⟨x, rfl⟩ := on τ
    obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ⟨wa, o⟩
    exact ⟨fun w r o => (g K φ γ hφ x w).trans (dite_eq_right fun h => r ((Arch.mem n K x w).1 h o)), fun l ζ hl => (g K φ γ hφ x _).trans (P.named K φ γ l hφ hl x ζ)⟩
  refine ⟨n, A, g, ok, fun K _ _ gK ws => ?_⟩
  obtain ⟨api, -, T, -⟩ := f.rules K
  refine ⟨fun τ Y γ h r => ?_, fun τ γ w wa => (ok K γ τ wa (.inl gK)).1 w, fun τ γ l ζ wa => (ok K γ τ wa (.inl gK)).2 l ζ, fun γ wa => ?_, fun τ γ κ wa hκ => ?_⟩
  · obtain ⟨x, rfl⟩ := on τ
    obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ⟨(api.sat Y γ h).1, .inl gK⟩
    have m (w) := (Arch.mem n K x w).2 fun _ => r
    have := (T.dim φ γ Y hφ h).1.comp (((MulAut.conj x).symm.toMonoidHom.comp P.ι.toMonoidHom).codRestrict _ m)
      (Continuous.subtype_mk (show Continuous fun w => x⁻¹ * P.ι w * x by fun_prop) _)
    convert this using 1
    exact funext fun w => (g K φ γ hφ x w).trans (dite_eq_left (m w))
  · obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ⟨wa, .inl gK⟩
    obtain ⟨μ, hμ, cμ⟩ := P.gamma K φ γ hφ
    obtain ⟨Y, hY, -⟩ := api.full γ wa
    obtain ⟨L, hL, -⟩ := (exact_transfers_aux_one K).2.2.1 Y γ hY.2
    obtain ⟨S, -, ν, C, ε, Λ, -, a, b⟩ := ws γ L wa hL
    have s : Shifts γ ν := ⟨a, S, C, ε, Λ, b⟩
    obtain rfl := (sh K _ _).1 _ cμ ((sh K γ ν).2 api wa s)
    have := Automorphic.Curve.finite_cosets (M.isOpen K)
    let := Fintype.ofFinite (M.Z ⧸ M.H K)
    refine ⟨μ, ?_, s⟩
    convert hμ using 2 with w
    rw [Automorphic.Curve.ind_eq, Finset.sum_apply, ← (P.b K).sum_comp]
    exact Finset.sum_congr rfl fun c _ => by rw [← g K φ γ hφ, QuotientGroup.out_eq']
  · obtain ⟨x, rfl⟩ := on τ
    obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ⟨wa, .inl gK⟩
    obtain ⟨χ, hχ, -⟩ := T.chr κ hκ
    have t := T.mul _ _ _ _ hφ hχ
    rw [show (fun v => ten (γ v) (ch κ v)) = tw γ κ from funext fun v => by simp [ten, ch, tw, Multiset.bind_singleton]] at t
    ext w
    rw [Pi.mul_apply, g K _ _ t, g K _ _ hφ, g K _ _ hχ]
    unfold extend; split_ifs <;> simp

end GeneralLinearForms.GoodFieldModel
