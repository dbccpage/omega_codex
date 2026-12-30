import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PolynomialGrowth.SectionTrace

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth
open Polynomial Filter Topology

theorem subgroup_eq_top_of_section_mod_subgroup : Sym_Cut := by
  intro R _ _ G _ _ ρ x D hS H s hs
  classical
  have hs1 : ∀ u ∉ D, s u x = u := fun u hu => hs.1 u (by simpa using hu)
  have hP : ∀ (P : R →ₐ[ℂ] ℂ) (p : Prop) [Decidable p] (a : R),
      P (if p then a else 0) = if p then P a else 0 := by
    intro P p _ a
    split_ifs <;> simp
  have hpoly : ∀ f : R, ∃ r : ℂ[X], (∑ k : G, if k ∈ H then ρ k f else 0) = aeval x r := by
    intro f
    obtain ⟨K, c, hb⟩ := norm_sum_subgroup_section_le ρ x D hS H s hs1 f
    obtain ⟨r, hr⟩ := exists_polynomial_eq_off_finset_of_growth D (fun u => ∑ k : G, if k ∈ H then s u (ρ k f) else 0)
      (fun u hu => differentiableAt_sum_subgroup_section ρ x D H s hs f u hu) K c hb
    refine ⟨r, sub_eq_zero.1 (hS.red _ ?_)⟩
    refine D.finite_toSet.infinite_compl.mono fun u hu => ?_
    have hu' : u ∉ D := by simpa using hu
    refine ⟨s u, hs1 u hu', ?_⟩
    rw [map_sub, map_sum, ← Polynomial.aeval_algHom_apply, hs1 u hu', Polynomial.coe_aeval_eq_eval]
    simp only [hP]
    rw [show (∑ k : G, if k ∈ H then s u (ρ k f) else 0) = r.eval u from hr u hu', sub_self]
  have hfix : ∀ (g : G) (f : R),
      (∑ k : G, if k ∈ H then ρ (g * k) f else 0) = ∑ k : G, if k ∈ H then ρ k f else 0 := by
    intro g f
    obtain ⟨r, hr⟩ := hpoly f
    have h1 : ρ g (∑ k : G, if k ∈ H then ρ k f else 0) =
        ∑ k : G, if k ∈ H then ρ (g * k) f else 0 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp [map_mul, AlgEquiv.mul_apply]
    have h2 : ρ g (aeval x r) = aeval (ρ g x) r :=
      (Polynomial.aeval_algHom_apply (ρ g : R →ₐ[ℂ] R) x r).symm
    rw [← h1, hr, h2, hS.fix g]
  obtain ⟨u0, hu0⟩ := D.finite_toSet.infinite_compl.nonempty
  have hu0' : u0 ∉ D := by simpa using hu0
  set P := s u0 with hPdef
  have hPx : P x = u0 := hs1 u0 hu0'
  let χ : G → (R →* ℂ) := fun k =>
    { toFun := fun f => P (ρ k f), map_one' := by simp, map_mul' := fun a b => by simp }
  have hχ : ∀ k f, χ k f = P (ρ k f) := fun _ _ => rfl
  have hinj : Function.Injective χ := by
    intro k k' hkk
    have hval : ∀ f, P (ρ k f) = P (ρ k' f) := fun f => by
      rw [← hχ, ← hχ, hkk]
    let Q : R →ₐ[ℂ] ℂ := P.comp (ρ k : R →ₐ[ℂ] R)
    have hQ : ∀ f, Q f = P (ρ k f) := fun _ => rfl
    have hQx : P x = Q x := by rw [hQ, hS.fix k]
    obtain ⟨g0, _, hu⟩ := hS.trans P Q hQx (by rw [hPx]; exact hu0')
    have h1 : k = g0 := hu k fun f => hQ f
    have h2 : k' = g0 := hu k' fun f => (hQ f).trans (hval f)
    rw [h1, h2]
  have hli := (linearIndependent_monoidHom R ℂ).comp χ hinj
  refine eq_top_iff.2 fun g _ => ?_
  by_contra hg
  let c : G → ℂ := fun k => (if k ∈ H then 1 else 0) - (if g⁻¹ * k ∈ H then 1 else 0)
  have hc : ∑ k, c k • ((fun f : R →* ℂ => (f : R → ℂ)) ∘ χ) k = 0 := by
    funext f
    have hinv := congrArg P (hfix g f)
    rw [map_sum, map_sum] at hinv
    simp only [hP] at hinv
    have hre : (∑ k : G, if g⁻¹ * k ∈ H then P (ρ k f) else 0) =
        ∑ k : G, if k ∈ H then P (ρ (g * k) f) else 0 :=
      (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => by simp).symm
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, Pi.zero_apply, smul_eq_mul, c,
      sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, hχ]
    rw [hre, hinv, sub_self]
  have h1 := Fintype.linearIndependent_iff.1 hli c hc 1
  simp [c, H.one_mem, hg] at h1

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth
