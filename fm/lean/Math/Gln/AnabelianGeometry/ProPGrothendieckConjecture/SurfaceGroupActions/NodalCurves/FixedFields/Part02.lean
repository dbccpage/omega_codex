import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FixedFields.StabiliserGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem loc_two : InertiaGeneratorsExist := by
  intro k _ _ _ M D L i q p hq hp he
  obtain ⟨hi, hP, hs, ho⟩ := hq
  let _ := i.toRingHom.toAlgebra
  obtain ⟨h1, h2, h3, h4, φ, hφ⟩ := isGalois_of_mem_range_iff_fixed hi
  have : NeZero (p : k) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  have hx : ∀ σ : M.F ≃ₐ[L.F] M.F, σ ^ p = 1 := fun σ => by
    obtain ⟨γ, rfl⟩ := φ.surjective σ
    rw [← map_pow, show γ ^ p = 1 from Subtype.ext (Subgroup.mem_bot.mp (he γ.1 γ.2).1), map_one]
  have hcm : ∀ (a b : D) f, a.1 (b.1 f) = b.1 (a.1 f) := fun a b f => by
    have := Subgroup.mem_bot.mp ((he a.1 a.2).2 b.1 b.2)
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact DFunLike.congr_fun this f
  choose P0 hP0 using hs
  have hc : ∀ R, (P0 R).1.comap (algebraMap L.F M.F) = R.1 := fun R => ValuationSubring.ext _ _ fun z => by
    have := hP (P0 R) z
    rw [hP0] at this
    exact this.symm
  choose x hx1 hx2 using fun R => exists_stabilizer_generator_eigenvalue hp.pos hx hζ (hc R)
  refine ⟨fun R => φ.symm (x R), fun P γ => ?_, fun T hT hT1 χ => ?_⟩
  · have e1 : γ ∈ Subgroup.zpowers (φ.symm (x (q P))) ↔ φ γ ∈ Subgroup.zpowers (x (q P)) := by
      simp only [Subgroup.mem_zpowers_iff]
      refine exists_congr fun n => ?_
      rw [← map_zpow, MulEquiv.symm_apply_eq]
    rw [e1, hx1]
    obtain ⟨δ, hδ⟩ := (ho (P0 (q P)) P).1 (hP0 _)
    unfold stabilisesPlace
    simp only [hφ, ← hδ]
    constructor
    · intro h f
      obtain ⟨g, rfl⟩ := δ.1.surjective f
      rw [hcm]; exact (h g).symm
    · intro h f
      rw [hcm]; exact (h _).symm
  · obtain ⟨u, hu, hψ⟩ := exists_eigenfunction_of_character D ((AddChar.zmodChar p hζ.pow_eq_one).toMonoidHom.comp χ)
    have hψ' : ∀ γ : D, γ.1 u = M.κ (ζ ^ (χ γ).toAdd.val) * u := hψ
    obtain ⟨g, hg⟩ := (hi (u ^ p)).2 fun γ hγ => by
      rw [map_pow, hψ' ⟨γ, hγ⟩, mul_pow, ← map_pow, ← pow_mul, mul_comm _ p, pow_mul, hζ.pow_eq_one, one_pow, map_one, one_mul]
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact pow_ne_zero p hu (by rw [← hg]; exact map_zero _)
    have key : ∀ R, χ (φ.symm (x R)) = Multiplicative.ofAdd ((ord R g : ℤ) : ZMod p) := fun R => by
      have e1 := hx2 R u g _ hu hg (by rw [← hψ' (φ.symm (x R)), ← hφ, MulEquiv.apply_symm_apply])
      have hz : ζ ≠ 0 := hζ.ne_zero hp.ne_zero
      have e2 : ζ ^ (ord R g - ((χ (φ.symm (x R))).toAdd.val : ℤ)) = 1 := by
        rw [zpow_sub₀ hz, zpow_natCast, e1, div_self (zpow_ne_zero _ hz)]
      have e3 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((hζ.zpow_eq_one_iff_dvd _).1 e2)
      rw [← e3]; simp
    have hsum := ((rr (0 : Dv k L.F)).2.2.2 g hg0).1
    have hfin := ord_finite (k := k) g
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset ∪ hT.toFinset) _ (by simp)] at hsum
    rw [finprod_mem_eq_finite_toFinset_prod _ hT, Finset.prod_subset (Finset.subset_union_right (s₁ := hfin.toFinset))
      (fun R _ hR => by rw [hT1 R (by simpa using hR), map_one])]
    simp only [key]
    rw [← ofAdd_sum, ← Int.cast_sum, hsum]
    simp
end ProPGrothendieck.NodalCurveReduction
