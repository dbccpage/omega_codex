import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.ResidueField.Conjugates

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem minpoly_integral_and_norm_eval_eq_pow_natDegree (y : ℂ_[p]) (hy : IsIntegral (completedMaxUnramified p) y) (hy1 : ‖y‖ ≤ 1) :
    (∀ i, ‖((minpoly (completedMaxUnramified p) y).coeff i : ℂ_[p])‖ ≤ 1) ∧
    ∀ x ∈ completedMaxUnramified p, ‖aeval x (minpoly (completedMaxUnramified p) y)‖ =
      ‖x - y‖ ^ (minpoly (completedMaxUnramified p) y).natDegree := by
  set P := minpoly (completedMaxUnramified p) y with hPdef
  set Q := P.map (algebraMap (completedMaxUnramified p) ℂ_[p]) with hQdef
  have hs : Q.Splits := IsAlgClosed.splits _
  have hQm : Q.Monic := (minpoly.monic hy).map _
  have hQ0 : Q ≠ 0 := hQm.ne_zero
  have hroot : ∀ r ∈ Q.roots, ∃ σ : padicInertiaSubgroup p, σ • y = r := by
    intro r hr
    have h := (mem_roots hQ0).1 hr
    apply exists_padicInertia_smul_eq_of_root_minpoly y r hy
    rw [← eval_map_algebraMap]
    exact h
  have hnorm : ∀ r ∈ Q.roots, ‖r‖ = ‖y‖ := by
    intro r hr
    obtain ⟨σ, rfl⟩ := hroot r hr
    exact norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) y
  have hdist : ∀ x ∈ completedMaxUnramified p, ∀ r ∈ Q.roots, ‖x - r‖ = ‖x - y‖ := by
    intro x hx r hr
    obtain ⟨σ, rfl⟩ := hroot r hr
    have hfx : (σ : padicAbsGaloisGroup p) • x = x := completedMaxUnramified_fix σ x hx
    calc ‖x - σ • y‖ = ‖(σ : padicAbsGaloisGroup p) • x - (σ : padicAbsGaloisGroup p) • y‖ := by rw [hfx]; rfl
      _ = ‖(σ : padicAbsGaloisGroup p) • (x - y)‖ := by rw [padicAbsGalois_smul_def, padicAbsGalois_smul_def, padicAbsGalois_smul_def, map_sub]
      _ = ‖x - y‖ := norm_padicAbsGalois_smul _ _
  refine ⟨fun i => ?_, fun x hx => ?_⟩
  · have hl : Q ∈ lifts (padicComplexUnitBall p).subtype := by
      rw [hs.eq_prod_roots_of_monic hQm]
      refine multiset_prod_mem _ (fun f hf => ?_)
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hf
      have hr1 : r ∈ padicComplexUnitBall p := by
        show ‖r‖ ≤ 1
        exact (hnorm r hr).le.trans hy1
      rw [mem_lifts]
      exact ⟨X - C ⟨r, hr1⟩, by simp⟩
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts Q).1 hl i
    have he : ((P.coeff i : completedMaxUnramified p) : ℂ_[p]) = Q.coeff i := by
      rw [hQdef, coeff_map]
      rfl
    rw [he, ← hc]
    exact c.2
  · have h1 : ‖aeval x P‖ = (Q.roots.map (fun r => ‖x - r‖)).prod := by
      rw [← eval_map_algebraMap, ← hQdef, hs.eval_eq_prod_roots_of_monic hQm x]
      have h := map_multiset_prod (normHom (α := ℂ_[p])) (Q.roots.map (x - ·))
      simpa [Multiset.map_map, Function.comp_def] using h
    have h2 : Q.roots.map (fun r => ‖x - r‖) = Q.roots.map (fun _ => ‖x - y‖) :=
      Multiset.map_congr rfl (fun r hr => hdist x hx r hr)
    rw [h1, h2, Multiset.map_const', Multiset.prod_replicate, splits_iff_card_roots.1 hs, hQdef,
      natDegree_map]

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
