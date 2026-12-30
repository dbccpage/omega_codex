import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.AnalyticContinuation.AnalyticMonodromy
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.RootMonodromy.Main

namespace AbsoluteGrothendieck.PuncturedLineGroup.RootMonodromy
open Polynomial AbsoluteGrothendieck.CurveFundamentalGroupGenerators AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing AbsoluteGrothendieck.PuncturedLineGroup.AnalyticMonodromy
noncomputable section

theorem exists_generators_monodromy_on_roots {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] [Fintype G]
    {ρ : G →* (R ≃ₐ[ℂ] R)} {x : R} {D : Finset ℂ} (h : Setup ρ x D) {m : ℕ} (a : Fin m → ℂ)
    (ha : Function.Injective a) (haD : ∀ i : Fin m, a i ∈ D)
    (hun : ∀ (P : R →ₐ[ℂ] ℂ) (γ : G), (∀ i : Fin m, a i ≠ P x) → Rel ρ γ P P → γ = 1) :
    ∃ (c : ℂ) (D1 : Finset ℂ) (g : Fin m → G), c ≠ 0 ∧ Setup ρ (c • x) D1 ∧
      (∀ i : Fin m, ∃ P : R →ₐ[ℂ] ℂ, P x = a i ∧ Rel ρ (g i) P P) ∧ Subgroup.closure (Set.range g) = ⊤ ∧
      IsLargeCircleMonodromy ρ (c • x) (List.ofFn g).prod ∧
      ∀ (i : Fin m) (M : ℕ+) (r : R), r ^ (M : ℕ) = x - algebraMap ℂ R (a i) → ρ (g i) r = eC M • r := by
  classical
  obtain ⟨c, hc, hre⟩ := exists_re_inj D
  have h' := setup_smul h c hc
  have hPx : ∀ P : R →ₐ[ℂ] ℂ, P (c • x) = c * P x := fun P => by rw [map_smul, smul_eq_mul]
  obtain ⟨l, g, s, hn, hl, hL, hH, hI⟩ := gl_glue R G ρ (c • x) (D.image (c * ·)) h' (by
    intro e he e' he' hee
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 he'
    rw [hre d hd d' hd' hee])
  have htop := subgroup_eq_top_of_section_mod_subgroup_holds R G ρ (c • x) _ h' _ s hH
  have hP := fun e he => w99_Ine R G ρ (c • x) e (g e) h'.int (hL e he)
  have h1 : ∀ e ∈ D.image (c * ·), (¬ ∃ i : Fin m, c * a i = e) → g e = 1 := by
    intro e he hne
    obtain ⟨P, p1, p2⟩ := hP e he
    exact hun P _ (fun i q => hne ⟨i, by rw [q, ← hPx, p1]⟩) p2
  have hm : ∀ e : ℂ, e ∈ l.filter (fun e => decide (∃ i : Fin m, c * a i = e)) ↔ ∃ i : Fin m, c * a i = e := by
    intro e
    rw [List.mem_filter, decide_eq_true_iff, hl]
    exact ⟨fun q => q.2, fun ⟨i, q⟩ => ⟨q ▸ Finset.mem_image_of_mem _ (haD i), i, q⟩⟩
  have hp : (l.filter (fun e => decide (∃ i : Fin m, c * a i = e))).Perm (List.ofFn fun i : Fin m => c * a i) := by
    rw [List.perm_ext_iff_of_nodup (hn.filter _)
      (List.nodup_ofFn.2 fun i j q => ha (mul_left_cancel₀ hc q))]
    intro e
    rw [hm, List.mem_ofFn]
  obtain ⟨g1, k1, k2, k3⟩ := hurwitz_moves ℂ G _ _ g (hn.filter _) hp
  rw [gl_filt g _ l (fun e he q => h1 e ((hl e).1 he) (by simpa using q)), List.map_ofFn] at k2
  refine ⟨c, _, fun i => g1 (c * a i), hc, h', fun i => ?_, ?_, ?_, fun i M r hr => ?_⟩
  · obtain ⟨P, p1, p2⟩ := hP _ (Finset.mem_image_of_mem _ (haD i))
    obtain ⟨k, hk⟩ := isConj_iff.1 (k1 (c * a i))
    refine ⟨P.comp (ρ k⁻¹).toAlgHom, ?_, fun f => ?_⟩
    · show P (ρ k⁻¹ x) = a i
      rw [h.fix]
      exact mul_left_cancel₀ hc (by rw [← hPx, p1])
    · show P (ρ k⁻¹ f) = P (ρ k⁻¹ (ρ (g1 (c * a i)) f))
      rw [p2 (ρ k⁻¹ f), ← hk, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]
      congr 3
      group
  · have e1 : Set.range (fun i : Fin m => g1 (c * a i)) =
        g1 '' {e : ℂ | e ∈ l.filter (fun e => decide (∃ i : Fin m, c * a i = e))} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, (hm _).2 ⟨i, rfl⟩, rfl⟩
      · rintro ⟨e, he, rfl⟩
        obtain ⟨i, rfl⟩ := (hm e).1 he
        exact ⟨i, rfl⟩
    rw [e1, k3, eq_top_iff, ← htop, Subgroup.closure_le]
    rintro _ ⟨e, he, rfl⟩
    by_cases q : ∃ i : Fin m, c * a i = e
    · exact Subgroup.subset_closure ⟨e, (hm e).2 q, rfl⟩
    · rw [h1 e he q]; exact one_mem _
  · rw [← k2] at hI
    exact hI
  · obtain ⟨k, hk⟩ := isConj_iff.1 (k1 (c * a i))
    have e := root_monodromy R G ρ (c • x) _ (c * a i) c⁻¹ _ M (ρ k⁻¹ r) h'
      (hL _ (Finset.mem_image_of_mem _ (haD i))) (inv_ne_zero hc) (by
        rw [← map_pow, hr, map_sub, h.fix, AlgEquiv.commutes, map_mul, ← Algebra.smul_def, ← smul_sub,
          smul_smul, inv_mul_cancel₀ hc, one_smul])
    show ρ (g1 (c * a i)) r = eC M • r
    rw [← hk, map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, map_smul, ← AlgEquiv.mul_apply,
      ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

end
end AbsoluteGrothendieck.PuncturedLineGroup.RootMonodromy
