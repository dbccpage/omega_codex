import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SemisimpleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.Main

namespace AbsoluteGrothendieck.UniformWeights.LC
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine AbsoluteGrothendieck.OpenSubgroupModule.Kos2 AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries
open AbsoluteGrothendieck.L0 (form shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
open AbsoluteGrothendieck.IwasawaAlgebraModules
variable {m : ℕ} (M : Dat p) (io : ℂ_[p] →+* CC)

theorem lc_cov (hF : Fib p M) (L : LeafModule₂ p CC m M.h M.R M.f) (H : torsionPointLeafProperties L)
    (eT : ∀ r l, constantCoeff (L.T r l) = io (constantCoeff (M.T r l)))
    (eρ : ∀ k r, constantCoeff (L.ρ k r) = io (GaussFieldAbelConverse.zc p (constantCoeff (M.ρ k r)))) :
    ∃ (wa : Fin M.h → ℤ) (v ε : Fin M.h → Fin M.R → PS m CC) (c : Fin M.h → PS m CC),
      k2_Cov L v wa ε c ∧ (∀ a, constantCoeff (c a) = 0) ∧ (∀ a, isWeightHomogeneous L.w (c a) (1 - wa a)) ∧
      (∀ r, ∃ u : Fin M.h → PS m CC, L.d r = ∑ a, u a * c a) ∧
      ∀ z : ℤ, Module.finrank ℂ_[p] (Module.End.eigenspace (Matrix.toLin' M.N) (z : ℂ_[p])) =
        (Finset.univ.filter fun k => wa k = z).card := by
  have := charZero_leafField io
  obtain ⟨cb, wa, hcb, hw⟩ := M.ht
  have hN := fun k => M.sen _ _ (hw k)
  have hR : M.h + M.f = M.R + 1 := by have := M.rk; have := hF.1; omega
  have hs : ∀ (t : Fin M.h → ℂ_[p]) a, form (∑ k, t k • cb k) a = ∑ k, t k * form (cb k) a := fun t a => by
    simp only [form, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨x, k0, h1, h2, u, h3⟩ := k2_fib hR (fun k r => form (cb k) (M.δ r))
    (Fintype.linearIndependent_iff.mpr fun g hg => Fintype.linearIndependent_iff.mp hcb g (funext fun l => by
      rw [← k2_form_single (∑ k, g k • cb k) l]
      exact k2_lin_zero M (RingHom.id _) _ (fun r => (hs g (M.δ r)).trans (by simpa using congrFun hg r)) _))
    (fun k r => GaussFieldAbelConverse.zc p (constantCoeff (M.ρ k r))) (fun r l => constantCoeff (M.T r l)) (fun k => (wa k : ℂ_[p]))
    (fun k r => k2_T0 M _ _ (hN k) r) (fun φ => (hF.2 φ).trans ⟨fun ⟨c, hc⟩ => by
      obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp
        (hcb.span_eq_top_of_card_eq_finrank' (by simp) ▸ Submodule.mem_top :
          c ∈ Submodule.span ℂ_[p] (Set.range cb))
      exact ⟨t, fun r => (hc r).trans (hs t _)⟩, fun ⟨t, ht⟩ => ⟨_, fun r => (ht r).trans (hs t _).symm⟩⟩)
  obtain ⟨v, ε, c, g1, g2, g3, g4⟩ := k2_cov_one H wa (fun a r => io (x a r)) k0 (by simpa using hR)
    (fun a => by
      obtain ⟨q, hq⟩ := h1 a
      exact ⟨fun j => io (q j), fun r => by simpa [eT, eρ] using congrArg io (hq r)⟩)
    (fun s => by
      obtain ⟨t, u, hq⟩ := h2 s
      exact ⟨fun j => io (t j), fun j => io (u j), fun r => by
        simpa [eρ, apply_ite io] using congrArg io (hq r)⟩)
    ⟨fun j => io (u j), fun r => by simpa [eρ] using congrArg io (h3 r)⟩
  exact ⟨wa, v, ε, c, g1, g2, g3, g4, k2_count M.N cb hcb wa hN⟩

theorem leaf_cover_eigenspace_finrank (hF : Fib p M) {β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC} {w : Fin (m + 1) → ℤ}
    (hT : M.Tan io β w) (u : Fin M.R → PS m CC) (H : torsionPointLeafProperties (md (M.lf io β w) u)) :
    ∃ (wa : Fin M.h → ℤ) (v ε : Fin M.h → Fin M.R → PS m CC) (c : Fin M.h → PS m CC),
      k2_Cov (md (M.lf io β w) u) v wa ε c ∧ (∀ a, constantCoeff (c a) = 0) ∧ (∀ a, isWeightHomogeneous w (c a) (1 - wa a)) ∧
      (∀ r, ∃ t : Fin M.h → PS m CC, (md (M.lf io β w) u).d r = ∑ a, t a * c a) ∧
      ∀ z : ℤ, Module.finrank ℂ_[p] (Module.End.eigenspace (Matrix.toLin' M.N) (z : ℂ_[p])) =
        (Finset.univ.filter fun k => wa k = z).card := by
  refine lc_cov M io hF _ H (fun r l => ?_) fun k r => ?_
  · show constantCoeff ((M.lf io β w).T r l - u r * (M.lf io β w).d l) = _
    rw [map_sub, map_mul, k2_d_c0 M io β w hT, mul_zero, sub_zero]
    exact onL_constantCoeff io β _
  · exact (onL_constantCoeff io β _).trans (by rw [id, constantCoeff_map])

end
end AbsoluteGrothendieck.UniformWeights.LC
