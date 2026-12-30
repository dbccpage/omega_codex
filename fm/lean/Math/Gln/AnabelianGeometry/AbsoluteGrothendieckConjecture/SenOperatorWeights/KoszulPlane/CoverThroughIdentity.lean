import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.KoszulSteps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.FibreAtIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestrictionValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.OpenSubgroupModule.Kos2
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
open AbsoluteGrothendieck.L0 (form)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem k2_ex_lin (y : Fin (m + 1) → CC) (i : Fin (m + 1)) : coeff (Finsupp.single i 1) (ex y - 1) = y i := by
  classical
  rw [map_sub, coeff_expSeries, coeff_one, if_neg (by simp), sub_zero, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

theorem k2_form_single {h : ℕ} (c : Fin h → ℂ_[p]) (l : Fin h) : form c (Pi.single l (1 : ℤ_[p])) = c l := by
  simp [form, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p)]

theorem k2_lin_zero (M : Dat p) (io : ℂ_[p] →+* CC) (y : Fin M.h → CC)
    (h0 : ∀ r, ∑ l, io (GaussFieldAbelConverse.zc p (M.δ r l)) * y l = 0) (a : Fin M.h → ℤ_[p]) :
    ∑ l, io (GaussFieldAbelConverse.zc p (a l)) * y l = 0 := by
  obtain ⟨t, rfl⟩ := M.δ_span a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h0, mul_zero, Finset.sum_const_zero]

theorem k2_T0 (M : Dat p) (c : Fin M.h → ℂ_[p]) (k : ℤ) (hc : M.N.mulVec c = (k : ℂ_[p]) • c) (r : Fin M.R) :
    ∑ l, constantCoeff (M.T l r) * form c (M.δ l) = (k : ℂ_[p]) * form c (M.δ r) := by
  let β : Fin (0 + 1) → (Fin M.h → ℤ_[p]) → ℂ_[p] := fun _ a => form c a
  have hd : ∀ l, onL (RingHom.id _) β (zA p (th p (M.δ l) - 1)) = ex (fun _ => form c (M.δ l)) - 1 := fun l => by
    rw [map_sub, map_one, onL_sub, onL_one,
      onL_th _ β (fun i a => by simp only [β, k2_form_single]; rfl)]
  have h1 := congrArg (fun g => coeff (Finsupp.single 0 1) (onL (RingHom.id _) β g)) (M.d_th r)
  simp only [onL_sum, onL_mul] at h1
  rw [leafRestriction_discEuler _ β M.N (fun _ => k) (fun i l => by simp only [β, k2_form_single]; exact congrFun hc l),
    coeff_euler_eq_weight_mul, k2_wt_single, hd, k2_ex_lin, map_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hd, k2_coeff_lin _ _ (by rw [map_sub, constantCoeff_expSeries₃, map_one, sub_self]), k2_ex_lin,
    onL_constantCoeff, RingHom.id_apply]

variable (M : Dat p) (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC) (w : Fin (m + 1) → ℤ)

theorem k2_d_eq (hT : M.Tan io β w) (r : Fin M.R) : (M.lf io β w).d r = ex (fun i => β i (M.δ r)) - 1 := by
  show onL io β (zA p (th p (M.δ r) - 1)) = _
  rw [map_sub, map_one, onL_sub, onL_one, tan_th M hT]

theorem k2_d_c0 (hT : M.Tan io β w) (r : Fin M.R) : constantCoeff ((M.lf io β w).d r) = 0 := by
  rw [k2_d_eq M io β w hT, map_sub, constantCoeff_expSeries₃, map_one, sub_self]

theorem k2_d_lin (hT : M.Tan io β w) (i : Fin (m + 1)) :
    ∃ r, coeff (Finsupp.single i 1) ((M.lf io β w).d r) ≠ 0 := by
  by_contra hc
  rw [not_exists] at hc
  refine (hT.2.2 i).1 (funext fun a => ?_)
  rw [(hT.2.2 i).2.1]
  refine k2_lin_zero M io _ (fun r => ?_) a
  rw [← (hT.2.2 i).2.1, ← not_not.mp (hc r), k2_d_eq M io β w hT, k2_ex_lin]

theorem k2_cov_M (hF : Fib p M) (H : torsionPointLeafProperties (M.lf io β w)) :
    ∃ (wa : Fin M.h → ℤ) (v ε : Fin M.h → Fin M.R → PS m CC) (c : Fin M.h → PS m CC),
      k2_Cov (M.lf io β w) v wa ε c ∧ (∀ a, constantCoeff (c a) = 0) ∧ (∀ a, isWeightHomogeneous w (c a) (1 - wa a)) ∧
      (∀ r, ∃ u : Fin M.h → PS m CC, (M.lf io β w).d r = ∑ a, u a * c a) ∧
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
  have eT : ∀ r l, constantCoeff ((M.lf io β w).T r l) = io (constantCoeff (M.T r l)) := fun r l =>
    onL_constantCoeff io β _
  have eρ : ∀ k r, constantCoeff ((M.lf io β w).ρ k r) = io (GaussFieldAbelConverse.zc p (constantCoeff (M.ρ k r))) := fun k r =>
    (onL_constantCoeff io β _).trans (by rw [id, constantCoeff_map])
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

theorem k2_two_M (hF : Fib p M) (b : ℕ) (hb : 1 ≤ b) (β : Fin 2 → (Fin M.h → ℤ_[p]) → CC)
    (hT : M.Tan io β ![1, -(b : ℤ)]) (H : torsionPointLeafProperties (M.lf io β ![1, -(b : ℤ)])) :
    ∃ wt : Fin M.n → ℤ, (M.lf io β ![1, -(b : ℤ)]).Loc wt ∧ (Finset.univ.filter fun k => wt k = b).card =
      Module.finrank ℂ_[p] (Module.End.eigenspace (Matrix.toLin' M.N) (-(b : ℂ_[p]))) - 1 := by
  have := charZero_leafField io
  obtain ⟨wa, v, ε, c, g1, g2, g3, g4, g5⟩ := k2_cov_M M io β _ hF H
  obtain ⟨wt, h1, h2⟩ := k2_loc_two H hb rfl rfl g1 g2 g3 g4 (k2_d_c0 M io β _ hT) (k2_d_lin M io β _ hT)
    (n := M.n) (by simpa using hF.1)
  have h3 := g5 (-(b : ℤ))
  rw [Int.cast_neg, Int.cast_natCast] at h3
  exact ⟨wt, h1, by omega⟩

end
end AbsoluteGrothendieck.OpenSubgroupModule.Kos2
