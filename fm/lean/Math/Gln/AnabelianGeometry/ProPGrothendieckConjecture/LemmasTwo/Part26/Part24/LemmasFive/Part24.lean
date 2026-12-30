import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part27

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition LayerProPTower)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
theorem xa_of (st : B.ST) : FrameAuxiliaryStatement := by
  intro p _ X J _ v ζ r N U z kN nU nN fk hj c c0 S hS
  subst hS
  obtain ⟨s, D', N', x', hD, hN, sm, fr⟩ := xa_fr st X J v ζ N U z kN nU nN fk fun j => ⟨(hj j).1, (hj j).2.2.1, (hj j).2.2.2⟩
  have nv := fun j => (hj j).1
  have r0 := fun j => (hj j).2.1
  refine ⟨?_, fun ξ hξ => ⟨fun μ hμ => ?_, fun ξ' hξ' => ?_, fun d dU dD => ?_, fun c1 c' c'0 => ?_⟩⟩
  · have := xa_up z hD hN (fr r r0 _ CurveTowers.T.K.inertiaConsequence_xa N' le_rfl c c0 _ rfl).1
    rwa [map_zero] at this
  · obtain ⟨O, e, a, b, k, h⟩ := hξ
    exact ⟨O, e, a, b, k, fun j => ⟨(hμ j).1, xa_nr (nv j) (h j).2 (hμ j).2⟩⟩
  · have R0 : ∀ j, 0 < (c + 1) * r j := fun j => mul_pos (by linarith) (r0 j)
    have γR : ∀ j, c / (c + 1) * ((c + 1) * r j) = c * r j := fun j => by
      have : c + 1 ≠ 0 := by linarith
      field_simp
    have mk : ∀ {ξ : X.T.KK}, ξ ∈ KillingClassForms X.T v X.D ζ r N N U.toSubgroup c →
        ∃ η ∈ KillingClassForms s.T (fun j => proPTowerAbsoluteValue s (v j)) D' ζ (fun j => (c + 1) * r j) N' N' (⊤ : OpenSubgroup s.Y.Q).toSubgroup (c / (c + 1)), ∀ j, v j (s.ι η - ξ) < c * r j := fun {ξ} hξ => by
      obtain ⟨O', e', η, a1, a2, a3, a4⟩ := xa_ap z hD hN nv sm hξ (fun j => c * r j) fun j => mul_pos c0 (r0 j)
      obtain ⟨_, _, _, _, _, h⟩ := hξ
      refine ⟨η, ⟨O', e', a1, fun _ _ => Subgroup.mem_top _, a2, fun j => ⟨?_, by rw [γR]; exact a4 j⟩⟩, a3⟩
      have := (nv j).1 (s.ι η - ξ) ξ
      rw [sub_add_cancel] at this
      exact this.trans (max_le ((a3 j).le.trans (by nlinarith [r0 j])) ((h j).1.trans (by nlinarith [r0 j, mul_pos c0 (r0 j)])))
    obtain ⟨η, mη, aη⟩ := mk hξ
    obtain ⟨η', mη', aη'⟩ := mk hξ'
    obtain ⟨O, e, a, b, k, h⟩ := xa_up z hD hN (((fr _ R0 _ CurveTowers.T.K.inertiaConsequence_xa N' le_rfl (c / (c + 1)) (by positivity) _ rfl).2 η mη).2 η' mη')
    obtain ⟨_, _, _, _, _, h1⟩ := hξ
    obtain ⟨_, _, _, _, _, h2⟩ := hξ'
    refine ⟨O, e, a, b, k, fun j => ⟨(H.val_sub_le_max (nv j) _ _).trans (max_le (h1 j).1 (h2 j).1), xa_nr (nv j) (by have := (h j).2; rwa [γR] at this) ?_⟩⟩
    rw [map_sub s.ι, show ξ - ξ' - (s.ι η - s.ι η') = (s.ι η' - ξ') - (s.ι η - ξ) by ring]
    exact (H.val_sub_le_max (nv j) _ _).trans_lt (max_lt (aη' j) (aη j))
  · obtain ⟨O, e, a, b, k, h⟩ := hξ
    have cf : Continuous (MulAut.conj d⁻¹).toMonoidHom := show Continuous fun y => d⁻¹ * y * d⁻¹⁻¹ by fun_prop
    have nc : ∀ n ∈ N, d⁻¹ * n * d⁻¹⁻¹ ∈ N := fun n hn => by simpa [Subgroup.mem_subgroupOf] using nN.conj_mem ⟨n, nU hn⟩ (Subgroup.mem_subgroupOf.2 hn) ⟨d, dU⟩⁻¹
    have ce : Continuous (e.comp ((MulAut.conj d⁻¹).toMonoidHom.subgroupComap O.toSubgroup)) := k.2.1.comp ((cf.comp continuous_subtype_val).subtype_mk _)
    refine ⟨O.comap _ cf, e.comp ((MulAut.conj d⁻¹).toMonoidHom.subgroupComap O.toSubgroup), fun n hn => a (nc n hn), fun y hy => ?_, ⟨fun n hn => a (nc n hn), ce, fun y hy => k.2.2 _ (nc _ hy)⟩,
      fun j => ⟨(dD j ξ).trans_le (h j).1, ce, (h j).2.2.mono fun m q y ky => ?_⟩⟩
    · have : d⁻¹ * y * d⁻¹⁻¹ ∈ U.toSubgroup := b hy
      simpa [mul_assoc] using mul_mem (mul_mem dU this) (inv_mem dU)
    · have k0 : Km X.T ζ e m (X.T.af d⁻¹ y) := ⟨by simpa using ky.1, fun o => by
        have mo : d * o.1 * d⁻¹ ∈ O.toSubgroup.comap (MulAut.conj d⁻¹).toMonoidHom := by
          show d⁻¹ * (d * o.1 * d⁻¹) * d⁻¹⁻¹ ∈ O.toSubgroup
          simp [mul_assoc]
        have e1 : (MulAut.conj d⁻¹).toMonoidHom.subgroupComap O.toSubgroup ⟨_, mo⟩ = o := Subtype.ext (show d⁻¹ * (d * o.1 * d⁻¹) * d⁻¹⁻¹ = o.1 by group)
        have e2 : X.T.af (d * o.1 * d⁻¹) y = ζ m ^ (toAdd (e ((MulAut.conj d⁻¹).toMonoidHom.subgroupComap O.toSubgroup ⟨_, mo⟩))).appr m • y := ky.2 ⟨_, mo⟩
        rw [e1] at e2
        calc X.T.af o.1 (X.T.af d⁻¹ y) = X.T.af d⁻¹ (X.T.af (d * o.1 * d⁻¹) y) := by
              rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
              congr 2
              group
          _ = _ := by rw [e2, Algebra.smul_def, map_mul, X.T.lin.1, ← Algebra.smul_def]⟩
      have e3 : X.T.af d (X.T.af d⁻¹ y) = y := by rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply]
      have := (dD j _).trans_lt (q _ k0)
      rwa [map_sub, map_div₀, map_mul, map_pow, map_natCast, ← H.derivation_action_comm₂, e3] at this
  · obtain ⟨O', e', η, a1, a2, a3, a4⟩ := xa_ap z hD hN nv sm hξ (fun j => c' * r j) fun j => mul_pos c'0 (r0 j)
    obtain ⟨_, _, _, _, _, h⟩ := hξ
    refine ⟨s.ι η, xa_up z hD hN ⟨O', e', a1, fun _ _ => Subgroup.mem_top _, a2, fun j => ⟨?_, a4 j⟩⟩, a3⟩
    have := (nv j).1 (s.ι η - ξ) ξ
    rw [sub_add_cancel] at this
    exact this.trans (max_le ((a3 j).le.trans (mul_le_of_le_one_left (r0 j).le c1)) (h j).1)
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
