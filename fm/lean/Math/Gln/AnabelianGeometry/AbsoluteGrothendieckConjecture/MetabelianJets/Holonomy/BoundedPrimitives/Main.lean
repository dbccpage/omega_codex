import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Holonomy.GradedLattices.Forms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main

namespace AbsoluteGrothendieck.TM.HolonomyTower.BoundedPrimitives
open AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.TM.HolonomyTower.Lat
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eventually_act_mul_inv_mem (X : AbsoluteGrothendieck.TM.Ctx p) {N : Subgroup X.F} (hN : IsOpen (N : Set X.F)) (v : X.F) :
    ∀ᶠ τ : X.H0 in 𝓝 1, X.ρ τ v * v⁻¹ ∈ N := by
  have hc : Continuous fun τ : X.H0 => X.ρ τ v * v⁻¹ :=
    ((show Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 from X.hyp.2.2.2.2.1).comp
      (continuous_id.prodMk continuous_const)).mul continuous_const
  exact (hN.preimage hc).mem_nhds (by simp)

theorem exists_eventually_eq_coboundary_of_weight_one {X : AbsoluteGrothendieck.TM.Ctx p} {N : Subgroup X.F} (h3 : 3 ≤ p) (hN : IsOpen (N : Set X.F))
    (hk : ∀ᶠ τ : X.H0 in 𝓝 1, ∀ u ∈ N, X.ρ τ u ∈ N) {f : X.F → ℂ_[p]} (hf : isWeightHomOn X N 1 f) (v : X.F) :
    ∃ α, ∀ᶠ τ : X.H0 in 𝓝 1, f (X.ρ τ v * v⁻¹) = ch τ * ga τ α - α := by
  classical
  obtain ⟨H, hH, hle, hs⟩ := lt_nhds X ((eventually_act_mul_inv_mem X hN v).and (hk.and hf.2.2))
  have e : ∀ u : padicInertiaSubgroup p, GaussFieldAbelConverse.zc p ((inertiaCyclotomicChar p u ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) = chi p (u : padicAbsGaloisGroup p) := by
    intro u; rw [zpow_one]; rfl
  refine (GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂ p H 1 (fun u => if h : u ∈ X.H0 then f (X.ρ ⟨u, h⟩ v * v⁻¹) else 0) h3 hH
    one_ne_zero ?a ?b).imp fun α hα => ?c
  rotate_right
  · refine (lt_ev X hH).mono fun τ hτ => ?_
    have := hα τ hτ
    rw [dif_pos τ.2, e] at this
    exact this
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun u : H => X.ρ ⟨u, hle u.2⟩ v * v⁻¹ :=
      ((show Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 from X.hyp.2.2.2.2.1).comp
        ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)).mul continuous_const
    refine (hf.1.comp_continuous hc fun u => (hs ⟨u, hle u.2⟩ u.2).1).congr fun u => ?_
    show _ = if h : (u : padicInertiaSubgroup p) ∈ X.H0 then f (X.ρ ⟨u, h⟩ v * v⁻¹) else 0
    rw [dif_pos (hle u.2)]
    rfl
  · intro u hu u' hu'
    have h1 := hs ⟨u, hle hu⟩ hu
    have h2 := hs ⟨u', hle hu'⟩ hu'
    rw [dif_pos (hle hu), dif_pos (hle hu'), dif_pos (hle (H.mul_mem hu hu')), e]
    have e2 : X.ρ ⟨u * u', hle (H.mul_mem hu hu')⟩ v * v⁻¹ =
        X.ρ ⟨u, hle hu⟩ (X.ρ ⟨u', hle hu'⟩ v * v⁻¹) * (X.ρ ⟨u, hle hu⟩ v * v⁻¹) := by
      rw [map_mul, map_inv, ← MulAut.mul_apply, ← map_mul X.ρ, mul_assoc, inv_mul_cancel_left]
      rfl
    rw [e2, hf.2.1 _ (h1.2.1 _ h2.1) _ h1.1, h1.2.2 _ h2.1 (h1.2.1 _ h2.1), zpow_one, add_comm]
    rfl

theorem map_inv_eq_neg_of_map_mul_eq_add₃ {F : Type} [Group F] {W : Subgroup F} {f : F → ℂ_[p]}
    (ha : ∀ x ∈ W, ∀ y ∈ W, f (x * y) = f x + f y) {x : F} (hx : x ∈ W) : f x⁻¹ = -f x := by
  have h1 := ha x hx _ (W.inv_mem hx)
  rw [mul_inv_cancel, lt_one ha] at h1
  linear_combination -h1

theorem eventually_eq_coboundary_mul_shift {X : AbsoluteGrothendieck.TM.Ctx p} {N : Subgroup X.F} (hN : IsOpen (N : Set X.F))
    (hk : ∀ᶠ τ : X.H0 in 𝓝 1, ∀ u ∈ N, X.ρ τ u ∈ N) {f : X.F → ℂ_[p]} (hf : isWeightHomOn X N 1 f) {v y : X.F}
    (hy : y ∈ N) {α : ℂ_[p]} (hα : ∀ᶠ τ : X.H0 in 𝓝 1, f (X.ρ τ v * v⁻¹) = ch τ * ga τ α - α) :
    ∀ᶠ τ : X.H0 in 𝓝 1, f (X.ρ τ (y * v) * (y * v)⁻¹) = ch τ * ga τ (f y + α) - (f y + α) := by
  filter_upwards [hα, hk, hf.2.2, eventually_act_mul_inv_mem X hN v] with τ h1 h2 h3 h4
  have e : X.ρ τ (y * v) * (y * v)⁻¹ = X.ρ τ y * (X.ρ τ v * v⁻¹) * y⁻¹ := by rw [map_mul]; group
  rw [e, hf.2.1 _ (N.mul_mem (h2 y hy) h4) _ (N.inv_mem hy), hf.2.1 _ (h2 y hy) _ h4, h1, h3 y hy (h2 y hy),
    map_inv_eq_neg_of_map_mul_eq_add₃ hf.2.1 hy, galoisAct_add, zpow_one]
  ring

theorem boundedPrimitivesSeparation_holds₂ (p : ℕ) [Fact p.Prime] : BoundedPrimitivesSeparation p := by
  classical
  intro X T i M Λ
  have anti : Antitone T.W := antitone_nat_of_succ_le T.anti
  have hC := fun l => (mem_weightHom_iff_isWeightHomOn X _ 1 _).1 (Λ.C_wt l)
  have hC' := fun l => lt_res (hC l) (anti (Λ.levelLe l))
  have hcl : ∀ k, IsClosed (T.W k : Set X.F) := fun k => Subgroup.isClosed_of_isOpen _ (T.opn k)
  have hTH : ∀ᶠ τ : X.H0 in 𝓝 1, τ ∈ T.H := by
    obtain ⟨H', hH, -, hm⟩ := T.H_open
    exact (lt_ev X hH).mono fun τ hτ => (hm τ).2 hτ
  have hk : ∀ k, ∀ᶠ τ : X.H0 in 𝓝 1, ∀ u ∈ T.W k, X.ρ τ u ∈ T.W k := fun k => hTH.mono fun τ hτ u hu => by
    simpa using (T.keep k 1 T.V.one_mem τ hτ u).2 hu
  constructor
  · have := Subgroup.quotient_finite_of_isOpen (T.W i) (T.opn i)
    choose A hA using fun (t : Fin Λ.g × (X.F ⧸ T.W i)) => exists_eventually_eq_coboundary_of_weight_one M.p3 (T.opn i) (hk i) (hC' t.1) t.2.out⁻¹
    obtain ⟨B1, hB1⟩ := (Set.finite_range fun t => ‖A t‖).bddAbove
    choose b hb using fun l => (hcl (Λ.lv l)).isCompact.exists_bound_of_continuousOn (hC l).1
    obtain ⟨B2, hB2⟩ := (Set.finite_range b).bddAbove
    have h1 : ∀ t, ‖A t‖ ≤ |B1| := fun t => (hB1 ⟨t, rfl⟩).trans (le_abs_self _)
    have h2 : ∀ l, ∀ y ∈ T.W (Λ.lv l), ‖Λ.C l y‖ ≤ |B2| := fun l y hy =>
      (hb l y hy).trans ((hB2 ⟨l, rfl⟩).trans (le_abs_self _))
    refine ⟨|B1| + |B2| + 1, by positivity, fun l y hy => (h2 l y hy).trans (by linarith [abs_nonneg B1]),
      fun v _ => ?_⟩
    have key : ∀ l, ∃ α, ‖α‖ ≤ |B1| + |B2| + 1 ∧ (v ∈ T.W (Λ.lv l) → α = Λ.C l v) ∧
        ∀ᶠ τ : X.H0 in 𝓝 1, Λ.C l (X.ρ τ v * v⁻¹) = ch τ * ga τ α - α := by
      intro l
      by_cases hv : v ∈ T.W (Λ.lv l)
      · refine ⟨Λ.C l v, (h2 l v hv).trans (by linarith [abs_nonneg B1]), fun _ => rfl, ?_⟩
        have := eventually_eq_coboundary_mul_shift (T.opn _) (hk _) (hC l) hv (v := 1) (α := 0)
          (Eventually.of_forall fun τ => by simp [lt_one (hC l).2.1, galoisAct_eq_galoisExtendCompletion])
        simpa only [mul_one, add_zero] using this
      · obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (T.W i) v⁻¹
        have e : v = n * (QuotientGroup.mk v⁻¹ : X.F ⧸ T.W i).out⁻¹ := by rw [hn]; group
        refine ⟨Λ.C l n + A (l, QuotientGroup.mk v⁻¹), (norm_add_le _ _).trans ?_, fun h => absurd h hv, ?_⟩
        · linarith [h1 (l, QuotientGroup.mk v⁻¹), h2 l n (anti (Λ.levelLe l) n.2)]
        · have := eventually_eq_coboundary_mul_shift (T.opn i) (hk i) (hC' l) n.2 (hA (l, QuotientGroup.mk v⁻¹))
          rwa [← e] at this
    choose α hα1 hα2 hα3 using key
    obtain ⟨H, hH, -, hs⟩ := lt_nhds X (hTH.and ((eventually_act_mul_inv_mem X (T.opn i) v).and (eventually_all.2 hα3)))
    exact ⟨α, H, hH, hα1, hα2, hs⟩
  · have key : ∀ k, ∃ m : ℝ, 0 < m ∧ (k ≤ i → ∀ y ∈ T.W k, y ∉ T.W (k + 1) → ∃ l, Λ.lv l ≤ k ∧ m ≤ ‖Λ.C l y‖) := by
      intro k
      by_cases hki : k ≤ i
      swap
      · exact ⟨1, one_pos, fun h => absurd h hki⟩
      have hK : IsCompact ((T.W k : Set X.F) \ T.W (k + 1)) := (hcl k).isCompact.diff (T.opn _)
      have hc : ContinuousOn (fun y => ‖fun l => if Λ.lv l ≤ k then Λ.C l y else 0‖)
          ((T.W k : Set X.F) \ T.W (k + 1)) := by
        refine (continuousOn_pi.2 fun l => ?_).norm
        split_ifs with h
        · exact (hC l).1.mono fun y hy => anti h hy.1
        · exact continuousOn_const
      obtain ⟨m, hm, hle⟩ := hK.exists_forall_le' hc (a := 0) fun y hy => norm_pos_iff.2 fun h0 =>
        hy.2 (Λ.sep k hki y hy.1 fun l hl => by simpa [hl] using congrFun h0 l)
      refine ⟨m, hm, fun _ y hy hy' => ?_⟩
      by_contra hne
      refine absurd (hle y ⟨hy, hy'⟩) (not_le.2 ((pi_norm_lt_iff hm).2 fun l => ?_))
      split_ifs with h
      · exact not_le.1 fun h' => hne ⟨l, h, h'⟩
      · simpa using hm
    choose m hm hk' using key
    obtain ⟨k0, -, h0⟩ := Finset.exists_min_image (Finset.range (i + 1)) m ⟨0, by simp⟩
    refine ⟨m k0, hm k0, fun k hki y hy hy' => ?_⟩
    obtain ⟨l, hl, h⟩ := hk' k hki y hy hy'
    exact ⟨l, hl, (h0 k (Finset.mem_range.2 (by omega))).trans h⟩

end
end AbsoluteGrothendieck.TM.HolonomyTower.BoundedPrimitives
