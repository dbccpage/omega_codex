import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.MaximalLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.CappedPairingOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem gr_cusp_conj {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ}
    (x : Fin n → F) (t u : F) (hu : u ∈ Cusp x) : t * u * t⁻¹ ∈ Cusp x := by
  obtain ⟨c, t', h⟩ := hu
  refine ⟨c, t * t', ?_⟩
  have := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.conj_mem_cyc_conj_of_mem₂ t h
  have e : t * (t' * x c * t'⁻¹) * t⁻¹ = t * t' * x c * (t * t')⁻¹ := by group
  rwa [e] at this

theorem gr_W1 (hKc : AbsoluteGrothendieck.DeterminantFactorization.SurfaceGroupPropertyKWithCusps p) : AbsoluteGrothendieck.DeterminantFactorization.WeightOneHomWithCusps p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp hW01 N hN hnc 𝒰 hC B
  by_contra hB
  push Not at hB
  have hP : ProP p F := hyp.1.2.2.1
  have hne : ∃ U1, U1 ∈ 𝒰 := by
    obtain ⟨U, hU, -⟩ := hC.2 ⊤ isOpen_univ
    exact ⟨U, hU⟩
  have hex : ∃ k : ℕ, ∀ U ∈ 𝒰, ¬ AbsoluteGrothendieck.DeterminantFactorization.Many p ρ (Cusp x) N U (k + 1) := by
    cases B with
    | zero =>
      obtain ⟨U, hU⟩ := hne
      exact absurd (gr_many_zero p ρ (Cusp x) N U) (hB U hU)
    | succ k => exact ⟨k, hB⟩
  classical
  have hmax : ∀ U ∈ 𝒰, ¬ AbsoluteGrothendieck.DeterminantFactorization.Many p ρ (Cusp x) N U (Nat.find hex + 1) := Nat.find_spec hex
  have hU1 : ∃ U1 ∈ 𝒰, AbsoluteGrothendieck.DeterminantFactorization.Many p ρ (Cusp x) N U1 (Nat.find hex) := by
    rcases hm : Nat.find hex with _ | k
    · obtain ⟨U, hU⟩ := hne
      exact ⟨U, hU, gr_many_zero p ρ (Cusp x) N U⟩
    · have hlt : k < Nat.find hex := by omega
      have := Nat.find_min hex hlt
      push Not at this
      exact this
  obtain ⟨U1, hU1𝒰, hm⟩ := hU1
  obtain ⟨hU1n, hU1o⟩ := hC.1 U1 hU1𝒰
  have hU1c : IsClosed (U1 : Set F) := Subgroup.isClosed_of_isOpen U1 hU1o
  set N1 := (⁅N ⊓ U1, N ⊓ U1⁆ : Subgroup F).topologicalClosure with hyp221
  have hSG : AbsoluteGrothendieck.DeterminantFactorization.IsProPSurfaceGroup₂ p F := ⟨hP, Or.inr ⟨g, n, α, β, x, hyp.2.1⟩⟩
  apply not_procyclic_commutator_inf_open_normal p hSG N hnc U1 hU1o hU1n
  refine hKc F g n α β x N1 hP hyp.2.1 (Subgroup.isClosed_topologicalClosure _) ?_
  intro W hW
  obtain ⟨U, hU𝒰, hUle⟩ := hC.2 (W ⊓ U1) (by rw [Subgroup.coe_inf]; exact hW.inter hU1o)
  obtain ⟨hUn, hUo⟩ := hC.1 U hU𝒰
  have hUc : IsClosed (U : Set F) := Subgroup.isClosed_of_isOpen U hUo
  obtain ⟨g', m', α', β', y, hM', hCU, -⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p F g n α β x hP hyp.2.1 U hUo ⟨0, hyp.2.1.1⟩
  refine ⟨U, hUn, hUo, hUle.trans inf_le_left, g', m' + 1, α', β', y, hM', hCU, ?_⟩
  intro s s' d d' hd hd' hsd hsd'
  have hvan : ∀ (z : U) (t : F), t⁻¹ * (z : F) * t ∈ N1 → ∀ φ ∈ HomsOfWeight₂ p ρ U 1,
      (∀ u : U, (u : F) ∈ Cusp x → φ u = 0) → φ z = 0 := by
    intro z t hzt φ hφ hφZ
    obtain ⟨HK, hHK, -, hK, -⟩ := hyp.1.2.2.2.2.2 U hUo
    have hφ' := conj_mem_weightHom p ρ hyp.1.2.2.2.2.1 hyp.1.2.1 hUo hUn hHK hK t hφ
    have hcU : t⁻¹ * (z : F) * t ∈ U := by
      have := hUn.conj_mem _ z.2 t⁻¹
      simpa using this
    have h0 := gr_kl p ρ hP hN hU1c hm (hmax U hU𝒰) hUo hUn (hUle.trans inf_le_right) _ hφ'
      (fun u hu => hφZ _ (gr_cusp_conj x t u hu)) ⟨_, hcU⟩ hzt
    have e : AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.conjOnNormalSubgroup U hUn t ⟨_, hcU⟩ = z := Subtype.ext (by
      simp [AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.conjOnNormalSubgroup, mul_assoc])
    rwa [e] at h0
  obtain ⟨H1, hH1, ρ1, hρ1, hyp1, -, hW1⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup p H0 F ρ g n α β x hyp U g' (m' + 1) α' β' y hUo hM' hCU
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc.isCompact
  have hvanV : ∀ (H : Subgroup (padicInertiaSubgroup p)) (φ : (⊤ : Subgroup U) → ℂ_[p]),
      IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H1 → isCyclotomicEigenHom p ρ1 ⊤ H 1 φ →
        (∀ e, φ (iso0_t (y e)) = 0) →
          φ (iso0_t ⟨d, hd⟩) = 0 ∧ φ (iso0_t ⟨d', hd'⟩) = 0 := by
    intro H φ hHo hHH1 hE hy0
    let φF : U → ℂ_[p] := fun u => φ (iso0_t u)
    have hφF : isContinuousHomToCp p U φF :=
      ⟨hE.1.1.comp (continuous_id.subtype_mk _), fun u v => hE.1.2 (iso0_t u) (iso0_t v)⟩
    have hHw : φF ∈ HomsOfWeight₂ p ρ U 1 := by
      refine ⟨H, hHo, hHH1.trans hH1, hφF, ?_⟩
      intro σ hσ u h
      set σ1 : H1 := ⟨σ, hHH1 hσ⟩ with hσ1
      have e1 : (iso0_t (⟨ρ σ u, h⟩ : U) : (⊤ : Subgroup U)) =
          ⟨ρ1 σ1 ((iso0_t u : (⊤ : Subgroup U)) : U), Subgroup.mem_top _⟩ := by
        apply Subtype.ext
        apply Subtype.ext
        simp only [iso0_t, hρ1]
        rfl
      show φ (iso0_t ⟨ρ σ u, h⟩) = _
      rw [e1]
      exact hE.2 σ1 hσ (iso0_t u) (Subgroup.mem_top _)
    have hkill : ∀ u : U, (u : F) ∈ Cusp x → φF u = 0 := by
      have hmem := (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.mem_cappedHoms_iff_kills_cusps p U hUc y hCU ⟨φF, hφF⟩).2 (fun e => hy0 e)
      exact fun u hu => hmem u hu
    exact ⟨hvan ⟨d, hd⟩ s hsd φF hHw hkill, hvan ⟨d', hd'⟩ s' hsd' φF hHw hkill⟩
  intro l hl hly hdual
  let lV : U → ℤ_[p] := fun v => l v
  have hlV : IsHom p (⊤ : Subgroup U) lV := by
    refine ⟨?_, fun u _ v _ => hl.2 _ u.2 _ v.2⟩
    rw [Subgroup.coe_top, continuousOn_univ]
    exact continuousOn_iff_continuous_restrict.1 hl.1
  have hdualV : ∀ l' : U → ℤ_[p], IsHom p (⊤ : Subgroup U) l' → (∀ e, l' (y e) = 0) →
      om p (fun j => iso0_t (α' j)) (fun j => iso0_t (β' j)) lV l' = l' ⟨d, hd⟩ := by
    intro l' hl' hl'y
    let l'F : F → ℤ_[p] := fun z => if h : z ∈ U then l' ⟨z, h⟩ else 0
    have hc' : Continuous l' := by
      have := hl'.1
      rw [Subgroup.coe_top, continuousOn_univ] at this
      exact this
    have hl'F : IsHom p U l'F := by
      refine ⟨?_, fun u hu v hv => ?_⟩
      · rw [continuousOn_iff_continuous_restrict]
        have e : (U : Set F).domRestrict l'F = fun v => l' v := funext fun v => by
          simp [l'F, Set.domRestrict]
        rw [e]
        exact hc'
      · simp only [l'F, dif_pos hu, dif_pos hv, dif_pos (U.mul_mem hu hv)]
        exact hl'.2 ⟨u, hu⟩ (Subgroup.mem_top _) ⟨v, hv⟩ (Subgroup.mem_top _)
    have h := hdual l'F hl'F (fun e => by simp [l'F, hl'y e])
    have e1 : om p α' β' l l'F = om p (fun j => iso0_t (α' j)) (fun j => iso0_t (β' j)) lV l' := by
      simp [om, l'F, lV, iso0_t]
    rw [← e1, h]
    simp [l'F, hd]
  exact isHom_eq_zero_of_cappedPairing_dual p hyp1 (hW1 hW01) ⟨d, hd⟩ ⟨d', hd'⟩ hvanV lV hlV hly hdualV

end
end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
