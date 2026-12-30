import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FixedProcyclicSubgroup.VertexAction

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.TruncatedMagnusSeries (Coc TwistActsByCharacterPower)
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

theorem ht_loop_mem {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hC : ClosedSurfaceGroupHypotheses p ρ a b) {z : F}
    (hz : MaxCyc z) (hA : AtCusp p ρ z) (D : Subgroup F) (hD : IsClosed (D : Set F)) {n' : ℕ}
    (y : Fin n' → D) {H1 : Subgroup (padicInertiaSubgroup p)} (h : H1 ≤ H0) (ρ1 : H1 →* MulAut D)
    (hr : ∀ σ (d : D), ((ρ1 σ d : D) : F) = ρ ⟨σ, h σ.2⟩ d) (hMk : Marked p ρ1 y) (τ : F)
    (c : Fin n') (hc : Cyc (y c : F) = Cyc (τ⁻¹ * z * τ)) (σ : H1) :
    τ⁻¹ * ρ ⟨σ, h σ.2⟩ τ ∈ D := by
  have hAct : isJointlyContinuousAction p H0 F ρ := hC.1.2.2.2.2.1
  obtain ⟨e, he, he1, hσ⟩ := hMk c
  obtain ⟨t, ht⟩ := hσ σ
  have h1 : ρ ⟨σ, h σ.2⟩ (y c) =
      t * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) : D) * (t : F)⁻¹ := by
    rw [← hr, ht]
    rfl
  have h3 : Cyc ((e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) : D) : F) = Cyc (τ⁻¹ * z * τ) := by
    rw [ht_sub_chi p e he, he1, hc]
  have h4 : Cyc (ρ ⟨σ, h σ.2⟩ (y c : F)) = Cyc ((t * τ⁻¹) * z * (t * τ⁻¹)⁻¹) := by
    rw [h1, cyc_conj_eq_cyc_conj (t : F) h3, show (t : F) * (τ⁻¹ * z * τ) * (t : F)⁻¹ =
      (t * τ⁻¹) * z * (t * τ⁻¹)⁻¹ by group]
  have h5 : Cyc (ρ ⟨σ, h σ.2⟩ (y c : F)) =
      Cyc ((ρ ⟨σ, h σ.2⟩ τ)⁻¹ * z * ((ρ ⟨σ, h σ.2⟩ τ)⁻¹)⁻¹) := by
    have h6 := cyc_map_eq_cyc_map ((ρ ⟨σ, h σ.2⟩ : MulAut F) : F →* F) (continuous_action_mulAut p hAct _) hc
    simp only [MonoidHom.coe_coe, map_mul, map_inv] at h6
    rw [h6, ← cyc_conj_eq_cyc_conj (ρ ⟨σ, h σ.2⟩ τ)⁻¹ (ht_rho_cyc p hA ⟨σ, h σ.2⟩), inv_inv]
  have h7 := conj_mem_cyc_conj_of_mem₂ τ⁻¹ (ht_norm p hC.1.2.2.1 hC.2.1 hz (h5.symm.trans h4))
  rw [inv_inv, ← hc] at h7
  have h8 := D.inv_mem (D.mul_mem t.2 (ht_cyc_le hD (y c).2 h7))
  convert h8 using 1
  group

theorem ht_loop {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hC : ClosedSurfaceGroupHypotheses p ρ a b) {z : F}
    (hz : MaxCyc z) (hA : AtCusp p ρ z) (D : Subgroup F) (hD : IsClosed (D : Set F)) {n' : ℕ}
    (y : Fin n' → D) {H1 : Subgroup (padicInertiaSubgroup p)} (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p))) (h : H1 ≤ H0)
    (ρ1 : H1 →* MulAut D) (hr : ∀ σ (d : D), ((ρ1 σ d : D) : F) = ρ ⟨σ, h σ.2⟩ d)
    (hMk : Marked p ρ1 y) (τ : F) (c : Fin n') (hc : Cyc (y c : F) = Cyc (τ⁻¹ * z * τ)) :
    ∃ f : H1 → D, (∀ σ, (f σ : F) = τ⁻¹ * ρ ⟨σ, h σ.2⟩ τ) ∧ Continuous f ∧
      (∀ σ σ', f (σ * σ') = f σ * ρ1 σ (f σ')) ∧ TwistActsByCharacterPower p ρ1 f (1 * y c * 1⁻¹) := by
  have hAct : isJointlyContinuousAction p H0 F ρ := hC.1.2.2.2.2.1
  have hm := ht_loop_mem p hC hz hA D hD y h ρ1 hr hMk τ c hc
  have hcont : Continuous fun σ : H1 => τ⁻¹ * ρ ⟨σ, h σ.2⟩ τ :=
    continuous_const.mul (hAct.comp
      ((continuous_subtype_val.subtype_mk fun σ : H1 => h σ.2).prodMk continuous_const))
  refine ⟨fun σ => ⟨_, hm σ⟩, fun σ => rfl, hcont.subtype_mk _, fun σ σ' => Subtype.ext ?_, ?_⟩
  · have e1 : ρ ⟨(σ * σ' : H1), h (σ * σ').2⟩ τ = ρ ⟨σ, h σ.2⟩ (ρ ⟨σ', h σ'.2⟩ τ) := by
      rw [← MulAut.mul_apply, ← map_mul]
      rfl
    show τ⁻¹ * ρ ⟨(σ * σ' : H1), h (σ * σ').2⟩ τ =
      τ⁻¹ * ρ ⟨σ, h σ.2⟩ τ * ((ρ1 σ ⟨_, hm σ'⟩ : D) : F)
    rw [hr, e1]
    simp only [map_mul, map_inv]
    group
  obtain ⟨ez, hez, hez1, hezσ⟩ := hA
  let e' : Multiplicative ℤ_[p] →* F := (MulAut.conj τ⁻¹).toMonoidHom.comp ez
  have he' : Continuous e' := (ht_c_cont τ⁻¹).comp hez
  have he'a : ∀ u, e' u = τ⁻¹ * ez u * τ := fun u => by simp [e']
  have hy1 : (y c : F) ∈ Cyc (e' (Multiplicative.ofAdd 1)) := by
    rw [he'a, hez1, ← hc]
    exact self_mem_cyc₃ _
  obtain ⟨k, hk⟩ := (CuspDistribution.kap_range p e' he' (y c : F)).1 hy1
  let e2 : Multiplicative ℤ_[p] →* F := e'.comp (padicMulHom p k)
  have he2 : Continuous e2 := he'.comp (padicMulHom_cont p k)
  have he21 : e2 (Multiplicative.ofAdd 1) = y c := by
    show e' (padicMulHom p k (Multiplicative.ofAdd 1)) = y c
    rw [padicMulHom_apply₂, toAdd_ofAdd, mul_one, hk]
  have he2D : ∀ u, e2 u ∈ D := fun u => by
    have h1 := padicInt_hom_mem_cyc p e2 he2 u
    rw [he21] at h1
    exact ht_cyc_le hD (y c).2 h1
  refine ⟨e2.codRestrict D he2D, he2.subtype_mk _, ?_, H1, hH1, le_rfl, fun σ _ => Subtype.ext ?_⟩
  · rw [one_mul, inv_one, mul_one]
    exact Subtype.ext he21
  · have key := grp_loc_ext p (ρ ⟨σ, h σ.2⟩) (continuous_action_mulAut p hAct _) ez hez
      (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) 1 (by rw [hez1, hezσ]; simp) k
    rw [one_mul, inv_one, mul_one] at key
    rw [one_mul, inv_one, mul_one]
    show τ⁻¹ * ρ ⟨σ, h σ.2⟩ τ * ((ρ1 σ (y c) : D) : F) * (τ⁻¹ * ρ ⟨σ, h σ.2⟩ τ)⁻¹ =
      e' (padicMulHom p k (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))
    rw [hr, ← hk, he'a, he'a, padicMulHom_apply₂, toAdd_ofAdd, mul_comm k]
    simp only [map_mul, map_inv, key]
    group
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
