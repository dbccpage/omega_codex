import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.InvariantLift02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.CoordinateLowerBound.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FiniteCentres.ConjugationInvariance02


namespace AbsoluteGrothendieck.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Xx AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Bp
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem hw_cj_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (g : X.F) (hg : ∀ v ∈ V, g * v * g⁻¹ ∈ V) {k : ℤ}
    {φ : V → ℂ_[p]} (hφ : φ ∈ HomsOfWeight₂ p X.ρ V k) : (fun v : V => φ ⟨g * v * g⁻¹, hg v v.2⟩) ∈ HomsOfWeight₂ p X.ρ V k := by
  obtain ⟨H, h1, h2, h3, h4⟩ := hφ
  have hG := X.hyp.1
  have hc : Continuous fun σ : X.H0 => g⁻¹ * X.ρ σ g :=
    continuous_const.mul (hG.2.2.2.2.1.comp (continuous_id.prodMk continuous_const))
  obtain ⟨H', a1, -, a3⟩ := AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction.exists_open_inertia_subgroup_subset_nhds p hG.2.1 _ (hV.preimage hc) (by simp [V.one_mem])
  refine ⟨H ⊓ H', h1.inter a1, inf_le_left.trans h2, (conjugateHomAtEveryPrime g hg ⟨φ, h3⟩).2, fun σ hσ u h => ?_⟩
  have hw : g * (g⁻¹ * X.ρ σ g) * g⁻¹ ∈ V := hg _ (a3 σ hσ.2)
  have e : X.ρ σ (g * u * g⁻¹) = (g * (g⁻¹ * X.ρ σ g) * g⁻¹) * (g * X.ρ σ u * g⁻¹) *
      (g * (g⁻¹ * X.ρ σ g) * g⁻¹)⁻¹ := by simp [mul_assoc]
  have hm : X.ρ σ (g * u * g⁻¹) ∈ V := e ▸ mul_mem (mul_mem hw (hg _ h)) (inv_mem hw)
  rw [← h4 σ hσ.1 ⟨_, hg _ u.2⟩ hm]
  exact (HC_apply_conj₂_atEveryPrime h3 ⟨_, hw⟩ ⟨_, hg _ h⟩).symm.trans (congrArg φ (Subtype.ext e.symm))

theorem finiteCentre_span_cj_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (g : X.F) (hg : ∀ v ∈ V, g * v * g⁻¹ ∈ V) {k : ℤ}
    {φ : V → ℂ_[p]} (hφ : φ ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ V k)) :
    (fun v : V => φ ⟨g * v * g⁻¹, hg v v.2⟩) ∈ Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ V k) := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ => exact Submodule.subset_span (hw_cj_atEveryPrime hV g hg hφ)
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul s f _ hf => exact Submodule.smul_mem _ s hf

theorem conj_mem_level_of_mem_base_atEveryPrime (S : ScAtEveryPrime A) (l : ℕ) : ∀ g ∈ S.V 0, ∀ v ∈ S.V l, g * v * g⁻¹ ∈ S.V l := fun g hg v hv => by
  have := (S.N_eq l _ ((inl_mem_E0_iff_mem_levelSubgroup_zero₂_atEveryPrime S g).2 hg) v hv).1
  rwa [cj_inl_eq_conj₂_atEveryPrime] at this

theorem isConjInvariantFunctional_lift_atEveryPrime (hI : InAtEveryPrime p) (S : ScAtEveryPrime A) (l : ℕ) {d : X.F} (hd : d ∈ S.V 0) {y : S.J l → ℂ_[p]}
    (hy : ∀ i, ∑ j, S.N l (SemidirectProduct.inl d) i j * y j = y i) {𝒴 : ContinuousPadicComplexHoms p (S.V l) →ₗ[ℂ_[p]] ℂ_[p]}
    (h𝒴 : IsEvAtEveryPrime (S.z l) y 𝒴) : isConjInvariantFunctionalAtEveryPrime (S.V l) 𝒴 d := fun φ ψ h => by
  obtain ⟨la, hla⟩ := ((weightZeroOneDecomposition_holds₁₁_atEveryPrime hI).1 X _ (S.z l) (S.full l)).1 φ φ.2
  have h1 := finiteCentre_span_cj_atEveryPrime (S.M l).ex.1 d (conj_mem_level_of_mem_base_atEveryPrime S l d hd) hla
  rw [weight_one_lift_apply_eq_atEveryPrime h𝒴 φ la hla, weight_one_lift_apply_eq_atEveryPrime h𝒴 ψ (fun j => ∑ i, la i * S.N l (SemidirectProduct.inl d) i j) ?_]
  · simp only [ap, Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hy]
  · convert h1 using 2 with v
    rw [h v ⟨_, conj_mem_level_of_mem_base_atEveryPrime S l d hd v v.2⟩ rfl]
    have h2 := (S.N_eq l _ ((inl_mem_E0_iff_mem_levelSubgroup_zero₂_atEveryPrime S d).2 hd) v v.2).2
    simp only [cj_inl_eq_conj₂_atEveryPrime, gl_inl_eq_one₃_atEveryPrime, chi_one_eq_one, padicAbsGalois_one_smul, one_mul] at h2
    simp only [h2, Finset.sum_mul, Finset.mul_sum, mul_assoc (la _)]
    rw [Finset.sum_comm]

theorem finiteCentre_est_atEveryPrime {V V' St : Subgroup X.F} (hV' : IsOpen (V' : Set X.F)) (h1 : V' ≤ V) (h2 : V' ≤ St)
    (hn : ∀ g ∈ V, ∀ v ∈ V', g * v * g⁻¹ ∈ V') (hc : ∀ a ∈ V, ∀ b ∈ V, (a * b)⁻¹ * (b * a) ∈ V')
    (𝒴 : ContinuousPadicComplexHoms p V' →ₗ[ℂ_[p]] ℂ_[p]) (hI : ∀ g ∈ St, isConjInvariantFunctionalAtEveryPrime V' 𝒴 g) {C : ℝ}
    (hb : ∀ m : ContinuousPadicComplexHoms p V', (∀ v, ‖(m : V' → ℂ_[p]) v‖ ≤ 1) → ‖𝒴 m‖ ≤ C) {l : X.F → ℤ_[p]} (hl : IsHom p V l)
    {q : ℤ_[p]} (hq : q ≠ 0) (hd : ∀ v ∈ V', q ∣ l v) {s : X.F} (hs : s ∈ V) (hs' : s ∈ St) (h0 : l s = 0) :
    ∃ n : ℕ, s ^ n ∈ V' ∧ ∀ φ : ContinuousPadicComplexHoms p V', (∀ v : V', (φ : V' → ℂ_[p]) v = GaussFieldAbelConverse.zc p (l v)) →
      ‖𝒴 φ‖ ≤ ‖q‖ * (‖(n : ℂ_[p])‖ * C) := by
  classical
  let S : Subgroup X.F :=
    { carrier := {g | (g ∈ V ∧ g ∈ St) ∧ q ∣ l g}
      one_mem' := ⟨⟨one_mem _, one_mem _⟩, hd 1 (one_mem _)⟩
      mul_mem' := fun {a b} ha hb => ⟨⟨mul_mem ha.1.1 hb.1.1, mul_mem ha.1.2 hb.1.2⟩, by
        rw [hl.2 a ha.1.1 b hb.1.1]
        exact dvd_add ha.2 hb.2⟩
      inv_mem' := fun {a} ha => ⟨⟨inv_mem ha.1.1, inv_mem ha.1.2⟩, by
        rw [AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_inv₃ p hl ha.1.1]
        exact ha.2.neg_right⟩ }
  let l' : X.F → ℤ_[p] := fun g => if h : q ∣ l g then h.choose else 0
  have e : ∀ g ∈ S, q * l' g = l g := fun g hg => by
    simp only [l', dif_pos hg.2]
    exact hg.2.choose_spec.symm
  have hl' : IsHom p S l' := by
    refine ⟨?_, fun x hx y hy => mul_left_cancel₀ hq ?_⟩
    · have hi : IsInducing fun z : ℤ_[p] => q * z :=
        ((continuous_const.mul continuous_id).isClosedEmbedding (mul_right_injective₀ hq)).isInducing
      exact hi.continuousOn_iff.2 ((hl.1.mono fun g hg => hg.1.1).congr e)
    · rw [mul_add, e _ hx, e _ hy, e _ (mul_mem hx hy), hl.2 x hx.1.1 y hy.1.1]
  have hVS : V' ≤ S := fun v hv => ⟨⟨h1 hv, h2 hv⟩, hd v hv⟩
  obtain ⟨n, hn1, hn2⟩ := finiteCentre_norm_atEveryPrime hV' hVS (fun g hg => hn g hg.1.1) (fun a ha b hb => hc a ha.1.1 b hb.1.1) 𝒴
    (fun g hg => hI g hg.1.2) hb hl'
  refine ⟨n, hn1 s ⟨⟨hs, hs'⟩, h0 ▸ dvd_zero q⟩, fun φ hφ => ?_⟩
  have hl2 : IsHom p V' l' := ⟨hl'.1.mono hVS, fun x hx y hy => hl'.2 x (hVS hx) y (hVS hy)⟩
  have e2 : φ = GaussFieldAbelConverse.zc p q • (⟨_, zc_comp_isHom_mem_HC_atEveryPrime hl2⟩ : ContinuousPadicComplexHoms p V') := Subtype.ext (funext fun v => by
    rw [hφ, ← e v (hVS v.2), map_mul]
    rfl)
  rw [e2, map_smul, norm_smul, AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂]
  exact mul_le_mul_of_nonneg_left (hn2 _ fun _ => rfl) (norm_nonneg _)

end

end AbsoluteGrothendieck.LevelTower.Fi
