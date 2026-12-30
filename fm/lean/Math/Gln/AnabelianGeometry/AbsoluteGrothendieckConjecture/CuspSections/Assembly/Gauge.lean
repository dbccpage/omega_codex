import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
  AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {ρ : H →* MulAut V} {R : ℕ}
  {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}

theorem top_near_all (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {P : H → Prop} (h : ∀ σ, P σ) : Near p H P :=
  ⟨H, hH, le_rfl, fun σ _ => h σ⟩

theorem cocycle_const_one (hH : IsOpen (H : Set (padicInertiaSubgroup p))) : Coc p ρ (fun _ => 1) :=
  ⟨H, hH, le_rfl, continuousOn_const, fun σ τ _ _ => by simp⟩

def gg (ρ : H →* MulAut V) (τ : V) (f : H → V) : H → V := fun σ => τ * f σ * (ρ σ τ)⁻¹

theorem cocycle_gauge_transform (hA : isJointlyContinuousAction p H V ρ) (τ : V) {f : H → V} (hf : Coc p ρ f) :
    Coc p ρ (gg p ρ τ f) := by
  obtain ⟨H1, ho, hle, hc, hm⟩ := hf
  have h1 : Continuous fun σ : H => ρ σ τ := hA.comp (continuous_id.prodMk continuous_const)
  refine ⟨H1, ho, hle, (continuousOn_const.mul hc).mul h1.inv.continuousOn, fun σ σ' h h' => ?_⟩
  simp only [gg, hm σ σ' h h', map_mul, map_inv, MulAut.mul_apply]
  group

theorem twistActsByCharacterPower_gauge (τ : V) {f : H → V} {z : V} (hf : TwistActsByCharacterPower p ρ f z) :
    TwistActsByCharacterPower p ρ (gg p ρ τ f) (τ * z * τ⁻¹) := by
  obtain ⟨e, hc, h1, H1, ho, hle, hm⟩ := hf
  refine ⟨(MulAut.conj τ).toMonoidHom.comp e, ?_, ?_, H1, ho, hle, fun σ h => ?_⟩
  · exact (continuous_const.mul hc).mul continuous_const
  · simp [h1]
  · have := hm σ h
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← this, gg,
      map_mul, map_inv]
    group

theorem seriesLinearPart_truncOne : seriesLinearPart (truncOne : W0 R 2 → ℂ_[p]) = 0 := by
  funext i; simp [seriesLinearPart, truncOne]

theorem seriesLinearPart_magnusTruncation_mul (hμ : IsMagnusSeries₂ p b μ) (u v : V) :
    seriesLinearPart (mu0 p μ 2 (u * v)) = seriesLinearPart (mu0 p μ 2 u) + seriesLinearPart (mu0 p μ 2 v) := by
  rw [magnusTruncation_mul p hμ, seriesLinearPart_truncMul, magnusTruncation_emptyWord p hμ, magnusTruncation_emptyWord p hμ, one_smul, one_smul, add_comm]

theorem seriesLinearPart_magnusTruncation_one (hμ : IsMagnusSeries₂ p b μ) : seriesLinearPart (mu0 p μ 2 (1 : V)) = 0 := by
  rw [magnusTruncation_one p hμ, seriesLinearPart_truncOne]

theorem seriesLinearPart_magnusTruncation_inv (hμ : IsMagnusSeries₂ p b μ) (u : V) :
    seriesLinearPart (mu0 p μ 2 u⁻¹) = - seriesLinearPart (mu0 p μ 2 u) := by
  have := seriesLinearPart_magnusTruncation_mul p hμ u⁻¹ u
  rw [inv_mul_cancel, seriesLinearPart_magnusTruncation_one p hμ] at this
  exact eq_neg_of_add_eq_zero_left this.symm

theorem seriesLinearPart_eq_neg_of_truncMul_eq_one {u u' : W0 R 2 → ℂ_[p]} (h : u emptyWord = 1) (h' : u' emptyWord = 1)
    (hm : truncMul u u' = truncOne) : seriesLinearPart u' = - seriesLinearPart u := by
  have := seriesLinearPart_truncMul u u'
  rw [hm, seriesLinearPart_truncOne, h, h', one_smul, one_smul] at this
  exact eq_neg_of_add_eq_zero_left this.symm

variable (hEX : EX_Cut p) (hL : DerivativeLeibnizRule p) (hBAS : BasicProperties₂ p) (hB : IsFreeProPContinuousAction p H V ρ b)
  (hμ : IsMagnusSeries₂ p b μ)
include hEX hL hBAS hB hμ

theorem trivialSection_gauge {K : Submodule ℂ_[p] (Fin R → ℂ_[p])} (τ : V) {f : H → V} (hf : Coc p ρ f) {g : V}
    (ht : Tr p ρ μ K f g) : Tr p ρ μ K (gg p ρ τ f) (g * τ⁻¹) := by
  intro Θ hΘ
  obtain ⟨Θ1, h1⟩ := hEX H V ρ R b μ hB hμ 2 _ _ (cocycle_gauge_transform p hB.2.2.2.2 τ hf) hf
  obtain ⟨Θ2, h2⟩ := hEX H V ρ R b μ hB hμ 2 _ _ hf (cocycle_const_one p hB.2.1)
  obtain ⟨u, hu0, hu, hK⟩ := ht Θ2 h2
  have hfix := (hBAS H V ρ R b μ hμ).2.2.1 2 _ _ Θ1 h1 τ
    (top_near_all p hB.2.1 fun σ => by simp only [gg]; group)
  refine ⟨truncMul (mu0 p μ 2 τ) u, ?_, ?_, ?_⟩
  · rw [truncMul_emptyWord, magnusTruncation_emptyWord p hμ, hu0, one_mul]
  · rw [hL H V ρ R b μ hμ 2 _ _ _ Θ1 Θ2 Θ h1 h2 hΘ, hfix, hu, zero_truncMul, truncMul_zero, add_zero]
  · rw [seriesLinearPart_truncMul, magnusTruncation_emptyWord p hμ, hu0, one_smul, one_smul, seriesLinearPart_magnusTruncation_mul p hμ, seriesLinearPart_magnusTruncation_inv p hμ]
    convert hK using 1
    abel

theorem top_inv {n : ℕ} {f f' : H → V} (hf : Coc p ρ f) {Θ1 Θ2 : W0 R n → W0 R n → ℂ_[p]}
    (h1 : Der p ρ μ n f f' Θ1) (h2 : Der p ρ μ n f' f Θ2) {u u' : W0 R n → ℂ_[p]}
    (hu : infiniteMatrixMulVec p Θ1 u = 0) (hm : truncMul u u' = truncOne) (hm' : truncMul u' u = truncOne) :
    infiniteMatrixMulVec p Θ2 u' = 0 := by
  obtain ⟨Θ3, h3⟩ := hEX H V ρ R b μ hB hμ n _ _ hf hf
  have hfix := (hBAS H V ρ R b μ hμ).2.2.1 n _ _ Θ3 h3 1
    (top_near_all p hB.2.1 fun σ => by simp)
  have := hL H V ρ R b μ hμ n _ _ _ Θ1 Θ2 Θ3 h1 h2 h3 u u'
  rw [hm, ← magnusTruncation_one p hμ, hfix, hu, zero_truncMul, zero_add] at this
  have h4 := congrArg (truncMul u') this
  rw [← truncMul_assoc, hm', truncOne_truncMul, truncMul_zero] at h4
  exact h4.symm

theorem top_ker {Θ0 : W0 R 2 → W0 R 2 → ℂ_[p]} (h0 : Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ0)
    {f : H → V} (hf : Coc p ρ f) {Θ : W0 R 2 → W0 R 2 → ℂ_[p]} (h1 : Der p ρ μ 2 f (fun _ => 1) Θ)
    {u w : W0 R 2 → ℂ_[p]} (hu0 : u emptyWord = 1) (hu : infiniteMatrixMulVec p Θ u = 0) (k : ℤ)
    (hw : infiniteMatrixMulVec p Θ w = (k : ℂ_[p]) • w) : seriesLinearPart w - w emptyWord • seriesLinearPart u ∈ KK p Θ0 := by
  obtain ⟨u', h', hm, hm'⟩ := exists_truncMul_inverse u hu0
  obtain ⟨Θ2, h2⟩ := hEX H V ρ R b μ hB hμ 2 _ _ (cocycle_const_one p hB.2.1) hf
  have hi := top_inv p hEX hL hBAS hB hμ hf h1 h2 hu hm hm'
  refine Submodule.subset_span ⟨truncMul u' w, k, ?_, ?_⟩
  · rw [hL H V ρ R b μ hμ 2 _ _ _ Θ2 Θ Θ0 h2 h1 h0, hi, hw, zero_truncMul, zero_add, truncMul_smul]
  · rw [seriesLinearPart_truncMul, h', one_smul, seriesLinearPart_eq_neg_of_truncMul_eq_one p hu0 h' hm, smul_neg, sub_eq_add_neg]

theorem top_conj {Θ0 : W0 R 2 → W0 R 2 → ℂ_[p]} (h0 : Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ0)
    {f : H → V} (hf : Coc p ρ f) {Θ Θf : W0 R 2 → W0 R 2 → ℂ_[p]}
    (h1 : Der p ρ μ 2 f (fun _ => 1) Θ) (h2 : Der p ρ μ 2 f f Θf)
    {u w : W0 R 2 → ℂ_[p]} (hu0 : u emptyWord = 1) (hu : infiniteMatrixMulVec p Θ u = 0) (k : ℤ)
    (hw : infiniteMatrixMulVec p Θf w = (k : ℂ_[p]) • w) : seriesLinearPart w ∈ KK p Θ0 := by
  have := top_ker p hEX hL hBAS hB hμ h0 hf h1 hu0 hu k (w := truncMul w u) (by
    rw [hL H V ρ R b μ hμ 2 _ _ _ Θf Θ Θ h2 h1 h1, hu, hw, truncMul_zero, add_zero, smul_truncMul])
  rw [seriesLinearPart_truncMul, truncMul_emptyWord, hu0, one_smul, mul_one] at this
  convert this using 1
  abel

theorem top_tr_two {Θ0 : W0 R 2 → W0 R 2 → ℂ_[p]} (h0 : Der p ρ μ 2 (fun _ => 1) (fun _ => 1) Θ0)
    {f : H → V} (hf : Coc p ρ f) {g g' : V} (h : Tr p ρ μ (KK p Θ0) f g)
    (h' : Tr p ρ μ (KK p Θ0) f g') : seriesLinearPart (mu0 p μ 2 (g⁻¹ * g')) ∈ KK p Θ0 := by
  obtain ⟨Θ, h1⟩ := hEX H V ρ R b μ hB hμ 2 _ _ hf (cocycle_const_one p hB.2.1)
  obtain ⟨u, hu0, hu, hK⟩ := h Θ h1
  obtain ⟨w, hw0, hw, hK'⟩ := h' Θ h1
  have := top_ker p hEX hL hBAS hB hμ h0 hf h1 hu0 hu 0 (w := w) (by rw [hw]; simp)
  rw [hw0, one_smul] at this
  rw [seriesLinearPart_magnusTruncation_mul p hμ, seriesLinearPart_magnusTruncation_inv p hμ]
  have h3 := (KK p Θ0).sub_mem ((KK p Θ0).sub_mem hK' hK) this
  convert h3 using 1
  abel

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
