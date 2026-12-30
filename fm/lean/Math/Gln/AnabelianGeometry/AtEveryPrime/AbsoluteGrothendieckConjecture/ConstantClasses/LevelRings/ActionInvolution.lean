import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ActionInvolution
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.ComponentNorm

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
open Classical

noncomputable section

namespace PBAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.PB
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PBAtEveryPrime p h)

theorem lp_A_pow {n : ℕ} {F' : Subfield D.K} (hF : D.F ≤ F') {f : IteratedPowerSeries D.K} (hf : D.A n F' f) (k : ℕ) :
    D.A n F' (f ^ k) := by
  obtain ⟨S, hS⟩ := D.A_ring n hF; exact (hS _).1 (S.pow_mem ((hS _).2 hf) k)

theorem lp_a2_P {n : ℕ} {F' : Subfield D.K} (σ : D.Γ) (hst : ∀ c ∈ F', σ • c ∈ F') (hck : D.ck σ ∈ F')
    {g : IteratedPowerSeries D.K} (hg : D.lpP n F' g) : D.lpP n F' (D.a2 σ g) ∧ D.ga n (D.a2 σ g) = D.ga n g := by
  have hσ : ∀ a : D.K, ‖(MulSemiringAction.toRingHom D.Γ D.K σ) a‖ = ‖a‖ := fun a => D.isom σ a
  have h1 := twoVarTate_coeffMapRescale_iff_and_gaussNorm (r := D.r n) (ρ := D.ρ n) hσ (D.norm_ck_eq_one σ) g
  refine ⟨⟨h1.1.2 hg.1, fun i j => ?_⟩, h1.2⟩
  unfold PBAtEveryPrime.a2; rw [planeCoeff_coeffMapRescale]
  exact F'.mul_mem (F'.pow_mem hck i) (hst _ (hg.2 i j))

theorem lp_a2_sum {n : ℕ} {F' : Subfield D.K} (σ : D.Γ) {f : IteratedPowerSeries D.K} {T : Finset (Fin h → ℤ_[p])}
    {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hg : D.IsLevelDecomposition₂ n F' f T g) :
    D.a2 σ f = ∑ a ∈ T, D.br (D.act σ a) * D.a2 σ (g a) := by
  rw [(D.lp_rn_iff.1 hg).1, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_mul, D.planeAction_bracket]

theorem lp_a2_A {n : ℕ} {F' : Subfield D.K} (hF : D.F ≤ F') (σ : D.Γ) (hst : ∀ c ∈ F', σ • c ∈ F')
    (hck : D.ck σ ∈ F') {f : IteratedPowerSeries D.K} (hf : D.A n F' f) : D.A n F' (D.a2 σ f) := by
  obtain ⟨T, g, hg⟩ := hf
  rw [D.lp_a2_sum σ hg]
  exact D.lp_A_of hF T _ _ fun a ha => (D.lp_a2_P σ hst hck ((D.lp_rn_iff.1 hg).2 a ha)).1

theorem componentNorm_planeAction_le {n : ℕ} (σ : D.Γ) {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) : D.gn n (D.a2 σ f) ≤ D.gn n f := by
  obtain ⟨Ξ, G, -, hG, b1⟩ := D.exists_decomposition_gaussNorm_le_componentNorm hf
  rw [D.lp_a2_sum σ hG]
  have hP := fun a ha => D.lp_a2_P σ (fun c _ => Subfield.mem_top (σ • c)) (Subfield.mem_top _)
    ((D.lp_rn_iff.1 hG).2 a ha)
  obtain ⟨S, H, hH, hb⟩ := D.lp_family le_top Ξ _ _ fun a ha => (hP a ha).1
  exact D.componentNorm_le_of_decomposition hH (D.componentNorm_nonneg n f) (hb _ (D.componentNorm_nonneg n f) fun a ha => by rw [(hP a ha).2]; exact b1 a ha)

theorem lp_a2_inv (σ : D.Γ) (f : IteratedPowerSeries D.K) : D.a2 σ⁻¹ (D.a2 σ f) = f := by
  rw [← D.a2_mul, inv_mul_cancel, D.a2_one]

theorem componentNorm_planeAction {n : ℕ} (σ : D.Γ) {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) : D.gn n (D.a2 σ f) = D.gn n f := by
  refine le_antisymm (D.componentNorm_planeAction_le σ hf) ?_
  have h1 : D.A n ⊤ (D.a2 σ f) :=
    D.lp_a2_A le_top σ (fun c _ => Subfield.mem_top (σ • c)) (Subfield.mem_top _) hf
  have := D.componentNorm_planeAction_le σ⁻¹ h1
  rwa [D.lp_a2_inv] at this

theorem A_a2 {n : ℕ} (σ : D.Γ) {f : IteratedPowerSeries D.K} : (D.A n ⊤ f → D.A n ⊤ (D.a2 σ f) ∧ D.gn n (D.a2 σ f) = D.gn n f ∧
    D.sp n (D.a2 σ f) = D.sp n f) ∧ (D.A n D.F f → D.A n D.F (D.a2 σ f)) := by
  refine ⟨fun hf => ⟨D.lp_a2_A le_top σ (fun c _ => Subfield.mem_top (σ • c)) (Subfield.mem_top _) hf,
    D.componentNorm_planeAction σ hf, ?_⟩, fun hf => D.lp_a2_A le_rfl σ (D.F_stab σ) (D.io_mem_field _) hf⟩
  unfold PBAtEveryPrime.sp ConstantClassPlane.sp
  congr 1; ext k
  change D.gn n (D.a2 σ f ^ (k + 1)) ^ _ = D.gn n (f ^ (k + 1)) ^ _
  rw [← map_pow, D.componentNorm_planeAction σ (D.lp_A_pow le_top hf _)]

theorem levelComponent_planeInvolution_and_gaussNorm {n : ℕ} {F' : Subfield D.K} {g : IteratedPowerSeries D.K} (hg : D.lpP n F' g) :
    D.lpP n F' (io2 g) ∧ D.ga n (io2 g) = D.ga n g := by
  have h1 := twoVarTate_planeInvolution_iff_and_gaussNorm (r := D.r n) (ρ := D.ρ n) g
  refine ⟨⟨h1.1.2 hg.1, fun i j => ?_⟩, h1.2⟩
  rw [planeCoeff_planeInvolution]; exact F'.mul_mem (F'.pow_mem (F'.neg_mem F'.one_mem) _) (hg.2 i j)

theorem planeInvolution_eq_sum_of_decomposition {n : ℕ} {F' : Subfield D.K} {f : IteratedPowerSeries D.K} {T : Finset (Fin h → ℤ_[p])}
    {g : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hg : D.IsLevelDecomposition₂ n F' f T g) : io2 f = ∑ a ∈ T, D.br (-a) * io2 (g a) := by
  rw [(D.lp_rn_iff.1 hg).1, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_mul, D.planeInvolution_bracket]

theorem levelRing_planeInvolution {n : ℕ} {F' : Subfield D.K} {f : IteratedPowerSeries D.K} (hf : D.A n F' f) : D.A n F' (io2 f) := by
  obtain ⟨T, g, hg⟩ := hf
  have hg' := D.lp_rn_iff.1 hg
  refine ⟨T.image (fun a => -a), fun b => io2 (g (-b)), D.lp_rn_iff.2 ⟨?_, fun b hb => ?_⟩⟩
  · rw [D.planeInvolution_eq_sum_of_decomposition hg, Finset.sum_image (fun x _ y _ hxy => neg_injective hxy)]
    simp only [neg_neg]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [neg_neg]; exact (D.levelComponent_planeInvolution_and_gaussNorm (hg'.2 a ha)).1

theorem componentNorm_planeInvolution_le {n : ℕ} {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) : D.gn n (io2 f) ≤ D.gn n f := by
  obtain ⟨Ξ, G, -, hG, b1⟩ := D.exists_decomposition_gaussNorm_le_componentNorm hf
  rw [D.planeInvolution_eq_sum_of_decomposition hG]
  have hP := fun a ha => D.levelComponent_planeInvolution_and_gaussNorm ((D.lp_rn_iff.1 hG).2 a ha)
  obtain ⟨S, H, hH, hb⟩ := D.lp_family le_top Ξ _ _ fun a ha => (hP a ha).1
  exact D.componentNorm_le_of_decomposition hH (D.componentNorm_nonneg n f) (hb _ (D.componentNorm_nonneg n f) fun a ha => by rw [(hP a ha).2]; exact b1 a ha)

theorem componentNorm_planeInvolution {n : ℕ} {f : IteratedPowerSeries D.K} (hf : D.A n ⊤ f) : D.gn n (io2 f) = D.gn n f := by
  refine le_antisymm (D.componentNorm_planeInvolution_le hf) ?_
  have := D.componentNorm_planeInvolution_le (D.levelRing_planeInvolution hf)
  rwa [planeInvolution_planeInvolution] at this

theorem A_io2 {n : ℕ} {F' : Subfield D.K} {f : IteratedPowerSeries D.K} (hf : D.A n F' f) :
    D.A n F' (io2 f) ∧ D.gn n (io2 f) = D.gn n f ∧ D.sp n (io2 f) = D.sp n f := by
  have hf' : D.A n ⊤ f := D.levelRing_mono_subfield n le_top hf
  refine ⟨D.levelRing_planeInvolution hf, D.componentNorm_planeInvolution hf', ?_⟩
  unfold PBAtEveryPrime.sp ConstantClassPlane.sp
  congr 1; ext k
  change D.gn n (io2 f ^ (k + 1)) ^ _ = D.gn n (f ^ (k + 1)) ^ _
  rw [← map_pow, D.componentNorm_planeInvolution (D.lp_A_pow le_top hf' _)]

end PBAtEveryPrime

end

end AbsoluteGrothendieck.ConstantClassPlane
