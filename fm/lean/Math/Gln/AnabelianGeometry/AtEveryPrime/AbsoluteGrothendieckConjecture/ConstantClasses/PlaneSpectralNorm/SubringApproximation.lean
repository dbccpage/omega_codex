import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.SubringApproximation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.SpectralNorm

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : AbsoluteGrothendieck.ConstantClassPlane.PBAtEveryPrime p h)

theorem levelConvergent_mul_atEveryPrime {n : ℕ} {f g : IteratedPowerSeries D.K} (hf : T2 (D.r n) (D.ρ n) f) (hg : T2 (D.r n) (D.ρ n) g) :
    T2 (D.r n) (D.ρ n) (f * g) := by
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) (D.r_pos n) (D.ρ_pos n)
  exact (hS _).1 (S.mul_mem ((hS _).2 hf) ((hS _).2 hg))

theorem T2_sub_atEveryPrime {n : ℕ} {f g : IteratedPowerSeries D.K} (hf : T2 (D.r n) (D.ρ n) f) (hg : T2 (D.r n) (D.ρ n) g) :
    T2 (D.r n) (D.ρ n) (f - g) := by
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) (D.r_pos n) (D.ρ_pos n)
  exact (hS _).1 (S.sub_mem ((hS _).2 hf) ((hS _).2 hg))

theorem mem_levelRing_of_convergent_atEveryPrime {n : ℕ} {f : IteratedPowerSeries D.K} (hf : T2 (D.r n) (D.ρ n) f) : D.A n ⊤ f :=
  D.A_T2 n hf (fun _ _ => Subfield.mem_top _)

theorem ga_nonneg_atEveryPrime (n : ℕ) (f : IteratedPowerSeries D.K) : 0 ≤ D.ga n f :=
  Real.iSup_nonneg fun q => by
    have := (D.r_pos n).le; have := (D.ρ_pos n).le; positivity

theorem ga_mul_eq_atEveryPrime {n : ℕ} {k f : IteratedPowerSeries D.K} (hk : T2 (D.r n) (D.ρ n) k) (hf : T2 (D.r n) (D.ρ n) f) :
    D.ga n (k * f) = D.ga n k * D.ga n f := by
  have hA := mem_levelRing_of_convergent_atEveryPrime D hf
  rw [← (D.componentNorm_eq_and_mul (levelConvergent_mul_atEveryPrime D hk hf) hA).1, (D.componentNorm_eq_and_mul hk hA).2, (D.componentNorm_eq_and_mul hf hA).1]

theorem ga_pos_of_ne_zero_atEveryPrime {n : ℕ} {k : IteratedPowerSeries D.K} (hk : T2 (D.r n) (D.ρ n) k) (h0 : k ≠ 0) : 0 < D.ga n k := by
  rcases (ga_nonneg_atEveryPrime D n k).lt_or_eq with h | h
  · exact h
  · exfalso; apply h0
    have hA := mem_levelRing_of_convergent_atEveryPrime D hk
    rw [← D.componentNorm_eq_zero_iff hA, (D.componentNorm_eq_and_mul hk hA).1, ← h]

theorem lipschitz_abs_spectralNorm_sub_le_gn_sub_atEveryPrime {n : ℕ} {a b : IteratedPowerSeries D.K} (ha : D.A n ⊤ a) (hb : D.A n ⊤ b) :
    |D.sp n a - D.sp n b| ≤ D.gn n (a - b) := by
  obtain ⟨S, hS⟩ := D.A_ring n (F' := ⊤) le_top
  have hab : D.A n ⊤ (a - b) := (hS _).1 (S.sub_mem ((hS _).2 ha) ((hS _).2 hb))
  have hba : D.A n ⊤ (b - a) := (hS _).1 (S.sub_mem ((hS _).2 hb) ((hS _).2 ha))
  have e1 : D.sp n a ≤ D.sp n b + D.gn n (a - b) := by
    have := D.levelSpectralNorm_add_le_max hb hab
    rw [add_sub_cancel] at this
    refine this.trans (max_le ?_ ?_)
    · linarith [(D.componentNorm_nonneg_and_spectralNorm_nonneg n (a - b)).1]
    · linarith [D.levelSpectralNorm_le_levelNorm hab, (D.componentNorm_nonneg_and_spectralNorm_nonneg n b).2]
  have e2 : D.sp n b ≤ D.sp n a + D.gn n (a - b) := by
    have := D.levelSpectralNorm_add_le_max ha hba
    rw [add_sub_cancel] at this
    have hn : D.gn n (b - a) = D.gn n (a - b) := by
      rw [← neg_sub, (D.componentNorm_neg_and_spectralNorm_neg n _).1]
    refine this.trans (max_le ?_ ?_)
    · linarith [(D.componentNorm_nonneg_and_spectralNorm_nonneg n (a - b)).1]
    · linarith [D.levelSpectralNorm_le_levelNorm hba, (D.componentNorm_nonneg_and_spectralNorm_nonneg n a).2]
  rw [abs_le]; constructor <;> linarith

end

end AbsoluteGrothendieck.ConstantClassPlane.Norm
