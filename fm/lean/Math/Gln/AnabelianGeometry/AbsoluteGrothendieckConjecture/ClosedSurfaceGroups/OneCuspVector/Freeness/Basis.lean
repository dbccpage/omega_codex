import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.BasisRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.ComponentSum

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PDc p h R)

theorem exists_basis_eigensections (n : ℕ) (y : D.K) (c : Prop) : ∃ (k : ℕ) (b : Fin k → Fin R → IteratedPowerSeries D.K), (∀ i, b i ∈ eigensectionSubmodule D n y c) ∧
    (∀ w ∈ eigensectionSubmodule D n y c, ∃ f : Fin k → TT D.K (D.ρ n), w = ∑ i, f i • b i) ∧
    ∀ f : Fin k → TT D.K (D.ρ n), ∑ i, f i • b i = 0 → f = 0 := by
  obtain ⟨Ξ, hΞ⟩ := D.Xi_ex n
  have := fr_TT_pid D.toPB n
  let G := convergentComponents D n Ξ ⊓ (eigensectionSubmodule D n y c).comap (componentSumMap D n Ξ)
  let Φ : G →ₗ[TT D.K (D.ρ n)] (Ξ × Fin 2 × Fin R → TT D.K (D.ρ n)) :=
    { toFun := fun g q => ⟨PowerSeries.coeff q.2.1 (g.1 q.1 q.2.2), coeff_mem_TT_of_T2 D (g.2.1.1 _ _) _⟩
      map_add' := fun g g' => by funext q; apply Subtype.ext; simp
      map_smul' := fun f g => by
        funext q; apply Subtype.ext
        change PowerSeries.coeff _ ((f • g.1 q.1) q.2.2) = f.1 * _
        rw [TT_smul_eq_C_smul, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_C_mul] }
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    apply Subtype.ext
    refine eq_zero_of_componentSum_eq_zero D hΞ g.2.1 (eigP_eq_zero_of_X_sq_dvd D (g.2.2 : componentSumMap D n Ξ g.1 ∈ eigensectionSubmodule D n y c).2.1 fun r => ?_)
    rw [componentSum_apply]
    refine Finset.dvd_sum fun a ha => Dvd.dvd.mul_left (PowerSeries.X_pow_dvd_iff.2 fun m hm => ?_) _
    exact congrArg Subtype.val (congrFun hg (⟨a, ha⟩, ⟨m, hm⟩, r))
  obtain ⟨k, ⟨b⟩⟩ := fr_pid Φ hΦ
  let Ψ : G →ₗ[TT D.K (D.ρ n)] (Fin R → IteratedPowerSeries D.K) := (componentSumMap D n Ξ).comp G.subtype
  refine ⟨k, fun i => Ψ (b i), fun i => (b i).2.2, fun w hw => ?_, fun f hf => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := exists_componentSum_eq D hΞ hw.1
    refine ⟨fun i => b.repr ⟨g, hg, hw⟩ i, ?_⟩
    simp only [← map_smul, ← map_sum, b.sum_repr]; rfl
  · simp only [← map_smul, ← map_sum] at hf
    have h1 : (∑ i, f i • b i) = 0 := Subtype.ext (eq_zero_of_componentSum_eq_zero D hΞ (∑ i, f i • b i).2.1 hf)
    funext i
    exact Fintype.linearIndependent_iff.1 b.linearIndependent f h1 i

theorem res0_sum_smul {n k : ℕ} (f : Fin k → TT D.K (D.ρ n)) (b : Fin k → Fin R → IteratedPowerSeries D.K) :
    (fun r => restrictYZero ((∑ i, f i • b i) r)) =
      ∑ i, PowerSeries.constantCoeff (f i : PowerSeries D.K) • fun r => restrictYZero (b i r) := by
  funext r
  simp only [Finset.sum_apply, map_sum, TT_smul_eq_C_smul, Pi.smul_apply, smul_eq_mul, map_mul, fr_res_C,
    PowerSeries.smul_eq_C_mul]

theorem linearIndependent_res0_basis {n k : ℕ} {y : D.K} {c : Prop} {b : Fin k → Fin R → IteratedPowerSeries D.K} (h1 : ∀ i, b i ∈ eigensectionSubmodule D n y c)
    (h2 : ∀ w ∈ eigensectionSubmodule D n y c, ∃ f : Fin k → TT D.K (D.ρ n), w = ∑ i, f i • b i)
    (h3 : ∀ f : Fin k → TT D.K (D.ρ n), ∑ i, f i • b i = 0 → f = 0) :
    LinearIndependent D.K (fun i => fun r => restrictYZero (b i r)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let f : Fin k → TT D.K (D.ρ n) := fun i => ⟨PowerSeries.C (a i), fr_C_TT (D.ρ_pos n) _⟩
  have hw : ∑ i, f i • b i ∈ eigensectionSubmodule D n y c := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h1 i)
  have h0 := res0_sum_smul D f b
  simp only [f, PowerSeries.constantCoeff_C] at h0
  rw [ha] at h0
  choose w' hA hw' using fun r => D.A_divX le_top ((fr_mem _ _ _).1 (hw.1 r)) (congrFun h0 r)
  let Y : TT D.K (D.ρ n) := ⟨PowerSeries.X, fr_X_TT (D.ρ_pos n)⟩
  have e : ∑ i, f i • b i = Y • w' := by rw [TT_smul_eq_C_smul]; exact funext hw'
  have hE : w' ∈ eigensectionSubmodule D n y c :=
    mem_eigensections_of_C_smul_mem D PowerSeries.X_ne_zero (fun r => (fr_mem _ _ _).2 (hA r)) (by rw [e, TT_smul_eq_C_smul] at hw; exact hw)
  obtain ⟨f', rfl⟩ := h2 w' hE
  have h4 := h3 (fun i => f i - Y * f' i) (by
    simp only [sub_smul, Finset.sum_sub_distrib, e, Finset.smul_sum, mul_smul, sub_self])
  have h5 := congrArg (fun t : TT D.K (D.ρ n) => PowerSeries.constantCoeff (t : PowerSeries D.K)) (congrFun h4 i)
  simpa [f, Y] using h5

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
