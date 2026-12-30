import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.FiniteGeneration.Coefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineFunctions.PrincipalIdealRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.BoundedConnection.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SolutionFiniteGeneration
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ}

theorem fg_div {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} (Q : LeafAlmostInvariantDescent.DiscCoordinates β) (hG : Gen β r)
    {d : PS m CC} (hd : d ∈ HolomorphicFunctions β r) (d0 : d ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ HolomorphicFunctions β r, ∀ K : ℝ, 0 ≤ K → HLe β r (g * d) K → HLe β r g (C * K) := by
  obtain ⟨C, hC, hdn⟩ := nu_down Q hG
  have hp : 0 < Q.nu r d := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_pos (nu_rho_pos Q hG) (nu_restr Q hG hd) fun e => d0
    (coordSubst_injective Q.l_zero Q.l_one (by rw [e, ← coordSubstHom_apply Q.l_zero, map_zero]))
  refine ⟨C / Q.nu r d, div_nonneg hC hp.le, fun g hg K hK h1 => ?_⟩
  have h2 := nu_up Q hG hK h1
  rw [nu_mul Q hG hg hd, ← le_div_iff₀ hp] at h2
  exact HLe_mono (hdn g hg) ((mul_le_mul_of_nonneg_left h2 hC).trans (le_of_eq (by ring)))

theorem fg_mem_one {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ} (hr : ∀ i, 0 < r i) (h0 : β 0 0 = 0)
    (f : PS 0 CC) : tailSeriesInclusion (m := 1) f ∈ HolomorphicFunctions β r ↔ f ∈ HolomorphicFunctions (fun i : Fin 1 => β i.succ) fun i => r i.succ := by
  constructor
  · rintro ⟨K, T, g, e, hg⟩
    have e1 : f = firstVariableCoeff (m := 1) 0 (tailSeriesInclusion f) := by
      have := firstVariableCoeff_tailSeriesInclusion_mul (m := 1) 0 f 1
      rw [mul_one] at this
      rw [this, firstVariableCoeff, map_one, PowerSeries.coeff_zero_one, mul_one]
    refine ⟨K, ?_⟩
    rw [e1, e, firstVariableCoeff, map_sum, map_sum]
    refine HLe_sum (fun i => (hr _).le) _ _ fun a ha => ?_
    rw [map_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change HLe _ _ (firstVariableCoeff (m := 1) 0 _ * firstVariableCoeff (m := 1) 0 _) _
    rw [firstVariableCoeff_exp, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul]
    have h1 := series_bound_firstVariableCoeff (hr 0) (hg a ha) 0
    rw [pow_zero, mul_one] at h1
    exact HLe_ex (β := fun i : Fin 1 => β i.succ) (fun i => a i.succ) ((fg_Le_iff _ _ _).2 h1)
  · rintro ⟨K, T, g, rfl, hg⟩
    refine ⟨K, ?_⟩
    rw [map_sum]
    refine HLe_sum (fun i => (hr _).le) _ _ fun a ha => ?_
    have e : (Fin.cons 0 fun i : Fin 1 => β i.succ (a i) : Fin 2 → CC) =
        fun i => β i ((Fin.cons 0 a : Fin 2 → Fin h → ℤ_[p]) i) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [h0]
    have e2 : tailSeriesInclusion (m := 1) (ex fun i : Fin 1 => β i.succ (a i)) = _ := tailSeriesInclusion_exp (m := 1) _
    rw [map_mul, e2, e]
    exact HLe_ex _ (series_bound_tailSeriesInclusion (Le_nonneg (fun i => (hr _).le) (hg a ha)) ((fg_Le_iff _ _ _).1 (hg a ha)))

theorem fg_pid [CompleteSpace CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC}
    {r : Fin (m + 1) → ℝ} (hm : m ≤ 1) (hL : LeafAlmostInvariantDescent.Lin io β) (hG : Gen β r) (O : Subring (MvPowerSeries (Fin m) CC))
    (hO : ∀ f, f ∈ O ↔ tailSeriesInclusion f ∈ HolomorphicFunctions β r) : IsPrincipalIdealRing O := by
  have hβ := beta_add_of_lin io fun i => (hL.2 i).2
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · let φ : CC →+* O := (C : CC →+* MvPowerSeries (Fin 0) CC).codRestrict O fun c => by
      rw [hO, tailSeriesInclusion_C]
      exact ⟨_, HLe_C (additiveForm_apply_zero hβ) c⟩
    refine IsPrincipalIdealRing.of_surjective φ fun f => ⟨coeff 0 f.1, Subtype.ext ?_⟩
    ext I
    rw [Subsingleton.elim I 0]
    simp [φ]
  · refine LeafAlmostInvariantDescent.LineFunctions.n2_pid io (fun i : Fin 1 => β i.succ) (fun i => r i.succ) ⟨hL.1, fun i => hL.2 _⟩
      (fun i => hG _) O fun f => ?_
    rw [hO, fg_mem_one (fun i => (hG i).1) (additiveForm_apply_zero hβ 0)]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.SolutionFiniteGeneration
