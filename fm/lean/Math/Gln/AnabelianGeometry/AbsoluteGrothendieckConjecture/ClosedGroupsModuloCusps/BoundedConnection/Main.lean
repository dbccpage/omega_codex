import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.BoundedConnection.LaurentComponents
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.Scaling
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.ProductCoordinates

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.BoundedConnection
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

theorem rg_of_lin_of_gen [CompleteSpace CC] {io : ℂ_[p] →+* CC} (hL : LeafAlmostInvariantDescent.Lin io β) (hG : Gen β r) : Rg β r := by
  refine ⟨?_, beta_add_of_lin io fun i => (hL.2 i).2, ⟨∑ i, ∑ l, ‖β i (Pi.single l 1)‖, fun i a => ?_⟩, hG⟩
  · rw [W71.Fn.fn_padic io hL.1 p, padicNorm.padicNorm_p_of_prime]
    simp
  · refine (W71.Fn.fn_beta_le hL.1 (hL.2 i).2 a (e := 1) fun l => PadicInt.norm_le_one _).trans ?_
    rw [one_mul]
    exact Finset.single_le_sum (f := fun i => ∑ l, ‖β i (Pi.single l 1)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem exists_norm_bound_of_mul_holomorphic (Q : LeafAlmostInvariantDescent.DiscCoordinates β) (G : Rg β r) {d : PS m CC} (hd : d ∈ HolomorphicFunctions β r) (d0 : d ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : LeafSeriesFractionField m CC) (K : ℝ), 0 ≤ K → MemLocalizationAwayS β r x → NLe β r (x * ik d) K → NLe β r x (C * K) := by
  obtain ⟨C, hC, hdn⟩ := nu_down Q G.gen
  have hp : 0 < Q.nu r d := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_pos (nu_rho_pos Q G.gen) (nu_restr Q G.gen hd) fun e => d0
    (coordSubst_injective Q.l_zero Q.l_one (by rw [e, ← coordSubstHom_apply Q.l_zero, map_zero]))
  refine ⟨C / Q.nu r d, div_nonneg hC hp.le, fun x K hK ⟨K', a, g, e, hg⟩ hx => ⟨a, g, e, ?_⟩⟩
  have h1 := holomorphicNormLe_of_localizedNormLe_mul_s_pow G (A := a) (g := g * d) hK hx (by rw [map_mul, ← e]; ring)
    (mul_mem_Hl (radius_nonneg_of_Rg G) G.add _ ⟨_, hg⟩ _ hd)
  have h2 := nu_up Q G.gen (mul_nonneg hK (pow_nonneg (radius_nonneg_of_Rg G 0) a)) h1
  rw [nu_mul Q G.gen ⟨_, hg⟩ hd, ← le_div_iff₀ hp] at h2
  exact HLe_mono (hdn g ⟨_, hg⟩) ((mul_le_mul_of_nonneg_left h2 hC).trans (le_of_eq (by ring)))

open Polynomial in
theorem discBound_hasseDeriv_comp_C_sub_X {Γ Γ' : Finset CC} {μ B : ℝ} (hμ : 0 < μ) {P : CC[X]} (hP : PLe Γ' μ P B) {b : CC}
    (hb : ∀ γ ∈ Γ, b - γ ∈ Γ') (j : ℕ) : PLe Γ μ ((hasseDeriv j P).comp (C b - X)) (B / μ ^ j) := by
  intro γ hγ n
  have e : taylor γ ((hasseDeriv j P).comp (C b - X)) = (taylor (b - γ) (hasseDeriv j P)).comp (C (-1) * X) := by
    rw [taylor_apply, taylor_apply, comp_assoc, comp_assoc]
    congr 1
    simp
    ring
  have e2 : hasseDeriv n (hasseDeriv j P) = (n + j).choose n • hasseDeriv (n + j) P :=
    LinearMap.congr_fun (hasseDeriv_comp n j) P
  have h1 := hP _ (hb γ hγ) (n + j)
  rw [taylor_coeff] at h1
  rw [e, comp_C_mul_X_coeff, taylor_coeff, e2, eval_smul, nsmul_eq_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, mul_one, le_div_iff₀ (pow_pos hμ j), mul_assoc, mul_assoc, ← pow_add]
  exact (mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one CC _)).trans h1

theorem os_pol_of_os (L : LeafModule₂ p CC m h R f) (G : Rg L.β r) (hw : L.w 0 = 1) (hT : ∀ i j, L.T i j ∈ HolomorphicFunctions L.β r)
    {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ∀ i, MemLocalizationAwayS L.β r (ψ i)) (Q : Polynomial CC) (i : Fin R) : MemLocalizationAwayS L.β r (L.pol Q ψ i) := by
  have h1 : ∀ k i, L.na^[k] ψ i ∈ localizationAwaySSubring G := fun k => by
    induction k with
    | zero => exact hψ
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact (localizationAwaySSubring G).mul_mem (OS_sK_inv G) ((localizationAwaySSubring G).sub_mem (memLocalization_euler G _ hw (ih i))
        ((localizationAwaySSubring G).sum_mem fun l _ => (localizationAwaySSubring G).mul_mem (ih l) (OS_ik_of_mem_Hl (hT l i))))
  rw [LeafModule₂.pol, Polynomial.sum, Finset.sum_apply]
  exact (localizationAwaySSubring G).sum_mem fun k _ => (localizationAwaySSubring G).mul_mem (OS_ik_of_Le G (gaussLe_C _)) (h1 k i)
end

theorem boundedConnection_holds (p : ℕ) [Fact p.Prime] : RowsToColumnsTransfer p := by
  classical
  intro CC _ _ _ _ _ io m h R f L r Γ μ hL hG hw hT hd d0 h1 ⟨K0, hK0⟩
  have G := rg_of_lin_of_gen hL hG
  have hw0 : L.w 0 = 1 := by rw [hw]; rfl
  have hμ : 0 < μ := (mul_pos_iff_of_pos_right (hG 0).1).1 (zero_lt_one.trans_le h1)
  obtain ⟨Q⟩ := LeafAlmostInvariantDescent.LineCoordinates.productCoordinatesExist_holds p CC io m h L.β hL
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 d0
  obtain ⟨C, hC, hdiv⟩ := exists_norm_bound_of_mul_holomorphic Q G (hd j0) hj0
  obtain ⟨Ξ, hS⟩ := sys_exists G
  obtain ⟨A, hA, hAp⟩ := exists_end_eq_nabla_and_aeval_eq L
  refine ⟨((Ξ 0) ×ˢ Γ).image fun q => L.β 0 q.1 - q.2, fun ψ z zz hψ hW hz h0 hzz => ?_⟩
  have oψ : ∀ i, MemLocalizationAwayS L.β r (ik (ψ i)) := fun i => OS_ik_of_mem_Hl (hψ i).1
  have oz : ∀ i, MemLocalizationAwayS L.β r (ik (z i)) := fun i => OS_ik_of_mem_Hl (hψ i).2
  obtain ⟨K1, hK1, hψB⟩ := exists_uniform_localizedNormLe G (fun q : Fin R × Fin R => ik (ψ q.1) * L.dK q.2 - ik (ψ q.2) * L.dK q.1) fun q =>
    (localizationAwaySSubring G).sub_mem ((localizationAwaySSubring G).mul_mem (oψ _) (OS_ik_of_mem_Hl (hd _))) ((localizationAwaySSubring G).mul_mem (oψ _) (OS_ik_of_mem_Hl (hd _)))
  obtain ⟨K2, hK2, hzB⟩ := exists_uniform_localizedNormLe G _ oz
  let g : ℕ → (Fin R → LeafSeriesFractionField m CC) →ₗ[CC] LeafSeriesFractionField m CC := fun j =>
    { toFun := fun φ => ∑ i, φ i * zz j i
      map_add' := fun φ φ' => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c φ => by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_mul_assoc] }
  have hg : ∀ j φ, g (j + 1) φ = eulerSubOneDivVariable L.w (g j φ) - g j (A φ) := fun j φ => by
    rw [hA]
    change ∑ i, φ i * zz (j + 1) i = (sK m CC)⁻¹ * (EulerDerivationFractionField L.w (∑ i, φ i * zz j i) - ∑ i, φ i * zz j i) -
      ∑ i, ((sK m CC)⁻¹ * (EulerDerivationFractionField L.w (φ i) - ∑ l, φ l * ik (L.T l i))) * zz j i
    have e : ∀ i, zz (j + 1) i = (sK m CC)⁻¹ * (EulerDerivationFractionField L.w (zz j i) + ∑ l, ik (L.T i l) * zz j l - zz j i) := fun i => by
      rw [← hzz, inv_mul_cancel_left₀ sK_ne]
    have e2 : ∑ i, φ i * ∑ l, ik (L.T i l) * zz j l = ∑ i, (∑ l, φ l * ik (L.T l i)) * zz j i := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    simp only [e, fractionEuler_sum, fractionEuler_mul, mul_left_comm _ (sK m CC)⁻¹, mul_assoc (sK m CC)⁻¹, ← Finset.mul_sum, mul_sub,
      mul_add, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [e2]
    ring
  have hF : ∀ (P : Polynomial CC) (B : ℝ), 0 ≤ B → PLe Γ μ P B →
      NLe L.β r (g 0 (Polynomial.aeval A P fun i => ik (ψ i))) (C * (|K0| * B * K1 * K2)) := fun P B hB hP => by
    have h2 := hK0 P B _ K1 hP hW fun i j => hψB (i, j)
    rw [hAp]
    change NLe L.β r (∑ i, L.pol P (fun i => ik (ψ i)) i * zz 0 i) _
    rw [h0]
    refine hdiv _ _ (by positivity)
      ((localizationAwaySSubring G).sum_mem fun i _ => (localizationAwaySSubring G).mul_mem (os_pol_of_os L G hw0 hT oψ P i) (oz i)) ?_
    generalize L.pol P (fun i => ik (ψ i)) = φ at h2 ⊢
    have e0 : ∑ i, L.dK i * ik (z i) = 0 := by
      have := congrArg (ik : PS m CC → LeafSeriesFractionField m CC) hz
      simpa only [map_sum, map_mul, map_zero, LeafModule₂.dK] using this
    have e : (∑ i, φ i * ik (z i)) * ik (L.d j0) = ∑ i, (φ i * L.dK j0 - φ j0 * L.dK i) * ik (z i) := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc (φ j0), ← Finset.mul_sum]
      rw [e0, mul_zero, sub_zero, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
    rw [e]
    exact localizedNormLe_sum G _ _ _ fun i _ => NLe_mul (radius_nonneg_of_Rg G) G.add (NLe_mono (radius_nonneg_of_Rg G 0) (h2 i j0)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K0) hB) hK1)) (hzB i)
  refine ⟨C * (|K0| * K1 * K2), fun P B hB hP => ?_⟩
  have hy : ∀ (ξ : Fin (m + 1) → Fin h → ℤ_[p]) (j : ℕ), ∃ y : (Fin (m + 1) → Fin h → ℤ_[p]) → LeafSeriesFractionField m CC,
      ξ ∈ Fintype.piFinset Ξ → g 0 (Polynomial.aeval A ((Polynomial.hasseDeriv j P).comp
        (Polynomial.C (L.β 0 (ξ 0)) - Polynomial.X)) fun i => ik (ψ i)) = ∑ a ∈ Fintype.piFinset Ξ, y a ∧
        ∀ a, isBoundedLaurentComponent L.β r a (y a) (C * (|K0| * K1 * K2) * B / μ ^ j) := fun ξ j => by
    by_cases hξ : ξ ∈ Fintype.piFinset Ξ
    · have h2 := hF _ _ (by positivity) (discBound_hasseDeriv_comp_C_sub_X hμ hP (b := L.β 0 (ξ 0)) (fun γ hγ => Finset.mem_image.2
        ⟨(ξ 0, γ), Finset.mem_product.2 ⟨Fintype.mem_piFinset.1 hξ 0, hγ⟩, rfl⟩) j)
      obtain ⟨y, e, hy⟩ := CL_dec G hS (by positivity) h2
      exact ⟨y, fun _ => ⟨e, fun a => CL_mono G _ _ _ _ (hy a) (le_of_eq (by ring))⟩⟩
    · exact ⟨0, fun h => absurd h hξ⟩
  choose y hy using hy
  choose ξ0 hξ0 using fun i => (hS i 0).exists
  obtain ⟨w, e, hw'⟩ := components_of_eq_sum_pow_sub_smul (eulerSubOneDivVariable L.w) (Fintype.piFinset Ξ) (fun ξ => L.β 0 (ξ 0)) (isBoundedLaurentComponent L.β r) μ hμ
    (CL_mono G) (isBoundedLaurentComponent_add G) (CL_smul G) isBoundedLaurentComponent_zero (CL_step L G hw h1) (CL_uniq G hS) ξ0
    (Fintype.mem_piFinset.2 fun i => (hξ0 i).1) (P.sum fun j a => a • g j fun i => ik (ψ i)) (P.natDegree + 1)
    (C * (|K0| * K1 * K2) * B) (by positivity) y
    (fun ξ hξ => by
      rw [sum_smul_eq_sum_pow_aeval_hasseDeriv_comp _ A g hg (L.β 0 (ξ 0)) P _ (Nat.lt_succ_self _)]
      exact Finset.sum_congr rfl fun j _ => by rw [(hy ξ j hξ).1])
    (fun ξ hξ j η _ => (hy ξ j hξ).2 η)
  simp only [smul_eq_fraction_C_mul] at e
  change NLe L.β r (P.sum fun j a => ik (MvPowerSeries.C a) * g j fun i => ik (ψ i)) _
  rw [e]
  exact localizedNormLe_sum G _ _ _ fun η hη => CL_NLe G (hw' η hη)

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.BoundedConnection
