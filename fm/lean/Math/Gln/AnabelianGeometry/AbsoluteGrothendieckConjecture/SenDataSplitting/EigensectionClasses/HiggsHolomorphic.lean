import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.ClassStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Eigenfunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HiggsHolomorphyStatement

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.W71.Fn Filter Topology PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g h : ℕ} {G : GaussField₂ p g}

theorem kummer_coefficients_unique (hH : EtaExistsUnique p) {c : G.De → G.CC} {ζ ζ' : Fin g → G.CC} {u u' : G.CC}
    (h1 : G.HoldsOnOpenGaussSubgroup fun σ => (∀ j, σ.1 (ζ j) = ζ j) ∧ c σ - ∑ j, ζ j * G.zp (G.κ j σ) = σ.1 u - u)
    (h2 : G.HoldsOnOpenGaussSubgroup fun σ => (∀ j, σ.1 (ζ' j) = ζ' j) ∧ c σ - ∑ j, ζ' j * G.zp (G.κ j σ) = σ.1 u' - u') : ζ = ζ' := by
  have h3 : G.IsEtaFormOf (fun _ (_ : Fin 1) => 0) fun _ k => (ζ k - ζ' k) / G.θ k := by
    refine ⟨fun _ => u - u', gaussField_eventually_mono (gaussField_eventually_and h1 h2) fun σ hσ => ⟨fun _ k => ?_, fun _ => ?_⟩⟩
    · rw [map_div₀, map_sub, hσ.1.1, hσ.2.1, σ.2.2 _ (theta_mem_baseField G k)]
    · have e : ∀ k, (ζ k - ζ' k) / G.θ k * G.θ k = ζ k - ζ' k := fun k => div_mul_cancel₀ _ (gaussField_theta_ne_zero₂ k)
      simp only [e, sub_mul, Finset.sum_sub_distrib, map_zero, map_sub]
      linear_combination hσ.1.2 - hσ.2.2
  have h4 : G.IsEtaFormOf (fun _ (_ : Fin 1) => 0) fun _ _ => 0 :=
    ⟨0, ∅, fun _ hs => absurd hs (Finset.notMem_empty _), fun σ _ => by simp⟩
  funext k
  have h5 := congrFun (congrFun ((hH g 1 G).1 _ _ _ h3 h4) 0) k
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h5).resolve_right (gaussField_theta_ne_zero₂ k))

def finsetFixingSubgroup (T : Finset G.CC) : Subgroup G.De where
  carrier := {σ | ∀ s ∈ T, σ.1 s = s}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {σ τ} hσ hτ s hs => by
    change σ.1 (τ.1 s) = s
    rw [hτ s hs, hσ s hs]
  inv_mem' := fun {σ} hσ s hs => σ.1.injective ((σ.1.apply_symm_apply s).trans (hσ s hs).symm)

theorem exists_mem_baseField_norm_between (G : GaussField₂ p g) {ρ : ℝ} (h0 : 0 < ρ) : ∃ l ∈ G.FF, l ≠ 0 ∧ ‖l‖ ≤ ρ ∧ ρ ≤ p * ‖l‖ := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, h1, h2⟩ := exists_mem_Ico_zpow h0 hp
  have p0 : (p : G.CC) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have e : ‖(p : G.CC) ^ (-k)‖ = (p : ℝ) ^ k := by rw [norm_zpow, G.norm_p, inv_zpow', neg_neg]
  refine ⟨(p : G.CC) ^ (-k), G.FF.zpow_mem (natCast_mem _ p) _, zpow_ne_zero _ p0, e ▸ h1, ?_⟩
  rw [e, ← zpow_one_add₀ (by positivity), add_comm]
  exact h2.le

variable {β : (Fin h → ℤ_[p]) → G.CC}

theorem eigensectionClass_level (hε : isCompatibleRootsOfUnity p (eps p)) (hFl : EtaBoundByIndex p) (hA : GaussFieldAbelConverse.HyConstantsDependOnDegree) {x : G.CC}
    {κ : G.De → Fin h → ℤ_[p]} {b : G.De → PowerSeries G.CC} {T0 : Finset G.CC}
    (hβ : ∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (hm : ∀ a, β a ∈ G.FF)
    (hT0 : finsetAlgebraicOver G.FF T0) (h1 : ∀ σ : G.De, (∀ s ∈ T0, σ.1 s = s) → σ.1 x - x = -β (κ σ))
    (h2 : ∀ σ τ : G.De, (∀ s ∈ T0, σ.1 s = s) → (∀ s ∈ T0, τ.1 s = s) →
      b (σ * τ) = b σ + es (β (κ σ)) * PowerSeries.map (σ.1 : G.CC →+* G.CC) (b τ))
    {r : ℝ} {Ξ : Finset (Fin h → ℤ_[p])} (r0 : 0 < r) (rω : ∀ a, r * ‖β a‖ ≠ expConvergenceRadius p)
    (hΞ : ∀ a, ∃! ξ, ξ ∈ Ξ ∧ r * ‖β (a - ξ)‖ < expConvergenceRadius p)
    (h3 : ∀ ε : ℝ, 0 < ε →
      G.HoldsOnOpenGaussSubgroup fun σ => ∃ u, Rep β r (b σ) Ξ u ∧ ∀ a ∈ Ξ, ∀ n, ‖coeff n (u a)‖ * r ^ n ≤ ε) :
    ∃ w : Fin g → PowerSeries G.CC, (∀ j, IsHolomorphicOverRadius β r (w j)) ∧ ∀ n : ℕ, ∃ u : G.CC, G.HoldsOnOpenGaussSubgroup fun σ =>
      (∀ j, σ.1 (coeff n (es (-x) * w j)) = coeff n (es (-x) * w j)) ∧
      coeff n (es (-x) * b σ) - ∑ j, coeff n (es (-x) * w j) * G.zp (G.κ j σ) = σ.1 u - u := by
  classical
  have hL := fn_padic G.io G.io_norm
  have ω0 : 0 < expConvergenceRadius p := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pos
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp
    (show x ∈ closure {s : G.CC | isAlgebraicOverSubfield G.FF s} from G.dense ▸ Set.mem_univ x) _ (div_pos ω0 r0)
  have hd' : r * ‖y - x‖ < expConvergenceRadius p := by
    rw [← dist_eq_norm, dist_comm, mul_comm]
    exact (lt_div_iff₀ r0).mp hd
  have c1 : Conv r (es (y - x)) := conv_es_of_extendsPadicNorm hL r0.le hd'
  have c2 : Conv r (es (x - y)) := conv_es_of_extendsPadicNorm hL r0.le (by rwa [norm_sub_rev])
  set M := discGaussNorm₂ r (es (y - x)) + 1 with hM
  have M0 : 0 < M := by have := discGaussNorm_nonneg₂ r0.le (es (y - x)); linarith
  have h4 : ∀ ε : ℝ, 0 < ε → G.HoldsOnOpenGaussSubgroup fun σ => ∃ u, Rep β r (es (y - x) * b σ) Ξ u ∧
      ∀ a ∈ Ξ, ∀ n, ‖coeff n (u a)‖ * r ^ n ≤ ε := fun ε ε0 =>
    gaussField_eventually_mono (h3 _ (div_pos ε0 M0)) fun σ ⟨u, hu, hb⟩ => ⟨fun a => es (y - x) * u a, ⟨by
      rw [hu.1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring, fun a ha => fn_conv_mul r0.le c1 (hu.2 a ha)⟩, fun a ha n => by
      refine (le_discGaussNorm (fn_conv_mul r0.le c1 (hu.2 a ha)) n).trans ((discGaussNorm_mul_le₂ r0.le c1 (hu.2 a ha)).trans ?_)
      refine (mul_le_mul (show _ ≤ M by linarith) (discGaussNorm_le (div_pos ε0 M0).le (hb a ha))
        (discGaussNorm_nonneg₂ r0.le _) M0.le).trans (mul_div_cancel₀ _ M0.ne').le⟩
  obtain ⟨T1, hT1, e1⟩ := h4 1 one_pos
  let T := insert y (T0 ∪ T1)
  have hT : finsetAlgebraicOver G.FF T := fun s hs => (Finset.mem_insert.mp hs).elim (fun e => e ▸ hy)
    fun hs => (Finset.mem_union.mp hs).elim (hT0 s) (hT1 s)
  obtain ⟨-, L, x0, F, hLF, -, hfix⟩ := hFl.1 g G (finsetFixingSubgroup T) ⟨T, hT, fun σ hσ => hσ⟩
  let j := fixingAutInclusion₂ (baseField_le_of_genOver hLF)
  have hj : ∀ σ : isometricAutFixing L, ∀ s ∈ T, σ.1 s = s := fun σ => (hfix (j σ)).mp σ.2.2
  have j0 : ∀ σ : isometricAutFixing L, ∀ s ∈ T0, (j σ).1 s = s := fun σ s hs =>
    hj σ s (Finset.mem_insert_of_mem (Finset.mem_union_left _ hs))
  have jy : ∀ σ : isometricAutFixing L, σ.1 y = y := fun σ => hj σ y (Finset.mem_insert_self _ _)
  choose u hu hb using fun σ : isometricAutFixing L => e1 (j σ) fun s hs =>
    hj σ s (Finset.mem_insert_of_mem (Finset.mem_union_right _ hs))
  have huq : ∀ {f v v'}, Rep β r f Ξ v → Rep β r f Ξ v' → ∀ a ∈ Ξ, v a = v' a := fun {f v v'} hv hv' a ha =>
    sub_eq_zero.mp (fn_uniq hL hβ r0 rω hΞ (fun a => v a - v' a) ⟨by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← hv.1, ← hv'.1, sub_self], fun a ha => fn_conv_sub r0.le (hv.2 a ha) (hv'.2 a ha)⟩ a ha)
  have hes : ∀ (σ : isometricAutFixing L) a, PowerSeries.map (σ.1 : G.CC →+* G.CC) (es (β a)) = es (β a) := fun σ a => by
    rw [fieldExtension_map_es]
    exact congrArg es (σ.2.2 _ (baseField_le_of_genOver hLF (hm a)))
  have hco : ∀ (σ τ : isometricAutFixing L) {v}, Rep β r (es (y - x) * b (j τ)) Ξ v → ∀ a ∈ Ξ,
      u (σ * τ) a = u σ a + PowerSeries.map (σ.1 : G.CC →+* G.CC) (v a) := fun σ τ v hv =>
    huq (hu (σ * τ)) ⟨by
      have e : es (y - x) * es (β (κ (j σ))) = PowerSeries.map (σ.1 : G.CC →+* G.CC) (es (y - x)) := by
        rw [fieldExtension_map_es, ← expSeries_add₅]
        congr 1
        have := h1 (j σ) (j0 σ)
        rw [RingHom.coe_coe, map_sub, jy]
        change σ.1 x - x = _ at this
        linear_combination this
      rw [show j (σ * τ) = j σ * j τ from rfl, h2 _ _ (j0 σ) (j0 τ), mul_add, ← mul_assoc, e, (hu σ).1]
      change _ + _ * PowerSeries.map (σ.1 : G.CC →+* G.CC) _ = _
      rw [← map_mul, hv.1, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [map_mul, hes, mul_add],
    fun a ha => fn_conv_add r0.le ((hu σ).2 a ha) (by simpa [Conv, σ.2.1] using hv.2 a ha)⟩
  choose l l1 l2 l3 l4 using fun n : ℕ => exists_mem_baseField_norm_between G (pow_pos r0 n)
  have hle : ∀ (f : PowerSeries G.CC) n, ‖l n * coeff n f‖ ≤ ‖coeff n f‖ * r ^ n := fun f n => by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (l3 n) (norm_nonneg _)
  obtain ⟨c, hc⟩ := hA p F.natDegree
  obtain ⟨ζ, v, ζ1, ζ2, v2, -, -, e⟩ := (hc G.CC (G.ext hLF) rfl).1 _ _ _ (isKummerData_ext hε hLF) (Ξ × ℕ)
    (fun σ i => l i.2 * coeff i.2 (u σ i.1)) (fun σ i => (hle _ _).trans (hb σ _ i.1.2 _)) (fun σ => by
      refine Metric.tendsto_nhds.mpr fun ε ε0 => ?_
      have h5 := fun a : Ξ => Nat.cofinite_eq_atTop ▸ Metric.tendsto_nhds.mp ((hu σ).2 a a.2) ε ε0
      refine (Set.finite_iUnion fun a : Ξ => (h5 a).image fun n => (a, n)).subset fun i hi => ?_
      refine Set.mem_iUnion.mpr ⟨i.1, i.2, fun h6 => hi ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, dist_zero_right] at h6 ⊢
      exact (hle _ _).trans_lt ((le_abs_self _).trans_lt h6))
    (fun (σ : isometricAutFixing L) ε ε0 => by
      obtain ⟨T2, hT2, e2⟩ := h4 ε ε0
      refine ⟨T2, fun s hs => ?_, fun (τ : isometricAutFixing L) hτ i => ?_⟩
      · obtain ⟨q, q0, q1, q2⟩ := hT2 s hs
        exact ⟨q, q0, fun n => baseField_le_of_genOver hLF (q1 n), q2⟩
      · obtain ⟨v, hv, hv'⟩ := e2 (j (σ⁻¹ * τ)) fun s hs => by
          change σ.1.symm (τ.1 s) = s
          rw [hτ s hs, RingEquiv.symm_apply_apply]
        have h6 := hco σ (σ⁻¹ * τ) hv i.1 i.1.2
        rw [mul_inv_cancel_left] at h6
        show ‖l i.2 * coeff i.2 (u τ i.1) - l i.2 * coeff i.2 (u σ i.1)‖ ≤ ε
        rw [h6, map_add, mul_add, add_sub_cancel_left]
        refine (hle _ _).trans ?_
        rw [coeff_map, RingHom.coe_coe, σ.2.1]
        exact hv' _ i.1.2 _)
    (fun (σ τ : isometricAutFixing L) i => by
      show l i.2 * coeff i.2 (u (σ * τ) i.1) = σ.1 (l i.2 * coeff i.2 (u τ i.1)) + l i.2 * coeff i.2 (u σ i.1)
      rw [hco σ τ (hu τ) i.1 i.1.2, map_add, map_mul, σ.2.2 _ (baseField_le_of_genOver hLF (l1 _)), coeff_map, RingHom.coe_coe]
      ring)
  let S : (Ξ × ℕ → G.CC) → PowerSeries G.CC := fun t => ∑ a : Ξ, es (β a) * PowerSeries.mk fun n => t (a, n) / l n
  have hS : ∀ (σ : isometricAutFixing L) t, PowerSeries.map (σ.1 : G.CC →+* G.CC) (S t) = S fun i => σ.1 (t i) := fun σ t => by
    simp only [S, map_sum, map_mul, hes]
    refine Finset.sum_congr rfl fun a _ => congrArg _ (PowerSeries.ext fun n => ?_)
    simp [σ.2.2 _ (baseField_le_of_genOver hLF (l1 n))]
  have ey : ∀ σ : isometricAutFixing L, PowerSeries.map (σ.1 : G.CC →+* G.CC) (es (-y)) = es (-y) := fun σ => by
    rw [fieldExtension_map_es, RingHom.coe_coe, map_neg, jy]
  have ex : ∀ f, es (-x) * (es (x - y) * f) = es (-y) * f := fun f => by
    rw [← mul_assoc, ← expSeries_add₅]
    congr 2
    ring
  refine ⟨fun k => es (x - y) * S (ζ k), fun k => ?_, fun n => ⟨coeff n (es (-y) * S v), T, hT, fun σ hσ => ?_⟩⟩
  · simp only [S, Finset.mul_sum, mul_left_comm (es (x - y))]
    refine holR_idx r0.le _ (fun a : Ξ => a.1) _ fun a _ => fn_conv_mul r0.le c2 ?_
    have h5 : Tendsto (fun n : ℕ => ζ k (a, n)) atTop (𝓝 0) := Nat.cofinite_eq_atTop ▸ (ζ2 k).comp
      (Function.Injective.tendsto_cofinite fun m n e => (Prod.mk.inj e).2)
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) (by simpa using h5.norm.const_mul (p : ℝ))
    rw [coeff_mk, norm_div, div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr (l2 n))]
    nlinarith [l4 n, norm_nonneg (ζ k (a, n))]
  · let σ' : isometricAutFixing L := ⟨σ.1, σ.2.1, (hfix σ).mpr hσ⟩
    have h5 : ∀ f, σ.1 (coeff n f) = coeff n (PowerSeries.map (σ'.1 : G.CC →+* G.CC) f) := fun f => by
      rw [coeff_map]
      rfl
    simp only [ex, h5, map_mul, ey, hS]
    refine ⟨fun k => by rw [show (fun i => σ'.1 (ζ k i)) = ζ k from funext fun i => σ'.2.2 _ (ζ1 k i)], ?_⟩
    have h6 : es (y - x) * b σ = ∑ k : Fin g, S (ζ k) * C (G.zp (G.κ k σ)) + ((S fun i => σ'.1 (v i)) - S v) := by
      refine (hu σ').1.trans ?_
      simp only [S, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_coe_sort Ξ]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [mul_assoc]
      rw [← Finset.mul_sum, ← mul_sub, ← mul_add]
      refine congrArg _ (PowerSeries.ext fun m => ?_)
      have h7 := e σ' (a, m)
      simp only [map_add, map_sub, map_sum, coeff_mul_C, coeff_mk, div_mul_eq_mul_div, ← Finset.sum_div, ← sub_div,
        ← add_div]
      rw [eq_div_iff (l2 m), mul_comm]
      exact h7
    have h8 : es (-x) * b σ = es (-y) * (es (y - x) * b σ) := by
      rw [← mul_assoc, ← expSeries_add₅]
      congr 2
      ring
    rw [h8, h6, mul_add, mul_sub, Finset.mul_sum]
    simp only [map_add, map_sub, map_sum, ← mul_assoc, coeff_mul_C]
    ring

theorem higgsComponentsHolomorphic_of_eta (hε : isCompatibleRootsOfUnity p (eps p)) (hH : EtaExistsUnique p) (hFl : EtaBoundByIndex p) (hA : GaussFieldAbelConverse.HyConstantsDependOnDegree) :
    HiggsComponentsHolomorphic p := by
  intro g h G β x κ b T0 hβ hm hT0 h1 h2 h3
  obtain ⟨i1, i2⟩ := fn_ind G.CC G.io h β G.io_norm hβ
  have key : ∀ r0 : ℝ, ∃ r, r0 ≤ r ∧ 0 < r ∧ ∃ w : Fin g → PowerSeries G.CC, (∀ j, IsHolomorphicOverRadius β r (w j)) ∧
      ∀ n : ℕ, ∃ u : G.CC, G.HoldsOnOpenGaussSubgroup fun σ => (∀ j, σ.1 (coeff n (es (-x) * w j)) = coeff n (es (-x) * w j)) ∧
      coeff n (es (-x) * b σ) - ∑ j, coeff n (es (-x) * w j) * G.zp (G.κ j σ) = σ.1 u - u := fun r0 => by
    obtain ⟨r, r1, r2, rt, rω⟩ := i1 r0
    obtain ⟨Ξ, -, hΞ, -⟩ := i2 r r2 rt rω
    exact ⟨r, r1, r2, eigensectionClass_level hε hFl hA hβ hm hT0 h1 h2 r2 rω hΞ (h3 r Ξ r2 rt rω hΞ)⟩
  obtain ⟨-, -, -, w, -, hw⟩ := key 0
  refine ⟨w, fun j r' hr' => ?_, hw⟩
  obtain ⟨r, r1, r2, w', hw1, hw2⟩ := key r'
  have e : w j = w' j := mul_left_cancel₀ (eigensection_es_ne_zero (-x)) (PowerSeries.ext fun n => by
    obtain ⟨u, hu⟩ := hw n
    obtain ⟨u', hu'⟩ := hw2 n
    exact congrFun (kummer_coefficients_unique hH hu hu') j)
  rw [e]
  exact (holR_add_mul_derivative (pointMap_padicInt_linear hβ).2.1 r r2 _ _ (hw1 j) (hw1 j)).2.2.2 r' hr' r1

end
end AbsoluteGrothendieck.W71.Ch
