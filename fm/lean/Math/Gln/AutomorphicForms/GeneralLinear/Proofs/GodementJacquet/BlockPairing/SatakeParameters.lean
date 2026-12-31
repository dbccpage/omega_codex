import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.SphericalInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.PairingSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def xs {k : Type} [Field k] [NumberField k] {l : ℕ} (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (F : G k l → ℂ) (d : G k l)
    (r : ℕ) : ℂ :=
  hecke v (blockScalarDiagonal r ϖ) F d * (((√(q v) : ℝ) : ℂ) ^ (r * (l - r)))⁻¹

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_ht → St_ht2 → ConverseTheoremPreliminaries.St_sim → AllBlockMatrixIdentities → RapidDecayStability → St_sat → St_dvd → ConstantTermPairingProperties →
    FirstBlockHeckeOperatorAction → ConstantTermSatakeParameters := by
  intro hbase _ hH _ _ hB _ hsat hdvd hdn1 hT k _ _ _ i l r z c w y ω Θ e S b v α hCp hMG hPP hV hv hSat
  have hL : IdeleLogNormProperties k := hbase.ln k
  have hb : AdeleComponentProperties k := hbase.bas k
  have hC : AdelicGLComponentProperties k l := hbase.cmp k l
  have hcos := hbase.cos
  obtain ⟨r', hr'⟩ := hdn1 k i l r z c w y ω hCp
  have heS : Sat v e (b v) := hV.sp.2.2 v (fun h => hv (Finset.mem_coe.1 h))
  have hI : ∀ (X : G k (i + l)) d', Integrable (dnI y e (fun g => Θ (g * X)) d') (mb k i w) := fun X d' =>
    (hr' _ e (hasModerateGrowthOfOrder_mul_right (hH k _) hMG X) (parabolicInvariant_tr hPP X) hV.mg.1 hV.sp.1.1 hV.rd hV.sp.2.1).1 d'
  have hΘK := hSat.2.1
  have hQ : 0 < q v := by
    have : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero this)
  set β' := (b v).map (· * ((q v ^ (-y) : ℝ) : ℂ)) with hβ'
  have hs : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 hQ).ne'
  have key : ∀ ϖ, Unif v ϖ → ∀ d : G k l, (xs v ϖ (dn w y e Θ) d 0 ≠ 0 → β' ≤ α) ∧
      (β' ≤ α → ∀ r ≤ l, xs v ϖ (dn w y e Θ) d r = (α - β').esymm r * xs v ϖ (dn w y e Θ) d 0) := by
    intro ϖ hϖ d
    set x := xs v ϖ (dn w y e Θ) d with hxdef
    refine hdvd i l α β' x hSat.1 (by rw [hβ', Multiset.card_map]; exact heS.1) fun j hj => ?_
    have hR := rel hsat hB hcos hL hC hb hPP.1 hSat hI hϖ
      (hT k i l r z c w y ω Θ e S b v ϖ hCp hMG hPP hV hv hΘK hϖ) d hj
    have hx0 : x 0 = dn w y e Θ d := by
      simp only [x, xs, zero_mul, pow_zero, inv_one, mul_one]
      exact hecke_zero v ϖ _ (dnK hB hL hC hb hΘK) d
    rw [hx0]
    refine mul_right_cancel₀ (pow_ne_zero (j * (i + l - j)) hs) ?_
    rw [mul_comm (α.esymm j * _), ← mul_assoc, hR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hp1, hp2, hpj⟩ := mem_ad hp
    have hh : hecke v (blockScalarDiagonal p.2 ϖ) (dn w y e Θ) d = x p.2 * ((√(q v) : ℝ) : ℂ) ^ (p.2 * (l - p.2)) := by
      simp only [x, xs]; rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs), mul_one]
    have hc := coef (q v) hQ y i l p.1 p.2 hp1 hp2
    rw [hh, hβ', esymm_map_mul, ← hpj]
    calc ((q v ^ (-y) : ℝ) : ℂ) ^ p.1 * (b v).esymm p.1 * x p.2 * ((√(q v) : ℝ) : ℂ) ^ ((p.1 + p.2) * (i + l - (p.1 + p.2)))
        = (b v).esymm p.1 * x p.2 * (((q v ^ (-y) : ℝ) : ℂ) ^ p.1 *
            ((√(q v) : ℝ) : ℂ) ^ ((p.1 + p.2) * (i + l - (p.1 + p.2)))) := by ring
      _ = (b v).esymm p.1 * x p.2 * ((q v : ℂ) ^ (p.1 * (l - p.2)) * (((q v ^ (-(y + l / 2) * p.1) : ℝ) : ℂ) *
            ((√(q v) : ℝ) : ℂ) ^ (p.1 * (i - p.1)) * (exp ((i : ℂ) / 2 * ((p.2 * Real.log (q v) : ℝ) : ℂ)) *
              ((√(q v) : ℝ) : ℂ) ^ (p.2 * (l - p.2))))) := by rw [hc]
      _ = _ := by ring
  obtain ⟨ϖ0, hϖ0⟩ := unif_ex v
  refine ⟨fun hne => ?_, fun hle => ⟨?_, fun κ hκ g => dnK hB hL hC hb hΘK κ hκ g, fun ϖ hϖ r hr g => ?_⟩⟩
  · obtain ⟨d, hd⟩ := Function.ne_iff.1 hne
    refine (key ϖ0 hϖ0 d).1 ?_
    simp only [xs, zero_mul, pow_zero, inv_one, mul_one]
    rw [hecke_zero v ϖ0 _ (dnK hB hL hC hb hΘK) d]
    exact hd
  · rw [Multiset.card_sub hle, hSat.1, hβ', Multiset.card_map, heS.1, Nat.add_sub_cancel_left]
  · have h1 := (key ϖ hϖ g).2 hle r hr
    simp only [xs, zero_mul, pow_zero, inv_one, mul_one] at h1
    rw [hecke_zero v ϖ _ (dnK hB hL hC hb hΘK) g] at h1
    have h2 := (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero (r * (l - r)) hs)).1 h1
    rw [h2]
    ring

end GeneralLinearForms.GodementJacquet.PairingSatakeParameters
