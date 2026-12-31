import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Hypotheses
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem aff_mul₂ (g h : M2) (t r : Fin 2 → ProfiniteIntegerRing₂) :
    aff g t * aff h r = aff (g * h) (t ᵥ* h + r) := by
  unfold aff
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  rfl

private theorem aff_one_zero : aff 1 0 = 1 := by
  unfold aff
  rw [← fromBlocks_one]
  rfl

private theorem aff_inj₂ {g h : M2} {t r : Fin 2 → ProfiniteIntegerRing₂} (e : aff g t = aff h r) : g = h ∧ t = r := by
  obtain ⟨a, -, b, -⟩ := fromBlocks_inj.1 e
  exact ⟨a, congrFun b ()⟩

private theorem continuous_aff_linear_part : Continuous fun h : M2 => aff h 0 :=
  Continuous.matrix_fromBlocks continuous_id continuous_const continuous_const continuous_const

private theorem oo_neg_one_zero_eq_aff : oo (-1) 0 = aff (-1) 0 := by simp [oo]

private theorem admissible_smul_half_diagonal (r : ℝ) (h : r ∈ Set.Ioc (0 : ℝ) 1) :
    IsAdmissibleTuple (r • fun _ : Unit => dg (1 / 2)) := by
  refine ⟨fun i c => ?_, fun i j n => (n rfl).elim⟩
  obtain ⟨m, e⟩ := c 0
  simp [dg] at e
  have h0 : (0 : ℝ) < m := by rw [← e]; linarith [h.1]
  have h1 : (m : ℝ) < 1 := by rw [← e]; linarith [h.2]
  have a0 : 0 < m := by exact_mod_cast h0
  have a1 : m < 1 := by exact_mod_cast h1
  omega

private def x0 : X Unit := ⟨(I, fun _ => dg (1 / 2)), by simpa using admissible_smul_half_diagonal 1 ⟨one_pos, le_rfl⟩⟩

private theorem n1 : ‖dg (1 / 2)‖ ≤ 1 / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i <;> simp [dg]

private theorem n2 : ‖zz Complex.I (dg (1 / 2))‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp [zz, dg]
  norm_num

private theorem m1_mul {g h : M2} (a : M1 g) (b : M1 h) : M1 (g * h) := by
  refine ⟨a.1.mul b.1, fun i j => ?_⟩
  have e : g * h - 1 = g * (h - 1) + (g - 1) := by noncomm_ring
  have e' := congrFun (congrFun e i) j
  rw [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply (M := g) (N := h - 1)] at e'
  rw [e']
  exact dvd_add (Finset.dvd_sum fun k _ => (b.2 k j).mul_left _) (a.2 i j)

theorem re_main (l : BaseFacts) (rd : UniformizationMainFact) (rm : GaugeActsByMatrix) (d1 : D1) (d2 : D2) (k4 : K4) (b0 : B0)
    (hmat : ∀ g : M2, IsUnit g → (∀ i j, (2 : ProfiniteIntegerRing₂) ∣ g i j - (1 : M2) i j) →
      ∃ h ∈ closure {h : M2 | ∃ γ : SL(2, ℤ), G2 γ ∧ h = γ.1.map Int.cast},
        (![1, 1] : Fin 2 → ProfiniteIntegerRing₂) ᵥ* (g * h) = ![1, 1]) : UniformizationStatementA := by
  rintro m B sys ⟨e⟩
  obtain ⟨⟨T, hT, hU⟩, h2⟩ := d2 e Unit x0 rfl fun _ => n2
  obtain ⟨hTD, hTo, -⟩ := h2 T hT
  obtain ⟨hI, hD⟩ := (rd e Unit x0 rfl fun _ => n1).2 T hT
  have hD' : ∀ y ∈ e.AuxiliaryModuliSubset x0, y ∈ ProfiniteFundamentalGroup (e.Wm Unit x0) ∧ Commute y T := fun y hy => by
    rw [hD] at hy; exact hy
  have hTP := (hD' T hTD).1
  obtain ⟨oc, om⟩ := e.omega_compatibility Unit x0 ()
  obtain ⟨c1, hc1, e1⟩ := sys.tw _ _ _ T hI
  have hc : c1⁻¹ ∈ ProfiniteFundamentalGroup (e.Wm Unit x0) := inv_mem hc1
  have et : tr B c1⁻¹ c1⁻¹ T = lp T m := by unfold tr; rw [e1]; group
  generalize c1⁻¹ = c at hc et
  obtain ⟨g, t, gu, g2, hg⟩ := rm m B sys e x0 c hc
  have ol : e.om x0 () (lp T m) = e.om x0 () T :=
    (k4 e Unit x0 () T hTP).2.2.2 (by rw [om T hTP T hTP, hTo, oo_neg_one_zero_eq_aff, aff_mul₂]; simpa using aff_one_zero) m
  have t0 : (2 • t : Fin 2 → ProfiniteIntegerRing₂) = 0 := by
    have h := hg T hTP
    rw [et, ol, hTo, oo_neg_one_zero_eq_aff, aff_mul₂, aff_mul₂] at h
    have h' := (aff_inj₂ h).2
    generalize (2 • t : Fin 2 → ProfiniteIntegerRing₂) = s at h'
    simp only [vecMul_neg, vecMul_one, add_zero, zero_vecMul, zero_add] at h'
    funext k p
    have := congrFun (congrFun h' k) p
    simpa [neg_eq_self] using this
  rw [t0] at hg
  obtain ⟨h, hh, h11⟩ := hmat g gu g2
  have cl : IsClosed (e.om x0 () '' e.AuxiliaryModuliSubset x0) :=
    ((isClosed_closure.isCompact : IsCompact (e.AuxiliaryModuliSubset x0)).image_of_continuousOn
      (oc.mono fun y hy => (hD' y hy).1)).isClosed
  have hz : aff h 0 ∈ e.om x0 () '' e.AuxiliaryModuliSubset x0 := by
    refine closure_minimal (t := (fun h : M2 => aff h 0) ⁻¹' _) ?_ (cl.preimage continuous_aff_linear_part) hh
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨y, hy, -, ey⟩ := (d1 e Unit x0 admissible_smul_half_diagonal).2.1 γ 1 hγ
    exact ⟨y, hy, by simpa using ey ()⟩
  obtain ⟨z, hzD, ez⟩ := hz
  obtain ⟨hzP, hzT⟩ := hD' z hzD
  have mh : M1 h := by
    obtain ⟨g', t', a, b⟩ := (k4 e Unit x0 () z hzP).1
    rw [ez] at b
    rw [(aff_inj₂ b).1]; exact a
  have mg := m1_mul ⟨gu, g2⟩ mh
  have hc' : z⁻¹ * c ∈ ProfiniteFundamentalGroup (e.Wm Unit x0) := mul_mem (inv_mem hzP) hc
  have tz : ∀ y, z * tr B (z⁻¹ * c) (z⁻¹ * c) y = tr B c c y * z := fun y => by
    unfold tr; group
  obtain ⟨c4, ⟨h4, ov⟩, -⟩ := (l.pu m B sys _ (Fin 3) .inl _ _ (e.Wm Unit x0) (e.Wm Unit x0)).1
    _ (mem_Pi.1 hc')
  rw [e.h4 Unit x0 rfl] at h4
  refine ⟨{ e with
    g0 := g * h, c4 := c4, xs := x0, ct := z⁻¹ * c, sys := sys, hx := rfl
    hg := ⟨mg.1, mg.2, h11⟩, hc := mem_Pi.2 h4, ht := ⟨⟨rfl, hc', ov, ?_⟩, ?_⟩ }⟩
  · intro i y hy
    change aff (g * h) 0 * e.om x0 () _ = e.om x0 () y * _
    have ea : aff (g * h) 0 = aff g 0 * e.om x0 () z := by rw [ez, aff_mul₂]; simp
    have a1 := (b0 m B sys _ _ _ hc').1.mapsTo hy
    have a2 := (b0 m B sys _ _ _ hc).1.mapsTo hy
    rw [ea, mul_assoc, ← om z hzP _ a1, tz, om _ a2 z hzP, ← mul_assoc, hg y hy, mul_assoc]
  · intro T' hT'
    obtain rfl : T' = T := hU T' hT'
    have q := (l.p1.zp _ (G (MM Unit)) T').2.2.2.1 z m
    rw [hzT.eq, mul_inv_cancel_right, eq_mul_inv_iff_mul_eq] at q
    have q' : Commute z (zp T' m) := q.symm
    have q2 : Commute z (lp T' m) := (q'.mul_right q').mul_right hzT
    apply mul_left_cancel (a := z)
    rw [tz, et, q2.eq]

end PadicSections.GrothendieckTeichmullerTheory.R
