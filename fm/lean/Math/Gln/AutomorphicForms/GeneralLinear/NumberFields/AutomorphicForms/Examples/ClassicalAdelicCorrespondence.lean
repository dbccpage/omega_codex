import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.AdelicLift
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.ExtensionByZero

open NumberField Filter Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open FiniteCoverTheory.Rational
open GeneralLinearForms.ConverseTheoremPreliminaries (IsSmoothOnRealGroup wd)
open scoped MatrixGroups Classical ContDiff Topology

noncomputable section
namespace GeneralLinearForms.Examples₂
namespace ClassicalAdelicCorrespondence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.LaplaceEigenvalues MeasureTheory Lift
open FiniteCoverTheory.Statement (IsMaassEigenform IsMaassForm)

theorem ep_at_I : (ep (n := 2)) • UpperHalfPlane.I = UpperHalfPlane.I := by
  have : ep (n := 2) = J := Units.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [ep])
  exact UpperHalfPlane.ext (by rw [this, coe_J_smul]; simp)

theorem scalar_I {o : GL (Fin 2) ℝ} {t : ℝ} (p : 0 < t) (h : o.val = t • 1) : o • UpperHalfPlane.I = UpperHalfPlane.I := by
  have d : 0 < o.val.det := by rw [h]; simpa using pow_pos p 2
  refine UpperHalfPlane.ext ?_
  rw [coe_smul_of_det_pos (g := o) d, div_eq_iff (denom_ne_zero _ _)]
  simp [num, denom, h, mul_comm]

theorem symmetrize_upperHalfPlane_eq (f : ℍ → ℂ) : sy (fun g : GL (Fin 2) ℝ => f (g • UpperHalfPlane.I)) = fun g => f (g • UpperHalfPlane.I) := by
  ext g
  have d : (g * ep).val.det = -g.val.det := by rw [Units.val_mul, Matrix.det_mul, det_auxMatrix_eq]; ring
  simp only [sy, pl, d, mul_smul, ep_at_I]
  obtain q | q := lt_or_gt_of_ne g.det_ne_zero
  · rw [ite_eq_right q.not_gt, ite_eq_left (neg_pos.2 q), zero_add]
  · rw [ite_eq_left q, ite_eq_right (neg_neg_iff_pos.2 q).not_gt, add_zero]

theorem sy_cut_turn_zero (f : ℍ → ℂ) : sy (cut (turn 0 (f ∘ ofComplex) · I)) = fun g => f (g • UpperHalfPlane.I) := by
  have : pl (cut (turn 0 (f ∘ ofComplex) · I)) = pl fun g : GL (Fin 2) ℝ => f (g • UpperHalfPlane.I) := by
    ext g
    simp only [pl, cut]
    split_ifs with p
    exacts [by rw [turn_eq 0 f p, zpow_zero, mul_one], rfl]
  rw [← symmetrize_upperHalfPlane_eq]; ext g; simp only [sy, this]

def p0 : Blk 2 1 := ⟨(0, 1), by decide⟩

theorem uni_smul (x : Blk 2 1 → ℝ) (z : ℍ) : uni x • z = x p0 +ᵥ z := by
  have e : (uni x).val = !![1, x p0; 0, 1] := by ext a b; fin_cases a <;> fin_cases b <;> simp [uni, blk, p0]
  refine UpperHalfPlane.ext ?_
  rw [coe_smul_of_det_pos (g := uni x) (show 0 < (uni x).val.det by simp [e])]
  simp [num, denom, e, add_comm]

theorem integral_blk (F : ℝ → ℂ) {a : ℝ} (h : 0 ≤ a) : ∫ x in Set.Icc (0 : Blk 2 1 → ℝ) fun _ => a, F (x p0) = ∫ t in (0 : ℝ)..a, F t := by
  let : Unique (Blk 2 1) := ⟨⟨p0⟩, by decide⟩
  have := (volume_preserving_funUnique (Blk 2 1) ℝ).setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) F (Set.Icc 0 a)
  rw [intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc, ← this]
  congr 2
  ext x; simp [Pi.le_def, Unique.forall_iff]

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {μ : ℂ} {f : ℍ → ℂ}

theorem modular (h : IsMaassForm χ μ f) (γ : SL(2, ℤ)) (d : (N : ℤ) ∣ γ.val 1 0) (g : GL (Fin 2) ℝ) :
    f ((integralToRealGL γ * g) • UpperHalfPlane.I) = χ (γ.val 1 1 : ℤ) * f (g • UpperHalfPlane.I) := by
  rw [mul_smul]
  exact h.modular γ (Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 d)) _

theorem psi [NeZero N] (h : IsMaassForm χ μ f) (ne : ∃ g : Mat, 0 < g.det ∧ turn 0 (f ∘ ofComplex) g I ≠ 0) :
    Psi N fun g : GL (Fin 2) ℝ => f (g • UpperHalfPlane.I) where
  inv σ m g := by
    have o : ((σ.val 1 1 : ℤ) : ZMod N) = 1 := by
      simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (m 1 trivial 1)
    rw [modular h σ (by simpa using m 1 trivial 0), o, map_one, one_mul]
  bdd := (maass_bounded h).imp fun _ b _ => b _
  rot o a d g := by simp only [MonoidHom.id_apply, mul_smul, rot_I a d]
  sc g o t p e := by rw [mul_smul, scalar_I p e]
  cu σ i a b g := by
    obtain rfl : i = 1 := by omega
    simp only [mul_smul, uni_smul]
    exact (integral_blk (fun t => f (integralToRealGL σ • (t +ᵥ g • UpperHalfPlane.I))) N.cast_nonneg).trans (h.cuspidal σ _)
  ne := by
    obtain ⟨g, p, n⟩ := ne
    exact ⟨.mkOfDetNeZero g p.ne', p, left_ne_zero_of_mul ((turn_eq 0 f (g := .mkOfDetNeZero g p.ne') p).symm.trans_ne n)⟩

end ClassicalAdelicCorrespondence
open ClassicalAdelicCorrespondence GeneralLinearForms.Main.Top

theorem classicalAdelicEigenformStep_holds (h2 : St_one ℚ) (h5 : ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) b f, St_pow χ b f) : ClassicalAdelicEigenformStep where
  holomorphic N n χ k f a h := have := NeZero.of_pos n
    s_lift h2 s_cut N χ _ _ k f ⟨n, fun _ y => (((UpperHalfPlane.mdifferentiable_iff.1 f.holo').analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds y)).contDiffAt.restrict_scalars ℝ).contDiffWithinAt, holomorphic_onGroup h⟩
  maass N n χ s f a h := by
    have := NeZero.of_pos n
    have G : Good χ a s 0 f := ⟨n, h.smooth, maass_onGroup h⟩
    have c := s_LaplaceEigenvalues_St_syC 2 N _ two_pos (psi h.1 G.2.2.ne_zero)
    have i := s_LaplaceEigenvalues_St_syI 2 _ _ (s_cut N χ a s 0 f G)
    rw [symmetrize_upperHalfPlane_eq] at c
    rw [sy_cut_turn_zero] at i
    have l := s_LaplaceEigenvalues_St_omI 2 _ _ i
    have e : ClassicalForms.laplaceEigenvalue 2 {s, -s} = 1 / 4 - s ^ 2 := by simp [ClassicalForms.laplaceEigenvalue]; ring
    exact ⟨s_lift h2 s_cut N χ a s 0 f G, ⟨one_pos, ⟨two_pos, n.ne', c, i⟩, fun γ d g => modular h.1 γ (d 0) g⟩,
      ⟨two_pos, n.ne', c, e ▸ l⟩, fun p P m => h5 N χ a f _ p h P m⟩

end GeneralLinearForms.Examples₂
