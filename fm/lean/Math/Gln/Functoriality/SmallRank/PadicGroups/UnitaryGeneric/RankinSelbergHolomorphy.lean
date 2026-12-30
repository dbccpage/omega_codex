import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.ExponentBound
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Ms
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.MirabolicRankinSelberg SymplecticTransfer.E2
def Hol : Submodule ℂ (ℂ → ℂ) where
  carrier := {Ψ | DifferentiableOn ℂ Ψ {s | 1 < s.re} ∧ ContinuousOn Ψ {s | 1 ≤ s.re}}
  zero_mem' := ⟨differentiableOn_const 0, continuousOn_const⟩
  add_mem' := fun a b => ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' := fun c _ a => ⟨a.1.const_smul c, a.2.const_smul c⟩
theorem hol_of {ι : Type} {a : ι → ℂ} {r : ι → ℝ} (r0 : ∀ i, 0 < r i) {M : ℝ} (M1 : 1 ≤ M) (hM : ∀ i, a i ≠ 0 → r i ≤ M)
    (h : Summable fun i => ‖a i‖ * r i) : (fun s : ℂ => ∑' i, a i * (r i : ℂ) ^ s) ∈ Hol := by
  have d : ∀ i, Differentiable ℂ fun s : ℂ => a i * (r i : ℂ) ^ s := fun i =>
    (differentiable_id.const_cpow (.inl (by exact_mod_cast (r0 i).ne'))).const_mul _
  have b : ∀ (σ : ℝ) i (s : ℂ), 1 ≤ s.re → s.re < σ → ‖a i * (r i : ℂ) ^ s‖ ≤ ‖a i‖ * r i * M ^ (σ - 1) := fun σ i s x y => by
    by_cases z : a i = 0
    · simp [z]
    have := r0 i
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos this, mul_assoc, show s.re = 1 + (s.re - 1) by ring,
      Real.rpow_add this, Real.rpow_one]
    gcongr
    exact (Real.rpow_le_rpow this.le (hM i z) (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le M1 (by linarith))
  have o : ∀ σ : ℝ, IsOpen {s : ℂ | s.re < σ} := fun σ => isOpen_lt Complex.continuous_re continuous_const
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have u := (AutomorphicRepresentationsGL.Ex.hp_open 1).inter (o (s.re + 1))
    exact ((Complex.differentiableOn_tsum_of_summable_norm (h.mul_right _) (fun i => (d i).differentiableOn) u
      fun i w hw => b _ i w (le_of_lt hw.1) hw.2).differentiableAt
        (u.mem_nhds ⟨hs, lt_add_one s.re⟩)).differentiableWithinAt
  · exact ((continuousOn_tsum (s := {s : ℂ | 1 ≤ s.re} ∩ {w : ℂ | w.re < s.re + 1}) (fun i => (d i).continuous.continuousOn)
      (h.mul_right _) fun i w hw => b _ i w hw.1 hw.2) s ⟨hs, lt_add_one s.re⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ ((o _).mem_nhds (lt_add_one s.re)))
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
theorem no_pole {𝓘 : Set (ℂ → ℂ)} {P} (h : AutomorphicRepresentationsGL.GeneratesLFactorIdeal v 𝓘 P) (hI : ∀ Ψ ∈ 𝓘, Ψ ∈ Hol) {s : ℂ} (hs : 1 ≤ s.re) :
    P.eval ((qv v : ℂ) ^ (-s)) ≠ 0 := by
  obtain ⟨-, -, Ψ, a, -, x, b⟩ := h
  replace a : Ψ ∈ Hol := Submodule.span_le.2 hI a
  have d : Differentiable ℂ fun s : ℂ => P.eval ((qv v : ℂ) ^ (-s)) := P.differentiable.comp
    (differentiable_neg.const_cpow (.inl (by exact_mod_cast residueCard_ne_zero₄ v)))
  have := EqOn.of_subset_closure (s := {s : ℂ | 1 < s.re}) (f := fun _ => (1 : ℂ))
    (AutomorphicRepresentationsGL.Ex.ext_hp (differentiableOn_const 1) (a.1.mul d.differentiableOn) x b) continuousOn_const
    (a.2.mul d.continuous.continuousOn) (fun s (h : 1 < s.re) => h.le) (Complex.closure_setOfPred_lt_re 1).ge hs
  exact right_ne_zero_of_mul_eq_one this.symm
def Un (π : Representation ℂ (GL (Fin n) (Fv F v)) V) : Prop := ∃ B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, IsPositiveSemidefiniteForm B ∧
  (∀ z, B z z = 0 → z = 0) ∧ ∀ g y y', B (π g y) (π g y') = B y y'
variable {π : Representation ℂ (GL (Fin (n + 1)) (Fv F v)) V} {Λ : V →ₗ[ℂ] ℂ}
  {π' : Representation ℂ (GL (Fin (n + 1)) (Fv F v)) V'} {Λ' : V' →ₗ[ℂ] ℂ}
theorem sq_all (W : WhittakerFunctionalData π ψ Λ) (u : Un π) (L : ℕ) (y) : Summable
    ({μ : Fin (n + 1) → ℤ | -(L : ℤ) ≤ μ (Fin.last n)}.indicator fun μ => wt v μ * ‖Λ (π (tμ _ v μ) y)‖ ^ 2) := by
  obtain ⟨B, p, pd, inv⟩ := u
  have q := residueCard_pos₃ v
  have o : om (n + 1) (n + 1) = 1 := funext fun a => if_pos a.2
  have cen : ∀ (m : ℤ) y, ‖Λ (π (tμ _ v (m • om (n + 1) (n + 1))) y)‖ = ‖Λ y‖ := fun m y => by
    obtain ⟨c, hc⟩ := schur (admissible_of_smooth_irreducible_GL v π W.s W.i) W.i (π (tμ _ v (m • om (n + 1) (n + 1)))) fun g x => by
      rw [← LB.pi_mul, ← LB.pi_mul]; congr 2
      exact Units.ext (Matrix.ext fun a b => by simp [tμ, diagonalGL_val, o, mul_comm])
    obtain ⟨y0, h0⟩ := W.one
    have := inv (tμ _ v (m • om (n + 1) (n + 1))) y0 y0
    simp only [hc, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, ← mul_assoc] at this
    have := congrArg norm ((mul_eq_right₀ fun z => by simp [pd _ z] at h0).1 this)
    rw [norm_mul, Complex.norm_conj, norm_one, mul_self_eq_one_iff] at this
    rw [hc, map_smul, norm_smul, this.resolve_right (by linarith [norm_nonneg c]), one_mul]
  have s1 := ENNReal.summable_toReal (sq_fin n.succ_pos W p pd inv y).ne
  simp only [ENNReal.toReal_ofReal (mul_nonneg (wt_pos _).le (sq_nonneg _))] at s1
  have s2 := (summable_geometric_of_lt_one (r := qv v ^ (-(n + 1 : ℤ))) (by positivity)
    (zpow_lt_one_of_neg₀ (one_lt_residueCard₇ v) (by omega))).mul_of_nonneg s1 (fun _ => by positivity)
    fun _ => mul_nonneg (wt_pos _).le (sq_nonneg _)
  let φ : {μ : Fin (n + 1) → ℤ | -(L : ℤ) ≤ μ (Fin.last n)} → ℕ × Y (n + 1) 1 := fun μ =>
    ((μ.1 (Fin.last n) + L).toNat, ⟨μ.1 - μ.1 (Fin.last n) • om (n + 1) (n + 1), fun a b x y => by
      rw [show a = b from Fin.ext (by omega)], fun a x => by rw [show a = Fin.last n from Fin.ext (by simpa using x)]; simp [o]⟩)
  have e : ∀ μ, (((φ μ).1 : ℤ) - L) • om (n + 1) (n + 1) + (φ μ).2.1 = μ.1 := fun μ => by
    have : -(L : ℤ) ≤ μ.1 (Fin.last n) := μ.2
    simp [φ, Int.toNat_of_nonneg (show 0 ≤ μ.1 (Fin.last n) + L by omega)]
  rw [← summable_subtype_iff_indicator]
  refine ((s2.comp_injective (i := φ) fun a b h => Subtype.ext (by rw [← e a, h, e])).mul_left
    (qv v ^ ((n + 1 : ℤ) * L))).congr fun μ => ?_
  simp only [Function.comp]
  conv_rhs => rw [← e μ, wt_add _ _ le_rfl, tμ_add, LB.pi_mul, cen]
  rw [← zpow_natCast, ← _root_.zpow_mul, ← mul_assoc, ← zpow_add₀ q.ne', mul_comm (wt _ _) (_ ^ (_ : ℤ)), mul_assoc]
  congr 2; push_cast; ring
theorem psi_hol (W : WhittakerFunctionalData π ψ Λ) (W' : WhittakerFunctionalData π' ψ⁻¹ Λ') (u : Un π) (u' : Un π') (y y') (Φ : SchwartzBruhatSpace (n + 1) v) :
    AutomorphicRepresentationsGL.PsiE (Wf π Λ y) (Wf π' Λ' y') Φ.1 ∈ Hol := by
  classical
  obtain ⟨-, -, L, C, A, -, h⟩ := convergent_fE W W' (y, y', Φ)
  obtain ⟨B, hB⟩ := Φ.2.1.continuous.bounded_above_of_compact_support Φ.2.2
  have q := residueCard_pos₃ v
  let f := fE π Λ π' Λ' (y, y', Φ)
  let a : (Fin (n + 1) → ℤ) → ℂ := fun μ => ((δnh v μ ^ 2)⁻¹ : ℝ) *
    ∫ k : IntegralGLSubgroup v (Fin (n + 1)), f (tμ _ v μ * k.1) ∂normalizedHaar _ univ
  have e : AutomorphicRepresentationsGL.PsiE (Wf π Λ y) (Wf π' Λ' y') Φ.1 = fun s => ∑' μ, a μ * ((qv v ^ (-∑ i, μ i) : ℝ) : ℂ) ^ s :=
    funext fun s => tsum_congr fun μ => by
      rw [mul_assoc, ← integral_mul_const]
      congr 2; funext k
      rw [← norm_det_tμ, ← mul_one ‖_‖, ← norm_det_integralGLSubgroup k.2, ← norm_mul, ← det_mul]; rfl
  have a0 : ∀ μ, a μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i := fun μ z => by
    by_contra c
    exact z (by simp [a, f, fun k : IntegralGLSubgroup v (Fin (n + 1)) => not_not.1 (mt (h μ k.1 k.2).1 c)])
  have O := Jac.orb_fin W.s integralGLSubgroup_compact y
  have O' := Jac.orb_fin W'.s integralGLSubgroup_compact y'
  rw [e]
  refine hol_of (fun _ => zpow_pos q _) (M := qv v ^ ((n + 1 : ℕ) * L : ℤ))
    (one_le_zpow₀ (one_lt_residueCard₇ v).le (by positivity)) (fun μ z => zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le ?_)
    (.of_nonneg_of_le (fun _ => by positivity) (fun μ => ?_) (((summable_sum (s := O.toFinset) fun z _ =>
      sq_all W u L z).add (summable_sum (s := O'.toFinset) fun z _ => sq_all W' u' L z)).mul_left B))
  · have := Finset.sum_le_sum (s := Finset.univ) fun i _ => a0 μ z i
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this; linarith
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have nn : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (l : V →ₗ[ℂ] ℂ) (z : V), 0 ≤ wt v μ * ‖l z‖ ^ 2 :=
    fun l z => mul_nonneg (wt_pos _).le (sq_nonneg _)
  by_cases z : a μ = 0
  · rw [z, norm_zero, zero_mul]
    exact mul_nonneg B0 (add_nonneg (Finset.sum_nonneg fun _ _ => indicator_nonneg
      (fun _ _ => mul_nonneg (wt_pos _).le (sq_nonneg _)) _) (Finset.sum_nonneg fun _ _ => indicator_nonneg
      (fun _ _ => mul_nonneg (wt_pos _).le (sq_nonneg _)) _))
  simp only [indicator_of_mem (show μ ∈ {μ : Fin (n + 1) → ℤ | -(L : ℤ) ≤ μ (Fin.last n)} from a0 μ z _),
    ← Finset.mul_sum, ← mul_add]
  have w : (δnh v μ ^ 2)⁻¹ * qv v ^ (-∑ i, μ i) = wt v μ := by
    rw [auxiliarySquare, ← _root_.zpow_neg, neg_neg, ← zpow_add₀ q.ne', wt, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  rw [norm_mul, Complex.norm_of_nonneg (by positivity), mul_right_comm, w, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le_const (.of_forall fun k => ?_)).trans_eq
    (by rw [probReal_univ, mul_one])) (wt_pos _).le
  have x1 := Finset.single_le_sum (f := fun z => ‖Λ (π (tμ _ v μ) z)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (O.mem_toFinset.2 ⟨k.1, k.2, rfl⟩)
  have x2 := Finset.single_le_sum (f := fun z => ‖Λ' (π' (tμ _ v μ) z)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (O'.mem_toFinset.2 ⟨k.1, k.2, rfl⟩)
  simp only [f, fE, Wf, LB.pi_mul, norm_mul]
  rw [mul_comm B]
  refine mul_le_mul ?_ (hB _) (norm_nonneg _) (by positivity)
  nlinarith [sq_nonneg (‖Λ (π (tμ _ v μ) (π k y))‖ - ‖Λ' (π' (tμ _ v μ) (π' k y'))‖),
    mul_nonneg (norm_nonneg (Λ (π (tμ _ v μ) (π k y)))) (norm_nonneg (Λ' (π' (tμ _ v μ) (π' k y'))))]
end LocalHarmonicAnalysis.Ms
