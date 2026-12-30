import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.Top
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem derivative_expSeries {K : Type} [NontriviallyNormedField K] [CharZero K] (b : K) :
    PowerSeries.derivative (R := K) (es b) = PowerSeries.C b * es b := by
  ext n
  simp only [es, PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_C_mul, Nat.factorial_succ]
  have h1 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : ((n.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [one_div, map_inv₀, map_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one]
  field_simp
  ring

theorem convergent_C {K : Type} [NontriviallyNormedField K] [CharZero K] (r : ℝ) (c : K) :
    Conv r (PowerSeries.C c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [PowerSeries.coeff_C, if_neg hn.ne', norm_zero, zero_mul]

theorem hol_expSeries_lattice {K : Type} [NontriviallyNormedField K] [CharZero K] {h : ℕ} (β : (Fin h → ℤ_[p]) → K)
    (a : Fin h → ℤ_[p]) : Hol β (es (β a)) := fun r _ =>
  ⟨{a}, fun _ => PowerSeries.C 1, by simp, fun _ _ => convergent_C r 1⟩

variable {X : Ctx p} {M : Mod X} (z : Pt M)

theorem eq_zero_of_beta_eq_zero₄ (hC : ClassesOfPoint p) {a : M.B} (h : z.β a = 0) : a = 0 := by
  obtain ⟨c, hc, h1⟩ := (hC X M z).2.1
  have := h1 a
  rw [h, norm_zero] at this
  exact norm_le_zero_iff.mp (le_of_mul_le_mul_left (by simpa using this) hc)

theorem point_beta_add (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp only [Pt.β, form, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem point_beta_neg (a : M.B) : z.β (-a) = -z.β a := by
  simp only [Pt.β, form, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem tors_of_pow_prime_pow_eq_one (hC : ClassesOfPoint p) {k : ℕ} {ψ : AddChar M.B z.G.CC} (h : ∀ a, ψ a ^ p ^ k = 1) : Tors z.β ψ :=
  ⟨⟨k, h⟩, fun a ha => by rw [eq_zero_of_beta_eq_zero₄ z hC ha]; simp⟩

theorem scaledExp_smul_mem_eigenspace (hF : FunAuxiliaryStatement p) (hC : ClassesOfPoint p) (x : z.G.CC) (a : M.B) {w : Fin M.R → PowerSeries z.G.CC}
    (hw : w ∈ z.K x) : es (z.β a) • w ∈ z.K (x + z.β a) := by
  have hc := hC X M z
  have hf := hF z.G.CC z.G.io M.h z.β z.G.io_norm hc.2.2.1
  obtain ⟨⟨h1, h2⟩, h3⟩ := ((hc.2.2.2.2.2.2.1 x).2.1 w).mp hw
  refine ((hc.2.2.2.2.2.2.1 _).2.1 _).mpr ⟨⟨fun i r hr => ?_, fun i => ?_⟩, ?_⟩
  · exact (hf.1 r hr _ _ (hol_expSeries_lattice z.β a r hr) (h1 i r hr)).2.1
  · have := h2 i
    simp only [ThetaConnection] at this ⊢
    rw [Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, derivative_expSeries, map_add]
    linear_combination es (z.β a) * this
  · simp only [dd, Pi.smul_apply, smul_eq_mul] at h3 ⊢
    simp only [mul_assoc, ← Finset.mul_sum, h3, mul_zero]

theorem JK_le_K (k : ℕ) (x : z.G.CC) : z.TorsionVanishingSections k x ≤ z.K x := Submodule.span_le.mpr fun _ h => h.1

theorem finrank_JK_le_finrank_JK_add (hF : FunAuxiliaryStatement p) (hC : ClassesOfPoint p) (k : ℕ) (x : z.G.CC) (a : M.B) :
    Module.finrank z.G.CC (z.TorsionVanishingSections k x) ≤ Module.finrank z.G.CC (z.TorsionVanishingSections k (x + z.β a)) := by
  have hc := hC X M z
  have hf := hF z.G.CC z.G.io M.h z.β z.G.io_norm hc.2.2.1
  haveI := (hc.2.2.2.2.2.2.1 (x + z.β a)).1
  haveI : FiniteDimensional z.G.CC (z.TorsionVanishingSections k (x + z.β a)) := Submodule.finiteDimensional_of_le (JK_le_K z k _)
  let L : (Fin M.R → PowerSeries z.G.CC) →ₗ[z.G.CC] (Fin M.R → PowerSeries z.G.CC) :=
    { toFun := fun w => es (z.β a) • w
      map_add' := fun v w => smul_add _ _ _
      map_smul' := fun c w => smul_comm _ _ _ }
  have hL : ∀ w ∈ z.TorsionVanishingSections k x, L w ∈ z.TorsionVanishingSections k (x + z.β a) := by
    intro w hw
    have : z.TorsionVanishingSections k x ≤ (z.TorsionVanishingSections k (x + z.β a)).comap L := by
      refine Submodule.span_le.mpr ?_
      rintro v ⟨hv, hv'⟩
      refine Submodule.subset_span ⟨scaledExp_smul_mem_eigenspace z hF hC x a hv, fun ψ hψ r => ?_⟩
      have ht := (hf.2.1 ψ (tors_of_pow_prime_pow_eq_one z hC hψ)).2.2.1
      have hH := (((hc.2.2.2.2.2.2.1 x).2.1 v).mp hv).1.1 r
      show val z.β ψ (es (z.β a) * v r) = 0
      rw [(ht _ _ (hol_expSeries_lattice z.β a) hH).2, hv' ψ hψ r, mul_zero]
    exact this hw
  refine LinearMap.finrank_le_finrank_of_injective (f := L.restrict hL) fun v w h => Subtype.ext ?_
  have h1 : es (z.β a) • (v : Fin M.R → PowerSeries z.G.CC) = es (z.β a) • (w : Fin M.R → PowerSeries z.G.CC) :=
    congrArg Subtype.val h
  have h2 := congrArg (fun u => es (-z.β a) • u) h1
  simpa only [smul_smul, ← expSeries_add₅, neg_add_cancel, expSeries_zero₅, one_smul] using h2

end
end AbsoluteGrothendieck.ConstantClassPlane.Top
