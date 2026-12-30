import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.EigensectionMultiplication
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.ConstantClassPlane.Top
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem eq_zero_of_beta_eq_zero₄_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {a : M.B} (h : z.β a = 0) : a = 0 := by
  obtain ⟨c, hc, h1⟩ := (hC X M z).2.1
  have := h1 a
  rw [h, norm_zero] at this
  exact norm_le_zero_iff.mp (le_of_mul_le_mul_left (by simpa using this) hc)

theorem point_beta_neg_atEveryPrime (a : M.B) : z.β (-a) = -z.β a := by
  simp only [PtAtEveryPrime.β, form, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem tors_of_pow_prime_pow_eq_one_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {k : ℕ} {ψ : AddChar M.B z.G.CC} (h : ∀ a, ψ a ^ p ^ k = 1) : Tors z.β ψ :=
  ⟨⟨k, h⟩, fun a ha => by rw [eq_zero_of_beta_eq_zero₄_atEveryPrime z hC ha]; simp⟩

theorem scaledExp_smul_mem_eigenspace_atEveryPrime (hF : FunAuxiliaryStatement p) (hC : ClassesOfPointAtEveryPrime p) (x : z.G.CC) (a : M.B) {w : Fin M.R → PowerSeries z.G.CC}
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

theorem JK_le_K_atEveryPrime (k : ℕ) (x : z.G.CC) : z.TorsionVanishingSections k x ≤ z.K x := Submodule.span_le.mpr fun _ h => h.1

theorem finrank_JK_le_finrank_JK_add_atEveryPrime (hF : FunAuxiliaryStatement p) (hC : ClassesOfPointAtEveryPrime p) (k : ℕ) (x : z.G.CC) (a : M.B) :
    Module.finrank z.G.CC (z.TorsionVanishingSections k x) ≤ Module.finrank z.G.CC (z.TorsionVanishingSections k (x + z.β a)) := by
  have hc := hC X M z
  have hf := hF z.G.CC z.G.io M.h z.β z.G.io_norm hc.2.2.1
  haveI := (hc.2.2.2.2.2.2.1 (x + z.β a)).1
  haveI : FiniteDimensional z.G.CC (z.TorsionVanishingSections k (x + z.β a)) := Submodule.finiteDimensional_of_le (JK_le_K_atEveryPrime z k _)
  let L : (Fin M.R → PowerSeries z.G.CC) →ₗ[z.G.CC] (Fin M.R → PowerSeries z.G.CC) :=
    { toFun := fun w => es (z.β a) • w
      map_add' := fun v w => smul_add _ _ _
      map_smul' := fun c w => smul_comm _ _ _ }
  have hL : ∀ w ∈ z.TorsionVanishingSections k x, L w ∈ z.TorsionVanishingSections k (x + z.β a) := by
    intro w hw
    have : z.TorsionVanishingSections k x ≤ (z.TorsionVanishingSections k (x + z.β a)).comap L := by
      refine Submodule.span_le.mpr ?_
      rintro v ⟨hv, hv'⟩
      refine Submodule.subset_span ⟨scaledExp_smul_mem_eigenspace_atEveryPrime z hF hC x a hv, fun ψ hψ r => ?_⟩
      have ht := (hf.2.1 ψ (tors_of_pow_prime_pow_eq_one_atEveryPrime z hC hψ)).2.2.1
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
