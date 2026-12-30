import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.LogarithmicDerivativesModuloFinite
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.ScalarExtensionLimits

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section

open Filter Topology
variable {p : ℕ} [Fact p.Prime]

theorem norm_algebraMap_padicComplex₃ (c : Qb p) : ‖algebraMap (Qb p) ℂ_[p] c‖ = ‖c‖ := PadicComplex.norm_extends p c

theorem norm_sub_zc_le_of_toZModPow_eq {j : ℕ} {m : ℤ} {a : ℤ_[p]} (h : PadicInt.toZModPow j (m : ℤ_[p]) = PadicInt.toZModPow j a) :
    ‖algebraMap (Qb p) ℂ_[p] (m : Qb p) - GaussFieldAbelConverse.zc p a‖ ≤ ((p : ℝ)⁻¹) ^ j := by
  have h1 : (m : ℤ_[p]) - a ∈ RingHom.ker (PadicInt.toZModPow j : ℤ_[p] →+* ZMod (p ^ j)) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at h1
  rw [map_intCast, ← map_intCast (GaussFieldAbelConverse.zc p), ← map_sub, inv_pow, ← zpow_natCast, ← zpow_neg]
  refine le_trans (le_of_eq ?_) h1
  exact norm_algebraMap' ℂ_[p] (((m : ℤ_[p]) - a : ℤ_[p]) : ℚ_[p])

theorem tendsto_prime_inv_pow_zero : Tendsto (fun j : ℕ => ((p : ℝ)⁻¹) ^ j) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem exists_pos_le_norm_sub_io_of_notMem {n : ℕ} (G : GaussField₂ p n) {y : G.CC} (hy : y ∉ G.C') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℂ_[p], δ ≤ ‖y - G.io c‖ := by
  obtain ⟨δ, h0, h⟩ := Metric.isOpen_iff.1 G.C'_closed.isOpen_compl y hy
  refine ⟨δ, h0, fun c => not_lt.1 fun hc => h (a := G.io c) ?_ ((G.memIffMemRangeEmbedding _).2 ⟨c, rfl⟩)⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hc

@[reducible] def gaussFieldNormedSpace {n : ℕ} (G : GaussField₂ p n) : NormedSpace ℂ_[p] G.CC :=
  { (inferInstance : Module ℂ_[p] G.CC) with
    norm_smul_le := fun c z => by
      show ‖G.io c * z‖ ≤ _
      rw [norm_mul, G.io_norm] }

variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [Algebra (Qb p) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]

theorem norm_logDeriv_sub_le_of_norm_ord_le {n : ℕ} (G : GaussField₂ p n) (φ : M →+* G.CC)
    (hs : ∀ c, φ (algebraMap (Qb p) M c) = G.io (algebraMap (Qb p) ℂ_[p] c))
    (hx : φ (algebraMap (RatFunc (Qb p)) M RatFunc.X) ∉ G.C') (S : Finset (Place (Qb p) M)) (ξ : M → M)
    (h : ∀ (CC : Type) [NormedField CC] [IsUltrametricDist CC] (φ : M →+* CC),
      (∀ c : Qb p, ‖φ (algebraMap (Qb p) M c)‖ = ‖c‖) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ c : Qb p, δ ≤ ‖φ (algebraMap (RatFunc (Qb p)) M RatFunc.X) - φ (algebraMap (Qb p) M c)‖) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ c : Qb p, δ ≤ ‖φ (algebraMap (RatFunc (Qb p)) M RatFunc.X - algebraMap (Qb p) M 0)⁻¹ -
        φ (algebraMap (Qb p) M c)‖) →
      ∃ C : ℝ, ∀ (f : M) (ε : ℝ), f ≠ 0 → 0 ≤ ε → (∀ Q ∉ S, ‖(FunctionFieldAdelesRiemannRoch.ord Q f : Qb p)‖ ≤ ε) →
        ‖φ (dx (Qb p) M f / f - ξ f)‖ ≤ C * ε)
    (f : ℕ → M) (hf : ∀ j, f j ≠ 0) (ho : ∀ j, ∀ Q ∉ S, ‖(FunctionFieldAdelesRiemannRoch.ord Q (f j) : Qb p)‖ ≤ ((p : ℝ)⁻¹) ^ j) :
    Tendsto (fun j => φ (dx (Qb p) M (f j) / f j) - φ (ξ (f j))) atTop (𝓝 0) := by
  obtain ⟨δ, h0, h1⟩ := exists_pos_le_norm_sub_io_of_notMem G hx
  obtain ⟨δ', h0', h1'⟩ := exists_pos_le_norm_sub_io_of_notMem G (y := (φ (algebraMap (RatFunc (Qb p)) M RatFunc.X))⁻¹)
    fun h => hx (inv_inv (φ _) ▸ G.C'.inv_mem h)
  obtain ⟨C, hC⟩ := h G.CC φ (fun c => by rw [hs, G.io_norm, norm_algebraMap_padicComplex₃]) ⟨δ, h0, fun c => by rw [hs]; exact h1 _⟩
    ⟨δ', h0', fun c => by rw [hs, map_zero, sub_zero, map_inv₀]; exact h1' _⟩
  have := (tendsto_prime_inv_pow_zero (p := p)).const_mul C
  rw [mul_zero] at this
  exact squeeze_zero_norm (fun j => by rw [← map_sub]; exact hC _ _ (hf j) (by positivity) (ho j)) this

def padicComplexResidue (b : Place (Qb p) M) : M →+ ℂ_[p] :=
  AddMonoidHom.mk' (fun z => algebraMap (Qb p) ℂ_[p] (placeResidue b z)) fun y z => by rw [resF_add_eq, map_add]

theorem isSemilinearOverExtension_padicComplexResidue₂ (b : Place (Qb p) M) : isSemilinearOverExtension (Qb p) ℂ_[p] (padicComplexResidue b) := fun c z => by
  show algebraMap (Qb p) ℂ_[p] (placeResidue b (c • z)) = _
  rw [resF_smul_eq, map_mul]; rfl

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
