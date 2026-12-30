import Gln.GaussianModel.ArthurParameters.Spectrum.Ultrapower
import Gln.GaussianModel.ArthurParameters.Arithmetic.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open NumberField IsDedekindDomain MeasureTheory Filter Topology

namespace Spectrum
variable {Γ Ω J : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] [MeasurableConstSMul Γ Ω] (μ : Measure Ω) [SMulInvariantMeasure Γ Ω μ]

variable (Γ) in
def koopmanRepresentation : Representation ℂ Γ (Lp ℂ 2 μ) where
  toFun γ := DistribSMul.toLinearMap ℂ _ (DomMulAct.mk γ⁻¹)
  map_one' := by ext1; simp
  map_mul' _ _ := by ext1; simp [mul_smul]

theorem norm_koopmanRepresentation (γ f) : ‖koopmanRepresentation Γ μ γ f‖ = ‖f‖ := DomMulAct.norm_smul_Lp _ _

variable {μ} in
theorem enorm_sum {f : Lp ℂ 2 μ} {φ : Ω → ℂ} (e : f =ᵐ[μ] φ) (s : Finset J) (z : J → ℂ) (γ : J → Γ) (c : ℂ) :
    ‖∑ j ∈ s, z j • koopmanRepresentation Γ μ (γ j) f - c • f‖ₑ = eLpNorm (fun ω => ∑ j ∈ s, z j * φ ((γ j)⁻¹ • ω) - c * φ ω) 2 μ := by
  classical
  have : ⇑(∑ j ∈ s, z j • koopmanRepresentation Γ μ (γ j) f) =ᵐ[μ] fun ω => ∑ j ∈ s, z j * φ ((γ j)⁻¹ • ω) := by
    induction s using Finset.induction with
    | empty => exact Lp.coeFn_zero ..
    | insert j s h ih =>
      simp only [Finset.sum_insert h]
      exact (Lp.coeFn_add _ _).trans (.add ((Lp.coeFn_smul _ _).trans (((DomMulAct.smul_Lp_ae_eq _ f).trans
        ((measurePreserving_smul (γ j)⁻¹ μ).quasiMeasurePreserving.ae_eq_comp e)).const_smul (z j))) ih)
  rw [Lp.enorm_def]
  exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (this.sub ((Lp.coeFn_smul _ _).trans (e.const_smul c))))

theorem norm_sum_le (s : Finset J) (z : J → ℂ) (γ : J → Γ) (c : NNReal)
    (h : ∀ φ : SimpleFunc Ω ℂ, eLpNorm (fun ω => ∑ j ∈ s, z j * φ ((γ j)⁻¹ • ω)) 2 μ ≤ c * eLpNorm φ 2 μ) (f) :
    ‖∑ j ∈ s, z j • koopmanRepresentation Γ μ (γ j) f‖ ≤ c * ‖f‖ := by
  have (γ : Γ) : Continuous (koopmanRepresentation Γ μ γ) := (AddMonoidHomClass.isometry_of_norm _ (norm_koopmanRepresentation μ γ)).continuous
  refine (Lp.simpleFunc.denseRange (by simp)).induction_on f (isClosed_le (by fun_prop) (by fun_prop)) fun y => ?_
  have e := (Lp.simpleFunc.toSimpleFunc_eq_toFun y).symm
  have p := h (Lp.simpleFunc.toSimpleFunc y)
  have q := enorm_sum e s z γ 0
  simp only [zero_smul, zero_mul, sub_zero] at q
  rw [← q, ← eLpNorm_congr_ae e, ← Lp.enorm_def, enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at p
  exact p

end Spectrum

namespace Chevalley
variable {ι n E H : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field E] [NumberField E] {C : Cartan ι} (G : Chevalley C n)
  (v : HeightOneSpectrum (𝓞 E)) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem finite_doubleCoset (x : _ ⧸ G.integral v) : (MulAction.orbit (G.integral v) x).Finite :=
  have := QuotientGroup.discreteTopology (G.isOpen_integral v)
  have : CompactSpace (G.integral v) := isCompact_iff_compactSpace.1 (G.isCompact_integral v)
  (isCompact_range (f := fun k : G.integral v => k • x) (by fun_prop)).finite_of_discrete

structure IsForm (g : ι → ℂˣ) (ρ : Representation ℂ (G.points (v.adicCompletion E)) H) (ξ : H) : Prop where
  norm : ‖ξ‖ = 1
  unitary (x y) : ‖ρ x y‖ = ‖y‖
  fixed : ∀ k ∈ G.integral v, ρ k ξ = ξ
  hecke : ∃ f, G.IsPlaneWave v g f ∧ ∀ x, ∑ᶠ y ∈ MulAction.orbit (G.integral v) (QuotientGroup.mk x : _ ⧸ G.integral v), ρ y.out ξ = G.hecke v x f • ξ
  weak {Γ : Type} [Group Γ] [MulAction Γ (G.Space E)] (τ : Γ →* G.points (v.adicCompletion E)) :
    (∀ (γ : Γ) (ω : G.Space E), γ • ω = G.place v (τ γ) • ω) → WeaklyContained (G.colours E) (ρ.comp τ)

set_option maxHeartbeats 800000 in
variable {G v} in
theorem InSpectrum.exists_form {g} (h : G.InSpectrum v g) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (ρ : _) (ξ : H), G.IsForm v g ρ ξ := by
  classical
  obtain ⟨m, f, _, _, wave, h⟩ := h
  obtain rfl := G.eq_measure m
  choose φ meas one fixed near using fun i : Finset _ × ℕ => h i.1 (i.2 : ENNReal)⁻¹ (by simp)
  have mem (i) : MemLp (φ i) 2 (G.measure E) := by simp [MemLp, (meas i).aestronglyMeasurable, one]
  obtain ⟨H, _, _, ρ, ξ, norm, unitary, key⟩ := Spectrum.exists_limit ((Spectrum.koopmanRepresentation _ (G.measure E)).comp (G.place v))
    (fun _ => Spectrum.norm_koopmanRepresentation _ _) (atTop ×ˢ atTop) (x := fun i => (mem i).toLp) (by simp [one])
  have small {J : Type} (s : Finset J) (γ : J → G.points (v.adicCompletion E)) (c : ℂ) (h : ∀ᶠ i : Finset (G.points (v.adicCompletion E)) × ℕ in atTop ×ˢ atTop,
      eLpNorm (fun ω => ∑ j ∈ s, φ i (G.place v (γ j)⁻¹ • ω) - c * φ i ω) 2 (G.measure E) ≤ (i.2 : ENNReal)⁻¹) : ∑ j ∈ s, ρ (γ j) ξ = c • ξ := by
    refine Eq.trans (by simp) ((key s 1 γ).1 c (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_zero_iff_enorm_tendsto_zero.2 ?_)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ENNReal.tendsto_inv_nat_nhds_zero.comp tendsto_snd) (by simp)
      (h.mono fun i h => (Spectrum.enorm_sum (mem i).coeFn_toLp ..).trans_le (by simpa using h))
  refine ⟨H, _, _, ρ, ξ, norm, unitary, fun k hk => ?_, ⟨f, wave, fun x => ?_⟩, fun τ act a c h => ?_⟩
  · simpa using small {k} id 1 (.of_forall fun i => by simp [-map_inv, fixed i _ (inv_mem hk)])
  · rw [finsum_mem_eq_finite_toFinset_sum _ (G.finite_doubleCoset v _)]
    refine small _ _ _ (((eventually_ge_atTop {x}).prod_inl _).mono fun i h => ?_)
    simpa only [Chevalley.hecke, finsum_mem_eq_finite_toFinset_sum _ (G.finite_doubleCoset v _)] using (near i x (by simpa using h)).le
  refine (key a.support a τ).2 c (Spectrum.norm_sum_le _ a.support a (fun γ => G.place v (τ γ)) c fun φ => ?_)
  simpa only [Finsupp.sum, act, map_inv] using! h φ ⟨φ.finite_range, φ.measurableSet_preimage⟩

end Chevalley
end ArthurParameters
