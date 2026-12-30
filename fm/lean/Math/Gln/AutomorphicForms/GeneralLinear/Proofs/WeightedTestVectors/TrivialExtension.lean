import Gln.AutomorphicForms.GeneralLinear.WeightedTestVectors.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TwistBounds.TwistLocalFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorTrivialExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WeightedTestVectors

variable {k : Type} [Field k] [NumberField k]

theorem mem_ov_self_iff (S : Set (Pl k)) (w : Pl k) : w ∈ placesOver₉ k S ↔ w ∈ S := by
  unfold placesOver₉
  simp only [Set.mem_ofPred_eq]
  convert Iff.rfl using 2
  apply HeightOneSpectrum.ext
  ext x
  simp only [HeightOneSpectrum.under_asIdeal, Ideal.under, Ideal.mem_comap]
  convert Iff.rfl using 2
  rfl

theorem parUp (f : Form k) (S : Finset (Pl k)) (a : Sys k) (h : Par f S a) : ParUp f S a := by
  intro w hw
  refine h w fun hS => hw ?_
  convert hS using 1
  apply HeightOneSpectrum.ext
  ext x
  simp only [HeightOneSpectrum.under_asIdeal, Ideal.under, Ideal.mem_comap]
  convert Iff.rfl using 2
  symm
  rfl

theorem gl_one_ext₅ {R : Type} [CommRing R] {g h : GL (Fin 1) R} (e : g.val 0 0 = h.val 0 0) : g = h := by
  apply Units.ext; ext i j; fin_cases i; fin_cases j; exact e

theorem gl_fin_one_mul_comm₃ {R : Type} [CommRing R] (g h : GL (Fin 1) R) : g * h = h * g :=
  gl_one_ext₅ (by simp [Matrix.mul_apply, mul_comm])

theorem qs0 {R : Type} [CommRing R] {g : GL (Fin 1) R} (h : IsUnipotentFromRow 0 g) : g = 1 :=
  gl_one_ext₅ (by simpa using h 0 0 (by simp) le_rfl)

theorem zs1 {R : Type} [CommRing R] {g : GL (Fin 1) R} (h : IsUnipotentTrivialColumns₂ 1 g) : g = 1 :=
  gl_one_ext₅ (by simpa using h.1 0 0 le_rfl)

theorem sat_one (v : Pl k) : Sat v (fun _ : G k 1 => (1 : ℂ)) {1} := by
  refine ⟨by simp, fun _ _ _ => rfl, fun ϖ _ i hi g => ?_⟩
  have horb : ∀ t : GL (Fin 1) (v.adicCompletion k),
      MulAction.orbit (KO v 1) (t : GL (Fin 1) (v.adicCompletion k) ⧸ KO v 1) = {(t : _ ⧸ KO v 1)} := by
    intro t
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨c, rfl⟩
    show c • ((t : GL (Fin 1) (v.adicCompletion k)) : _ ⧸ KO v 1) = t
    change ((c : GL (Fin 1) (v.adicCompletion k)) • ((t : GL (Fin 1) (v.adicCompletion k)) : _ ⧸ KO v 1)) = t
    rw [MulAction.Quotient.smul_coe, QuotientGroup.eq, smul_eq_mul, _root_.mul_inv_rev, gl_fin_one_mul_comm₃ t⁻¹,
      mul_assoc, inv_mul_cancel, mul_one]
    exact inv_mem c.2
  simp only [hecke, horb, finsum_mem_singleton, mul_one]
  interval_cases i <;> simp [Multiset.esymm, Multiset.powersetCard_one]

theorem eul_one (m : Multiset ℂ) (Y : ℂ) : eulerFactorPolynomial (ten m {1}) (1 * Y) = eulerFactorPolynomial m Y := by
  rw [GeneralLinearForms.Proofs₂.BoundedOrderTwistBound.eul_tw]; congr 1; simp

theorem modulus_pow₆ {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (e : ℕ) : IsModulus₂ S (M ^ e) := by
  refine ⟨by rw [Units.val_pow_eq_pow_val, map_pow, h.1, one_pow], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h.2.1 v)
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, h.2.2 v hv, one_pow]

theorem modulus_univ₂ {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) : IsModulus₂ Set.univ M :=
  ⟨h.1, h.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩

theorem near_one (S : Set (Pl k)) {ε : ℝ} (hε : 0 ≤ ε) (M : (Ad k)ˣ) : Near S ε M (1 : G k 1) := by
  refine ⟨by simpa using hε, fun v _ => map_one _, fun v => ⟨by rw [map_one]; exact one_mem _, fun a b => ?_⟩⟩
  simp

theorem base_const_one (c : k) (D : (Ad k)ˣ) (S : Set (Pl k)) : Base c D S (fun _ : Fin 1 => (1 : (Ad k)ˣ)) :=
  fun i => ⟨by simp, fun v _ => by simp, fun h => absurd h (by omega)⟩

theorem continuous_lrow : Continuous (lastRow₄ : G k 1 → Fin 1 → Ad k) := by
  unfold lastRow₄ lastEntry
  refine continuous_finsetSum _ fun a _ => ?_
  by_cases h : a.val + 1 = 1
  · simp only [h, if_true]
    exact (continuous_apply a).comp (show Continuous fun g : G k 1 => (g.val : Matrix (Fin 1) (Fin 1) (Ad k)) from Units.continuous_val)
  · simp only [h, if_false]; exact continuous_const

theorem eul_one' (m : Multiset ℂ) (Y : ℂ) : eulerFactorPolynomial (ten m {1}) Y = eulerFactorPolynomial m Y := by
  simpa using eul_one m Y

theorem j_id [AdeleTopologyProperties k] (hM : MatApi (Ad k) 1) (X : Dat k k) (hX : X.ι = RingHom.id _) (g : G k 1) :
    X.j le_rfl g = g := by
  apply gl_one_ext₅
  show (up le_rfl (GeneralLinearGroup.map X.ι g)).val 0 0 = g.val 0 0
  rw [(hM.up 1 le_rfl _).2.2.2.2 0 0, dif_pos ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩]
  simp [hX]

end GeneralLinearForms.Proofs₂.TestVectorTrivialExtension
