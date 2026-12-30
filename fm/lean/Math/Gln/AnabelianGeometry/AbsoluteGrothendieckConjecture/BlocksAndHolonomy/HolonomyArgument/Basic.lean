import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.TowerDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldBase.MonomialValuations

namespace AbsoluteGrothendieck.HolonomyTower.HolonomyArgument
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def twistedPadicLine (p : ℕ) [Fact p.Prime] : Type := ℂ_[p]

instance instAddCommGroupTwistedLine : AddCommGroup (twistedPadicLine p) := inferInstanceAs (AddCommGroup ℂ_[p])

def twistedLineVal₂ (a : twistedPadicLine p) : ℂ_[p] := a
def toTwistedLine (a : ℂ_[p]) : twistedPadicLine p := a

theorem galois_smul_chi_zpow (σ τ : padicAbsGaloisGroup p) (z : ℤ) : σ • (chi p τ ^ z) = chi p τ ^ z := by
  have h : chi p τ = algebraMap ℚ_[p] ℂ_[p] (((padicCyclotomicChar τ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := rfl
  rw [h, ← map_zpow₀, padicAbsGalois_smul_algebraMap]

theorem chi_galois_mul (σ τ : padicAbsGaloisGroup p) : chi p (σ * τ) = chi p σ * chi p τ := by
  simp only [chi, map_mul, Units.val_mul]

theorem chi_galois_one : chi p (1 : padicAbsGaloisGroup p) = 1 := by
  simp only [chi, map_one, Units.val_one]

theorem norm_chi_galois (σ : padicAbsGaloisGroup p) : ‖chi p σ‖ = 1 := by
  have h : chi p σ = algebraMap ℚ_[p] ℂ_[p] (((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := rfl
  rw [h, padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt]
  exact PadicInt.isUnit_iff.1 (Units.isUnit _)

theorem padicGalois_one_smul₂ (a : ℂ_[p]) : (1 : padicAbsGaloisGroup p) • a = a := (instMulSemiringActionAbsGaloisPadicComplex (p := p)).one_smul a
theorem padicGalois_mul_smul₃ (σ τ : padicAbsGaloisGroup p) (a : ℂ_[p]) : (σ * τ) • a = σ • τ • a := (instMulSemiringActionAbsGaloisPadicComplex (p := p)).mul_smul σ τ a
theorem padicGalois_smul_zero₂ (σ : padicAbsGaloisGroup p) : σ • (0 : ℂ_[p]) = 0 := map_zero (galoisExtendCompletion σ)
theorem padicGalois_smul_add₃ (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a + b) = σ • a + σ • b := map_add (galoisExtendCompletion σ) a b
theorem padicGalois_smul_mul₄ (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b := map_mul (galoisExtendCompletion σ) a b

@[reducible] def twistedLineAction {Γ : Type} [Group Γ] (f : Γ →* padicAbsGaloisGroup p) (z : ℤ) : DistribMulAction Γ (twistedPadicLine p) where
  smul σ a := toTwistedLine (chi p (f σ) ^ z * f σ • twistedLineVal₂ a)
  one_smul a := by
    show chi p (f 1) ^ z * f 1 • twistedLineVal₂ a = twistedLineVal₂ a
    rw [map_one, chi_galois_one, one_zpow, one_mul, padicGalois_one_smul₂]
  mul_smul σ τ a := by
    show chi p (f (σ * τ)) ^ z * f (σ * τ) • twistedLineVal₂ a = chi p (f σ) ^ z * f σ • (chi p (f τ) ^ z * f τ • twistedLineVal₂ a)
    rw [map_mul, chi_galois_mul, mul_zpow, padicGalois_smul_mul₄, galois_smul_chi_zpow, padicGalois_mul_smul₃, mul_assoc]
  smul_zero σ := by
    show chi p (f σ) ^ z * f σ • (0 : ℂ_[p]) = (0 : ℂ_[p])
    rw [padicGalois_smul_zero₂, mul_zero]
  smul_add σ a a' := by
    show chi p (f σ) ^ z * f σ • (twistedLineVal₂ a + twistedLineVal₂ a') =
      chi p (f σ) ^ z * f σ • twistedLineVal₂ a + chi p (f σ) ^ z * f σ • twistedLineVal₂ a'
    rw [padicGalois_smul_add₃, mul_add]

theorem norm_chi_zpow_mul_smul (σ : padicAbsGaloisGroup p) (z : ℤ) (a : ℂ_[p]) : ‖chi p σ ^ z * σ • a‖ = ‖a‖ := by
  rw [norm_mul, norm_zpow, norm_padicAbsGalois_smul, norm_chi_galois, one_zpow, one_mul]

def twistedLineBall (ε : ℝ) (hε : 0 ≤ ε) : AddSubgroup (twistedPadicLine p) where
  carrier := {a | ‖twistedLineVal₂ a‖ ≤ ε}
  zero_mem' := by show ‖(0 : ℂ_[p])‖ ≤ ε; rw [norm_zero]; exact hε
  add_mem' := by
    intro a a' ha ha'
    show ‖twistedLineVal₂ a + twistedLineVal₂ a'‖ ≤ ε
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha ha')
  neg_mem' := by
    intro a ha
    show ‖-twistedLineVal₂ a‖ ≤ ε
    rw [norm_neg]; exact ha

theorem exists_pow_smul_mem_twistedLineBall (ε : ℝ) (hε : 0 < ε) (a : twistedPadicLine p) : ∃ n : ℕ, p ^ n • a ∈ twistedLineBall ε hε.le := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖twistedLineVal₂ a‖ / ε) hp
  refine ⟨n, ?_⟩
  show ‖p ^ n • twistedLineVal₂ a‖ ≤ ε
  rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow, padicComplex_norm_prime₄, inv_pow, inv_mul_le_iff₀ (by positivity)]
  exact ((div_lt_iff₀ hε).1 hn).le

section Nb
variable {CC : Type} [NontriviallyNormedField CC] {h : ℕ}

def rangeClosedThickening [IsUltrametricDist CC] (β : (Fin h → ℤ_[p]) →+ CC) (μ : ℝ) (hμ : 0 ≤ μ) : AddSubgroup CC where
  carrier := {z | ∃ a, ‖z - β a‖ ≤ μ}
  zero_mem' := ⟨0, by rw [map_zero, sub_zero, norm_zero]; exact hμ⟩
  add_mem' := by
    rintro z z' ⟨a, ha⟩ ⟨a', ha'⟩
    refine ⟨a + a', ?_⟩
    rw [map_add, show z + z' - (β a + β a') = (z - β a) + (z' - β a') by abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha ha')
  neg_mem' := by
    rintro z ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    rw [map_neg, show -z - -β a = -(z - β a) by abel, norm_neg]
    exact ha

theorem mem_rangeClosedThickening_of_norm_le [IsUltrametricDist CC] (β : (Fin h → ℤ_[p]) →+ CC) {μ : ℝ} (hμ : 0 ≤ μ) {z : CC}
    (hz : ‖z‖ ≤ μ) : z ∈ rangeClosedThickening β μ hμ := ⟨0, by rwa [map_zero, sub_zero]⟩

theorem near_iso_map_iff {m R f : ℕ} {L : LeafModule₂ p CC m h R f} (j : L.Iso) (μ : ℝ) (x x' : CC) :
    Near (L.β 0) μ (j.map x) (j.map x') ↔ Near (L.β 0) μ x x' := by
  have key : ∀ a, ‖j.map x' - j.map x - L.β 0 (j.q a)‖ = ‖x' - x - L.β 0 a‖ := fun a => by
    rw [j.hq, ← j.γ_norm (x' - x - L.β 0 a), ← one_mul ‖j.γ _‖, ← j.u_norm 0, ← norm_mul]
    congr 1
    simp only [LeafModule₂.Iso.map, map_sub]
    ring
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨j.q.symm a, ?_⟩
    rwa [← key, Equiv.apply_symm_apply]
  · rintro ⟨a, ha⟩
    exact ⟨j.q a, by rwa [key]⟩

theorem leafIso_map_bijective₂ {m R f : ℕ} {L : LeafModule₂ p CC m h R f} (j : L.Iso) : Function.Bijective j.map := by
  have hu : j.u 0 ≠ 0 := fun h0 => by simpa [h0] using j.u_norm 0
  constructor
  · intro x y hxy
    exact j.γ.injective (mul_left_cancel₀ hu (add_right_cancel hxy))
  · intro y
    refine ⟨j.γ.symm ((j.u 0)⁻¹ * (y - j.a 0)), ?_⟩
    simp only [LeafModule₂.Iso.map, RingEquiv.apply_symm_apply]
    field_simp
    ring
end Nb

theorem one_le_mul_norm_natCast_padicComplex (t : ℕ) (ht : 1 ≤ t) : 1 ≤ (t : ℝ) * ‖(t : ℂ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨e, u, hu, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : t ≠ 0) p hp.ne_one
  have h1 : ‖(u : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), padicComplex_norm_algebraMap]
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu)
  have hu1 : (1 : ℝ) ≤ u := by
    have : u ≠ 0 := fun h0 => hu (h0 ▸ dvd_zero p)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [he]
  push_cast
  rw [norm_mul, norm_pow, padicComplex_norm_prime₄, h1, mul_one, inv_pow, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
  exact hu1

theorem norm_natCast_padicComplex_le_one₄ (t : ℕ) : ‖(t : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ t

end
end AbsoluteGrothendieck.HolonomyTower.HolonomyArgument
