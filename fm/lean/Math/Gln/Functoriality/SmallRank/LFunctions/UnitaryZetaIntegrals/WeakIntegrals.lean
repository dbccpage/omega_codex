import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.DoubleCosetOrdering
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.SplitPlaceIsomorphism
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Elimination
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.EmbeddingInGeneralLinear
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.SplitTorusCharacter
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.LocalConverseTheorem
section
open MeasureTheory Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.S0
section wint
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] {V : Type} [AddCommGroup V] [Module ℂ V]
theorem eq_of_dual {y y' : V} (h : ∀ L : V →ₗ[ℂ] ℂ, L y = L y') : y = y' :=
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ (y - y')).1 fun L => by simp [h L])
def wint (h : G → ℂ) (φ : G → V) : V :=
  Classical.epsilon fun y : V => ∀ L : V →ₗ[ℂ] ℂ, L y = ∫ g, h g * L (φ g) ∂μ
theorem linearMap_wint_eq_integral {h : G → ℂ} {φ : G → V} (hl : IsLocallyConstant h) (hc : HasCompactSupport h)
    (hφ : IsLocallyConstant φ) (L : V →ₗ[ℂ] ℂ) : L (wint μ h φ) = ∫ g, h g * L (φ g) ∂μ := by
  have : ∃ y : V, ∀ L : V →ₗ[ℂ] ℂ, L y = ∫ g, h g * L (φ g) ∂μ := by
    obtain ⟨s, r, c, e⟩ := WhittakerFunctionals.quad' μ hφ hl hc
    exact ⟨∑ m ∈ s, c m • φ (r m), fun L => by rw [e L]; simp [map_sum]⟩
  exact Classical.epsilon_spec this L
end wint
section dft
variable {M : Type} [AddCommGroup M] [Module ℂ M] {P : ℕ} {F : ℤ → M}
def twS (P : ℕ) (F : ℤ → M) (t : ℂ) : M := ∑ j ∈ range P, t ^ (j : ℤ) • F j
theorem per_add (hF : ∀ j, F (j + P) = F j) (x m : ℤ) : F (x + P * m) = F x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih => rw [mul_add, mul_one, ← add_assoc, hF, ih]
  | pred i ih =>
    have h := hF (x + P * (-(i : ℤ) - 1))
    rw [show x + P * (-(i : ℤ) - 1) + P = x + P * (-(i : ℤ)) by ring, ih] at h
    exact h.symm
theorem per_emod (hF : ∀ j, F (j + P) = F j) (j : ℤ) : F j = F (j % P) := by
  conv_lhs => rw [← Int.emod_add_mul_ediv j P]
  exact per_add hF _ _
theorem sum_shift1 (hF : ∀ j, F (j + P) = F j) : ∑ j ∈ range P, F ((j : ℤ) + 1) = ∑ j ∈ range P, F j := by
  have h := Finset.sum_range_succ' (fun j : ℕ => F j) P
  rw [Finset.sum_range_succ] at h
  have h0 := hF 0
  rw [zero_add] at h0
  push_cast at h
  rw [h0] at h
  exact (add_right_cancel h).symm
theorem sum_shift (hF : ∀ j, F (j + P) = F j) (c : ℤ) : ∑ j ∈ range P, F ((j : ℤ) + c) = ∑ j ∈ range P, F j := by
  induction c using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    refine Eq.trans ?_ (sum_shift1 (F := fun j => F (j + i)) (fun j => by rw [add_right_comm, hF]))
    exact Finset.sum_congr rfl fun j _ => by congr 1; ring
  | pred i ih =>
    rw [← ih, ← sum_shift1 (F := fun j => F (j + (-(i : ℤ) - 1))) (fun j => by rw [add_right_comm, hF])]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring
theorem geom_root {ζ : ℂ} (hζ : IsPrimitiveRoot ζ P) (m : ℤ) :
    ∑ l ∈ range P, (ζ ^ m) ^ l = if (P : ℤ) ∣ m then (P : ℂ) else 0 := by
  split_ifs with h
  · rw [(hζ.zpow_eq_one_iff_dvd m).2 h]; simp
  · have h1 : ζ ^ m ≠ 1 := fun e => h ((hζ.zpow_eq_one_iff_dvd m).1 e)
    have h2 : (ζ ^ m) ^ P = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]
theorem dft_inv (hP : 0 < P) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ P) (hF : ∀ j, F (j + P) = F j) (j : ℤ) :
    (P : ℂ) • F j = ∑ l ∈ range P, (ζ ^ l) ^ (-j) • twS P F (ζ ^ l) := by
  have z0 : ζ ≠ 0 := hζ.ne_zero hP.ne'
  simp only [twS, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have e : ∀ i : ℕ, ∑ l ∈ range P, (ζ ^ l) ^ (-j) * (ζ ^ l) ^ (i : ℤ) = ∑ l ∈ range P, (ζ ^ ((i : ℤ) - j)) ^ l :=
    fun i => Finset.sum_congr rfl fun l _ => by
      rw [← zpow_add₀ (pow_ne_zero _ z0), ← zpow_natCast, ← zpow_mul, ← zpow_natCast (ζ ^ _), ← zpow_mul]
      ring_nf
  simp_rw [← Finset.sum_smul, e, geom_root hζ]
  have hP0 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have a1 := Int.emod_lt_of_pos j (show (0 : ℤ) < P by exact_mod_cast hP)
  have a2 := Int.emod_nonneg j hP0
  have key : ∀ i : ℕ, i ∈ range P → ((P : ℤ) ∣ (i : ℤ) - j ↔ i = (j % P).toNat) := fun i hi' => by
    have := Finset.mem_range.1 hi'
    rw [← Int.modEq_iff_dvd, Int.ModEq, Int.emod_eq_of_lt (a := (i : ℤ)) (by omega) (by omega)]
    generalize j % (P : ℤ) = r at *
    omega
  have hi : ((j % P).toNat) ∈ range P := Finset.mem_range.2 (by generalize j % (P : ℤ) = r at *; omega)
  rw [Finset.sum_eq_single_of_mem _ hi fun i hi' ne => by rw [if_neg (fun h => ne ((key i hi').1 h)), zero_smul]]
  rw [if_pos ((key _ hi).2 rfl), per_emod hF j, Int.toNat_of_nonneg a2]
theorem dft_shift (hP : 0 < P) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ P) (hF : ∀ j, F (j + P) = F j) (k : ℤ)
    (h : ∀ l ∈ range P, (ζ ^ l) ^ k ≠ 1 → twS P F (ζ ^ l) = 0) (j : ℤ) : F (j + k) = F j := by
  have z0 : ζ ≠ 0 := hζ.ne_zero hP.ne'
  refine smul_right_injective M (show (P : ℂ) ≠ 0 by exact_mod_cast hP.ne') ?_
  simp only [dft_inv hP hζ hF]
  refine Finset.sum_congr rfl fun l hl => ?_
  by_cases e : (ζ ^ l) ^ k = 1
  · rw [neg_add, zpow_add₀ (pow_ne_zero _ z0), zpow_neg (ζ ^ l) k, e, inv_one, mul_one]
  · rw [h l hl e, smul_zero, smul_zero]
theorem dft_ne (hP : 0 < P) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ P) (hF : ∀ j, F (j + P) = F j) {j : ℤ}
    (h : F j ≠ 0) : ∃ l ∈ range P, twS P F (ζ ^ l) ≠ 0 := by
  by_contra! H
  refine h (smul_right_injective M (show (P : ℂ) ≠ 0 by exact_mod_cast hP.ne') ?_)
  show (P : ℂ) • F j = (P : ℂ) • 0
  rw [dft_inv hP hζ hF, smul_zero]
  exact Finset.sum_eq_zero fun l hl => by rw [H l hl, smul_zero]
end dft
end UnitaryLift.S0
end
end
section
open MeasureTheory Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.S0
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (d : G → ℤ) (ρ : Representation ℂ G V) (ℓ : V →ₗ[ℂ] ℂ)
def cf (x : V) (j : ℤ) (g : G) : ℂ := if d g = j then ℓ (ρ g⁻¹ x) else 0
structure Hyp : Prop where
  hom : ∀ g h, d (g * h) = d g + d h
  lc : ∀ x j, IsLocallyConstant (cf d ρ ℓ x j)
  cs : ∀ x j, HasCompactSupport (cf d ρ ℓ x j)
variable (σ : Representation ℂ G V') (v : V')
def Φ (j : ℤ) (x : V) : V' := wint μ (cf d ρ ℓ x j) fun g => σ g v
variable {μ d ρ ℓ σ v} (H : Hyp d ρ ℓ) (hσ : IsLocallyConstant fun g => σ g v)
include H hσ
theorem Φ_spec (j x) (L : V' →ₗ[ℂ] ℂ) : L (Φ μ d ρ ℓ σ v j x) = ∫ g, cf d ρ ℓ x j g * L (σ g v) ∂μ :=
  linearMap_wint_eq_integral μ (H.lc x j) (H.cs x j) hσ L
theorem integrable_coefficient_mul_functional (j x) (L : V' →ₗ[ℂ] ℂ) : Integrable (fun g => cf d ρ ℓ x j g * L (σ g v)) μ :=
  ((H.lc x j).continuous.mul (hσ.comp L).continuous).integrable_of_hasCompactSupport (H.cs x j).mul_right
theorem Φ_add (j x x') : Φ μ d ρ ℓ σ v j (x + x') = Φ μ d ρ ℓ σ v j x + Φ μ d ρ ℓ σ v j x' :=
  eq_of_dual fun L => by
    rw [map_add, Φ_spec H hσ, Φ_spec H hσ, Φ_spec H hσ, ← integral_add (integrable_coefficient_mul_functional H hσ j x L) (integrable_coefficient_mul_functional H hσ j x' L)]
    congr 1; ext g; simp only [cf]; split_ifs <;> simp [add_mul]
theorem Φ_smul (j x) (c : ℂ) : Φ μ d ρ ℓ σ v j (c • x) = c • Φ μ d ρ ℓ σ v j x :=
  eq_of_dual fun L => by
    rw [map_smul, Φ_spec H hσ, Φ_spec H hσ, smul_eq_mul, ← integral_const_mul]
    congr 1; ext g; simp only [cf]; split_ifs <;> simp [mul_assoc]
variable (μ) in
def ΦL (j : ℤ) : V →ₗ[ℂ] V' := ⟨⟨Φ μ d ρ ℓ σ v j, Φ_add H hσ j⟩, fun c x => Φ_smul H hσ j x c⟩
theorem ΦL_apply (j x) : ΦL μ H hσ j x = Φ μ d ρ ℓ σ v j x := rfl
theorem Φ_eq (j h x) : Φ μ d ρ ℓ σ v j (ρ h x) = σ h (Φ μ d ρ ℓ σ v (j - d h) x) :=
  eq_of_dual fun L => by
    rw [Φ_spec H hσ, show L (σ h (Φ μ d ρ ℓ σ v (j - d h) x)) = (L ∘ₗ σ h) (Φ μ d ρ ℓ σ v (j - d h) x) from rfl,
      Φ_spec H hσ, ← integral_mul_left_eq_self _ h]
    congr 1; ext g
    simp only [cf, H.hom, mul_inv_rev, map_mul, Module.End.mul_apply, LinearMap.comp_apply]
    rw [← Module.End.mul_apply (ρ h⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    by_cases e : d g = j - d h
    · rw [if_pos (by omega), if_pos e]
    · rw [if_neg (by omega), if_neg e]
theorem Φ_per {z : G} {P : ℕ} (hdz : d z = P) {cρ cσ : ℂ} (hcρ : cρ ≠ 0)
    (hρz : ρ z = cρ • 1) (hσz : σ z = cσ • 1) (j x) :
    Φ μ d ρ ℓ σ v (j + P) x = (cσ / cρ) • Φ μ d ρ ℓ σ v j x :=
  eq_of_dual fun L => by
    have e1 : ∀ y, ρ z⁻¹ y = cρ⁻¹ • y := fun y => by
      have e : ρ z (ρ z⁻¹ y) = y := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [hρz] at e
      calc ρ z⁻¹ y = cρ⁻¹ • (cρ • ρ z⁻¹ y) := by rw [smul_smul, inv_mul_cancel₀ hcρ, one_smul]
        _ = cρ⁻¹ • y := by simpa using congrArg (cρ⁻¹ • ·) e
    rw [map_smul, Φ_spec H hσ, Φ_spec H hσ, smul_eq_mul, ← integral_const_mul, ← integral_mul_left_eq_self _ z]
    congr 1; ext g
    simp only [cf, H.hom, hdz, mul_inv_rev, map_mul, Module.End.mul_apply, e1, hσz, LinearMap.smul_apply,
      Module.End.one_apply, map_smul, smul_eq_mul]
    by_cases e : d g = j
    · rw [if_pos (by omega), if_pos e]; field_simp
    · rw [if_neg (by omega), if_neg e]; simp
variable {P : ℕ} {b : ℂ}
variable (μ) in
def ScaledFourierCoefficient (b : ℂ) (j : ℤ) : V →ₗ[ℂ] V' := (b ^ (-j)) • ΦL μ H hσ j
theorem scal {t b : ℂ} (ht : t ≠ 0) (hb : b ≠ 0) (m j : ℤ) :
    (t / b) ^ m * (t ^ (j - m) * b ^ (-(j - m))) = t ^ j * b ^ (-j) := by
  rw [div_zpow, zpow_sub₀ ht, zpow_neg, zpow_neg, zpow_sub₀ hb]; field_simp
theorem scaledFourierCoefficient_apply (j x) : ScaledFourierCoefficient μ H hσ b j x = b ^ (-j) • Φ μ d ρ ℓ σ v j x := rfl
theorem scaledFourierCoefficient_add_period {z : G} (hdz : d z = P) {cρ cσ : ℂ} (hcρ : cρ ≠ 0) (hρz : ρ z = cρ • 1) (hσz : σ z = cσ • 1)
    (hb0 : b ≠ 0) (hb : b ^ P = cσ / cρ) (j : ℤ) : ScaledFourierCoefficient μ H hσ b (j + P) = ScaledFourierCoefficient μ H hσ b j := by
  ext x
  rw [scaledFourierCoefficient_apply, scaledFourierCoefficient_apply, Φ_per H hσ hdz hcρ hρz hσz, smul_smul]
  congr 1
  rw [← hb, neg_add, zpow_add₀ hb0, zpow_neg b P, zpow_natCast]
  field_simp
theorem Ψ_tw (hF : ∀ j, ScaledFourierCoefficient μ H hσ b (j + P) = ScaledFourierCoefficient μ H hσ b j) {t : ℂ} (ht : t ≠ 0) (htP : t ^ P = 1)
    (hb0 : b ≠ 0) (h : G) (x : V) :
    twS P (ScaledFourierCoefficient μ H hσ b) t (ρ h x) = (t / b) ^ (d h) • σ h (twS P (ScaledFourierCoefficient μ H hσ b) t x) := by
  let f : ℤ → V' := fun i => t ^ i • ScaledFourierCoefficient μ H hσ b i x
  have fper : ∀ i, f (i + P) = f i := fun i => by
    simp only [f, hF, zpow_add₀ ht, zpow_natCast, htP, mul_one]
  have e1 : twS P (ScaledFourierCoefficient μ H hσ b) t x = ∑ j ∈ range P, f j := by
    simp [twS, f, LinearMap.sum_apply]
  rw [e1, ← sum_shift fper (-d h), map_sum, Finset.smul_sum]
  simp only [twS, LinearMap.sum_apply, LinearMap.smul_apply, f, scaledFourierCoefficient_apply, Φ_eq H hσ,
    map_smul, smul_smul, ← sub_eq_add_neg]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact (scal H hσ ht hb0 _ _).symm
theorem core_b (hP : 0 < P) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ P) (hF : ∀ j, ScaledFourierCoefficient μ H hσ b (j + P) = ScaledFourierCoefficient μ H hσ b j)
    (hb0 : b ≠ 0) {j : ℤ} {x : V} (h0 : Φ μ d ρ ℓ σ v j x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ T : V →ₗ[ℂ] V', T ≠ 0 ∧ ∀ h x, T (ρ h x) = c ^ (d h) • σ h (T x) := by
  have z0 : ζ ≠ 0 := hζ.ne_zero hP.ne'
  have h1 : ScaledFourierCoefficient μ H hσ b j ≠ 0 := fun e => h0 (by
    have := congrArg (· x) e
    simp only [scaledFourierCoefficient_apply, LinearMap.zero_apply] at this
    exact (smul_eq_zero.1 this).resolve_left (zpow_ne_zero _ hb0))
  obtain ⟨l, -, hl⟩ := dft_ne hP hζ hF h1
  exact ⟨ζ ^ l / b, div_ne_zero (pow_ne_zero _ z0) hb0, _, hl, Ψ_tw H hσ hF (pow_ne_zero _ z0)
    (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) hb0⟩
theorem core_a (hP : 0 < P) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ P) (hF : ∀ j, ScaledFourierCoefficient μ H hσ b (j + P) = ScaledFourierCoefficient μ H hσ b j)
    (hb0 : b ≠ 0) (k : ℤ) (Hk : ∀ t : ℂ, t ≠ 0 → t ^ P = 1 → t ^ k ≠ 1 → ∀ T : V →ₗ[ℂ] V',
      (∀ h x, T (ρ h x) = (t / b) ^ (d h) • σ h (T x)) → T = 0) (j : ℤ) :
    ScaledFourierCoefficient μ H hσ b (j + k) = ScaledFourierCoefficient μ H hσ b j := by
  have z0 : ζ ≠ 0 := hζ.ne_zero hP.ne'
  refine dft_shift hP hζ hF k (fun l _ hne => ?_) j
  have hP' : (ζ ^ l) ^ P = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  exact Hk _ (pow_ne_zero _ z0) hP' hne _ (Ψ_tw H hσ hF (pow_ne_zero _ z0) hP' hb0)
theorem core_c (Λ : V' →ₗ[ℂ] ℂ) (t : ℂ) (x : V) (h : Λ (twS P (ScaledFourierCoefficient μ H hσ b) t x) ≠ 0) :
    ∃ j : ℤ, Λ (Φ μ d ρ ℓ σ v j x) ≠ 0 := by
  by_contra! H'
  refine h ?_
  simp [twS, LinearMap.sum_apply, scaledFourierCoefficient_apply, H']
end UnitaryLift.S0
end
end
section
open MeasureTheory Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.S0
theorem exists_eig {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (T : Module.End ℂ W)
    (hT : ∀ k : ℕ, T ^ k ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ ∃ w : W, w ≠ 0 ∧ T w = c • w := by
  by_contra! H
  have hr : ∀ r ∈ (minpoly ℂ T).roots, r = 0 := fun r hr => by
    by_contra h0
    obtain ⟨w, hw⟩ := (Module.End.hasEigenvalue_of_isRoot (Polynomial.isRoot_of_mem_roots hr)).exists_hasEigenvector
    exact H r h0 w hw.2 hw.apply_eq_smul
  have hp := (IsAlgClosed.splits (minpoly ℂ T)).eq_prod_roots_of_monic (minpoly.monic (Algebra.IsIntegral.isIntegral T))
  have e : (minpoly ℂ T).roots = Multiset.replicate (Multiset.card (minpoly ℂ T).roots) 0 :=
    Multiset.eq_replicate.2 ⟨rfl, hr⟩
  generalize Multiset.card (minpoly ℂ T).roots = n at e
  rw [e] at hp
  simp only [Multiset.map_replicate, map_zero, sub_zero, Multiset.prod_replicate] at hp
  have := minpoly.aeval ℂ T
  rw [hp, map_pow, Polynomial.aeval_X] at this
  exact hT n this
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] {V : Type} [AddCommGroup V] [Module ℂ V]
  (d : G → ℤ) (ρ : Representation ℂ G V) (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (χ : G → ℂ)
structure Uni : Prop where
  hom : ∀ g h, d (g * h) = d g + d h
  dlc : IsLocallyConstant d
  sm : ∀ x, IsLocallyConstant fun g => ρ g x
  pos : ∀ x, x ≠ 0 → 0 < (ip x x).re
  herm : ∀ x y, ip y x = starRingEnd ℂ (ip x y)
  inv : ∀ g x y, ip (χ g • ρ g x) (χ g • ρ g y) = ip x y
  χ0 : ∀ g, d g = 0 → χ g = 1
  cs : ∀ a b, HasCompactSupport (cf d ρ (ip a) b 0)
  adm : ∀ J : Subgroup G, IsOpen (J : Set G) → ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧
    ∀ ξ, (∀ j ∈ J, ρ j ξ = ξ) → ξ ∈ W
variable {μ d ρ ip χ} (U : Uni d ρ ip χ)
include U
theorem Uni.d1 : d 1 = 0 := by have := U.hom 1 1; simp at this; exact this
theorem Uni.dinv (g : G) : d g⁻¹ = -d g := by have := U.hom g⁻¹ g; rw [inv_mul_cancel, U.d1] at this; omega
theorem Uni.inner_rep_rep_of_degree_zero {g : G} (hg : d g = 0) (x y) : ip (ρ g x) (ρ g y) = ip x y := by
  simpa [U.χ0 g hg] using U.inv g x y
theorem Uni.inner_rep_left_eq_inv_of_degree_zero {g : G} (hg : d g = 0) (x y) : ip (ρ g x) y = ip x (ρ g⁻¹ y) := by
  rw [← U.inner_rep_rep_of_degree_zero hg x, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
theorem Uni.lc (ℓ : V →ₗ[ℂ] ℂ) (x j) : IsLocallyConstant (cf d ρ ℓ x j) :=
  (U.dlc.prodMk ((U.sm x).comp_continuous continuous_inv)).comp fun p => if p.1 = j then ℓ p.2 else 0
theorem Uni.hyp (a : V) (hcs : ∀ x j, HasCompactSupport (cf d ρ (ip a) x j)) : Hyp d ρ (ip a) :=
  ⟨U.hom, U.lc _, hcs⟩
theorem Uni.pos_int {a : V} (ha : a ≠ 0) : ∫ g, cf d ρ (ip a) a 0 g * ip a (ρ g a) ∂μ ≠ 0 := by
  let f : G → ℝ := fun g => ‖cf d ρ (ip a) a 0 g⁻¹‖ ^ 2
  have e : ∀ g, cf d ρ (ip a) a 0 g * ip a (ρ g a) = (f g : ℂ) := fun g => by
    simp only [f, cf, U.dinv, inv_inv]
    split_ifs with h1 h2 h2
    · rw [← U.inner_rep_left_eq_inv_of_degree_zero h1, U.herm, Complex.conj_mul']; push_cast; ring
    · omega
    · omega
    · simp
  rw [show (fun g => cf d ρ (ip a) a 0 g * ip a (ρ g a)) = fun g => ((f g : ℝ) : ℂ) from funext e, integral_complex_ofReal]
  refine Complex.ofReal_ne_zero.2 (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) ?_ ?_
    (fun g => by positivity) ?_).ne'
  · exact ((U.lc _ a 0).comp_continuous continuous_inv).continuous.norm.pow 2
  · refine ((U.cs a a).comp_homeomorph (Homeomorph.inv G)).mono fun g hg e => hg ?_
    simp only [f]; rw [show cf d ρ (ip a) a 0 g⁻¹ = 0 from e]; simp
  · simp only [f, cf, inv_one, U.d1, if_true, map_one, Module.End.one_apply]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 fun e => (U.pos a ha).ne' (by simp [e]))
variable (μ d ρ ip) in
def MatrixCoefficientConvolution (a v : V) : V := wint μ (cf d ρ (ip a) a 0) fun g => ρ g v
theorem Q_spec (a v : V) (L : V →ₗ[ℂ] ℂ) : L (MatrixCoefficientConvolution μ d ρ ip a v) = ∫ g, cf d ρ (ip a) a 0 g * L (ρ g v) ∂μ :=
  linearMap_wint_eq_integral μ (U.lc _ a 0) (U.cs a a) (U.sm v) L
theorem Q_int (a v : V) (L : V →ₗ[ℂ] ℂ) : Integrable (fun g => cf d ρ (ip a) a 0 g * L (ρ g v)) μ :=
  ((U.lc _ a 0).continuous.mul ((U.sm v).comp L).continuous).integrable_of_hasCompactSupport (U.cs a a).mul_right
variable (μ) in
def MatrixCoefficientConvolutionMap (a : V) : V →ₗ[ℂ] V where
  toFun := MatrixCoefficientConvolution μ d ρ ip a
  map_add' v v' := eq_of_dual fun L => by
    rw [map_add, Q_spec U, Q_spec U, Q_spec U, ← integral_add (Q_int U a v L) (Q_int U a v' L)]
    simp [mul_add]
  map_smul' c v := eq_of_dual fun L => by
    rw [map_smul, Q_spec U, Q_spec U, smul_eq_mul, ← integral_const_mul]
    simp [mul_left_comm]
theorem Q_self [μ.IsInvInvariant] (a v w : V) : ip (MatrixCoefficientConvolution μ d ρ ip a v) w = ip v (MatrixCoefficientConvolution μ d ρ ip a w) := by
  rw [U.herm w, Q_spec U, Q_spec U, ← integral_conj, ← integral_inv_eq_self _ μ]
  congr 1; ext g
  simp only [cf, U.dinv, inv_inv, map_mul]
  split_ifs with h1 h2 h2
  · have hg : d g = 0 := by omega
    have h' : d g⁻¹ = 0 := by rw [U.dinv]; omega
    rw [← U.herm a (ρ g a), ← U.herm w (ρ g⁻¹ v), U.inner_rep_left_eq_inv_of_degree_zero hg a a, U.inner_rep_left_eq_inv_of_degree_zero h' v w, inv_inv]
  · omega
  · omega
  · simp
theorem Q_fix (a v : V) {k : G} (hk : d k = 0) (hka : ρ k a = a) : ρ k (MatrixCoefficientConvolution μ d ρ ip a v) = MatrixCoefficientConvolution μ d ρ ip a v :=
  eq_of_dual fun L => by
    have hka' : ρ k⁻¹ a = a := by
      conv_lhs => rw [← hka]
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [show L (ρ k (MatrixCoefficientConvolution μ d ρ ip a v)) = (L ∘ₗ ρ k) (MatrixCoefficientConvolution μ d ρ ip a v) from rfl, Q_spec U, Q_spec U]
    refine Eq.trans ?_ (integral_mul_left_eq_self (fun g => cf d ρ (ip a) a 0 g * L (ρ g v)) k)
    congr 1; ext g
    simp only [cf, U.hom, hk, zero_add, mul_inv_rev, map_mul, Module.End.mul_apply, hka', LinearMap.comp_apply]
theorem exists_u [μ.IsInvInvariant] {a : V} (ha : a ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ u : V, u ≠ 0 ∧ MatrixCoefficientConvolution μ d ρ ip a u = c • u := by
  let J : Subgroup G :=
    { carrier := {k | d k = 0 ∧ ρ k a = a}
      one_mem' := ⟨U.d1, by simp⟩
      mul_mem' := fun {x y} hx hy => ⟨by rw [U.hom, hx.1, hy.1]; rfl, by rw [map_mul, Module.End.mul_apply, hy.2, hx.2]⟩
      inv_mem' := fun {x} hx => ⟨by rw [U.dinv, hx.1]; rfl, by
        conv_lhs => rw [← hx.2]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]⟩ }
  have hJ : IsOpen (J : Set G) := (U.dlc.isOpen_fiber 0).inter ((U.sm a).isOpen_fiber a)
  obtain ⟨W0, fd, hW0⟩ := U.adm J hJ
  let Fx : Submodule ℂ V :=
    { carrier := {v | ∀ k ∈ J, ρ k v = v}
      add_mem' := fun hx hy k hk => by rw [map_add, hx k hk, hy k hk]
      zero_mem' := fun k _ => map_zero _
      smul_mem' := fun c x hx k hk => by rw [map_smul, hx k hk] }
  have : FiniteDimensional ℂ Fx := Submodule.finiteDimensional_of_le (fun v hv => hW0 v hv)
  have hQ : ∀ v ∈ Fx, MatrixCoefficientConvolutionMap μ U a v ∈ Fx := fun v _ k hk => Q_fix U a v hk.1 hk.2
  let T : Module.End ℂ Fx := (MatrixCoefficientConvolutionMap μ U a).restrict hQ
  have claim : ∀ b, MatrixCoefficientConvolution μ d ρ ip a b ≠ 0 → MatrixCoefficientConvolution μ d ρ ip a (MatrixCoefficientConvolution μ d ρ ip a b) ≠ 0 := fun b hb e => by
    have := Q_self (μ := μ) U a b (MatrixCoefficientConvolution μ d ρ ip a b)
    rw [e, map_zero] at this
    exact (U.pos _ hb).ne' (by rw [this]; rfl)
  have h1 : MatrixCoefficientConvolution μ d ρ ip a a ≠ 0 := fun e => U.pos_int (μ := μ) ha (by rw [← Q_spec U, e, map_zero])
  have hk : ∀ k : ℕ, (MatrixCoefficientConvolutionMap μ U a ^ (k + 1)) a ≠ 0 := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact h1
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      rw [pow_succ', Module.End.mul_apply] at ih
      exact claim _ ih
  have hT : ∀ k : ℕ, ((T ^ k) ⟨a, fun k hk => hk.2⟩ : V) = (MatrixCoefficientConvolutionMap μ U a ^ k) a := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, LinearMap.coe_restrict_apply, ih, pow_succ', Module.End.mul_apply]
  obtain ⟨c, hc, w, hw, e⟩ := exists_eig T fun k e => by
    have := hT k
    rw [e, LinearMap.zero_apply] at this
    rcases k with _ | k
    · exact ha (by simpa using this.symm)
    · exact hk k (by rw [← this]; rfl)
  refine ⟨c, hc, w, fun h => hw (Subtype.ext h), ?_⟩
  have := congrArg Subtype.val e
  exact this
end UnitaryLift.S0
end
end
section
open MeasureTheory Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.S0
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] {V : Type} [AddCommGroup V] [Module ℂ V]
  {d : G → ℤ} {ρ : Representation ℂ G V} {ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {χ : G → ℂ} (U : Uni d ρ ip χ)
include U
variable (d ρ ip) in
def m0 (c : ℂ) (a : V) (g : G) : ℂ := (starRingEnd ℂ c)⁻¹ * cf d ρ (ip a) a 0 g⁻¹
theorem m0_lc (c : ℂ) (a : V) : IsLocallyConstant (m0 d ρ ip c a) :=
  ((U.lc _ a 0).comp_continuous continuous_inv).comp fun z => (starRingEnd ℂ c)⁻¹ * z
theorem m0_cs (c : ℂ) (a : V) : HasCompactSupport (m0 d ρ ip c a) :=
  ((U.cs a a).comp_homeomorph (Homeomorph.inv G)).mul_left
theorem m0_supp {c : ℂ} {a : V} {g : G} (h : m0 d ρ ip c a g ≠ 0) : d g = 0 := by
  by_contra e
  refine h ?_
  simp only [m0, cf, U.dinv]
  rw [if_neg (by omega), mul_zero]
theorem integral_matrixCoeff_mul_inner_eq [μ.IsInvInvariant] {c : ℂ} {a u : V} (hc : c ≠ 0) (hu : MatrixCoefficientConvolution μ d ρ ip a u = c • u) (y : V) :
    ∫ x, m0 d ρ ip c a x * ip u (ρ x⁻¹ y) ∂μ = ip u y := by
  have h := Q_spec (μ := μ) U a u (ip y)
  rw [hu, map_smul, smul_eq_mul] at h
  have h2 := congrArg (starRingEnd ℂ) h
  rw [← integral_conj, map_mul, ← U.herm y u] at h2
  have e : ∀ x, m0 d ρ ip c a x * ip u (ρ x⁻¹ y) =
      (starRingEnd ℂ c)⁻¹ * starRingEnd ℂ (cf d ρ (ip a) a 0 x * ip y (ρ x u)) := fun x => by
    simp only [m0, cf, U.dinv, inv_inv, map_mul]
    split_ifs with h1 h1'
    · have h' : d x⁻¹ = 0 := by rw [U.dinv]; omega
      rw [← U.herm a (ρ x⁻¹ a), ← U.herm y (ρ x u), U.inner_rep_left_eq_inv_of_degree_zero h' a a, inv_inv, U.inner_rep_left_eq_inv_of_degree_zero h1' u y]; ring
    · omega
    · omega
    · simp
  simp_rw [e]
  rw [integral_const_mul, ← h2, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hc), one_mul]
theorem matrix_coefficient_reproducing [μ.IsInvInvariant] {c : ℂ} {a u : V} (hc : c ≠ 0) (hu : MatrixCoefficientConvolution μ d ρ ip a u = c • u) (x : V) (j : ℤ)
    (g : G) : ∫ y, m0 d ρ ip c a y * cf d ρ (ip u) x j (g * y) ∂μ = cf d ρ (ip u) x j g := by
  by_cases hg : d g = j
  · have e : ∀ y, m0 d ρ ip c a y * cf d ρ (ip u) x j (g * y) = m0 d ρ ip c a y * ip u (ρ y⁻¹ (ρ g⁻¹ x)) :=
      fun y => by
        by_cases h0 : m0 d ρ ip c a y = 0
        · rw [h0, zero_mul, zero_mul]
        · have hy := m0_supp U h0
          simp only [cf, U.hom, hy, add_zero, hg, if_true, mul_inv_rev, map_mul, Module.End.mul_apply]
    simp_rw [e]
    rw [integral_matrixCoeff_mul_inner_eq U hc hu]
    simp [cf, hg]
  · have e : ∀ y, m0 d ρ ip c a y * cf d ρ (ip u) x j (g * y) = 0 := fun y => by
      by_cases h0 : m0 d ρ ip c a y = 0
      · rw [h0, zero_mul]
      · have hy := m0_supp U h0
        simp only [cf, U.hom, hy, add_zero, if_neg hg, mul_zero]
    simp_rw [e]
    simp [cf, hg]
variable {Us : Subgroup G} (hUc : IsClosed (Us : Set G)) (hU0 : ∀ w ∈ Us, d w = 0)
  (ν : Measure Us) [ν.IsHaarMeasure]
include hUc hU0
theorem integrable_matrixCoefficient_unipotent (a' b : V) : Integrable (fun w : Us => ip (ρ w.1⁻¹ a') b) ν := by
  have hlc : IsLocallyConstant fun w : Us => ip (ρ w.1⁻¹ a') b :=
    ((U.sm a').comp_continuous (continuous_inv.comp continuous_subtype_val)).comp fun p => ip p b
  have hcs : HasCompactSupport fun w : Us => ip (ρ w.1⁻¹ a') b := by
    have h1 : HasCompactSupport ((cf d ρ (ip b) a' 0) ∘ (Subtype.val : Us → G)) :=
      (U.cs b a').comp_isClosedEmbedding hUc.isClosedEmbedding_subtypeVal
    have e : (fun w : Us => ip (ρ w.1⁻¹ a') b) = (starRingEnd ℂ) ∘ ((cf d ρ (ip b) a' 0) ∘ (Subtype.val : Us → G)) :=
      funext fun w => by
        simp only [Function.comp, cf, hU0 w.1 w.2, if_true]
        exact U.herm b _
    rw [e]
    exact h1.comp_left (map_zero _)
  exact hlc.continuous.integrable_of_hasCompactSupport hcs
theorem cuspF {a' : V} (ha' : a' ∈ Submodule.span ℂ {x | ∃ w ∈ Us, ∃ y, x = ρ w y - y}) (b : V) :
    ∫ w : Us, ip (ρ w.1⁻¹ a') b ∂ν = 0 := by
  induction ha' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w0, hw0, y, rfl⟩ := hx
    simp only [map_sub, LinearMap.sub_apply]
    rw [integral_sub (integrable_matrixCoefficient_unipotent U hUc hU0 ν _ b) (integrable_matrixCoefficient_unipotent U hUc hU0 ν y b), sub_eq_zero,
      ← integral_mul_left_eq_self (fun w : Us => ip (ρ w.1⁻¹ y) b) (⟨w0, hw0⟩ : Us)⁻¹]
    congr 1; ext w
    simp [mul_inv_rev, map_mul, Module.End.mul_apply]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply]
    rw [integral_add (integrable_matrixCoefficient_unipotent U hUc hU0 ν x b) (integrable_matrixCoefficient_unipotent U hUc hU0 ν y b), hx, hy, add_zero]
  | smul r x _ hx =>
    simp only [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    rw [integral_const_mul, hx, mul_zero]
theorem m0_cusp (c : ℂ) (a : V) (hcv : ∀ a' : V, a' ∈ Submodule.span ℂ {x | ∃ w ∈ Us, ∃ y, x = ρ w y - y})
    (x y : G) : ∫ w : Us, m0 d ρ ip c a (x * w.1 * y) ∂ν = 0 := by
  by_cases h : d x + d y = 0
  · have e : ∀ w : Us, m0 d ρ ip c a (x * w.1 * y) = ((starRingEnd ℂ c)⁻¹ *
        (starRingEnd ℂ (χ x⁻¹) * χ x⁻¹)) * ip (ρ w.1⁻¹ (ρ x⁻¹ a)) (ρ y a) := fun w => by
      have hw : d w.1⁻¹ = 0 := by rw [U.dinv, hU0 _ w.2, neg_zero]
      simp only [m0, cf]
      rw [if_pos (by rw [U.dinv, U.hom, U.hom, hU0 _ w.2]; omega), inv_inv, map_mul, map_mul,
        Module.End.mul_apply, Module.End.mul_apply]
      have h1 := U.inv x⁻¹ a (ρ x (ρ w.1 (ρ y a)))
      have h2 : ρ x⁻¹ (ρ x (ρ w.1 (ρ y a))) = ρ w.1 (ρ y a) := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, h2] at h1
      rw [← h1, U.inner_rep_left_eq_inv_of_degree_zero hw, inv_inv]
      ring
    simp_rw [e]
    rw [integral_const_mul, cuspF U hUc hU0 ν (hcv _), mul_zero]
  · have e : ∀ w : Us, m0 d ρ ip c a (x * w.1 * y) = 0 := fun w => by
      simp only [m0, cf]
      rw [if_neg (by rw [U.dinv, U.hom, U.hom, hU0 _ w.2]; omega), mul_zero]
    simp [e]
end UnitaryLift.S0
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.S0
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer LocalHarmonicAnalysis.Jac
section dgl
variable {F : Type} [Field F] [NumberField F] {u : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
def detValuation (a : GL ι (Fv F u)) : ℤ := -Classical.choose (exists_norm_zpow (v := u) (GeneralLinearGroup.det a).ne_zero)
theorem norm_det_eq_qv_zpow_neg_dgl (a : GL ι (Fv F u)) : ‖a.val.det‖ = qv u ^ (-detValuation a) := by
  have := Classical.choose_spec (exists_norm_zpow (v := u) (GeneralLinearGroup.det a).ne_zero)
  rw [detValuation, neg_neg]; exact this
theorem detValuation_eq_of_norm_det₂ {a : GL ι (Fv F u)} {k : ℤ} (h : ‖a.val.det‖ = qv u ^ (-k)) : detValuation a = k :=
  neg_injective (zpow_right_injective₀ (residueCard_pos₃ u) (one_lt_residueCard₇ u).ne' ((norm_det_eq_qv_zpow_neg_dgl a).symm.trans h))
theorem detValuation_mul₂ (a b : GL ι (Fv F u)) : detValuation (a * b) = detValuation a + detValuation b :=
  detValuation_eq_of_norm_det₂ (by rw [Units.val_mul, det_mul, norm_mul, norm_det_eq_qv_zpow_neg_dgl, norm_det_eq_qv_zpow_neg_dgl, neg_add, zpow_add₀ (residueCard_pos₃ u).ne'])
theorem dgl_eq_zero_of_mem_integral {k : GL ι (Fv F u)} (hk : k ∈ IntegralGLSubgroup u ι) : detValuation k = 0 :=
  detValuation_eq_of_norm_det₂ (by rw [norm_det_integralGLSubgroup hk, neg_zero, zpow_zero])
theorem isLocallyConstant_dgl : IsLocallyConstant (detValuation : GL ι (Fv F u) → ℤ) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨(fun h => g⁻¹ * h) ⁻¹' (IntegralGLSubgroup u ι : Set _), integralGLSubgroup_open.preimage (continuous_const.mul continuous_id),
      by simp [one_mem], fun h hh => ?_⟩
  have := detValuation_mul₂ g (g⁻¹ * h)
  rw [mul_inv_cancel_left, dgl_eq_zero_of_mem_integral hh, add_zero] at this
  exact this
theorem dgl_tMu_eq_sum {m : ℕ} (μ : Fin m → ℤ) : detValuation (tμ m u μ) = ∑ i, μ i := detValuation_eq_of_norm_det₂ (by rw [norm_det_tμ])
end dgl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {w : Ov v}
variable (w) in
def dG (g : LocalOddUnitary n v) : ℤ := detValuation (toGL w g)
theorem dG_mul_eq_add (g h : LocalOddUnitary n v) : dG w (g * h) = dG w g + dG w h := by simp [dG, detValuation_mul₂]
theorem dG_one_eq_zero : dG w (1 : LocalOddUnitary n v) = 0 := by
  show detValuation (toGL w 1) = 0
  rw [map_one]; exact detValuation_eq_of_norm_det₂ (by simp)
theorem dG_inv_eq_neg (g : LocalOddUnitary n v) : dG w g⁻¹ = -dG w g := by
  have := dG_mul_eq_add (w := w) g⁻¹ g; rw [inv_mul_cancel, dG_one_eq_zero] at this; omega
theorem isLocallyConstant_dG : IsLocallyConstant (dG (n := n) w) := isLocallyConstant_dgl.comp_continuous toGL_cont
variable {ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1))}
theorem isLocallyConstant_rep_toGL (hs : Smooth ρ.π) (x : ρ.Y) : IsLocallyConstant fun g : LocalOddUnitary n v => ρ.π (toGL w g) x :=
  (WhittakerFunctionals.smooth_lc hs x).comp_continuous toGL_cont
theorem irr_of (hw : cP w.1 ≠ w.1) (hi : Irred ρ.π) : Irred (ρ.π.comp (toGL (n := n) w)) :=
  ⟨hi.1, fun W hW => hi.2 W fun a x hx => by
    have := hW ((tgE hw).symm a) x hx
    rwa [MonoidHom.comp_apply, ← splitPlaceEquiv_apply hw, ContinuousMulEquiv.apply_symm_apply] at this⟩
theorem uni_of (hw : cP w.1 ≠ w.1) (hρ : AutomorphicRepresentationsGL.SC ρ) : ∃ (ip : ρ.Y →ₗ⋆[ℂ] ρ.Y →ₗ[ℂ] ℂ) (χ : LocalOddUnitary n v → ℂ),
    Uni (dG w) (ρ.π.comp (toGL w)) ip χ ∧ ∀ a x j, HasCompactSupport (cf (dG w) (ρ.π.comp (toGL w)) (ip a) x j) := by
  obtain ⟨-, ⟨hs, hi⟩, hsc⟩ := hρ
  let D := glD w.1 (Fin (2 * n + 1))
  have hcu : D.Cusp ρ.π := AutomorphicRepresentationsGL.Red.cusp_fin hsc
  have hcp := D.cusp_cpt hs hcu
  haveI := hi.1
  obtain ⟨χ, hχ0, hU⟩ := D.exists_tw (D.cen_scalar hs hi)
  obtain ⟨ip, hip⟩ := D.exists_invariantInner_of_cuspidal (D.smooth_tw hχ0 hs) (irr_tw hi) (D.cpt_tw hχ0 hcp) hU
  have hadm := D.irr_adm hs hi
  have g0 : ∀ g : LocalOddUnitary n v, dG w g = 0 → toGL w g ∈ D.G0 := fun g hg =>
    gl_G0 (by rw [norm_det_eq_qv_zpow_neg_dgl]; simp [show detValuation (toGL w g) = 0 from hg])
  have csj : ∀ a x j, HasCompactSupport (cf (dG w) (ρ.π.comp (toGL w)) (ip a) x j) := fun a x j => by
    let gj : LocalOddUnitary n v := (tgE hw).symm (tμ _ w.1 (Pi.single 0 j))
    have hgj : dG w gj = j := by
      show detValuation (toGL w gj) = j
      rw [← splitPlaceEquiv_apply hw, ContinuousMulEquiv.apply_symm_apply, dgl_tMu_eq_sum]; simp
    obtain ⟨C, hC, hCm⟩ := D.coef_cpt hs hcp hχ0 hip a (ρ.π (toGL w gj⁻¹) x)
    refine HasCompactSupport.intro (hC.image (f := fun c => gj * (tgE hw).symm c⁻¹)
      (continuous_const.mul ((tgE hw).symm.continuous.comp continuous_inv))) fun g hg => by_contra fun h0 => hg ?_
    simp only [cf] at h0
    split_ifs at h0 with hd
    · let h := gj⁻¹ * g
      have hh : dG w h⁻¹ = 0 := by
        rw [dG_inv_eq_neg, dG_mul_eq_add, dG_inv_eq_neg, hgj, hd]; omega
      have hm : toGL w h⁻¹ ∈ C := hCm _ (g0 _ hh) (by
        rw [← Module.End.mul_apply, ← map_mul, ← map_mul, show h⁻¹ * gj⁻¹ = g⁻¹ by simp [h]]
        exact h0)
      refine ⟨toGL w h⁻¹, hm, ?_⟩
      show gj * (tgE hw).symm (toGL w h⁻¹)⁻¹ = g
      rw [← map_inv, inv_inv, ← splitPlaceEquiv_apply hw, ContinuousMulEquiv.symm_apply_apply, mul_inv_cancel_left]
    · exact absurd rfl h0
  refine ⟨ip, fun g => (χ (toGL w g) : ℂ), ⟨dG_mul_eq_add, isLocallyConstant_dG, isLocallyConstant_rep_toGL hs, hip.1, hip.2.1, fun g x y => hip.2.2 (toGL w g) x y,
    fun g hg => by simp [hχ0 _ (g0 g hg)], fun a b => csj a b 0, fun J hJ => ?_⟩, csj⟩
  obtain ⟨W, hW, hWm⟩ := hadm.2 (J.map (toGL w)) (by
    rw [Subgroup.coe_map]; exact (tgE hw).toHomeomorph.isOpenMap _ hJ)
  exact ⟨W, hW, fun ξ hξ => hWm ξ fun j hj => by
    obtain ⟨j', hj', rfl⟩ := Subgroup.mem_map.1 hj
    exact hξ j' hj'⟩
end UnitaryLift.S0
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.S0
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer LocalHarmonicAnalysis.Jac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {w : Ov v}
theorem localOddUnitary_isMulRightInvariant (hw : cP w.1 ≠ w.1) (μ : Measure (LocalOddUnitary n v)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  let φ := tgE (n := n) hw
  haveI := φ.isHaarMeasure_map μ
  haveI : (μ.map φ).IsMulRightInvariant := haar_right_GL _
  have e : μ = (μ.map φ).map φ.symm := by
    rw [Measure.map_map (map_continuous φ.symm).measurable (map_continuous φ).measurable]
    simp
  refine ⟨fun g => ?_⟩
  rw [e, Measure.map_map (measurable_mul_const g) (map_continuous φ.symm).measurable,
    show (· * g) ∘ φ.symm = φ.symm ∘ (· * φ g) by funext x; simp,
    ← Measure.map_map (map_continuous φ.symm).measurable (measurable_mul_const _), map_mul_right_eq_self]
theorem localOddUnitary_isInvInvariant (hw : cP w.1 ≠ w.1) (μ : Measure (LocalOddUnitary n v)) [μ.IsHaarMeasure] : μ.IsInvInvariant :=
  haveI := localOddUnitary_isMulRightInvariant hw μ; haar_inv_of_right μ
variable {ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1))}
theorem centre (hw : cP w.1 ≠ w.1) (hs : Smooth ρ.π) (hi : Irred ρ.π) :
    ∃ z : LocalOddUnitary n v, (∀ g, z * g = g * z) ∧ dG w z = ((2 * n + 1 : ℕ) : ℤ) ∧ ∃ c : ℂ, c ≠ 0 ∧
      (ρ.π.comp (toGL w)) z = c • 1 := by
  haveI := hi.1
  let t := tμ (2 * n + 1) w.1 fun _ => 1
  obtain ⟨c, hc⟩ := (glD w.1 (Fin (2 * n + 1))).cen_scalar hs hi (fun _ => 1) trivial (fun _ _ _ => rfl)
  have ht : (glD w.1 (Fin (2 * n + 1))).t (fun _ => 1) = t := by
    have : tG w.1 (fun _ : Fin (2 * n + 1) => (1 : ℤ)) = t := Units.ext (by rw [uniformizerTorus_val]; rfl)
    rw [← this]
    exact Function.leftInverse_invFun (f := (glD w.1 (Fin (2 * n + 1))).φ) (fun a b h => h) _
  rw [ht] at hc
  refine ⟨(tgE hw).symm t, fun g => (tgE hw).injective ?_, ?_, c, fun c0 => ?_, ?_⟩
  · rw [map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply]; exact (tμ_const_comm 1 _).symm
  · show detValuation (toGL w ((tgE hw).symm t)) = _
    rw [← splitPlaceEquiv_apply hw, ContinuousMulEquiv.apply_symm_apply, dgl_tMu_eq_sum]; simp
  · obtain ⟨x, hx⟩ := exists_ne (0 : ρ.Y)
    refine hx ?_
    have e : ρ.π t (ρ.π t⁻¹ x) = x := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [← e, hc, c0, zero_smul]; rfl
  · rw [MonoidHom.comp_apply, ← splitPlaceEquiv_apply hw, ContinuousMulEquiv.apply_symm_apply, hc]
theorem norm_det_cpow (a : GL (Fin (2 * n + 1)) (Fv E w.1)) (y : ℂ) :
    ((‖a.val.det‖ : ℝ) : ℂ) ^ y = ((qv w.1 : ℂ) ^ (-y)) ^ detValuation a := by
  have hq := residueCard_pos₃ w.1
  rw [norm_det_eq_qv_zpow_neg_dgl, Complex.cpow_def_of_ne_zero (by exact_mod_cast (zpow_pos hq _).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.exp_int_mul]
  congr 1
  rw [← Complex.ofReal_log (zpow_pos hq _).le, Real.log_zpow]
  push_cast; rw [← Complex.ofReal_log hq.le]; ring
theorem exists_y {s : ℂ} (hs : s ≠ 0) : ∃ y : ℂ, (qv w.1 : ℂ) ^ (-y) = s := by
  have hq := residueCard_pos₃ w.1
  have hl : (Real.log (qv w.1) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (one_lt_residueCard₇ w.1)).ne'
  refine ⟨-(Complex.log s) / (Real.log (qv w.1) : ℂ), ?_⟩
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.ofReal_log hq.le]
  rw [show (Real.log (qv w.1) : ℂ) * -(-Complex.log s / (Real.log (qv w.1) : ℂ)) = Complex.log s by field_simp]
  exact Complex.exp_log hs
end UnitaryLift.S0
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.S0
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {m : LocalOddUnitary n v → ℂ}
namespace W
theorem wF_left {x : LocalOddUnitary n v} (hx : x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) (g : LocalOddUnitary n v) :
    wF ψ m (x * g) = semilocalAddChar₂ ψ (whittakerArgument x) * wF ψ m g := by
  unfold wF
  rw [← integral_mul_right_eq_self (μ := normalizedHaar (OddUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ OddUnitaryIntegralPoints n v})
    (fun y : OddUnitaryBorelRadical n (SemilocalCompletion v) => m (y.1 * (x * g)) * (semilocalAddChar₂ ψ (whittakerArgument y.1))⁻¹) (⟨x, hx⟩⁻¹ : OddUnitaryBorelRadical n (SemilocalCompletion v)),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have e : ((y * (⟨x, hx⟩⁻¹ : OddUnitaryBorelRadical n (SemilocalCompletion v)) : OddUnitaryBorelRadical n (SemilocalCompletion v)) : LocalOddUnitary n v) = y.1 * x⁻¹ := rfl
  have a := semilocalAddChar_ne_zero (ψ := ψ) (whittakerArgument x)
  have b := semilocalAddChar_ne_zero (ψ := ψ) (whittakerArgument y.1)
  simp only [e, whittakerArg_mul₂ y.2 (inv_mem hx), whittakerArg_inv hx, semilocalAddChar_add₂, semilocalAddChar_neg, inv_mul_cancel_left, mul_assoc]
  field_simp
theorem wF_supp {g : LocalOddUnitary n v} (h : wF ψ m g ≠ 0) : ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), x⁻¹ * g ∈ tsupport m := by
  by_contra c
  push Not at c
  refine h ?_
  have z : ∀ y : OddUnitaryBorelRadical n (SemilocalCompletion v), m (y.1 * g) = 0 := fun y => by
    by_contra e
    exact c y.1⁻¹ (inv_mem y.2) (by rw [inv_inv]; exact subset_tsupport _ e)
  simp [wF, z]
theorem wF_smooth {J : Subgroup (LocalOddUnitary n v)} (hJ : IsOpen (J : Set (LocalOddUnitary n v))) (hm : ∀ g, ∀ k ∈ J, m (g * k) = m g) :
    FSmooth (wF ψ m) := smooth_of_eventually_rightTranslate_eq (by
  filter_upwards [hJ.mem_nhds (one_mem J)] with k hk
  funext g
  show wF ψ m (g * k) = wF ψ m g
  unfold wF
  refine integral_congr_ae (.of_forall fun x => ?_)
  show m (x.1 * (g * k)) * _ = m (x.1 * g) * _
  rw [← mul_assoc, hm _ k hk])
theorem oddUnitaryWhittakerIntegral_unfold (h : IsUnramifiedAdditiveDatum ψ) (hm : IsLocallyConstant m) (hs : HasCompactSupport m) {W : LocalOddUnitary n v → ℂ} (hW : Continuous W)
    (hN : ∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, W (x * g) = (semilocalAddChar₂ ψ (whittakerArgument x))⁻¹ * W g) :
    OddUnitaryWhittakerIntegral W (wF ψ m) = ∫ g, W g * m g ∂normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v) := by
  have i : Integrable (fun g => W g * m g) (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) :=
    (hW.mul hm.continuous).integrable_of_hasCompactSupport hs.mul_left
  rw [(unfold_int (N := OddUnitaryBorelRadical n (SemilocalCompletion v)) (isClosed_unitaryUnipotentRadical _) isOpen_oddIntegralSubgroup isCompact_oddIntegralSubgroup (unimod_G h _) _ i).2]
  unfold OddUnitaryWhittakerIntegral
  congr 1
  funext g
  unfold wF
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show W g * (m (x.1 * g) * _) = W (x.1 * g) * m (x.1 * g)
  rw [hN x.1 x.2 g]; ring
theorem whittakerProjection_reproducing (h : IsUnramifiedAdditiveDatum ψ) (hm : IsLocallyConstant m) (hs : HasCompactSupport m) {m0 : LocalOddUnitary n v → ℂ}
    (h0 : IsLocallyConstant m0) (hs0 : HasCompactSupport m0)
    (hr : ∀ g, ∫ y, m0 y * m (g * y) ∂haarAny (LocalOddUnitary n v) = m g) (g : LocalOddUnitary n v) :
    ∫ y, m0 y * wF ψ m (g * y) ∂haarAny (LocalOddUnitary n v) = wF ψ m g := by
  have : (haarAny (LocalOddUnitary n v)).IsHaarMeasure := haarAny_haar
  have cχ : Continuous fun x : OddUnitaryBorelRadical n (SemilocalCompletion v) => (semilocalAddChar₂ ψ (whittakerArgument x.1))⁻¹ :=
    ((continuous_semilocalAddChar h).comp (continuous_whittakerArg₂.comp continuous_subtype_val)).inv₀ fun _ => semilocalAddChar_ne_zero _
  let Φ : LocalOddUnitary n v → OddUnitaryBorelRadical n (SemilocalCompletion v) → ℂ := fun y x => m0 y * (m (x.1 * (g * y)) * (semilocalAddChar₂ ψ (whittakerArgument x.1))⁻¹)
  have cΦ : Continuous (Function.uncurry Φ) := (h0.continuous.comp continuous_fst).mul
    ((hm.continuous.comp (by fun_prop)).mul (cχ.comp continuous_snd))
  have sΦ : HasCompactSupport (Function.uncurry Φ) := by
    refine HasCompactSupport.intro (K := tsupport m0 ×ˢ
      {x : OddUnitaryBorelRadical n (SemilocalCompletion v) | x.1 ∈ tsupport m * (tsupport m0)⁻¹ * {g⁻¹}}) (IsCompact.prod hs0 ?_) ?_
    · exact (isClosed_unitaryUnipotentRadical _).isClosedEmbedding_subtypeVal.isCompact_preimage
        ((IsCompact.mul hs (IsCompact.inv hs0)).mul isCompact_singleton)
    · rintro ⟨y, x⟩ hyx
      by_contra e
      have a : m0 y ≠ 0 := left_ne_zero_of_mul e
      have b : m (x.1 * (g * y)) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul e)
      refine hyx ⟨subset_tsupport _ a, ?_⟩
      exact Set.mem_mul.2 ⟨_, Set.mem_mul.2 ⟨_, subset_tsupport _ b, y⁻¹, Set.inv_mem_inv.2 (subset_tsupport _ a), rfl⟩,
        g⁻¹, rfl, by group⟩
  have iΦ : Integrable (Function.uncurry Φ) ((haarAny (LocalOddUnitary n v)).prod (normalizedHaar (OddUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ OddUnitaryIntegralPoints n v})) :=
    cΦ.integrable_of_hasCompactSupport sΦ
  calc ∫ y, m0 y * wF ψ m (g * y) ∂haarAny (LocalOddUnitary n v)
      = ∫ y, ∫ x, Φ y x ∂normalizedHaar (OddUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ OddUnitaryIntegralPoints n v} ∂haarAny (LocalOddUnitary n v) := by
        simp only [wF, Φ, integral_const_mul]
    _ = ∫ x, ∫ y, Φ y x ∂haarAny (LocalOddUnitary n v) ∂normalizedHaar (OddUnitaryBorelRadical n (SemilocalCompletion v)) {x | x.1 ∈ OddUnitaryIntegralPoints n v} := integral_integral_swap iΦ
    _ = wF ψ m g := by
        unfold wF
        refine integral_congr_ae (.of_forall fun x => ?_)
        have e : (fun y => Φ y x) = fun y => (m0 y * m (x.1 * g * y)) * (semilocalAddChar₂ ψ (whittakerArgument x.1))⁻¹ := by
          funext y
          simp only [Φ, mul_assoc]
        show ∫ y, Φ y x ∂haarAny (LocalOddUnitary n v) = _
        rw [e, integral_mul_const, hr]
end W
theorem stWF : StWF := fun E _ _ _ n v ψ h m hm hs => ⟨fun x hx g => W.wF_left hx g, fun g e => W.wF_supp e,
  fun ⟨J, hJ, hk⟩ => W.wF_smooth hJ hk, fun W' hW hN => W.oddUnitaryWhittakerIntegral_unfold h hm hs hW hN,
  fun m0 h0 hs0 hr g => W.whittakerProjection_reproducing h hm hs h0 hs0 hr g⟩
end UnitaryLift.S0
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.S0
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer LocalHarmonicAnalysis.Jac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {w : Ov v}
  {ψ : Psi v} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)}
theorem smooth_rep_of_irrAdmFn (h : IrrAdmFn 𝒲) : Smooth h.1.rep := fun ξ => by
  have : {g | h.1.rep g ξ = ξ} = {g | rt g ξ.1 = ξ.1} := Set.ext fun g => by
    simp only [Set.mem_setOf_eq, Subtype.ext_iff, IsRightInvariantSpace.rep_val]
  rw [this]; exact h.2.2.1 _ ξ.2
theorem irred_rep_of_irrAdmFn (h : IrrAdmFn 𝒲) : Irred h.1.rep := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 h.2.1, fun A hA => ?_⟩
  have hR : IsRightInvariantSpace (A.map 𝒲.subtype) := fun g f hf => by
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hf
    exact ⟨_, hA g x hx, by simp⟩
  have hle : A.map 𝒲.subtype ≤ 𝒲 := by rintro f ⟨x, -, rfl⟩; exact x.2
  rcases h.2.2.2.1 (A.map 𝒲.subtype) hle hR with e | e
  · left; exact Submodule.map_injective_of_injective 𝒲.injective_subtype (by rw [e, Submodule.map_bot])
  · right; refine eq_top_iff.2 fun x _ => ?_
    have : x.1 ∈ A.map 𝒲.subtype := by rw [e]; exact x.2
    obtain ⟨y, hy, e'⟩ := Submodule.mem_map.1 this
    rwa [show y = x from Subtype.ext e'] at hy
theorem exists_rep_eq_smul_one_of_central (h : IrrAdmFn 𝒲) {z : LocalOddUnitary n v} (hz : ∀ g, z * g = g * z) : ∃ c : ℂ, h.1.rep z = c • 1 :=
  WhittakerFunctionals.schur_gen _ (smooth_rep_of_irrAdmFn h) (irred_rep_of_irrAdmFn h) _ fun g => by rw [← map_mul, ← map_mul, hz]
variable {ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1))}
theorem exists_twist_iso_whittakerModel (hw : cP w.1 ≠ w.1) (hi : Irred ρ.π) (h : IrrAdmFn 𝒲) {c : ℂ} (hc : c ≠ 0)
    (T : ρ.Y →ₗ[ℂ] 𝒲) (hT0 : T ≠ 0)
    (hT : ∀ g x, T (ρ.π (toGL w g) x) = c ^ (dG w g) • h.1.rep g (T x)) : ∃ y, IsIsomorphicViaPlace w 𝒲 (ρ.tw y) := by
  obtain ⟨y, hy⟩ := exists_y (w := w) (inv_ne_zero hc)
  have hI := irr_of (n := n) hw hi
  refine ⟨y, 𝒲.subtype ∘ₗ T, 𝒲.injective_subtype.comp ?_, ?_, fun g a => ?_⟩
  · rcases hI.2 (LinearMap.ker T) (fun g x hx => by
      rw [LinearMap.mem_ker] at hx ⊢; rw [MonoidHom.comp_apply, hT, hx, map_zero, smul_zero]) with e | e
    · exact LinearMap.ker_eq_bot.1 e
    · exact absurd (LinearMap.ker_eq_top.1 e) hT0
  · have hR : ∀ g, ∀ x ∈ LinearMap.range T, h.1.rep g x ∈ LinearMap.range T := fun g x hx => by
      obtain ⟨a, rfl⟩ := hx
      refine ⟨(c ^ (dG w g))⁻¹ • ρ.π (toGL w g) a, ?_⟩
      rw [map_smul, hT, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ hc), one_smul]
    rcases (irred_rep_of_irrAdmFn h).2 _ hR with e | e
    · exact absurd (LinearMap.range_eq_bot.1 e) hT0
    · refine le_antisymm (fun f ⟨a, ha⟩ => ha ▸ (T a).2) fun f hf => ?_
      obtain ⟨a, ha⟩ := LinearMap.range_eq_top.1 e ⟨f, hf⟩
      exact ⟨a, show (T a).1 = f by rw [ha]⟩
  · have key : ∀ a : ρ.Y, (T ((‖(toGL w g).val.det‖ : ℂ) ^ y • ρ.π (toGL w g) a)).1 = rt g (T a).1 := fun a => by
      rw [norm_det_cpow, hy, map_smul, hT, smul_smul, ← dG, _root_.inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ hc), one_smul,
        IsRightInvariantSpace.rep_val]
    exact key a
theorem exists_twist_iso_self_of_endomorphism (hw : cP w.1 ≠ w.1) (hi : Irred ρ.π) {t : ℂ} (ht : t ≠ 0) (T : ρ.Y →ₗ[ℂ] ρ.Y) (hT0 : T ≠ 0)
    (hT : ∀ g x, T (ρ.π (toGL w g) x) = t ^ (dG w g) • ρ.π (toGL w g) (T x)) :
    ∃ y, (qv w.1 : ℂ) ^ (-y) = t ∧ AutomorphicRepresentationsGL.IsIsomorphicRep (ρ.tw y) ρ := by
  obtain ⟨y, hy⟩ := exists_y (w := w) ht
  have hI := irr_of (n := n) hw hi
  have hinj : Function.Injective T := by
    rcases hI.2 (LinearMap.ker T) (fun g x hx => by
      rw [LinearMap.mem_ker] at hx ⊢; rw [MonoidHom.comp_apply, hT, hx, map_zero, smul_zero]) with e | e
    · exact LinearMap.ker_eq_bot.1 e
    · exact absurd (LinearMap.ker_eq_top.1 e) hT0
  have hsurj : Function.Surjective T := by
    rcases hI.2 (LinearMap.range T) (fun g x hx => by
      obtain ⟨a, rfl⟩ := hx
      refine ⟨(t ^ (dG w g))⁻¹ • ρ.π (toGL w g) a, ?_⟩
      rw [map_smul, hT, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ ht), one_smul]; rfl) with e | e
    · exact absurd (LinearMap.range_eq_bot.1 e) hT0
    · exact LinearMap.range_eq_top.1 e
  let L := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
  have hL : ∀ x, L x = T x := fun x => rfl
  refine ⟨y, hy, L.symm, fun g a => ?_⟩
  obtain ⟨g', rfl⟩ := (tgE (n := n) hw).surjective g
  rw [splitPlaceEquiv_apply]
  have key : ∀ a : ρ.Y, L.symm ((‖(toGL w g').val.det‖ : ℂ) ^ y • ρ.π (toGL w g') a) = ρ.π (toGL w g') (L.symm a) :=
    fun a => by
      apply L.injective
      rw [L.apply_symm_apply, hL, hT, ← hL, L.apply_symm_apply, norm_det_cpow, hy, ← dG]
  exact key a
end UnitaryLift.S0
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.S0
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer LocalHarmonicAnalysis.Jac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {w : Ov v} {ψ : Psi v}
  {ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1))}
theorem exists_whittakerFunctional_supercuspidal (hok : IsUnramifiedAdditiveDatum ψ) (hw : cP w.1 ≠ w.1) (hρ : AutomorphicRepresentationsGL.SC ρ) :
    ∃ Λ : ρ.Y →ₗ[ℂ] ℂ, Λ ≠ 0 ∧ ∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ y, Λ (ρ.π (toGL w x) y) = (semilocalAddChar₂ ψ (whittakerArgument x))⁻¹ * Λ y := by
  have hc : Continuous ((ψ w)⁻¹ : AddChar (Fv E w.1) Circle) := by
    show Continuous fun x => ((ψ w)⁻¹ x)
    simp only [AddChar.inv_apply]; exact (hok.cont w).comp continuous_neg
  obtain ⟨W, ⟨Λ0, hΛ0, y0, rfl⟩, hW0⟩ := LocalHarmonicAnalysis.Ja.sc_gen hc (inv_ne_one.2 (hok.ne w)) hρ
  obtain ⟨g0, hg0⟩ : ∃ g, Λ0 (ρ.π g y0) ≠ 0 := by
    by_contra! H; exact hW0 (funext H)
  let D := dg (SplitTorusWhittaker.dS n (Fv E w.1))
  refine ⟨Λ0 ∘ₗ ρ.π D⁻¹, fun e => hg0 ?_, fun x hx y => ?_⟩
  · have := congrArg (fun L : ρ.Y →ₗ[ℂ] ℂ => L (ρ.π D (ρ.π g0 y0))) e
    simpa [← Module.End.mul_apply, ← map_mul] using this
  · set u := toGL w x
    have hu : UniT u := (unitriangular_toGL_iff_mem_borelRadical w).2 hx
    let t' : Fin (2 * n + 1) → (Fv E w.1)ˣ := fun i => (SplitTorusWhittaker.dS n (Fv E w.1) i)⁻¹
    have e1 : D⁻¹ = dg t' := Units.ext rfl
    have e2 : D = (dg t')⁻¹ := by rw [← e1, inv_inv]
    have hu' : UniT (D⁻¹ * u * D) := by rw [e1, e2]; exact hu.conj_diagonalGL t'
    have hs : Split v := (split_iff w).2 hw
    have e3 : supA (D⁻¹ * u * D).val = firstSuperdiagSum u.val - lastSuperdiagSum u.val := by
      rw [← SplitTorusWhittaker.sup_conj (D⁻¹ * u * D), show D * (D⁻¹ * u * D) * D⁻¹ = u by group]
    simp only [LinearMap.comp_apply]
    rw [show ρ.π D⁻¹ (ρ.π u y) = ρ.π (D⁻¹ * u * D) (ρ.π D⁻¹ y) by
      simp only [← Module.End.mul_apply, ← map_mul]; group, hΛ0 _ hu', e3, semilocalChar_whittakerArg_of_split hok hs w hx,
      AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv]
theorem wG_wtQ_apply (j : ℕ) (hj : j ≤ n) (a : OddUnitaryIndex n) : wG (maximalParabolicWeight n j) a =
    if (ixE n a : ℕ) < j then 1 else if 2 * n - j < (ixE n a : ℕ) then -1 else 0 := by
  rcases a with (i | i) | u
  · have := i.2; simp only [wG, maximalParabolicWeight, Sum.elim_inl, ixE, Equiv.coe_fn_mk]; split_ifs <;> omega
  · have := i.2; simp only [wG, maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr, ixE, Equiv.coe_fn_mk]; split_ifs <;> omega
  · simp only [wG, Sum.elim_inr, ixE, Equiv.coe_fn_mk, Pi.zero_apply]; split_ifs <;> omega
theorem unitriangular_toGL_of_mem_parabolicRadical {j : ℕ} (hj : j ≤ n) {u : LocalOddUnitary n v} (hu : u ∈ UQ n j (SemilocalCompletion v)) : UniT (toGL w u) := by
  have h := (toGL_rad w (wG_wtQ_sw_eq_neg j)).2 hu
  intro p q hqp
  refine h p q ?_
  simp only [Function.comp, wG_wtQ_apply j hj, Equiv.apply_symm_apply]
  have : (q : ℕ) ≤ p := hqp
  split_ifs <;> omega
theorem dG_eq_zero_of_mem_UQ {j : ℕ} (hj : j ≤ n) {u : LocalOddUnitary n v} (hu : u ∈ UQ n j (SemilocalCompletion v)) : dG w u = 0 :=
  detValuation_eq_of_norm_det₂ (by rw [(unitriangular_toGL_of_mem_parabolicRadical hj hu).det]; simp)
theorem mem_span_parabolicRadical_sub_self (hw : cP w.1 ≠ w.1) (hρ : AutomorphicRepresentationsGL.SC ρ) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (y : ρ.Y) :
    y ∈ Submodule.span ℂ {x | ∃ u ∈ UQ n j (SemilocalCompletion v), ∃ y', x = ρ.π (toGL w u) y' - y'} := by
  let c : Fin (2 * n + 1) := ⟨j - 1, by omega⟩
  have hc := hρ.2.2 c ⟨⟨j, by omega⟩, by show j - 1 < j; omega⟩ y
  refine Submodule.span_mono ?_ hc
  rintro x ⟨u, hu, y', rfl⟩
  refine ⟨(tgE (n := n) hw).symm u, (toGL_rad w (wG_wtQ_sw_eq_neg j)).1 ?_, y', by rw [← splitPlaceEquiv_apply hw, ContinuousMulEquiv.apply_symm_apply]⟩
  rw [← splitPlaceEquiv_apply hw, ContinuousMulEquiv.apply_symm_apply]
  intro p q hpq
  refine mem_unipotentRadicalGL.1 hu p q ?_
  simp only [Function.comp, wG_wtQ_apply j hjn, Equiv.apply_symm_apply] at hpq
  have h1 : (c : ℕ) = j - 1 := rfl
  simp only [Fin.le_def, h1]
  split_ifs at hpq ⊢ <;> omega
end UnitaryLift.S0
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.S0
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer LocalHarmonicAnalysis.Jac
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V] {d : G → ℤ} {ρ : Representation ℂ G V}
  {ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {χ : G → ℂ}
theorem exists_isOpen_cf_mul_right_invariant (U : Uni d ρ ip χ) (u : V) : ∃ J : Subgroup G, IsOpen (J : Set G) ∧
    ∀ x j g, ∀ k ∈ J, cf d ρ (ip u) x j (g * k) = cf d ρ (ip u) x j g := by
  let J : Subgroup G :=
    { carrier := {k | d k = 0 ∧ ρ k u = u}
      one_mem' := ⟨U.d1, by simp⟩
      mul_mem' := fun {x y} hx hy => ⟨by rw [U.hom, hx.1, hy.1]; rfl, by rw [map_mul, Module.End.mul_apply, hy.2, hx.2]⟩
      inv_mem' := fun {x} hx => ⟨by rw [U.dinv, hx.1]; rfl, by
        conv_lhs => rw [← hx.2]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]⟩ }
  refine ⟨J, (U.dlc.isOpen_fiber 0).inter ((U.sm u).isOpen_fiber u), fun x j g k hk => ?_⟩
  have hk' : d k = 0 ∧ ρ k u = u := hk
  simp only [cf, U.hom, hk'.1, add_zero, _root_.mul_inv_rev, map_mul, Module.End.mul_apply]
  split_ifs
  · rw [← U.inner_rep_left_eq_inv_of_degree_zero hk'.1 u, hk'.2]
  · rfl
end abs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem oddUnitaryWhittakerIntegral_zero (W : LocalOddUnitary n v → ℂ) : OddUnitaryWhittakerIntegral W 0 = 0 := by simp [OddUnitaryWhittakerIntegral, doubleCosetIntegral]
theorem cpow_ne {w : Ov v} (y : ℂ) : (qv w.1 : ℂ) ^ (-y) ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (residueCard_pos₃ w.1).ne')]; exact Complex.exp_ne_zero _
end UnitaryLift.S0
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.S0
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer LocalHarmonicAnalysis.Jac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem core (hok : IsUnramifiedAdditiveDatum ψ) (w : Ov v) (ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1))) (k : ℤ) (hw : cP w.1 ≠ w.1)
    (hρ : AutomorphicRepresentationsGL.SC ρ) (hk : ∀ y : ℂ, AutomorphicRepresentationsGL.IsIsomorphicRep (ρ.tw y) ρ → (qv w.1 : ℂ) ^ (-(k * y)) = 1) :
    ∃ wA wB : LocalOddUnitary n v → ℂ, wA ≠ 0 ∧
    (∀ f ∈ ({wA, wB} : Set _), FSmooth f ∧ (∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, f (x * g) = semilocalAddChar₂ ψ (whittakerArgument x) * f g) ∧
      (∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), x⁻¹ * g ∈ C) ∧
      ∃ m0 : LocalOddUnitary n v → ℂ, IsLocallyConstant m0 ∧ HasCompactSupport m0 ∧
        (∀ g, ∫ x, m0 x * f (g * x) ∂haarAny (LocalOddUnitary n v) = f g) ∧ ∀ j, 1 ≤ j → j ≤ n →
          ∀ ν : Measure (UQ n j (SemilocalCompletion v)), ν.IsHaarMeasure → ∀ x y, ∫ u, m0 (x * u.1 * y) ∂ν = 0) ∧
    ∀ 𝒲, IsUnitaryWhittakerModel ψ 𝒲 → ∀ W ∈ 𝒲, (∀ y, IsIsomorphicViaPlace w 𝒲 (ρ.tw y) → OddUnitaryWhittakerIntegral W wB = (qv w.1 : ℂ) ^ (-(k * y)) * OddUnitaryWhittakerIntegral W wA) ∧
      ((∀ y, ¬ IsIsomorphicViaPlace w 𝒲 (ρ.tw y)) → OddUnitaryWhittakerIntegral W wA = 0 ∧ OddUnitaryWhittakerIntegral W wB = 0) := by
  have hs : Smooth ρ.π := hρ.2.1.1
  have hi : Irred ρ.π := hρ.2.1.2
  haveI := hi.1
  let ρ' : Representation ℂ (LocalOddUnitary n v) ρ.Y := ρ.π.comp (toGL w)
  obtain ⟨ip, χ, U, csj⟩ := uni_of (n := n) hw hρ
  haveI : (haarAny (LocalOddUnitary n v)).IsInvInvariant := localOddUnitary_isInvInvariant hw _
  obtain ⟨a, ha⟩ := exists_ne (0 : ρ.Y)
  obtain ⟨c, hc, u, hu0, hu⟩ := exists_u (μ := haarAny (LocalOddUnitary n v)) U ha
  have H : Hyp (dG w) ρ' (ip u) := U.hyp u (csj u)
  obtain ⟨z, hzc, hdz, cρ, hcρ, hρz⟩ := centre (n := n) hw hs hi
  have hP : 0 < 2 * n + 1 := by omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2 * n + 1) := ⟨_, Complex.isPrimitiveRoot_exp _ (by omega)⟩
  have hζ0 := hζ.ne_zero hP.ne'
  have hb1 : (1 : ℂ) ^ (2 * n + 1) = cρ / cρ := by rw [one_pow, div_self hcρ]
  have hFρ : ∀ v' : ρ.Y, ∀ j, ScaledFourierCoefficient (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) H (U.sm v') 1 (j + (2 * n + 1 : ℕ)) =
      ScaledFourierCoefficient (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) H (U.sm v') 1 j := fun v' j =>
    scaledFourierCoefficient_add_period H (U.sm v') hdz hcρ hρz hρz one_ne_zero hb1 j
  have hI := irr_of (n := n) hw hi
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_whittakerFunctional_supercuspidal (n := n) hok hw hρ
  have hpos : Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' u 0 u ≠ 0 := fun e =>
    U.pos_int (μ := normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) hu0 (by rw [← Φ_spec H (U.sm u), e, map_zero])
  have h0 : ScaledFourierCoefficient (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) H (U.sm u) 1 0 ≠ 0 := fun e => hpos (by
    have := congrArg (· u) e
    simpa [scaledFourierCoefficient_apply] using this)
  obtain ⟨l, -, hl⟩ := dft_ne hP hζ (hFρ u) h0
  have ht0 : ζ ^ l ≠ 0 := pow_ne_zero _ hζ0
  have htP : (ζ ^ l) ^ (2 * n + 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  set T := twS (2 * n + 1) (ScaledFourierCoefficient (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) H (U.sm u) 1) (ζ ^ l) with hTdef
  have hTw := Ψ_tw H (U.sm u) (hFρ u) ht0 htP one_ne_zero
  have hsurj : Function.Surjective T := by
    rcases hI.2 (LinearMap.range T) (fun g y hy => by
      obtain ⟨b, rfl⟩ := hy
      refine ⟨((ζ ^ l / 1) ^ (dG w g))⁻¹ • ρ' g b, ?_⟩
      rw [map_smul, hTw, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ (by simpa using ht0)), one_smul]) with e | e
    · exact absurd (LinearMap.range_eq_bot.1 e) hl
    · exact LinearMap.range_eq_top.1 e
  obtain ⟨y1, hy1⟩ : ∃ y, Λ y ≠ 0 := by by_contra! H'; exact hΛ0 (LinearMap.ext H')
  obtain ⟨x, rfl⟩ := hsurj y1
  obtain ⟨j0, hj0⟩ := core_c H (U.sm u) Λ (ζ ^ l) x hy1
  let m : ℤ → LocalOddUnitary n v → ℂ := fun j => cf (dG w) ρ' (ip u) x j
  have hWF := fun j => stWF E n v ψ hok (m j) (U.lc _ x j) (csj u x j)
  obtain ⟨J, hJ, hJm⟩ := exists_isOpen_cf_mul_right_invariant U u
  let Wf : LocalOddUnitary n v → ℂ := fun g => Λ (ρ' g u)
  have hWfc : Continuous Wf := ((U.sm u).comp Λ).continuous
  have hWfw : ∀ y ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, Wf (y * g) = (semilocalAddChar₂ ψ (whittakerArgument y))⁻¹ * Wf g := fun y hy g => by
    simp only [Wf, map_mul, Module.End.mul_apply]; exact hΛ y hy _
  have hA : wF ψ (m j0) ≠ 0 := fun e => hj0 (by
    have h1 := (hWF j0).2.2.2.1 Wf hWfc hWfw
    rw [e, oddUnitaryWhittakerIntegral_zero] at h1
    rw [Φ_spec H (U.sm u)]
    exact Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => mul_comm _ _)) h1.symm)
  refine ⟨wF ψ (m j0), wF ψ (m (j0 + k)), hA, fun f hf => ?_, fun 𝒲 hW W hWm => ?_⟩
  · have prop : ∀ j, FSmooth (wF ψ (m j)) ∧ (∀ y ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, wF ψ (m j) (y * g) = semilocalAddChar₂ ψ (whittakerArgument y) * wF ψ (m j) g) ∧
        (∃ C, IsCompact C ∧ ∀ g, wF ψ (m j) g ≠ 0 → ∃ y ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), y⁻¹ * g ∈ C) ∧
        ∃ m0 : LocalOddUnitary n v → ℂ, IsLocallyConstant m0 ∧ HasCompactSupport m0 ∧
          (∀ g, ∫ y, m0 y * wF ψ (m j) (g * y) ∂haarAny (LocalOddUnitary n v) = wF ψ (m j) g) ∧ ∀ j', 1 ≤ j' → j' ≤ n →
            ∀ ν : Measure (UQ n j' (SemilocalCompletion v)), ν.IsHaarMeasure → ∀ x y, ∫ u, m0 (x * u.1 * y) ∂ν = 0 := fun j =>
      ⟨(hWF j).2.2.1 ⟨J, hJ, fun g k hk => hJm x j g k hk⟩, (hWF j).1, ⟨_, csj u x j, (hWF j).2.1⟩,
        m0 (dG w) ρ' ip c a, m0_lc U c a, m0_cs U c a,
        (hWF j).2.2.2.2 _ (m0_lc U c a) (m0_cs U c a) (matrix_coefficient_reproducing U hc hu x j),
        fun j' hj1 hjn ν hν x' y' => by
          haveI := hν
          exact m0_cusp U (isClosed_unitaryUnipotentRadical _) (fun q hq => dG_eq_zero_of_mem_UQ hjn hq) ν c a (mem_span_parabolicRadical_sub_self hw hρ hj1 hjn) x' y'⟩
    rcases hf with rfl | hf
    · exact prop j0
    · rw [Set.mem_singleton_iff] at hf; subst hf; exact prop (j0 + k)
  · have hWc : Continuous W := (hW.1.2.2.1 W hWm).isLocallyConstant.continuous
    have hZG : ∀ j, OddUnitaryWhittakerIntegral W (wF ψ (m j)) = ∫ g, W g * m j g ∂normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v) :=
      fun j => (hWF j).2.2.2.1 W hWc (hW.2.1 W hWm)
    refine ⟨fun y ⟨T', Ti, Tr, Te⟩ => ?_, fun hno => ?_⟩
    · obtain ⟨a', rfl⟩ : W ∈ LinearMap.range T' := Tr ▸ hWm
      let L : ρ.Y →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ T'
      have key : ∀ j, ∫ g, T' a' g * m j g ∂normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v) =
          ((qv w.1 : ℂ) ^ (-y)) ^ j * L (Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' a' j x) := fun j => by
        rw [Φ_spec H (U.sm a'), ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        dsimp only
        have e1 : T' a' g = ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ y * L (ρ' g a') := by
          have h1 := congrFun (Te g a') 1
          simp only [rt, one_mul] at h1
          have e2 : T' ((ρ.tw y).π (toGL w g) a') = ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ y • T' (ρ.π (toGL w g) a') :=
            T'.map_smul _ _
          rw [← h1, e2]; rfl
        rw [e1, norm_det_cpow]
        simp only [m, cf]
        split_ifs with hg
        · rw [show detValuation (toGL w g) = j from hg]; ring
        · simp
      have Hk : ∀ t : ℂ, t ≠ 0 → t ^ (2 * n + 1) = 1 → t ^ k ≠ 1 → ∀ T'' : ρ.Y →ₗ[ℂ] ρ.Y,
          (∀ h x, T'' (ρ' h x) = (t / 1) ^ (dG w h) • ρ' h (T'' x)) → T'' = 0 := fun t ht _ htk T'' hT'' => by
        by_contra hT0
        obtain ⟨y', hy', hr⟩ := exists_twist_iso_self_of_endomorphism (n := n) hw hi ht T'' hT0 (fun g x => by
          have := hT'' g x; rw [div_one] at this; exact this)
        have := hk y' hr
        rw [show -((k : ℂ) * y') = (k : ℂ) * (-y') by ring, Complex.cpow_int_mul, hy'] at this
        exact htk this
      have hper := core_a H (U.sm a') hP hζ (hFρ a') one_ne_zero k Hk j0
      have hper' : Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' a' (j0 + k) x =
          Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' a' j0 x := by
        have := congrArg (· x) hper
        change (1 : ℂ) ^ (-(j0 + k)) • Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' a' (j0 + k) x =
          (1 : ℂ) ^ (-j0) • Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' a' j0 x at this
        rwa [_root_.one_zpow, _root_.one_zpow, one_smul, one_smul] at this
      rw [hZG, hZG, key, key, hper', show -((k : ℂ) * y) = (k : ℂ) * (-y) by ring, Complex.cpow_int_mul,
        zpow_add₀ (cpow_ne y)]
      ring
    · obtain ⟨cσ, hσz⟩ := exists_rep_eq_smul_one_of_central hW.1 hzc
      have h𝒲 := Submodule.nontrivial_iff_ne_bot.2 hW.1.2.1
      have hcσ : cσ ≠ 0 := fun c0 => by
        obtain ⟨ξ, hξ⟩ := exists_ne (0 : 𝒲)
        refine hξ ?_
        have e : hW.1.1.rep z (hW.1.1.rep z⁻¹ ξ) = ξ := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        rw [← e, hσz, c0, zero_smul]; rfl
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (cσ / cρ) hP
      have hb0 : b ≠ 0 := fun e => div_ne_zero hcσ hcρ (by rw [← hb, e, zero_pow hP.ne'])
      have hσsm : ∀ ξ : 𝒲, IsLocallyConstant fun g => hW.1.1.rep g ξ := WhittakerFunctionals.smooth_lc (smooth_rep_of_irrAdmFn hW.1)
      have vanish : ∀ j, ∫ g, W g * m j g ∂normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v) = 0 := fun j => by
        by_contra hne
        let L' : 𝒲 →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ 𝒲.subtype
        have h0 : Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) hW.1.1.rep ⟨W, hWm⟩ j x ≠ 0 := fun e => hne (by
          have := Φ_spec (μ := normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) H (hσsm ⟨W, hWm⟩) j x L'
          rw [e, map_zero] at this
          rw [this]
          refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          simp [L', IsRightInvariantSpace.rep_val, rt, mul_comm, m])
        obtain ⟨c', hc', T'', hT0, hT⟩ := core_b H (hσsm ⟨W, hWm⟩) hP hζ
          (scaledFourierCoefficient_add_period H (hσsm ⟨W, hWm⟩) hdz hcρ hρz hσz hb0 hb) hb0 h0
        obtain ⟨y, hy⟩ := exists_twist_iso_whittakerModel (n := n) hw hi hW.1 hc' T'' hT0 hT
        exact hno y hy
      exact ⟨by rw [hZG, vanish], by rw [hZG, vanish]⟩
end UnitaryLift.S0
namespace UnitaryLift
theorem auxiliaryPlaceVariantAll_of_iwasawa : QuotientIntegralFormula → IwasawaPropertiesAll → AuxiliaryPlaceVariantAll := fun _ _ _ _ _ _ _ _ ψ _ hok w ρ k hw hρ hk =>
  S0.core (ψ := ψ) hok w ρ k hw hρ hk
end UnitaryLift
end
end
