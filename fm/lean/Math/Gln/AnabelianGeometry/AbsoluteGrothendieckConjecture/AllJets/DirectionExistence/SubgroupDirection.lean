import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.AbelianisationKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Polynomial.Restriction

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DirectionExistence
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps pv adjointDualOperator IsInnerNilpotentPart O3)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {V : Subgroup F}

def continuousHomSubmodule₃ (p : ℕ) [Fact p.Prime] (V : Subgroup F) : Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := HomsKillingCusps p V
  zero_mem' := ⟨⟨continuous_const, fun _ _ => (add_zero _).symm⟩, fun _ _ => rfl⟩
  add_mem' {f g} hf hg := ⟨⟨hf.1.1.add hg.1.1, fun u v => by
    simp only [Pi.add_apply, hf.1.2 u v, hg.1.2 u v]; ring⟩, fun r hr => by
      simp only [Pi.add_apply, hf.2 r hr, hg.2 r hr, add_zero]⟩
  smul_mem' a f hf := ⟨⟨hf.1.1.const_smul a, fun u v => by
    simp only [Pi.smul_apply, hf.1.2 u v, smul_add]⟩, fun r hr => by
      simp only [Pi.smul_apply, hf.2 r hr, smul_zero]⟩

theorem bdeg_single_one {R : ℕ} (w : Fin R → ℕ) (i : Fin R) :
    exponentBidegree w (Finsupp.single i 1) = if w i = 0 then (1, 0) else (0, 1) := by
  unfold exponentBidegree
  rw [Finset.sum_eq_single i (fun j _ h => by simp [Finsupp.single_apply, h.symm]) (by simp),
    Finset.sum_eq_single i (fun j _ h => by simp [Finsupp.single_apply, h.symm]) (by simp)]
  split_ifs <;> simp

theorem frame_mem_hw {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ} (h : Frame p ρ V H x w)
    (i : Fin R) : x i ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V (w i : ℤ) := ⟨⟨H, h.1, h.2.1, (h.2.2.2.1 i).2⟩, h.2.2.2.2.1.1 i⟩

theorem mem_monomials_one_zero_iff {φ : V → ℂ_[p]} : φ ∈ Mon p ρ V (1, 0) ↔ φ ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V 0 := by
  constructor
  · rintro ⟨l0, l1, h0, h1, m0, -, rfl⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h0
    obtain rfl := List.length_eq_zero_iff.1 h1
    simpa using m0 a (by simp)
  · exact fun h => ⟨[φ], [], rfl, rfl, by simpa using h, by simp, by simp⟩

theorem mem_monomials_zero_one_iff {φ : V → ℂ_[p]} : φ ∈ Mon p ρ V (0, 1) ↔ φ ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V 1 := by
  constructor
  · rintro ⟨l0, l1, h0, h1, -, m1, rfl⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
    obtain rfl := List.length_eq_zero_iff.1 h0
    simpa using m1 a (by simp)
  · exact fun h => ⟨[], [φ], rfl, rfl, by simp, by simpa using h, by simp⟩

theorem mem_monomials_zero_zero_iff {φ : V → ℂ_[p]} : φ ∈ Mon p ρ V (0, 0) ↔ φ = 1 := by
  constructor
  · rintro ⟨l0, l1, h0, h1, -, -, rfl⟩
    obtain rfl := List.length_eq_zero_iff.1 h1
    obtain rfl := List.length_eq_zero_iff.1 h0
    simp
  · rintro rfl
    exact ⟨[], [], rfl, rfl, by simp, by simp, by simp⟩

theorem apply_eq_apply_one_of_degree_lt_one {b : ℕ} {h : V → ℂ_[p]} (hh : h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow 1 b)) (v : V) : h v = h 1 := by
  induction hh using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨⟨d1, d2⟩, hd, hm⟩ := hm
    have h1 : d1 + d2 < 1 := hd.1
    obtain ⟨rfl, rfl⟩ : d1 = 0 ∧ d2 = 0 := by omega
    rw [mem_monomials_zero_zero_iff.1 hm]; rfl
  | zero => rfl
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]
  | smul a x _ hx => simp only [Pi.smul_apply, hx]

theorem sub_apply_one_mem_continuousHomSubmodule {b : ℕ} {h : V → ℂ_[p]} (hh : h ∈ BidegreeSpan p ρ V (TotalAndWeightOneDegreeBelow 2 b)) : (fun v => h v - h 1) ∈ continuousHomSubmodule₃ p V := by
  have key : ∀ φ ∈ HomsKillingCusps p V, (fun v => φ v - φ 1) ∈ continuousHomSubmodule₃ p V := fun φ hφ => by
    simp only [padicHom_map_one₂ p hφ, sub_zero]; exact hφ
  induction hh using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨⟨d1, d2⟩, hd, hm⟩ := hm
    have h1 : d1 + d2 < 2 := hd.1
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (d1 = 0 ∧ d2 = 0) ∨ (d1 = 1 ∧ d2 = 0) ∨ (d1 = 0 ∧ d2 = 1) := by omega
    · rw [mem_monomials_zero_zero_iff.1 hm]
      simp only [Pi.one_apply, sub_self]
      exact (continuousHomSubmodule₃ p V).zero_mem
    · exact key m (mem_hm_of_mem_hw p ρ (mem_monomials_one_zero_iff.1 hm))
    · exact key m (mem_hm_of_mem_hw p ρ (mem_monomials_zero_one_iff.1 hm))
  | zero => simp only [Pi.zero_apply, sub_self]; exact (continuousHomSubmodule₃ p V).zero_mem
  | add x y _ _ hx hy =>
    convert (continuousHomSubmodule₃ p V).add_mem hx hy using 1
    funext v; simp only [Pi.add_apply]; ring
  | smul a x _ hx =>
    convert (continuousHomSubmodule₃ p V).smul_mem a hx using 1
    funext v; simp only [Pi.smul_apply, smul_sub]

theorem restrict_mem_homs_of_quotientBidegreeFunctionals {b : ℕ} {g : F → ℂ_[p]} (hg : g ∈ QuotientBidegreeFunctionals p ρ V (TotalAndWeightOneDegreeBelow 1 b)) : (fun v : V => g v) ∈ HomsKillingCusps p V := by
  refine ⟨⟨hg.1.1.comp continuous_subtype_val, fun u v => ?_⟩, fun r hr => ?_⟩
  · have := apply_eq_apply_one_of_degree_lt_one (hg.1.2.2 v) u
    simp only [dy, OneMemClass.coe_one, one_mul, hg.1.2.1] at this
    push_cast
    linear_combination this
  · have := hg.2 1 r hr
    rw [one_mul, hg.1.2.1] at this
    exact this

theorem coeffForm_single_affine_eq_coeff {R : ℕ} {x : Fin R → V → ℂ_[p]} {κ : (Fin R →₀ ℕ) → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (hκ : ∀ (s : Fin R →₀ ℕ) (Φ : MvPolynomial (Fin R) ℂ_[p]) (m : F → ℂ_[p]),
      (∀ v : V, m v = MvPolynomial.eval (fun i => x i v) Φ) → κ s m = MvPolynomial.coeff s Φ)
    (a : ℂ_[p]) (c : Fin R → ℂ_[p]) (m : F → ℂ_[p]) (hm : ∀ v : V, m v = a + ∑ i, c i * x i v) (i : Fin R) :
    κ (Finsupp.single i 1) m = c i := by
  rw [hκ _ (MvPolynomial.C a + ∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) m (fun v => by simp [hm v])]
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_C, MvPolynomial.coeff_X', Finsupp.single_left_inj,
    (Finsupp.single_ne_zero.2 one_ne_zero).symm]

theorem exists_hom_eq_sum_frame {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ} (h : Frame p ρ V H x w)
    {φ : V → ℂ_[p]} (hφ : φ ∈ HomsKillingCusps p V) : ∃ c : Fin R → ℂ_[p], ∀ v, φ v = ∑ i, c i * x i v := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h.2.2.2.2.1.2 φ hφ.1 hφ.2)
  exact ⟨c, fun v => by rw [← hc]; simp⟩

theorem exists_direction_supportedInBidegrees_one_zero {T : Module.End ℂ_[p] (F → ℂ_[p])} (h : TlA p ρ T V) (lV : V →₀ ℂ_[p])
    (h1 : ∀ κ ∈ FirstOrderJetsCompleteCurves.WeightHomsKillingCusps p ρ V 1, pv p lV κ = 0) : ∃ l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], SupportedInBidegrees p ρ V {(1, 0)} l ∧
      ∀ φ ∈ HomsKillingCusps p V, ∀ m : F → ℂ_[p], (∀ v : V, m v = φ v) → l m = pv p lV φ := by
  obtain ⟨H, R, x, w, hF, κ, hκ, hc⟩ := h.coef
  refine ⟨∑ i, pv p lV (x i) • κ (Finsupp.single i 1), ⟨fun m hm => ?_, fun d hd m hm => ?_⟩, fun φ hφ m hm => ?_⟩
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.smul_apply, (hκ _).1 m hm, smul_zero]
  · rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.smul_apply]
    by_cases e : w i = 0
    · rw [(hκ _).2 d (by rw [bdeg_single_one, if_pos e]; exact hd) m hm, smul_zero]
    · have e1 : w i = 1 := by have := (hF.2.2.2.1 i).1; omega
      rw [h1 (x i) (by simpa [e1] using frame_mem_hw hF i), zero_smul]
  · obtain ⟨c, hφc⟩ := exists_hom_eq_sum_frame hF hφ
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      coeffForm_single_affine_eq_coeff hc 0 c m (fun v => by rw [zero_add, hm, hφc])]
    simp only [pv, Finsupp.sum, hφc, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end
end AbsoluteGrothendieck.DepthThreeToAllJets.DirectionExistence
