import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.LevelVanishing.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Transfer.RestrictionIndices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.HomomorphismWeights
import Mathlib.LinearAlgebra.Vandermonde

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LevelVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M st_M_le)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}

theorem exists_vandermonde_coeffs_linear_term (K : Type) [Field K] [CharZero K] (j : ℕ) :
    ∃ a : Fin j → K, ∀ e : ℕ, e < j → ∑ i : Fin j, a i * ((i : ℕ) : K) ^ e = if e = 1 then 1 else 0 := by
  obtain ⟨a, ha⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
    (Matrix.det_vandermonde_ne_zero_iff.2 (show Function.Injective fun i : Fin j => ((i : ℕ) : K) from
      fun _ _ h => Fin.ext (Nat.cast_injective h))).isUnit) fun e : Fin j => if (e : ℕ) = 1 then 1 else 0
  exact ⟨a, fun e he => congrFun ha ⟨e, he⟩⟩

theorem list_prod_homs_apply_pow (L : List (V → ℂ_[p])) (hL : ∀ φ ∈ L, φ ∈ HomsKillingCusps p V) (u : V) (n : ℕ) :
    L.prod (u ^ n) = (n : ℂ_[p]) ^ L.length * L.prod u := by
  induction L with
  | nil => simp
  | cons φ L ih =>
    have h := hL φ (by simp)
    have e : ∀ n : ℕ, φ (u ^ n) = n * φ u := fun n => by
      induction n with
      | zero => simpa using padicHom_map_one₂ p h
      | succ n ih => rw [pow_succ, h.1.2, ih]; push_cast; ring
    rw [List.prod_cons, Pi.mul_apply, Pi.mul_apply, ih fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ), e,
      List.length_cons]
    ring

theorem monomial_apply_pow_and_mem_homs {d : ℕ × ℕ} {m : V → ℂ_[p]} (hm : m ∈ Mon p ρ V d) :
    (∀ (u : V) (n : ℕ), m (u ^ n) = (n : ℂ_[p]) ^ (d.1 + d.2) * m u) ∧ (d.1 + d.2 = 1 → m ∈ HomsKillingCusps p V) := by
  obtain ⟨l0, l1, h0, h1, a0, a1, rfl⟩ := hm
  have hL : ∀ φ ∈ l0 ++ l1, φ ∈ HomsKillingCusps p V := fun φ h =>
    (List.mem_append.1 h).elim (fun h => mem_hm_of_mem_hw p ρ (a0 φ h)) fun h => mem_hm_of_mem_hw p ρ (a1 φ h)
  rw [← List.prod_append, ← h0, ← h1, ← List.length_append]
  refine ⟨list_prod_homs_apply_pow _ hL, fun h => ?_⟩
  obtain ⟨φ, e⟩ := List.length_eq_one_iff.1 h
  rw [e] at hL ⊢
  simpa using hL

theorem norm_form_le_mul_pow_of_bound_on_level (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) (hl : SupportedInBidegrees p ρ V {(1, 0)} l) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
    ∀ h ∈ BidegreeSpan p ρ V (TotalDegreeBelow j), ∀ m : F → ℂ_[p], (∀ v : V, m v = h v) → ∀ C' : ℝ, (∀ v ∈ st_M p V k, ‖m v‖ ≤ C') →
      ‖l m‖ ≤ C * (p : ℝ) ^ k * C' := by
  have := InnerNilpotentPart.DerivativeBasics.finiteDimensional_homsKillingCuspsSubmodule hC hV.1 hV.2.1
  obtain ⟨c, hc⟩ := exists_form_eq_sum_eval hl.1 (InnerNilpotentPart.DerivativeBasics.homsKillingCuspsSubmodule p V)
  obtain ⟨a, ha⟩ := exists_vandermonde_coeffs_linear_term ℂ_[p] j
  have hp : ((p : ℂ_[p]) ^ 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨∑ w ∈ c.support, ∑ i, ‖c w * a i‖, by positivity, fun k h hh m hm C' hb => ?_⟩
  have hpk : ((p : ℂ_[p]) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  let κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ∑ w ∈ c.support, ∑ i : Fin j,
    (c w * a i * ((p : ℂ_[p]) ^ k)⁻¹) • LinearMap.proj (((w ^ p ^ k) ^ (i : ℕ) : V) : F)
  have hκ : ∀ m : F → ℂ_[p], κ m = ∑ w ∈ c.support, ∑ i : Fin j,
      c w * a i * ((p : ℂ_[p]) ^ k)⁻¹ * m (((w ^ p ^ k) ^ (i : ℕ) : V) : F) := fun m => by
    simp only [κ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have h1 : SupportedInBidegrees p ρ V (TotalDegreeBelow j)ᶜ (l - κ) := by
    refine ⟨fun m hm => ?_, fun d hd m hm => ?_⟩
    · rw [LinearMap.sub_apply, hl.1 m hm, hκ, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun i _ => by rw [hm _ (Subtype.prop _), mul_zero]
    · obtain ⟨e1, e2⟩ := monomial_apply_pow_and_mem_homs hm
      have e3 : κ m = ∑ w ∈ c.support, c w * ((p : ℂ_[p]) ^ k)⁻¹ * m ((w ^ p ^ k : V) : F) *
          if d.1 + d.2 = 1 then 1 else 0 := by
        rw [hκ, ← ha _ (not_not.1 hd)]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [e1 (w ^ p ^ k) i]; ring
      rw [LinearMap.sub_apply, e3, sub_eq_zero]
      split_ifs with h
      · rw [hc m (e2 h)]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [e1 w, h]
        push_cast
        field_simp
      · rw [hl.2 d (by rintro rfl; exact h rfl) m hm]
        simp
  rw [sub_eq_zero.1 (hg_apply_eq_zero_of_mem_QQ_disjoint p h1 (fun d hd => not_not.2 hd) hh m hm), hκ, Finset.sum_mul, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun w _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_mul, norm_mul _ _⁻¹, norm_inv, norm_pow, InnerNilpotentPart.TransferCorestriction.norm_prime_padicComplex₄, inv_pow, inv_inv]
  exact mul_le_mul_of_nonneg_left (hb _ ((st_M p V k).pow_mem (FirstOrderJetsCompleteCurves.InductionSteps.st_M_pow p V k w w.2) i)) (by positivity)

theorem norm_fallingFactorial_correctedDerivative_le {B : ClosedSurfaceGroupGalois.L0.Base p} {c : ClosedSurfaceGroupGalois.L0.Cap p B} {T : Module.End ℂ_[p] (c.F → ℂ_[p])} (hA : SenOperatorBasicFacts p)
    (hSt : IsOneCuspSenDerivative p c T) {l : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hl : IsLam p c.ρ l) {V : Subgroup c.F} (hV : IsOpenNormalOverN V)
    (n j b : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ f ∈ Lev p c.ρ V k (TotalAndWeightOneDegreeBelow j b), ∀ C' : ℝ, (∀ y : c.F, ‖f y‖ ≤ C') →
      ∀ y : c.F, ‖PP (T - DifferenceContractionEnd l) n f y‖ ≤ C * (p : ℝ) ^ (n * k) * C' := by
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c
  obtain ⟨hM, hN⟩ := GeneratorDifferences.functionNormBound_allJets_holds p B c T hSt V hV
  obtain ⟨C1, p1, h1⟩ := hN (j + 1)
  obtain ⟨C2, p2, h2⟩ := norm_form_le_mul_pow_of_bound_on_level hC hV (hl V hV) j
  induction n with
  | zero => exact ⟨1, zero_le_one, fun k f _ C' h y => by simpa [PP] using h y⟩
  | succ n ih =>
    obtain ⟨C, p0, h0⟩ := ih
    refine ⟨(C1 + C2 * 2 + ‖(n : ℂ_[p])‖) * C, by positivity, fun k f hf C' h y => ?_⟩
    have tl := hA B c T hSt _ (hM k)
    have hg := fallingFactorial_correctedDerivative_mem_level hC hV (hM k) tl (hl _ (hM k)).1 n hf
    have hb := h0 k f hf C' h
    rw [SenOperatorOnFunctions.Top.fallingFactorial_succ]
    generalize PP (T - DifferenceContractionEnd l) n f = g at hg hb
    have e0 : (C1 + C2 * 2 + ‖(n : ℂ_[p])‖) * C * (p : ℝ) ^ ((n + 1) * k) * C' =
        C1 * (p : ℝ) ^ k * (C * (p : ℝ) ^ (n * k) * C') + C2 * (p : ℝ) ^ k * (2 * (C * (p : ℝ) ^ (n * k) * C')) +
          ‖(n : ℂ_[p])‖ * ((p : ℝ) ^ k * (C * (p : ℝ) ^ (n * k) * C')) := by ring
    rw [e0]
    generalize C * (p : ℝ) ^ (n * k) * C' = E at hb
    have e1 := h1 k g (tl.st j b g (mem_quotientBidegreeFunctionals_of_mem_level hC hV hg)).2.1 E hb y
    have e2 : ‖DifferenceContractionEnd l g y‖ ≤ C2 * (p : ℝ) ^ k * (2 * E) := by
      obtain ⟨u, hu, e⟩ := hg.2.2.2 y
      have hx : ∀ v : V, xt p V 1 u v = u v := InnerNilpotentPart.DerivativeBasics.xt_one_apply_coe u
      have e3 := (hl _ (hM k)).1 ((fun w => g (w * y) - g w) - xt p V 1 u) fun v hv =>
        sub_eq_zero.2 ((e ⟨v, st_M_le p V k hv⟩ hv).trans (hx ⟨v, st_M_le p V k hv⟩).symm)
      rw [map_sub, sub_eq_zero] at e3
      rw [show DifferenceContractionEnd l g y = _ from e3]
      refine h2 k u (FirstOrderJetsCompleteCurves.U.bidegreeSpan_mono p c.ρ V (fun d hd => hd.1) hu) _ hx _ fun v hv => ?_
      rw [show xt p V 1 u v = _ from hx ⟨v, st_M_le p V k hv⟩, ← e ⟨v, st_M_le p V k hv⟩ hv, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
    have e4 : ‖((n : ℂ_[p]) • g) y‖ ≤ ‖(n : ℂ_[p])‖ * ((p : ℝ) ^ k * E) := by
      rw [Pi.smul_apply, norm_smul]
      refine mul_le_mul_of_nonneg_left ((hb y).trans (le_mul_of_one_le_left ((norm_nonneg _).trans (hb y)) ?_))
        (norm_nonneg _)
      exact one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add e1 e2)) e4)
end
end AbsoluteGrothendieck.DepthThreeToAllJets.LevelVanishing
