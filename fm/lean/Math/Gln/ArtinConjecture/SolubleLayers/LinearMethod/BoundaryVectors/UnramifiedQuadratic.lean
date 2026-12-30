import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.UniversalProperty
noncomputable section
open Filter Topology Function IsLocalRing
namespace ArtinSoluble.L.Vec
open Loc
variable {p : ℕ} [hp : Fact p.Prime]

theorem CoefficientExtension₂.ultra (K : PField p) : IsUltrametricDist K := ⟨fun a b c => dist_triangle_max a.1 b.1 c.1⟩

theorem CoefficientExtension₂.dvd_iff {x y : Z2 p} : x ∣ y ↔ ‖y.1‖ ≤ ‖x.1‖ := by
  refine ⟨?_, fun h => ⟨⟨y.1 / x.1, div_mem y.2.1 x.2.1, by simpa using div_le_one_of_le₀ h (norm_nonneg _)⟩,
    Subtype.ext (mul_div_cancel_of_imp' fun e => norm_le_zero_iff.1 (by rwa [e, norm_zero] at h)).symm⟩⟩
  rintro ⟨z, rfl⟩
  exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) z.2.2)

instance CoefficientExtension₂.valuationRing : ValuationRing (Z2 p) := ValuationRing.iff_dvd_total.2 ⟨fun _ _ => by simp only [CoefficientExtension₂.dvd_iff, le_total]⟩
instance : IsLocalRing (Z2 p) := inferInstance

theorem CoefficientExtension₂.mem_max {x : Z2 p} : x ∈ maximalIdeal (Z2 p) ↔ ‖x.1‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_dvd_one, CoefficientExtension₂.dvd_iff]; simp
theorem CoefficientExtension₂.pow_dvd {x : Z2 p} {n : ℕ} : (p : Z2 p) ^ n ∣ x ↔ ‖x.1‖ ≤ (p : ℝ)⁻¹ ^ n := by
  rw [CoefficientExtension₂.dvd_iff]; push_cast; rw [norm_pow, Pow.norm_p]

theorem maximalIdeal_Z2 : maximalIdeal (Z2 p) = .span {(p : Z2 p)} := by
  ext x
  rw [CoefficientExtension₂.mem_max, Ideal.mem_span_singleton, ← pow_one (p : Z2 p), CoefficientExtension₂.pow_dvd, pow_one]
  by_cases h : x.1 = 0
  · simp [h]
  obtain ⟨n, e : ‖x.1‖ = _⟩ := Q2.exists_norm (k := ⟨x.1, x.2.1⟩) fun e => h (congrArg Subtype.val e)
  have : (1 : ℝ) < p := mod_cast hp.out.one_lt
  rw [e, ← zpow_neg_one, zpow_le_zpow_iff_right₀ this, zpow_lt_one_iff_right₀ this]; omega

theorem CoefficientExtension₂.eq_zero {x : Z2 p} (h : ∀ n, (p : Z2 p) ^ n ∣ x) : x = 0 := Subtype.ext <| norm_le_zero_iff.1 <|
  ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (Pow.inv_p_pos p).le (Pow.inv_p_lt p)) fun n => CoefficientExtension₂.pow_dvd.1 (h n)

instance CoefficientExtension₂.dvr : IsDiscreteValuationRing (Z2 p) := by
  refine .ofHasUnitMulPowIrreducibleFactorization ⟨p,
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (Nat.cast_ne_zero.2 hp.out.ne_zero) maximalIdeal_Z2, fun {x} h => ?_⟩
  obtain ⟨c, e, k⟩ := (not_not.1 (mt (fun k => CoefficientExtension₂.eq_zero (FiniteMultiplicity.not_iff_forall.1 k)) h)).exists_eq_pow_mul_and_not_dvd
  rw [← Ideal.mem_span_singleton, ← maximalIdeal_Z2, notMem_maximalIdeal] at k
  exact ⟨_, k.unit, e.symm⟩

instance : IsNoetherianRing (Z2 p) := inferInstance

instance : IsAdicComplete (maximalIdeal (Z2 p)) (Z2 p) := by
  have e (n : ℕ) (x y : Z2 p) : x ≡ y [SMOD (maximalIdeal (Z2 p) ^ n • ⊤ : Ideal (Z2 p))] ↔ (p : Z2 p) ^ n ∣ x - y := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, maximalIdeal_Z2, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine { haus' := fun x h => CoefficientExtension₂.eq_zero fun n => sub_zero x ▸ (e n x 0).1 (h n), prec' := fun f h => ?_ }
  obtain ⟨x, s, hs, l⟩ := CompactSpace.tendsto_subseq f
  simp only [e, CoefficientExtension₂.pow_dvd, AddSubgroupClass.coe_sub] at h ⊢
  replace l : Tendsto (fun m => (f (s m)).1) atTop (𝓝 x.1) := tendsto_subtype_rng.1 l
  refine ⟨x, fun n => le_of_tendsto (l.const_sub (f n).1).norm ?_⟩
  filter_upwards [hs.tendsto_atTop.eventually_ge_atTop n] with m k using h k

instance : PComplete p (Z2 p) := ⟨maximalIdeal_Z2 (p := p) ▸ inferInstance⟩

theorem isOfFinOrder_iff {ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ} : IsOfFinOrder ϰ ↔ IsLocallyConstant ϰ := by
  have := CoefficientExtension₂.ultra (Q2 p)
  refine ⟨fun h => (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_, fun h => ?_⟩
  · obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
    have c : Continuous fun u : (Z2 p)ˣ => (⟨u.1.1, u.1.2.1⟩ : Q2 p) := (continuous_subtype_val.comp Units.continuous_val).subtype_mk _
    filter_upwards [((c.tendsto' 1 1 rfl).comp ((continuous_div_right' a).tendsto' a 1 (div_self' a))).eventually
      (CoefficientExtension₂.eventually_root p (Q2 p) hn.ne')] with u ⟨y, k, ey⟩
    replace k : ‖y.1‖ = 1 := Pow.norm_of_sub_one k
    have v : IsUnit (⟨y.1, y.2, k.le⟩ : Z2 p) := notMem_maximalIdeal.1 (mt CoefficientExtension₂.mem_max.1 k.not_lt)
    rw [← div_eq_one, ← map_div, ← show v.unit ^ n = u / a from Units.ext (Subtype.ext (congrArg Subtype.val ey :)), map_pow]
    exact DFunLike.congr_fun e _
  · have : Finite ϰ.range := h.range_finite.to_subtype
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card ϰ.range, Nat.card_pos,
      MonoidHom.ext fun u => congrArg Subtype.val (pow_card_eq_one' (x := ϰ.rangeRestrict u))⟩

end ArtinSoluble.L.Vec
