import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GenericRank.RankOfValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GenericRank.ZeroCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic

namespace AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt Matrix Module
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime]

instance instIsDomainPadicSeriesGenericRank (h : ℕ) : IsDomain (padicIntMvPowerSeries p h) := NoZeroDivisors.to_isDomain _

theorem exists_finite_generators_span_eq (A : ChainFormData p) : ∃ (n : ℕ) (m : Fin n → A.P),
    Submodule.span (padicIntMvPowerSeries p A.h) (Set.range m) = A.J :=
  Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian A.J)

section gens
variable (A : ChainFormData p) {n : ℕ} (m : Fin n → A.P) (hm : Submodule.span (padicIntMvPowerSeries p A.h) (Set.range m) = A.J)
include hm

theorem Jz_eq_span_values_of_torsion {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) :
    A.SpanOfValuesAt ζ = Submodule.span ℂ_[p] (Set.range fun i r => torsionEvalHom hζ (m i r)) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [← hm] at hz
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hz
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i => torsionEvalHom hζ (c i), ?_⟩
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← torsionEvalHom_apply hζ, map_sum, map_mul]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨m i, hm ▸ Submodule.subset_span ⟨i, rfl⟩, ?_⟩
    funext r
    exact torsionEvalHom_apply hζ _

theorem finrank_values_eq_finrank_span_eval {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) : finrank ℂ_[p] (A.SpanOfValuesAt ζ) =
    finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range fun i r => torsionEvalHom hζ (m i r))) := by
  rw [Jz_eq_span_values_of_torsion A m hm hζ]

theorem kz_eq_finrank_span_values_of_torsion {ζ : Fin A.h → ℂ_[p]} (hζ : Tor p ζ) : A.kz ζ =
    finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range fun i j => torsionEvalHom hζ (A.b (m i) (m j)))) := by
  classical
  have hζ' : Tor p ζ⁻¹ := ap_tor_inv hζ
  set w' : Fin n → Fin A.R → ℂ_[p] := fun j r => torsionEvalHom hζ' (m j r) with hw'
  set φ : (Fin A.R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin n → ℂ_[p]) :=
    Matrix.mulVecLin (Matrix.of fun j r => (w' j ᵥ* A.B.map (ev p ζ)) r) with hφd
  have hφ : ∀ v j, φ v j = A.bz ζ v (w' j) := by
    intro v j
    simp only [hφd, Matrix.mulVecLin_apply, ChainFormData.bz, Matrix.dotProduct_mulVec]
    rfl
  have hperp : A.orthogonalComplementAt ζ = LinearMap.ker φ := by
    ext v
    rw [mem_orthogonalComplementAt, Jz_eq_span_values_of_torsion A m hm hζ', LinearMap.mem_ker]
    constructor
    · intro H; funext j; rw [hφ]; exact H _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro H w hw
      induction hw using Submodule.span_induction with
      | mem x hx => obtain ⟨j, rfl⟩ := hx; rw [← hφ, H]; rfl
      | zero => simp [ChainFormData.bz]
      | add x y _ _ hx hy => simp only [ChainFormData.bz] at hx hy ⊢; rw [add_dotProduct, hx, hy, add_zero]
      | smul c x _ hx => simp only [ChainFormData.bz] at hx ⊢; rw [smul_dotProduct, hx, smul_zero]
  have hrange : LinearMap.range (φ.domRestrict (A.SpanOfValuesAt ζ)) =
      Submodule.span ℂ_[p] (Set.range fun i j => torsionEvalHom hζ (A.b (m i) (m j))) := by
    rw [LinearMap.range_domRestrict, Jz_eq_span_values_of_torsion A m hm hζ, Submodule.map_span, ← Set.range_comp]
    have hfe : (⇑φ ∘ fun i r => torsionEvalHom hζ (m i r)) = fun i j => torsionEvalHom hζ (A.b (m i) (m j)) := by
      funext i j
      simp only [Function.comp_apply, hφ, hw', torsionEvalHom_apply, ap_ev_b A hζ]
    rw [hfe]
  have hker : LinearMap.ker (φ.domRestrict (A.SpanOfValuesAt ζ)) = (A.radicalAt ζ).comap (A.SpanOfValuesAt ζ).subtype := by
    ext ⟨v, hv⟩
    simp [ChainFormData.radicalAt, hperp]
  have hrn := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict (A.SpanOfValuesAt ζ))
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe (show A.radicalAt ζ ≤ A.SpanOfValuesAt ζ from inf_le_left)).finrank_eq] at hrn
  unfold ChainFormData.kz
  omega

theorem kg_eq_finrank_span_form : A.kg = finrank (padicIntMvPowerSeries p A.h)
    (Submodule.span (padicIntMvPowerSeries p A.h) (Set.range fun i j => A.b (m i) (m j))) := by
  classical
  set Φ : A.P →ₗ[padicIntMvPowerSeries p A.h] (Fin n → padicIntMvPowerSeries p A.h) := LinearMap.pi fun j => formLeftLinearMap A (m j) with hΦd
  have hrad : ∀ v, (∀ w ∈ A.J, A.b v w = 0) ↔ Φ v = 0 := by
    intro v
    rw [← hm]
    constructor
    · intro H; funext j; exact H _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro H w hw
      induction hw using Submodule.span_induction with
      | mem x hx => obtain ⟨j, rfl⟩ := hx; exact congrFun H j
      | zero => exact ap_b_zero_right A v
      | add x y _ _ hx hy => rw [ap_b_add_right, hx, hy, add_zero]
      | smul c x _ hx => rw [ap_b_smul_right, hx, mul_zero]
  have hrange : LinearMap.range (Φ.domRestrict A.J) =
      Submodule.span _ (Set.range fun i j => A.b (m i) (m j)) := by
    rw [LinearMap.range_domRestrict, ← hm, Submodule.map_span, ← Set.range_comp]
    rfl
  have hker : LinearMap.ker (Φ.domRestrict A.J) = A.rad.comap A.J.subtype := by
    ext ⟨v, hv⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap, Submodule.subtype_apply,
      ap_mem_rad, hrad]
    tauto
  have hrn := LinearMap.rank_range_add_rank_ker (Φ.domRestrict A.J)
  have e1 := congrArg Cardinal.toNat hrn
  rw [Cardinal.toNat_add (rank_lt_aleph0 _ _) (rank_lt_aleph0 _ _)] at e1
  change finrank _ _ + finrank _ _ = finrank _ _ at e1
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe (show A.rad ≤ A.J from inf_le_left)).finrank_eq] at e1
  unfold ChainFormData.kg
  rw [← e1, Nat.add_sub_cancel]

end gens

theorem generic_ranks_attained_off_codim_one : Gen_Cut p := by
  intro A _hA
  obtain ⟨n, m, hm⟩ := exists_finite_generators_span_eq A
  refine ⟨fun ζ hζ => ?_, ?_⟩
  · rw [kz_eq_finrank_span_values_of_torsion A m hm hζ, kg_eq_finrank_span_form A m hm]
    exact finrank_span_values_le_finrank_span (torsionEvalHom hζ) _
  obtain ⟨D1, hD1, H1⟩ := finrank_span_le_finrank_span_values (K := ℂ_[p]) m
  obtain ⟨D2, hD2, H2⟩ := finrank_span_le_finrank_span_values (K := ℂ_[p]) (fun i j => A.b (m i) (m j))
  obtain ⟨N, hN⟩ := ncard_zeros_level_mul_pow_le (D1 * D2) (mul_ne_zero hD1 hD2)
  refine ⟨N, fun k => le_trans (Nat.mul_le_mul_right _ (Set.ncard_le_ncard ?_
    ((level_points_finite _ k).subset fun ζ hζ => hζ.1))) (hN k)⟩
  rintro ζ ⟨hζl, hbad⟩
  refine ⟨hζl, ?_⟩
  by_contra h0
  have hζ := lev_tor hζl
  rw [← torsionEvalHom_apply hζ, map_mul] at h0
  have h1 : torsionEvalHom hζ D1 ≠ 0 := left_ne_zero_of_mul h0
  have h2 : torsionEvalHom hζ D2 ≠ 0 := right_ne_zero_of_mul h0
  rcases hbad with hb | hb
  · apply hb
    rw [kz_eq_finrank_span_values_of_torsion A m hm hζ, kg_eq_finrank_span_form A m hm]
    exact le_antisymm (finrank_span_values_le_finrank_span _ _) (H2 _ h2)
  · apply hb
    rw [finrank_values_eq_finrank_span_eval A m hm hζ, ← hm]
    exact le_antisymm (finrank_span_values_le_finrank_span _ _) (H1 _ h1)

end
end AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
