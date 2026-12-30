import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UniformBigImage
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.TorsionBases
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GeometricMonodromy
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant act IsValuationRingOf IsEllipticCurveOver TorIso Cen E₁ Gd IsResidueEmbedding red pm rs)
open MoretBaillyTheory (IsTorsionBasis₂ SEq Eqv)
open TotallyRealModularity.P (cv)
noncomputable section
namespace MoretBaillyTheory.EllipticPointReduction

lemma discriminant_twoTorsionCurve {R : Type} [CommRing R] (a b : R) : (cv a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  simp only [cv, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

lemma valuation_eq_one_of_not_mem_centre₂ {O : ValuationSubring Qb} {P : Ideal Zb} (hO : IsValuationRingOf O P) (x : Zb) (hx : x ∉ P) :
    O.valuation (x : Qb) = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (hO x).1) (not_lt.1 fun c => hx ((hO x).2.2 c))

lemma integral_twoTorsionCurve (O : ValuationSubring Qb) (h2 : O.valuation (2 : Qb) = 1) {a b : Qb}
    (ha : O.valuation a < 1) (hb : O.valuation (b + 1) < 1) : IsIntegralUnitDiscriminant O.valuation (cv a b) := by
  have haO : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have hbO : b ∈ O := by
    have : b + 1 - 1 ∈ O := sub_mem ((O.valuation_le_one_iff _).1 hb.le) (one_mem O)
    simpa using this
  have h64 : O.valuation (64 : Qb) = 1 := by
    have : (64 : Qb) = 2 ^ 6 := by norm_num
    rw [this, map_pow, h2, one_pow]
  have lt : ∀ {x y : Qb}, O.valuation x < 1 → y ∈ O → O.valuation (x * y) < 1 := fun hx hy => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hy)).trans_lt hx
  have hΔ : O.valuation ((cv a b).Δ) = 1 := by
    rw [← h64]
    apply Valuation.map_eq_of_sub_lt
    rw [h64, discriminant_twoTorsionCurve]
    have e : 16 * b ^ 2 * (a ^ 2 - 4 * b) - 64 =
        a * (16 * b ^ 2 * a) + (b + 1) * (-64 * (b ^ 2 - b + 1)) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (lt ha ?_) (lt hb ?_)
    · exact mul_mem (mul_mem (ofNat_mem O 16) (pow_mem hbO 2)) haO
    · exact mul_mem (neg_mem (ofNat_mem O 64))
        (add_mem (sub_mem (pow_mem hbO 2) hbO) (one_mem O))
  exact ⟨by simp [cv], ha.le, by simp [cv], (O.valuation_le_one_iff _).2 hbO, by simp [cv], hΔ⟩

lemma residue_natCast₂ (O : ValuationSubring Qb) (n : ℕ) : rs O (n : Qb) = (n : IsLocalRing.ResidueField O) := by
  have e : (⟨(n : Qb), natCast_mem O n⟩ : O) = (n : O) := Subtype.ext (by simp)
  rw [rs, dif_pos (natCast_mem O n), e, map_natCast]

lemma definedOver_E₁ {F : Fld} (h : FiniteDimensional ℚ F) : IsEllipticCurveOver F E₁ :=
  ⟨h, zero_mem F, zero_mem F, zero_mem F, neg_mem (one_mem F), zero_mem F, by
    have e : E₁ = cv 0 (-1) := rfl
    rw [e, discriminant_twoTorsionCurve]
    norm_num⟩
end MoretBaillyTheory.EllipticPointReduction

namespace MoretBaillyTheory
open EllipticPointReduction

theorem redI (u : TotallyRealModularity.P.Unr) : TotallyRealModularity.P.SameGoodReductionTorsionIso := by
  intro l _ F P O W r hl2 hP hlP h2P hO hW hcv ha₂ ha₄ hiso descentField1
  obtain ⟨a, b, rfl⟩ : ∃ a b, W = cv a b := ⟨_, _, hcv⟩
  replace ha₂ : O.valuation a < 1 := ha₂
  replace ha₄ : O.valuation (b + 1) < 1 := ha₄
  have hlp : l.Prime := Fact.out
  have hv2 : O.valuation (2 : Qb) = 1 := by
    have h := valuation_eq_one_of_not_mem_centre₂ hO 2 h2P
    rwa [show ((2 : Zb) : Qb) = 2 from map_ofNat (algebraMap Zb Qb) 2] at h
  have hvl : O.valuation (l : Qb) = 1 := by simpa using valuation_eq_one_of_not_mem_centre₂ hO l hlP
  have hI := integral_twoTorsionCurve O hv2 ha₂ ha₄
  refine ⟨hI, fun β hβ => ?_⟩
  have hE : IsEllipticCurveOver F E₁ := definedOver_E₁ hW.fd
  have hIE : IsIntegralUnitDiscriminant O.valuation E₁ := integral_twoTorsionCurve O hv2 (a := 0) (b := -1) (by simp) (by simp)
  have hrd : IsResidueEmbedding O.valuation (rs O) := AbsoluteGaloisTransfer.rd O
  have haO : O.valuation a ≤ 1 := ha₂.le
  have hbO : O.valuation b ≤ 1 := hI.a₄
  have e₂ : rs O a = rs O 0 := (reduction_eq_iff_valuation_sub_lt_one₂ hrd haO (by simp)).2 (by simpa using ha₂)
  have e₄ : rs O b = rs O (-1) := (reduction_eq_iff_valuation_sub_lt_one₂ hrd hbO (by simp)).2 (by simpa using ha₄)
  let W' : WeierstrassCurve (IsLocalRing.ResidueField O) := ⟨rs O 0, rs O 0, rs O 0, rs O (-1), rs O 0⟩
  have hGE : Gd O.valuation (rs O) E₁ W' := ⟨hrd, hIE, rfl⟩
  have hGW : Gd O.valuation (rs O) (cv a b) W' := ⟨hrd, hI, by
    show W' = ⟨rs O 0, rs O a, rs O 0, rs O b, rs O 0⟩
    rw [e₂, e₄]⟩
  have : IsAlgClosed (IsLocalRing.ResidueField O) := ValuationSubring.isAlgClosed_residueField O
  have h0 : l ≠ 0 := hlp.ne_zero
  have hK : (l : Qb) ≠ 0 := Nat.cast_ne_zero.2 h0
  have hK' : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    rw [← residue_natCast₂]
    intro c
    have := (hrd.ker _ hvl.le).1 c
    exact this.ne hvl
  have tor : ∀ m, l • β m = 0 := fun m => by
    have : l • m = 0 := by
      ext i
      simp
    rw [← map_nsmul, this, map_zero]
  have hpar : ∀ m, ∃ Q : Pt E₁, l • Q = 0 ∧ red O.valuation (rs O) E₁ W' Q = red O.valuation (rs O) (cv a b) W' (β m) :=
    fun m => partner hGW hGE h0 hvl hK hK' hE.ne (tor m)
  choose f hf1 hf2 using hpar
  have hf3 : ∀ m, reductionAddHom hGE (f m) = reductionAddHom hGW (β m) := hf2
  let β₁ : (Fin 2 → ZMod l) →+ Pt E₁ := AddMonoidHom.mk' f fun m n =>
    red_inj hGE hvl (hf1 _) (by rw [nsmul_add, hf1, hf1, add_zero]) (by
      show reductionAddHom hGE _ = reductionAddHom hGE _
      simp only [map_add, hf3])
  have hβ₁ : IsTorsionBasis₂ E₁ l β₁ := by
    refine ⟨(injective_iff_map_eq_zero β₁).2 fun m hm => ?_, fun Q hQ => ?_⟩
    · have h1 : reductionAddHom hGW (β m) = reductionAddHom hGW 0 := by
        rw [← hf3 m, map_zero]
        show reductionAddHom hGE (β₁ m) = 0
        rw [hm, map_zero]
      have h2 : β m = 0 := red_inj hGW hvl (tor m) (nsmul_zero l) h1
      exact hβ.1 (h2.trans (map_zero β).symm)
    · obtain ⟨P', hP', e⟩ := partner hGE hGW h0 hvl hK hK' hW.ne hQ
      obtain ⟨m, rfl⟩ := hβ.2 P' hP'
      exact ⟨m, red_inj hGE hvl (hf1 m) hQ ((hf2 m).trans e)⟩
  obtain ⟨h1, -, -, -, h5⟩ := EllipticTateModule.L.existenceProperty F E₁ hE
  obtain ⟨⟨e, ρ, hT⟩, -⟩ := h5 l
  obtain ⟨β₀, hβ₀, hβE⟩ := WeierstrassNormalFormTorsion.tate_basis hT h1
  have torsionBasisReduction_of := MoretBaillyTheory.torsionBasisReduction_of EllipticTateModule.L.n1 EllipticTateModule.L.red MoretBaillyTheory.ti
  obtain ⟨Y, hY⟩ := ((torsionBasisReduction_of.1 Qb E₁ l hlp hE.ne).2.2 _ hβ₀).1 β₁ hβ₁
  have hH : loc F P ≤ Gal F := inf_le_right
  obtain ⟨g, hg, hgE⟩ := WeierstrassNormalFormTorsion.seq_of_iso (fun σ hσ => hβE σ (hH hσ)) Y hY (hiso e ρ hT) descentField1
  refine ⟨g, hg, fun σ hσ m => ?_⟩
  have hσ' : σ ∈ loc F P := hσ
  have hm := hgE σ hσ m
  have hv := (u.2.1 P O hP hO).2.1 σ (Subgroup.mem_inf.1 hσ').1
  have hmW := WeierstrassNormalFormTorsion.map_fix (hH hσ') hW
  have hmE := WeierstrassNormalFormTorsion.map_fix (hH hσ') hE
  have e' := reduction_pointMap_eq_of_reduction_eq hGE hGW (σ : Qb →+* Qb) (RingHom.injective _) hv hmE hmW hvl
    (hf1 (g *ᵥ m)) (tor (g *ᵥ m)) (hf2 _)
  have hadd := (EllipticTateModule.L.existenceProperty F _ hW).1 σ (hH hσ')
  let φ : Pt (cv a b) →+ Pt (cv a b) := AddMonoidHom.mk' (act _ σ) hadd
  have htor : l • pm (cv a b) (cv a b) σ (β (g *ᵥ m)) = 0 := by
    show l • φ (β (g *ᵥ m)) = 0
    rw [← map_nsmul, tor, map_zero]
  exact red_inj hGW hvl (tor _) htor ((hf2 _).symm.trans ((congrArg _ hm).trans e'))
end MoretBaillyTheory
