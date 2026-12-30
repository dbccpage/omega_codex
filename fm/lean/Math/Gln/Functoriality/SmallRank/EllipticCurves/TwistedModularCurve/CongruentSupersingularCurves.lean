import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.ConditionAtResidualPrime
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.SupersingularDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.TorsionMatrices
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalConditions
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant act IsValuationRingOf IsEllipticCurveOver GoodAt)
open MoretBaillyTheory (yc IsTorsionBasis₂ Eqv SEq)
open MoretBaillyTheory.WeierstrassNormalFormTorsion (apply_eq_self_of_mem_gal₂ eqv_conj det_reduction_eq_toZMod_det)
noncomputable section
namespace TotallyRealModularity.P.Z

theorem Sd_congr {l : ℕ} {O : ValuationSubring Qb} {a₂ a₄ a₂' a₄' ν : Qb} (h : SupersingularReductionData l O a₂ a₄ ν)
    (h2 : O.valuation (a₂' - a₂) < 1) (h4 : O.valuation (a₄' - a₄) < 1) : SupersingularReductionData l O a₂' a₄' ν := by
  have i2 : O.valuation a₂ ≤ 1 := h.int.a₂
  have i4 : O.valuation a₄ ≤ 1 := h.int.a₄
  have m := O.mem_of_valuation_le_one
  obtain ⟨hν1, hν2⟩ := h.nu
  lift a₂' to O using m _ (S.le_of O i2 h2)
  lift a₄' to O using m _ (S.le_of O i4 h4)
  lift a₂ to O using m _ i2
  lift a₄ to O using m _ i4
  lift ν to O using m _ hν1.le
  rw [← S.res_eq] at h2 h4
  have eh : ∀ a b : O, hs l (cv (a : Qb) b) = (hs l (cv a b) : O) := fun a b => (S.hs_map O.subtype l a b).symm
  have eD : ∀ a b : O, (cv (a : Qb) b).Δ = ((cv a b).Δ : O) := fun a b => (S.Δ_map O.subtype a b).symm
  have ee : ∀ a b : O, (ν : Qb) ^ (l ^ 2 - 1) * ((cv (a : Qb) b).preΨ' l).eval 0 + 1 =
      (ν ^ (l ^ 2 - 1) * ((cv a b).preΨ' l).eval 0 + 1 : O) := fun a b => by
    have := (S.ev_map O.subtype l a b 0).symm
    simp only [map_zero, ValuationSubring.coe_subtype] at this
    simp [this]
  refine ⟨⟨h.int.a₁, O.valuation_le_one _, h.int.a₃, O.valuation_le_one _, h.int.a₆, S.one_of O h.int.Δ ?_⟩, ?_,
    hν1, ?_⟩
  · rw [eD, eD, ← S.res_eq, S.Δ_map, S.Δ_map, h2, h4]
  · have := h.hs
    rw [eh, ← S.residue_eq_zero_iff_valuation_lt_one₆, S.hs_map] at this ⊢
    rwa [h2, h4]
  · rw [ee, ← S.residue_eq_zero_iff_valuation_lt_one₆] at hν2 ⊢
    simp only [map_add, map_mul, map_pow, S.ev_map, map_one, map_zero] at hν2 ⊢
    rwa [h2, h4]

lemma val_eq {l : ℕ} [Fact l.Prime] {O : ValuationSubring Qb} (vl : O.valuation (l : Qb) < 1) {x y : ZMod l}
    (h : O.valuation ((x.val : Qb) - y.val) < 1) : x = y := by
  by_contra hxy
  have hd : x - y ≠ 0 := sub_ne_zero.2 hxy
  set k : ℕ := ((x - y)⁻¹).val with hk
  have e : ((k * ((x.val : ℤ) - y.val) - 1 : ℤ) : ZMod l) = 0 := by
    push_cast
    rw [hk, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, inv_mul_cancel₀ hd, sub_self]
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 e
  have e' : (1 : Qb) = k * ((x.val : Qb) - y.val) - l * c := by
    have := congrArg (Int.cast : ℤ → Qb) hc
    push_cast at this
    linear_combination -this
  have v1 : O.valuation ((k : Qb) * ((x.val : Qb) - y.val)) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (E.nat_mem O k) zero_le h
  have v2 : O.valuation ((l : Qb) * c) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le vl ((O.valuation_le_one_iff _).2 (intCast_mem O c))
  have := Valuation.map_sub_lt _ v1 v2
  rw [← e', map_one] at this
  exact lt_irrefl _ this

lemma SEq_torsion_of_supersingular (unr : Unr) (ss : SupersingularTorsionUnramified) (alg : Alg) (om2 : LevelTwoFundamentalCharacter) {l : ℕ} [Fact l.Prime] (h5 : 5 ≤ l) {F N : Fld} {P : Ideal Zb}
    {O : ValuationSubring Qb} {r : Rep 2 (ZMod l)} {a b ν : Qb} (hE : IsEllipticCurveOver F (cv a b)) (hUF : UnramIn l F)
    (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) (hO : IsValuationRingOf O P) (hloc : AutomorphyLiftingStatement.loc F P ≤ Gal N) (hν : ν ∈ N) (hsd : SupersingularReductionData l O a b ν)
    (hc : AutomorphyLiftingStatement.loc F P ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ 2 - 1))) (hlv : HasLevelTwoFundamentalTrace (AutomorphyLiftingStatement.loc F P) P r) (hr : IsHom (Gal F) r)
    (hdet : ∀ g ∈ Gal F, (r g).val.det = eb l g) {β : (Fin 2 → ZMod l) →+ Pt (cv a b)} (hβ : IsTorsionBasis₂ _ l β) :
    SEq _ β (AutomorphyLiftingStatement.loc F P) r := by
  have hp : l.Prime := Fact.out
  obtain ⟨hadd, -, -, -, htl⟩ := EllipticTateModule.L.existenceProperty F _ hE
  obtain ⟨⟨e, ρ, hT⟩, hT2⟩ := htl l
  obtain ⟨hρ, -⟩ := hT2 e ρ hT
  obtain ⟨R, hRh, hRd, hRE⟩ := MoretBaillyTheory.TorsionBasisGaloisMatrices.basis_rep MoretBaillyTheory.torsionBasisReduction_holds hE hadd hT hρ hβ
  have hRd' : ∀ g ∈ Gal F, (R g).val.det = eb l g := fun g hg => by
    rw [hRd, det_reduction_eq_toZMod_det, EllipticTateModule.L.tateDeterminantCyclotomic_holds l F _ e ρ hE hT g hg]; rfl
  have hH : AutomorphyLiftingStatement.loc F P ≤ Gal F := inf_le_right
  have vl : O.valuation (l : Qb) < 1 := by simpa using ((hO (l : Zb)).2.1 hlP)
  have uns := unr.2.1 P O hP hO
  have hIH : Ine P ≤ AutomorphyLiftingStatement.loc F P := fun g hg => ⟨Ine_le_Dec P hg, hUF P hP hlP hg⟩
  have small : ∀ z : Qb, (∀ g ∈ AutomorphyLiftingStatement.loc F P, g z = z) → O.valuation z < 1 → O.valuation z ≤ O.valuation (l : Qb) :=
    fun z hz hv => uns.2.2 l hp hlP z (fun g hg => hz g (hIH hg)) hv
  obtain ⟨π, hπ, hπt⟩ := hlv
  have key := ss l O a b ν π (AutomorphyLiftingStatement.loc F P) β hp h5 vl hsd hπ (fun g hg => ⟨uns.2.1 g hg.1, apply_eq_self_of_mem_gal₂ hg.2 hE.a₂,
    apply_eq_self_of_mem_gal₂ hg.2 hE.a₄, apply_eq_self_of_mem_gal₂ (hloc hg) hν, fun ξ hξ =>
      apply_eq_self_of_mem_gal₂ (hc hg) (IntermediateField.subset_adjoin _ _ hξ)⟩) small hβ
  have hlv' : HasLevelTwoFundamentalTrace (AutomorphyLiftingStatement.loc F P) P R := ⟨π, hπ, fun g hg O' hO' => by
    rw [uns.1 O' hO']; exact key g hg _ (hRE g (hH hg))⟩
  have ht : ∀ g ∈ AutomorphyLiftingStatement.loc F P, (r g).val.trace = (R g).val.trace := fun g hg => by
    refine val_eq vl ?_
    have := Valuation.map_sub_lt _ (hπt g hg O hO) (key g hg _ (hRE g (hH hg)))
    rwa [sub_sub_sub_cancel_right] at this
  have hd : ∀ g ∈ AutomorphyLiftingStatement.loc F P, (r g).val.det = (R g).val.det := fun g hg => by
    rw [hdet g (hH hg), hRd' g (hH hg)]
  have hRH : IsHom (AutomorphyLiftingStatement.loc F P) R := fun x hx y hy => hRh x (hH hx) y (hH hy)
  have hrH : IsHom (AutomorphyLiftingStatement.loc F P) r := fun x hx y hy => hr x (hH hx) y (hH hy)
  obtain ⟨g₀, hg₀, hns, hcom⟩ := om2 l P (AutomorphyLiftingStatement.loc F P) R h5 hP hlP hIH (fun g hg => ⟨hg.1, hc hg⟩) hRH
    (fun g hg => hRd' g (hH hg)) hlv'
  obtain ⟨X, hX, hXc⟩ := alg l (AutomorphyLiftingStatement.loc F P) r R (by omega) hrH hRH (fun g hg => ⟨ht g hg, hd g hg⟩) g₀ (hIH hg₀)
    (by rwa [ht g₀ (hIH hg₀), hd g₀ (hIH hg₀)]) hcom
  refine ⟨X.val, hX, fun σ hσ => eqv_conj (hRE σ (hH hσ)) ?_⟩
  rw [← Units.val_mul, ← Units.val_mul, hXc σ hσ]
end TotallyRealModularity.P.Z
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve
open EllipticTateModule (Pt IsIntegralUnitDiscriminant IsValuationRingOf IsEllipticCurveOver GoodAt)
open MoretBaillyTheory (IsTorsionBasis₂ SEq)
open MoretBaillyTheory.WeierstrassNormalFormTorsion (apply_eq_self_of_mem_gal₂)
open TotallyRealModularity.P.E (PlacesOverResidualPrime key good_of fam_congr nat_mem)
noncomputable section
namespace TotallyRealModularity.P
namespace Z
abbrev PeuRamifieePlaces (l : ℕ) (S : Finset (Ideal Zb)) (F : Fld) (r : Rep 2 (ZMod l)) [Fact l.Prime] : Type :=
  {i : PlacesOverResidualPrime l S // TotallyRealModularity.Peu F i.1 r}
end Z
open Z

theorem glob2Of : Glob2Of := by
  intro n dat ssd unr krasner_step sgn redi ss alg om2 l _ h5
  have hp : l.Prime := Fact.out
  obtain ⟨N₁, fd₁, un₁, hN₁⟩ := dat l hp h5
  obtain ⟨N₂, fd₂, un₂, hN₂⟩ := ssd l hp h5
  have := fd₁
  have := fd₂
  refine ⟨N₁ ⊔ N₂, inferInstance, AutomorphyLiftingStatement.unram_sup un₁ un₂, fun F r S hTR hUF hrz hdet hS1 hex hS => ?_⟩
  have m1 : ∀ {z : Qb}, z ∈ N₁ → z ∈ N₁ ⊔ N₂ := fun h => (le_sup_left : N₁ ≤ N₁ ⊔ N₂) h
  have m2 : ∀ {z : Qb}, z ∈ N₂ → z ∈ N₁ ⊔ N₂ := fun h => (le_sup_right : N₂ ≤ N₁ ⊔ N₂) h
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have hI : ∀ i : PlacesOverResidualPrime l S, i.1.IsMaximal ∧ AutomorphyLiftingStatement.loc F i.1 ≤ Gal (N₁ ⊔ N₂) ∧ TotallyRealModularity.Fl F i.1 r := fun i => by
    obtain ⟨h, h'⟩ := hS i.1 i.2.1
    rcases h' with h' | h'
    · exact ⟨h, h'.2⟩
    · exact absurd i.2.2 h'.1
  choose O hO using fun i : PlacesOverResidualPrime l S => unr.1 i.1 (hI i).1
  choose a4 ha4 μ hμ x0 hx0 y0 hy0 hOd hu using fun i : PeuRamifieePlaces l S F r => hN₁ i.1.1 (O i.1) ζ (hI i.1).1 i.1.2.2 (hO i.1) hζ
  choose b2 hb2 b4 hb4 ν hν hSd using fun i : PlacesOverResidualPrime l S => hN₂ i.1 (O i) (hI i).1 i.2.2 (hO i)
  let T2 : PlacesOverResidualPrime l S → Qb := fun i => if TotallyRealModularity.Peu F i.1 r then 1 else b2 i
  let T4 : PlacesOverResidualPrime l S → Qb := fun i => if h : TotallyRealModularity.Peu F i.1 r then a4 ⟨i, h⟩ else b4 i
  have f2 : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc F i.1, g (T2 i) = T2 i := fun i g hg => by
    by_cases h : TotallyRealModularity.Peu F i.1 r
    · simp [T2, h]
    · simpa [T2, h] using apply_eq_self_of_mem_gal₂ ((hI i).2.1 hg) (m2 (hb2 i))
  have f4 : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc F i.1, g (T4 i) = T4 i := fun i g hg => by
    by_cases h : TotallyRealModularity.Peu F i.1 r
    · simpa [T4, h] using apply_eq_self_of_mem_gal₂ ((hI i).2.1 hg) (m1 (ha4 ⟨i, h⟩))
    · simpa [T4, h] using apply_eq_self_of_mem_gal₂ ((hI i).2.1 hg) (m2 (hb4 i))
  obtain ⟨a₂, ha₂, h2⟩ := unr.2.2 F S (fun P => if h : P ∈ S ∧ (l : Zb) ∈ P then T2 ⟨P, h⟩ else 0) hTR
    (fun P hP => ⟨(hS P hP).1, fun g hg => by
      split_ifs with h
      · exact f2 ⟨P, h⟩ g hg
      · simp⟩) hS1
  obtain ⟨a₄, ha₄, h4⟩ := unr.2.2 F S (fun P => if h : P ∈ S ∧ (l : Zb) ∈ P then T4 ⟨P, h⟩ else -1) hTR
    (fun P hP => ⟨(hS P hP).1, fun g hg => by
      split_ifs with h
      · exact f4 ⟨P, h⟩ g hg
      · simp⟩) hS1
  have e2 : ∀ i : PlacesOverResidualPrime l S, (O i).valuation (a₂ - T2 i) < 1 := fun i => by
    have := h2 i.1 i.2.1 _ (hO i)
    rwa [dif_pos i.2] at this
  have e4 : ∀ i : PlacesOverResidualPrime l S, (O i).valuation (a₄ - T4 i) < 1 := fun i => by
    have := h4 i.1 i.2.1 _ (hO i)
    rwa [dif_pos i.2] at this
  have e2a : ∀ i : PeuRamifieePlaces l S F r, (O i.1).valuation (a₂ - 1) < 1 := fun i => by
    have := e2 i.1
    rwa [show T2 i.1 = 1 from if_pos i.2] at this
  have e4a : ∀ i : PeuRamifieePlaces l S F r, (O i.1).valuation (a₄ - a4 i) < 1 := fun i => by
    have := e4 i.1
    rwa [show T4 i.1 = a4 i from dif_pos i.2] at this
  have hOd' : ∀ i : PeuRamifieePlaces l S F r, OrdinaryReductionData l (O i.1) ζ (μ i) (x0 i) (y0 i) (cv a₂ a₄) := fun i =>
    TotallyRealModularity.P.S.Od_congr_of_coeff_valuation_lt_one (hOd i) (e2a i) (e4a i)
  have hu' : ∀ i : PeuRamifieePlaces l S F r, (O i.1).valuation ((fam l a₂ a₄ (x0 i)).coeff 1) = 1 := fun i =>
    TotallyRealModularity.P.S.one_of _ (hu i) (fam_congr (by simp) ((O i.1).mem_of_valuation_le_one _ (hOd i).int.a₄)
      ((O i.1).mem_of_valuation_le_one _ (hOd i).x.1) (e2a i) (e4a i) 1)
  obtain ⟨ε, hε⟩ := sgn l ζ a₂ a₄ (PeuRamifieePlaces l S F r) (fun i => O i.1) μ x0 y0 hOd'
  choose t ht tfix tkey using fun i : PeuRamifieePlaces l S F r => key (ε := ε i) n unr krasner_step hTR.1 hUF (hI i.1).1 i.1.2.2 (hO i.1)
    (hI i.1).2.1 i.2 ha₂ ha₄ (m1 (hμ i)) (m1 (hx0 i)) (m1 (hy0 i)) (hOd' i) (hu' i)
  let T3 : PlacesOverResidualPrime l S → Qb := fun i => if h : TotallyRealModularity.Peu F i.1 r then t ⟨i, h⟩ else 0
  have f3 : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc F i.1, g (T3 i) = T3 i := fun i g hg => by
    by_cases h : TotallyRealModularity.Peu F i.1 r
    · simpa [T3, h] using tfix ⟨i, h⟩ g hg
    · simp [T3, h]
  obtain ⟨s, hs, h3⟩ := unr.2.2 F S (fun P => if h : P ∈ S ∧ (l : Zb) ∈ P then T3 ⟨P, h⟩ else 0) hTR
    (fun P hP => ⟨(hS P hP).1, fun g hg => by
      split_ifs with h
      · exact f3 ⟨P, h⟩ g hg
      · simp⟩) hS1
  have e3 : ∀ i : PlacesOverResidualPrime l S, (O i).valuation (s - T3 i) < 1 := fun i => by
    have := h3 i.1 i.2.1 _ (hO i)
    rwa [dif_pos i.2] at this
  have e3a : ∀ i : PeuRamifieePlaces l S F r, (O i.1).valuation (s - t i) < 1 := fun i => by
    have := e3 i.1
    rwa [show T3 i.1 = t i from dif_pos i.2] at this
  have sO : ∀ i : PeuRamifieePlaces l S F r, s ∈ O i.1 := fun i =>
    (O i.1).mem_of_valuation_le_one _ (TotallyRealModularity.P.S.le_of (O i.1) (((O i.1).valuation_le_one_iff _).2 (ht i)) (e3a i))
  have hE : ∀ i : PeuRamifieePlaces l S F r, OrdinaryReductionData l (O i.1) ζ (μ i) (x0 i) (y0 i) (cv a₂ (a₄ + l * s)) := fun i =>
    TotallyRealModularity.P.S.Od_congr_of_coeff_valuation_lt_one (hOd' i) (by simp) (by
      rw [add_sub_cancel_left, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hOd' i).vl (((O i.1).valuation_le_one_iff _).2 (sO i)))
  have hB : ∀ i : PlacesOverResidualPrime l S, ¬ TotallyRealModularity.Peu F i.1 r → SupersingularReductionData l (O i) a₂ (a₄ + l * s) (ν i) := fun i h => by
    have c2 := e2 i
    have c4 := e4 i
    have c3 := e3 i
    rw [show T2 i = b2 i from if_neg h] at c2
    rw [show T4 i = b4 i from dif_neg h] at c4
    rw [show T3 i = 0 from dif_neg h, sub_zero] at c3
    refine Z.Sd_congr (hSd i) c2 ?_
    rw [add_sub_right_comm]
    refine Valuation.map_add_lt _ c4 ?_
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (nat_mem (O i) l) zero_le c3
  obtain ⟨P₀, hP₀, hl₀⟩ := hex
  have hΔ : (cv a₂ (a₄ + l * s)).Δ ≠ 0 := fun e => by
    by_cases h : TotallyRealModularity.Peu F P₀ r
    · have := (hE ⟨⟨P₀, hP₀, hl₀⟩, h⟩).int.Δ
      simp [e] at this
    · have := (hB ⟨P₀, hP₀, hl₀⟩ h).int.Δ
      simp [e] at this
  obtain ⟨β, hβ, hβ'⟩ := hε s hp sO hΔ
  have hmem : a₄ + l * s ∈ F := add_mem ha₄ (mul_mem (natCast_mem F l) hs)
  have hov : IsEllipticCurveOver F (cv a₂ (a₄ + l * s)) := ⟨hTR.1, F.zero_mem, ha₂, F.zero_mem, hmem, F.zero_mem, hΔ⟩
  refine ⟨_, β, hov, rfl, rfl, hβ, fun P hP => ?_⟩
  by_cases hl : (l : Zb) ∈ P
  · by_cases h : TotallyRealModularity.Peu F P r
    · let i : PeuRamifieePlaces l S F r := ⟨⟨P, hP, hl⟩, h⟩
      exact ⟨good_of (hO i.1) (hE i).int, tkey i s hs (e3a i) β hβ (hβ' i)⟩
    · let i : PlacesOverResidualPrime l S := ⟨P, hP, hl⟩
      have hFl : AutomorphyLiftingStatement.loc F P ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ 2 - 1)) ∧ TotallyRealModularity.HasLevelTwoFundamentalTrace (AutomorphyLiftingStatement.loc F P) P r :=
        ((hI i).2.2).resolve_left h
      have hsd := hB i h
      exact ⟨good_of (hO i) hsd.int, Z.SEq_torsion_of_supersingular unr ss alg om2 h5 hov hUF (hI i).1 hl (hO i) (hI i).2.1 (m2 (hν i)) hsd
        hFl.1 hFl.2 hrz.1 hdet hβ⟩
  · obtain ⟨hmax, h'⟩ := hS P hP
    rcases h' with h' | ⟨-, h2P, hiso, descentField1⟩
    · exact absurd h'.1 hl
    obtain ⟨Op, hOp⟩ := unr.1 P hmax
    have g2 := h2 P hP Op hOp
    have g4 := h4 P hP Op hOp
    have g3 := h3 P hP Op hOp
    rw [dif_neg fun h => hl h.2, sub_zero] at g2
    rw [dif_neg fun h => hl h.2, sub_neg_eq_add] at g4
    rw [dif_neg fun h => hl h.2, sub_zero] at g3
    have g5 : Op.valuation (a₄ + l * s + 1) < 1 := by
      rw [add_right_comm]
      refine Valuation.map_add_lt _ g4 ?_
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (nat_mem Op l) zero_le g3
    obtain ⟨hint, hseq⟩ := redi l F P Op _ r (by omega) hmax hl h2P hOp hov rfl g2 g5 hiso descentField1
    exact ⟨good_of hOp hint, hseq β hβ⟩
end TotallyRealModularity.P
end
end
