import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFamily
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant act IsValuationRingOf IsEllipticCurveOver GoodAt)
open MoretBaillyTheory (yc IsTorsionBasis₂ Eqv SEq)
open MoretBaillyTheory.WeierstrassNormalFormTorsion (apply_eq_self_of_mem_gal₂)
noncomputable section
namespace TotallyRealModularity.P.E

lemma mat_cols {l : ℕ} {A : Type} [AddCommGroup A] {β : (Fin 2 → ZMod l) →+ A} (hβ : Function.Injective β)
    {g g' : Matrix (Fin 2) (Fin 2) (ZMod l)} (h1 : β (g *ᵥ ![1, 0]) = β (g' *ᵥ ![1, 0]))
    (h2 : β (g *ᵥ ![0, 1]) = β (g' *ᵥ ![0, 1])) : g = g' := by
  have a := hβ h1
  have b := hβ h2
  ext i j
  have a' := congrFun a i
  have b' := congrFun b i
  fin_cases j
  · simpa [Matrix.mulVec, dotProduct] using a'
  · simpa [Matrix.mulVec, dotProduct] using b'

lemma key (n : Nrm) (unr : Unr) (krasner_step : Kra) {l : ℕ} [Fact l.Prime] {F N : Fld} {P : Ideal Zb} {O : ValuationSubring Qb}
    {r : Rep 2 (ZMod l)} {ζ a₂ a₄ μ x₀ y₀ : Qb} {ε : (ZMod l)ˣ} (hF : FiniteDimensional ℚ F) (hUF : UnramIn l F)
    (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) (hO : IsValuationRingOf O P) (hloc : loc F P ≤ Gal N) (hpeu : TotallyRealModularity.Peu F P r)
    (ha₂ : a₂ ∈ F) (ha₄ : a₄ ∈ F) (hμ : μ ∈ N) (hx : x₀ ∈ N) (hy : y₀ ∈ N)
    (hOd : OrdinaryReductionData l O ζ μ x₀ y₀ (cv a₂ a₄)) (h1 : O.valuation ((fam l a₂ a₄ x₀).coeff 1) = 1) :
    ∃ t : Qb, t ∈ O ∧ (∀ g ∈ loc F P, g t = t) ∧ ∀ s ∈ F, O.valuation (s - t) < 1 →
      ∀ β : (Fin 2 → ZMod l) →+ Pt (cv a₂ (a₄ + l * s)), IsTorsionBasis₂ _ l β →
      (∀ T Q, IsNormalizedCanonicalGenerator l O ζ μ T → IsTorsionPointLifting l O x₀ y₀ Q → ∃ g : Matrix (Fin 2) (Fin 2) (ZMod l),
        β (g *ᵥ ![1, 0]) = T ∧ β (g *ᵥ ![0, 1]) = Q ∧ IsSquare (g.det * ε)) → SEq _ β (loc F P) r := by
  obtain ⟨X, ζ', y, hζ', hyf, hyi, hyk⟩ := hpeu
  have hl0 : (l : Qb) ≠ 0 := Nat.cast_ne_zero.2 hOd.prime.ne_zero
  have vl := hOd.vl
  obtain ⟨b, -, hb⟩ := hOd.zeta.eq_pow_of_pow_eq_one hζ'.pow_eq_one
  have hb0 : (b : ZMod l) ≠ 0 := fun e => by
    obtain ⟨k, rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 e
    rw [pow_mul, hOd.zeta.pow_eq_one, one_pow] at hb
    exact hζ'.ne_one hOd.prime.one_lt hb.symm
  set D : ZMod l := ε * X.val.det with hD
  set d : ℕ := (D / b).val with hd
  have hdc : (d : ZMod l) = D / b := ZMod.natCast_zmod_val _
  set c : Qb := ((y ^ d) ^ l - 1) / l with hc
  set lam : Qb := -2 * y₀ / μ with hlam
  have hcO : c ∈ O := by
    rw [hc, ← pow_mul, mul_comm, pow_mul]
    exact pow_int O hl0 (hyi O hO) d
  have hlamO : lam ∈ O := by
    have h2 : (-2 : Qb) ∈ O := by simp
    refine (O.valuation_le_one_iff _).1 ?_
    rw [hlam, map_div₀, hOd.mu.1, div_one]
    exact (O.valuation_le_one_iff _).2 (mul_mem h2 ((O.valuation_le_one_iff _).1 hOd.y.1))
  have iA : a₂ ∈ O := (O.valuation_le_one_iff _).1 hOd.int.a₂
  have iB : a₄ ∈ O := (O.valuation_le_one_iff _).1 hOd.int.a₄
  have iX : x₀ ∈ O := (O.valuation_le_one_iff _).1 hOd.x.1
  have fA : ∀ g ∈ loc F P, g a₂ = a₂ := fun g hg => apply_eq_self_of_mem_gal₂ hg.2 ha₂
  have fB : ∀ g ∈ loc F P, g a₄ = a₄ := fun g hg => apply_eq_self_of_mem_gal₂ hg.2 ha₄
  have fX : ∀ g ∈ loc F P, g x₀ = x₀ := fun g hg => apply_eq_self_of_mem_gal₂ (hloc hg) hx
  have fY : ∀ g ∈ loc F P, g y₀ = y₀ := fun g hg => apply_eq_self_of_mem_gal₂ (hloc hg) hy
  have fM : ∀ g ∈ loc F P, g μ = μ := fun g hg => apply_eq_self_of_mem_gal₂ (hloc hg) hμ
  have fYl : ∀ g ∈ loc F P, g ((y ^ d) ^ l) = (y ^ d) ^ l := fun g hg => by
    rw [← pow_mul, mul_comm, pow_mul, map_pow, hyf g hg]
  have uns := (unr.2.1 P O hP hO).2
  have small : ∀ z : Qb, (∀ g ∈ loc F P, g z = z) → O.valuation z < 1 → O.valuation z ≤ O.valuation (l : Qb) :=
    fun z hz hv => uns.2 l hOd.prime hlP z (fun g hg => hz g ⟨Ine_le_Dec P hg, hUF P hP hlP hg⟩) hv
  have e0 : (fam l a₂ a₄ x₀).coeff 0 = ((cv a₂ a₄).preΨ' l).eval x₀ := by
    rw [coeff_zero_eq_eval_zero, fam_eval, add_zero]
  have h0 : O.valuation ((fam l a₂ a₄ x₀).coeff 0) ≤ O.valuation (l : Qb) := by
    refine small _ (fun g hg => ?_) (by rw [e0]; exact hOd.x.2)
    have := fam_map (g : Qb →+* Qb) l a₂ a₄ x₀ 0
    simpa [fA g hg, fB g hg, fX g hg] using this
  have ht := tt_int hl0 iA iB iX hlamO hcO h0 h1
  refine ⟨tt l a₂ a₄ x₀ lam c, ht, fun g hg => tt_fix (g : Qb →+* Qb) (fA g hg) (fB g hg) (fX g hg) ?_ ?_,
    fun s hsF hs β hβ hg => ?_⟩
  · change g lam = lam
    simp [hlam, map_div₀, fY g hg, fM g hg, map_ofNat g 2]
  · change g c = c
    simp [hc, map_div₀, fYl g hg]
  have hsO : s ∈ O := (O.valuation_le_one_iff _).1 (S.le_of O ((O.valuation_le_one_iff _).2 ht) hs)
  have hls : O.valuation (a₄ + l * s - a₄) < 1 := by
    rw [add_sub_cancel_left, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le vl ((O.valuation_le_one_iff _).2 hsO)
  have hE : OrdinaryReductionData l O ζ μ x₀ y₀ (cv a₂ (a₄ + l * s)) := S.Od_congr_of_coeff_valuation_lt_one hOd (by simp) hls
  have hmem : a₄ + l * s ∈ F := add_mem ha₄ (mul_mem (natCast_mem F l) hsF)
  have hEO : IsEllipticCurveOver F (cv a₂ (a₄ + l * s)) := ⟨hF, F.zero_mem, ha₂, F.zero_mem, hmem, F.zero_mem, fun e => by
    have := hE.int.Δ
    simp [e] at this⟩
  obtain ⟨T, Q, hT, hQ, hact⟩ := krasner_step l O ζ μ x₀ y₀ _ (loc F P) (y ^ d) hE
    (fun g hg => ⟨uns.1 g hg.1, apply_eq_self_of_mem_gal₂ hg.2 ha₂, apply_eq_self_of_mem_gal₂ hg.2 hmem, fM g hg, fX g hg, fY g hg, fYl g hg⟩) small
    ((O.valuation_le_one_iff _).2 hcO) (krasner_condition_valuation_lt_one hl0 vl iA iB iX hlamO hcO hsO h1 hs)
  obtain ⟨g₀, e1, e2, hsq⟩ := hg T Q hT hQ
  have hdet : g₀.det ≠ 0 := by
    obtain ⟨⟨g, gd, gT, gQ⟩, -, h3⟩ := S.loc n hE β hβ
    obtain ⟨g', f1, f2, f3⟩ := h3 g gT gQ T Q hT hQ
    rw [mat_cols hβ.1 (e1.trans f1.symm) (e2.trans f2.symm), f3]
    exact gd
  refine seq_of (X := X) (ε := ε) hdet hsq fun σ hσ => ?_
  obtain ⟨κ, k1, k2⟩ := hyk σ hσ
  refine ⟨(TotallyRealModularity.eb l σ).val, κ, b * κ * d, ?_, ?_, ?_⟩
  · rw [k2, ZMod.natCast_zmod_val]
  · push_cast
    rw [hdc, ← hD]
    field_simp
  · refine equivariant_upperTriangular_matrix ((EllipticTateModule.L.existenceProperty F _ hEO).1 σ hσ.2) ?_ ?_
    · rw [e1]
      exact (hact σ hσ).1 _ (cyc_pow σ hOd.zeta.pow_eq_one)
    · rw [e1, e2]
      refine (hact σ hσ).2 _ ?_
      rw [map_pow, k1, ← hb, mul_pow, ← pow_mul, ← pow_mul, mul_assoc]
end TotallyRealModularity.P.E
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve
open EllipticTateModule (Pt IsIntegralUnitDiscriminant IsValuationRingOf IsEllipticCurveOver GoodAt)
open MoretBaillyTheory (IsTorsionBasis₂ SEq)
open MoretBaillyTheory.WeierstrassNormalFormTorsion (apply_eq_self_of_mem_gal₂)
noncomputable section
namespace TotallyRealModularity.P
namespace E
abbrev PlacesOverResidualPrime (l : ℕ) (S : Finset (Ideal Zb)) : Type := {P : Ideal Zb // P ∈ S ∧ (l : Zb) ∈ P}

instance (l : ℕ) (S : Finset (Ideal Zb)) : Finite (PlacesOverResidualPrime l S) :=
  Finite.of_injective (fun i : PlacesOverResidualPrime l S => (⟨i.1, i.2.1⟩ : S)) fun _ _ h => Subtype.ext (congrArg (fun x : S => x.1) h)
end E
open E

theorem globOf (n : Nrm) : GlobOf := by
  intro dat unr krasner_step sgn redi l _ h5
  have hp : l.Prime := Fact.out
  obtain ⟨N, fd, un, hN⟩ := dat l hp h5
  refine ⟨N, fd, un, fun F r S hTR hUF hS1 hex hS => ?_⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have hI : ∀ i : PlacesOverResidualPrime l S, i.1.IsMaximal ∧ AutomorphyLiftingStatement.loc F i.1 ≤ Gal N ∧ TotallyRealModularity.Peu F i.1 r := fun i => by
    obtain ⟨h, h'⟩ := hS i.1 i.2.1
    rcases h' with h' | h'
    · exact ⟨h, h'.2⟩
    · exact absurd i.2.2 h'.1
  choose O hO using fun i : PlacesOverResidualPrime l S => unr.1 i.1 (hI i).1
  choose a4 ha4 μ hμ x0 hx0 y0 hy0 hOd hu using fun i : PlacesOverResidualPrime l S => hN i.1 (O i) ζ (hI i).1 i.2.2 (hO i) hζ
  obtain ⟨a₂, ha₂, h2⟩ := unr.2.2 F S (fun P => if (l : Zb) ∈ P then 1 else 0) hTR
    (fun P hP => ⟨(hS P hP).1, fun g _ => by split_ifs <;> simp⟩) hS1
  obtain ⟨a₄, ha₄, h4⟩ := unr.2.2 F S (fun P => if h : P ∈ S ∧ (l : Zb) ∈ P then a4 ⟨P, h⟩ else -1) hTR
    (fun P hP => ⟨(hS P hP).1, fun g hg => by
      split_ifs with h
      · exact apply_eq_self_of_mem_gal₂ ((hI ⟨P, h⟩).2.1 hg) (ha4 _)
      · simp⟩) hS1
  have e2 : ∀ i : PlacesOverResidualPrime l S, (O i).valuation (a₂ - 1) < 1 := fun i => by
    have := h2 i.1 i.2.1 _ (hO i)
    rwa [if_pos i.2.2] at this
  have e4 : ∀ i : PlacesOverResidualPrime l S, (O i).valuation (a₄ - a4 i) < 1 := fun i => by
    have := h4 i.1 i.2.1 _ (hO i)
    rwa [dif_pos i.2] at this
  have hOd' : ∀ i, OrdinaryReductionData l (O i) ζ (μ i) (x0 i) (y0 i) (cv a₂ a₄) := fun i => TotallyRealModularity.P.S.Od_congr_of_coeff_valuation_lt_one (hOd i) (e2 i) (e4 i)
  have hu' : ∀ i, (O i).valuation ((fam l a₂ a₄ (x0 i)).coeff 1) = 1 := fun i =>
    TotallyRealModularity.P.S.one_of _ (hu i) (fam_congr (by simp) ((O i).mem_of_valuation_le_one _ (hOd i).int.a₄)
      ((O i).mem_of_valuation_le_one _ (hOd i).x.1) (e2 i) (e4 i) 1)
  obtain ⟨ε, hε⟩ := sgn l ζ a₂ a₄ (PlacesOverResidualPrime l S) O μ x0 y0 hOd'
  choose t ht tfix tkey using fun i : PlacesOverResidualPrime l S => key (ε := ε i) n unr krasner_step hTR.1 hUF (hI i).1 i.2.2 (hO i) (hI i).2.1 (hI i).2.2
    ha₂ ha₄ (hμ i) (hx0 i) (hy0 i) (hOd' i) (hu' i)
  obtain ⟨s, hs, h3⟩ := unr.2.2 F S (fun P => if h : P ∈ S ∧ (l : Zb) ∈ P then t ⟨P, h⟩ else 0) hTR
    (fun P hP => ⟨(hS P hP).1, fun g hg => by
      split_ifs with h
      · exact tfix _ g hg
      · simp⟩) hS1
  have e3 : ∀ i : PlacesOverResidualPrime l S, (O i).valuation (s - t i) < 1 := fun i => by
    have := h3 i.1 i.2.1 _ (hO i)
    rwa [dif_pos i.2] at this
  have sO : ∀ i, s ∈ O i := fun i =>
    (O i).mem_of_valuation_le_one _ (TotallyRealModularity.P.S.le_of (O i) (((O i).valuation_le_one_iff _).2 (ht i)) (e3 i))
  have hE : ∀ i, OrdinaryReductionData l (O i) ζ (μ i) (x0 i) (y0 i) (cv a₂ (a₄ + l * s)) := fun i =>
    TotallyRealModularity.P.S.Od_congr_of_coeff_valuation_lt_one (hOd' i) (by simp) (by
      rw [add_sub_cancel_left, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hOd' i).vl (((O i).valuation_le_one_iff _).2 (sO i)))
  obtain ⟨P₀, hP₀, hl₀⟩ := hex
  have hΔ : (cv a₂ (a₄ + l * s)).Δ ≠ 0 := fun e => by
    have := (hE ⟨P₀, hP₀, hl₀⟩).int.Δ
    simp [e] at this
  obtain ⟨β, hβ, hβ'⟩ := hε s hp sO hΔ
  have hmem : a₄ + l * s ∈ F := add_mem ha₄ (mul_mem (natCast_mem F l) hs)
  have hov : IsEllipticCurveOver F (cv a₂ (a₄ + l * s)) := ⟨hTR.1, F.zero_mem, ha₂, F.zero_mem, hmem, F.zero_mem, hΔ⟩
  refine ⟨_, β, hov, rfl, rfl, hβ, fun P hP => ?_⟩
  by_cases hl : (l : Zb) ∈ P
  · exact ⟨good_of (hO ⟨P, hP, hl⟩) (hE ⟨P, hP, hl⟩).int, tkey ⟨P, hP, hl⟩ s hs (e3 _) β hβ (hβ' _)⟩
  · obtain ⟨hmax, h'⟩ := hS P hP
    rcases h' with h' | ⟨-, h2P, hiso, descentField1⟩
    · exact absurd h'.1 hl
    obtain ⟨Op, hOp⟩ := unr.1 P hmax
    have f2 := h2 P hP Op hOp
    have f4 := h4 P hP Op hOp
    have f3 := h3 P hP Op hOp
    rw [if_neg hl, sub_zero] at f2
    rw [dif_neg fun h => hl h.2, sub_neg_eq_add] at f4
    rw [dif_neg fun h => hl h.2, sub_zero] at f3
    have f5 : Op.valuation (a₄ + l * s + 1) < 1 := by
      rw [add_right_comm]
      refine Valuation.map_add_lt _ f4 ?_
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (nat_mem Op l) zero_le f3
    obtain ⟨hint, hseq⟩ := redi l F P Op _ r (by omega) hmax hl h2P hOp hov rfl f2 f5 hiso descentField1
    exact ⟨good_of hOp hint, hseq β hβ⟩
end TotallyRealModularity.P
end
end
