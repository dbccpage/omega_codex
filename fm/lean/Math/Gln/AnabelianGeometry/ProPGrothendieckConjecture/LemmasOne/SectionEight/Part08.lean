import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.ParameterNorm
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.TailProducts
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.Part01

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels WeierstrassCurve.Affine ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val Ac)
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
theorem exists_pullback_of_orders (E : El P b a ε) (S : Sv P r) {x' y' : S.K} {e : Fin (r + 1) → ℕ} (hSh : IsModelMapWithOrders E S x' y' e) : ∃ J', Up E S x' y' e J' := by
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  obtain ⟨hla1, hla2⟩ := norm_lift_parameter_eq_one E
  obtain ⟨hxA, hyA, hnx, hny, hEq, hco⟩ := hSh
  have h2 : ‖(2 : ℂ_[l])‖ = 1 := norm_two_eq_one_of_residue_ne_zero b (E.ok.2.1.1.1)
  obtain ⟨φ, hφ1, hφ2⟩ := (chord_map_of_two_translations exists_generic_translation) r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C E.la.1 x' y' e ρ inferInstance hρ0 hρ1 h2 hla1 hla2 hxA hyA hnx hny hEq
    (fun j n hn => norm_le_rho_of_norm_lt_one P _ ((hco j).1 n).1 (((hco j).1 n).2.2.1 hn))
    (fun j n hn => norm_le_rho_of_norm_lt_one P _ ((hco j).1 n).2.1 (((hco j).1 n).2.2.2 hn))
    (fun j hj => (hco j).2 hj)
  exact exists_linearMap_up hN2 hN4 E S x' y' e ρ hρ0 hρ1 φ hφ1 hφ2
theorem exists_orders_of_legendre_equation (E : El P b a ε) (S : Sv P r) {x y : S.K} (hxA : x ∈ S.C.A) (hyA : y ∈ S.C.A) (hx : S.CoverSeriesCondition x) (hy : S.CoverSeriesCondition y) (h : y ^ 2 = x * (x - 1) * (x - S.C.c E.la.1)) : ∃ e, IsModelMapWithOrders E S x y e := by
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  choose e he using fun j => exists_pole_order_on_disc S.C.toLr ρ hρ0 hρ1 E.la.1 (norm_lift_parameter_eq_one E).1.le x y hx.1 hy.1 j
    (fun n h => norm_le_rho_of_norm_lt_one P _ (hx.2 j n) h) (fun n h => norm_le_rho_of_norm_lt_one P _ (hy.2 j n) h) (fun n => by
      rw [map_one, ← sq, h, sub_self, map_zero]; simpa using hρ0)
  exact ⟨e, hxA, hyA, hx.1, hy.1, h, fun j => ⟨fun n => ⟨hx.2 j n, hy.2 j n, (he j).1 n, (he j).2.1 n⟩, (he j).2.2⟩⟩
variable {F : Type} [Field F] [Algebra Ω F] {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
theorem finite_values_at_chart_poles (M : GaussModel b F) (x0 : F) : {c : κ | ∃ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 ∧ Val w.2 (M.red w.1 x0) c}.Finite := by
  have hWf : ∀ i, {W : HPlace κ (M.Fb i) | M.red i M.t ∉ W.1}.Finite := fun i => APEv.pole_fin (M.rd i).1 _
  refine (Set.finite_iUnion fun i => (hWf i).biUnion fun W _ => (show {c : κ | Val W (M.red i x0) c}.Subsingleton from fun c hc d hd => APEv.val_unique hc hd).finite).subset ?_
  rintro c ⟨⟨i, W⟩, h1, h2⟩
  exact Set.mem_iUnion.2 ⟨i, Set.mem_biUnion h1 h2⟩
theorem exists_close_to_constant_coeff_residue_is_value {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) {x0 : F} (hV : ∀ i, x0 ∈ M.V i) (hk : ∀ j n, S.C.co (X.ex x0) j n ∈ k.1) {x : S.K} (hd : ‖x - X.ex x0‖ ≤ ρ) (j : Fin (r + 1)) (hn : ∀ n < (0 : ℤ), ‖S.C.co x j n‖ < 1) :
    ∃ c : b.O, ‖S.C.co x j 0 - b.j c‖ < 1 ∧ b.r c ∈ {c : κ | ∃ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 ∧ Val w.2 (M.red w.1 x0) c} := by
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hdc : ∀ n, ‖S.C.co x j n - S.C.co (X.ex x0) j n‖ ≤ ρ := fun n => by
    have := norm_laurent_coeff_le_norm S.C.toLr (x - X.ex x0) j n
    rw [map_sub, Pi.sub_apply, Pi.sub_apply] at this
    exact this.trans hd
  have hn0 : ‖S.C.co (X.ex x0) j 0‖ ≤ 1 := ((X.xp.2.2 x0).2.2.2 j).1.1 (hV _) 0
  have halg : IsAlgebraic ℚ_[l] (S.C.co (X.ex x0) j 0) := by
    have := k.2
    have hA : Algebra.IsAlgebraic ℚ_[l] k.1 := Algebra.IsAlgebraic.of_finite ℚ_[l] k.1
    exact (IntermediateField.isAlgebraic_iff (x := (⟨_, hk j 0⟩ : k.1))).1 (hA.isAlgebraic _)
  obtain ⟨c', hc'⟩ := (b.ok.2.2.2 _).2 halg
  have hc'O : c' ∈ b.O := (b.ok.2.2.1 c').2 (by rw [hc']; exact hn0)
  refine ⟨⟨c', hc'O⟩, ?_, X.w j, (X.pl.2.2.2.1 _).2 ⟨j, rfl⟩, ?_⟩
  · show ‖S.C.co x j 0 - b.j c'‖ < 1
    rw [hc']; exact lt_of_le_of_lt (hdc 0) hρ1
  refine (((X.xp.2.2 x0).2.2.2 j).2.2 (hV _) ⟨c', hc'O⟩).2 ⟨?_, fun n h => ?_⟩
  · show ‖S.C.co (X.ex x0) j 0 - b.j c'‖ < 1
    rw [hc', sub_self, norm_zero]; exact one_pos
  have e : S.C.co (X.ex x0) j n = S.C.co x j n + -(S.C.co x j n - S.C.co (X.ex x0) j n) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hn n h) (by rw [norm_neg]; exact lt_of_le_of_lt (hdc n) hρ1))
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_term_common_lift : ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k₀ : FinitePadicSubfield l) τ (a : κ) ε v (Xs : Set κ), Ac b.j k₀ τ → Xs.Finite → M.IsModelMapAvoiding a v Xs →
    ∃ (Xo : Set κ) (k₁ : FinitePadicSubfield l), Xo.Finite ∧ ∀ (k : FinitePadicSubfield l) (ρ : ℝ) (f r : ℕ) (R : Type) [NormedCommRing R] (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) (E : El P b a ε) (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C), k₁.1 ≤ k.1 →
    ∃ (p0 : S.K × S.K) (e0 : Fin (r + 1) → ℕ), IsModelMapWithOrders E S p0.1 p0.2 e0 ∧ Un ⊤ p0.2 ∧
      (∃ x ∈ IntegralOverChart b M.t, ∃ y ∈ IntegralOverChart b M.t, (∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y) ∧ (∀ i, M.LiftsAffineCoordinates a i (v i) x y) ∧ ‖p0.1 - X.ex x‖ ≤ ρ ∧ ‖p0.2 - X.ex y‖ ≤ ρ) ∧
      (∀ j, e0 j = 0 → ∃ c : b.O, ‖S.C.co p0.1 j 0 - b.j c‖ < 1 ∧ b.r c ∈ Xo) ∧
      ∀ (r' : ℕ) (S' : Sv P r') x y e (J : Fin M.n → CoverHom E S) J', IsModelMapWithOrders E S' x y e → Up E S' x y e J' →
        (∀ j, e j = 0 → ∃ c : b.O, ‖S'.C.co x j 0 - b.j c‖ < 1 ∧ b.r c ∈ Xs) → (∀ i, IsInducedByPoint X E i (v i) (J i)) → ∃ T : Tm E S S', T.p 0 = p0 ∧ T.x = x ∧ T.y = y ∧ T.ComputesComposite (∑ i, J i) J' := by
  intro l _ Ω κ F _ _ _ _ b M k₀ τ a ε v Xs hAc hXs hMp
  have hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄ := hSd_Ax
  by_cases hGd : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w
  swap
  · refine ⟨∅, k₀, Set.finite_empty, fun k ρ f r R _ P E S X _ => absurd ?_ hGd⟩
    intro w hw
    obtain ⟨j, rfl⟩ := (X.pl.2.2.2.1 w).1 hw
    exact (X.pl.2.2.2.2 j).1
  by_cases hS : IsSupersingularParameter l ε a
  swap
  · exact ⟨∅, k₀, Set.finite_empty, fun k ρ f r R _ P E S X _ => absurd E.ok.2.1 hS⟩
  by_cases hTe : ∃ c0 : b.O, b.r c0 = a ∧ b.j c0 ^ l ^ 2 = b.j c0
  swap
  · refine ⟨∅, k₀, Set.finite_empty, fun k ρ f r R _ P E S X _ => absurd ?_ hTe⟩
    obtain ⟨c, hc1, hc2, hc3⟩ := exists_integral_lift_la_pow_eq_self E
    exact ⟨c, hc2, by rw [hc1]; exact hc3⟩
  obtain ⟨c0, hc0r, hc0l⟩ := hTe
  obtain ⟨xc, yc, hcn, hxc, hyc, hU⟩ := existsConstantPointRegularLifts_holds hM1 hM3 l Ω κ F b M a ε v Xs hS hXs hMp hGd
  choose xs hxsV ys hysV hrest using hU
  obtain ⟨x0, hx0, y0, hy0, hMb⟩ := hMp
  haveI hΩ : IsAlgClosed Ω := LtL_algClosed b
  have hrd : ∀ d : b.O, ‖b.j d‖ < 1 → b.r d = 0 := fun d hd => by
    by_contra h
    haveI : IsLocalHom b.r := b.ok.1.2.2
    have hu : IsUnit d := isUnit_of_map_unit b.r d (Ne.isUnit h)
    obtain ⟨d', hd'⟩ := hu.exists_right_inv
    have h1 : ‖b.j d‖ * ‖b.j d'‖ = 1 := by
      have e : (d : Ω) * d' = 1 := by simpa using congrArg Subtype.val hd'
      rw [← norm_mul, ← map_mul, e, map_one, norm_one]
    have h2 : ‖b.j d'‖ ≤ 1 := (b.ok.2.2.1 d').1 d'.2
    nlinarith [norm_nonneg (b.j d), norm_nonneg (b.j d')]
  obtain ⟨cx, hcx⟩ := b.ok.2.1 xc
  have hfO : (cx : Ω) * ((cx : Ω) - 1) * ((cx : Ω) - c0) ∈ b.O :=
    mul_mem (mul_mem cx.2 (sub_mem cx.2 (one_mem _))) (sub_mem cx.2 c0.2)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ((cx : Ω) * ((cx : Ω) - 1) * ((cx : Ω) - c0)) (by norm_num : 0 < 2)
  have htO : t ∈ b.O := by
    have h1 : ‖b.j t‖ ^ 2 ≤ 1 := by rw [← norm_pow, ← map_pow, ht]; exact (b.ok.2.2.1 _).1 hfO
    exact (b.ok.2.2.1 t).2 (by nlinarith [norm_nonneg (b.j t)])
  have hrt : b.r ⟨t, htO⟩ ^ 2 = yc ^ 2 := by
    have e : (⟨t, htO⟩ : b.O) ^ 2 = cx * (cx - 1) * (cx - c0) := Subtype.ext (by simpa using ht)
    rw [← map_pow, e, map_mul, map_mul, map_sub, map_sub, map_one, hcx, hc0r]
    exact (((PadicSections.G.LegendreNegation.legendre_nonsingular_iff a xc yc).1 hcn).1).symm
  obtain ⟨cy, hcy, hcy2⟩ : ∃ cy : b.O, b.r cy = yc ∧ (cy : Ω) ^ 2 = cx * (cx - 1) * (cx - c0) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hrt with h | h
    · exact ⟨⟨t, htO⟩, h, ht⟩
    · exact ⟨-⟨t, htO⟩, by rw [map_neg, h, neg_neg], by push_cast; rw [neg_sq]; exact ht⟩
  let z : Option (Fin M.n) × Fin 2 → F := fun p => match p with
    | (none, 0) => x0 | (none, 1) => y0 | (some i, 0) => xs i | (some i, 1) => ys i
  obtain ⟨k₂, hk₂⟩ := exists_field_forall_of_eventually (ι := Option (Fin M.n) × Fin 2) (fun p σ => (τ σ).σ (z p) = z p) fun p => hAc.smooth₅ (z p)
  obtain ⟨k₃, hk₃a, hk₃⟩ := Q.exists_finiteExtension_mem_of_isAlgebraic₂ k₂ ((b.ok.2.2.2 (b.j cx)).1 ⟨cx, rfl⟩)
  obtain ⟨k₁, hk₁a, hk₁⟩ := Q.exists_finiteExtension_mem_of_isAlgebraic₂ k₃ ((b.ok.2.2.2 (b.j cy)).1 ⟨cy, rfl⟩)
  refine ⟨_, k₁, finite_values_at_chart_poles M x0, fun k ρ f r R _ P E S X hk => ?_⟩
  have hk2 : k₂.1 ≤ k.1 := hk₃a.trans (hk₁a.trans hk)
  have hσ : ∀ σ, IsIsometryFixingField k σ → ∀ p, (τ σ).σ (z p) = z p := fun σ hσk => hk₂ k hk2 σ hσk
  have hcxk : b.j cx ∈ k.1 := hk (hk₁a hk₃)
  have hcyk : b.j cy ∈ k.1 := hk hk₁
  have hla : (E.la : ℂ_[l]) = b.j c0 := by
    obtain ⟨c, hc1, hc2, hc3⟩ := exists_integral_lift_la_pow_eq_self E
    rw [← hc1]
    exact frobeniusSqFixedLiftUnique_holds l Ω κ b c c0 (hc2.trans hc0r.symm) (by rw [hc1]; exact hc3) hc0l
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hσ0 : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ x0 = x0 ∧ (τ σ).σ y0 = y0 := fun σ h => ⟨hσ σ h (none, 0), hσ σ h (none, 1)⟩
  obtain ⟨xu, yu, hShu, -⟩ := hU8 l f r 0 k ρ R Ω κ P b a ε E S E.toSv
  obtain ⟨p0, hp0x, hp0y, hp0A1, hp0A2, hp0R1, hp0R2, hp0c, hp0U, -⟩ := UnitPerturbationResidue.u7b hM2 hAx hN1 (S' := E.toSv) X v Xs x0 y0 hx0 hy0 hσ0 hMb hShu (fun j hj => by simp at hj)
  obtain ⟨e0, hSh0⟩ := exists_orders_of_legendre_equation E S hp0A1 hp0A2 hp0R1 hp0R2 hp0c
  refine ⟨p0, e0, hSh0, hp0U, ⟨x0, hx0, y0, hy0, hσ0, fun i => (hMb i).1, hp0x, hp0y⟩, fun j hj => ?_, fun r' S' x y e J J' hSh hUp hXe hUc => ?_⟩
  · exact exists_close_to_constant_coeff_residue_is_value X (fun i => (hMb i).1.1) (fun j n => ((UnitPerturbationResidue.res hM2 hAx E X v x0 y0 hx0 hy0 hσ0 fun i => (hMb i).1.2.2).2.2.2.2.1 j n).1) hp0x j
      fun n h => ((hSh0.2.2.2.2.2 j).1 n).2.2.1 (by rw [hj]; simpa using h)
  have hp0e : ∀ j, e j = 0 → Un S.C.A (p0.1 - S.C.c (S'.C.co x j 0)) := by
    obtain ⟨p', hp'x, -, hp'A1, -, -, -, -, -, hp'e⟩ := UnitPerturbationResidue.u7b hM2 hAx hN1 X v Xs x0 y0 hx0 hy0 hσ0 hMb hSh hXe
    intro j hj
    obtain ⟨w, hwA, hw1, hwn⟩ := hp'e j hj
    have hU : IsUltrametricDist S.K := S.C.um.1
    have e1 : p0.1 - S.C.c (S'.C.co x j 0) = (p'.1 - S.C.c (S'.C.co x j 0)) + (p0.1 - p'.1) := by ring
    have e2 : p0.1 - p'.1 = (p0.1 - X.ex x0) + -(p'.1 - X.ex x0) := by ring
    rw [e1]
    exact UnitPerturbationResidue.un_add_of_norm_lt_one₂ hN1 S.C.toCe (Or.inr rfl) hρ1 hwA hw1 hwn (sub_mem hp0A1 hp'A1) (by
      rw [e2]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp0x (by rw [norm_neg]; exact hp'x)))
  have hxt : ∀ j, S'.C.co x j 0 ∈ k.1 := fun j => ((hSh.2.2.2.2.2 j).1 0).1
  obtain ⟨p1, hB1, hB2, hUB, hR1, hR2, hc1, hU1, he1, ⟨w, hw1, hwn⟩, hcl, hpt, hNr⟩ :=
    GluedPointEvaluation.u7a hAx hN1 hL1 (E := E) (S' := S') X v Xs hcn xs ys (fun i => ⟨hxsV i, hysV i, hrest i⟩)
      (fun σ h i => ⟨hσ σ h (some i, 0), hσ σ h (some i, 1)⟩) cx hcx hcxk hxt hXe
  obtain ⟨hch1, hch2⟩ := ChordReduction.u7c hAx E X v x0 y0 xs ys hcn cx cy (fun i => (hMb i).1)
    (fun i => ⟨hxsV i, hysV i, (hrest i).1, (hrest i).2.1⟩)
    (fun σ h => ⟨hσ σ h (none, 0), hσ σ h (none, 1), fun i => ⟨hσ σ h (some i, 0), hσ σ h (some i, 1)⟩⟩)
    ⟨hcx, hcy⟩ ⟨hcxk, hcyk⟩ p0 p1 w ⟨hp0x, hp0y⟩ hcl ⟨hw1, hwn⟩
  have hs1n : ‖b.j cx‖ ≤ 1 := (b.ok.2.2.1 cx).1 cx.2
  have hs2n : ‖b.j cy‖ = 1 := by
    refine le_antisymm ((b.ok.2.2.1 cy).1 cy.2) (not_lt.1 fun h => hyc ?_)
    rw [← hcy]; exact hrd cy h
  have hs2 : b.j cy ≠ 0 := fun h => by rw [h, norm_zero] at hs2n; exact zero_ne_one hs2n
  have hcurve : S.C.c (b.j cy) ^ 2 = S.C.c (b.j cx) * (S.C.c (b.j cx) - 1) * (S.C.c (b.j cx) - S.C.c E.la.1) := by
    have h := congrArg (fun q => S.C.c (b.j q)) hcy2
    simp only [map_pow, map_mul, map_sub, map_one] at h
    rw [hla]; exact h
  have hRc : ∀ s ∈ k.1, ‖s‖ ≤ 1 → S.CoverSeriesCondition (S.C.c s) := fun s hs hn => ⟨by rw [boundedLaurentRing_norm_const]; exact hn, fun j n => by
    rw [S.C.cs]; split_ifs
    · exact hs
    · exact zero_mem _⟩
  have hUc2 : Un ⊤ (S.C.c (b.j cy)) := ⟨S.C.c (b.j cy)⁻¹, Subring.mem_top _,
    by rw [← map_mul, mul_inv_cancel₀ hs2, map_one], by rw [boundedLaurentRing_norm_const, norm_inv, hs2n, inv_one]⟩
  have hUe2 : ∀ j, e j = 0 → Un S.C.B (S.C.c (b.j cx) - S.C.c (S'.C.co x j 0)) := by
    intro j hj
    obtain ⟨c, hc1', hcX⟩ := hXe j hj
    set s := S'.C.co x j 0 with hsdef
    have hsn : ‖s‖ ≤ 1 := (CoefficientGluing₂.norm_coeff_le_norm S'.C.toLr x j 0).trans hSh.2.2.1
    have h1 : ‖b.j cx - s‖ = 1 := by
      refine le_antisymm (by rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hs1n (by rw [norm_neg]; exact hsn))) (not_lt.1 fun hlt => hxc ?_)
      have hlt2 : ‖b.j ((cx : Ω) - (c : Ω))‖ < 1 := by
        rw [map_sub]
        have e : b.j cx - b.j c = (b.j cx - s) + (s - b.j c) := by ring
        rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hlt hc1')
      have e2 : ((cx - c : b.O) : Ω) = (cx : Ω) - c := rfl
      have h := hrd (cx - c) (by rw [e2]; exact hlt2)
      rw [map_sub, sub_eq_zero, hcx] at h
      rw [h]; exact hcX
    have h0 : b.j cx - s ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
    refine ⟨S.C.c (b.j cx - s)⁻¹, GluedPointEvaluation.cover_const_mem_B₂ S _, ?_, by rw [boundedLaurentRing_norm_const, norm_inv, h1, inv_one]⟩
    rw [← map_sub, ← map_mul, mul_inv_cancel₀ h0, map_one]
  set q : Fin M.n → Fin (r + 1) → ℂ_[l] → Pt E.la.1 := fun i j z => if (X.w j).1 = i then GluedPointEvaluation.pointOfSeriesPair E S p1 j z else 0 with hq
  have hNr' : ∀ i, LiftsPointOnDiscs X E i (v i + ct a (-(Point.some xc yc hcn))) (q i) ρ := by
    intro i
    have e : (ct a (-(Point.some xc yc hcn : Pt a)) : PtL a (M.Fb i)) = -ct a (Point.some xc yc hcn) := by
      have h := IntegralElementValues.constPoint_zsmul (L := M.Fb i) (-1) (Point.some xc yc hcn : Pt a)
      simpa using h
    rw [e, ← sub_eq_add_neg]
    exact hNr i
  have hRd : IsReadOnPointsBy E S (∑ i, q i) (∑ i, J i) := GluedLiftFiniteSums.u7d_sum Finset.univ q J fun i _ => hUc i _ _ _ (hNr' i)
  have hCo : ∀ j z, ‖z‖ < 1 → PadicSections.G.LocalCurveModels.HasAffineCoordinates₂ ((∑ i, q i) j z) (S.C.ev p1.1 j z) (S.C.ev p1.2 j z) := by
    intro j z hz
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (X.w j).1]
    · simp only [hq, if_pos rfl]; exact hpt j z hz
    · intro i _ hi; simp only [hq]; rw [if_neg (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Tm.mk x y e ![p0, p1, (S.C.c (b.j cx), S.C.c (b.j cy))] ((p1.2 - S.C.c (b.j cy)) * w)
      ⟨hSh, hp0A1, hp0A2, hB1, hUB, hB2, RingHom.mem_range.2 ⟨_, rfl⟩, RingHom.mem_range.2 ⟨_, rfl⟩⟩ ?_ ?_,
      rfl, rfl, rfl, hUp, ∑ i, q i, hRd, hCo⟩
  · intro i
    fin_cases i
    · exact ⟨hp0R1, hp0R2, hp0c, hp0U, fun j hj => by simpa using hp0e j hj⟩
    · exact ⟨hR1, hR2, hc1, hU1, fun j hj => by simpa using he1 j hj⟩
    · exact ⟨hRc _ hcxk hs1n, hRc _ hcyk hs2n.le, hcurve, hUc2, fun j hj => by simpa using hUe2 j hj⟩
  · refine ⟨⟨w, Subring.mem_top _, hw1, hwn⟩, ?_, hch1, hch2⟩
    show (p1.2 - S.C.c (b.j cy)) * w * (p1.1 - S.C.c (b.j cx)) = p1.2 - S.C.c (b.j cy)
    calc (p1.2 - S.C.c (b.j cy)) * w * (p1.1 - S.C.c (b.j cx)) = (p1.2 - S.C.c (b.j cy)) * ((p1.1 - S.C.c (b.j cx)) * w) := by ring
      _ = p1.2 - S.C.c (b.j cy) := by rw [hw1, mul_one]
end ProPGrothendieck.ProPGrothendieckLemmas
