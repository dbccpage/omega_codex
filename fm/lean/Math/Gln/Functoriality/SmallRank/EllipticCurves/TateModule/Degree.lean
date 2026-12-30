import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace EndomorphismDegreeForm
variable {K : Type} [Field K] {W : WeierstrassCurve K} (D : CurveFunctionField W)

theorem fs5 {ι : Type} (a b c d e : ι → ℤ) (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite) (hc : (Function.support c).Finite)
    (hd : (Function.support d).Finite) (he : (Function.support e).Finite)
    (h : ∀ i, a i + b i + c i = 2 * d i + 2 * e i) :
    ∑ᶠ i, a i + ∑ᶠ i, b i + ∑ᶠ i, c i = 2 * ∑ᶠ i, d i + 2 * ∑ᶠ i, e i := by
  set s := ha.toFinset ∪ hb.toFinset ∪ hc.toFinset ∪ hd.toFinset ∪ he.toFinset with hs
  have sub : ∀ f : ι → ℤ, ∀ hf : (Function.support f).Finite, hf.toFinset ⊆ s →
      ∑ᶠ i, f i = ∑ i ∈ s, f i := fun f hf h =>
    finsum_eq_sum_of_support_subset f fun x hx => h (by simpa using hx)
  rw [sub a ha (by intro x; simp only [hs, Finset.mem_union]; tauto),
    sub b hb (by intro x; simp only [hs, Finset.mem_union]; tauto),
    sub c hc (by intro x; simp only [hs, Finset.mem_union]; tauto),
    sub d hd (by intro x; simp only [hs, Finset.mem_union]; tauto),
    sub e he (by intro x; simp only [hs, Finset.mem_union]; tauto),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

theorem degree_nonneg₂ (φ : Pt (W.map D.j)) : 0 ≤ D.dg φ := finsum_nonneg (posLog_valuation_xCoord_nonneg D φ)

theorem para (hL : T.LocalParallelogramLaw) (hΔ : W.Δ ≠ 0) (φ ψ : Pt (W.map D.j)) :
    D.dg (φ + ψ) + D.dg (φ - ψ) = 2 * D.dg φ + 2 * D.dg ψ := by
  have hΔ' : (W.map D.j).Δ ≠ 0 := by rw [W.map_Δ]; exact (map_ne_zero _).2 hΔ
  obtain ⟨t, ht, -, h⟩ := hL D.L (W.map D.j) φ ψ hΔ'
  have n : ∀ (P : Pt (W.map D.j)) i, LocalNaiveHeight (D.v i) P ≠ 0 := fun P i =>
    (zero_lt_one.trans_le (one_le_Hv _ P)).ne'
  have loc : ∀ i, lg D (φ + ψ) i + lg D (φ - ψ) i + WithZero.log (D.v i t) =
      2 * lg D φ i + 2 * lg D ψ i := by
    intro i
    have e := congrArg WithZero.log (h Z0 (D.v i) (gd D hΔ i).int)
    have ht' : D.v i t ≠ 0 := (D.v i).ne_zero_iff.2 ht
    rw [WithZero.log_mul (mul_ne_zero (n _ _) (n _ _)) ht', WithZero.log_mul (n _ _) (n _ _),
      WithZero.log_mul (pow_ne_zero _ (n _ _)) (pow_ne_zero _ (n _ _)), WithZero.log_pow,
      WithZero.log_pow] at e
    simpa using e
  have hs : (Function.support fun i => WithZero.log (D.v i t)).Finite :=
    (D.fin t ht).subset fun i hi hv => hi (by simp [hv])
  have := fs5 _ _ _ _ _ (posLog_valuation_xCoord_support_finite D (φ + ψ)) (posLog_valuation_xCoord_support_finite D (φ - ψ)) hs (posLog_valuation_xCoord_support_finite D φ) (posLog_valuation_xCoord_support_finite D ψ) loc
  rw [D.prod t ht, add_zero] at this
  exact this

theorem degree_const₂ (hP : T.PointMapAdditive) (R : Pt W) : D.dg (D.c R) = 0 := by
  have : ∀ i, lg D (D.c R) i = 0 := fun i => posLog_valuation_xCoord_eq_zero D (by
    rw [show xc (D.c R) = D.j (xc R) from ((hP K D.L W).1 D.j _ rfl).2.2 R]
    exact not_lt.2 (D.cst i _).1)
  exact finsum_eq_zero_of_forall_eq_zero this

def cH (hP : T.PointMapAdditive) : Pt W →+ Pt (W.map D.j) :=
  AddMonoidHom.mk' D.c ((hP K D.L W).1 D.j _ rfl).2.1

theorem dg_add_c_eq_dg (hP : T.PointMapAdditive) (hL : T.LocalParallelogramLaw) (hΔ : W.Δ ≠ 0) (φ : Pt (W.map D.j)) (R : Pt W) :
    D.dg (φ + D.c R) = D.dg φ :=
  quad_rad D.dg (degree_nonneg₂ D) (para D hL hΔ) _ (degree_const₂ D hP R) φ

theorem dg_sub_c_eq_dg (hP : T.PointMapAdditive) (hL : T.LocalParallelogramLaw) (hΔ : W.Δ ≠ 0) (φ : Pt (W.map D.j)) (R : Pt W) :
    D.dg (φ - D.c R) = D.dg φ := by
  have : D.c (-R) = -D.c R := (cH D hP).map_neg R
  rw [sub_eq_add_neg, ← this, dg_add_c_eq_dg D hP hL hΔ]

theorem g_ne (hP : T.PointMapAdditive) (R : Pt W) : D.g ≠ D.c R := fun h => by
  have h2 : D.dg D.g = 2 := D.two
  rw [h, degree_const₂ D hP] at h2
  omega

theorem key (hP : T.PointMapAdditive) (hL : T.LocalParallelogramLaw) (hR : T.ReductionIsHom) (hΔ : W.Δ ≠ 0) (R : Pt W) :
    ∃ i₀, lg D (D.g - D.c R) i₀ = 2 ∧ ∀ k, D.ev k D.g = R ↔ k = i₀ := by
  have hφ : D.g - D.c R ≠ 0 := sub_ne_zero.2 (g_ne D hP R)
  have h2 : D.dg (D.g - D.c R) = 2 := by rw [dg_sub_c_eq_dg D hP hL hΔ]; exact D.two
  obtain ⟨i, hi, hk⟩ := uniq (lg D (D.g - D.c R)) (posLog_valuation_xCoord_support_finite D _) (posLog_valuation_xCoord_nonneg D _) h2 (fun i hi => by
    by_contra hc
    exact hi (posLog_valuation_xCoord_eq_zero D (mt (two_le_lg_iff_one_lt_valuation_xc D hΔ i _).2 hc)))
  have hev : ∀ k, D.ev k D.g = R ↔ 2 ≤ lg D (D.g - D.c R) k := by
    intro k
    rw [two_le_lg_iff_one_lt_valuation_xc D hΔ, ← ev_zero_iff D hR hΔ k hφ]
    have := (hR D.L K Z0 (D.v k) (D.π k) (W.map D.j) W (gd D hΔ k)).2.1 (D.g - D.c R) (D.c R)
    rw [sub_add_cancel] at this
    have e : D.ev k D.g = D.ev k (D.g - D.c R) + R := by
      have e2 := ev_c D hR hΔ k R
      simp only [CurveFunctionField.ev] at e2 ⊢
      rw [this, e2]
    rw [e]
    simp
  refine ⟨i, hi, fun k => ?_⟩
  rw [hev]
  constructor
  · intro h
    by_contra hc
    rw [hk k hc] at h
    omega
  · rintro rfl
    omega

end EndomorphismDegreeForm

open EndomorphismDegreeForm in
theorem deg (hP : T.PointMapAdditive) (hL : T.LocalParallelogramLaw) (hR : T.ReductionIsHom) : T.DegreeIsQuadraticForm := by
  intro K _ W D hΔ
  refine ⟨gd D hΔ, ev_c D hR hΔ, para D hL hΔ, degree_nonneg₂ D, dg_add_c_eq_dg D hP hL hΔ, ?_, ?_, ?_,
    g_ne D hP, ?_, const_of D⟩
  · intro φ h0
    have hz : ∀ i, ¬ 1 < D.v i (xc φ) := by
      intro i h
      have h1 := two_le_posLog_valuation_xCoord D hΔ i h
      have h2 := single_le_finsum i (posLog_valuation_xCoord_support_finite D φ) (posLog_valuation_xCoord_nonneg D φ)
      have h3 : ∑ᶠ i, lg D φ i = 0 := h0
      omega
    rcases φ with _ | ⟨x, y, hn⟩
    · exact ⟨0, ((cH D hP).map_zero).symm⟩
    · obtain ⟨a, rfl⟩ := const_of D x fun i => not_lt.1 (hz i)
      obtain ⟨b, rfl⟩ := const_of D y fun i =>
        ((hR D.L K Z0 (D.v i) (D.π i) (W.map D.j) W (gd D hΔ i)).2.2.2.1 _ _ hn
          (not_lt.1 (hz i))).1
      exact ⟨.some a b ((map_nonsingular _ D.j.injective a b).1 hn), (c_some D _).symm⟩
  · intro φ hφ
    refine ⟨(posLog_valuation_xCoord_support_finite D φ).subset fun i hi h => ?_, fun i => ⟨?_, fun h => ?_⟩⟩
    · have := two_le_posLog_valuation_xCoord D hΔ i ((ev_zero_iff D hR hΔ i hφ).1 hi)
      have h' : lg D φ i = 0 := h
      omega
    · exact (ev_zero_iff D hR hΔ i hφ).trans (two_le_lg_iff_one_lt_valuation_xc D hΔ i φ).symm
    · exact max_eq_left (not_lt.1 (mt (ev_zero_iff D hR hΔ i hφ).2 h))
  · refine ⟨fun a b hab => ?_, fun R => ?_⟩
    · obtain ⟨i, -, h⟩ := key D hP hL hR hΔ (D.ev a D.g)
      exact ((h a).1 rfl).trans ((h b).1 hab.symm).symm
    · obtain ⟨i, -, h⟩ := key D hP hL hR hΔ R
      exact ⟨i, (h i).2 rfl⟩
  · intro i
    obtain ⟨k, h2, h⟩ := key D hP hL hR hΔ (D.ev i D.g)
    have hk := (h i).1 rfl
    subst hk
    exact h2

end EllipticTateModule
