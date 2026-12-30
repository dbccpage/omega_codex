import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Expansions
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.NormReduction
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace UnitPerturbationResidue

theorem un_add_of_norm_lt_one₂ (hN1 : N1) {K : Type} [NormedCommRing K] (C : Ce K) {T : Subring K} (hT : T = ⊤ ∨ T = C.A)
    {u w d : K} {ρ : ℝ} (hρ : ρ < 1) (hw : w ∈ T) (huw : u * w = 1) (hnw : ‖w‖ ≤ 1) (hd : d ∈ T) (hnd : ‖d‖ ≤ ρ) :
    Un T (u + d) := by
  have h1 := C.um.2.2.1
  have hU : IsUltrametricDist K := C.um.1
  have hq : (u + d) * w = 1 + d * w := by rw [add_mul, huw]
  have hqd : ‖(1 + d * w) - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    calc ‖d * w‖ ≤ ‖d‖ * ‖w‖ := norm_mul_le _ _
      _ ≤ ρ * 1 := mul_le_mul hnd hnw (norm_nonneg _) (le_trans (norm_nonneg _) hnd)
      _ < 1 := by linarith
  obtain ⟨v, hv1, hqv, hvA, -⟩ := (hN1 K C).1 (1 + d * w) hqd
  have hnv : ‖v‖ ≤ 1 := by
    have e : v = 1 + (v - 1) := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (hv1.trans hqd.le))
  refine ⟨w * v, ?_, ?_, ?_⟩
  · rcases hT with rfl | rfl
    · exact Subring.mem_top _
    · exact mul_mem hw (hvA (add_mem (one_mem _) (mul_mem hd hw)))
  · rw [← mul_assoc, hq, hqv]
  · exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg w, norm_nonneg v])


theorem val_uniq {K L : Type} [Field K] [Field L] [Algebra K L] (Q : HPlace K L) {f : L} {c d : K}
    (hc : Q.1.valuation (f - algebraMap K L c) < 1) (hd : Q.1.valuation (f - algebraMap K L d) < 1) : c = d := by
  by_contra hne
  have e : algebraMap K L (c - d) = (f - algebraMap K L d) - (f - algebraMap K L c) := by rw [map_sub]; ring
  have hlt : Q.1.valuation (algebraMap K L (c - d)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hd hc)
  have hu : IsUnit (⟨algebraMap K L (c - d), Q.2.1 _⟩ : Q.1) := by
    refine ⟨⟨⟨_, Q.2.1 (c - d)⟩, ⟨_, Q.2.1 (c - d)⁻¹⟩, ?_, ?_⟩, rfl⟩ <;> ext
    · show algebraMap K L (c - d) * algebraMap K L (c - d)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.2 hne), map_one]
    · show algebraMap K L (c - d)⁻¹ * algebraMap K L (c - d) = 1
      rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hne), map_one]
  have h1 := (Q.1.valuation_eq_one_iff _).1 hu
  rw [h1] at hlt; exact lt_irrefl _ hlt

section V
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem inv_V (M : GaussModel b F) (i : Fin M.n) {g : F} (hg : g ∈ M.V i) (hr : M.red i g ≠ 0) : g ≠ 0 ∧ g⁻¹ ∈ M.V i := by
  have e : M.red i g = M.R i ⟨g, hg⟩ := by simp [GaussModel.red, hg]
  rw [e] at hr
  have := (M.rd i).2.1
  have hu : IsUnit (⟨g, hg⟩ : M.V i) := isUnit_of_map_unit (M.R i) _ (isUnit_iff_ne_zero.2 hr)
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hw' : g * (w : F) = 1 := by
    have := congrArg Subtype.val hw
    exact this
  have hg0 : g ≠ 0 := left_ne_zero_of_mul_eq_one hw'
  refine ⟨hg0, ?_⟩
  rw [inv_eq_of_mul_eq_one_right hw']; exact w.2

end V

section S
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r r' : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ}
  {S : Sv P r} {S' : Sv P r'} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem res (hM2 : M2) (hAx : AxLemma₄) (E : El P b a ε) (X : ModelInDiscsAtInfinity M τ S.C) (v : ∀ i, PtL a (M.Fb i)) (x y : F)
    (hx : x ∈ IntegralOverChart b M.t) (hy : y ∈ IntegralOverChart b M.t) (hσ : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y)
    (hco : ∀ i, HasAffineCoordinates₂ (v i) (M.red i x) (M.red i y)) :
    X.ex x ∈ S.C.A ∧ X.ex y ∈ S.C.A ∧ ‖X.ex x‖ ≤ 1 ∧ ‖X.ex y‖ ≤ 1 ∧
    (∀ j n, S.C.co (X.ex x) j n ∈ k.1 ∧ S.C.co (X.ex y) j n ∈ k.1) ∧
    ‖X.ex y ^ 2 - X.ex x * (X.ex x - 1) * (X.ex x - S.C.c E.la.1)‖ ≤ ρ := by
  have hwt := X.pl.2.2.2.1
  have hxc := X.xp.1
  have hxa := X.xp.2.2
  have hV : ∀ a' ∈ IntegralOverChart b M.t, ∀ i', a' ∈ M.V i' := fun a' ha' i' => mem_part_ring_of_integralOverChart M i' a' ha'
  have hnorm : ∀ a' ∈ IntegralOverChart b M.t, ‖X.ex a'‖ ≤ 1 := fun a' ha' =>
    (S.C.nr _ 1 zero_le_one).2 fun j n => (((hxa a').2.2.2 j).1.1 (hV a' ha' _)) n
  have hA : ∀ a' ∈ IntegralOverChart b M.t, X.ex a' ∈ S.C.A := fun a' ha' => ((hxa a').1).2 fun Q hQ => by
    obtain ⟨w, hw⟩ := (hM2 l Ω κ F b M).2.1 Q
    by_cases ht : M.red w.1 M.t ∈ w.2.1
    · exfalso
      have hch : M.ch w = M.t := by simp [GaussModel.ch, ht]
      obtain ⟨c, hc, -⟩ := hw a' (by rw [hch]; exact ha')
      exact hQ (mem_place_of_val₂ Q a' c.1 hc)
    · obtain ⟨j, hj⟩ := (hwt w).1 ht
      exact ⟨j, hj ▸ hw⟩
  have hk : ∀ a', (∀ σ, IsIsometryFixingField k σ → (τ σ).σ a' = a') → ∀ j n, S.C.co (X.ex a') j n ∈ k.1 := fun a' ha' j n =>
    mem_field_of_galois_fixed hAx k _ fun σ hσk => by
      have h1 := (hxa a').2.2.1 σ hσk j n
      rw [ha' σ hσk] at h1
      exact h1.symm
  have hkx := hk x fun σ h => (hσ σ h).1
  have hky := hk y fun σ h => (hσ σ h).2
  refine ⟨hA x hx, hA y hy, hnorm x hx, hnorm y hy, fun j n => ⟨hkx j n, hky j n⟩, ?_⟩
  obtain ⟨-, -, -, -, ⟨c0, hcj, hcr⟩, -, -⟩ := E.ok
  obtain ⟨g, hg⟩ : ∃ g : F, g = y ^ 2 - x * (x - 1) * (x - algebraMap Ω F c0) := ⟨_, rfl⟩
  have hexg : X.ex g = X.ex y ^ 2 - X.ex x * (X.ex x - 1) * (X.ex x - S.C.c E.la.1) := by
    rw [hg, map_sub, map_mul, map_mul, map_pow, map_sub, map_sub, map_one, hxc, hcj]
  rw [← hexg]
  have hT0 : IsClosed ((k.1.toSubring : Subring ℂ_[l]) : Set ℂ_[l]) := by
    have := k.2
    exact Submodule.closed_of_finiteDimensional (k.1.toSubalgebra.toSubmodule)
  have hlk : (E.la : ℂ_[l]) ∈ k.1 := (Subring.closure_le (t := k.1.toSubring)).2 (fun _ hc => hc.1) E.la.2
  have hgk : X.ex g ∈ CoeffSubringSeries S.C k.1.toSubring hT0 := by
    rw [hexg]
    have hcl : S.C.c E.la.1 ∈ CoeffSubringSeries S.C k.1.toSubring hT0 := fun j n => by
      rw [S.C.cs]; split_ifs
      · exact hlk
      · exact k.1.toSubring.zero_mem
    have h1 : X.ex x ∈ CoeffSubringSeries S.C k.1.toSubring hT0 := hkx
    have h2 : X.ex y ∈ CoeffSubringSeries S.C k.1.toSubring hT0 := hky
    exact sub_mem (pow_mem h2 2) (mul_mem (mul_mem h1 (sub_mem h1 (one_mem _))) (sub_mem h1 hcl))
  refine (S.C.nr _ ρ (le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1)).2 fun j n => ?_
  refine norm_le_rho_of_norm_lt_one P _ (hgk j n) ?_
  by_cases hg0 : g = 0
  · rw [hg0, map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, norm_zero]; exact one_pos
  set i₀ := (X.w j).1 with hi₀
  have hxV := hV x hx i₀
  have hyV := hV y hy i₀
  have hG : LiesOverGaussPoint₂ b M.t (M.V i₀) := (M.ff.2.2.2 (M.V i₀)).2 ⟨i₀, rfl⟩
  have hcV : algebraMap Ω F c0 ∈ M.V i₀ := (hG.1 c0).2 c0.2
  have hgV : g ∈ M.V i₀ := by
    rw [hg]
    exact sub_mem (pow_mem hyV 2) (mul_mem (mul_mem hxV (sub_mem hxV (one_mem _))) (sub_mem hxV hcV))
  have hred : M.R i₀ ⟨g, hgV⟩ = 0 := by
    have e : (⟨g, hgV⟩ : M.V i₀) = ⟨y, hyV⟩ ^ 2 - ⟨x, hxV⟩ * (⟨x, hxV⟩ - 1) * (⟨x, hxV⟩ - ⟨_, hcV⟩) := by
      ext; simp [hg]
    rw [e, map_sub, map_mul, map_mul, map_pow, map_sub, map_sub, map_one, (M.rd i₀).2.2.2 c0 hcV, hcr]
    have rx : M.R i₀ ⟨x, hxV⟩ = M.red i₀ x := by simp [GaussModel.red, hxV]
    have ry : M.R i₀ ⟨y, hyV⟩ = M.red i₀ y := by simp [GaussModel.red, hyV]
    rw [rx, ry]
    have hE := legendre_equation_of_coords₂ (hco i₀)
    rw [← sub_eq_zero] at hE
    exact hE
  have hgm : (⟨g, hgV⟩ : M.V i₀) ∈ IsLocalRing.maximalIdeal (M.V i₀) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu'
    have := hu'.map (M.R i₀)
    rw [hred] at this
    exact not_isUnit_zero this
  have hvg : (M.V i₀).valuation g < 1 := (ValuationSubring.valuation_lt_one_iff _ _).1 hgm
  obtain ⟨c, hc⟩ := LtL_holds M i₀ g hg0
  have hcV' : (M.V i₀).valuation (algebraMap Ω F c) > 1 := by
    rw [map_mul] at hc
    by_contra hle
    push Not at hle
    have : (M.V i₀).valuation (algebraMap Ω F c) * (M.V i₀).valuation g < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hle) hvg
    rw [hc] at this
    exact lt_irrefl _ this
  have hcO : c ∉ b.O := fun h => by
    have := (ValuationSubring.valuation_le_one_iff _ _).2 ((hG.1 c).2 h)
    exact absurd hcV' (not_lt.2 this)
  have hjc : 1 < ‖b.j c‖ := by
    by_contra h
    push Not at h
    exact hcO ((b.ok.2.2.1 c).2 h)
  have hcgV : algebraMap Ω F c * g ∈ M.V i₀ := (ValuationSubring.valuation_le_one_iff _ _).1 hc.le
  have hb := (((hxa _).2.2.2 j).1.1 hcgV) n
  rw [map_mul, hxc, coeff_const_mul_expansion, norm_mul] at hb
  have hpos : 0 < ‖b.j c‖ := lt_trans one_pos hjc
  by_contra hge
  push Not at hge
  have : 1 * 1 < ‖b.j c‖ * ‖S.C.co (X.ex g) j n‖ := by
    calc (1 : ℝ) * 1 < ‖b.j c‖ * 1 := by nlinarith
      _ ≤ ‖b.j c‖ * ‖S.C.co (X.ex g) j n‖ := mul_le_mul_of_nonneg_left hge hpos.le
  linarith


theorem u7b (hM2 : M2) (hAx : AxLemma₄) (hN1 : N1) {E : El P b a ε} (X : ModelInDiscsAtInfinity M τ S.C) (v : ∀ i, PtL a (M.Fb i)) (Xs : Set κ) (x y : F)
    (hx : x ∈ IntegralOverChart b M.t) (hy : y ∈ IntegralOverChart b M.t) (hσ : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ x = x ∧ (τ σ).σ y = y)
    (hM : ∀ i, M.LiftsAffineCoordinates a i (v i) x y ∧ M.red i y ≠ 0 ∧ ∀ W, ∀ c ∈ Xs, M.red i M.t ∈ W.1 → ¬ Val W (M.red i x) c)
    {xt yt : S'.K} {e : Fin (r' + 1) → ℕ} (hsh : IsModelMapWithOrders E S' xt yt e)
    (he : ∀ j, e j = 0 → ∃ c : b.O, ‖S'.C.co xt j 0 - b.j c‖ < 1 ∧ b.r c ∈ Xs) :
    ∃ p : S.K × S.K, ‖p.1 - X.ex x‖ ≤ ρ ∧ ‖p.2 - X.ex y‖ ≤ ρ ∧ p.1 ∈ S.C.A ∧ p.2 ∈ S.C.A ∧ S.CoverSeriesCondition p.1 ∧ S.CoverSeriesCondition p.2 ∧
      p.2 ^ 2 = p.1 * (p.1 - 1) * (p.1 - S.C.c E.la.1) ∧ Un ⊤ p.2 ∧
      ∀ j, e j = 0 → Un S.C.A (p.1 - S.C.c (S'.C.co xt j 0)) := by
  obtain ⟨hxA, hyA, hnx, hny, hk, hres⟩ := res hM2 hAx E X v x y hx hy hσ fun i => (hM i).1.2.2
  
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  obtain ⟨hla1, hla2⟩ := norm_lift_parameter_eq_one E
  have h2 : ‖(2 : ℂ_[l])‖ = 1 := norm_two_eq_one_of_residue_ne_zero b E.ok.2.1.1.1
  have hT0 : IsClosed ((k.1.toSubring : Subring ℂ_[l]) : Set ℂ_[l]) := by
    have := k.2
    exact Submodule.closed_of_finiteDimensional (k.1.toSubalgebra.toSubmodule)
  set KT := CoeffSubringSeries S.C k.1.toSubring hT0 with hKT
  set T : Subring S.K := S.C.A ⊓ KT with hTdef
  have hTc : IsClosed (T : Set S.K) := by
    rw [hTdef, Subring.coe_inf]
    exact (isClosed_subring_A₂ S.C.toCe).inter (isClosed_coeffSubringSeries S.C k.1.toSubring hT0)
  have hcT : ∀ s ∈ k.1, S.C.c s ∈ T := fun s hs => ⟨coverConst_mem_subring S.C s, fun j n => by
    rw [S.C.cs]; split_ifs
    · exact hs
    · exact k.1.toSubring.zero_mem⟩
  have hlk : (E.la : ℂ_[l]) ∈ k.1 := (Subring.closure_le (t := k.1.toSubring)).2 (fun _ hc => hc.1) E.la.2
  have hl0 : (E.la : ℂ_[l]) ≠ 0 := fun h => by rw [h, norm_zero] at hla1; exact zero_ne_one hla1
  have hl1 : (E.la : ℂ_[l]) - 1 ≠ 0 := fun h => by rw [h, norm_zero] at hla2; exact zero_ne_one hla2
  have h2ne : (2 : ℂ_[l]) ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
  set la := (E.la : ℂ_[l]) with hladef
  set Dl := la ^ 2 * (la - 1) ^ 2 with hDl
  have hDl0 : Dl ≠ 0 := mul_ne_zero (pow_ne_zero _ hl0) (pow_ne_zero _ hl1)
  have hnD : ‖Dl⁻¹‖ = 1 := by rw [norm_inv, hDl, norm_mul, norm_pow, norm_pow, hla1, hla2]; norm_num
  have hDk : Dl⁻¹ ∈ k.1 := inv_mem (mul_mem (pow_mem hlk 2) (pow_mem (sub_mem hlk (one_mem _)) 2))
  have h2k : (2 : ℂ_[l])⁻¹ ∈ k.1 := inv_mem (ofNat_mem _ 2)
  obtain ⟨x', hx'T, y', hy'T, hdx, hdy, heq⟩ := exists_legendre_solution_near_newton ⟨S.C.um.1, S.C.um.2.1, S.C.um.2.2.1⟩ T hTc
    (S.C.c la) (S.C.c Dl⁻¹) (S.C.c 2⁻¹) (X.ex x) (X.ex y) ρ
    (by rw [boundedLaurentRing_norm_const]; exact hla1.le) (by rw [boundedLaurentRing_norm_const, hnD]) (by rw [boundedLaurentRing_norm_const, norm_inv, h2]; norm_num)
    (by rw [← map_pow, ← map_one S.C.c, ← map_sub, ← map_pow, ← map_mul, ← map_mul]; congr 1; rw [← hDl]; exact mul_inv_cancel₀ hDl0)
    (by rw [show (2 : S.K) = S.C.c 2 by rw [map_ofNat], ← map_mul, mul_inv_cancel₀ h2ne, map_one])
    (hcT _ hlk) (hcT _ hDk) (hcT _ h2k) ⟨hxA, fun j n => (hk j n).1⟩ ⟨hyA, fun j n => (hk j n).2⟩ hnx hny hρ0 hρ1 hres
  have hU : IsUltrametricDist S.K := S.C.um.1
  have hmax : ∀ a b : S.K, ‖a + b‖ ≤ max ‖a‖ ‖b‖ := fun a b => IsUltrametricDist.norm_add_le_max a b
  have hexV : ∀ a' : F, (∀ i, a' ∈ M.V i) → ‖X.ex a'‖ ≤ 1 := fun a' h =>
    (S.C.nr _ 1 zero_le_one).2 fun j n => (((X.xp.2.2 a').2.2.2 j).1.1 (h _)) n
  have hnx' : ‖x'‖ ≤ 1 := by
    have e : x' = X.ex x + (x' - X.ex x) := by ring
    rw [e]; exact (hmax _ _).trans (max_le hnx (hdx.trans hρ1.le))
  have hny' : ‖y'‖ ≤ 1 := by
    have e : y' = X.ex y + (y' - X.ex y) := by ring
    rw [e]; exact (hmax _ _).trans (max_le hny (hdy.trans hρ1.le))
  refine ⟨(x', y'), hdx, hdy, hx'T.1, hy'T.1, ⟨hnx', fun j n => hx'T.2 j n⟩, ⟨hny', fun j n => hy'T.2 j n⟩, heq, ?_, ?_⟩
  · have hyi : ∀ i, y⁻¹ ∈ M.V i := fun i => (inv_V M i (hM i).1.2.1 (hM i).2.1).2
    have hy0 := (inv_V M (X.w 0).1 (hM _).1.2.1 (hM _).2.1).1
    have h1y : X.ex y * X.ex y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
    have e : y' = X.ex y + (y' - X.ex y) := by ring
    rw [e]
    exact un_add_of_norm_lt_one₂ hN1 S.C.toCe (Or.inl rfl) hρ1 (Subring.mem_top _) h1y (hexV _ hyi) (Subring.mem_top _) hdy
  · intro j hj
    obtain ⟨c, hcj, hcX⟩ := he j hj
    have ht0k : S'.C.co xt j 0 ∈ k.1 := ((hsh.2.2.2.2.2 j).1 0).1
    have ht0n : ‖S'.C.co xt j 0‖ ≤ 1 := ((S'.C.nr xt ‖xt‖ (norm_nonneg _)).1 le_rfl j 0).trans hsh.2.2.1
    have halg : IsAlgebraic ℚ_[l] (S'.C.co xt j 0) := by
      have := k.2
      have hA : Algebra.IsAlgebraic ℚ_[l] k.1 := Algebra.IsAlgebraic.of_finite ℚ_[l] k.1
      exact (IntermediateField.isAlgebraic_iff (x := (⟨_, ht0k⟩ : k.1))).1 (hA.isAlgebraic _)
    obtain ⟨c', hc'⟩ := (b.ok.2.2.2 _).2 halg
    have hc'O : c' ∈ b.O := (b.ok.2.2.1 c').2 (by rw [hc']; exact ht0n)
    have hrc : b.r ⟨c', hc'O⟩ = b.r c := by
      by_contra hne
      have hu : IsUnit (b.r (⟨c', hc'O⟩ - c)) := isUnit_iff_ne_zero.2 (by rw [map_sub]; exact sub_ne_zero.2 hne)
      have hlh := b.ok.1.2.2
      obtain ⟨w, hw⟩ := (isUnit_of_map_unit b.r _ hu).exists_right_inv
      have h2 : (c' - (c : Ω)) * (w : Ω) = 1 := congrArg Subtype.val hw
      have h3 : ‖b.j (c' - (c : Ω))‖ * ‖b.j (w : Ω)‖ = 1 := by rw [← norm_mul, ← map_mul, h2, map_one, norm_one]
      have hwn : ‖b.j (w : Ω)‖ ≤ 1 := (b.ok.2.2.1 w).1 w.2
      have hd : ‖b.j (c' - (c : Ω))‖ < 1 := by rw [map_sub, hc']; exact hcj
      nlinarith [norm_nonneg (b.j (c' - (c : Ω))), norm_nonneg (b.j (w : Ω))]
    have hXs : b.r ⟨c', hc'O⟩ ∈ Xs := hrc ▸ hcX
    have hgV : ∀ i, x - algebraMap Ω F c' ∈ M.V i := fun i =>
      sub_mem (hM i).1.1 ((((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 c').2 hc'O)
    have hgi : ∀ i, M.red i (x - algebraMap Ω F c') ≠ 0 := by
      intro i h0
      have hxV := (hM i).1.1
      have hcV : algebraMap Ω F c' ∈ M.V i := (((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 c').2 hc'O
      have e1 : M.red i (x - algebraMap Ω F c') = M.red i x - algebraMap κ (M.Fb i) (b.r ⟨c', hc'O⟩) := by
        have ex : M.red i x = M.R i ⟨x, hxV⟩ := by simp [GaussModel.red, hxV]
        have eg : M.red i (x - algebraMap Ω F c') = M.R i ⟨_, hgV i⟩ := by simp [GaussModel.red, hgV i]
        rw [eg, ex, ← (M.rd i).2.2.2 ⟨c', hc'O⟩ hcV, ← map_sub]; rfl
      rw [e1, sub_eq_zero] at h0
      obtain ⟨W, hW⟩ := PadicSections.Y.exists_zero_of_transcendental₂ (transcendental_red_parameter M i)
      have hWt : M.red i M.t ∈ W.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hW.le
      apply (hM i).2.2 W _ hXs hWt
      show W.1.valuation (M.red i x - algebraMap κ (M.Fb i) (b.r ⟨c', hc'O⟩)) < 1
      rw [h0, sub_self, map_zero]; exact zero_lt_one
    have hgA : ∀ i, (x - algebraMap Ω F c')⁻¹ ∈ M.V i := fun i => (inv_V M i (hgV i) (hgi i)).2
    have hg0 := (inv_V M (X.w 0).1 (hgV _) (hgi _)).1
    have hgiA : X.ex (x - algebraMap Ω F c')⁻¹ ∈ S.C.A := ((X.xp.2.2 _).1).2 fun Q hQ => by
      obtain ⟨w, hw⟩ := (hM2 l Ω κ F b M).2.1 Q
      by_cases ht : M.red w.1 M.t ∈ w.2.1
      · exfalso
        have hch : M.ch w = M.t := by simp [GaussModel.ch, ht]
        obtain ⟨c0, hc0Q, hc0w⟩ := hw x (by rw [hch]; exact hx)
        have hxQ : x ∈ Q.1 := mem_place_of_val₂ Q x c0.1 hc0Q
        have hgQ : x - algebraMap Ω F c' ∈ Q.1 := sub_mem hxQ (Q.2.1 c')
        have hvg : Q.1.valuation (x - algebraMap Ω F c') < 1 := by
          by_contra hge
          push Not at hge
          have hv1 : Q.1.valuation (x - algebraMap Ω F c') = 1 :=
            le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 hgQ) hge
          apply hQ
          apply (ValuationSubring.valuation_le_one_iff _ _).1
          rw [map_inv₀, hv1, inv_one]
        have hcc : c0.1 = c' := val_uniq Q hc0Q hvg
        have hc0 : c0 = ⟨c', hc'O⟩ := Subtype.ext hcc
        rw [hc0] at hc0w
        exact (hM w.1).2.2 w.2 _ hXs ht hc0w
      · obtain ⟨j', hj'⟩ := (X.pl.2.2.2.1 w).1 ht
        exact ⟨j', hj' ▸ hw⟩
    have hexg : X.ex (x - algebraMap Ω F c') = X.ex x - S.C.c (S'.C.co xt j 0) := by rw [map_sub, X.xp.1, hc']
    have h1g : X.ex (x - algebraMap Ω F c') * X.ex (x - algebraMap Ω F c')⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hg0, map_one]
    have e : x' - S.C.c (S'.C.co xt j 0) = X.ex (x - algebraMap Ω F c') + (x' - X.ex x) := by rw [hexg]; ring
    rw [e]
    exact un_add_of_norm_lt_one₂ hN1 S.C.toCe (Or.inr rfl) hρ1 hgiA h1g (hexV _ hgA) (sub_mem hx'T.1 hxA) hdx

end S
end UnitPerturbationResidue
end PadicSections.G.LocalCurveModels
