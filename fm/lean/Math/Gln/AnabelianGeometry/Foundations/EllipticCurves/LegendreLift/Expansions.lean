import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.ExpansionStatements
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.LiftExistence
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem mem_valuationSubring_of_isIntegral_closure {F : Type} [Field F] (V : ValuationSubring F) (X : Set F) (hX : X ⊆ V) (a : F)
    (ha : IsIntegral (Subring.closure X) a) : a ∈ V := by
  have hle : Subring.closure X ≤ V.toSubring := Subring.closure_le.2 hX
  let φ : Subring.closure X →+* V :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hpm, hp⟩ := ha
  have hq : IsIntegral V a := ⟨p.map φ, hpm.map φ, by rw [Polynomial.eval₂_map]; exact hp⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := F)).1 hq
  rw [← hy]
  exact y.2

section U2La
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem mem_part_ring_of_integralOverChart (M : GaussModel b F) (i : Fin M.n) (a : F) (ha : a ∈ IntegralOverChart b M.t) : a ∈ M.V i := by
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  refine mem_valuationSubring_of_isIntegral_closure (M.V i) _ ?_ a ha
  intro z hz
  rcases hz with rfl | ⟨c, hc, rfl⟩
  · have h1 := hG.2 0 (zero_mem _)
    rw [map_zero, sub_zero] at h1
    exact (ValuationSubring.valuation_le_one_iff _ _).1 h1.le
  · exact (hG.1 c).2 hc

end U2La

theorem mem_place_of_val₂ {k F : Type} [Field k] [Field F] [Algebra k F] (Q : HPlace k F) (a : F) (c : k)
    (h : Val Q a c) : a ∈ Q.1 := by
  have h1 : a - algebraMap k F c ∈ Q.1 := (ValuationSubring.valuation_le_one_iff _ _).1 (le_of_lt h)
  have h2 : algebraMap k F c ∈ Q.1 := Q.2.1 c
  have := add_mem h1 h2
  rwa [sub_add_cancel] at this


theorem coeff_const_mul_expansion {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) (s : S) (x : K) (j : Fin (r + 1)) (n : ℤ) : C.co (C.c s * x) j n = s * C.co x j n := by
  have h := C.mu (C.c s) x j n
  have h2 : HasSum (fun i => C.co (C.c s) j i * C.co x j (n - i)) (s * C.co x j n) := by
    have : (fun i => C.co (C.c s) j i * C.co x j (n - i)) = fun i => if i = 0 then s * C.co x j n else 0 := by
      funext i
      rw [C.cs]
      split_ifs with h' <;> simp [h']
    rw [this]
    exact hasSum_ite_eq 0 _
  exact h.unique h2

theorem mem_field_of_galois_fixed {l : ℕ} [Fact l.Prime] (hAx : AxLemma₄) (k : FinitePadicSubfield l) (T : ℂ_[l]) (hT : ∀ σ, IsIsometryFixingField k σ → σ T = T) : T ∈ k.1 := by
  obtain ⟨c0, hc0⟩ := hAx l
  have hcl : IsClosed (k.1 : Set ℂ_[l]) := by
    have := k.2
    exact Submodule.closed_of_finiteDimensional (k.1.toSubalgebra.toSubmodule)
  have halg : Algebra.IsAlgebraic ℚ_[l] k.1 := by
    have := k.2
    exact Algebra.IsAlgebraic.of_finite ℚ_[l] k.1
  suffices h : T ∈ closure (k.1 : Set ℂ_[l]) by rwa [hcl.closure_eq] at h
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hΔ : 0 < δ / (2 * (|c0| + 1)) := div_pos hδ (by positivity)
  obtain ⟨y, hy, hTy⟩ := hc0 k.1 halg T _ hΔ fun σ hσ hfix => by
    rw [hT σ ⟨hσ, hfix⟩, sub_self, norm_zero]; exact hΔ.le
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm]
  calc ‖T - y‖ ≤ c0 * (δ / (2 * (|c0| + 1))) := hTy
    _ ≤ |c0| * (δ / (2 * (|c0| + 1))) := mul_le_mul_of_nonneg_right (le_abs_self _) hΔ.le
    _ < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg c0]

theorem expansionsNearlyOnCurve_of (hM2 : M2) (hAx : AxLemma₄) : ExpansionsNearlyOnCurve := by
  intro l f r _ k ρ R Ω κ F _ _ _ _ _ P b a ε E M τ S X i u x y hx hy hσ hu hNc hi'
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
    by_cases hii : i₀ = i
    · subst hii
      have hE := legendre_equation_of_coords₂ hu
      rw [← sub_eq_zero] at hE
      exact hE
    · rw [(hi' i₀ hii).1, (hi' i₀ hii).2]; ring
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

end PadicSections.G.LocalCurveModels
