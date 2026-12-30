import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.UnitPerturbation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GluedLifts.ConstantPoint
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.LiftExistence
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.Evaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.NonconstantLift
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)
namespace GluedPointEvaluation
section S
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r r' : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {a : κ} {ε : ℤˣ}

def pointOfSeriesPair (E : El P b a ε) (S : Sv P r) (p : S.K × S.K) (j : Fin (r + 1)) (z : ℂ_[l]) : Pt E.la.1 :=
  if h : (LegendreAffineCurve E.la.1).Nonsingular (S.C.ev p.1 j z) (S.C.ev p.2 j z) then Point.some _ _ h else 0

theorem mem_B_iff_neg_coeff_eq_zero (S : Sv P r) (x : S.K) : x ∈ S.C.B ↔ ∀ j, ∀ n < (0 : ℤ), S.C.co x j n = 0 := by
  constructor
  · intro h j n hn
    have h1 := congrFun ((S.C.ft x).2.1.1 h) (j, (-n - 1).toNat)
    have e : (-(((-n - 1).toNat : ℕ) + 1 : ℤ)) = n := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    change S.C.co x j (-((((-n - 1).toNat : ℕ) : ℤ) + 1)) = 0 at h1
    rwa [e] at h1
  · intro h
    refine (S.C.ft x).2.1.2 (funext fun p => ?_)
    simp only [po]
    exact h p.1 _ (by omega)

theorem cover_const_mem_B₂ (S : Sv P r) (s : ℂ_[l]) : S.C.c s ∈ S.C.B :=
  (mem_B_iff_neg_coeff_eq_zero S _).2 fun j n hn => by rw [S.C.cs, if_neg hn.ne]

theorem cover_const_mem_coeff_subring (S : Sv P r) (s : ℂ_[l]) (hs : s ∈ k.1) (hT0 : IsClosed ((k.1.toSubring : Subring ℂ_[l]) : Set ℂ_[l])) :
    S.C.c s ∈ CoeffSubringSeries S.C k.1.toSubring hT0 := fun j n => by
  rw [S.C.cs]; split_ifs
  · exact hs
  · exact k.1.toSubring.zero_mem

theorem cover_ev_sub (S : Sv P r) (x y : S.K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    S.C.ev (x - y) j z = S.C.ev x j z - S.C.ev y j z := by
  rw [← discEvalAddHom_apply S.C.toLr j hz, map_sub, discEvalAddHom_apply, discEvalAddHom_apply]

theorem cover_ev_gluedSeries (S : Sv P r) (g : Fin (r + 1) → S.K) (j : Fin (r + 1)) (z : ℂ_[l]) :
    S.C.ev (CoefficientGluing₂.gluedSeries S.C.toLr g) j z = S.C.ev (g j) j z := by
  unfold Lr.ev; rw [CoefficientGluing₂.coeff_gluedSeries]
end S

section M
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r r' : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {a : κ} {ε : ℤˣ}

theorem u7a (hAx : AxLemma₄) (hN1 : N1) (hL1 : L1) {E : El P b a ε} {S : Sv P r} {S' : Sv P r'} (X : ModelInDiscsAtInfinity M τ S.C)
    (v : ∀ i, PtL a (M.Fb i)) (Xs : Set κ) {xc yc : κ} (hcn : (LegendreAffineCurve a).Nonsingular xc yc) (xs ys : Fin M.n → F)
    (hxy : ∀ i, xs i ∈ M.V i ∧ ys i ∈ M.V i ∧ HasAffineCoordinates₂ (v i - ct a (Point.some xc yc hcn)) (M.red i (xs i)) (M.red i (ys i)) ∧
      M.red i (xs i) ≠ algebraMap κ (M.Fb i) xc ∧ ∀ W : HPlace κ (M.Fb i), M.red i M.t ∉ W.1 →
        (∀ Pl, M.PlaceReducesTo₂ Pl ⟨i, W⟩ → xs i ∈ Pl.1 ∧ ys i ∈ Pl.1) ∧ M.red i (xs i) ∈ W.1 ∧ M.red i (ys i) ∈ W.1 ∧
        (∀ e ∈ Xs, ¬ Val W (M.red i (xs i)) e) ∧ ¬ Val W (M.red i (ys i)) 0)
    (hσ : ∀ σ, IsIsometryFixingField k σ → ∀ i, (τ σ).σ (xs i) = xs i ∧ (τ σ).σ (ys i) = ys i)
    (cx : b.O) (hcx : b.r cx = xc) (hcxk : b.j cx ∈ k.1)
    {xt : S'.K} {e : Fin (r' + 1) → ℕ} (hxt : ∀ j, S'.C.co xt j 0 ∈ k.1)
    (he : ∀ j, e j = 0 → ∃ c : b.O, ‖S'.C.co xt j 0 - b.j c‖ < 1 ∧ b.r c ∈ Xs) :
    ∃ p1 : S.K × S.K, p1.1 ∈ S.C.B ∧ p1.2 ∈ S.C.B ∧ Un S.C.B p1.2 ∧ S.CoverSeriesCondition p1.1 ∧ S.CoverSeriesCondition p1.2 ∧
      p1.2 ^ 2 = p1.1 * (p1.1 - 1) * (p1.1 - S.C.c E.la.1) ∧ Un ⊤ p1.2 ∧
      (∀ j, e j = 0 → Un S.C.B (p1.1 - S.C.c (S'.C.co xt j 0))) ∧
      (∃ w, (p1.1 - S.C.c (b.j cx)) * w = 1 ∧ ‖w‖ ≤ 1) ∧
      (∀ j n, ‖S.C.co p1.1 j n - S.C.co (X.ex (xs (X.w j).1)) j n‖ ≤ ρ ∧
        ‖S.C.co p1.2 j n - S.C.co (X.ex (ys (X.w j).1)) j n‖ ≤ ρ) ∧
      (∀ j z, ‖z‖ < 1 → HasAffineCoordinates₂ (pointOfSeriesPair E S p1 j z) (S.C.ev p1.1 j z) (S.C.ev p1.2 j z)) ∧
      ∀ i, LiftsPointOnDiscs X E i (v i - ct a (Point.some xc yc hcn)) (fun j z => if (X.w j).1 = i then pointOfSeriesPair E S p1 j z else 0) ρ := by
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  haveI hU : IsUltrametricDist S.K := S.C.um.1
  have h1K : ‖(1 : S.K)‖ ≤ 1 := S.C.um.2.2.1
  obtain ⟨-, -, -, -, ⟨c0, hcj, hcr⟩, -, -⟩ := E.ok
  have hxc := X.xp.1
  have hxa := X.xp.2.2
  have hinf : ∀ j, M.red (X.w j).1 M.t ∉ (X.w j).2.1 := fun j => (X.pl.2.2.2.1 _).2 ⟨j, rfl⟩
  have hD : ∀ j, ((∀ Pl, M.PlaceReducesTo₂ Pl (X.w j) → xs (X.w j).1 ∈ Pl.1 ∧ ys (X.w j).1 ∈ Pl.1) ∧ M.red _ (xs (X.w j).1) ∈ (X.w j).2.1 ∧
      M.red _ (ys (X.w j).1) ∈ (X.w j).2.1 ∧ (∀ e ∈ Xs, ¬ Val (X.w j).2 (M.red _ (xs (X.w j).1)) e) ∧
      ¬ Val (X.w j).2 (M.red _ (ys (X.w j).1)) 0) := fun j => (hxy (X.w j).1).2.2.2.2 (X.w j).2 (hinf j)
  have hT0 : IsClosed ((k.1.toSubring : Subring ℂ_[l]) : Set ℂ_[l]) := by
    have := k.2
    exact Submodule.closed_of_finiteDimensional (k.1.toSubalgebra.toSubmodule)
  set KT := CoeffSubringSeries S.C k.1.toSubring hT0 with hKT
  have GlobalHeckeOperator : ∀ g : F, (∀ σ, IsIsometryFixingField k σ → (τ σ).σ g = g) → X.ex g ∈ KT := fun g hg j n =>
    mem_field_of_galois_fixed hAx k _ fun σ hσk => by
      have h1 := (hxa g).2.2.1 σ hσk j n
      rw [hg σ hσk] at h1
      exact h1.symm
  have hlk : (E.la : ℂ_[l]) ∈ k.1 := (Subring.closure_le (t := k.1.toSubring)).2 (fun _ hc => hc.1) E.la.2
  set L := S.C.toLr with hL
  set gx : Fin (r + 1) → S.K := fun j => X.ex (xs (X.w j).1) with hgx
  set gy : Fin (r + 1) → S.K := fun j => X.ex (ys (X.w j).1) with hgy
  set xb := CoefficientGluing₂.gluedSeries L gx with hxb
  set yb := CoefficientGluing₂.gluedSeries L gy with hyb
  have hco1 : ∀ (g : F) j, g ∈ M.V (X.w j).1 → ∀ n, ‖S.C.co (X.ex g) j n‖ ≤ 1 := fun g j hg => ((hxa g).2.2.2 j).1.1 hg
  have polarization_condition : ∀ (g : F) j, (∀ Pl, M.PlaceReducesTo₂ Pl (X.w j) → g ∈ Pl.1) → ∀ n < (0 : ℤ), S.C.co (X.ex g) j n = 0 :=
    fun g j hg => ((hxa g).2.2.2 j).2.1.1 hg
  have hxbB : xb ∈ S.C.B := (mem_B_iff_neg_coeff_eq_zero S _).2 fun j n hn => by
    rw [hxb, CoefficientGluing₂.coeff_gluedSeries]; exact polarization_condition _ j (fun Pl h => ((hD j).1 Pl h).1) n hn
  have hybB : yb ∈ S.C.B := (mem_B_iff_neg_coeff_eq_zero S _).2 fun j n hn => by
    rw [hyb, CoefficientGluing₂.coeff_gluedSeries]; exact polarization_condition _ j (fun Pl h => ((hD j).1 Pl h).2) n hn
  have hxbn : ‖xb‖ ≤ 1 := CoefficientGluing₂.norm_gluedSeries_le L gx zero_le_one fun j n => hco1 _ j (hxy _).1 n
  have hybn : ‖yb‖ ≤ 1 := CoefficientGluing₂.norm_gluedSeries_le L gy zero_le_one fun j n => hco1 _ j (hxy _).2.1 n
  have hxbK : xb ∈ KT := fun j n => by
    rw [hxb, CoefficientGluing₂.coeff_gluedSeries]; exact GlobalHeckeOperator _ (fun σ h => (hσ σ h _).1) j n
  have hybK : yb ∈ KT := fun j n => by
    rw [hyb, CoefficientGluing₂.coeff_gluedSeries]; exact GlobalHeckeOperator _ (fun σ h => (hσ σ h _).2) j n
  have hdef : yb ^ 2 - xb * (xb - 1) * (xb - S.C.c E.la.1) = CoefficientGluing₂.gluedSeries L (fun j => X.ex (ys (X.w j).1 ^ 2 -
      xs (X.w j).1 * (xs (X.w j).1 - 1) * (xs (X.w j).1 - algebraMap Ω F c0))) := by
    have e1 : (fun j => X.ex (ys (X.w j).1 ^ 2 - xs (X.w j).1 * (xs (X.w j).1 - 1) * (xs (X.w j).1 - algebraMap Ω F c0))) =
        gy * gy - gx * (gx - fun _ => 1) * (gx - fun _ => S.C.c E.la.1) := by
      funext j
      simp only [Pi.sub_apply, Pi.mul_apply, hgx, hgy, map_sub, map_mul, map_pow, map_one, hxc, hcj]
      ring
    rw [e1, CoefficientGluing₂.gluedSeries_sub, CoefficientGluing₂.gluedSeries_mul, CoefficientGluing₂.gluedSeries_mul, CoefficientGluing₂.gluedSeries_mul, CoefficientGluing₂.gluedSeries_sub, CoefficientGluing₂.gluedSeries_sub,
      CoefficientGluing₂.gluedSeries_const, CoefficientGluing₂.gluedSeries_const]
    ring
  have hdefn : ‖yb ^ 2 - xb * (xb - 1) * (xb - S.C.c E.la.1)‖ ≤ ρ := by
    rw [hdef]
    refine CoefficientGluing₂.norm_gluedSeries_le L _ hρ0 fun j n => ?_
    set i₀ := (X.w j).1 with hi₀
    obtain ⟨hxV, hyV, hco, -⟩ := hxy i₀
    have hG : LiesOverGaussPoint₂ b M.t (M.V i₀) := (M.ff.2.2.2 (M.V i₀)).2 ⟨i₀, rfl⟩
    have hcV : algebraMap Ω F c0 ∈ M.V i₀ := (hG.1 c0).2 c0.2
    set g := ys i₀ ^ 2 - xs i₀ * (xs i₀ - 1) * (xs i₀ - algebraMap Ω F c0) with hg
    have hgV : g ∈ M.V i₀ := sub_mem (pow_mem hyV 2) (mul_mem (mul_mem hxV (sub_mem hxV (one_mem _))) (sub_mem hxV hcV))
    have hred : M.red i₀ g = 0 := by
      have e : (⟨g, hgV⟩ : M.V i₀) = ⟨ys i₀, hyV⟩ ^ 2 - ⟨xs i₀, hxV⟩ * (⟨xs i₀, hxV⟩ - 1) * (⟨xs i₀, hxV⟩ - ⟨_, hcV⟩) := by
        ext; simp [hg]
      have e2 : M.red i₀ g = M.R i₀ ⟨g, hgV⟩ := by simp [GaussModel.red, hgV]
      rw [e2, e, map_sub, map_mul, map_mul, map_pow, map_sub, map_sub, map_one, (M.rd i₀).2.2.2 c0 hcV, hcr]
      have rx : M.R i₀ ⟨xs i₀, hxV⟩ = M.red i₀ (xs i₀) := by simp [GaussModel.red, hxV]
      have ry : M.R i₀ ⟨ys i₀, hyV⟩ = M.red i₀ (ys i₀) := by simp [GaussModel.red, hyV]
      rw [rx, ry]
      have hE := legendre_equation_of_coords₂ hco
      rw [← sub_eq_zero] at hE
      exact hE
    have hgk : X.ex g ∈ KT := by
      have e : X.ex g = X.ex (ys i₀) ^ 2 - X.ex (xs i₀) * (X.ex (xs i₀) - 1) * (X.ex (xs i₀) - S.C.c E.la.1) := by
        rw [hg, map_sub, map_mul, map_mul, map_pow, map_sub, map_sub, map_one, hxc, hcj]
      have h1 := GlobalHeckeOperator _ (fun σ h => (hσ σ h i₀).1)
      have h2 := GlobalHeckeOperator _ (fun σ h => (hσ σ h i₀).2)
      rw [e]
      exact sub_mem (pow_mem h2 2) (mul_mem (mul_mem h1 (sub_mem h1 (one_mem _))) (sub_mem h1 (cover_const_mem_coeff_subring S _ hlk hT0)))
    obtain ⟨γ, -, hγ1, hγ⟩ := exists_uniform_coeff_bound_lt_one X i₀ g hgV hred
    exact norm_le_rho_of_norm_lt_one P _ (hgk j n) (lt_of_le_of_lt (hγ j rfl n) hγ1)
  set T : Subring S.K := S.C.B ⊓ KT with hTdef
  have hTc : IsClosed (T : Set S.K) := by
    rw [hTdef, Subring.coe_inf]
    exact S.C.um.2.2.2.inter (isClosed_coeffSubringSeries S.C k.1.toSubring hT0)
  have hcT : ∀ s ∈ k.1, S.C.c s ∈ T := fun s hs => ⟨cover_const_mem_B₂ S s, cover_const_mem_coeff_subring S s hs hT0⟩
  obtain ⟨hla1, hla2⟩ := norm_lift_parameter_eq_one E
  have h2 : ‖(2 : ℂ_[l])‖ = 1 := norm_two_eq_one_of_residue_ne_zero b E.ok.2.1.1.1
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
    (S.C.c la) (S.C.c Dl⁻¹) (S.C.c 2⁻¹) xb yb ρ
    (by rw [boundedLaurentRing_norm_const]; exact hla1.le) (by rw [boundedLaurentRing_norm_const, hnD]) (by rw [boundedLaurentRing_norm_const, norm_inv, h2]; norm_num)
    (by rw [← map_pow, ← map_one S.C.c, ← map_sub, ← map_pow, ← map_mul, ← map_mul]; congr 1; rw [← hDl]; exact mul_inv_cancel₀ hDl0)
    (by rw [show (2 : S.K) = S.C.c 2 by rw [map_ofNat], ← map_mul, mul_inv_cancel₀ h2ne, map_one])
    (hcT _ hlk) (hcT _ hDk) (hcT _ h2k) ⟨hxbB, hxbK⟩ ⟨hybB, hybK⟩ hxbn hybn hρ0 hρ1 hdefn
  have hmax : ∀ a b : S.K, ‖a + b‖ ≤ max ‖a‖ ‖b‖ := fun a b => IsUltrametricDist.norm_add_le_max a b
  have hnx' : ‖x'‖ ≤ 1 := by
    have e : x' = xb + (x' - xb) := by ring
    rw [e]; exact (hmax _ _).trans (max_le hxbn (hdx.trans hρ1.le))
  have hny' : ‖y'‖ ≤ 1 := by
    have e : y' = yb + (y' - yb) := by ring
    rw [e]; exact (hmax _ _).trans (max_le hybn (hdy.trans hρ1.le))
  have hunit : ∀ h : Fin (r + 1) → F, (∀ j, h j ∈ M.V (X.w j).1 ∧ (∀ Pl, M.PlaceReducesTo₂ Pl (X.w j) → h j ∈ Pl.1) ∧
      ¬ Val (X.w j).2 (M.red _ (h j)) 0) → ∃ w ∈ S.C.B, CoefficientGluing₂.gluedSeries L (fun j => X.ex (h j)) * w = 1 ∧ ‖w‖ ≤ 1 := by
    intro h hh
    have hi := fun j => EvaluationPerturbation.inv_mem_places_over_disc X j (hh j).1 (hh j).2.1 (hh j).2.2
    refine ⟨CoefficientGluing₂.gluedSeries L (fun j => X.ex (h j)⁻¹), (mem_B_iff_neg_coeff_eq_zero S _).2 fun j n hn => ?_, ?_, ?_⟩
    · rw [CoefficientGluing₂.coeff_gluedSeries]; exact polarization_condition _ j (hi j).2.2 n hn
    · rw [← CoefficientGluing₂.gluedSeries_mul]
      have e : (fun j => X.ex (h j)) * (fun j => X.ex (h j)⁻¹) = fun _ => (1 : S.K) := by
        funext j; simp only [Pi.mul_apply]; rw [← map_mul, mul_inv_cancel₀ (hi j).1, map_one]
      rw [e, CoefficientGluing₂.gluedSeries_const]
    · exact CoefficientGluing₂.norm_gluedSeries_le L _ zero_le_one fun j n => hco1 _ j (hi j).2.1 n
  obtain ⟨wy, hwyB, hwy, hwyn⟩ := hunit (fun j => ys (X.w j).1) fun j =>
    ⟨(hxy _).2.1, fun Pl h => ((hD j).1 Pl h).2, (hD j).2.2.2.2⟩
  have hUy : Un S.C.B y' := by
    have e : y' = yb + (y' - yb) := by ring
    rw [e]; exact EvaluationPerturbation.unit_add_of_norm_lt_one hN1 S.C.toCe hρ1 hwyB hwy hwyn (sub_mem hy'T.1 hybB) hdy
  have hrd : ∀ (d : b.O), ‖b.j d‖ < 1 → b.r d = 0 := fun d hd => by
    by_contra h
    haveI : IsLocalHom b.r := b.ok.1.2.2
    have hu : IsUnit d := isUnit_of_map_unit b.r d (Ne.isUnit h)
    obtain ⟨d', hd'⟩ := hu.exists_right_inv
    have h1 : ‖b.j d‖ * ‖b.j d'‖ = 1 := by
      have e : (d : Ω) * d' = 1 := by simpa using congrArg Subtype.val hd'
      rw [← norm_mul, ← map_mul, e, map_one, norm_one]
    have h2 : ‖b.j d'‖ ≤ 1 := (b.ok.2.2.1 d').1 d'.2
    nlinarith [norm_nonneg (b.j d), norm_nonneg (b.j d')]
  have hredc : ∀ i (d : b.O), M.red i (xs i + algebraMap Ω F ((-d : b.O) : Ω)) = M.red i (xs i) - algebraMap κ _ (b.r d) := by
    intro i d
    rw [IntegralElementValues.gaussModel_red_add₄ M i (hxy i).1 (IntegralElementValues.gaussModel_red_const₂ M i (-d)).1, (IntegralElementValues.gaussModel_red_const₂ M i (-d)).2, map_neg, map_neg, sub_eq_add_neg]
  have hglc : ∀ d : b.O, CoefficientGluing₂.gluedSeries L (fun j => X.ex (xs (X.w j).1 + algebraMap Ω F ((-d : b.O) : Ω))) = xb - S.C.c (b.j d) := by
    intro d
    have e : (fun j => X.ex (xs (X.w j).1 + algebraMap Ω F ((-d : b.O) : Ω))) = gx + fun _ => S.C.c (b.j ((-d : b.O) : Ω)) := by
      funext j; simp only [Pi.add_apply, hgx, map_add, hxc]; rfl
    rw [e, CoefficientGluing₂.gluedSeries_add, CoefficientGluing₂.gluedSeries_const]
    push_cast; rw [map_neg, map_neg, sub_eq_add_neg]
  have hUe : ∀ j', e j' = 0 → Un S.C.B (x' - S.C.c (S'.C.co xt j' 0)) := by
    intro j' hj'
    obtain ⟨c, hc1, hcX⟩ := he j' hj'
    set s := S'.C.co xt j' 0 with hs
    obtain ⟨s0, hs0⟩ := (b.ok.2.2.2 s).2 (isAlgebraic_of_mem_finite_extension (hxt j'))
    have hcn1 : ‖b.j c‖ ≤ 1 := (b.ok.2.2.1 c).1 c.2
    have hs0n : ‖b.j s0‖ ≤ 1 := by
      rw [hs0]
      have e : s = (s - b.j c) + b.j c := by ring
      rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc1.le hcn1)
    set d0 : b.O := ⟨s0, (b.ok.2.2.1 s0).2 hs0n⟩ with hd0
    have hdc : ‖b.j ((d0 : Ω) - (c : Ω))‖ < 1 := by
      rw [map_sub, show b.j (d0 : Ω) = s from hs0]; exact hc1
    have hrd0 : b.r d0 = b.r c := by
      have e : ((d0 - c : b.O) : Ω) = (d0 : Ω) - c := rfl
      have h := hrd (d0 - c) (by rw [e]; exact hdc)
      rw [map_sub, sub_eq_zero] at h; exact h
    obtain ⟨w0, hw0B, hw0, hw0n⟩ := hunit (fun j => xs (X.w j).1 + algebraMap Ω F ((-d0 : b.O) : Ω)) fun j => by
      refine ⟨add_mem (hxy _).1 (IntegralElementValues.gaussModel_red_const₂ M _ (-d0)).1, fun Pl h => add_mem ((hD j).1 Pl h).1 (Pl.2.1 _), fun hv => ?_⟩
      apply (hD j).2.2.2.1 (b.r c) hcX
      have e : M.red (X.w j).1 (xs (X.w j).1 + algebraMap Ω F ((-d0 : b.O) : Ω)) - algebraMap κ (M.Fb (X.w j).1) 0 =
          M.red (X.w j).1 (xs (X.w j).1) - algebraMap κ (M.Fb (X.w j).1) (b.r c) := by rw [hredc, map_zero, sub_zero, hrd0]
      show (X.w j).2.1.valuation (M.red (X.w j).1 (xs (X.w j).1) - algebraMap κ (M.Fb (X.w j).1) (b.r c)) < 1
      rw [← e]; exact hv
    rw [hglc, show b.j (d0 : Ω) = s from hs0] at hw0
    have e : x' - S.C.c s = (xb - S.C.c s) + (x' - xb) := by ring
    rw [e]; exact EvaluationPerturbation.unit_add_of_norm_lt_one hN1 S.C.toCe hρ1 hw0B hw0 hw0n (sub_mem hx'T.1 hxbB) hdx
  have hUc : ∃ w, (x' - S.C.c (b.j cx)) * w = 1 ∧ ‖w‖ ≤ 1 := by
    have hi : ∀ j, (xs (X.w j).1 + algebraMap Ω F ((-cx : b.O) : Ω)) ≠ 0 ∧
        (xs (X.w j).1 + algebraMap Ω F ((-cx : b.O) : Ω))⁻¹ ∈ M.V (X.w j).1 := fun j =>
      UnitPerturbationResidue.inv_V M _ (add_mem (hxy _).1 (IntegralElementValues.gaussModel_red_const₂ M _ (-cx)).1) (by
        rw [hredc, hcx, sub_ne_zero]; exact (hxy _).2.2.2.1)
    have hw : CoefficientGluing₂.gluedSeries L (fun j => X.ex (xs (X.w j).1 + algebraMap Ω F ((-cx : b.O) : Ω))) *
        CoefficientGluing₂.gluedSeries L (fun j => X.ex (xs (X.w j).1 + algebraMap Ω F ((-cx : b.O) : Ω))⁻¹) = 1 := by
      rw [← CoefficientGluing₂.gluedSeries_mul]
      have e : (fun j => X.ex (xs (X.w j).1 + algebraMap Ω F ((-cx : b.O) : Ω))) *
          (fun j => X.ex (xs (X.w j).1 + algebraMap Ω F ((-cx : b.O) : Ω))⁻¹) = fun _ => (1 : S.K) := by
        funext j; simp only [Pi.mul_apply]; rw [← map_mul, mul_inv_cancel₀ (hi j).1, map_one]
      rw [e, CoefficientGluing₂.gluedSeries_const]
    rw [hglc] at hw
    have hwn := CoefficientGluing₂.norm_gluedSeries_le L (fun j => X.ex (xs (X.w j).1 + algebraMap Ω F ((-cx : b.O) : Ω))⁻¹) zero_le_one
      fun j n => hco1 _ j (hi j).2 n
    have e : x' - S.C.c (b.j cx) = (xb - S.C.c (b.j cx)) + (x' - xb) := by ring
    obtain ⟨w, -, hw1, hwn1⟩ := UnitPerturbationResidue.un_add_of_norm_lt_one₂ hN1 S.C.toCe (Or.inl rfl) hρ1 (Subring.mem_top _) hw hwn (Subring.mem_top _) hdx
    exact ⟨w, by rw [e]; exact hw1, hwn1⟩
  have hclose : ∀ j n, ‖S.C.co x' j n - S.C.co (X.ex (xs (X.w j).1)) j n‖ ≤ ρ ∧
      ‖S.C.co y' j n - S.C.co (X.ex (ys (X.w j).1)) j n‖ ≤ ρ := by
    intro j n
    have ex1 : S.C.co (X.ex (xs (X.w j).1)) j n = S.C.co xb j n := by rw [hxb, CoefficientGluing₂.coeff_gluedSeries]
    have ey1 : S.C.co (X.ex (ys (X.w j).1)) j n = S.C.co yb j n := by rw [hyb, CoefficientGluing₂.coeff_gluedSeries]
    rw [ex1, ey1]
    constructor
    · have e : S.C.co x' j n - S.C.co xb j n = S.C.co (x' - xb) j n := by rw [map_sub]; rfl
      rw [e]; exact (CoefficientGluing₂.norm_coeff_le_norm L _ j n).trans hdx
    · have e : S.C.co y' j n - S.C.co yb j n = S.C.co (y' - yb) j n := by rw [map_sub]; rfl
      rw [e]; exact (CoefficientGluing₂.norm_coeff_le_norm L _ j n).trans hdy
  have hpo : ∀ x ∈ S.C.B, po (S.C.co x) = 0 := fun x hx => (S.C.ft x).2.1.1 hx
  have hev1 : ∀ j {z : ℂ_[l]}, ‖z‖ < 1 → ∀ s, S.C.ev (S.C.c s) j z = s := fun j z _ s => laurentEval_const S.C.toLr s j z
  have hpt : ∀ j z, ‖z‖ < 1 → HasAffineCoordinates₂ (pointOfSeriesPair E S (x', y') j z) (S.C.ev x' j z) (S.C.ev y' j z) := by
    intro j z hz
    obtain ⟨w1, hw1B, hyw1, -⟩ := hUy
    have hx1B : x' - 1 ∈ S.C.B := sub_mem hx'T.1 (one_mem _)
    have hxlB : x' - S.C.c la ∈ S.C.B := sub_mem hx'T.1 (cover_const_mem_B₂ S la)
    have heqv : S.C.ev y' j z * S.C.ev y' j z =
        S.C.ev x' j z * (S.C.ev x' j z - 1) * (S.C.ev x' j z - la) := by
      have h1 := congrArg (fun q => S.C.ev q j z) heq
      rw [pow_two, LtL_L1_C.laurentEval_mul_of_polar_eq_zero S.C.toLr (hpo _ hy'T.1) (hpo _ hy'T.1) j hz,
        LtL_L1_C.laurentEval_mul_of_polar_eq_zero S.C.toLr (hpo _ (mul_mem hx'T.1 hx1B)) (hpo _ hxlB) j hz,
        LtL_L1_C.laurentEval_mul_of_polar_eq_zero S.C.toLr (hpo _ hx'T.1) (hpo _ hx1B) j hz,
        cover_ev_sub S _ _ j hz, cover_ev_sub S _ _ j hz, hev1 j hz] at h1
      rw [show (1 : S.K) = S.C.c 1 from (map_one _).symm, hev1 j hz] at h1
      exact h1
    have hy0 : S.C.ev y' j z ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => S.C.ev q j z) hyw1
      rw [LtL_L1_C.laurentEval_mul_of_polar_eq_zero S.C.toLr (hpo _ hy'T.1) (hpo _ hw1B) j hz, h0, zero_mul,
        show (1 : S.K) = S.C.c 1 from (map_one _).symm, hev1 j hz] at h1
      exact zero_ne_one h1
    have hns : (LegendreAffineCurve E.la.1).Nonsingular (S.C.ev x' j z) (S.C.ev y' j z) := by
      refine (PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).2 ⟨by rw [pow_two]; exact heqv, Or.inr fun h => hy0 ?_⟩
      have h2y : (2 : ℂ_[l]) * S.C.ev y' j z = 0 := by linear_combination h
      exact (mul_eq_zero.1 h2y).resolve_left h2ne
    exact ⟨hns, by simp only [pointOfSeriesPair, dif_pos hns]⟩
  refine ⟨(x', y'), hx'T.1, hy'T.1, hUy, ⟨hnx', hx'T.2⟩, ⟨hny', hy'T.2⟩, heq, ?_, hUe, hUc, hclose, hpt, ?_⟩
  · obtain ⟨w1, -, h1, h2⟩ := hUy
    exact ⟨w1, Subring.mem_top _, h1, h2⟩
  intro i
  refine ⟨le_rfl, hρ1, xs i, (hxy i).1, ys i, (hxy i).2.1, (hxy i).2.2.1, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · funext z; simp only [if_neg hj]; rfl
  · subst hj
    refine ⟨fun n hn => ⟨polarization_condition _ j (fun Pl h => ((hD j).1 Pl h).1) n hn, polarization_condition _ j (fun Pl h => ((hD j).1 Pl h).2) n hn⟩,
      fun z hz => ⟨S.C.ev x' j z, S.C.ev y' j z, by simp only [if_pos rfl]; exact hpt j z hz, ?_, ?_⟩⟩
    · have e : S.C.ev (X.ex (xs (X.w j).1)) j z = S.C.ev xb j z := by rw [hxb, cover_ev_gluedSeries]
      rw [e, ← cover_ev_sub S _ _ j hz]
      exact (norm_laurentEval_le S.C.toLr _ j hz).trans hdx
    · have e : S.C.ev (X.ex (ys (X.w j).1)) j z = S.C.ev yb j z := by rw [hyb, cover_ev_gluedSeries]
      rw [e, ← cover_ev_sub S _ _ j hz]
      exact (norm_laurentEval_le S.C.toLr _ j hz).trans hdy
end M
end GluedPointEvaluation
end PadicSections.G.LocalCurveModels
