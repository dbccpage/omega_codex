import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.ExpansionStatements
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Newton
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.ParameterNorm
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.TopologicalNakayama
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem coverConst_mem_subring {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) (s : S) : C.c s ∈ C.A := by
  rw [(C.ft _).1]
  intro j n
  have h0 : ∀ p : PolarIndex r, po (C.co (C.c s)) p = 0 := fun p => by
    simp only [po]; rw [C.cs, if_neg (by omega)]
  simp only [h0, zero_mul]
  have : C.co (C.c s) j n - (if n = 0 then C.co (C.c s) 0 0 else 0) = 0 := by
    rw [C.cs, C.cs]; split_ifs <;> simp_all
  rw [this]
  exact hasSum_zero

theorem legendreLiftExists_of_expansions (hLa : ExpansionsNearlyOnCurve) (hLe : ExpansionPoleOrders) : LegendreLiftExists := by
  intro l f r _ k ρ R Ω κ F _ _ _ _ _ P b a ε E M τ S X i u x y hx hy hσ hu hNc hi'
  obtain ⟨hxA, hyA, hnx, hny, hk, hres⟩ := hLa l f r k ρ R Ω κ F P b a ε E M τ S X i u x y hx hy hσ hu hNc hi'
  obtain ⟨e, he⟩ := hLe l f r k ρ R Ω κ F P b a ε E M τ S X i u x y hx hy hσ hu hNc hi'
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
  have hco : ∀ (z w : S.K) j n, S.C.co z j n = S.C.co w j n + S.C.co (z - w) j n := fun z w j n => by
    rw [map_sub, Pi.sub_apply, Pi.sub_apply]; ring
  have hcs : ∀ (z : S.K) j n, ‖S.C.co z j n‖ ≤ ‖z‖ := fun z j n => (S.C.nr z ‖z‖ (norm_nonneg _)).1 le_rfl j n
  have hsmall : ∀ (z w : S.K) j n, ‖z - w‖ ≤ ρ → ‖S.C.co w j n‖ < 1 → ‖S.C.co z j n‖ < 1 := fun z w j n hd hw => by
    rw [hco z w]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hw (lt_of_le_of_lt ((hcs _ j n).trans hd) hρ1))
  refine ⟨x', y', e, hdx, hdy, hx'T.1, hy'T.1, ?_, ?_, heq, fun j => ⟨fun n => ⟨hx'T.2 j n, hy'T.2 j n, fun hn => ?_, fun hn => ?_⟩, fun hj => ?_⟩⟩
  · have : x' = X.ex x + (x' - X.ex x) := by ring
    rw [this]; exact (hmax _ _).trans (max_le hnx (hdx.trans hρ1.le))
  · have : y' = X.ex y + (y' - X.ex y) := by ring
    rw [this]; exact (hmax _ _).trans (max_le hny (hdy.trans hρ1.le))
  · exact hsmall _ _ j n hdx ((he j).1 n hn)
  · exact hsmall _ _ j n hdy ((he j).2.1 n hn)
  · have h1 := (he j).2.2 hj
    have hd : ‖S.C.co (x' - X.ex x) j (-(2 * e j : ℤ))‖ < 1 := lt_of_le_of_lt ((hcs _ _ _).trans hdx) hρ1
    rw [hco x' (X.ex x), IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hd.ne'), h1]
    exact max_eq_left hd.le

end PadicSections.G.LocalCurveModels
