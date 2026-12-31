import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalFactorisation.Main
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def DistinctDiscsDistinctPlaces : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (U : TiltedModelCover X Y),
  ∀ (j j' : Fin (r + 1)) (z z' : B), ‖z‖ < 1 → ‖z'‖ < 1 → j' ≠ j → ∀ h : (X.w j').1 = (X.w j).1,
    (h ▸ U.Q j' z' : HPlace B (U.L (X.w j).1)) ≠ U.Q j z

theorem pi_single_finsupp_single_apply {n : ℕ} {B : Type} [Field B] {L : Fin n → Type} [∀ i, Field (L i)] [∀ i, Algebra B (L i)]
    {i' i : Fin n} (h : i' = i) (A : HPlace B (L i')) (W : HPlace B (L i)) :
    (Pi.single i' (Finsupp.single A (1 : ℤ)) : ∀ k, HDiv B (L k)) i W = if (h ▸ A : HPlace B (L i)) = W then 1 else 0 := by
  subst h
  rw [Pi.single_eq_same, Finsupp.single_apply]

theorem discPointsDistinctPlaces_of_distinctDiscs (hLoc : LocalSeriesLemmaMu) (hq : DistinctDiscsDistinctPlaces) : DiscPointsDistinctPlaces := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U j j' z z' hz hz'
  by_cases hjj : j' = j
  · subst hjj
    rw [Pi.single_eq_same, Finsupp.single_apply]
    by_cases hzz : z' = z
    · subst hzz; simp
    · rw [if_neg (show ¬ (j' = j' ∧ z' = z) from fun h => hzz h.2)]
      rw [if_neg]
      intro hQ
      obtain ⟨s, hs1, -, -, -, -, -, hs7, -, -, -⟩ := hLoc l f r k ρ R Ω κ F B P b a ε E Y M τ S X U j'
      obtain ⟨hta, hser⟩ := parameter_mem_and_discPowerSeries_eq_X U j'
      set T := algebraMap (M.Fb (X.w j').1) (U.L (X.w j').1) (M.red (X.w j').1 (X.ta j')) with hT
      have hT1 : T ∈ DiscRegularSpan X B U.L j' := Submodule.subset_span ⟨X.ta j', hta, rfl⟩
      have hsT : s T = PowerSeries.X := by rw [hT, hs1 _ hta, hser]
      have hval : ∀ w : B, ‖w‖ < 1 → Val (U.Q j' w) T w := by
        intro w hw
        have h7 := hs7 T hT1 w hw
        rwa [hsT, show (fun n : ℕ => PowerSeries.coeff n (PowerSeries.X : PowerSeries B) * w ^ n) = fun n => if n = 1 then w else 0 by
          funext n; rw [PowerSeries.coeff_X]; split_ifs with h1 <;> simp [h1], tsum_ite_eq] at h7
      have v1 : (U.Q j' z).1.valuation (T - algebraMap B _ z) < 1 := hval z hz
      have v2 : (U.Q j' z).1.valuation (T - algebraMap B _ z') < 1 := by rw [← hQ]; exact hval z' hz'
      have v3 : (U.Q j' z).1.valuation (algebraMap B (U.L (X.w j').1) (z' - z)) < 1 := by
        rw [show algebraMap B (U.L (X.w j').1) (z' - z) = (T - algebraMap B _ z) - (T - algebraMap B _ z') by rw [map_sub]; ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt v1 v2)
      rw [place_valuation_algebraMap_eq_one₂ _ (sub_ne_zero.2 hzz)] at v3
      exact lt_irrefl _ v3
  · rw [if_neg (fun h => hjj h.1)]
    by_cases hi : (X.w j').1 = (X.w j).1
    · rw [pi_single_finsupp_single_apply hi, if_neg (hq l f r k ρ R Ω κ F B P b a ε E Y M τ S X U j j' z z' hz hz' hjj hi)]
    · rw [Pi.single_eq_of_ne (Ne.symm hi)]; rfl
end PadicSections.G.LocalCurveModels
