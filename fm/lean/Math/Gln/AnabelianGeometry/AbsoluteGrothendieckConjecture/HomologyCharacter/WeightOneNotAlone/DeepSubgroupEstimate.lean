import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.WeightOneNotAlone.PulledBackDerivativeKey
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.WeightOneNotAlone.AlmostAdditiveFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.WeightOneNotAlone.HeisenbergFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.NormBounds.IntegralEntries

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {G F : Type} [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F]

theorem tw_real (c : ℝ) : ∃ k : ℕ, (p : ℝ) ^ ((k : ℝ) + c) * (p : ℝ) ^ (-((k + k : ℕ) : ℤ)) < 1 ∧
    (p : ℝ) ^ (-((k + k : ℕ) : ℤ)) < 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc := Nat.le_ceil c
  have h0 : (0 : ℝ) ≤ (⌈c⌉₊ : ℝ) := Nat.cast_nonneg _
  refine ⟨⌈c⌉₊ + 1, ?_, ?_⟩
  · rw [← Real.rpow_intCast, ← Real.rpow_add (by linarith)]
    refine Real.rpow_lt_one_of_one_lt_of_neg hp ?_
    push_cast; linarith
  · rw [← Real.rpow_intCast]
    refine Real.rpow_lt_one_of_one_lt_of_neg hp ?_
    push_cast; linarith

theorem one_le_max_mul_pow_neg_of_norm_bound [IsTopologicalGroup F] (pr : G →* F) (hpr : Continuous pr) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (hS : Surf p V) (T : Module.End ℂ_[p] (G → ℂ_[p]))
    (l m f : F → ℤ_[p]) (hf : Continuous f) (h : tw_Hs l m f) (k : ℕ)
    (hlk : ∀ u ∈ V, (p : ℤ_[p]) ^ k ∣ l u) (hmk : ∀ u ∈ V, (p : ℤ_[p]) ^ k ∣ m u)
    (hkey : ∀ ψ : V → ℂ_[p], isContinuousHomToCp p V ψ → T (tw_pull p pr V ψ) = tw_pull p pr V ψ)
    (hder : T (tw_pull p pr V (fun _ => 1) * fun y : G => padicIntToComplexPadic p (f (pr y))) =
      tw_pull p pr V (fun _ => 1) * T (fun y : G => padicIntToComplexPadic p (f (pr y))))
    (c : G) (hc : pr c ∈ V) (hfc : f (pr c) = 1) (hTc : T (fun y : G => padicIntToComplexPadic p (f (pr y))) c = 2) (M : ℝ)
    (hb : ∀ e ∈ Pol p (V.comap pr) 3, ∀ C : ℝ, (∀ y : G, ‖e y‖ ≤ C) → ∀ y : G, ‖T e y‖ ≤ M * C) :
    1 ≤ max (M * (p : ℝ) ^ (-((k + k : ℕ) : ℤ))) ((p : ℝ) ^ (-((k + k : ℕ) : ℤ))) := by
  obtain ⟨lam, hlam, hcl⟩ := tw_lift p V hS f hf (tw_hs_one h) (k + k) (fun u hu v hv => by
    have e : f (u * v) - f u - f v = l u * m v := by rw [h.2.2]; ring
    rw [e, pow_add]
    exact mul_dvd_mul (hlk u hu) (hmk v hv))
  have hio : Continuous (rankOneBaseCp p).ι := (rankOneBaseCp p).ι_cont
  have hlc : Continuous (fun y : V => lam y) := hlam.1.domRestrict
  have hψ : isContinuousHomToCp p V (fun y : V => padicIntToComplexPadic p (lam y)) :=
    ⟨hio.comp hlc, fun u v => by simp only [Subgroup.coe_mul, hlam.2 u u.2 v v.2, padicIntToComplexPadic, map_add]⟩
  let q : V → ℂ_[p] := fun y => padicIntToComplexPadic p (f y - lam y)
  have hP : tw_pull p pr V q ∈ Pol p (V.comap pr) 3 :=
    tw_pull_pol p pr hpr V hV q (fun u => padicIntToComplexPadic p (l u)) (fun u => padicIntToComplexPadic p (m u))
      (hio.comp ((hf.comp continuous_subtype_val).sub hlc))
      (fun u v => by
        simp only [q, Subgroup.coe_mul, hlam.2 u u.2 v v.2, h.2.2, padicIntToComplexPadic, map_sub, map_add, map_mul]
        ring)
      (fun u v => by simp only [h.2.1, padicIntToComplexPadic, map_add])
  have hC : ∀ y : G, ‖tw_pull p pr V q y‖ ≤ (p : ℝ) ^ (-((k + k : ℕ) : ℤ)) := fun y => by
    by_cases hy : pr y ∈ V
    · rw [tw_pull_in p pr V q hy]
      exact (Ba.norm_padicIntToComplexPadic_le p _).trans (hcl _ hy)
    · rw [tw_pull_out p pr V q hy, norm_zero]
      positivity
  have hsp : tw_pull p pr V q = (tw_pull p pr V (fun _ => 1) * fun y : G => padicIntToComplexPadic p (f (pr y))) -
      tw_pull p pr V (fun y : V => padicIntToComplexPadic p (lam y)) := by
    funext y
    simp only [Pi.sub_apply, Pi.mul_apply]
    by_cases hy : pr y ∈ V
    · simp only [tw_pull_in p pr V _ hy, q, padicIntToComplexPadic, map_sub, one_mul]
    · simp only [tw_pull_out p pr V _ hy, zero_mul, sub_zero]
  have h1 : T (tw_pull p pr V q) c + -(tw_pull p pr V q c) = 1 := by
    rw [hsp, map_sub, hder, hkey _ hψ]
    simp only [Pi.sub_apply, Pi.mul_apply, tw_pull_in p pr V _ hc, hTc, hfc, padicIntToComplexPadic, map_one]
    ring
  have h2 := IsUltrametricDist.norm_add_le_max (T (tw_pull p pr V q) c) (-(tw_pull p pr V q c))
  rw [h1, norm_one, norm_neg] at h2
  exact h2.trans (max_le_max (hb _ hP _ hC c) (hC c))

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
