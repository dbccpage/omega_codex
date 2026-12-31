import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.LatticeMembership
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

omit [Fact (7 ≤ p)] [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] in
theorem co_one_le (𝔉 : Vec.Frame N F) (l : F.Idx N) : ‖𝔉.co (1 : Vec.Mat K N) l‖ ≤ 1 := by
  classical
  have h : 𝔉.co.symm (Pi.single 𝔉.o 1) = (1 : Vec.Mat K N) := by
    have := 𝔉.sum_co (𝔉.co.symm (Pi.single 𝔉.o 1))
    rw [LinearEquiv.apply_symm_apply, Finset.sum_eq_single 𝔉.o] at this
    · rw [← this]; simp [𝔉.B_o]
    · intro i _ hi; simp [hi]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  rw [← h, LinearEquiv.apply_symm_apply]
  by_cases hl : l = 𝔉.o
  · subst hl; simp
  · simp [hl]

omit [Fact (7 ≤ p)] [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] in
theorem latPt_mem_U (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ (k : Vec.Two N F →₀ ℕ) (x : GL (Fin N) K),
    (x : Vec.Mat K N) = Vec.latPt (𝔉.b j) k → (x, (1 : GL (Fin N) K)) ∈ 𝔉.U j := by
  have hev : ∀ᶠ j in atTop, ∀ (i : Vec.Two N F) (l : F.Idx N), ‖𝔉.co (𝔉.b j i) l‖ ≤ 1 := by
    refine eventually_all.2 fun i => eventually_all.2 fun l => ?_
    have hp : ‖((p : ℚ_[p]))‖ < 1 := Padic.norm_p_lt_one
    have h2 : Tendsto (fun n => (‖(p : ℚ_[p])‖ ^ 2) ^ n * ‖𝔉.co (𝔉.b₀ i) l‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (pow_lt_one₀ (norm_nonneg _) hp two_ne_zero)).mul_const ‖𝔉.co (𝔉.b₀ i) l‖
    filter_upwards [h2.eventually_le_const one_pos] with j hj
    have hb : 𝔉.b j i = ((p : ℚ_[p]) ^ (2 * j)) • 𝔉.b₀ i := by
      simp [Vec.Frame.b]
    rw [hb, map_smul, Pi.smul_apply, norm_smul, norm_pow, pow_mul]
    exact hj
  filter_upwards [hev] with j hj k x hx
  refine ⟨fun l => ?_, fun l => ?_, ?_⟩
  · simp only
    rw [hx, Vec.latPt, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (co_one_le F 𝔉 l) ?_)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [map_nsmul, Pi.smul_apply]
    exact (IsUltrametricDist.norm_nsmul_le _ _).trans (hj i l)
  · simpa using co_one_le F 𝔉 l
  · refine ⟨fun i => (k i : ℤ_[p]), ?_⟩
    simp only [Units.val_one, mul_one, hx, Vec.latPt, add_sub_cancel_left]
    simp [Nat.cast_smul_eq_nsmul]

omit [Fact (7 ≤ p)] [HasQuad K] [NeZero N] in
theorem algebraMap_gOf (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, ∀ (a b : GL (Fin N) K) (m : Emb p K → Fin N → Fin N → ℕ)
    (D : Emb p K → ℤ) (Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K), algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b m D →
    (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (gOf 𝔉 j Ω k)) = fun k : Vec.Two N F →₀ ℕ =>
      ext0 (fun x => monom m D (a * x⁻¹ * b) * algebraMap (NormalClosureIntegers K) ℂ_[p] (nrmInv x)) (Vec.latPt (𝔉.b j) k) := by
  filter_upwards [ArtinAllFieldsProofs.AnalyticPairing.Frame.eventually_latPt_inv_mem (F := F) 𝔉] with j hj a b m D Ω hΩ
  funext k
  by_cases hu : ∃ x : GL (Fin N) K, (x : Vec.Mat K N) = Vec.latPt (𝔉.b j) k
  · obtain ⟨x, hx⟩ := hu
    have hval : Function.Injective (Units.val : GL (Fin N) K → Vec.Mat K N) := Units.val_injective
    have h := congrFun hΩ (x⁻¹, 1)
    simp only [Function.comp_apply, stdFn, Set.indicator_of_mem (hj k x hx), mul_one] at h
    simp only [gOf, ext0]
    rw [← hx, hval.extend_apply, hval.extend_apply, map_mul, h]
  · simp only [gOf, ext0]
    rw [Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu]
    simp

end ArtinAllFieldsProofs.AnalyticPairing
