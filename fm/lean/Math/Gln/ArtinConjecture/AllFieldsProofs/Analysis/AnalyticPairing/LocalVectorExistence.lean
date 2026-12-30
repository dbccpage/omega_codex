import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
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

theorem exists_isVecA (hS : S.IsUniv) (𝔉 : Vec.Frame N F) : ∀ᶠ j in atTop, IsVecA F S 𝔉 j (famVec F S 𝔉 j) := by
  obtain ⟨M, hM⟩ := exists_gt (p ^ 3 * (Fintype.card (Vec.Two N F) + 1))
  filter_upwards [Vec.OverconvergentProduct.eventually_small 𝔉 (pow_pos (Pow.inv_p_pos p) (M * 2)) zero_lt_one] with j ⟨ε, _, u, hs⟩
  refine Classical.epsilon_spec (p := IsVecA F S 𝔉 j) ?_
  have u1 := Pow.norm_of_sub_one ((hs.near (.inl 𝔉.o)).trans_lt (Pow.inv_p_lt p))
  have hd : E.ℓ (S.π (u (.inl 𝔉.o))) ≠ 1 := fun e => by
    have := hs.main
    rw [(S.ker _ u1).1 e, zero_div, norm_zero] at this
    exact zero_ne_one this
  have hi : IsPoint (algebraMap (NormalClosureIntegers K) ℂ_[p]) := by
    obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible (NormalClosureIntegers K)
    refine ⟨1, ‖ϖ.1‖, norm_nonneg _, not_le.1 fun l => h.not_dvd_one (NormalClosureIntegers.dvd_iff.2 (by simpa using l)), fun k a m => ?_⟩
    rw [h.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, NormalClosureIntegers.dvd_iff] at m
    rw [CritCl.norm_algebraMap_OK]; simpa using m
  obtain ⟨R, _, _, _, _, ι, ψ, T, t, c, out, hι, hψ, eT, t0, t1, hT, hT', hp, deep, nul, pts⟩ :=
    Vec.OverconvergentProduct.exists_ring (i := algebraMap (NormalClosureIntegers K) ℂ_[p]) hi hS.D_eq hd (M * 2)
  obtain ⟨κ, k0, k1, k2⟩ := 𝔉.isThin.exists_kernel 𝔈 (ι.comp (algebraMap (Z2 p) (NormalClosureIntegers K))) (fun z => hι _) T t0 t1 hT hT'
    (hp.trans (pow_le_pow_of_le_one t0.le t1.le (by rw [Nat.mul_succ] at hM; omega))) (g := 𝔉.g j)
    (mul_mem (Vec.weil_mem 𝔈 _) (prod_mem fun _ _ => Vec.weil_mem 𝔈 _))
  exact ⟨_, M, ε, u, R, ‹_›, ‹_›, ‹_›, ‹_›, ι, ψ, T, t, c, out, κ, hM, hs, hι, hψ, eT, t0, t1, hT, hT', hp, deep, nul, pts,
    k0, k1, k2, fun _ _ => rfl⟩

end ArtinAllFieldsProofs.AnalyticPairing
