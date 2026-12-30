import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DirectionInvariance.DerivativeCommutes

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DirectionInvariance
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree Dat co)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon MemKerAbelianisationModPow Frame Ctx)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient One O3)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {V : Subgroup F}

theorem inertiaAction_mem_QQ {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ} (hF : Frame p ρ V H x w)
    {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) {D : Set (ℕ × ℕ)} {m : F → ℂ_[p]} (hm : (fun v : V => m v) ∈ BidegreeSpan p ρ V D) :
    (fun v : V => inertiaFunctionConj (ac p ρ) σ m v) ∈ BidegreeSpan p ρ V D := by
  obtain ⟨hHo, hH0, hK, hx, -, -, hQ⟩ := hF
  set σ0 : H0 := ⟨σ, hH0 hσ⟩
  have hac : ∀ y, ac p ρ σ y = ρ σ0 y := fun y => by simp [ac, σ0, hH0 hσ]
  have hu : ∀ v : V, ρ σ0 (v : F) ∈ V := fun v => (hK σ0 hσ v).mpr v.2
  obtain ⟨Φ, hΦs, hΦe⟩ := (hQ D _).mp hm
  set χ : Fin R → ℂ_[p] := fun i => inertiaInvRingHom σ (cyclotomicCharPow p σ (w i : ℤ))
  refine (hQ D _).mpr ⟨∑ s ∈ Φ.support, MvPolynomial.monomial s (inertiaInvRingHom σ (Φ.coeff s) * ∏ i, χ i ^ s i),
    fun s hs => ?_, fun v => ?_⟩
  · obtain ⟨s', hs', hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)]
    exact hΦs s' hs'
  · have e1 : m (ρ σ0 v) = _ := hΦe ⟨ρ σ0 v, hu v⟩
    have hxi : ∀ i, x i ⟨ρ σ0 v, hu v⟩ = cyclotomicCharPow p σ (w i : ℤ) * (σ • x i v) :=
      fun i => (hx i).2.2 σ0 hσ v (hu v)
    rw [inertiaFunctionConj_apply, hac, e1, MvPolynomial.eval_eq', map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul, map_prod,
      mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hxi, map_pow, map_mul, inertiaInvRingHom_smul, mul_pow]

theorem form_eq_zero_of_supportedInBidegrees_disjoint {S D : Set (ℕ × ℕ)} {l : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hl : SupportedInBidegrees p ρ V S l) (hD : ∀ d ∈ D, d ∉ S)
    {m : F → ℂ_[p]} (hm : (fun v : V => m v) ∈ BidegreeSpan p ρ V D) : l m = 0 := by
  have hx : ∀ (h : V → ℂ_[p]) (v : V), xt p V 1 h v = h v := fun h v => by simp [xt]
  have key : ∀ h ∈ BidegreeSpan p ρ V D, ∀ m : F → ℂ_[p], (∀ v : V, m v = h v) → l m = 0 := fun h hh => by
    induction hh using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨d, hd, hh⟩ := hh
      exact fun m e => hl.2 d (hD d hd) m (by rw [funext e]; exact hh)
    | zero => exact fun m e => hl.1 m fun v hv => e ⟨v, hv⟩
    | add a b _ _ ha hb =>
      intro m e
      have := hb (m - xt p V 1 a) fun v => by simp [e, hx]
      rwa [map_sub, ha _ (hx a), sub_zero] at this
    | smul c a _ ha =>
      intro m e
      have := hl.1 (m - c • xt p V 1 a) fun v hv => by simp [e ⟨v, hv⟩, hx a ⟨v, hv⟩]
      rwa [map_sub, map_smul, ha _ (hx a), smul_zero, sub_zero] at this
  exact key _ hm m fun _ => rfl

theorem smul_inertiaInvRingHom (σ : padicInertiaSubgroup p) (z : ℂ_[p]) : σ • inertiaInvRingHom σ z = z := smul_inv_smul σ z

theorem padicInertiaSubgroup_smul_zero₂ (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 := smul_zero σ

def inertiaTwistedForm {X : Type} (a : padicInertiaSubgroup p → X → X) (σ : padicInertiaSubgroup p) (l : (X → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) :
    (X → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] where
  toFun m := σ • l (inertiaFunctionConj a σ m)
  map_add' f g := by simp only [map_add, h2b_e0]
  map_smul' c f := by
    rw [inertiaFunctionConj_smul, map_smul, smul_eq_mul, h2b_e0, map_mul, ← h2b_e0, ← h2b_e0, smul_inertiaInvRingHom]
    rfl

theorem action_mem_abelianisationKernel [IsTopologicalGroup F] (σ : H0) (hc : Continuous (ρ σ)) (hK : ∀ u : F, ρ σ u ∈ V ↔ u ∈ V)
    (hN : ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) {z : F} (hz : z ∈ AbelianisationKernel p V) : ρ σ z ∈ AbelianisationKernel p V := by
  obtain ⟨h, h0⟩ := hz
  refine ⟨(hK z).2 h, fun φ hφ => h0 (fun v => φ ⟨ρ σ v, (hK v).2 v.2⟩)
    ⟨⟨hφ.1.1.comp ((hc.comp continuous_subtype_val).subtype_mk _), fun u v => ?_⟩, fun r hr => hφ.2 _ (hN r hr)⟩⟩
  rw [← hφ.1.2]
  exact congrArg φ (Subtype.ext (map_mul (ρ σ) _ _))

end
end AbsoluteGrothendieck.DepthThreeToAllJets.DirectionInvariance
