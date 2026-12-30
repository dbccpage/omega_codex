import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.SlabPairingFubini
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

def ModulusRationalInvariant : Prop := ForallSetups fun K _ _ N X => ∀ (g : GL (Fin N) K) (z : X.Z), z.1 ∈ X.cone →
  X.m (X.act g z.1, iK K N g • z.2) = X.m z

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem eqv_of_closed {dual : Bool} {n : ℕ} {η : X.ValuedDifferentialForm n} (h : X.Closed dual η) : X.Eqv dual η :=
  ⟨h.smooth, h.eqv, h.lev, h.scale, h.basic⟩

theorem out_smul (g : GL (Fin N) K) (c : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : ∃ u ∈ X.U, (iK K N g • c).out = iK K N g * c.out * u := by
  have h : (QuotientGroup.mk (iK K N g * c.out) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = iK K N g • c := by
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl
  have h2 := QuotientGroup.mk_out_eq_mul X.U (iK K N g * c.out)
  obtain ⟨u, hu⟩ := h2
  refine ⟨u, u.2, ?_⟩
  rw [← h]
  exact hu

end

theorem slab_pairing_domain_independent_dual (hT : TopInv) (hM : ModulusRationalInvariant) (hQ : Quo) {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
    (D D' : Set X.Z) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (hD : X.IsStrictFundamentalDomain D) (hD' : X.IsStrictFundamentalDomain D') (h' : X.Closed true η')
    (h : X.Closed false η) (A : X.ValuedDifferentialForm X.q') (hA : X.Eqv true A) : X.pair D' A η = X.pair D A η := by
  set T : X.Z → ℂ := fun z => X.top z.1 (A z.1 z.2.out) (η z.1 z.2.out) with hTdef
  have hF := ((hQ K N X D η' η hD h' h).2 η (eqv_of_closed X h)).2.2 (fun x a => (X.slab D').indicator T (x, (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)))
    (fun a u hu x => by
      rw [show ((a * u : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) from
        (QuotientGroup.eq.2 (by simpa using hu)).symm])
  have hslab : ∀ z ∈ X.slab D', z.1 ∈ X.cone := fun z hz => hD'.2.1 z hz.1
  have hind : (fun z : X.Z => X.cone.indicator (fun x => (X.slab D').indicator T (x, (z.2.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) z.1) =
      (X.slab D').indicator T := by
    funext z
    simp only [QuotientGroup.out_eq']
    by_cases hz : z ∈ X.slab D'
    · rw [Set.indicator_of_mem (hslab z hz)]
    · rw [Set.indicator_of_notMem hz]
      by_cases hc : z.1 ∈ X.cone
      · rw [Set.indicator_of_mem hc, Set.indicator_of_notMem hz]
      · rw [Set.indicator_of_notMem hc]
  have hint : IntegrableOn T (X.slab D') X.μ := (hQ K N X D' η' η hD' h' h).1 A hA
  rw [hind] at hF
  have hF' := hF ((integrable_indicator_iff (measurableSet_slab₆ X hD'.1)).2 hint)
  unfold Setup.pair
  rw [← integral_indicator (measurableSet_slab₆ X hD'.1), hF', ← integral_indicator (measurableSet_slab₆ X hD.1),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (fun x hx => Set.indicator_of_notMem (fun h => hx h.1) _)]
  refine setIntegral_congr_fun hD.1 fun z hz => ?_
  have hzc : z.1 ∈ X.cone := hD.2.1 z hz
  obtain ⟨g₀, hg₀, hu⟩ := hD'.2.2 z hzc
  have hterm : ∀ g : GL (Fin N) K, ((Algebra.norm ℚ g.val.det : ℚ) ^ 2 : ℂ) ^ ((N : ℂ) / 2) *
      (X.slab D').indicator T (X.act g z.1, ((iK K N g * z.2.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) =
      if g = g₀ then (X.slab D).indicator T z else 0 := by
    intro g
    have hmk : ((iK K N g * z.2.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = iK K N g • z.2 := by
      conv_rhs => rw [← QuotientGroup.out_eq' z.2]
      rfl
    rw [hmk]
    have hm := hM K N X g z hzc
    split_ifs with hg
    · subst hg
      have hmem : (X.act g z.1, iK K N g • z.2) ∈ X.slab D' ↔ z ∈ X.slab D := by
        simp only [Setup.slab, Set.mem_ofPred_eq, hm]
        exact ⟨fun h => ⟨hz, h.2⟩, fun h => ⟨hg₀, h.2⟩⟩
      by_cases hs : z ∈ X.slab D
      · rw [Set.indicator_of_mem (hmem.2 hs), Set.indicator_of_mem hs]
        obtain ⟨u, huU, hue⟩ := out_smul X g z.2
        simp only [hTdef, hue, h.lev u huU _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hzc), hA.lev u huU _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hzc)]
        exact hT K N X A η hA (eqv_of_closed X h) g z.1 hzc z.2.out
      · rw [Set.indicator_of_notMem (fun h => hs (hmem.1 h)), Set.indicator_of_notMem hs, mul_zero]
    · have : (X.act g z.1, iK K N g • z.2) ∉ X.slab D' := fun h => hg (hu g h.1)
      rw [Set.indicator_of_notMem this, mul_zero]
  simp only [hterm]
  rw [tsum_ite_eq]

end ArtinGaloisProofs.SlabStokes
