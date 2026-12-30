import Gln.ArtinConjecture.GaloisFields.Topology.SimplicialFans.ComponentFanCover
import Gln.ArtinConjecture.GaloisFields.Topology.ComponentFans.ConeTranslation

set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OrderedFanFaceToFace
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan ArtinGalois.FineOrderedFan ArtinGalois.SmallRelativeCycleSubdivision ArtinGaloisProofs.OrderedFanOfComponentFan

theorem act_injective {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (g : GL (Fin N) K) :
    Function.Injective (X.act g) := fun a b hab => by
  have h := congrArg (X.act g⁻¹) hab
  rwa [← ArtinGaloisProofs.StabilizerFiniteness.act_mul, ← ArtinGaloisProofs.StabilizerFiniteness.act_mul, inv_mul_cancel, ArtinGaloisProofs.StabilizerFiniteness.act_one, ArtinGaloisProofs.StabilizerFiniteness.act_one] at h

theorem act_sum {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) (g : GL (Fin N) K) {d : ℕ}
    (t : Fin d → ℝ) (s : Fin d → X.H) : X.act g (∑ i, t i • s i) = ∑ i, t i • X.act g (s i) := by
  rw [← ArtinGaloisProofs.CapProductCycle.hermitianActionLinear_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

theorem typedFan_of_componentFans (h : CFanEx2) : FineFanForAllSetups := by
  intro K _ _ N X o hS ε hε
  have hd : 0 < Fintype.card X.ι := by
    obtain ⟨φ⟩ := Fintype.card_pos_iff.1 (ArtinGaloisProofs.z4trunc.card_pos X)
    exact Fintype.card_pos_iff.2 ⟨(φ, ⟨0, X.pos⟩, ⟨0, X.pos⟩)⟩
  let rel : Setoid (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :=
    { r := fun q q' => ∃ g : GL (Fin N) K, iK K N g • q = q'
      iseqv := ⟨fun q => ⟨1, by rw [map_one, one_smul]⟩,
        fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, map_inv, inv_smul_smul]⟩,
        fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g' * g, by rw [map_mul, mul_smul, hg, hg']⟩⟩ }
  let rep : FiniteAdelicGeneralLinear₂ K N ⧸ X.U → FiniteAdelicGeneralLinear₂ K N ⧸ X.U := fun q => (Quotient.mk rel q).out
  have hrep : ∀ q, ∃ g : GL (Fin N) K, iK K N g • rep q = q := fun q => Quotient.mk_out (s := rel) q
  have hrep_eq : ∀ q q', (∃ g : GL (Fin N) K, iK K N g • q = q') → rep q = rep q' := fun q q' hq => by
    show (Quotient.mk rel q).out = (Quotient.mk rel q').out
    rw [Quotient.sound (s := rel) hq]
  have hrep_rep : ∀ q, rep (rep q) = rep q := fun q => hrep_eq _ _ (hrep q)
  choose S hSC hSF hSI using fun q => h K N X o hS ε hε q
  let T : Set (Fin (Fintype.card X.ι) → X.Z) :=
    {σ | ∃ (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U), ∃ s ∈ S (rep q), σ = tr X g (lift X s (rep q))}
  have hnorm : ∀ σ ∈ T, ∀ (g₀ : GL (Fin N) K) (q₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U), X.tag σ = iK K N g₀ • rep q₀ →
      ∃ s₁ ∈ S (rep q₀), σ = tr X g₀ (lift X s₁ (rep q₀)) := by
    rintro σ ⟨g, q, s, hs, rfl⟩ g₀ q₀ ht
    rw [tr_lift, tag_lift X hd] at ht
    have hr : rep q = rep q₀ := by
      rw [← hrep_rep q, ← hrep_rep q₀]
      exact hrep_eq _ _ ⟨g₀⁻¹ * g, by rw [map_mul, mul_smul, ht, map_inv, inv_smul_smul]⟩
    rw [hr] at hs ⊢
    have hh : iK K N (g₀⁻¹ * g) • rep q₀ = rep q₀ := by
      rw [map_mul, mul_smul, ← hr, ht, hr, map_inv, inv_smul_smul]
    refine ⟨_, (hSC (rep q₀)).1 _ hh s hs, ?_⟩
    conv_rhs => rw [← hh, ← tr_lift, ← ArtinGaloisProofs.z4comb.tr_mul, mul_inv_cancel_left]
  have hmemT : ∀ (g : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U), ∀ s ∈ S (rep q), tr X g (lift X s (rep q)) ∈ T :=
    fun g q s hs => ⟨g, q, s, hs, rfl⟩
  refine ⟨T, { inv := ?_, fine := ?_, nd := ?_, cov := ?_, f2f := ?_, lf := ?_ }⟩
  · rintro g' σ ⟨g, q, s, hs, rfl⟩
    rw [← ArtinGaloisProofs.z4comb.tr_mul]
    exact hmemT _ q s hs
  · rintro σ ⟨g, q, s, hs, rfl⟩
    obtain ⟨hc, hn⟩ := (hSC (rep q)).2.1 s hs
    exact ⟨fun i => ArtinGaloisProofs.StabilizerFiniteness.act_cone X g (hc i), fun i j => rfl, fun i j => near_act X ε g (hn i j)⟩
  · rintro σ ⟨g, q, s, hs, rfl⟩
    rw [ArtinGaloisProofs.OrientationInvariance.orient_tr]
    exact (hSC (rep q)).2.2.1 s hs
  · rintro ⟨y, q⟩ hy
    obtain ⟨g₀, hg₀⟩ := hrep q
    obtain ⟨s, hs, t, ht, hys⟩ := hSI (rep q) (X.act g₀⁻¹ y) (ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ hy)
    refine ⟨_, hmemT g₀ q s hs, ⟨fun i => hg₀, t, ht, ?_⟩⟩
    show y = ∑ i, t i • X.act g₀ (s i)
    rw [← act_sum, ← hys, act_act_inv]
  · intro q'
    obtain ⟨g₀, hg₀⟩ := hrep q'
    have hset : ∀ s, lift X s q' ∈ T → ∃ s₁ ∈ S (rep q'), s = fun i => X.act g₀ (s₁ i) := by
      intro s hs
      obtain ⟨s₁, hs₁, he⟩ := hnorm _ hs g₀ q' (by rw [tag_lift X hd, hg₀])
      rw [tr_lift, hg₀] at he
      exact ⟨s₁, hs₁, lift_injective X he⟩
    intro s hs s' hs' t t' ht ht' heq i
    obtain ⟨s₁, hs₁, rfl⟩ := hset s hs
    obtain ⟨s₁', hs₁', rfl⟩ := hset s' hs'
    have h1 : ∑ i, t i • s₁ i = ∑ i, t' i • s₁' i := by
      apply act_injective X g₀
      rw [act_sum, act_sum]
      exact heq
    obtain ⟨h2, h3⟩ := hSF (rep q') s₁ hs₁ s₁' hs₁' t t' ht ht' h1 i
    exact ⟨h2, fun hne => congrArg (X.act g₀) (h3 hne)⟩
  · rintro ⟨y, q⟩ hy
    obtain ⟨g₀, hg₀⟩ := hrep q
    obtain ⟨V, hV, hVf⟩ := (hSC (rep q)).2.2.2.2.2.1 (X.act g₀⁻¹ y) (ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ hy)
    refine ⟨X.act g₀⁻¹ ⁻¹' V, (ArtinGaloisProofs.StabilizerFiniteness.act_cont X g₀⁻¹).continuousAt.preimage_mem_nhds hV, ?_⟩
    refine (hVf.image fun s => tr X g₀ (lift X s (rep q))).subset ?_
    rintro σ ⟨hσ, w, hwV, hw⟩
    have htag : X.tag σ = q := by
      simp only [Setup.tag, hd, dif_pos]
      exact hw.1 ⟨0, hd⟩
    obtain ⟨s₁, hs₁, rfl⟩ := hnorm σ hσ g₀ q (by rw [htag, hg₀])
    obtain ⟨t, ht, hwt⟩ := hw.2
    have hwc : w ∈ closure (X.openSimplexCone (tr X g₀ (lift X s₁ (rep q)))) := by
      rw [show w = _ from hwt]
      exact mem_closure_openSimplexCone X _ t ht
    exact ⟨s₁, ⟨hs₁, ⟨_, closure_openSimplexCone_tr_inv X g₀ hwc, hwV⟩⟩, rfl⟩

end ArtinGaloisProofs.OrderedFanFaceToFace
