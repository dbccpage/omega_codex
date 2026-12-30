import Gln.ArtinConjecture.GaloisFields.Topology.ChainPullback.CoordinateChange
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoordinateChangeLabels
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble
open ArtinGalois.FundamentalChainPullback (lift pullbackChain pbL PullFund card_eq)
open ArtinGalois.OneLevelIndependence (Indep)

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem integ_labelSimplexChain (X : Setup K N) (L : X.Z → GL (Fin N) K) {m : ℕ} (ch : (Fin m → X.Z) →₀ ℤ)
    {A : Type} [AddCommGroup A] (d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) :
    ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) d = ch.sum fun σ n => n • d (List.ofFn fun i => L (σ i)) (X.tag σ).out := by
  unfold labelSimplexChain ArtinSoluble.L.Op.integ
  rw [Finsupp.sum_sum_index (fun a => by simp) (fun a b c => by simp [add_smul])]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [Finsupp.sum_single_index (by simp)]

theorem emb_nonempty : Nonempty (K →+* ℂ) := ⟨(IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom⟩

theorem card_pos (X : Setup K N) : 0 < Fintype.card X.ι := by
  obtain ⟨σ⟩ := (emb_nonempty : Nonempty (K →+* ℂ))
  have hne : X.Φ.Nonempty := by
    by_cases h : σ ∈ X.Φ
    · exact ⟨σ, h⟩
    · exact ⟨_, (X.typ ((starRingEnd ℂ).comp σ)).2 (by
        have : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ := by ext; simp
        rw [this]; exact h)⟩
  have := X.pos
  simp only [Setup.ι, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  exact Nat.mul_pos hne.card_pos (Nat.mul_pos this this)

theorem fib_finite (X Y : Setup K N) (a : FiniteAdelicGeneralLinear₂ K N) :
    {x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U | a⁻¹ * x.out ∈ X.U}.Finite := by
  have := QuotientGroup.discreteTopology Y.opn
  have hf : ((fun u => (QuotientGroup.mk (a * u) : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U)) '' (X.U : Set (FiniteAdelicGeneralLinear₂ K N))).Finite :=
    (X.cptU.image (continuous_quotient_mk'.comp (continuous_const.mul continuous_id))).finite_of_discrete
  refine hf.subset fun x hx => ⟨a⁻¹ * x.out, hx, ?_⟩
  simp only [mul_inv_cancel_left, QuotientGroup.out_eq']

theorem tag_lift (X Y : Setup K N) (σ : Fin (Fintype.card X.ι) → X.Z) (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) :
    Y.tag (lift X Y σ x) = x := by
  unfold Setup.tag
  rw [dif_pos (card_pos Y)]
  rfl

theorem labels_lift (X Y : Setup K N) (L : X.Z → GL (Fin N) K) (σ : Fin (Fintype.card X.ι) → X.Z)
    (hσ : ∀ i j, (σ i).2 = (σ j).2) (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) (hx : (X.tag σ).out⁻¹ * x.out ∈ X.U) :
    (List.ofFn fun i => pbL X Y L (lift X Y σ x i)) = List.ofFn fun i => L (σ i) := by
  rw [List.ofFn_congr (card_eq X Y).symm (fun i => L (σ i))]
  congr 1
  funext i
  have h1 : (QuotientGroup.mk x.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = X.tag σ := by
    rw [← QuotientGroup.out_eq' (X.tag σ)]
    exact (QuotientGroup.eq.mpr hx).symm
  have h2 : X.tag σ = (σ (Fin.cast (card_eq X Y) i)).2 := by
    unfold Setup.tag
    rw [dif_pos (card_pos X)]
    exact hσ _ _
  show L (ArtinGalois.FundamentalChainPullback.phi Y X (ArtinGalois.FundamentalChainPullback.phi X Y (σ (Fin.cast (card_eq X Y) i)).1),
    (QuotientGroup.mk x.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) = _
  rw [ArtinGaloisProofs.CoordinateChangeLabels.phi_phi, h1, h2]

theorem integ_labelled_pullbackChain (X Y : Setup K N) (L : X.Z → GL (Fin N) K)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (hch : ∀ σ ∈ ch.support, ∀ i j, (σ i).2 = (σ j).2)
    (A : Type) [AddCommGroup A] (d : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → A) :
    ArtinSoluble.L.Op.integ (labelSimplexChain Y (pbL X Y L) (pullbackChain X Y ch)) d =
      ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) fun t a => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U, if a⁻¹ * x.out ∈ X.U then d t x.out else 0 := by
  rw [integ_labelSimplexChain, integ_labelSimplexChain]
  unfold pullbackChain
  rw [Finsupp.sum_sum_index (fun a => by simp) (fun a b c => by simp [add_smul])]
  refine Finsupp.sum_congr fun σ hσ => ?_
  set S := (fib_finite X Y (X.tag σ).out).toFinset with hS
  rw [finsum_eq_sum_of_support_subset _ (s := S) (by
        intro x hx
        rw [Function.mem_support] at hx
        rw [hS, Set.Finite.coe_toFinset]
        by_contra h
        exact hx (if_neg h)),
      finsum_eq_sum_of_support_subset _ (s := S) (by
        intro x hx
        rw [Function.mem_support] at hx
        rw [hS, Set.Finite.coe_toFinset]
        by_contra h
        exact hx (if_neg h))]
  rw [← Finsupp.sum_finsetSum_index (fun a => by simp) (fun a b c => by simp [add_smul]), Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : (X.tag σ).out⁻¹ * x.out ∈ X.U := by
    rw [hS, Set.Finite.mem_toFinset] at hx; exact hx
  rw [if_pos hx', if_pos hx', Finsupp.sum_single_index (by simp), tag_lift,
    labels_lift X Y L σ (hch σ hσ) x hx']

end ArtinGaloisProofs.CoordinateChangeLabels
