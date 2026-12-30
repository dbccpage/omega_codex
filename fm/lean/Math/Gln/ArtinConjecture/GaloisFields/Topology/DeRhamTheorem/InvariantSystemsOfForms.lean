import Gln.ArtinConjecture.GaloisFields.Topology.DeRhamTheorem.AlternatingSumsOfForms
import Gln.ArtinConjecture.GaloisFields.Topology.DeRhamTheorem.SurjectivityByWhitneyForms
import Gln.ArtinConjecture.GaloisFields.Topology.FiniteDimensionality.LinearityOfClosedForms
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.DeRhamInjectivity
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.WhitneyFormsOnLists ArtinGalois.DeRhamListComparison ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {k m : ℕ}

abbrev Sys (k m : ℕ) : Type := (Fin (k + 1) → GL (Fin N) K) → X.ValuedDifferentialForm m

def rhoL (g : GL (Fin N) K) : (X.δ → ℂ) →L[ℝ] (X.δ → ℂ) :=
  LinearMap.toContinuousLinearMap ((X.ρ false g).mulVecLin.restrictScalars ℝ)

theorem rhoContinuousLinearMap_apply (g : GL (Fin N) K) (v : X.δ → ℂ) : rhoL X g v = X.ρ false g *ᵥ v := rfl

structure IsSmoothInvariantSystem (F : Sys X k m) : Prop where
  smooth : ∀ t a, ContDiffOn ℝ ∞ (F t · a) X.cone
  eqv : ∀ g t, ∀ x ∈ X.cone, ∀ a v,
    F (fun i => g * t i) (X.act g x) (iK K N g * a) (fun i => X.act g (v i)) = X.ρ false g *ᵥ F t x a v
  lev : ∀ t, ∀ u ∈ X.U, ∀ x ∈ X.cone, ∀ a, F t x (a * u) = F t x a

def dl (F : Sys X k m) : Sys X (k + 1) m := fun t x a => ∑ j : Fin (k + 2), sg j.val • F (t ∘ j.succAbove) x a

def dd (F : Sys X k m) : Sys X k (m + 1) := fun t x a => extDeriv (F t · a) x

variable {X}

theorem IsSmoothInvariantSystem.diff {F : Sys X k m} (h : IsSmoothInvariantSystem X F) (t : Fin (k + 1) → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H}
    (hx : x ∈ X.cone) : DifferentiableAt ℝ (F t · a) x :=
  ((h.smooth t a).differentiableOn (by simp)).differentiableAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)

theorem IsSmoothInvariantSystem.sub {F G : Sys X k m} (h : IsSmoothInvariantSystem X F) (h' : IsSmoothInvariantSystem X G) : IsSmoothInvariantSystem X (F - G) where
  smooth t a := (h.smooth t a).sub (h'.smooth t a)
  eqv g t x hx a v := by
    simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, h.eqv g t x hx a v, h'.eqv g t x hx a v, mulVec_sub]
  lev t u hu x hx a := by simp only [Pi.sub_apply, h.lev t u hu x hx a, h'.lev t u hu x hx a]

theorem IsSmoothInvariantSystem.dl {F : Sys X k m} (h : IsSmoothInvariantSystem X F) : IsSmoothInvariantSystem X (dl X F) where
  smooth t a := ContDiffOn.sum fun j _ => (h.smooth (t ∘ j.succAbove) a).const_smul (sg j.val)
  eqv g t x hx a v := by
    simp only [ArtinGaloisProofs.DeRhamInjectivity.dl, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, mulVec_sum,
      mulVec_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [← h.eqv g (t ∘ j.succAbove) x hx a v]; rfl
  lev t u hu x hx a := Finset.sum_congr rfl fun j _ => by rw [h.lev _ u hu x hx a]

theorem IsSmoothInvariantSystem.dd {F : Sys X k m} (h : IsSmoothInvariantSystem X F) : IsSmoothInvariantSystem X (dd X F) where
  smooth t a := d_smooth (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (h.smooth t a)
  eqv g t x hx a v := by
    have := d_eqv (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM X g) (rhoL X g) (fun y hy => ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hy)
      (h.smooth t a) (h.smooth (fun i => g * t i) (iK K N g * a))
      (fun y hy w => h.eqv g t y hy a w) hx v
    exact this
  lev t u hu x hx a := by
    refine Filter.EventuallyEq.extDeriv_eq ?_
    filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy using h.lev t u hu y hy a

theorem systemExtDeriv_systemExtDeriv {F : Sys X k m} (h : IsSmoothInvariantSystem X F) (t : Fin (k + 1) → GL (Fin N) K) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) :
    dd X (dd X F) t x a = 0 :=
  extDeriv_extDeriv_apply (r := 2) (((h.smooth t a).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)).of_le
    (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) (by simp)

theorem dd_dl_comm {F : Sys X k m} (h : IsSmoothInvariantSystem X F) (t : Fin (k + 2) → GL (Fin N) K) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) :
    dd X (dl X F) t x a = dl X (dd X F) t x a :=
  d_sum Finset.univ (fun j : Fin (k + 2) => sg j.val) (fun j y => F (t ∘ j.succAbove) y a) fun j _ => h.diff _ a hx

theorem systemExtDeriv_sub {F G : Sys X k m} (h : IsSmoothInvariantSystem X F) (h' : IsSmoothInvariantSystem X G) (t : Fin (k + 1) → GL (Fin N) K) {x : X.H}
    (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N) : dd X (F - G) t x a = dd X F t x a - dd X G t x a :=
  d_sub (h.diff t a hx) (h'.diff t a hx)

theorem systemCoboundary_sub (F G : Sys X k m) : dl X (F - G) = dl X F - dl X G := by
  funext t x a
  simp only [dl, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem systemCoboundary_systemCoboundary (F : Sys X k m) (t : Fin (k + 3) → GL (Fin N) K) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) : dl X (dl X F) t x a = 0 := by
  simp only [dl, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  refine Finset.sum_ninvolution (fun p : Fin (k + 3) × Fin (k + 2) => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_
    (fun _ => Finset.mem_univ _) ?_
  · intro ⟨i, j⟩
    have e : (t ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove = (t ∘ i.succAbove) ∘ j.succAbove := by
      funext l; simp [Fin.succAbove_succAbove_succAbove_predAbove]
    dsimp only
    rw [e]
    ext1 v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply]
    rw [← add_smul, show sg i.val * sg j.val + sg (i.succAbove j).val * sg (j.predAbove i).val = 0 by
      simp only [sg, ← pow_add, Fin.neg_one_pow_succAbove_add_predAbove]; ring, zero_smul]
  · intro ⟨i, j⟩ _ h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · intro ⟨i, j⟩
    simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

theorem rad_prim {W : Sys X k (m + 1)} (hW : IsSmoothInvariantSystem X W) (hc : ∀ t, ∀ x ∈ X.cone, ∀ a, dd X W t x a = 0) :
    ∃ F : Sys X k m, IsSmoothInvariantSystem X F ∧ ∀ t, ∀ x ∈ X.cone, ∀ a, dd X F t x a = W t x a := by
  have hcv := ArtinGaloisProofs.DeRhamCocycleStokes.cone_convex X
  have hp : ∀ g, ptγ X g ∈ X.cone := ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X
  choose α h1 h2 h3 using fun (t : Fin (k + 1) → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) =>
    ArtinGalois.StokesWedgeAlexanderWhitney.radialHomotopy_holds X.H (X.δ → ℂ) X.cone (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hcv m (W t · a)
      ⟨hW.smooth t a, fun x hx => hc t x hx a⟩ (ptγ X (t 0)) (hp _)
  refine ⟨fun t x a => α t a x, ⟨fun t a => h1 t a, fun g t x hx a v => ?_, fun t u hu x hx a => ?_⟩,
    fun t x hx a => h3 t a x hx⟩
  · show α (fun i => g * t i) (iK K N g * a) (X.act g x) (fun i => X.act g (v i)) = _
    rw [h2 _ _ _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx), h2 t a x hx, ArtinGaloisProofs.HeckeTermCochains.ptγ_mul]
    exact rad_eqv (o' := (W (fun i => g * t i) · (iK K N g * a))) hcv (ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM X g) (rhoL X g)
      (hW.smooth t a).continuousOn (fun y hy w => hW.eqv g t y hy a w) (hp _) hx v
  · refine ContinuousAlternatingMap.ext fun v => ?_
    show α t (a * u) x v = α t a x v
    rw [h2 _ _ _ hx, h2 _ _ _ hx]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le zero_le_one] at hr
    simp only [hW.lev t u hu _ (hcv.add_smul_sub_mem (hp _) hx hr) a]

theorem part_sum {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} (hP : EquivariantPartitionOfUnity₂ X φ) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) :
    ∃ T : Finset (GL (Fin N) K), ∀ᶠ y in 𝓝 x, y ∈ X.cone ∧ ∀ g, g ∉ T → φ g y a = 0 := by
  obtain ⟨V, hV, hf⟩ := hP.locfin x hx a
  refine ⟨hf.toFinset, ?_⟩
  filter_upwards [hV, (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy hy' using
    ⟨hy', fun g hg => by_contra fun h => hg (hf.mem_toFinset.2 ⟨y, hy, h⟩)⟩

def hom (φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ) (E : Sys X (k + 1) m) : Sys X k m :=
  fun t x a => ∑ᶠ g, φ g x a • E (Fin.cons g t) x a

theorem hom_fin {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} (E : Sys X (k + 1) m) (t : Fin (k + 1) → GL (Fin N) K)
    {y : X.H} {a : FiniteAdelicGeneralLinear₂ K N} {T : Finset (GL (Fin N) K)} (hT : ∀ g, g ∉ T → φ g y a = 0) :
    hom φ E t y a = ∑ g ∈ T, φ g y a • E (Fin.cons g t) y a :=
  finsum_eq_sum_of_support_subset _ fun g hg => by
    by_contra h
    exact hg (by dsimp only; rw [hT g h]; ext v; simp)

theorem hom_eq {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} (hP : EquivariantPartitionOfUnity₂ X φ) {E : Sys X (k + 1) m} (h : IsSmoothInvariantSystem X E) :
    IsSmoothInvariantSystem X (hom φ E) where
  smooth t a x hx := by
    obtain ⟨T, hT⟩ := part_sum hP a hx
    refine ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.congr_of_eventuallyEq ?_ (hT.mono fun y hy => hom_fin E t hy.2)
    exact smul_sum_smooth T (fun g y => φ g y a) (fun g y => E (Fin.cons g t) y a)
      (fun g => (hP.smooth g a).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx))
      (fun g => (h.smooth _ a).contDiffAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx))
  eqv g t x hx a v := by
    obtain ⟨T, hT⟩ := part_sum hP a hx
    have hT' : ∀ c, c ∉ T.image (g * ·) → φ c (X.act g x) (iK K N g * a) = 0 := fun c hc => by
      have e : φ c (X.act g x) (iK K N g * a) = φ (g⁻¹ * c) x a := by
        rw [← hP.eqv g (g⁻¹ * c) x hx a, mul_inv_cancel_left]
      rw [e]
      exact hT.self_of_nhds.2 _ fun h' => hc (Finset.mem_image.2 ⟨g⁻¹ * c, h', by simp⟩)
    rw [hom_fin E _ hT', hom_fin E t hT.self_of_nhds.2, Finset.sum_image fun c _ d _ e => mul_left_cancel e]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, mulVec_sum, mulVec_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hP.eqv g c x hx a, show (Fin.cons (g * c) fun i => g * t i : Fin (k + 2) → GL (Fin N) K) =
      fun i => g * (Fin.cons c t : Fin (k + 2) → GL (Fin N) K) i by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp,
      h.eqv g _ x hx a v]
  lev t u hu x hx a := finsum_congr fun g => by rw [hP.lev u hu, h.lev _ u hu x hx a]

theorem systemCoboundary_homotopy_eq_self {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} (hP : EquivariantPartitionOfUnity₂ X φ) {E : Sys X (k + 1) m}
    (hE : ∀ t, ∀ x ∈ X.cone, ∀ a, dl X E t x a = 0) (t : Fin (k + 2) → GL (Fin N) K) {x : X.H} (hx : x ∈ X.cone)
    (a : FiniteAdelicGeneralLinear₂ K N) : dl X (hom φ E) t x a = E t x a := by
  obtain ⟨T, hT⟩ := part_sum hP a hx
  have hs : ∑ g ∈ T, φ g x a = 1 := by
    rw [← hP.sum x hx a]
    refine (finsum_eq_sum_of_support_subset _ fun g hg => ?_).symm
    by_contra h
    exact hg (hT.self_of_nhds.2 g h)
  simp only [dl, hom_fin E _ hT.self_of_nhds.2, Finset.smul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ g ∈ T, φ g x a • E t x a := Finset.sum_congr rfl fun g _ => by
        have h0 := hE (Fin.cons g t) x hx a
        rw [dl, Fin.sum_univ_succ] at h0
        have e0 : (Fin.cons g t : Fin (k + 3) → GL (Fin N) K) ∘ (0 : Fin (k + 3)).succAbove = t := by
          funext i; simp [Fin.succAbove_zero]
        have ej : ∀ j : Fin (k + 2), (Fin.cons g t : Fin (k + 3) → GL (Fin N) K) ∘ j.succ.succAbove =
            Fin.cons g (t ∘ j.succAbove) := fun j => by
          funext i; refine Fin.cases ?_ (fun l => ?_) i <;> simp
        simp only [e0, ej, Fin.val_zero, Fin.val_succ, succ_relation] at h0
        rw [show sg 0 = 1 from pow_zero _, one_smul] at h0
        ext v i
        have h1 := congrArg (fun f => f v i) h0
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
          ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, Pi.add_apply,
          Pi.smul_apply, Finset.sum_apply, neg_smul, Finset.sum_neg_distrib, Pi.neg_apply, ← sub_eq_add_neg, sub_eq_zero] at h1 ⊢
        rw [h1, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    _ = _ := by rw [← Finset.sum_smul, hs, one_smul]

end ArtinGaloisProofs.DeRhamInjectivity
