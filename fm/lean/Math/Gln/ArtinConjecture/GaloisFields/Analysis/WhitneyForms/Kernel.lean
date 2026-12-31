import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.FormOfCochain
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.WhitneyFormSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.WhitneyFormsOnLists ArtinSoluble ArtinSoluble.L.Op

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N}
  {Wh : (GL (Fin N) K → X.H → ℝ) → ∀ n : ℕ, (Fin (n + 1) → GL (Fin N) K) → X.H → X.H [⋀^Fin n]→L[ℝ] ℝ}
  {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} {D : Type}

def kap (Wh : (GL (Fin N) K → X.H → ℝ) → ∀ n : ℕ, (Fin (n + 1) → GL (Fin N) K) → X.H → X.H [⋀^Fin n]→L[ℝ] ℝ)
    (φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ) (n : ℕ) (s t : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) : ℂ :=
  if hs : s.length = n + 1 then if ht : t.length = n + 1 then
    ((ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) n fun i => t.get (Fin.cast ht.symm i)) fun i => ptγ X (s.get (Fin.cast hs.symm i)) : ℝ) : ℂ)
  else 0 else 0

def kern (Wh : (GL (Fin N) K → X.H → ℝ) → ∀ n : ℕ, (Fin (n + 1) → GL (Fin N) K) → X.H → X.H [⋀^Fin n]→L[ℝ] ℝ)
    (φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ) : List (GL (Fin N) K) → List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → ℂ :=
  fun s t a => kap Wh φ (s.length - 1) s t a

theorem kern_ofFn {n : ℕ} (v w : Fin (n + 1) → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) :
    kern Wh φ (List.ofFn v) (List.ofFn w) a = ((ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) n w) fun i => ptγ X (v i) : ℝ) : ℂ) := by
  have h : (List.ofFn v).length - 1 = n := by simp
  unfold kern
  rw [h]
  unfold kap
  rw [dif_pos (by simp), dif_pos (by simp)]
  congr 3
  · funext i; simp [-List.ofFn_succ]
  · funext i; simp [-List.ofFn_succ]

theorem kern_zero {s t : List (GL (Fin N) K)} (a : FiniteAdelicGeneralLinear₂ K N) (h : ¬ (t.length = s.length ∧ s ≠ [])) :
    kern Wh φ s t a = 0 := by
  unfold kern kap
  split_ifs with h1 h2
  · exfalso; apply h; refine ⟨by omega, fun hs => ?_⟩; simp [hs] at h1
  · rfl
  · rfl

theorem kern_len {s t : List (GL (Fin N) K)} {a : FiniteAdelicGeneralLinear₂ K N} (h : kern Wh φ s t a ≠ 0) : t.length = s.length := by
  by_contra h'
  exact h (kern_zero a fun h'' => h' h''.1)

theorem simplexPoint_eq_pt {n : ℕ} (y : Fin (n + 1) → X.H) (τ : Fin n → ℝ) : ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint y τ = X.pt y τ := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint Setup.pt
  rfl

theorem simplexIntegral_eq_zero {n : ℕ} {om : X.H → X.H [⋀^Fin n]→L[ℝ] ℝ} {y : Fin (n + 1) → X.H}
    (h : ∀ τ ∈ Setup.simp n, om (ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint y τ) = 0) : ArtinGalois.StokesWedgeAlexanderWhitney.gI om y = 0 := by
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.gI
  exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => by simp [h τ hτ]

theorem hull_cone {n : ℕ} {y : Fin (n + 1) → X.H} (hy : ∀ i, y i ∈ X.cone) :
    convexHull ℝ (Set.range y) ⊆ X.cone :=
  convexHull_min (Set.range_subset_iff.2 hy) (ArtinGaloisProofs.DeRhamCocycleStokes.cone_convex X)

theorem mem_of_simplexIntegral_whitney_ne_zero {S : Finset (GL (Fin N) K)} {C : Set X.H} {a : FiniteAdelicGeneralLinear₂ K N}
    (hS : ∀ m w, ∀ z ∈ C, Wh (fa φ a) m w z ≠ 0 → ∀ i, w i ∈ S) {m : ℕ} {w : Fin (m + 1) → GL (Fin N) K}
    {y : Fin (m + 1) → X.H} (hC : convexHull ℝ (Set.range y) ⊆ C) (h : ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) m w) y ≠ 0) :
    ∀ i, w i ∈ S := by
  intro i
  by_contra hi
  exact h (simplexIntegral_eq_zero fun τ hτ => by_contra fun hne => hi (hS m w _ (hC (ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull hτ)) hne i))

variable (hO : IsWhitneyFormSystem Wh φ) (hP : EquivariantPartitionOfUnity₂ X φ)
include hO hP

theorem exists_finset_whitney_ne_zero_on_convexHull (a : FiniteAdelicGeneralLinear₂ K N) {n : ℕ} {y : Fin (n + 1) → X.H} (hy : ∀ i, y i ∈ X.cone) :
    ∃ S : Finset (GL (Fin N) K), ∀ m w, ∀ z ∈ convexHull ℝ (Set.range y), Wh (fa φ a) m w z ≠ 0 → ∀ i, w i ∈ S :=
  cpt_fin (hO.supp a) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (good hP a).2.1 ((Set.finite_range y).isCompact_convexHull ℝ)
    (hull_cone hy)

omit hP in
theorem integ_W {n : ℕ} (a : FiniteAdelicGeneralLinear₂ K N) (w : Fin (n + 1) → GL (Fin N) K) {y : Fin (n + 1) → X.H}
    (hy : ∀ i, y i ∈ X.cone) (u : Fin n → X.H) :
    IntegrableOn (fun τ => Wh (fa φ a) n w (X.pt y τ) u) (Setup.simp n) :=
  ((continuous_eval_const u).comp_continuousOn ((hO.smooth a n w).continuousOn.comp
    (ArtinGaloisProofs.DeRhamCocycleStokes.pt_cont X y).continuousOn fun _ ht => ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht)).integrableOn_compact
      (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact n)

omit hO in
theorem kern_lev {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) (s t : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    kern Wh φ s t (a * u) = kern Wh φ s t a := by
  have h1 : fa φ (a * u) = fa φ a := funext fun g => funext fun y => hP.lev u hu g y a
  simp only [kern, kap, h1]

theorem kern_fin (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) : {t | kern Wh φ s t a ≠ 0}.Finite := by
  by_cases hne : s = []
  · subst hne
    exact Set.finite_empty.subset fun t ht => ht (kern_zero a fun h => h.2 rfl)
  obtain ⟨n, hn⟩ : ∃ n, s.length = n + 1 := ⟨s.length - 1, by have := List.length_pos_of_ne_nil hne; omega⟩
  obtain ⟨v, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn hn
  obtain ⟨S, hS⟩ := exists_finset_whitney_ne_zero_on_convexHull hO hP a (fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X (v i))
  refine ((Finset.univ.image fun w : Fin (n + 1) → S => List.ofFn fun i => (w i : GL (Fin N) K)).finite_toSet).subset ?_
  intro t ht
  have hl := kern_len ht
  rw [List.length_ofFn] at hl
  obtain ⟨w, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn hl
  rw [Set.mem_ofPred_eq, kern_ofFn, Ne, Complex.ofReal_eq_zero] at ht
  have hw := mem_of_simplexIntegral_whitney_ne_zero hS subset_rfl ht
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
  exact ⟨fun i => ⟨w i, hw i⟩, rfl⟩


theorem kern_inv (γ : GL (Fin N) K) (s t : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    kern Wh φ (s.map (γ * ·)) (t.map (γ * ·)) (iK K N γ * a) = kern Wh φ s t a := by
  by_cases h : t.length = s.length ∧ s ≠ []
  · obtain ⟨n, hn⟩ : ∃ n, s.length = n + 1 :=
      ⟨s.length - 1, by have := List.length_pos_of_ne_nil h.2; omega⟩
    obtain ⟨w, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn (h.1.trans hn)
    obtain ⟨v, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn hn
    rw [List.map_ofFn, List.map_ofFn, kern_ofFn, kern_ofFn]
    show ((ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ (iK K N γ * a)) n ((γ * ·) ∘ w)) fun i => ptγ X (γ * v i) : ℝ) : ℂ) = _
    congr 1
    unfold ArtinGalois.StokesWedgeAlexanderWhitney.gI
    refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun τ hτ => ?_
    have hy : ∀ i, ptγ X (v i) ∈ X.cone := fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _
    have e1 : X.pt (fun i => ptγ X (γ * v i)) τ = hermitianActionCLM X γ (X.pt (fun i => ptγ X (v i)) τ) := by
      simp only [ArtinGaloisProofs.HeckeTermCochains.ptγ_mul, hermitianActionCLM_apply]
      exact ArtinGaloisProofs.HeckeTermCochains.pt_act X γ _ τ
    have e2 : (fun i : Fin n => ptγ X (γ * v i.succ) - ptγ X (γ * v 0)) =
        fun i => hermitianActionCLM X γ (ptγ X (v i.succ) - ptγ X (v 0)) := by
      funext i
      simp only [map_sub, hermitianActionCLM_apply, ArtinGaloisProofs.HeckeTermCochains.ptγ_mul]
    rw [simplexPoint_eq_pt, e1, e2]
    exact hO.nat a _ (hermitianActionCLM X γ) (γ * ·) (fun y hy => ArtinGaloisProofs.StabilizerFiniteness.act_cone X γ hy) (fun g y hy => hP.eqv γ g y hy a)
      n w _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy hτ) _
  · rw [kern_zero _ h, kern_zero]
    simpa using h

theorem integral_whitneyForm_eq_kernel_op [Fintype D] [DecidableEq D] (η : AdelicCochain K N ℂ D) (eq : X.δ ≃ D) (hdeg : ∀ s, s.length ≠ X.q + 1 → η s = 0)
    (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) (j : D) :
    dRγ X (WhitneyFormOfCochain Wh φ η eq) s a (eq.symm j) = Kop (kern Wh φ) η s a j := by
  unfold Kop
  by_cases hs : s.length = X.q + 1
  · obtain ⟨v, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn hs
    rw [ArtinGaloisProofs.StokesOnLists.dRγ_ofFn]
    have hy : ∀ i, ptγ X (v i) ∈ X.cone := fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _
    obtain ⟨S, hS⟩ := exists_finset_whitney_ne_zero_on_convexHull hO hP a hy
    have h1 : X.straightSimplexDeRhamMap (WhitneyFormOfCochain Wh φ η eq) a (fun i => ptγ X (v i)) = ∑ t : Fin (X.q + 1) → S,
        ArtinGalois.StokesWedgeAlexanderWhitney.gI (Wh (fa φ a) X.q fun i => (t i : GL (Fin N) K)) (fun i => ptγ X (v i)) •
          cf η eq (fun i => (t i : GL (Fin N) K)) a := by
      unfold Setup.straightSimplexDeRhamMap
      rw [setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas X.q) fun τ hτ =>
        (W_apply hO hP η eq a (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy hτ) _).trans (fs_pi S _ fun t ht i =>
          hS X.q t (X.pt (fun i => ptγ X (v i)) τ) (by rw [← simplexPoint_eq_pt]; exact ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull hτ) (fun h0 => ht (by rw [h0]; simp)) i)]
      rw [integral_finsetSum _ fun t _ => (integ_W hO a _ hy _).smul_const _]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_smul_const]
      rfl
    rw [h1, finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun t : Fin (X.q + 1) → S =>
      List.ofFn fun i => (t i : GL (Fin N) K))]
    · rw [Finset.sum_image fun t _ t' _ h => funext fun i => Subtype.ext (congrFun (List.ofFn_injective h) i)]
      simp only [Finset.sum_apply, Pi.smul_apply, kern_ofFn, cf, Equiv.apply_symm_apply, Complex.real_smul]
    · intro t ht
      have hk : kern Wh φ (List.ofFn v) t a ≠ 0 := left_ne_zero_of_mul ht
      have hl := kern_len hk
      rw [List.length_ofFn] at hl
      obtain ⟨w, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn hl
      rw [kern_ofFn, Ne, Complex.ofReal_eq_zero] at hk
      have hw := mem_of_simplexIntegral_whitney_ne_zero hS subset_rfl hk
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨fun i => ⟨w i, hw i⟩, rfl⟩
  · unfold dRγ
    rw [dif_neg hs]
    refine ((finsum_congr fun t => ?_).trans finsum_zero).symm
    by_cases hk : kern Wh φ s t a = 0
    · rw [hk, zero_mul]
    · rw [hdeg t (by rw [kern_len hk]; exact hs), Pi.zero_apply, Pi.zero_apply, mul_zero]

end ArtinGaloisProofs.WhitneyFormSplit
