import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.PairingSurjectivity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.PoincareDualCycleSplit
open ArtinGalois.Z ArtinSoluble

def PairInt : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (D : Set X.Z), X.IsStrictFundamentalDomain D → ∀ (η' : X.ValuedDifferentialForm X.q') (β : X.ValuedDifferentialForm X.q), X.Closed true η' → X.Closed0 false β →
    IntegrableOn (fun z => X.top z.1 (η' z.1 z.2.out) (β z.1 z.2.out)) (X.slab D) X.μ

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma dAt (X : Setup K N) {n : ℕ} {β : X.ValuedDifferentialForm n} (hs : ∀ a, ContDiffOn ℝ ∞ (β · a) X.cone) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H}
    (hx : x ∈ X.cone) : DifferentiableAt ℝ (β · a) x :=
  ((hs a).differentiableOn (by simp)).differentiableAt ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx)

lemma c0_zero (X : Setup K N) (d : Bool) {n : ℕ} : X.Closed0 d (0 : X.ValuedDifferentialForm n) where
  smooth a := contDiffOn_const
  eqv g x hx a v := by simp
  lev u hu x hx a := rfl
  scale r hr x hx a v := rfl
  basic x hx a v i hi := rfl
  closed a x hx := by
    show extDeriv (fun _ => (0 : X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ))) x = 0
    ext v
    rw [extDeriv_apply (differentiableAt_const _)]
    simp

lemma c0_add (X : Setup K N) {d : Bool} {n : ℕ} {β₁ β₂ : X.ValuedDifferentialForm n} (h₁ : X.Closed0 d β₁) (h₂ : X.Closed0 d β₂) :
    X.Closed0 d (β₁ + β₂) where
  smooth a := (h₁.smooth a).add (h₂.smooth a)
  eqv g x hx a v := by
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, h₁.eqv g x hx a v, h₂.eqv g x hx a v, Matrix.mulVec_add]
  lev u hu x hx a := by simp only [Pi.add_apply, h₁.lev u hu x hx a, h₂.lev u hu x hx a]
  scale r hr x hx a v := by
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, h₁.scale r hr x hx a v, h₂.scale r hr x hx a v]
  basic x hx a v i hi := by
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, h₁.basic x hx a v i hi, h₂.basic x hx a v i hi, add_zero]
  closed a x hx := by
    show extDeriv (fun y => β₁ y a + β₂ y a) x = 0
    rw [extDeriv_fun_add (dAt X h₁.smooth a hx) (dAt X h₂.smooth a hx), h₁.closed a x hx, h₂.closed a x hx, add_zero]

lemma c0_smul (X : Setup K N) {d : Bool} {n : ℕ} (c : ℂ) {β : X.ValuedDifferentialForm n} (h : X.Closed0 d β) : X.Closed0 d (c • β) where
  smooth a := (h.smooth a).const_smul c
  eqv g x hx a v := by
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, h.eqv g x hx a v, Matrix.mulVec_smul]
  lev u hu x hx a := by simp only [Pi.smul_apply, h.lev u hu x hx a]
  scale r hr x hx a v := by simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, h.scale r hr x hx a v]
  basic x hx a v i hi := by
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, h.basic x hx a v i hi, smul_zero]
  closed a x hx := by
    show extDeriv (fun y => c • β y a) x = 0
    have h0 := congrArg (fun L => L) (h.closed a x hx)
    have e : fderiv ℝ (fun y => c • β y a) x = c • fderiv ℝ (β · a) x :=
      fderiv_fun_const_smul (𝕜 := ℝ) (F := X.H [⋀^Fin n]→L[ℝ] (X.δ → ℂ)) (R := ℂ) (f := fun y => β y a)
        (dAt X h.smooth a hx) c
    rw [extDeriv, e]
    rw [extDeriv] at h0
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h1 := congrArg (fun L => L v) h0
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply, ContinuousLinearMap.smul_apply,
      ContinuousAlternatingMap.smul_apply] at h1 ⊢
    rw [show ((0 : X.H [⋀^Fin (n + 1)]→L[ℝ] (X.δ → ℂ)) v) = 0 from rfl] at h1 ⊢
    rw [← smul_zero c, ← h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

lemma closed_zero_of_closed (X : Setup K N) {d : Bool} {n : ℕ} {η : X.ValuedDifferentialForm n} (h : X.Closed d η) : X.Closed0 d η :=
  ⟨h.smooth, h.eqv, h.lev, h.scale, h.basic, h.closed⟩

lemma closed_of_closed_zero_of_compact_support (X : Setup K N) {d : Bool} {n : ℕ} {η : X.ValuedDifferentialForm n} (h : X.Closed0 d η)
    (hc : ∃ (C : Set X.H) (A : Finset (FiniteAdelicGeneralLinear₂ K N)), IsCompact C ∧ C ⊆ X.cone ∧ ∀ x ∈ X.cone, ∀ a, η x a ≠ 0 →
      ∃ g, ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, ∃ a₀ ∈ A, ∃ u ∈ X.U, x = r • X.act g x₀ ∧ a = iK K N g * a₀ * u) :
    X.Closed d η :=
  ⟨h.smooth, h.eqv, h.lev, h.scale, h.basic, h.closed, hc⟩

lemma c_zero (X : Setup K N) (d : Bool) {n : ℕ} : X.Closed d (0 : X.ValuedDifferentialForm n) :=
  closed_of_closed_zero_of_compact_support X (c0_zero X d) ⟨∅, ∅, isCompact_empty, Set.empty_subset _, fun _ _ _ h => (h rfl).elim⟩

lemma c_add (X : Setup K N) {d : Bool} {n : ℕ} {η₁ η₂ : X.ValuedDifferentialForm n} (h₁ : X.Closed d η₁) (h₂ : X.Closed d η₂) :
    X.Closed d (η₁ + η₂) := by
  refine closed_of_closed_zero_of_compact_support X (c0_add X (closed_zero_of_closed X h₁) (closed_zero_of_closed X h₂)) ?_
  obtain ⟨C₁, A₁, hC₁, hC₁c, hA₁⟩ := h₁.cpt
  obtain ⟨C₂, A₂, hC₂, hC₂c, hA₂⟩ := h₂.cpt
  refine ⟨C₁ ∪ C₂, A₁ ∪ A₂, hC₁.union hC₂, Set.union_subset hC₁c hC₂c, fun x hx a hne => ?_⟩
  by_cases h : η₁ x a = 0
  · have h' : η₂ x a ≠ 0 := by
      intro h'
      apply hne
      simp only [Pi.add_apply, h, h', add_zero]
    obtain ⟨g, r, hr, x₀, hx₀, a₀, ha₀, u, hu, e1, e2⟩ := hA₂ x hx a h'
    exact ⟨g, r, hr, x₀, Set.mem_union_right _ hx₀, a₀, Finset.mem_union_right _ ha₀, u, hu, e1, e2⟩
  · obtain ⟨g, r, hr, x₀, hx₀, a₀, ha₀, u, hu, e1, e2⟩ := hA₁ x hx a h
    exact ⟨g, r, hr, x₀, Set.mem_union_left _ hx₀, a₀, Finset.mem_union_left _ ha₀, u, hu, e1, e2⟩

lemma c_smul (X : Setup K N) {d : Bool} {n : ℕ} (c : ℂ) {η : X.ValuedDifferentialForm n} (h : X.Closed d η) : X.Closed d (c • η) := by
  refine closed_of_closed_zero_of_compact_support X (c0_smul X c (closed_zero_of_closed X h)) ?_
  obtain ⟨C, A, hC, hCc, hA⟩ := h.cpt
  refine ⟨C, A, hC, hCc, fun x hx a hne => hA x hx a fun h' => hne ?_⟩
  show c • η x a = 0
  rw [h']
  ext v
  simp

lemma top_add_l (X : Setup K N) (x : X.H) (α₁ α₂ : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) : X.top x (α₁ + α₂) β = X.top x α₁ β + X.top x α₂ β := by
  simp only [Setup.top, ContinuousAlternatingMap.add_apply, add_dotProduct, mul_add, Finset.sum_add_distrib]

lemma top_add_r (X : Setup K N) (x : X.H) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β₁ β₂ : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) : X.top x α (β₁ + β₂) = X.top x α β₁ + X.top x α β₂ := by
  simp only [Setup.top, ContinuousAlternatingMap.add_apply, dotProduct_add, mul_add, Finset.sum_add_distrib]

lemma top_smul_l (X : Setup K N) (x : X.H) (c : ℂ) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) : X.top x (c • α) β = c * X.top x α β := by
  simp only [Setup.top, ContinuousAlternatingMap.smul_apply, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by ring

lemma top_smul_r (X : Setup K N) (x : X.H) (c : ℂ) (α : X.H [⋀^Fin X.q']→L[ℝ] (X.δ → ℂ))
    (β : X.H [⋀^Fin X.q]→L[ℝ] (X.δ → ℂ)) : X.top x α (c • β) = c * X.top x α β := by
  simp only [Setup.top, ContinuousAlternatingMap.smul_apply, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by ring

lemma pair_add_l (X : Setup K N) (D : Set X.Z) {η₁ η₂ : X.ValuedDifferentialForm X.q'} {β : X.ValuedDifferentialForm X.q}
    (h₁ : IntegrableOn (fun z => X.top z.1 (η₁ z.1 z.2.out) (β z.1 z.2.out)) (X.slab D) X.μ)
    (h₂ : IntegrableOn (fun z => X.top z.1 (η₂ z.1 z.2.out) (β z.1 z.2.out)) (X.slab D) X.μ) :
    X.pair D (η₁ + η₂) β = X.pair D η₁ β + X.pair D η₂ β := by
  unfold Setup.pair
  simp only [Pi.add_apply, top_add_l]
  exact integral_add h₁ h₂

lemma pair_add_r (X : Setup K N) (D : Set X.Z) {η : X.ValuedDifferentialForm X.q'} {β₁ β₂ : X.ValuedDifferentialForm X.q}
    (h₁ : IntegrableOn (fun z => X.top z.1 (η z.1 z.2.out) (β₁ z.1 z.2.out)) (X.slab D) X.μ)
    (h₂ : IntegrableOn (fun z => X.top z.1 (η z.1 z.2.out) (β₂ z.1 z.2.out)) (X.slab D) X.μ) :
    X.pair D η (β₁ + β₂) = X.pair D η β₁ + X.pair D η β₂ := by
  unfold Setup.pair
  simp only [Pi.add_apply, top_add_r]
  exact integral_add h₁ h₂

lemma pair_smul_l (X : Setup K N) (D : Set X.Z) (c : ℂ) (η : X.ValuedDifferentialForm X.q') (β : X.ValuedDifferentialForm X.q) :
    X.pair D (c • η) β = c * X.pair D η β := by
  unfold Setup.pair
  simp only [Pi.smul_apply, top_smul_l]
  exact integral_const_mul c _

lemma pair_smul_r (X : Setup K N) (D : Set X.Z) (c : ℂ) (η : X.ValuedDifferentialForm X.q') (β : X.ValuedDifferentialForm X.q) :
    X.pair D η (c • β) = c * X.pair D η β := by
  unfold Setup.pair
  simp only [Pi.smul_apply, top_smul_r]
  exact integral_const_mul c _

theorem pairLin_of (hI : PairInt) : PairLin := by
  intro K _ _ N X D hD
  exact ⟨c_zero X true, c0_zero X false, fun _ _ h₁ h₂ => c_add X h₁ h₂, fun c _ h => c_smul X c h,
    fun _ _ h₁ h₂ => c0_add X h₁ h₂, fun c _ h => c0_smul X c h,
    fun η₁ η₂ β h₁ h₂ hβ => pair_add_l X D (hI K N X D hD η₁ β h₁ hβ) (hI K N X D hD η₂ β h₂ hβ),
    fun c η β _ _ => pair_smul_l X D c η β,
    fun η β₁ β₂ hη h₁ h₂ => pair_add_r X D (hI K N X D hD η β₁ hη h₁) (hI K N X D hD η β₂ hη h₂),
    fun c η β _ _ => pair_smul_r X D c η β⟩

theorem cyclePoincareDuality_of_stokes_nondeg_pairingInt (h1 : CycStokes) (hF : FinDimQ) (hN : Nondeg) (hI : PairInt) (hPS : PairStokes) :
    ArtinGalois.PoincareDualCycles.CyclePoincareDuality :=
  cyclePoincareDuality_of_stokes_nondeg_pairingLinear h1 hF hN (pairLin_of hI) hPS

end ArtinGaloisProofs.PoincareDualCycleSplit
