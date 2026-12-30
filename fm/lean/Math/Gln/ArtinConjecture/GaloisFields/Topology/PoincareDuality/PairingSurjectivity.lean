import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.DualCyclesReduction
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.PoincareDualCycleSplit
open ArtinGalois.Z ArtinSoluble

def FinDimQ : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∃ (m : ℕ) (b : Fin m → X.ValuedDifferentialForm X.q), (∀ i, X.Closed0 false (b i)) ∧
    ∀ β, X.Closed0 false β → ∃ c : Fin m → ℂ, ArtinGalois.StraightSimplexDeRham.AreCohomologousForms X false β (∑ i, c i • b i)

def Nondeg : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∀ D : Set X.Z, X.IsStrictFundamentalDomain D → ∀ β : X.ValuedDifferentialForm X.q, X.Closed0 false β →
    (∀ η' : X.ValuedDifferentialForm X.q', X.Closed true η' → X.pair D η' β = 0) → ArtinGalois.StraightSimplexDeRham.AreCohomologousForms X false β 0

def PairLin : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N)
  (D : Set X.Z), X.IsStrictFundamentalDomain D →
  X.Closed true (0 : X.ValuedDifferentialForm X.q') ∧ X.Closed0 false (0 : X.ValuedDifferentialForm X.q) ∧
  (∀ η₁ η₂ : X.ValuedDifferentialForm X.q', X.Closed true η₁ → X.Closed true η₂ → X.Closed true (η₁ + η₂)) ∧
  (∀ (c : ℂ) (η : X.ValuedDifferentialForm X.q'), X.Closed true η → X.Closed true (c • η)) ∧
  (∀ β₁ β₂ : X.ValuedDifferentialForm X.q, X.Closed0 false β₁ → X.Closed0 false β₂ → X.Closed0 false (β₁ + β₂)) ∧
  (∀ (c : ℂ) (β : X.ValuedDifferentialForm X.q), X.Closed0 false β → X.Closed0 false (c • β)) ∧
  (∀ (η₁ η₂ : X.ValuedDifferentialForm X.q') (β : X.ValuedDifferentialForm X.q), X.Closed true η₁ → X.Closed true η₂ → X.Closed0 false β →
    X.pair D (η₁ + η₂) β = X.pair D η₁ β + X.pair D η₂ β) ∧
  (∀ (c : ℂ) (η : X.ValuedDifferentialForm X.q') (β : X.ValuedDifferentialForm X.q), X.Closed true η → X.Closed0 false β →
    X.pair D (c • η) β = c * X.pair D η β) ∧
  (∀ (η : X.ValuedDifferentialForm X.q') (β₁ β₂ : X.ValuedDifferentialForm X.q), X.Closed true η → X.Closed0 false β₁ → X.Closed0 false β₂ →
    X.pair D η (β₁ + β₂) = X.pair D η β₁ + X.pair D η β₂) ∧
  (∀ (c : ℂ) (η : X.ValuedDifferentialForm X.q') (β : X.ValuedDifferentialForm X.q), X.Closed true η → X.Closed0 false β →
    X.pair D η (c • β) = c * X.pair D η β)

def PairStokes : Prop := ∀ (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ) (X : Setup K N),
  X.Std → ∀ D : Set X.Z, X.IsStrictFundamentalDomain D → ∀ (η' : X.ValuedDifferentialForm X.q') (β₁ β₂ : X.ValuedDifferentialForm X.q), X.Closed true η' →
    X.Closed0 false β₁ → X.Closed0 false β₂ → ArtinGalois.StraightSimplexDeRham.AreCohomologousForms X false β₁ β₂ → X.pair D η' β₁ = X.pair D η' β₂

lemma lin_sum {V : Type} [AddCommMonoid V] [SMul ℂ V] (P : V → Prop) (φ : V → ℂ) (h0 : P 0) (φ0 : φ 0 = 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsm : ∀ (c : ℂ) x, P x → P (c • x))
    (add_pow_frobenius : ∀ x y, P x → P y → φ (x + y) = φ x + φ y) (fsm : ∀ (c : ℂ) x, P x → φ (c • x) = c * φ x)
    {ι : Type} (s : Finset ι) (c : ι → ℂ) (b : ι → V) (hb : ∀ i, P (b i)) :
    P (∑ i ∈ s, c i • b i) ∧ φ (∑ i ∈ s, c i • b i) = ∑ i ∈ s, c i * φ (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [h0, φ0]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨hadd _ _ (hsm _ _ (hb j)) ih.1, ?_⟩
    rw [add_pow_frobenius _ _ (hsm _ _ (hb j)) ih.1, fsm _ _ (hb j), ih.2]

theorem pDSurj_of_split (hF : FinDimQ) (hN : Nondeg) (hL : PairLin) (hPS : PairStokes) : PoincareDualitySurjective := by
  intro K _ _ N X hS D hD ℓ hadd hsm hcl
  obtain ⟨m, b, hb, hspan⟩ := hF K N X hS
  obtain ⟨h0η, h0β, haddη, hsmη, haddβ, hsmβ, hpη, hpsη, hpβ, hpsβ⟩ := hL K N X D hD
  have hℓ0 : ℓ 0 = 0 := by
    have h := hadd 0 0 h0β h0β
    rw [add_zero] at h
    linear_combination -h
  have hp0 : ∀ β, X.Closed0 false β → X.pair D 0 β = 0 := by
    intro β hβ
    have h := hpη 0 0 β h0η h0η hβ
    rw [add_zero] at h
    linear_combination -h
  have hq0 : ∀ η', X.Closed true η' → X.pair D η' 0 = 0 := by
    intro η' hη'
    have h := hpβ η' 0 0 hη' h0β h0β
    rw [add_zero] at h
    linear_combination -h
  let W : Submodule ℂ (Fin m → ℂ) :=
    { carrier := {v | ∃ η', X.Closed true η' ∧ ∀ i, X.pair D η' (b i) = v i}
      add_mem' := by
        rintro v w ⟨η₁, h₁, e₁⟩ ⟨η₂, h₂, e₂⟩
        exact ⟨η₁ + η₂, haddη _ _ h₁ h₂, fun i => by rw [hpη _ _ _ h₁ h₂ (hb i), e₁, e₂]; rfl⟩
      zero_mem' := ⟨0, h0η, fun i => hp0 _ (hb i)⟩
      smul_mem' := by
        rintro c v ⟨η, h, e⟩
        exact ⟨c • η, hsmη c η h, fun i => by rw [hpsη c η (b i) h (hb i), e i]; rfl⟩ }
  have hLW : (fun i => ℓ (b i)) ∈ W := by
    by_contra hn
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    set c : Fin m → ℂ := fun i => f (fun j => if i = j then 1 else 0) with hc
    have hfv : ∀ v, f v = ∑ i, v i * c i := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ f v]
      rfl
    obtain ⟨hβc, hℓβ⟩ := lin_sum (X.Closed0 false) ℓ h0β hℓ0 haddβ hsmβ hadd hsm Finset.univ c b hb
    have hz : ∀ η', X.Closed true η' → X.pair D η' (∑ i, c i • b i) = 0 := by
      intro η' hη'
      have hp := (lin_sum (X.Closed0 false) (X.pair D η') h0β (hq0 η' hη') haddβ hsmβ
        (fun x y hx hy => hpβ η' x y hη' hx hy) (fun c' β hβ => hpsβ c' η' β hη' hβ) Finset.univ c b hb).2
      rw [hp]
      have hmem : (fun i => X.pair D η' (b i)) ∈ W := ⟨η', hη', fun i => rfl⟩
      have h0 : f (fun i => X.pair D η' (b i)) = 0 := by
        have hm : f (fun i => X.pair D η' (b i)) ∈ W.map f := Submodule.mem_map_of_mem hmem
        rw [hf'] at hm
        simpa using hm
      rw [hfv] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hco := hN K N X hS D hD _ hβc hz
    have h1 := hcl _ _ hβc h0β hco
    rw [hℓβ, hℓ0] at h1
    apply hf
    rw [hfv, ← h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨η', hη', he⟩ := hLW
  refine ⟨η', hη', fun β hβ => ?_⟩
  obtain ⟨c, hc⟩ := hspan β hβ
  have hβc := lin_sum (X.Closed0 false) ℓ h0β hℓ0 haddβ hsmβ hadd hsm Finset.univ c b hb
  have hpc := lin_sum (X.Closed0 false) (X.pair D η') h0β (hq0 η' hη') haddβ hsmβ
    (fun x y hx hy => hpβ η' x y hη' hx hy) (fun c' β hβ => hpsβ c' η' β hη' hβ) Finset.univ c b hb
  rw [hPS K N X hS D hD η' β _ hη' hβ hβc.1 hc, hcl β _ hβ hβc.1 hc, hpc.2, hβc.2]
  exact Finset.sum_congr rfl fun i _ => by rw [he i]

theorem cyclePoincareDuality_of_stokes_nondeg_pairingLinear (h1 : CycStokes) (hF : FinDimQ) (hN : Nondeg) (hL : PairLin) (hPS : PairStokes) :
    ArtinGalois.PoincareDualCycles.CyclePoincareDuality :=
  cyclePoincareDuality_of_stokes_of_surjective h1 (pDSurj_of_split hF hN hL hPS)

end ArtinGaloisProofs.PoincareDualCycleSplit
