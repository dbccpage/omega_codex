import Gln.ArtinConjecture.GaloisFields.Topology.CupProduct.DualFundamentalChainIntegral
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.ConeHomotopyAnyDegree
open ArtinGalois.Z ArtinGalois.CupProductOnCone ArtinGalois.PoincarePairingNondegeneracy ArtinSoluble

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma integ (X : Setup K N) {dual : Bool} {n : ℕ} (β : X.ValuedDifferentialForm n) (hβ : X.Closed0 dual β) (a : FiniteAdelicGeneralLinear₂ K N)
    (x : Fin (n + 1) → X.H) (hx : ∀ i, x i ∈ X.cone) (w : Fin n → X.H) (v : X.δ → ℂ) :
    IntegrableOn (fun t => β (X.pt x t) a w ⬝ᵥ v) (Setup.simp n) := by
  refine ContinuousOn.integrableOn_compact (CupConeFormula.simp_compact n) ?_
  have hpt : Continuous (fun t : Fin n → ℝ => X.pt x t) := by
    unfold Setup.pt; fun_prop
  have h1 : ContinuousOn (fun t => β (X.pt x t) a) (Setup.simp n) :=
    (hβ.smooth a).continuousOn.comp hpt.continuousOn (fun t ht => CupConeFormula.pt_mem X x hx t ht)
  have h2 : ContinuousOn (fun t => β (X.pt x t) a w) (Setup.simp n) :=
    (continuous_eval_const w).comp_continuousOn h1
  simp only [dotProduct]
  exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn h2).mul continuousOn_const

lemma chainIntegral_add_chain (X : Setup K N) {dual : Bool} {n : ℕ} (β : X.ValuedDifferentialForm n) (hβ : X.Closed0 dual β) (z1 z2 : X.SimplexChains n)
    (h1 : ∀ c ∈ z1.support, ∀ i, c.2 i ∈ X.cone) (h2 : ∀ c ∈ z2.support, ∀ i, c.2 i ∈ X.cone) :
    X.simplexChainIntegral β (z1 + z2) = X.simplexChainIntegral β z1 + X.simplexChainIntegral β z2 := by
  unfold Setup.simplexChainIntegral
  refine Finsupp.sum_add_index (fun c _ => by simp) (fun c hc b1 b2 => ?_)
  have hc' : ∀ i, c.2 i ∈ X.cone := by
    rcases Finset.mem_union.mp hc with h | h
    exacts [h1 c h, h2 c h]
  simp only [dotProduct_add]
  exact integral_add (integ X β hβ c.1 c.2 hc' _ b1) (integ X β hβ c.1 c.2 hc' _ b2)

lemma chainIntegral_sum_single_eq (X : Setup K N) {dual : Bool} {n : ℕ} (β : X.ValuedDifferentialForm n) (hβ : X.Closed0 dual β) {κ : Type}
    (s : Finset κ) (c : κ → FiniteAdelicGeneralLinear₂ K N × (Fin (n + 1) → X.H)) (v : κ → X.δ → ℂ)
    (hc : ∀ j ∈ s, ∀ i, (c j).2 i ∈ X.cone) :
    X.simplexChainIntegral β (∑ j ∈ s, Finsupp.single (c j) (v j)) =
      ∑ j ∈ s, ∫ t in Setup.simp n, β (X.pt (c j).2 t) (c j).1 (fun i => (c j).2 i.succ - (c j).2 0) ⬝ᵥ v j := by
  induction s using Finset.induction_on with
  | empty => simp [Setup.simplexChainIntegral]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, chainIntegral_add_chain X β hβ, ih (fun k hk => hc k (Finset.mem_insert_of_mem hk))]
    · congr 1
      unfold Setup.simplexChainIntegral
      rw [Finsupp.sum_single_index]
      simp
    · intro c' hc'
      have := Finsupp.support_single_subset hc'
      rw [Finset.mem_singleton] at this
      subst this
      exact hc j (Finset.mem_insert_self j s)
    · intro c' hc'
      obtain ⟨k, hk, hk'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hc')
      have := Finsupp.support_single_subset hk'
      rw [Finset.mem_singleton] at this
      subst this
      exact hc k (Finset.mem_insert_of_mem hk)

lemma chainIntegral_cap_dual (X : Setup K N) (hm' : X.q' + X.q + 1 = Fintype.card X.ι) (β : X.ValuedDifferentialForm X.q) (hβ : X.Closed0 false β)
    (η' : X.ValuedDifferentialForm X.q') (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (hch : ∀ σ ∈ ch.support, ∀ i, (σ i).1 ∈ X.cone) :
    X.simplexChainIntegral β (X.cap hm' ch (X.straightSimplexDeRhamMap η')) = ∑ σ ∈ ch.support, (ch σ : ℂ) * capTermDual X hm' η' β (X.tag σ).out σ := by
  have h := chainIntegral_sum_single_eq X β hβ ch.support
    (fun σ => ((X.tag σ).out, fun b : Fin (X.q + 1) => (σ ⟨X.q' + b.val, by have := b.isLt; omega⟩).1))
    (fun σ => ((ch σ : ℤ) : ℂ) • X.straightSimplexDeRhamMap η' (X.tag σ).out
      (fun a : Fin (X.q' + 1) => (σ ⟨a.val, by have := a.isLt; omega⟩).1))
    (fun σ hσ i => hch σ hσ _)
  refine Eq.trans h (Finset.sum_congr rfl fun σ _ => ?_)
  simp only [dotProduct_smul, smul_eq_mul, integral_const_mul]
  rfl

end

theorem cupConeD (hH : AlexanderWhitneyHomotopyDual) (K : IntermediateField ℚ Qb) [NumberField K] [IsTotallyComplex K] (N : ℕ)
    (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (D : Set X.Z) (η' : X.ValuedDifferentialForm X.q') (c : ℝ)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (hD : X.IsStrictFundamentalDomain D) (hη : X.Closed true η') (hstd : X.Std)
    (hsh : ∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η' x a = 0) (hfund : X.IsFund o c ch)
    (β : X.ValuedDifferentialForm X.q) (hβ : X.Closed0 false β) :
    ∃ ε : ℤˣ, X.pair D η' β = ((ε : ℤ) : ℂ) * X.simplexChainIntegral β (X.cap (card_eq X) ch (X.straightSimplexDeRhamMap η')) := by
  have hm : X.q + X.q' + 1 = Fintype.card X.ι := by have := card_eq X; omega
  obtain ⟨ε₂, h2⟩ := ArtinGalois.CupProductOnCone.coneRad_holds _ N X o
  obtain ⟨ε₃, G, hGi, hGb, hGe⟩ := hH K N X hm (card_eq X) η' c hη hstd hsh β hβ
  refine ⟨ε₂ * ε₃, ?_⟩
  have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := by omega
  rw [cupFundD X o D η' c ch hD hη hsh hfund β hβ,
    chainIntegral_cap_dual X (card_eq X) β hβ η' ch (fun σ hσ => (hfund.1 σ hσ).1)]
  have hcyc := CupConeFormula.cyc_C X o c ch hfund e G hGi hGb
  have hη0 : X.Closed0 true η' := ⟨hη.smooth, hη.eqv, hη.lev, hη.scale, hη.basic, hη.closed⟩
  have hterm : ∀ σ ∈ ch.support, ((ch σ * X.orient o σ : ℤ) : ℂ) *
      ∫ y in X.openSimplexCone σ ∩ determinantSlab X (X.tag σ).out, X.top y (η' y (X.tag σ).out) (β y (X.tag σ).out) =
      (((ε₂ * ε₃ : ℤˣ) : ℤ) : ℂ) * ((ch σ : ℂ) * capTermDual X (card_eq X) η' β (X.tag σ).out σ) +
      ((ε₂ : ℤ) : ℂ) * ((ch σ : ℂ) * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (-1 : ℂ) ^ k.val * G (fun a => σ (e ▸ k.succAbove a))) := by
    intro σ hσ
    have hv := hfund.1 σ hσ
    have r2 := h2 X o hm ⟨rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩ HEq.rfl β η' hβ hη0 (X.tag σ).out σ hv.1
    have r3 := hGe e σ hv.1 hv.2
    rw [Int.cast_mul, mul_assoc, r2, r3]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcyc, mul_zero,
    add_zero]

end ArtinGaloisProofs.ConeHomotopyAnyDegree
