import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.CupProductOnCone
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.CupConeFormula
open ArtinGalois.Z ArtinGalois.CupProductOnCone
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma hermitianMatrix_add_eq {n : ℕ} (x y : Fin n → Fin n → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b; simp only [hm, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; push_cast; ring

lemma hermitianMatrix_real_smul {n : ℕ} (r : ℝ) (x : Fin n → Fin n → ℝ) : hm (r • x) = r • hm x := by
  ext a b; simp only [hm, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast; ring

lemma cone_convex (X : Setup K N) : Convex ℝ X.cone := by
  intro x hx y hy a b ha hb hab σ
  have e : hm ((a • x + b • y) σ) = a • hm (x σ) + b • hm (y σ) := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hermitianMatrix_add_eq, hermitianMatrix_real_smul, hermitianMatrix_real_smul]
  rw [e]
  by_cases ha' : 0 < a
  · exact ((hx σ).smul ha').add_posSemidef ((hy σ).posSemidef.smul hb)
  · have hb' : 0 < b := by linarith [le_antisymm (not_lt.mp ha') ha]
    exact Matrix.PosDef.posSemidef_add ((hx σ).posSemidef.smul ha) ((hy σ).smul hb')

lemma pt_mem (X : Setup K N) {n : ℕ} (x : Fin (n + 1) → X.H) (hx : ∀ i, x i ∈ X.cone) (t : Fin n → ℝ)
    (ht : t ∈ Setup.simp n) : X.pt x t ∈ X.cone := by
  obtain ⟨h0, h1⟩ := ht
  have e : X.pt x t = ∑ i : Fin (n + 1), (Fin.cons (1 - ∑ j, t j) t : Fin (n + 1) → ℝ) i • x i := by
    rw [Fin.sum_univ_succ]
    simp only [Setup.pt, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul,
      ← Finset.sum_smul]
    abel
  rw [e]
  refine (cone_convex X).sum_mem (fun i _ => ?_) ?_ (fun i _ => hx i)
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; linarith
    · simpa using h0 j
  · rw [Fin.sum_univ_succ]; simp

lemma simp_compact (n : ℕ) : IsCompact (Setup.simp n) := by
  have hc : IsClosed (Setup.simp n) := by
    have : Setup.simp n = (⋂ i, {t : Fin n → ℝ | 0 ≤ t i}) ∩ {t | ∑ i, t i ≤ 1} := by
      ext t; simp [Setup.simp]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro t ht
  obtain ⟨h0, h1⟩ := ht
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i
  exact ⟨h0 i, le_trans (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)) h1⟩

lemma integ (X : Setup K N) {n : ℕ} (β : X.ValuedDifferentialForm n) (hβ : X.Closed0 true β) (a : FiniteAdelicGeneralLinear₂ K N) (x : Fin (n + 1) → X.H)
    (hx : ∀ i, x i ∈ X.cone) (w : Fin n → X.H) (v : X.δ → ℂ) :
    IntegrableOn (fun t => β (X.pt x t) a w ⬝ᵥ v) (Setup.simp n) := by
  refine ContinuousOn.integrableOn_compact (simp_compact n) ?_
  have hpt : Continuous (fun t : Fin n → ℝ => X.pt x t) := by
    unfold Setup.pt; fun_prop
  have h1 : ContinuousOn (fun t => β (X.pt x t) a) (Setup.simp n) :=
    (hβ.smooth a).continuousOn.comp hpt.continuousOn (fun t ht => pt_mem X x hx t ht)
  have h2 : ContinuousOn (fun t => β (X.pt x t) a w) (Setup.simp n) :=
    (continuous_eval_const w).comp_continuousOn h1
  simp only [dotProduct]
  exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn h2).mul continuousOn_const

lemma chainIntegral_add (X : Setup K N) (β : X.ValuedDifferentialForm X.q') (hβ : X.Closed0 true β) (z1 z2 : X.SimplexChains X.q')
    (h1 : ∀ c ∈ z1.support, ∀ i, c.2 i ∈ X.cone) (h2 : ∀ c ∈ z2.support, ∀ i, c.2 i ∈ X.cone) :
    X.simplexChainIntegral β (z1 + z2) = X.simplexChainIntegral β z1 + X.simplexChainIntegral β z2 := by
  unfold Setup.simplexChainIntegral
  refine Finsupp.sum_add_index (fun c _ => by simp) (fun c hc b1 b2 => ?_)
  have hc' : ∀ i, c.2 i ∈ X.cone := by
    rcases Finset.mem_union.mp hc with h | h
    exacts [h1 c h, h2 c h]
  simp only [dotProduct_add]
  exact integral_add (integ X β hβ c.1 c.2 hc' _ b1) (integ X β hβ c.1 c.2 hc' _ b2)

lemma chainIntegral_sum_single (X : Setup K N) (β : X.ValuedDifferentialForm X.q') (hβ : X.Closed0 true β) {κ : Type} (s : Finset κ)
    (c : κ → FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v : κ → X.δ → ℂ) (hc : ∀ j ∈ s, ∀ i, (c j).2 i ∈ X.cone) :
    X.simplexChainIntegral β (∑ j ∈ s, Finsupp.single (c j) (v j)) =
      ∑ j ∈ s, ∫ t in Setup.simp X.q', β (X.pt (c j).2 t) (c j).1 (fun i => (c j).2 i.succ - (c j).2 0) ⬝ᵥ v j := by
  induction s using Finset.induction_on with
  | empty => simp [Setup.simplexChainIntegral]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, chainIntegral_add X β hβ, ih (fun k hk => hc k (Finset.mem_insert_of_mem hk))]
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

lemma chainIntegral_cap (X : Setup K N) (hm : X.q + X.q' + 1 = Fintype.card X.ι) (β : X.ValuedDifferentialForm X.q') (hβ : X.Closed0 true β)
    (η : X.ValuedDifferentialForm X.q) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (hch : ∀ σ ∈ ch.support, ∀ i, (σ i).1 ∈ X.cone) :
    X.simplexChainIntegral β (X.cap hm ch (X.straightSimplexDeRhamMap η)) = ∑ σ ∈ ch.support, (ch σ : ℂ) * capTerm X hm β η (X.tag σ).out σ := by
  have h := chainIntegral_sum_single X β hβ ch.support
    (fun σ => ((X.tag σ).out, fun b : Fin (X.q' + 1) => (σ ⟨X.q + b.val, by have := b.isLt; omega⟩).1))
    (fun σ => ((ch σ : ℤ) : ℂ) • X.straightSimplexDeRhamMap η (X.tag σ).out (fun a : Fin (X.q + 1) => (σ ⟨a.val, by have := a.isLt; omega⟩).1))
    (fun σ hσ i => hch σ hσ _)
  refine Eq.trans h (Finset.sum_congr rfl fun σ _ => ?_)
  simp only [dotProduct_smul, smul_eq_mul, integral_const_mul]
  rfl

lemma cyc_C (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
    (hf : X.IsFund o c ch) (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1)
    (G : (Fin (Fintype.card X.ι - 1) → X.Z) → ℂ) (hGi : ∀ g t, G (fun a => X.vertexAction₂ g (t a)) = G t)
    (hGb : ∀ t, X.Bdc c (Finset.univ.image t) → G t = 0) :
    ∑ σ ∈ ch.support, (ch σ : ℂ) * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
      (-1 : ℂ) ^ k.val * G (fun a => σ (e ▸ k.succAbove a)) = 0 := by
  set fc : (Fin (Fintype.card X.ι) → X.Z) → Fin (Fintype.card X.ι - 1 + 1) → (Fin (Fintype.card X.ι - 1) → X.Z) :=
    fun σ k a => σ (e ▸ k.succAbove a) with hfc
  set W : Finset ℂ := ((ch.support ×ˢ (Finset.univ : Finset (Fin (Fintype.card X.ι - 1 + 1)))).image
    fun p => G (fc p.1 p.2)).erase 0 with hW
  have key : ∀ w ∈ W, ∑ σ ∈ ch.support, (ch σ : ℂ) * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
      (-1 : ℂ) ^ k.val * (if G (fc σ k) = w then (1 : ℂ) else 0) = 0 := by
    intro w hw
    have h0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    have h := hf.2.1 e (fun t => if G t = w then 1 else 0) (fun g t => by simp only [hGi])
      (fun t ht => by simp [hGb t ht, Ne.symm h0])
    have h' := congrArg (fun z : ℤ => (z : ℂ)) h
    push_cast at h'
    exact h'
  have hG : ∀ σ ∈ ch.support, ∀ k, G (fc σ k) = ∑ w ∈ W, w * (if G (fc σ k) = w then (1 : ℂ) else 0) := by
    intro σ hσ k
    by_cases h : G (fc σ k) = 0
    · rw [h]
      refine (Finset.sum_eq_zero fun w hw => ?_).symm
      have := (Finset.mem_erase.mp hw).1
      simp [Ne.symm this]
    · have hmem : G (fc σ k) ∈ W :=
        Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨(σ, k), by simp [hσ], rfl⟩⟩
      simp [mul_ite, Finset.sum_ite_eq, hmem]
  calc ∑ σ ∈ ch.support, (ch σ : ℂ) * ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1 : ℂ) ^ k.val * G (fc σ k)
      = ∑ σ ∈ ch.support, (ch σ : ℂ) * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
          (-1 : ℂ) ^ k.val * ∑ w ∈ W, w * (if G (fc σ k) = w then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [← hG σ hσ k]
    _ = ∑ w ∈ W, w * ∑ σ ∈ ch.support, (ch σ : ℂ) * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
          (-1 : ℂ) ^ k.val * (if G (fc σ k) = w then (1 : ℂ) else 0) := by
        simp only [Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => ?_
        ring
    _ = 0 := Finset.sum_eq_zero fun w hw => by rw [key w hw, mul_zero]

theorem cupConeJ_main : CupConeJ := by
  intro hF hR hH K _ _ N X₀ o₀
  obtain ⟨ε₂, h2⟩ := hR K N X₀ o₀
  obtain ⟨ε₃, h3⟩ := hH K N X₀
  refine ⟨ε₂ * ε₃, ?_⟩
  intro X o hm hfix ho D η c ch hD hη hstd hsh hfund β hβ
  obtain ⟨G, hGi, hGb, hGe⟩ := h3 X hm hfix η c hη hstd hsh β hβ
  have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := by omega
  rw [hF K N X o D η c ch hD hη hstd hsh hfund β hβ,
    chainIntegral_cap X hm β hβ η ch (fun σ hσ => (hfund.1 σ hσ).1)]
  have hcyc := cyc_C X o c ch hfund e G hGi hGb
  have hη0 : X.Closed0 false η := ⟨hη.smooth, hη.eqv, hη.lev, hη.scale, hη.basic, hη.closed⟩
  have hterm : ∀ σ ∈ ch.support, ((ch σ * X.orient o σ : ℤ) : ℂ) *
      ∫ y in X.openSimplexCone σ ∩ determinantSlab X (X.tag σ).out, X.top y (β y (X.tag σ).out) (η y (X.tag σ).out) =
      (((ε₂ * ε₃ : ℤˣ) : ℤ) : ℂ) * ((ch σ : ℂ) * capTerm X hm β η (X.tag σ).out σ) +
      ((ε₂ : ℤ) : ℂ) * ((ch σ : ℂ) * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (-1 : ℂ) ^ k.val * G (fun a => σ (e ▸ k.succAbove a))) := by
    intro σ hσ
    have hv := hfund.1 σ hσ
    have r2 := h2 X o hm hfix ho η β hη0 hβ (X.tag σ).out σ hv.1
    have r3 := hGe e σ hv.1 hv.2
    rw [Int.cast_mul, mul_assoc, r2, r3]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcyc, mul_zero,
    add_zero]

end ArtinGaloisProofs.CupConeFormula

theorem ArtinGalois.CupProductOnCone.cupConeJ_holds : ArtinGalois.CupProductOnCone.CupConeJ := ArtinGaloisProofs.CupConeFormula.cupConeJ_main
