import Mathlib
set_option autoImplicit false
open MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TriangularShearMeasure

section Shear
variable {ι K : Type} [Fintype ι] [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] (μ : ι → Measure K) [∀ i, SigmaFinite (μ i)]
  [∀ i, (μ i).IsAddLeftInvariant]

theorem measurePreserving_single_shear_pi (p : ι → Prop) (c : (ι → K) → ι → K) (hc : Continuous c)
    (hd : ∀ a b : ι → K, (∀ i, ¬ p i → a i = b i) → ∀ i, p i → c a i = c b i) :
    MeasurePreserving (fun a i => if p i then a i - c a i else a i)
      (Measure.pi μ) (Measure.pi μ) := by
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => K) p
  let μp := Measure.pi fun i : {i // p i} => μ i
  let μn := Measure.pi fun i : {i // ¬ p i} => μ i
  let lift : ({i // ¬ p i} → K) → ι → K := fun n i => if h : p i then 0 else n ⟨i, h⟩
  have hlift : Continuous lift := continuous_pi fun i => by
    by_cases h : p i
    · simp only [lift, dif_pos h]; exact continuous_const
    · simp only [lift, dif_neg h]; exact continuous_apply _
  let g : ({i // ¬ p i} → K) → ({i // p i} → K) → {i // p i} → K := fun n a i => -c (lift n) i + a i
  have hg : Measurable (Function.uncurry g) := by
    refine Continuous.measurable ?_
    refine continuous_pi fun i => ?_
    exact (((continuous_apply _).comp (hc.comp (hlift.comp continuous_fst))).neg).add
      ((continuous_apply _).comp continuous_snd)
  have h1 : MeasurePreserving (fun z : ({i // ¬ p i} → K) × ({i // p i} → K) => (z.1, g z.1 z.2))
      (μn.prod μp) (μn.prod μp) :=
    (MeasurePreserving.id μn).skew_product hg (Filter.Eventually.of_forall fun n =>
      (measurePreserving_add_left μp (fun i : {i // p i} => -c (lift n) i)).map_eq)
  have hE : MeasurePreserving E (Measure.pi μ) (μp.prod μn) := by
    simpa only [E, μp, μn] using measurePreserving_piEquivPiSubtypeProd μ p
  have h2 : MeasurePreserving Prod.swap (μp.prod μn) (μn.prod μp) := Measure.measurePreserving_swap
  have h3 : MeasurePreserving Prod.swap (μn.prod μp) (μp.prod μn) := Measure.measurePreserving_swap
  have := (hE.symm E).comp (h3.comp (h1.comp (h2.comp hE)))
  convert this using 1
  funext a i
  by_cases h : p i
  · have e : c (lift fun j => a j) i = c a i := hd _ _ (fun j hj => by simp [lift, hj]) i h
    simp [E, g, Function.comp, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h, e]
    abel
  · simp [E, Function.comp, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h]

theorem shearF (L : ι → ℕ) (c : (ι → K) → ι → K) (hc : Continuous c)
    (hd : ∀ a b : ι → K, ∀ i, (∀ j, L j < L i → a j = b j) → c a i = c b i) :
    MeasurePreserving (fun a i => a i - c a i) (Measure.pi μ) (Measure.pi μ) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, L i < N :=
    ⟨Finset.univ.sup L + 1, fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  have H : ∀ d, d ≤ N → MeasurePreserving (fun a i => if N - d ≤ L i then a i - c a i else a i)
      (Measure.pi μ) (Measure.pi μ) := by
    intro d
    induction d with
    | zero =>
      intro _
      convert MeasurePreserving.id (Measure.pi μ) using 1
      funext a i
      simp [Nat.not_le.2 (hN i)]
    | succ d ih =>
      intro hle
      have h := (measurePreserving_single_shear_pi μ (fun i => L i = N - (d + 1)) c hc fun a b e i hi =>
        hd a b i fun j hj => e j (by omega)).comp (ih (by omega))
      convert h using 1
      funext a i
      simp only [Function.comp]
      by_cases h1 : L i = N - (d + 1)
      · have e : c (fun i => if N - d ≤ L i then a i - c a i else a i) i = c a i :=
          hd _ _ i fun j hj => if_neg (by omega)
        rw [if_pos (by omega), if_pos h1, if_neg (by omega), e]
      · rw [if_neg h1]
        by_cases h2 : N - d ≤ L i
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg (by omega)]
  simpa using H N le_rfl

variable {P : Type} [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]

def triangularShearIterate (c : P → (ι → K) → ι → K) (p : P) (b : ι → K) : ℕ → ι → K
  | 0 => b
  | k + 1 => b - c p (triangularShearIterate c p b k)

omit [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] [Fintype ι] [MeasurableSpace P] [OpensMeasurableSpace P] in
theorem continuous_shearIterate (c : P → (ι → K) → ι → K) (hc : Continuous fun q : P × (ι → K) => c q.1 q.2) (k : ℕ) :
    Continuous fun q : P × (ι → K) => triangularShearIterate c q.1 q.2 k := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih => exact continuous_snd.sub (hc.comp (continuous_fst.prodMk ih))

variable (L : ι → ℕ) (c : P → (ι → K) → ι → K)

omit [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [Fintype ι] [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P] in
theorem shearIterate_stable_succ (hd : ∀ p a b i, (∀ j, L j < L i → a j = b j) → c p a i = c p b i) (p : P) (b : ι → K) :
    ∀ k, ∀ i, L i < k → triangularShearIterate c p b k i = triangularShearIterate c p b (k + 1) i := by
  intro k
  induction k with
  | zero => intro i h; omega
  | succ k ih =>
    intro i hi
    show b i - c p (triangularShearIterate c p b k) i = b i - c p (triangularShearIterate c p b (k + 1)) i
    rw [hd p (triangularShearIterate c p b k) (triangularShearIterate c p b (k + 1)) i fun j hj => ih j (by omega)]

omit [TopologicalSpace K] [IsTopologicalAddGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [Fintype ι] [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P] in
theorem shearIterate_add_eq_self (hd : ∀ p a b i, (∀ j, L j < L i → a j = b j) → c p a i = c p b i) (p : P) (a : ι → K) :
    ∀ k, ∀ i, L i < k → triangularShearIterate c p (a + c p a) k i = a i := by
  intro k
  induction k with
  | zero => intro i h; omega
  | succ k ih =>
    intro i hi
    show (a + c p a) i - c p (triangularShearIterate c p (a + c p a) k) i = a i
    rw [hd p (triangularShearIterate c p (a + c p a) k) a i fun j hj => ih j (by omega)]
    simp

theorem hN (i : ι) : L i < Finset.univ.sup L + 1 := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))

def triangularShearEquiv (hc : Continuous fun q : P × (ι → K) => c q.1 q.2)
    (hd : ∀ p a b i, (∀ j, L j < L i → a j = b j) → c p a i = c p b i) : (P × (ι → K)) ≃ᵐ (P × (ι → K)) where
  toFun q := (q.1, q.2 + c q.1 q.2)
  invFun q := (q.1, triangularShearIterate c q.1 q.2 (Finset.univ.sup L + 1))
  left_inv q := by
    ext1
    · rfl
    · funext i; exact shearIterate_add_eq_self L c hd q.1 q.2 _ i (hN L i)
  right_inv q := by
    ext1
    · rfl
    · funext i
      have e : ∀ i, triangularShearIterate c q.1 q.2 (Finset.univ.sup L + 1) i = triangularShearIterate c q.1 q.2 (Finset.univ.sup L + 1 + 1) i :=
        fun i => shearIterate_stable_succ L c hd q.1 q.2 _ i (hN L i)
      show triangularShearIterate c q.1 q.2 (Finset.univ.sup L + 1) i + c q.1 (triangularShearIterate c q.1 q.2 (Finset.univ.sup L + 1)) i = q.2 i
      rw [e i]
      show q.2 i - c q.1 (triangularShearIterate c q.1 q.2 (Finset.univ.sup L + 1)) i + c q.1 (triangularShearIterate c q.1 q.2 (Finset.univ.sup L + 1)) i = q.2 i
      abel
  measurable_toFun := measurable_fst.prodMk (continuous_snd.add hc).measurable
  measurable_invFun := measurable_fst.prodMk (continuous_shearIterate c hc _).measurable

theorem triangularShearEquiv_apply (hc : Continuous fun q : P × (ι → K) => c q.1 q.2)
    (hd : ∀ p a b i, (∀ j, L j < L i → a j = b j) → c p a i = c p b i) (q : P × (ι → K)) :
    triangularShearEquiv L c hc hd q = (q.1, q.2 + c q.1 q.2) := rfl

theorem measurePreserving_triangularShearEquiv_snd (hc : Continuous fun q : P × (ι → K) => c q.1 q.2)
    (hd : ∀ p a b i, (∀ j, L j < L i → a j = b j) → c p a i = c p b i) (p : P) :
    MeasurePreserving (fun a => (triangularShearEquiv L c hc hd (p, a)).2) (Measure.pi μ) (Measure.pi μ) := by
  have h := shearF μ L (fun a => -c p a) ((hc.comp (Continuous.prodMk_right p)).neg)
    fun a b i h => by simp only [Pi.neg_apply, hd p a b i h]
  convert h using 1
  funext a i
  simp [triangularShearEquiv_apply, sub_neg_eq_add]
end Shear

theorem pi_smul_eq_prod_smul_pi {ι K : Type} [Fintype ι] [MeasurableSpace K] (ν : Measure K) [SigmaFinite ν] (w : ι → ENNReal)
    [∀ i, SigmaFinite (w i • ν)] :
    Measure.pi (fun i => w i • ν) = (∏ i, w i) • Measure.pi (fun _ : ι => ν) := by
  refine (Measure.pi_eq fun s _ => ?_)
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

end ArtinGaloisProofs.TriangularShearMeasure
