import Mathlib
set_option autoImplicit false
open MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertUnramifiedVector
variable {ι K : Type} [Fintype ι] [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [SigmaFinite μ]
  [μ.IsAddLeftInvariant]

theorem shear_one (p : ι → Prop) (c : (ι → K) → ι → K) (hc : Continuous c)
    (hd : ∀ a b : ι → K, (∀ i, ¬ p i → a i = b i) → ∀ i, p i → c a i = c b i) :
    MeasurePreserving (fun a i => if p i then a i - c a i else a i)
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => K) p
  let μp := Measure.pi fun _ : {i // p i} => μ
  let μn := Measure.pi fun _ : {i // ¬ p i} => μ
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
  have hE : MeasurePreserving E (Measure.pi fun _ : ι => μ) (μp.prod μn) := by
    simpa only [E, μp, μn] using measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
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

theorem shear (L : ι → ℕ) (c : (ι → K) → ι → K) (hc : Continuous c)
    (hd : ∀ a b : ι → K, ∀ i, (∀ j, L j < L i → a j = b j) → c a i = c b i) :
    MeasurePreserving (fun a i => a i - c a i) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, L i < N := ⟨Finset.univ.sup L + 1, fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))⟩
  have H : ∀ d, d ≤ N → MeasurePreserving (fun a i => if N - d ≤ L i then a i - c a i else a i)
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
    intro d
    induction d with
    | zero =>
      intro _
      convert MeasurePreserving.id (Measure.pi fun _ : ι => μ) using 1
      funext a i
      simp [Nat.not_le.2 (hN i)]
    | succ d ih =>
      intro hle
      have h := (shear_one μ (fun i => L i = N - (d + 1)) c hc fun a b e i hi =>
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

end ArtinGaloisProofs.InertUnramifiedVector
