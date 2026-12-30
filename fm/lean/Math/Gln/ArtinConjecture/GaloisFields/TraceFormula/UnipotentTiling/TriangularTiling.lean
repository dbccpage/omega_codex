import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Data.Fin.Tuple.Sort
set_option autoImplicit false
open MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnipotentTiling

variable {A : Type*} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd₂ A] (μ : Measure A) [SigmaFinite μ]
  [μ.IsAddLeftInvariant] {K : AddSubgroup A} [Countable K] {D : Set A}

theorem tile_one (hD : IsAddFundamentalDomain K D μ) :
    (Measure.sum fun a : K => (μ.restrict D).map (fun x => (a : A) + x)) = μ := by
  conv_rhs => rw [← hD.sum_restrict]
  congr 1
  funext a
  have e := (MeasurableEquiv.addLeft (a : A)).restrict_map μ (a +ᵥ D)
  have hm : μ.map (MeasurableEquiv.addLeft (a : A)) = μ := by
    rw [MeasurableEquiv.coe_addLeft]; exact map_add_left_eq_self μ _
  have hp : (MeasurableEquiv.addLeft (a : A)) ⁻¹' (a +ᵥ D) = D := by
    ext x
    simp [MeasurableEquiv.coe_addLeft, Set.mem_vadd_set_iff_neg_vadd_mem, AddSubgroup.vadd_def]
  rw [hm, hp, MeasurableEquiv.coe_addLeft] at e
  exact e.symm

theorem tile_fin (hD : IsAddFundamentalDomain K D μ) : ∀ (n : ℕ) (F : (Fin n → K) → (Fin n → A) → Fin n → A),
    (∀ a, Measurable (F a)) →
    (∀ i a a' b b', (∀ j, i < j → a j = a' j ∧ b j = b' j) →
      F a b i - b i - (a i : A) = F a' b' i - b' i - (a' i : A)) →
    (Measure.sum fun a => (Measure.pi fun _ => μ.restrict D).map (F a)) = Measure.pi fun _ => μ
  | 0, F, _, _ => by
    have hF : ∀ a, F a = id := fun a => funext fun v => Subsingleton.elim _ _
    simp only [hF, Measure.map_id]
    rw [Measure.sum_fintype, Fintype.sum_unique, Measure.pi_of_empty, Measure.pi_of_empty]
  | n + 1, F, hF, hd => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have heD := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ.restrict D) 0
    have hc : Measurable fun t : Fin n → A => (Fin.cons 0 t : Fin (n + 1) → A) := by
      refine measurable_pi_iff.2 fun i => ?_
      induction i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact measurable_const
      | succ j => simp only [Fin.cons_succ]; exact measurable_pi_apply j
    set G : (Fin n → K) → (Fin n → A) → Fin n → A := fun a t i => F (Fin.cons 0 a) (Fin.cons 0 t) i.succ
    set φ : (Fin n → K) → (Fin n → A) → A := fun a t => F (Fin.cons 0 a) (Fin.cons 0 t) 0
    have hG : ∀ a, Measurable (G a) := fun a =>
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp ((hF _).comp hc)
    have hφ : ∀ a, Measurable (φ a) := fun a => (measurable_pi_apply _).comp ((hF _).comp hc)
    have ih := tile_fin hD n G hG (fun i a a' b b' h => by
      have := hd i.succ (Fin.cons 0 a) (Fin.cons 0 a') (Fin.cons 0 b) (Fin.cons 0 b') (fun j hj => by
        induction j using Fin.cases with
        | zero => exact absurd hj (not_lt_of_ge (Fin.zero_le _))
        | succ l => simpa using h l (Fin.succ_lt_succ_iff.1 hj))
      simpa [G] using this)
    set ρ := Measure.pi fun _ : Fin n => μ.restrict D
    set S : (Fin n → K) → A × (Fin n → A) → A × (Fin n → A) := fun a' p => (φ a' p.2 + p.1, G a' p.2)
    have hS : ∀ a', Measurable (S a') := fun a' =>
      (((hφ a').comp measurable_snd).add measurable_fst).prodMk ((hG a').comp measurable_snd)
    set τ : K → A × (Fin n → A) → A × (Fin n → A) := fun a0 p => ((a0 : A) + p.1, p.2)
    have hτ : ∀ a0, Measurable (τ a0) := fun a0 =>
      (measurable_const.add measurable_fst).prodMk measurable_snd
    have e1 : ∀ v, e v = (v 0, Fin.tail v) := fun v => by
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth_zero]
    have e2 : ∀ p, e.symm p = Fin.cons p.1 p.2 := fun p => by
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
    have hFd : ∀ a v, F a v = e.symm (S (Fin.tail a) (τ (a 0) (e v))) := fun a v => by
      funext i
      rw [e1, e2]
      simp only [S, τ]
      induction i using Fin.cases with
      | zero =>
        have := hd 0 a (Fin.cons 0 (Fin.tail a)) v (Fin.cons 0 (Fin.tail v)) (fun j hj => by
          induction j using Fin.cases with
          | zero => exact absurd hj (lt_irrefl _)
          | succ l => simp [Fin.tail])
        simp only [Fin.cons_zero, ZeroMemClass.coe_zero, sub_zero] at this
        simp only [Fin.cons_zero, φ, ← this]
        abel
      | succ l =>
        have := hd l.succ a (Fin.cons 0 (Fin.tail a)) v (Fin.cons 0 (Fin.tail v)) (fun j hj => by
          induction j using Fin.cases with
          | zero => exact absurd hj (not_lt_of_ge (Fin.zero_le _))
          | succ l => simp [Fin.tail])
        simp only [Fin.cons_succ, Fin.tail, sub_left_inj] at this
        simp only [Fin.cons_succ, G, Fin.tail]
        exact this
    have hpiD : (Measure.pi fun _ : Fin (n + 1) => μ.restrict D) = ((μ.restrict D).prod ρ).map e.symm :=
      (heD.symm _).map_eq.symm
    have hpi : (Measure.pi fun _ : Fin (n + 1) => μ) = (μ.prod (Measure.pi fun _ : Fin n => μ)).map e.symm :=
      (he.symm _).map_eq.symm
    have hterm : ∀ a, (Measure.pi fun _ : Fin (n + 1) => μ.restrict D).map (F a) =
        ((((μ.restrict D).prod ρ).map (τ (a 0))).map (S (Fin.tail a))).map e.symm := fun a => by
      have hF' : F a = e.symm ∘ S (Fin.tail a) ∘ τ (a 0) ∘ e := funext fun v => hFd a v
      rw [hpiD, hF', Measure.map_map (e.symm.measurable.comp ((hS _).comp ((hτ _).comp e.measurable)))
        e.symm.measurable, Measure.map_map (hS _) (hτ _),
        Measure.map_map e.symm.measurable ((hS _).comp (hτ _))]
      exact congrArg (fun f => Measure.map f _) (funext fun p => by simp)
    have inner : ∀ a', (Measure.sum fun a0 : K => (((μ.restrict D).prod ρ).map (τ a0)).map (S a')) =
        μ.prod (ρ.map (G a')) := fun a' => by
      have hsk : MeasurePreserving (fun p : (Fin n → A) × A => (G a' p.1, φ a' p.1 + p.2)) (ρ.prod μ)
          ((ρ.map (G a')).prod μ) :=
        ((hG a').measurePreserving ρ).skew_product (((hφ a').comp measurable_fst).add measurable_snd)
          (Filter.Eventually.of_forall fun v => (measurePreserving_add_left μ _).map_eq)
      have hmid : MeasurePreserving (S a') (μ.prod ρ) (μ.prod (ρ.map (G a'))) :=
        (Measure.measurePreserving_swap.comp hsk).comp Measure.measurePreserving_swap
      have hτp : ∀ a0, ((μ.restrict D).prod ρ).map (τ a0) = ((μ.restrict D).map (fun x => (a0 : A) + x)).prod ρ :=
        fun a0 => by
          have : τ a0 = Prod.map (fun x => (a0 : A) + x) id := rfl
          rw [this, ← Measure.map_prod_map _ _ (measurable_const_add (a0 : A)) measurable_id, Measure.map_id]
      rw [← Measure.map_sum (hS a').aemeasurable]
      simp_rw [hτp]
      rw [← Measure.prod_sum_left, tile_one μ hD, hmid.map_eq]
    have outer : (Measure.sum fun a' : Fin n → K => μ.prod (ρ.map (G a'))) = μ.prod (Measure.pi fun _ => μ) := by
      rw [← Measure.prod_sum_right, ih]
    set eq : (Fin n → K) × K ≃ (Fin (n + 1) → K) := (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => K)
    have hsum : (Measure.sum fun a : Fin (n + 1) → K =>
        (((μ.restrict D).prod ρ).map (τ (a 0))).map (S (Fin.tail a))) = μ.prod (Measure.pi fun _ => μ) := by
      rw [← Measure.sum_comp_equiv eq, ← outer]
      have : ∀ p : (Fin n → K) × K, eq p 0 = p.2 ∧ Fin.tail (eq p) = p.1 := fun p => by
        simp [eq, Fin.consEquiv]
      simp only [Function.comp_def, (this _).1, (this _).2]
      rw [← Measure.sum_sum (fun (a' : Fin n → K) (a0 : K) => (((μ.restrict D).prod ρ).map (τ a0)).map (S a'))]
      simp_rw [inner]
    simp_rw [hterm]
    rw [← Measure.map_sum e.symm.measurable.aemeasurable, hsum, hpi]

theorem tile_rank (hD : IsAddFundamentalDomain K D μ) {ι : Type} [Fintype ι] (rk : ι → ℕ)
    (F : (ι → K) → (ι → A) → ι → A) (hF : ∀ a, Measurable (F a))
    (hd : ∀ i a a' b b', (∀ j, rk i < rk j → a j = a' j ∧ b j = b' j) →
      F a b i - b i - (a i : A) = F a' b' i - b' i - (a' i : A)) :
    (Measure.sum fun a => (Measure.pi fun _ => μ.restrict D).map (F a)) = Measure.pi fun _ => μ := by
  set e0 := Fintype.equivFin ι
  set σ := Tuple.sort (rk ∘ e0.symm)
  have hmono : Monotone ((rk ∘ e0.symm) ∘ σ) := Tuple.monotone_sort _
  set e : ι ≃ Fin (Fintype.card ι) := e0.trans σ.symm
  have hlt : ∀ i j, rk i < rk j → e i < e j := fun i j h => lt_of_not_ge fun hle => by
    have := hmono hle
    simp [e] at this
    omega
  set E := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => A) e
  have hE : MeasurePreserving E (Measure.pi fun _ : ι => μ) (Measure.pi fun _ => μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => μ) e
  have hED : MeasurePreserving E (Measure.pi fun _ : ι => μ.restrict D) (Measure.pi fun _ => μ.restrict D) :=
    measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => μ.restrict D) e
  have ha : ∀ b i, E b (e i) = b i := fun b i => by
    simp only [E, MeasurableEquiv.coe_piCongrLeft]
    exact Equiv.piCongrLeft_apply_apply (P := fun _ => A) e b i
  have hs : ∀ b i, E.symm b i = b (e i) := fun b i => by
    conv_rhs => rw [← E.apply_symm_apply b, ha]
  set Ek : (ι → K) ≃ (Fin (Fintype.card ι) → K) := Equiv.piCongrLeft (fun _ => K) e
  have hk : ∀ a i, Ek.symm a i = a (e i) := fun a i => by
    simp [Ek, Equiv.piCongrLeft_symm_apply]
  have h := tile_fin μ hD _ (fun a' => E ∘ F (Ek.symm a') ∘ E.symm)
    (fun a' => E.measurable.comp ((hF _).comp E.symm.measurable))
    (fun i a₁ a₂ b₁ b₂ h => by
      obtain ⟨i, rfl⟩ := e.surjective i
      simp only [Function.comp_apply, ha]
      rw [← hs b₁ i, ← hs b₂ i, ← hk a₁ i, ← hk a₂ i]
      refine hd i _ _ _ _ fun j hj => ?_
      rw [hs, hs, hk, hk]
      exact h _ (hlt i j hj))
  rw [← (hE.symm _).map_eq, ← h, Measure.map_sum E.symm.measurable.aemeasurable,
    ← Measure.sum_comp_equiv Ek.symm]
  congr 1
  funext a'
  rw [← hED.map_eq, Measure.map_map ((E.measurable.comp ((hF _).comp E.symm.measurable))) E.measurable,
    Measure.map_map E.symm.measurable ((E.measurable.comp ((hF _).comp E.symm.measurable)).comp E.measurable)]
  exact congrArg (fun f => Measure.map f _) (funext fun p => by simp)

end ArtinGaloisProofs.UnipotentTiling
