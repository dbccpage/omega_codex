import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Minors
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
namespace ArtinSoluble.G.Can.Exp
open MvPolynomial
variable {ι κ σ K : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {a b : Finset ι → K}

noncomputable def mv (a : Finset ι → K) : MvPolynomial ι K := ev (fun J => C (a J)) X

@[simp] theorem eval_mv (t : ι → K) : eval t (mv a) = ev a t := by simp [mv, map_ev]

theorem degreeOf_ev (A : Finset κ → K) (T : κ → MvPolynomial ι K) (i) :
    degreeOf i (ev (fun J => C (A J)) T) ≤ ∑ k, degreeOf i (T k) :=
  (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun J _ => (degreeOf_C_mul_le _ _ _).trans
    ((degreeOf_prod_le _ _ _).trans (Finset.sum_le_sum_of_subset J.subset_univ)))

theorem ev_indicator (a : Finset ι → K) (Y : Finset ι) (t : ι → K) :
    ev a ((Y : Set ι).indicator t) = ev (fun J => if J ⊆ Y then a J else 0) t := by
  refine Finset.sum_congr rfl fun J _ => ?_
  simp [Set.indicator_apply, Finset.prod_ite_zero, Finset.subset_iff]

theorem ev_split {Y : Finset ι} (h : ∀ J, a J = a (J ∩ Y) * a (J \ Y)) (t : ι → K) :
    ev a t = ev a ((Y : Set ι).indicator t) * ev a ((Y : Set ι)ᶜ.indicator t) := by
  rw [← Finset.coe_compl, ev_indicator, ev_indicator]
  simp only [ev, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun J => (J ∩ Y, J \ Y)) (fun x => x.1 ∪ x.2) (by simp [Finset.subset_iff]) (by simp)
    (fun J _ => sup_inf_sdiff J Y) (fun x hx => ?_) fun J _ => ?_
  · simp [Finset.subset_iff] at hx
    ext <;> grind
  · rw [h J, ← Finset.prod_inter_mul_prod_diff J Y]; ring

variable [Nontrivial ι] (ha : Connected a) (a1 : a ∅ = 1)
include ha a1

theorem degreeOf_ne (i : ι) : degreeOf i (mv a) ≠ 0 := fun h => by
  have h1 : (fun J => if J ⊆ {i}ᶜ then a J else 0) = a := ev_injective fun t => by
    rw [← ev_indicator, ← eval_mv, ← eval_mv]
    refine eval₂Hom_congr' rfl (fun j hj _ => Set.indicator_of_mem ?_ _) rfl
    have : j ≠ i := fun e => mem_vars_iff_degreeOf_ne_zero.1 hj (e ▸ h)
    simpa
  have h2 : ∀ J, i ∈ J → a J = 0 := fun J hJ => by simpa [hJ] using (congrFun h1 J).symm
  obtain ⟨j, hj⟩ := exists_ne i
  refine hj (Finset.mem_singleton.1 (ha {i} (fun J => ?_) i (by simp) j))
  by_cases hJ : i ∈ J <;> simp [hJ, h2, a1, Finset.sdiff_singleton_eq_erase]

theorem eq_of_mv_dvd (b1 : b ∅ = 1) (h : mv a ∣ mv b) : b = a := by
  obtain ⟨c, hc⟩ := h
  have c1 : eval 0 c = 1 := by
    simpa only [map_mul, eval_mv, ev_at_zero, a1, b1, one_mul] using congrArg (eval 0) hc.symm
  refine ev_injective fun t => ?_
  rw [← eval_mv, hc, map_mul, eval_mv, show eval t c = eval 0 c from eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl,
    c1, mul_one]
  have h1 : degreeOf i (mv b) ≤ 1 := (degreeOf_ev b X i).trans (by simp [degreeOf_X])
  rw [hc, degreeOf_mul_eq (p := mv a) (ha.prime a1).ne_zero (by rintro rfl; simp at c1)] at h1
  have := degreeOf_ne ha a1 i
  have := mem_vars_iff_degreeOf_ne_zero.1 hi
  omega

theorem exists_eq_of_zeros [IsAlgClosed K] [Finite σ] {b : σ → Finset ι → K} (b1 : ∀ s, b s ∅ = 1) {P : σ → Prop}
    (h : ∀ t, ev a t = 0 → ∃ s, P s ∧ ev (b s) t = 0) : ∃ s, P s ∧ b s = a := by
  classical
  let _ := Fintype.ofFinite σ
  have pr : Prime (mv a) := ha.prime a1
  have := (Ideal.span_singleton_prime pr.ne_zero).2 pr
  have h1 : ∏ s with P s, mv (b s) ∈ Ideal.span {mv a} := by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) (Ideal.span {mv a})]
    intro t ht
    simpa [Finset.prod_eq_zero_iff] using h t (by simpa using ht _ (Ideal.mem_span_singleton_self _))
  obtain ⟨s, hs, hd⟩ := pr.exists_mem_finset_dvd (Ideal.mem_span_singleton.1 h1)
  exact ⟨s, by simpa using hs, eq_of_mv_dvd ha a1 (b1 s) hd⟩

theorem connected_of_simple [Infinite K] [Fintype σ] {b : σ → Finset ι → K} (b1 : ∀ s, b s ∅ = 1) {s₀ : σ}
    (hs : ∀ s, b s = a ↔ s = s₀) {A : Finset κ → K} {π : κ → ι} (hA : ∀ t, ev A (t ∘ π) = ∏ s, ev (b s) t)
    (inv : ∀ k l, π k = π l → ∃ δ : Equiv.Perm κ, δ k = l ∧ π ∘ δ = π ∧ ∀ t, ev A (t ∘ δ) = ev A t) : Connected A := by
  classical
  have pr : Prime (mv a) := ha.prime a1
  obtain ⟨R, hR, dR⟩ : ∃ R : Set κ → MvPolynomial ι K, (∀ Z t, eval t (R Z) = ev A (Z.indicator (t ∘ π))) ∧
      ∀ Z i, (∀ k ∈ Z, i ≠ π k) → degreeOf i (R Z) = 0 :=
    ⟨fun Z => ev (fun J => C (A J)) (Z.indicator (X ∘ π)), fun Z t => by
      rw [map_ev]; congr 1 <;> funext k <;> simp [Set.indicator_apply, apply_ite (eval t)],
      fun Z i h => Nat.le_zero.1 ((degreeOf_ev _ _ _).trans (Finset.sum_eq_zero fun k _ => by
        by_cases hk : k ∈ Z <;> simp [hk, degreeOf_X, h]).le)⟩
  have top : R .univ = mv a * ∏ s ∈ {s₀}ᶜ, mv (b s) := MvPolynomial.funext fun t => by
    simp [hR, hA, Fintype.prod_eq_mul_prod_compl s₀, (hs s₀).2 rfl]
  have once : ¬ mv a * mv a ∣ R .univ := fun h => by
    rw [top, mul_dvd_mul_iff_left pr.ne_zero] at h
    obtain ⟨s, h1, h2⟩ := pr.exists_mem_finset_dvd h
    simp [(hs s).1 (eq_of_mv_dvd ha a1 (b1 s) h2)] at h1
  let Sp (Y : Set κ) := ∀ t, ev A t = ev A (Y.indicator t) * ev A (Yᶜ.indicator t)
  have sp : ∀ {Y}, Sp Y → ∀ Z, R Z = R (Y ∩ Z) * R (Yᶜ ∩ Z) := fun h Z => MvPolynomial.funext fun t => by
    rw [map_mul, hR, hR, hR, h, Set.indicator_indicator, Set.indicator_indicator]
  have key : ∀ Y, Sp Y → mv a ∣ R Y → ∀ k, k ∈ Y := fun Y hY hd k => by
    by_contra hk
    have : ∀ F : Finset κ, ∃ W, (∀ Z, R (Z ∩ W) ∣ R Z) ∧ mv a ∣ R W ∧ ∀ l ∈ F, l ∈ W → π k ≠ π l := fun F => by
      induction F using Finset.induction with
      | empty => exact ⟨.univ, by simp, ⟨_, top⟩, by simp⟩
      | insert l F _ ih =>
        obtain ⟨W, h1, h2, h3⟩ := ih
        rcases ne_or_eq (π k) (π l) with e | e
        · exact ⟨W, h1, h2, by simpa [e] using h3⟩
        obtain ⟨δ, rfl, hπ, hδ⟩ := inv l k e.symm
        have h4 : ∀ (Y : Set κ) t, ev A ((δ ⁻¹' Y).indicator (t ∘ δ)) = ev A (Y.indicator t) := fun Y t =>
          hδ (Y.indicator t)
        have h5 : Sp (δ ⁻¹' Y) := (δ.injective.surjective_comp_right).forall.2 fun t => by
          simp only [← Set.preimage_compl, h4, hδ]; exact hY t
        have h6 : R (δ ⁻¹' Y) = R Y := MvPolynomial.funext fun t => by rw [hR, hR, ← h4 Y, Function.comp_assoc, hπ]
        refine ⟨δ ⁻¹' Y ∩ W, fun Z => ?_, (pr.dvd_or_dvd (sp h5 W ▸ h2)).resolve_right fun h => once ?_, by
          simp only [Finset.forall_mem_insert]
          exact ⟨fun h => (hk h.1).elim, fun l hl h => h3 l hl h.2⟩⟩
        · rw [Set.inter_left_comm]; exact Dvd.dvd.trans ⟨_, sp h5 _⟩ (h1 Z)
        · rw [sp h5 .univ, Set.inter_univ, Set.inter_univ, h6]; exact mul_dvd_mul hd (h.trans (h1 _))
    obtain ⟨W, h1, ⟨c, hc⟩, h3⟩ := this .univ
    have h4 := dR W (π k) fun l => h3 l (by simp)
    rw [hc, degreeOf_mul_eq pr.ne_zero (by rintro rfl; exact once (Dvd.dvd.trans (by simp [hc]) (h1 _)))] at h4
    exact degreeOf_ne ha a1 (π k) (by omega)
  intro Y hY i hi j
  have h1 : Sp Y := ev_split hY
  rcases pr.dvd_or_dvd ⟨_, (sp h1 _).symm.trans top⟩ with h | h <;> rw [Set.inter_univ] at h
  · exact key _ h1 h j
  · exact (key _ (fun t => by rw [compl_compl, mul_comm]; exact h1 t) h i hi).elim

end ArtinSoluble.G.Can.Exp
