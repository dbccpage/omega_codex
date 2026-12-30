import Mathlib

open Filter Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum

theorem geom_pi (n : ℕ) : ∀ (𝕜 : Type) [NormedField 𝕜] [CompleteSpace 𝕜] (w : Fin n → 𝕜), (∀ i, ‖w i‖ < 1) →
    HasSum (fun l : Fin n → ℕ => ∏ i, w i ^ l i) (∏ i, (1 - w i)⁻¹) := by
  induction n with
  | zero =>
    intro 𝕜 _ _ w _
    have e : (fun l : Fin 0 → ℕ => ∏ i, w i ^ l i) = fun _ => 1 := by funext l; simp
    rw [e, Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_single (f := fun _ : Fin 0 → ℕ => (1 : 𝕜)) (default : Fin 0 → ℕ)
      (fun b hb => absurd (Subsingleton.elim b default) hb)
  | succ n ih =>
    intro 𝕜 _ _ w hw
    have h0 : HasSum (fun m : ℕ => w 0 ^ m) (1 - w 0)⁻¹ := hasSum_geometric_of_norm_lt_one (hw 0)
    have h1 := ih 𝕜 (fun i => w i.succ) (fun i => hw _)
    have hn0 : Summable (fun m : ℕ => ‖w 0 ^ m‖) := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hw 0)
    have hr := (ih ℝ (fun i => ‖w i.succ‖) (fun i => by rw [norm_norm]; exact hw i.succ)).summable
    have hn1 : Summable (fun l : Fin n → ℕ => ‖∏ i, w i.succ ^ l i‖) := by
      refine hr.congr (fun l => ?_)
      rw [norm_prod]
      exact Finset.prod_congr rfl (fun i _ => (norm_pow _ _).symm)
    have hs : Summable fun x : ℕ × (Fin n → ℕ) => w 0 ^ x.1 * ∏ i, w i.succ ^ x.2 i :=
      summable_mul_of_summable_norm (R := 𝕜) (f := fun m : ℕ => w 0 ^ m)
        (g := fun l : Fin n → ℕ => ∏ i, w i.succ ^ l i) hn0 hn1
    have hm : HasSum (fun x : ℕ × (Fin n → ℕ) => w 0 ^ x.1 * ∏ i, w i.succ ^ x.2 i)
        ((1 - w 0)⁻¹ * ∏ i : Fin n, (1 - w i.succ)⁻¹) := HasSum.mul (f := fun m : ℕ => w 0 ^ m)
        (g := fun l : Fin n → ℕ => ∏ i, w i.succ ^ l i) h0 h1 hs
    have e2 : (fun l : Fin (n + 1) → ℕ => ∏ i, w i ^ l i) ∘ (Fin.consEquiv fun _ => ℕ) =
        fun x : ℕ × (Fin n → ℕ) => w 0 ^ x.1 * ∏ i, w i.succ ^ x.2 i := by
      funext x
      simp only [Function.comp, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Fin.prod_univ_succ, ← Equiv.hasSum_iff (Fin.consEquiv fun _ => ℕ), e2]
    exact hm

theorem sum_blocks {Q L : Type} (T : L → Finset Q) (hT : Pairwise fun l l' => Disjoint (T l) (T l'))
    (F : Q → ℂ) (φ : L → ℂ) (hF0 : ∀ x, (∀ l, x ∉ T l) → F x = 0) (hF : ∀ l, ∀ x ∈ T l, F x = φ l) (s : ℂ)
    (hs : HasSum (fun l => ((T l).card : ℂ) * φ l) s) (hn : Summable fun l => ((T l).card : ℝ) * ‖φ l‖) :
    HasSum F s ∧ Summable (fun x => ‖F x‖) := by
  let e : (Σ l, T l) → Q := fun p => p.2.1
  have he : Function.Injective e := by
    rintro ⟨l, x, hx⟩ ⟨l', x', hx'⟩ h
    simp only [e] at h
    subst h
    have : l = l' := by
      by_contra hne
      exact Finset.disjoint_left.1 (hT hne) hx hx'
    subst this
    rfl
  have hsupp : ∀ x, x ∉ Set.range e → F x = 0 := by
    intro x hx
    refine hF0 x (fun l hl => hx ⟨⟨l, x, hl⟩, rfl⟩)
  have hG : ∀ p : Σ l, T l, F (e p) = φ p.1 := fun p => hF p.1 p.2.1 p.2.2
  have hnG : Summable (fun p : Σ l, T l => ‖F (e p)‖) := by
    refine (summable_sigma_of_nonneg (fun p => norm_nonneg _)).2 ⟨fun l => Summable.of_finite, ?_⟩
    refine hn.congr (fun l => ?_)
    simp only [hG]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hsG : Summable (fun p : Σ l, T l => F (e p)) := hnG.of_norm
  have exists_place_above₆ : ∀ l, HasSum (fun x : T l => F (e ⟨l, x⟩)) (((T l).card : ℂ) * φ l) := by
    intro l
    have := hasSum_fintype (fun x : T l => F (e ⟨l, x⟩))
    convert this using 1
    simp only [hG]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have h3 := hsG.hasSum.sigma exists_place_above₆
  have h4 : ∑' p, F (e p) = s := h3.unique hs
  refine ⟨(he.hasSum_iff hsupp).1 (h4 ▸ hsG.hasSum), ?_⟩
  exact (he.summable_iff (f := fun x => ‖F x‖) (fun x hx => by simp [hsupp x hx])).1 hnG

end GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum
