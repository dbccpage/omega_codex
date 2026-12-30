import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection.SimpleZeros
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection.ConjugateEmbeddings

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem generalMemberSimpleZeros_holds₂ : GeneralMemberSimpleZeros k F := by
  intro k' _ _ _ _ F' _ _ _ _ _ ι hι r m f θ τ s Z hf h0 hθτ hs hZ
  subst hZ
  set Z0 := {φ : F →ₐ[k] k' | ∑ i : Fin (r + 2), θ i * φ (f i) = 0} with hZ0
  have hθ : LinearIndependent k θ := linearIndependent_of_algebraicIndependent_succ θ h0 (hθτ.comp Sum.inl Sum.inl_injective)
  have hf0 : ∀ i, f i ≠ 0 := fun i => hf.ne_zero i
  have hpts := pts (k := k) (F := F) k' F' ι hι
  have hsne : s ≠ 0 := by
    intro h
    rw [hs] at h
    exact hf0 0 (pt_indep hι _ θ f hθ h 0)
  have hold : ∀ (V' : Place k' F') (V : Place k F), Over ι V' V → ord V' s = ⨅ i, ord V (f i) := by
    intro V' V h
    rw [hs]
    exact (ord_combination_eq_iInf_ord hι h θ hθ f hf0).2
  have hnew : ∀ (V' : Place k' F') (φ : F →ₐ[k] k'), IsVal ι V' φ →
      (φ ∈ Z0 → ord V' s = 1) ∧ (φ ∉ Z0 → ord V' s = 0) := by
    intro V' φ hφ
    have hno : ∀ V : Place k F, ¬ Over ι V' V := ((hpts.2 V').1).2 ⟨φ, hφ⟩
    have hw1 : formOrder₂ V' (1 : F') = 0 := (hpts.2 V').2.2 hno
    refine ⟨fun hZφ => ord_eq_one_of_hyperplane_embedding hι f θ τ hf h0 hθτ hφ hw1 s hs hsne hZφ, fun hZφ => ?_⟩
    have := (ord_new hι hφ θ f).1 hZφ
    rwa [← hs] at this
  let up : (F →ₐ[k] k') → Place k' F' := fun φ => ((hpts.1 φ).exists).choose
  have hup : ∀ φ, IsVal ι (up φ) φ := fun φ => ((hpts.1 φ).exists).choose_spec
  set W := {V' : Place k' F' | (∀ V : Place k F, ¬ Over ι V' V) ∧ ∃ φ ∈ Z0, IsVal ι V' φ} with hWdef
  have hWimg : W = up '' Z0 := by
    ext V'
    constructor
    · rintro ⟨_, φ, hφZ, hφ⟩
      exact ⟨φ, hφZ, (hpts.1 φ).unique (hup φ) hφ⟩
    · rintro ⟨φ, hφZ, rfl⟩
      exact ⟨((hpts.2 (up φ)).1).2 ⟨φ, hup φ⟩, φ, hφZ, hup φ⟩
  have hinj : Set.InjOn up Z0 := by
    intro φ _ φ' _ h
    exact (hpts.2 (up φ)).2.1 φ φ' (hup φ) (by rw [h]; exact hup φ')
  have hWsupp : W ⊆ Function.support fun V' => ord V' s := by
    rintro V' ⟨_, φ, hφZ, hφ⟩
    simp only [Function.mem_support, (hnew V' φ hφ).1 hφZ]
    norm_num
  have hWfin : W.Finite := (ord_finite s).subset hWsupp
  have hZfin : Z0.Finite := Set.Finite.of_finite_image (by rw [← hWimg]; exact hWfin) hinj
  have hcard : Z0.ncard = W.ncard := by rw [hWimg, hinj.ncard_image]
  have hdeg : ∑ᶠ V' : Place k' F', ord V' s = 0 := by
    have := deg_principal_divisor_eq_zero₂ (k := k') (F := F') s
    rw [deg_eq_finsum] at this
    simpa only [principal_divisor_apply_eq_ord] using this
  have hsplit : ∑ᶠ V' : Place k' F', ord V' s = ∑ᶠ V : Place k F, ord (pt_up hι V) s +
      ∑ᶠ (V' : Place k' F') (_ : ∀ V : Place k F, ¬ Over ι V' V), ord V' s := by
    have := pt_sum hι (fun V' => ord V' s) (ord_finite s)
    simpa only using this
  have h1 : ∑ᶠ V : Place k F, ord (pt_up hι V) s = ∑ᶠ V : Place k F, ⨅ i, ord V (f i) :=
    finsum_congr fun V => hold _ V (pt_up_over hι V)
  have h2 : ∑ᶠ (V' : Place k' F') (_ : ∀ V : Place k F, ¬ Over ι V' V), ord V' s = (W.ncard : ℤ) := by
    classical
    have e : ∀ V' : Place k' F', (∑ᶠ (_ : ∀ V : Place k F, ¬ Over ι V' V), ord V' s) =
        if V' ∈ W then 1 else 0 := by
      intro V'
      rw [finsum_eq_if]
      by_cases hno : ∀ V : Place k F, ¬ Over ι V' V
      · obtain ⟨φ, hφ⟩ := ((hpts.2 V').1).1 hno
        by_cases hφZ : φ ∈ Z0
        · rw [if_pos hno, if_pos ⟨hno, φ, hφZ, hφ⟩, (hnew V' φ hφ).1 hφZ]
        · rw [if_pos hno, if_neg, (hnew V' φ hφ).2 hφZ]
          rintro ⟨_, φ', hφ'Z, hφ'⟩
          exact hφZ (((hpts.2 V').2.1 φ φ' hφ hφ') ▸ hφ'Z)
      · rw [if_neg hno, if_neg (fun h => hno h.1)]
    rw [finsum_congr e]
    have e2 : (∑ᶠ V' : Place k' F', if V' ∈ W then (1 : ℤ) else 0) = ∑ᶠ V' ∈ W, (1 : ℤ) := by
      rw [finsum_mem_def]
      exact finsum_congr fun V' => by simp [Set.indicator_apply]
    rw [e2, finsum_mem_eq_finite_toFinset_sum _ hWfin, Finset.sum_const, Set.ncard_eq_toFinset_card W hWfin]
    simp
  have hmain : (Z0.ncard : ℤ) = sysDeg k f := by
    unfold sysDeg
    rw [hsplit, h1, h2, ← hcard] at hdeg
    linarith
  have horb : ∀ φ ∈ Z0, ∀ φ' ∈ Z0, ∃ σ : k' ≃ₐ[k] k', (∀ i : Fin (r + 2), σ (θ i) = θ i) ∧
      (∀ j : Fin m, σ (τ j) = τ j) ∧ ∀ a : F, σ (φ a) = φ' a := by
    intro φ hφ φ' hφ'
    obtain ⟨σ, hσT, hσφ⟩ := exists_algEquiv_conj_embeddings trdeg_lt_aleph0₂ φ φ' (Sum.elim (fun j : Fin r => θ j.succ.succ) τ)
      (algebraicIndependent_fieldRange_of_hyperplane θ τ h0 hθτ f hf φ hφ) (algebraicIndependent_fieldRange_of_hyperplane θ τ h0 hθτ f hf φ' hφ')
    have hθ2 : ∀ j : Fin r, σ (θ j.succ.succ) = θ j.succ.succ := fun j => hσT (Sum.inl j)
    have hθ0 : σ (θ 0) = θ 0 := by rw [h0, map_one]
    have hθ1 : σ (θ 1) = θ 1 := by
      have e1 : ∑ i, σ (θ i) * φ' (f i) = 0 := by
        have := congrArg σ (show ∑ i, θ i * φ (f i) = 0 from hφ)
        rw [map_sum, map_zero] at this
        simpa only [map_mul, hσφ] using this
      have e2 : ∑ i, θ i * φ' (f i) = 0 := hφ'
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at e1 e2
      simp only [Fin.succ_zero_eq_one, hθ0, hθ2] at e1
      simp only [Fin.succ_zero_eq_one] at e2
      have hne : φ' (f 1) ≠ 0 := (map_ne_zero φ').2 (hf0 1)
      have : (σ (θ 1) - θ 1) * φ' (f 1) = 0 := by linear_combination e1 - e2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
    refine ⟨σ, fun i => ?_, fun j => hσT (Sum.inr j), hσφ⟩
    refine Fin.cases hθ0 (fun i => ?_) i
    refine Fin.cases ?_ (fun j => hθ2 j) i
    simpa only [Fin.succ_zero_eq_one] using hθ1
  have hspan : ∀ w : Fin (r + 2) → k', (∀ φ ∈ Z0, ∑ i, w i * φ (f i) = 0) →
      ∃ c : k', ∀ i, w i = c * θ i := by
    intro w hw
    refine coeffs_proportional_of_divisor_le hι f hf θ w s hs hsne (fun V' => ?_)
    by_cases hov : ∃ V : Place k F, Over ι V' V
    · obtain ⟨V, hV⟩ := hov
      rw [hold V' V hV]
      refine ord_sum_ge V' Finset.univ _ (fun i _ => ?_)
      by_cases hwi : w i = 0
      · left; simp [hwi]
      · right
        rw [ord_mul V' ((map_ne_zero _).2 hwi) ((map_ne_zero ι).2 (hf0 i)), ord_const,
          pt_ord hι hV, zero_add]
        exact ciInf_le (Set.finite_range _).bddBelow i
    · simp only [not_exists] at hov
      obtain ⟨φ, hφ⟩ := ((hpts.2 V').1).1 hov
      by_cases hφZ : φ ∈ Z0
      · rw [(hnew V' φ hφ).1 hφZ]
        exact (ord_new hι hφ w f).2 (hw φ hφZ)
      · rw [(hnew V' φ hφ).2 hφZ]
        by_cases hz : ∑ i, algebraMap k' F' (w i) * ι (f i) = 0
        · exact Or.inl hz
        · right
          refine (mem_iff_ord V' _).1 (sum_mem fun i _ => mul_mem (V'.2.1 _) ?_)
          exact mem_of_not_over hι hov (f i)
  exact ⟨hsne, hold, hnew, hZfin, hmain, horb, hspan⟩

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
