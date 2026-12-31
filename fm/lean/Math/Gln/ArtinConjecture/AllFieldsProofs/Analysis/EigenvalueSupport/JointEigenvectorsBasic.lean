import Mathlib
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport.Joint

theorem exists_eig {K V ι : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : ι → Module.End K V) (comm : ∀ a b, Commute (T a) (T b)) (W : Submodule K V) (hW : W ≠ ⊥)
    (inv : ∀ a, ∀ v ∈ W, T a v ∈ W) (s : Finset ι) :
    ∃ W' : Submodule K V, W' ≤ W ∧ W' ≠ ⊥ ∧ (∀ a, ∀ v ∈ W', T a v ∈ W') ∧
      ∀ a ∈ s, ∃ μ : K, ∀ v ∈ W', T a v = μ • v := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨W, le_rfl, hW, inv, by simp⟩
  | insert b s _ ih =>
    obtain ⟨U, hUW, hU, hinv, hs⟩ := ih
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T b).restrict (hinv b) : Module.End K U)
    obtain ⟨⟨v, hv⟩, hev⟩ := hμ.exists_hasEigenvector
    refine ⟨U ⊓ LinearMap.ker (T b - μ • (1 : Module.End K V)), inf_le_left.trans hUW, ?_, ?_, ?_⟩
    · refine (Submodule.ne_bot_iff _).mpr ⟨v, ⟨hv, ?_⟩, ?_⟩
      · have h := congrArg Subtype.val hev.apply_eq_smul
        simpa [sub_eq_zero] using h
      · intro h0
        exact hev.2 (Subtype.ext h0)
    · rintro a w ⟨hw, hk⟩
      refine ⟨hinv a w hw, ?_⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, sub_eq_zero] at hk ⊢
      have h := LinearMap.congr_fun (comm b a).eq w
      simp only [Module.End.mul_apply] at h
      rw [h, hk, map_smul]
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨μ, fun w hw => by simpa [sub_eq_zero] using hw.2⟩
      · obtain ⟨ν, hν⟩ := hs a ha
        exact ⟨ν, fun w hw => hν w hw.1⟩

theorem exists_int {K ι : Type} [Field K] [CharZero K] [Fintype ι] (S : Finset (ι → K))
    (hS : ∀ μ ∈ S, μ ≠ 0) : ∃ c : ι → ℤ, ∀ μ ∈ S, ∑ a, (c a : K) * μ a ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  have hP : (∏ μ ∈ S, ∑ a, MvPolynomial.C (μ a) * MvPolynomial.X a : MvPolynomial ι K) = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℤ → K))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective) (fun x hx => ?_)
    choose c hcx using fun a => hx a (Set.mem_univ a)
    obtain ⟨μ, hμ, h⟩ := hc c
    rw [map_zero, map_prod]
    refine Finset.prod_eq_zero hμ ?_
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => by rw [hcx a, mul_comm]
  obtain ⟨μ, hμ, h⟩ := Finset.prod_eq_zero_iff.mp hP
  refine hS μ hμ (funext fun a => ?_)
  have h' := congrArg (MvPolynomial.eval (Pi.single a (1 : K))) h
  simpa [Pi.single_apply] using h'

end ArtinAllFieldsProofs.InducedTowerSupport.Joint
