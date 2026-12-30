import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N]

theorem mem_of_nilpotent_add_smul_mem (ν : Module.End K N) (E Z : Submodule K N) (hE : ∀ g ∈ E, ν g ∈ E)
    (hn : ∀ g ∈ E, ∃ m : ℕ, (ν ^ m) g = 0) (hZ : ∀ g ∈ E, g ∈ Z → ν g ∈ Z) (c : K) (hc : c ≠ 0)
    (g : N) (hg : g ∈ E) (h : ν g + c • g ∈ Z) : g ∈ Z := by
  obtain ⟨m, hm⟩ := hn g hg
  induction m generalizing g with
  | zero => simp only [pow_zero, Module.End.one_apply] at hm; rw [hm]; exact Z.zero_mem
  | succ m ih =>
    have h1 : ν g ∈ Z := by
      refine ih (ν g) (hE g hg) ?_ (by rw [← Module.End.mul_apply, ← pow_succ]; exact hm)
      have := hZ _ (E.add_mem (hE g hg) (E.smul_mem c hg)) h
      rwa [map_add, map_smul] at this
    have h2 := Z.smul_mem c⁻¹ (Z.sub_mem h h1)
    rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul] at h2

theorem pp_mem_of_invariant (A : Module.End K N) (E : Submodule K N) (hE : ∀ g ∈ E, A g ∈ E) (n : ℕ) :
    ∀ g ∈ E, PP A n g ∈ E := by
  induction n with
  | zero => intro g hg; simpa [PP] using hg
  | succ n ih =>
    intro g hg
    simp only [PP, Module.End.mul_apply, LinearMap.sub_apply, Module.End.natCast_apply]
    exact E.sub_mem (hE _ (ih g hg)) (nsmul_mem (ih g hg) n)

theorem commute_self_PP (A : Module.End K N) (n : ℕ) : Commute A (PP A n) := by
  induction n with
  | zero => exact Commute.one_right A
  | succ n ih => exact ((Commute.refl A).sub_right (Nat.commute_cast A n)).mul_right ih

theorem sub_smul_mem_of_fallingFactorial_mem_of_nilpotent [CharZero K] (A : Module.End K N) (k : ℕ) (E Z : Submodule K N) (hE : ∀ g ∈ E, A g ∈ E)
    (hn : ∀ g ∈ E, ∃ m : ℕ, ((A - (k : K) • 1) ^ m) g = 0) (hZ : ∀ g ∈ E, g ∈ Z → A g ∈ Z) (n : ℕ) :
    (∀ g ∈ E, PP A n g ∈ Z → A g - (k : K) • g ∈ Z) ∧ (n ≤ k → ∀ g ∈ E, PP A n g ∈ Z → g ∈ Z) := by
  have hE' : ∀ g ∈ E, (A - (k : K) • 1 : Module.End K N) g ∈ E := fun g hg =>
    E.sub_mem (hE g hg) (E.smul_mem _ hg)
  have hZ' : ∀ g ∈ E, g ∈ Z → (A - (k : K) • 1 : Module.End K N) g ∈ Z := fun g hg hz =>
    Z.sub_mem (hZ g hg hz) (Z.smul_mem _ hz)
  induction n with
  | zero =>
    refine ⟨fun g hg h => hZ' g hg (by simpa [PP] using h), fun _ g _ h => by simpa [PP] using h⟩
  | succ n ih =>
    have key : n ≠ k → ∀ g ∈ E, PP A (n + 1) g ∈ Z → PP A n g ∈ Z := by
      intro hne g hg h
      refine mem_of_nilpotent_add_smul_mem _ E Z hE' hn hZ' ((k : K) - n) (sub_ne_zero.2 (by exact_mod_cast hne.symm)) _
        (pp_mem_of_invariant A E hE n g hg) ?_
      convert h using 1
      simp only [PP, Module.End.mul_apply, LinearMap.sub_apply, Module.End.natCast_apply, LinearMap.smul_apply,
        Module.End.one_apply, sub_smul, ← Nat.cast_smul_eq_nsmul K]
      abel
    refine ⟨fun g hg h => ?_, fun hle g hg h => ih.2 (by omega) g hg (key (by omega) g hg h)⟩
    by_cases hne : n = k
    · subst hne
      refine ih.2 le_rfl _ (hE' g hg) ?_
      convert h using 1
      have := congrArg (fun B : Module.End K N => B g) (commute_self_PP A n).eq
      simp only [Module.End.mul_apply] at this
      simp only [PP, Module.End.mul_apply, LinearMap.sub_apply, Module.End.natCast_apply, map_sub, map_smul,
        ← Nat.cast_smul_eq_nsmul K, this]
    · exact ih.1 g hg (key hne g hg h)

theorem locallyNilpotent_sub_of_lowers_filtration (A L : Module.End K N) (S : ℕ → Set N) (h0 : ∀ f ∈ S 0, f = 0) (hm : ∀ j : ℕ, S j ⊆ S (j + 1))
    (hsub : ∀ j : ℕ, ∀ f ∈ S j, ∀ g ∈ S j, f - g ∈ S j) (hA : ∀ j : ℕ, ∀ f ∈ S j, A f ∈ S j)
    (hL : ∀ j : ℕ, ∀ f ∈ S (j + 1), L f ∈ S j) (hc : ∀ j : ℕ, ∀ f ∈ S j, L (A f) = A (L f)) (j : ℕ) :
    ∀ f ∈ S j, (∃ m : ℕ, (A ^ m) f = 0) → ∃ m : ℕ, ((A - L) ^ m) f = 0 := by
  have hAp : ∀ (j m : ℕ), ∀ f ∈ S j, (A ^ m) f ∈ S j := by
    intro j m f hf
    induction m with
    | zero => simpa using hf
    | succ m ih => rw [pow_succ', Module.End.mul_apply]; exact hA j _ ih
  have hcp : ∀ (j m : ℕ), ∀ f ∈ S j, L ((A ^ m) f) = (A ^ m) (L f) := by
    intro j m f hf
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, hc j _ (hAp j m f hf), ih]
  induction j with
  | zero => intro f hf _; exact ⟨0, by simp [h0 f hf]⟩
  | succ j ih =>
    rintro f hf ⟨a, ha⟩
    have h1 : ∀ m : ℕ, ((A - L) ^ m) f ∈ S (j + 1) ∧ (A ^ m) f - ((A - L) ^ m) f ∈ S j ∧
        (A ^ a) (((A - L) ^ m) f) = 0 := by
      intro m
      induction m with
      | zero =>
        refine ⟨by simpa using hf, ?_, by simpa using ha⟩
        have := hsub j _ (hL j f hf) _ (hL j f hf)
        simpa using this
      | succ m ih' =>
        obtain ⟨i1, i2, i3⟩ := ih'
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LinearMap.sub_apply]
        refine ⟨hsub _ _ (hA _ _ i1) _ (hm j (hL j _ i1)), ?_, ?_⟩
        · have z : (0 : N) ∈ S j := by simpa using hsub j _ i2 _ i2
          have := hsub j _ (hA j _ i2) _ (hsub j _ z _ (hL j _ i1))
          convert this using 1
          rw [map_sub]; abel
        · rw [map_sub, ← hcp _ a _ i1, i3, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, i3]
          simp
    obtain ⟨-, i2, i3⟩ := h1 a
    have z : (0 : N) ∈ S j := by simpa using hsub j _ i2 _ i2
    have i4 : ((A - L) ^ a) f ∈ S j := by simpa [ha] using hsub j _ z _ i2
    obtain ⟨m, hm'⟩ := ih _ i4 ⟨a, i3⟩
    exact ⟨m + a, by rw [pow_add, Module.End.mul_apply, hm']⟩

end AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
