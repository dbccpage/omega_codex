import Mathlib
namespace ArtinSoluble.Density.Additive
open Polynomial

variable {κ : Type} [Field κ] (q : ℕ) [hq : ExpChar κ q]

theorem exponent [Infinite κ] (n : ℕ) (h : ∀ x : κ, (x + 1) ^ n = x ^ n + 1) :
    n ∈ Submonoid.powers q := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  have h0 : n ≠ 0 := by rintro rfl; simpa using h 0
  by_cases h1 : n = 1
  · exact h1 ▸ one_mem _
  have e : ((X + 1) ^ n : κ[X]) = X ^ n + 1 := Polynomial.funext fun x => by simpa using h x
  have hn : (n : κ) = 0 := by
    simpa [coeff_X_add_one_pow, coeff_one, Ne.symm h1] using congr(coeff $e 1)
  cases hq with
  | zero => exact (h0 (by exact_mod_cast hn)).elim
  | prime hp =>
    have := Fact.mk hp
    obtain ⟨m, rfl⟩ := (CharP.cast_eq_zero_iff κ q n).1 hn
    refine mul_mem (Submonoid.mem_powers q) (ih m ?_ fun x => (frobenius κ q).injective ?_)
    · exact lt_mul_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)) hp.one_lt
    · rw [map_add, map_one, frobenius_def, frobenius_def, ← pow_mul', ← pow_mul', h]

theorem support_subset [Infinite κ] (f : κ[X]) (h : ∀ x y, f.eval (x + y) = f.eval x + f.eval y)
    {n : ℕ} (hn : n ∈ f.support) : n ∈ Submonoid.powers q := by
  refine exponent (κ := κ) q n fun x => mul_left_cancel₀ (mem_support_iff.1 hn) ?_
  have e : f.comp (C (x + 1) * X) = f.comp (C x * X) + f :=
    Polynomial.funext fun t => by simp [add_mul, h]
  have := congr(coeff $e n)
  rw [coeff_add, comp_C_mul_X_coeff, comp_C_mul_X_coeff] at this
  linear_combination this

variable {σ : Type}

variable (κ σ) in
def affine : Submodule κ ((σ → κ) → κ) where
  carrier := {f | ∃ (l : (σ → κ) →ₗ[κ] κ) (c : κ), f = fun x => l x + c}
  zero_mem' := ⟨0, 0, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨l, c, rfl⟩ ⟨l', c', rfl⟩
    exact ⟨l + l', c + c', by ext; simp; ring⟩
  smul_mem' := by
    rintro a _ ⟨l, c, rfl⟩
    exact ⟨a • l, a * c, by ext; simp; ring⟩

theorem one_le_affine : 1 ≤ affine κ σ := Submodule.one_le.2 ⟨0, 1, by ext; simp⟩

theorem pow_mono {n m : ℕ} (h : n ≤ m) : affine κ σ ^ n ≤ affine κ σ ^ m :=
  pow_le_pow_right' (a := affine κ σ) one_le_affine h

theorem const_mem (n : ℕ) (c : κ) : (fun _ => c) ∈ affine κ σ ^ n :=
  pow_mono n.zero_le (by rw [pow_zero]; exact Submodule.algebraMap_mem c)

theorem diff_mem (u : σ → κ) (n : ℕ) {f} (hf : f ∈ affine κ σ ^ (n + 1)) :
    (fun x => f (x + u) - f x) ∈ affine κ σ ^ n := by
  induction n generalizing f with
  | zero =>
    rw [zero_add, pow_one] at hf
    obtain ⟨l, c, rfl⟩ := hf
    convert const_mem (σ := σ) 0 (l u) using 2
    simp
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ fun f g hf hg => ?_
    · rintro g hg _ ⟨l, c, rfl⟩
      have := Submodule.mul_mem_mul (ih hg) (show _ ∈ affine κ σ from ⟨l, l u + c, rfl⟩)
      rw [← pow_succ] at this
      convert add_mem this (Submodule.smul_mem _ (l u) hg) using 1
      ext x; simp; ring
    · convert add_mem hf hg using 1
      ext x; simp; ring

theorem on_line (u : σ → κ) {n : ℕ} {f} (hf : f ∈ affine κ σ ^ n) :
    ∃ P : κ[X], ∀ t, P.eval t = f (t • u) := by
  refine Submodule.pow_induction_on_left (affine κ σ)
    (C := fun f => ∃ P : κ[X], ∀ t, P.eval t = f (t • u)) (fun r => ⟨C r, by simp⟩) ?_ ?_ hf
  · rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩; exact ⟨P + Q, by simp [hP, hQ]⟩
  · rintro _ ⟨l, c, rfl⟩ g ⟨P, hP⟩
    exact ⟨(C (l u) * X + C c) * P, fun t => by simp [hP, mul_comm t]⟩

theorem eval_mem (P : MvPolynomial σ κ) (c : σ → κ) :
    ∃ n, (fun x => P.eval (x + c)) ∈ affine κ σ ^ n := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simpa only [MvPolynomial.eval_C] using const_mem 0 a⟩
  | add P Q hP hQ =>
    obtain ⟨n, hn⟩ := hP
    obtain ⟨m, hm⟩ := hQ
    simp only [map_add]
    exact ⟨max n m, add_mem (pow_mono (le_max_left n m) hn)
      (pow_mono (le_max_right n m) hm)⟩
  | mul_X P s hP =>
    obtain ⟨n, hn⟩ := hP
    refine ⟨n + 1, ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, pow_succ]
    exact Submodule.mul_mem_mul hn (show _ ∈ affine κ σ from ⟨LinearMap.proj s, c s, rfl⟩)

variable {G : Type} [Finite σ]

theorem eq_zero_of_mem [Group G] [Infinite κ] (a : G → σ → κ) (ha : ∀ x y, a (x * y) = a x + a y)
    (hi : LinearIndependent κ fun (i : Σ _ : Submonoid.powers q, σ) γ => a γ i.2 ^ i.1.1)
    (n : ℕ) {f} (hf : f ∈ affine κ σ ^ n) (h0 : ∀ γ, f (a γ) = 0) (x) : f x = 0 := by
  classical
  have := Fintype.ofFinite σ
  induction n generalizing f x with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hf
    obtain ⟨c, rfl⟩ := hf
    exact h0 1
  | succ n ih =>
    have h1 (γ u) : f (u + a γ) - f u = 0 := ih (diff_mem (a γ) n hf) (fun δ => by simp [← ha, h0]) u
    have h2 (x u) : f (x + u) = f x + f u := by
      have := ih (sub_mem (diff_mem u n hf) (const_mem n (f u)))
        (fun δ => by simp [h0, add_comm (a δ), h1]) x
      simp only [Pi.sub_apply] at this
      linear_combination this
    have hm : f ∈ Submodule.span κ (Set.range
        fun (i : Σ _ : Submonoid.powers q, σ) (x : σ → κ) => x i.2 ^ i.1.1) := by
      choose P hP using fun s => on_line (Pi.single s 1) hf
      have : f = ∑ s, ∑ e ∈ (P s).support, (P s).coeff e • fun x : σ → κ => x s ^ e := by
        ext x
        have := map_sum (AddMonoidHom.mk' f h2) (fun s => x s • Pi.single s 1) Finset.univ
        rw [← pi_eq_sum_univ'] at this
        simpa [← hP, eval_eq_sum, Polynomial.sum] using this
      rw [this]
      exact sum_mem fun s _ => sum_mem fun e he => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨⟨e, support_subset q (P s) (fun x y => by simp only [hP, add_smul, h2]) he⟩, s⟩, rfl⟩)
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hm
    obtain rfl : c = 0 := linearIndependent_iff.1 hi c (funext fun γ => by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using h0 γ)
    simp

theorem linearIndependent_map (F : κ →+* κ) {a : σ → G → κ} (hi : LinearIndependent κ a) :
    LinearIndependent κ fun s γ => F (a s γ) := by
  classical
  have := Fintype.ofFinite σ
  rw [← span_flip_eq_top_iff_linearIndependent] at hi
  refine Fintype.linearIndependent_iff.2 fun c hc s => ?_
  have key : ∀ x ∈ Submodule.span κ (Set.range (flip a)), ∑ s, c s * F (x s) = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, rfl⟩ := hx; simpa [flip] using congr($hc γ)
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, Finset.sum_add_distrib, hx, hy]
    | smul r x _ hx => simp [mul_left_comm (c _), ← Finset.mul_sum, hx]
  simpa [Pi.single_apply] using key (Pi.single s 1) (hi ▸ trivial)

theorem exists_eval_ne_zero [Group G] (a : σ → G → κ) (ha : ∀ s x y, a s (x * y) = a s x + a s y)
    (hi : LinearIndependent κ a)
    (hf : ringChar κ ≠ 0 → ∃ (θ : G → G) (ζ : σ → κ), (∀ s γ, a s (θ γ) = ζ s * a s γ) ∧
      ∀ s t (n : ℕ), 1 ≤ n → ζ s ^ ringChar κ ^ n ≠ ζ t)
    (c : σ → κ) {P : MvPolynomial σ κ} (hP : P ≠ 0) : ∃ γ, P.eval (fun s => a s γ + c s) ≠ 0 := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨s₀⟩⟩
  · obtain ⟨r, rfl⟩ := MvPolynomial.C_surjective σ P
    exact ⟨1, by simpa using hP⟩
  obtain ⟨q, hq⟩ := ExpChar.exists κ
  obtain ⟨hinf, θ, ζ, hθ, hζ⟩ : Infinite κ ∧ ∃ (θ : G → G) (ζ : σ → κ),
      (∀ s γ, a s (θ γ) = ζ s * a s γ) ∧
      ∀ s t (e e' : Submonoid.powers q), ζ s ^ e.1 = ζ t ^ e'.1 → e = e' := by
    cases hq with
    | zero =>
      refine ⟨inferInstance, id, 1, by simp, ?_⟩
      rintro s t ⟨_, n, rfl⟩ ⟨_, m, rfl⟩ -; simp
    | prime hp =>
      have := Fact.mk hp
      rw [ringChar.eq κ q] at hf
      obtain ⟨θ, ζ, hθ, hζ⟩ := hf hp.ne_zero
      have k (s t n m) (h : ζ s ^ q ^ n = ζ t ^ q ^ m) : n ≤ m := by
        by_contra! hlt
        refine hζ s t (n - m) (by omega) ((iterateFrobenius κ q m).injective ?_)
        rwa [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
      have k' (s t n m) (h : ζ s ^ q ^ n = ζ t ^ q ^ m) := (k s t n m h).antisymm (k t s m n h.symm)
      refine ⟨.of_injective (fun n => ζ s₀ ^ q ^ n) (k' s₀ s₀), θ, ζ, hθ, ?_⟩
      rintro s t ⟨_, n, rfl⟩ ⟨_, m, rfl⟩ h
      obtain rfl := k' s t n m h; rfl
  let b (e : Submonoid.powers q) (s : σ) (γ : G) := a s γ ^ e.1
  have hb : LinearIndependent κ fun i : Σ _ : Submonoid.powers q, σ => b i.1 i.2 := by
    refine linearIndependent_iUnion_finite (f := b) ?_ fun e t _ het => ?_
    · rintro ⟨_, n, rfl⟩; exact linearIndependent_map (iterateFrobenius κ q n) hi
    let T : Module.End κ (G → κ) := LinearMap.funLeft κ κ θ
    have hT (e) (Z : Set κ) (hZ : ∀ s, ζ s ^ e.1 ∈ Z) :
        Submodule.span κ (Set.range (b e)) ≤ ⨆ x ∈ Z, T.eigenspace x := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      refine le_biSup T.eigenspace (hZ s) (Module.End.mem_eigenspace_iff.2 ?_)
      ext γ; simp [T, b, hθ, mul_pow]
    refine (T.eigenspaces_iSupIndep.disjoint_biSup_biSup
      (disjoint_compl_right (a := Set.range fun s => ζ s ^ e.1))).mono (hT e _ fun s => by exact ⟨s, rfl⟩)
      (iSup₂_le fun e' he' => hT e' _ ?_)
    rintro s ⟨s', h⟩
    exact het (hζ _ _ _ _ h ▸ he')
  by_contra! hc
  obtain ⟨n, hn⟩ := eval_mem P c
  refine hP (MvPolynomial.funext fun x => ?_)
  simpa using eq_zero_of_mem q (flip a) (fun x y => funext fun s => ha s x y) hb n hn hc (x - c)

end ArtinSoluble.Density.Additive
