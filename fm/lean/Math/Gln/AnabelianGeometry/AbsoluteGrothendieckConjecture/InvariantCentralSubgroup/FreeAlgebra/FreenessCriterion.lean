import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.FreeAlgebra.Prefixes

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime]

abbrev firstLetter : T l (Fin 2) := FreeAlgebra.ι (ZMod l) 0

abbrev secondLetter : T l (Fin 2) := FreeAlgebra.ι (ZMod l) 1

def lengthLTSubmodule : ℕ → Submodule (ZMod l) (T l (Fin 2))
  | 0 => ⊥
  | n + 1 => Submodule.span (ZMod l) {1} ⊔ ((lengthLTSubmodule n).map (LinearMap.mulLeft (ZMod l) (firstLetter l)) ⊔
      (lengthLTSubmodule n).map (LinearMap.mulLeft (ZMod l) (secondLetter l)))

theorem lengthLTSubmodule_le_succ (n : ℕ) : lengthLTSubmodule l n ≤ lengthLTSubmodule l (n + 1) := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    exact sup_le_sup_left (sup_le_sup (Submodule.map_mono ih) (Submodule.map_mono ih)) _

theorem word_mem_lengthLTSubmodule (w : List (Fin 2)) : word l (FreeMonoid.ofList w) ∈ lengthLTSubmodule l (w.length + 1) := by
  induction w with
  | nil =>
    refine Submodule.mem_sup_left (Submodule.subset_span ?_)
    exact freeAlgebra_word_one l
  | cons a w ih =>
    have h : word l (FreeMonoid.ofList (a :: w)) =
        FreeAlgebra.ι (ZMod l) a * word l (FreeMonoid.ofList w) := by
      rw [FreeMonoid.ofList_cons, freeAlgebra_word_mul]; simp [word]
    rw [h]
    refine Submodule.mem_sup_right ?_
    fin_cases a
    · exact Submodule.mem_sup_left ⟨_, ih, rfl⟩
    · exact Submodule.mem_sup_right ⟨_, ih, rfl⟩

theorem exists_mem_lengthLTSubmodule (f : T l (Fin 2)) : ∃ n : ℕ, f ∈ lengthLTSubmodule l n := by
  have hm : Monotone (lengthLTSubmodule l) := monotone_nat_of_le_succ (lengthLTSubmodule_le_succ l)
  have hf : f ∈ Submodule.span (ZMod l)
      (Set.range (FreeAlgebra.basisFreeMonoid (ZMod l) (Fin 2))) := by
    rw [Module.Basis.span_eq]; trivial
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    rw [basisFreeMonoid_eq_word]
    exact ⟨_, word_mem_lengthLTSubmodule l w.toList⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, ha⟩ := ha
    obtain ⟨n, hb⟩ := hb
    exact ⟨max m n, Submodule.add_mem _ (hm (le_max_left _ _) ha) (hm (le_max_right _ _) hb)⟩
  | smul c a _ ha =>
    obtain ⟨m, ha⟩ := ha
    exact ⟨m, Submodule.smul_mem _ _ ha⟩

theorem isFreePair_of_independent_left_mul {A : Type} [Ring A] [Algebra (ZMod l) A] (u v : A) (ε : A →ₐ[ZMod l] ZMod l)
    (hu : ε u = 0) (hv : ε v = 0) (h : ∀ s t : A, u * s + v * t = 0 → s = 0 ∧ t = 0) :
    IsFreePair l u v := by
  unfold IsFreePair
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, hn⟩ := exists_mem_lengthLTSubmodule l f
  induction n generalizing f with
  | zero => exact hn
  | succ n ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hn
    obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    simp only [LinearMap.mulLeft_apply, map_add, map_mul, map_smul, map_one,
      FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    have hc : c = 0 := by simpa [hu, hv] using congrArg ε hf
    subst hc
    rw [zero_smul, zero_add] at hf
    obtain ⟨h1, h2⟩ := h _ _ hf
    rw [ih s h1 hs, ih t h2 ht]
    simp

theorem letters_mul_add_eq_zero (s t : T l (Fin 2)) (h : firstLetter l * s + secondLetter l * t = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨D, h1, h2⟩ := prefixCutAlongLinearForm_holds l (Fin 2) (fun _ => 1) (fun _ => le_rfl) 1
    (FreeAlgebra.lift (ZMod l) (![0, 1] : Fin 2 → ZMod l)).toLinearMap
  have hx : ∀ a : Fin 2, FreeAlgebra.ι (ZMod l) a ∈ HomogeneousSubmodule₂ l (fun _ : Fin 2 => 1) 1 := fun a =>
    Submodule.subset_span ⟨FreeMonoid.of a, by simp [deg], by simp [word]⟩
  have h3 := congrArg D h
  rw [map_add, (h2 0 _ (hx 0)).2, (h2 0 _ (hx 1)).2, h1 _ (hx 0), h1 _ (hx 1)] at h3
  have ht : t = 0 := by simpa using h3
  subst ht
  rw [mul_zero, add_zero] at h
  exact ⟨(mul_eq_zero.mp h).resolve_left (FreeAlgebra.ι_ne_zero _), rfl⟩

theorem isFreePair_lift {A : Type} [Ring A] [Algebra (ZMod l) A] {u v : A} (h : IsFreePair l u v)
    {a b : T l (Fin 2)} (hab : IsFreePair l a b) :
    IsFreePair l (FreeAlgebra.lift (ZMod l) (![u, v] : Fin 2 → A) a)
      (FreeAlgebra.lift (ZMod l) (![u, v] : Fin 2 → A) b) := by
  have he : FreeAlgebra.lift (ZMod l) (![FreeAlgebra.lift (ZMod l) (![u, v] : Fin 2 → A) a,
      FreeAlgebra.lift (ZMod l) (![u, v] : Fin 2 → A) b] : Fin 2 → A) =
      (FreeAlgebra.lift (ZMod l) (![u, v] : Fin 2 → A)).comp
        (FreeAlgebra.lift (ZMod l) (![a, b] : Fin 2 → T l (Fin 2))) := by
    ext i
    fin_cases i <;> simp
  unfold IsFreePair
  rw [he]
  exact h.comp hab

theorem isFreePair_swap {A : Type} [Ring A] [Algebra (ZMod l) A] {u v : A} (h : IsFreePair l u v) :
    IsFreePair l v u := by
  have h0 : IsFreePair l (secondLetter l) (firstLetter l) := by
    refine isFreePair_of_independent_left_mul l _ _ FreeAlgebra.algebraMapInv (by simp [FreeAlgebra.algebraMapInv])
      (by simp [FreeAlgebra.algebraMapInv]) fun s t hst => ?_
    exact (letters_mul_add_eq_zero l t s (by rw [add_comm]; exact hst)).symm
  simpa using isFreePair_lift l h h0

theorem isFreePair_self_mul {A : Type} [Ring A] [Algebra (ZMod l) A] {u v : A} (h : IsFreePair l u v) :
    IsFreePair l u (u * v) := by
  have h0 : IsFreePair l (firstLetter l) (secondLetter l * firstLetter l) := by
    refine isFreePair_of_independent_left_mul l _ _ FreeAlgebra.algebraMapInv (by simp [FreeAlgebra.algebraMapInv])
      (by simp [FreeAlgebra.algebraMapInv]) fun s t hst => ?_
    obtain ⟨h1, h2⟩ := letters_mul_add_eq_zero l s (firstLetter l * t) (by rw [← mul_assoc]; exact hst)
    exact ⟨h1, (mul_eq_zero.mp h2).resolve_left (FreeAlgebra.ι_ne_zero _)⟩
  have hs : ∀ f : T l (Fin 2),
      FreeAlgebra.lift (ZMod l) (![firstLetter l, firstLetter l * secondLetter l] : Fin 2 → T l (Fin 2)) f =
      star (FreeAlgebra.lift (ZMod l) (![firstLetter l, secondLetter l * firstLetter l] : Fin 2 → T l (Fin 2))
        (star f)) := by
    intro f
    induction f using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 i => fin_cases i <;> simp
    | mul a b ha hb => rw [map_mul, star_mul, map_mul, star_mul, ha, hb]
    | add a b ha hb => rw [map_add, star_add, map_add, star_add, ha, hb]
  have h1 : IsFreePair l (firstLetter l) (firstLetter l * secondLetter l) := by
    intro f g hfg
    rw [hs, hs] at hfg
    exact star_injective (h0 (star_injective hfg))
  simpa using isFreePair_lift l h h1

theorem isFreePair_mul_ne_mul {A : Type} [Ring A] [Algebra (ZMod l) A] {u v : A} (h : IsFreePair l u v) :
    u * v ≠ v * u := by
  intro huv
  have h1 : firstLetter l * secondLetter l = secondLetter l * firstLetter l := h (by simpa using huv)
  have h2 := letters_mul_add_eq_zero l (secondLetter l) (-firstLetter l) (by rw [h1]; simp)
  exact FreeAlgebra.ι_ne_zero _ h2.1

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
