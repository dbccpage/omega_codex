import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarPartsDefs
namespace ArtinSoluble.Z.K
variable {I I' A A' : Type*} [AddCommGroup A] [AddCommGroup A'] {c c' : List I → A} {s : List I}

@[simp] theorem cob_nil : cob c [] = 0 := rfl
theorem cob_cons {x : I} : cob c (x :: s) = c s - cob (fun t => c (x :: t)) s := rfl

theorem map_cob {F : Type*} [FunLike F A A'] [AddMonoidHomClass F A A'] (f : F) (c : List I → A) (s : List I) :
    f (cob c s) = cob (fun t => f (c t)) s := by
  induction s generalizing c <;> simp [cob_cons, *]

theorem cob_apply {T : Type*} (c : List I → T → A) (s : List I) (z : T) : cob c s z = cob (fun t => c t z) s :=
  map_cob (Pi.evalAddMonoidHom (fun _ => A) z) c s

@[simp] theorem cob_zero : cob (fun _ => (0 : A)) s = 0 := by induction s <;> simp [cob_cons, *]

theorem cob_add : cob (fun t => c t + c' t) s = cob c s + cob c' s := by
  induction s generalizing c c' with
  | nil => simp
  | cons x s ih => simp only [cob_cons, ih]; abel

theorem cob_neg : cob (fun t => -c t) s = -cob c s := (map_cob (AddEquiv.neg A) c s).symm
theorem cob_sub : cob (fun t => c t - c' t) s = cob c s - cob c' s := by simp only [sub_eq_add_neg, cob_add, cob_neg]

theorem cob_smul {R : Type*} [DistribSMul R A] (a : R) : cob (fun t => a • c t) s = a • cob c s :=
  (map_cob (DistribSMul.toAddMonoidHom A a) c s).symm

theorem cob_mul {R : Type*} [Ring R] (a : R) {c : List I → R} : cob (fun t => a * c t) s = a * cob c s := cob_smul a

def cobHom : (List I → A) →+ List I → A := .mk' cob fun _ _ => funext fun _ => cob_add

@[simp] theorem cobHom_apply : cobHom c = cob c := rfl

theorem cob_sum {ι : Type*} (u : Finset ι) (c : ι → List I → A) : cob (fun t => ∑ i ∈ u, c i t) s = ∑ i ∈ u, cob (c i) s := by
  simpa only [cobHom_apply, Finset.sum_fn] using congrFun (map_sum cobHom c u) s

@[simp] theorem cob_cob : cob (cob c) s = 0 := by
  induction s generalizing c with
  | nil => rfl
  | cons x s ih => simp only [cob_cons, cob_sub, ih]; simp

theorem cob_map (f : I' → I) (c : List I → A) (s : List I') : cob c (s.map f) = cob (fun t => c (t.map f)) s := by
  induction s generalizing c <;> simp [cob_cons, *]

theorem cob_comm (c : List I → List I' → A) (s : List I) (t : List I') :
    cob (fun s => cob (c s) t) s = cob (fun t => cob (fun s => c s t) s) t := by
  induction s generalizing c <;> simp [cob_cons, cob_sub, *]

theorem cob_mem {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {S : σ}
    (h : ∀ t, t ⊆ s → t.length + 1 = s.length → c t ∈ S) : cob c s ∈ S := by
  induction s generalizing c with
  | nil => exact zero_mem _
  | cons x s ih => exact sub_mem (h _ (by simp) rfl) (ih fun t ht e => h _ (List.cons_subset_cons _ ht) (by simpa))

theorem cob_congr (h : ∀ t, t ⊆ s → t.length + 1 = s.length → c t = c' t) : cob c s = cob c' s := by
  rw [← sub_eq_zero, ← cob_sub]
  exact cob_mem (S := (⊥ : AddSubgroup A)) fun t ht e => sub_eq_zero.2 (h t ht e)

theorem cob_ofFn {d : ℕ} (c : List I → A) (v : Fin (d + 1) → I) :
    cob c (.ofFn v) = ∑ i : Fin (d + 1), (-1 : ℤ) ^ i.1 • c (.ofFn fun j => v (i.succAbove j)) := by
  induction d generalizing c with
  | zero => simp [cob_cons]
  | succ d ih =>
    rw [List.ofFn_succ, cob_cons, ih, Fin.sum_univ_succ (n := d + 1)]
    simp [pow_succ, sub_eq_add_neg]

theorem exists_ofFn {d : ℕ} (h : s.length = d) : ∃ v : Fin d → I, s = .ofFn v := by subst h; exact ⟨s.get, by simp⟩

def prism (f g : I' → I) (c : List I → A) : List I' → A
  | [] => 0
  | x :: s => c (f x :: g x :: s.map g) - prism f g (fun t => c (f x :: t)) s

theorem map_prism {F : Type*} [FunLike F A A'] [AddMonoidHomClass F A A'] (e : F) (f g : I' → I) (c : List I → A) (s : List I') :
    e (prism f g c s) = prism f g (fun t => e (c t)) s := by
  induction s generalizing c <;> simp [prism, *]

theorem prism_sub (f g : I' → I) (s : List I') : prism f g (fun t => c t - c' t) s = prism f g c s - prism f g c' s := by
  induction s generalizing c c' with
  | nil => simp [prism]
  | cons x s ih => simp only [prism, ih]; abel

theorem cob_prism (f g : I' → I) (c : List I → A) (s : List I') :
    cob (prism f g c) s = c (s.map g) - c (s.map f) - prism f g (cob c) s := by
  induction s generalizing c with
  | nil => simp [prism]
  | cons x s ih => simp only [prism, cob_cons, cob_sub, prism_sub, ih, List.map_cons, cob_map]; abel

theorem prism_mem {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {S : σ} {f g : I' → I} {s : List I'}
    (h : ∀ t : List I, (∀ i ∈ t, ∃ x ∈ s, i = f x ∨ i = g x) → t.length = s.length + 1 → c t ∈ S) : prism f g c s ∈ S := by
  induction s generalizing c with
  | nil => exact zero_mem _
  | cons x s ih => exact sub_mem (h _ (by simp; grind) (by simp)) (ih fun t ht e => h _ (by simp; grind) (by simpa))

section meet
variable {T : Type*} {U : I → Set T}
@[simp] theorem meet_nil : meet U [] = .univ := by simp [meet]
@[simp] theorem meet_cons {x : I} : meet U (x :: s) = U x ∩ meet U s := by ext; simp [meet]
theorem meet_anti {t : List I} (h : t ⊆ s) : meet U s ⊆ meet U t := fun _ hz i hi => hz i (h hi)
theorem meet_map (f : I' → I) (s : List I') : meet U (s.map f) = meet (fun i => U (f i)) s := by simp [meet]
end meet

theorem exactAt_of_cone {S N : List I → Set A} (x : I) (hS : ∀ s, S (x :: s) ⊆ S s) (hN : ∀ s, N (x :: s) ⊆ N s) (r : ℕ) :
    ExactAt S N r := fun c h1 h2 =>
  ⟨fun s => c (x :: s), fun s e => hS _ (h1 _ e), fun s e => hN _ (h2 (x :: s) (by simpa))⟩

theorem exactAt_of_double {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {S N : List I → List I' → σ} (r : ℕ)
    (hS : ∀ ⦃s s' t t'⦄, s ⊆ s' → t ⊆ t' → ∀ a ∈ S s t, a ∈ S s' t')
    (hN : ∀ ⦃s s' t t'⦄, s ⊆ s' → t ⊆ t' → ∀ a ∈ N s t, a ∈ N s' t')
    (row : ∀ s j, s.length + j = r → ExactAt (fun t => (S s t : Set A)) (fun t => N s t) j)
    (col : ∀ t i, t ≠ [] → i + t.length = r + 1 → ExactAt (fun s => (S s t : Set A)) (fun s => N s t) i) :
    ExactAt (fun s => (S s [] : Set A)) (fun s => N s []) r := by
  have key : ∀ i j, i + j = r → ∀ c : List I → List I' → A, (∀ s t, s.length = i → t.length = j → c s t ∈ S s t) →
      (∀ s t, s.length = i + 1 → t.length = j + 1 → cob (fun s => cob (c s) t) s ∈ N s t) →
      ∃ a b : List I → List I' → A, (∀ s t, s.length + 1 = i → t.length = j → a s t ∈ S s t) ∧
        (∀ s t, s.length = i → t.length + 1 = j → b s t ∈ S s t) ∧
        ∀ s t, s.length = i → t.length = j → c s t - cob (fun s => a s t) s - cob (b s) t ∈ N s t := by
    intro i
    induction i using Nat.strong_induction_on with | _ i ih => ?_
    intro j hj c h1 h2
    choose! e e1 e2 using fun (t : List I') (ht : t.length = j + 1) =>
      col t i (by rintro rfl; simp at ht) (by omega) (fun s => cob (c s) t)
        (fun s hs => cob_mem fun u hu l => hS (List.Subset.refl _) hu _ (h1 _ _ hs (by omega))) fun s hs => h2 s t hs ht
    obtain ⟨a, a1, a2⟩ : ∃ a : List I → List I' → A, (∀ s t, s.length + 1 = i → t.length = j → a s t ∈ S s t) ∧
        ∀ s t, s.length = i → t.length = j + 1 → cob (e t) s - cob (fun s => cob (a s) t) s ∈ N s t := by
      rcases i with _ | i
      · exact ⟨0, by simp, fun s t hs _ => by simp [List.length_eq_zero_iff.1 hs]⟩
      obtain ⟨a, b, -, b1, b2⟩ := ih i (by omega) (j + 1) (by omega) (fun s t => e t s)
        (fun s t hs ht => e1 t ht s (by omega)) fun s t hs ht => by
          have : cob (fun t => cob (c s) t - cob (e t) s) t ∈ N s t :=
            cob_mem fun u hu l => hN (List.Subset.refl _) hu _ (e2 u (by omega) s hs)
          rw [cob_comm]; simpa [cob_sub] using this
      refine ⟨b, fun s t hs ht => b1 s t (by omega) (by omega), fun s t hs ht => ?_⟩
      have : cob (fun s => e t s - cob (fun s => a s t) s - cob (b s) t) s ∈ N s t :=
        cob_mem fun u hu l => hN hu (List.Subset.refl _) _ (b2 u t (by omega) ht)
      simpa [cob_sub] using this
    choose! b b1 b2 using fun (s : List I) (hs : s.length = i) => row s j (by omega) (fun t => c s t - cob (fun s => a s t) s)
      (fun t ht => sub_mem (h1 s t hs ht) (cob_mem fun u hu l => hS hu (List.Subset.refl _) _ (a1 u t (by omega) ht)))
      fun t ht => by
        have := add_mem (e2 t ht s hs) (a2 s t hs ht)
        rw [sub_add_sub_cancel, cob_comm] at this; rwa [cob_sub]
    exact ⟨a, b, a1, fun s t hs => b1 s hs t, fun s t hs => b2 s hs t⟩
  intro c h1 h2
  obtain ⟨a, b, a1, -, h⟩ := key r 0 rfl (fun s _ => c s)
    (fun s t hs _ => hS (List.Subset.refl _) (List.nil_subset _) _ (h1 s hs)) fun s t hs _ => by
      rw [cob_comm]; exact cob_mem fun _ _ _ => hN (List.Subset.refl _) (List.nil_subset _) _ (h2 s hs)
  exact ⟨fun s => a s [], fun s hs => a1 s [] hs rfl, fun s hs => by simpa using h s [] hs rfl⟩

end ArtinSoluble.Z.K
