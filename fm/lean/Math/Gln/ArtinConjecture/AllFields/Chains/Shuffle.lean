import Gln.ArtinConjecture.AllFields.Chains.Defs
namespace ArtinAllFields.Ch.Shuffle
open ArtinSoluble.Z.K
variable {I J L M N : Type} [AddCommGroup M] [AddCommGroup N] {c c' : List (I × J) → M} {s : List I} {t : List J} {x : I} {y : J}

def e0 : List I → ℤ | [] => 1 | _ :: _ => 0
def e1 : List I → ℤ | [] => 0 | _ :: s => e0 s

@[simp] theorem e0_nil : e0 ([] : List I) = 1 := rfl
@[simp] theorem e0_cons : e0 (x :: s) = 0 := rfl
@[simp] theorem e1_nil : e1 ([] : List I) = 0 := rfl
@[simp] theorem e1_cons : e1 (x :: s) = e0 s := rfl
@[simp] theorem e1_map (f : I → J) : e1 (s.map f) = e1 s := by rcases s with _ | ⟨_, _ | _⟩ <;> rfl

theorem cob_e0 (a : M) : cob (fun s => e0 s • a) s = e1 s • a := by cases s <;> simp [cob_cons]
theorem cob_e1 (a : M) : cob (fun s => e1 s • a) s = 0 := by cases s <;> simp [cob_cons, cob_e0]

theorem cob_sign (c : List I → M) : cob (fun s => (-1 : ℤ) ^ s.length • c s) s = (-(-1 : ℤ) ^ s.length) • cob c s := by
  rw [← cob_smul]
  exact cob_congr fun t _ e => by simp [← e, pow_succ]

@[simp] theorem eilenbergZilber_nil_left₃ : ez c [] t = 0 := by rw [ez]
@[simp] theorem eilenbergZilber_nil_right₃ : ez c s [] = 0 := by cases s <;> rw [ez]

theorem eilenbergZilber_cons_cons₂ : ez c (x :: s) (y :: t) = e0 s • e0 t • c [(x, y)] + ez (fun r => c ((x, y) :: r)) s (y :: t) +
    (-1 : ℤ) ^ s.length • ez (fun r => c ((x, y) :: r)) (x :: s) t := by
  rw [ez]; cases s <;> cases t <;> simp

@[elab_as_elim] theorem ind {P : List I → List J → Prop} (l : ∀ t, P [] t) (r : ∀ s, P s [])
    (cons : ∀ x s y t, P s (y :: t) → P (x :: s) t → P (x :: s) (y :: t)) (s t) : P s t := by
  induction s generalizing t with
  | nil => exact l t
  | cons x s a => induction t with
    | nil => exact r _
    | cons y t b => exact cons _ _ _ _ (a _) b

theorem map_eilenbergZilber₂ {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (c : List (I × J) → M) (s t) :
    f (ez c s t) = ez (fun r => f (c r)) s t := by
  induction s, t using ind generalizing c <;> simp [eilenbergZilber_cons_cons₂, *]

@[simp] theorem eilenbergZilber_zero : ez (fun _ => (0 : M)) s t = 0 := (map_eilenbergZilber₂ (0 : M →+ M) 0 s t).symm

theorem eilenbergZilber_add₂ : ez (fun r => c r + c' r) s t = ez c s t + ez c' s t := by
  induction s, t using ind generalizing c c' <;> simp only [eilenbergZilber_nil_left₃, eilenbergZilber_nil_right₃, eilenbergZilber_cons_cons₂, *] <;> module

theorem ez_fun_neg : ez (fun r => -c r) s t = -ez c s t := (map_eilenbergZilber₂ (AddEquiv.neg M) c s t).symm
theorem eilenbergZilber_sub₂ : ez (fun r => c r - c' r) s t = ez c s t - ez c' s t := by simp only [sub_eq_add_neg, eilenbergZilber_add₂, ez_fun_neg]

theorem ez_fun_smul {R : Type} [DistribSMul R M] (a : R) : ez (fun r => a • c r) s t = a • ez c s t :=
  (map_eilenbergZilber₂ (DistribSMul.toAddMonoidHom M a) c s t).symm

theorem ez_mem_of_forall_mem {σ : Type} [SetLike σ M] [AddSubgroupClass σ M] {S : σ}
    (h : ∀ r : List (I × J), r ≠ [] → r.length + 1 = s.length + t.length → (∀ i, i ∈ r.map Prod.fst ↔ i ∈ s) →
      (∀ j, j ∈ r.map Prod.snd ↔ j ∈ t) → c r ∈ S) : ez c s t ∈ S := by
  induction s, t using ind generalizing c with
  | l | r => simp
  | cons x s y t a b =>
    rw [eilenbergZilber_cons_cons₂]
    refine add_mem (add_mem ?_ (a ?_)) (zsmul_mem (b ?_) _)
    · cases s <;> cases t <;> simp
      apply h <;> simp
    all_goals
      refine fun r _ l p q => h _ (by simp) (by simp at l ⊢; omega) (fun i => ?_) fun i => ?_ <;>
        simp only [List.map_cons, List.mem_cons, p, q, or_self_left]

theorem eilenbergZilber_congr₂ (h : ∀ r : List (I × J), r ≠ [] → r.length + 1 = s.length + t.length → (∀ i, i ∈ r.map Prod.fst ↔ i ∈ s) →
    (∀ j, j ∈ r.map Prod.snd ↔ j ∈ t) → c r = c' r) : ez c s t = ez c' s t := by
  rw [← sub_eq_zero, ← eilenbergZilber_sub₂]
  exact ez_mem_of_forall_mem (S := (⊥ : AddSubgroup M)) fun r a b c d => sub_eq_zero.2 (h r a b c d)

theorem ez_cons_cons_congr (h : ∀ r : List (I × J), r.length = s.length + t.length → c ((x, y) :: r) = c' ((x, y) :: r)) :
    ez c (x :: s) (y :: t) = ez c' (x :: s) (y :: t) := by
  rw [eilenbergZilber_cons_cons₂, eilenbergZilber_cons_cons₂]
  congr 2
  · cases s <;> cases t <;> simp
    exact h [] rfl
  all_goals exact eilenbergZilber_congr₂ fun r _ l _ _ => h r (by simp at l; omega)

theorem ez_e0_smul_eq_zero (a : M) : ez (fun r => e0 r • a) s t = 0 :=
  ez_mem_of_forall_mem (S := (⊥ : AddSubgroup M)) fun r => by cases r <;> simp

theorem ez_neg_one_pow_length_smul : ez (fun r => (-1 : ℤ) ^ r.length • c r) s t = (-(-1 : ℤ) ^ (s.length + t.length)) • ez c s t := by
  rw [← ez_fun_smul]
  exact eilenbergZilber_congr₂ fun r _ e _ _ => by simp [← e, pow_succ]

theorem ez_cob_eq_cob_sub_sign_smul_cob (c : List (I × J) → M) (s t) : ez (fun r => cob c r) s t =
    e1 s • e1 t • c [] + cob (ez c · t) s - (-1 : ℤ) ^ s.length • cob (fun t => ez c s t) t := by
  induction s, t using ind generalizing c with
  | l | r => simp
  | cons x s y t a b =>
    simp only [eilenbergZilber_cons_cons₂, cob_cons, cob_nil, eilenbergZilber_sub₂, a, b, cob_add, cob_smul, cob_sign, cob_e0, e1_cons, List.length_cons]
    module

theorem ez_list_map_map {I' J' : Type} (f : I' → I) (g : J' → J) (c : List (I × J) → M) (s t) :
    ez c (List.map f s) (List.map g t) = ez (fun r => c (r.map (Prod.map f g))) s t := by
  induction s, t using ind generalizing c <;> simp_all [ez]

theorem ez_eq_neg_one_pow_smul_swap (c : List (I × J) → M) (s t) :
    ez c s t = (-1 : ℤ) ^ ((s.length + 1) * (t.length + 1)) • ez (fun r => c (r.map Prod.swap)) t s := by
  induction s, t using ind generalizing c with
  | l | r => simp
  | cons x s y t a b =>
    simp only [eilenbergZilber_cons_cons₂, a, b, List.map_cons, List.map_nil, Prod.swap_prod_mk, List.length_cons]
    match_scalars
    · cases s <;> cases t <;> simp
    all_goals ring_nf <;> simp [pow_mul']

theorem ez_ez_eq_ez_prodAssoc (c : List ((I × J) × L) → M) (s t u) :
    ez (ez c · u) s t = ez (fun r => ez (fun r => c (r.map (Equiv.prodAssoc I J L).symm)) s r) t u := by
  induction s, t using ind generalizing c u with
  | l | r => simp
  | cons x s y t a b =>
    induction u generalizing c with
    | nil => simp
    | cons z u k =>
      have a := a (fun r => c (((x, y), z) :: r)) (z :: u)
      have b := b (fun r => c (((x, y), z) :: r)) (z :: u)
      have k := k fun r => c (((x, y), z) :: r)
      have e : e0 s * e0 t = (-1) ^ (s.length + t.length) * e0 s * e0 t := by cases s <;> cases t <;> simp
      simp only [eilenbergZilber_cons_cons₂, eilenbergZilber_add₂, ez_fun_smul, ez_e0_smul_eq_zero, ez_neg_one_pow_length_smul, eilenbergZilber_nil_left₃, eilenbergZilber_nil_right₃, List.map_cons, List.map_nil, Equiv.prodAssoc_symm_apply,
        List.length_cons, List.length_nil, e0_nil] at a b k ⊢
      linear_combination (norm := module) a + (-1 : ℤ) ^ s.length • b + (-1 : ℤ) ^ (s.length + t.length) • k +
        e • ez (fun r => c (((x, y), z) :: r)) [(x, y)] u

theorem ez_map_snd_cons_of_normal {c : List J → M} (h : Normal c) : ez (fun r => c (r.map Prod.snd)) (x :: s) (y :: t) = e0 s • c (y :: t) := by
  have z {c : List J → M} (h : Normal c) (y t) : ez (fun r => c (y :: r.map Prod.snd)) s (y :: t) = 0 := by
    cases s
    exacts [eilenbergZilber_nil_left₃, (ez_cons_cons_congr fun r _ => h [] _ _).trans eilenbergZilber_zero]
  induction t generalizing c y with
  | nil => simp [eilenbergZilber_cons_cons₂, z h]
  | cons w t ih => rw [eilenbergZilber_cons_cons₂]; cases s <;> simp [z h, ih (c := fun t => c (y :: t)) fun s => h (y :: s)]

def cob₂ (m : List I → List J → M) (s : List I) (t : List J) : M :=
  cob (m · t) s - (-1 : ℤ) ^ s.length • cob (fun t => m s t) t

def AlexanderWhitney (m : List I → List I → M) : List I → M
  | [] => 0
  | x :: s => m [x] (x :: s) + AlexanderWhitney (fun t u => m (x :: t) u) s

theorem map_alexanderWhitney₂ (f : M →+ N) (m : List I → List I → M) (s) : f (AlexanderWhitney m s) = AlexanderWhitney (fun t u => f (m t u)) s := by
  induction s generalizing m <;> simp [AlexanderWhitney, *]

theorem AW_list_map (f : J → I) (m : List I → List I → M) (s : List J) : AlexanderWhitney m (s.map f) = AlexanderWhitney (fun t u => m (t.map f) (u.map f)) s := by
  induction s generalizing m <;> simp [AlexanderWhitney, *]

theorem AW_fun_sub (m n : List I → List I → M) (s) : AlexanderWhitney (fun t u => m t u - n t u) s = AlexanderWhitney m s - AlexanderWhitney n s := by
  induction s generalizing m n <;> simp only [AlexanderWhitney, *] <;> abel

theorem AW_mem_addSubgroup {m : List I → List I → M} {S : AddSubgroup M}
    (h : ∀ t ⊆ s, ∀ u ⊆ s, t ≠ [] → t.length + u.length = s.length + 1 → m t u ∈ S) : AlexanderWhitney m s ∈ S := by
  induction s generalizing m with
  | nil => exact zero_mem _
  | cons x s ih =>
    exact add_mem (h _ (by simp) _ (by simp) (by simp) (add_comm _ _)) (ih fun t a u b _ l =>
      h _ (List.cons_subset_cons _ a) _ (List.subset_cons_of_subset _ b) (by simp) (by simp; omega))

theorem AW_cob_eq_cob_AW_add_sub (m : List I → List I → M) (s) :
    AlexanderWhitney (fun t u => cob₂ m t u) s = cob (AlexanderWhitney m) s + m [] s - (-1 : ℤ) ^ s.length • m s [] := by
  induction s generalizing m with
  | nil => simp [AlexanderWhitney]
  | cons x s ih =>
    have k (t u) : cob₂ m (x :: t) u = m t u - cob₂ (fun t u => m (x :: t) u) t u := by
      simp only [cob₂, cob_cons, List.length_cons]; module
    simp only [AlexanderWhitney, k, AW_fun_sub, ih, cob_cons, cob_add]
    simp only [cob₂, cob_cons, cob_nil, List.length_cons, List.length_nil]
    module

def tensorSymmetry (m : List J → List I → M) (s : List I) (t : List J) : M := (-1 : ℤ) ^ ((s.length + 1) * (t.length + 1)) • m t s

theorem totalCoboundary_swap (m : List J → List I → M) (s t) : cob₂ (tensorSymmetry m) s t = tensorSymmetry (cob₂ m) s t := by
  have a : cob (tensorSymmetry m · t) s = (-1 : ℤ) ^ (s.length * (t.length + 1)) • cob (fun s => m t s) s :=
    (cob_congr fun u _ e => by rw [tensorSymmetry, e]).trans (cob_smul _)
  have b : cob (fun t => tensorSymmetry m s t) t = (-1 : ℤ) ^ ((s.length + 1) * t.length) • cob (m · s) t :=
    (cob_congr fun u _ e => by rw [tensorSymmetry, e]).trans (cob_smul _)
  rw [cob₂, a, b, tensorSymmetry, cob₂]
  match_scalars <;> ring_nf <;> simp [pow_mul']

end ArtinAllFields.Ch.Shuffle
