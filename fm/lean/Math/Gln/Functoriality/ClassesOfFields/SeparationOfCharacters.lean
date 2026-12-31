import Mathlib
open Filter
open scoped Classical
noncomputable section
namespace ArtinSoluble.H.CharacterSeparation₃
variable {C Y P B : Type} {W : P → Type} [CommGroup C] [MulAction C Y] [∀ p, Group (W p)]

variable (C Y B W) in
structure Ctx where
  b : P → B
  I : ∀ p, Set (W p)
  J : ∀ p, Filter (W p)
  c : C →* ∀ p, W p → ℂ
  w : Y → ∀ p, W p → ℂ
  inf : ∀ s ∈ (cofinite : Filter B), ∃ p, b p ∈ s
  I_mem : ∀ p, I p ∈ J p
  c_mul : ∀ χ p g u, c χ p (g * u) = c χ p g * c χ p u
  w_smul : ∀ χ y, w (χ • y) = c χ * w y
  w_one : ∀ y p, w y p 1 ≠ 0
  smooth_character : ∀ y p, ∀ᶠ u in J p, ∀ g, w y p (g * u) = w y p g
  strongMultiplicityOne₁₅ : ∀ A A' : Multiset Y, (∀ᶠ r in cofinite, ∀ p, b p = r → (A.map w).sum p = (A'.map w).sum p) → A = A'
  mem : ∀ (A : Multiset Y) p, (∀ g ∈ I p, (A.map w).sum p g = (A.map w).sum p 1) → ∀ y ∈ A, ∀ g ∈ I p, w y p g = w y p 1

namespace Ctx
variable (X : Ctx C Y B W)

def UnramifiedSubring (p : P) : Subring (∀ p, W p → ℂ) where
  carrier := {φ | ∀ g ∈ X.I p, φ p g = φ p 1}
  one_mem' _ _ := rfl
  zero_mem' _ _ := rfl
  mul_mem' a b g h := by simp [a g h, b g h]
  add_mem' a b g h := by simp [a g h, b g h]
  neg_mem' a g h := by simp [a g h]

def SmoothSubring : Subring (∀ p, W p → ℂ) where
  carrier := {φ | ∀ p, ∀ᶠ u in X.J p, ∀ g, φ p (g * u) = φ p g}
  one_mem' _ := by simp
  zero_mem' _ := by simp
  mul_mem' a b p := by filter_upwards [a p, b p] with u a b g; simp [a, b]
  add_mem' a b p := by filter_upwards [a p, b p] with u a b g; simp [a, b]
  neg_mem' a p := by filter_upwards [a p] with u a g; simp [a]

def Good : Subring (∀ p, W p → ℂ) := X.SmoothSubring ⊓
  { carrier := {φ | ∀ᶠ r in cofinite, ∀ p, X.b p = r → φ ∈ X.UnramifiedSubring p}
    one_mem' := by simp
    zero_mem' := by simp
    mul_mem' a b := by rw [Set.mem_ofPred] at *; filter_upwards [a, b] with r a b p h using mul_mem (a p h) (b p h)
    add_mem' a b := by rw [Set.mem_ofPred] at *; filter_upwards [a, b] with r a b p h using add_mem (a p h) (b p h)
    neg_mem' a := by rw [Set.mem_ofPred] at *; filter_upwards [a] with r a p h using neg_mem (a p h) }

theorem c_inv (χ p g) : X.c χ⁻¹ p g * X.c χ p g = 1 := by
  have := map_mul X.c χ⁻¹ χ
  rw [inv_mul_cancel, map_one] at this
  exact (congrFun (congrFun this p) g).symm

def UnramifiedCharacters₄ (p : P) : Subgroup C where
  carrier := {χ | X.c χ ∈ X.UnramifiedSubring p}
  one_mem' := by simp
  mul_mem' a b := by simpa using mul_mem a b
  inv_mem' {χ} a g h := by
    rw [eq_inv_of_mul_eq_one_left (X.c_inv χ p g), eq_inv_of_mul_eq_one_left (X.c_inv χ p 1), a g h]

theorem c_one (χ p) : X.c χ p 1 = 1 := by
  have := X.c_mul χ p 1 1
  rw [mul_one] at this
  exact (left_eq_mul₀ (right_ne_zero_of_mul_eq_one (X.c_inv χ p 1))).1 this

theorem smul_mem_unramified_iff {p y} (h : X.w y ∈ X.UnramifiedSubring p) (χ : C) : X.w (χ • y) ∈ X.UnramifiedSubring p ↔ χ ∈ X.UnramifiedCharacters₄ p := by
  rw [X.w_smul]
  refine ⟨fun a g m => ?_, fun a => mul_mem a h⟩
  have := a g m
  simp only [Pi.mul_apply, h g m] at this
  exact mul_right_cancel₀ (X.w_one y p) this

def ev : (Y →₀ ℤ) →ₗ[ℤ] ∀ p, W p → ℂ := Finsupp.linearCombination ℤ X.w

def tw (χ : C) (A : Y →₀ ℤ) : Y →₀ ℤ := A.equivMapDomain (MulAction.toPerm χ)

theorem tw_apply (χ : C) (A : Y →₀ ℤ) (y) : tw χ A y = A (χ⁻¹ • y) := rfl

theorem ev_tw (χ : C) (A) : X.ev (tw χ A) = X.c χ * X.ev A := by
  simp only [ev, tw, Finsupp.linearCombination_apply, Finsupp.sum_equivMapDomain, Finsupp.mul_sum, MulAction.toPerm_apply,
    X.w_smul, mul_smul_comm]

def vi (A : Multiset Y) : Y →₀ ℤ := A.toFinsupp.mapRange Nat.cast rfl

theorem vi_apply_eq_count (A : Multiset Y) (y) : vi A y = A.count y := rfl

theorem eval_multisetFinsupp (A : Multiset Y) : X.ev (vi A) = (A.map X.w).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [vi]
  | cons a A ih =>
    have : vi (a ::ₘ A) = Finsupp.single a 1 + vi A := by
      ext y; by_cases h : y = a <;> simp [vi_apply_eq_count, h, add_comm]
    rw [this, map_add, ih]; simp [ev]

theorem exists_multiset_eq_posPart (A : Y →₀ ℤ) : ∃ M : Multiset Y, ∀ y, vi M y = max (A y) 0 :=
  ⟨(A.mapRange Int.toNat rfl).toMultiset, fun y => by simp [vi_apply_eq_count]⟩

theorem inj {A A' : Y →₀ ℤ} (h : ∀ᶠ r in cofinite, ∀ p, X.b p = r → X.ev A p = X.ev A' p) : A = A' := by
  obtain ⟨M, m⟩ := exists_multiset_eq_posPart (A - A')
  obtain ⟨N, n⟩ := exists_multiset_eq_posPart (A' - A)
  have e : A + vi N = A' + vi M := by ext y; simp only [Finsupp.add_apply, m, n, Finsupp.sub_apply]; omega
  obtain rfl : N = M := X.strongMultiplicityOne₁₅ _ _ <| h.mono fun r h p b => by
    simpa [eval_multisetFinsupp, h p b] using congrFun (congrArg X.ev e) p
  simpa using e

theorem inj' {A A' : Y →₀ ℤ} (h : X.ev A = X.ev A') : A = A' := X.inj (.of_forall fun _ p _ => congrFun h p)

def V (s : Set B) : Submodule ℤ (∀ p, W p → ℂ) := (Finsupp.supported ℤ ℤ {y | ∀ p, X.b p ∈ s → X.w y ∈ X.UnramifiedSubring p}).map X.ev

theorem mem_V {s φ} : φ ∈ X.V s ↔ ∃ A : Y →₀ ℤ, (∀ y, A y ≠ 0 → ∀ p, X.b p ∈ s → X.w y ∈ X.UnramifiedSubring p) ∧ X.ev A = φ := by
  simp [V, Finsupp.mem_supported, Set.subset_def]

theorem V_mul {s t φ} (h : φ ∈ X.V s) (le : t ⊆ s) (χ : C) (u : ∀ p, X.b p ∈ t → χ ∈ X.UnramifiedCharacters₄ p) : X.c χ * φ ∈ X.V t := by
  obtain ⟨A, a, rfl⟩ := X.mem_V.1 h
  refine X.mem_V.2 ⟨tw χ A, fun y n p m => ?_, X.ev_tw χ A⟩
  simpa using (X.smul_mem_unramified_iff (a (χ⁻¹ • y) n p (le m)) χ).2 (u p m)

theorem V_anti {s t φ} (h : φ ∈ X.V s) (le : t ⊆ s) : φ ∈ X.V t := by
  simpa using X.V_mul h le 1 fun _ _ => one_mem _

theorem ex_ne {s : Set B} (h : s ∈ cofinite) (r : B) : ∃ p, X.b p ∈ s ∧ X.b p ≠ r :=
  X.inf _ (inter_mem h (eventually_cofinite_ne r))

theorem div {D : Type} (l : D → C) (ud : D → Set B) (hu : ∀ d p, X.b p ∈ ud d → l d ∈ X.UnramifiedCharacters₄ p)
    (deep : ∀ p r, X.b p ≠ r → ∀ t ∈ X.J p, ∃ d, r ∈ ud d ∧ ∃ u ∈ t, X.c (l d) p u ≠ 1)
    {s : Set B} (hs : s ∈ cofinite) {φ} (sm : φ ∈ X.SmoothSubring) (h : ∀ d, (1 - X.c (l d)) * φ ∈ X.V (s ∩ ud d)) : φ ∈ X.V s := by
  choose A un eA using fun d => X.mem_V.1 (h d)
  have key : ∀ p, X.b p ∈ s → ∃ U : Y →₀ ℤ, (∀ y, U y ≠ 0 → X.w y ∈ X.UnramifiedSubring p) ∧ ∀ q, X.b q ≠ X.b p → X.ev U q = φ q := by
    intro p hp
    obtain ⟨p', -, n⟩ := X.ex_ne hs (X.b p)
    obtain ⟨e, -, u, hu', ne⟩ := deep p _ n.symm _ (X.I_mem p)
    have ram : (l e)⁻¹ ∉ X.UnramifiedCharacters₄ p := fun a => ne ((inv_mem_iff.1 a u hu').trans (X.c_one _ p))
    let U := (A e).filter (X.w · ∈ X.UnramifiedSubring p)
    refine ⟨U, fun y n => by_contra fun c => n (Finsupp.filter_apply_neg _ _ c), fun q n => ?_⟩
    have sU : X.ev U ∈ X.SmoothSubring := sum_mem fun y _ => zsmul_mem (show X.w y ∈ X.SmoothSubring from X.smooth_character y) _
    obtain ⟨d, m, v, hv, nv⟩ := deep q _ n _ (sub_mem sU sm q)
    have e1 : A d - tw (l e) (A d) = A e - tw (l d) (A e) := X.inj' (by simp only [map_sub, ev_tw, eA]; ring)
    have z : ∀ y, X.w y ∉ X.UnramifiedSubring p → A d y = 0 := fun y c => by_contra fun n => c (un d y n p ⟨hp, m⟩)
    have e2 : A d = U - tw (l d) U := by
      ext y
      have := DFunLike.congr_fun e1 y
      simp only [Finsupp.sub_apply, tw_apply, U, Finsupp.filter_apply] at this ⊢
      by_cases c : X.w y ∈ X.UnramifiedSubring p
      · rw [if_pos c, if_pos ((X.smul_mem_unramified_iff c _).2 (inv_mem (hu d p m))), ← this, z _ (mt (X.smul_mem_unramified_iff c _).1 ram), sub_zero]
      · rw [z y c, if_neg c, if_neg fun a => c (by simpa using (X.smul_mem_unramified_iff a _).2 (hu d p m))]; rfl
    have e3 : (1 - X.c (l d)) * (X.ev U - φ) = 0 := by rw [mul_sub, ← eA, e2, map_sub, ev_tw]; ring
    funext g
    by_contra c
    have c : (X.ev U - φ) q g ≠ 0 := sub_ne_zero.2 c
    have k : ∀ g, (X.ev U - φ) q g ≠ 0 → 1 = X.c (l d) q g := fun g c =>
      sub_eq_zero.1 ((mul_eq_zero.1 (congrFun (congrFun e3 q) g)).resolve_right c)
    have := k (g * v) (by rwa [hv g])
    rw [X.c_mul, ← k g c, one_mul] at this
    exact nv this.symm
  obtain ⟨p, hp⟩ := X.inf s hs
  obtain ⟨U, -, eU⟩ := key p hp
  have all : ∀ p', X.b p' ∈ s → (∀ y, U y ≠ 0 → X.w y ∈ X.UnramifiedSubring p') ∧ ∀ q, X.b q ≠ X.b p' → X.ev U q = φ q := fun p' hp' => by
    obtain ⟨U', h⟩ := key p' hp'
    rwa [show U = U' from X.inj ?_]
    filter_upwards [eventually_cofinite_ne (X.b p), eventually_cofinite_ne (X.b p')]
    rintro _ a b q rfl
    rw [eU q a, h.2 q b]
  refine X.mem_V.2 ⟨U, fun y n p h => (all p h).1 y n, funext fun q => ?_⟩
  obtain ⟨p', h, n⟩ := X.ex_ne hs (X.b q)
  exact (all p' h).2 q n.symm

variable {ι : Type} [Fintype ι] (f : ι → C →* C)

def ud (d : C) : Set B := {r | ∀ i p, X.b p = r → f i d ∈ X.UnramifiedCharacters₄ p}

def Deep : Prop := ∀ p r, X.b p ≠ r → ∀ t ∈ X.J p, ∃ d, r ∈ X.ud f d ∧ ∀ i j, i ≠ j → ∃ u ∈ t, X.c ((f j d)⁻¹ * f i d) p u ≠ 1

theorem mem_of_twisted_sums_mem (gc : ∀ χ, X.c χ ∈ X.Good) (deep : X.Deep f) (T : Finset ι) : ∀ s ∈ cofinite, ∀ φ : ι → ∀ p, W p → ℂ, (∀ i, φ i ∈ X.SmoothSubring) →
    (∀ d, ∑ i ∈ T, X.c (f i d) * φ i ∈ X.V (s ∩ X.ud f d)) → ∀ i ∈ T, φ i ∈ X.V s := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T n ih =>
    intro s hs φ sm h
    have k : ∀ i ∈ T, φ i ∈ X.V s := fun i m => by
      refine X.div (fun e => (f j e)⁻¹ * f i e) (X.ud f) (fun d p a => mul_mem (inv_mem (a j p rfl)) (a i p rfl))
        (fun p r a t b => (deep p r a t b).imp fun d h => ⟨h.1, h.2 i j (ne_of_mem_of_not_mem m n)⟩) hs (sm i) fun e => ?_
      refine ih _ (inter_mem hs (eventually_all.2 fun i => (gc (f i e)).2)) (fun i => (1 - X.c ((f j e)⁻¹ * f i e)) * φ i)
        (fun i => mul_mem (sub_mem (one_mem _) (gc _).1) (sm i)) (fun d => ?_) i m
      have a := X.V_anti (t := s ∩ X.ud f e ∩ X.ud f d) (h d) fun r a => ⟨a.1.1, a.2⟩
      have b := X.V_mul (t := s ∩ X.ud f e ∩ X.ud f d) (h (d * e))
        (fun r a => ⟨a.1.1, fun i p b => by simpa using mul_mem (a.2 i p b) (a.1.2 i p b)⟩) (f j e)⁻¹ fun p a => inv_mem (a.1.2 j p rfl)
      have : ∑ i ∈ T, X.c (f i d) * ((1 - X.c ((f j e)⁻¹ * f i e)) * φ i) =
          ∑ i ∈ insert j T, X.c (f i d) * φ i - X.c (f j e)⁻¹ * ∑ i ∈ insert j T, X.c (f i (d * e)) * φ i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_insert_zero (a := j) (s := T) (by simp)]
        exact Finset.sum_congr rfl fun i _ => by simp only [map_mul]; ring
      exact this ▸ sub_mem a b
    refine Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, k⟩
    simpa [Finset.sum_insert n] using sub_mem (X.V_anti (t := s) (h 1) fun r a => ⟨a, fun i p _ => by simp⟩) (sum_mem k)

def Aut (φ : ∀ p, W p → ℂ) : Prop := ∃ A : Multiset Y, (A.map X.w).sum = φ

theorem sep (gc : ∀ χ, X.c χ ∈ X.Good) (deep : X.Deep f) (φ : ι → ∀ p, W p → ℂ) (g : ∀ i, φ i ∈ X.Good)
    (h : ∀ d, X.Aut (∑ i, X.c (f i d) * φ i)) (i : ι) : X.Aut (φ i) := by
  let s := {r | ∀ i p, X.b p = r → φ i ∈ X.UnramifiedSubring p}
  have hs : s ∈ cofinite := eventually_all.2 fun i => (g i).2
  choose T eT using h
  have := X.mem_of_twisted_sums_mem f gc deep .univ s hs φ (fun i => (g i).1) fun d => X.mem_V.2 ⟨vi (T d), fun y n p m =>
    X.mem (T d) p (show _ ∈ X.UnramifiedSubring p from eT d ▸ sum_mem fun i _ => mul_mem (m.2 i p rfl) (m.1 i p rfl)) y
      (by simpa [vi_apply_eq_count] using n), (X.eval_multisetFinsupp _).trans (eT d)⟩
  choose U un eU using fun i => X.mem_V.1 (this i (Finset.mem_univ i))
  obtain ⟨p, hp⟩ := X.inf s hs
  obtain ⟨p', -, n⟩ := X.ex_ne hs (X.b p)
  obtain ⟨d, -, hd⟩ := deep p _ n.symm _ (X.I_mem p)
  have e : vi (T d) = ∑ j, tw (f j d) (U j) := X.inj' (by simp only [eval_multisetFinsupp, eT, map_sum, ev_tw, eU])
  obtain ⟨M, m⟩ := exists_multiset_eq_posPart (U i)
  refine ⟨M, ?_⟩
  rw [← eval_multisetFinsupp, ← eU]
  congr 1
  ext y
  rw [m, max_eq_left_iff]
  by_cases z : U i y = 0
  · exact z.ge
  have := DFunLike.congr_fun e (f i d • y)
  rw [Finsupp.finsetSum_apply, Fintype.sum_eq_single i, tw_apply, inv_smul_smul, vi_apply_eq_count] at this
  · omega
  intro j ji
  by_contra c
  rw [tw_apply, smul_smul] at c
  obtain ⟨u, hu, ne⟩ := hd i j ji.symm
  exact ne (((X.smul_mem_unramified_iff (un i y z p hp) _).1 (un j _ c p hp) u hu).trans (X.c_one _ p))

end Ctx
end ArtinSoluble.H.CharacterSeparation₃
