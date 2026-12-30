import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.PolynomialFunctions
namespace ArtinSoluble.L.Purity₂.GluingLines
variable {k ι : Type} [Field k]

def kl : (Fin 6 → k) →ₗ[k] (Fin 6 → k) →ₗ[k] k :=
  .mk₂ k (fun x y => x 0 * y 5 + x 5 * y 0 - x 1 * y 4 - x 4 * y 1 + x 2 * y 3 + x 3 * y 2)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

theorem kl_apply (x y : Fin 6 → k) : kl x y = x 0 * y 5 + x 5 * y 0 - x 1 * y 4 - x 4 * y 1 + x 2 * y 3 + x 3 * y 2 := rfl

theorem kl_comm (x y : Fin 6 → k) : kl x y = kl y x := by simp only [kl_apply]; ring

theorem kl_perp (w : Fin 5 → Fin 6 → k) (nd : ∀ g : Fin 5 → k, (∀ i, ∑ j, g j * kl (w i) (w j) = 0) → ∀ i, g i = 0)
    (x y : Fin 6 → k) (hx : ∀ i, kl (w i) x = 0) (hy : ∀ i, kl (w i) y = 0) (h : kl x y = 0) : x = 0 ∨ y = 0 := by
  by_contra! n
  let L : (Fin 6 → k) →ₗ[k] Fin 5 → k := .pi fun i => kl (w i)
  have s : Function.Surjective (L ∘ₗ Fintype.linearCombination k w) :=
    LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun g e => funext (nd g fun i => by
      simpa [L, Fintype.linearCombination_apply] using congrFun e i))
  have d := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (Function.Surjective.of_comp (f := L) s)] at d
  have sp : ∀ v, L v = 0 → ∃ c : k, c • x = v := fun v hv => by
    obtain ⟨c, e⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) (⟨x, funext hx⟩ : L.ker) (fun e => n.1 (congrArg Subtype.val e))).1 (by simp at d; omega) ⟨v, hv⟩
    exact ⟨c, congrArg Subtype.val e⟩
  obtain ⟨c, rfl⟩ := sp y (funext hy)
  have xx : kl x x = 0 := by simpa [left_ne_zero_of_smul n.2] using h
  have all : ∀ v, kl v x = 0 := fun v => by
    obtain ⟨g, e⟩ := s (L v)
    obtain ⟨c, e⟩ := sp (v - Fintype.linearCombination k w g) (by rw [map_sub, ← e]; exact sub_self _)
    simpa [xx, Fintype.linearCombination_apply, hx] using congrArg (kl · x) e.symm
  refine n.1 (funext fun i => ?_)
  have := all (Pi.single i.rev 1)
  fin_cases i <;> simpa [kl_apply, Fin.rev] using this

def Rel (z : Fin 2 → Fin 2 → Fin 2 → Fin 6 → k) : Prop := ∀ i j l i' j' l',
  kl (z i j l) (z i' j' l') + kl (z i' j l) (z i j' l') + kl (z i j' l) (z i' j l') + kl (z i j l') (z i' j' l) = 0

structure Cube (z : Fin 2 → Fin 2 → Fin 2 → Fin 6 → k) (δ : Fin 6 → k) : Prop where
  rel : Rel z
  o₁ : ∀ i j, kl (z 0 i j) δ = 0
  o₂ : ∀ i j, kl (z j 0 i) δ = 0
  o₃ : ∀ i j, kl (z i j 0) δ = 0
  top : kl δ δ + 2 * kl (z 1 1 1) δ = 0
  n₁ : kl (z 0 1 0) (z 0 0 1) ≠ 0
  n₂ : kl (z 0 0 1) (z 1 0 0) ≠ 0
  n₃ : kl (z 1 0 0) (z 0 1 0) ≠ 0

variable {z z' : Fin 2 → Fin 2 → Fin 2 → Fin 6 → k} {δ : Fin 6 → k}

theorem Rel.cyc (h : Rel z) : Rel fun i j l => z l i j := fun i j l i' j' l' => by linear_combination h l i j l' i' j'

theorem Cube.cyc (h : Cube z δ) : Cube (fun i j l => z l i j) δ := ⟨h.rel.cyc, h.o₂, h.o₃, h.o₁, h.top, h.n₂, h.n₃, h.n₁⟩

variable [CharZero k]

theorem Rel.e₁ (h : Rel z) (i i' j l) : kl (z i j l) (z i' j l) = 0 := by
  linear_combination (h i j l i' j l + kl_comm (z i j l) (z i' j l)) / 4
theorem Rel.e₂ (h : Rel z) (i i' j l) : kl (z l i j) (z l i' j) = 0 := h.cyc.e₁ i i' j l
theorem Rel.e₃ (h : Rel z) (i i' j l) : kl (z j l i) (z j l i') = 0 := h.cyc.e₂ i i' j l

theorem Rel.face (h : Rel z) (i) : kl (z i 0 0) (z i 1 1) = -kl (z i 1 0) (z i 0 1) := by
  linear_combination (h i 0 0 i 1 1 + kl_comm (z i 1 0) (z i 0 1)) / 2

theorem Cube.shear (h : Cube z δ) (c : k) : ∃ y, Cube y δ ∧ kl (y 1 0 0) (y 0 1 1) = kl (z 1 0 0) (z 0 1 1) - c ∧
    kl (y 0 1 0) (y 1 0 1) = kl (z 0 1 0) (z 1 0 1) + c ∧ kl (y 0 0 1) (y 1 1 0) = kl (z 0 0 1) (z 1 1 0) + c := by
  let f : Fin 2 → k := ![0, c / kl (z 0 1 0) (z 0 0 1)]
  refine ⟨fun i j l => z i j l + f i • z 0 j l, ⟨fun i j l i' j' l' => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination h.rel i j l i' j' l' + f i * h.rel 0 j l i' j' l' + f i' * h.rel i j l 0 j' l' + f i * f i' * h.rel 0 j l 0 j' l'
  all_goals simp [f, h.o₁, h.o₂, h.o₃, h.top, h.n₁, h.n₂, h.n₃, h.rel.e₂, h.rel.e₃, h.rel.face, kl_comm (z 0 0 1) (z 0 1 0), sub_eq_add_neg]

theorem Cube.perp (h : Cube z δ) (c : kl (z 0 0 1) (z 1 1 0) = 0) :
    ∀ x y, (∀ i, kl (![z 0 0 0, z 1 1 0, z 1 0 0, z 0 1 0, z 0 0 1] i) x = 0) →
      (∀ i, kl (![z 0 0 0, z 1 1 0, z 1 0 0, z 0 1 0, z 0 0 1] i) y = 0) → kl x y = 0 → x = 0 ∨ y = 0 := by
  refine kl_perp _ fun g e => ?_
  have f := h.rel.cyc.cyc.face 0
  have n₁ := h.n₁; have n₂ := h.n₂; have n₃ := h.n₃
  simp [Fin.forall_fin_succ, Fin.sum_univ_five, h.rel.e₁, h.rel.e₂, h.rel.e₃, kl_comm (z 1 1 0) (z 0 0 0), kl_comm (z 1 1 0) (z 0 0 1), f, c,
    kl_comm (z 0 0 1) (z 0 1 0), kl_comm (z 1 0 0) (z 0 0 1), kl_comm (z 0 1 0) (z 1 0 0), n₃] at e ⊢
  grind

theorem Cube.beta (h : Cube z δ) (ne : δ ≠ 0) (b : kl (z 0 1 0) (z 1 0 1) = 0) (c : kl (z 0 0 1) (z 1 1 0) = 0) :
    kl (z 1 0 0) (z 1 1 1) = 0 := by
  have f := h.rel.cyc.face 0
  have e := (h.perp c (kl (z 0 0 0) (z 1 1 0) • z 1 0 1 - kl (z 0 0 0) (z 1 0 1) • z 1 1 0 - kl (z 1 1 0) (z 1 0 1) • z 0 0 0) δ
    (by simp [Fin.forall_fin_succ, h.rel.e₁, h.rel.e₂, h.rel.e₃, b, c, kl_comm (z 1 1 0) (z 0 0 0), mul_comm])
    (by simp [Fin.forall_fin_succ, h.o₁, h.o₃]) (by simp [h.o₂, h.o₃])).resolve_right ne
  have := congrArg (kl · (z 1 0 1)) e
  simp [h.rel.e₁, f] at this
  rw [h.rel.face]
  exact mul_left_cancel₀ h.n₂ (by linear_combination -this / 2)

theorem Cube.eq_zero (h : Cube z δ) : δ = 0 := by
  by_contra ne
  obtain ⟨z, h, a, b, c⟩ : ∃ y, Cube y δ ∧ kl (y 1 0 0) (y 0 1 1) = 0 ∧ kl (y 0 1 0) (y 1 0 1) = 0 ∧ kl (y 0 0 1) (y 1 1 0) = 0 := by
    obtain ⟨y₁, h₁, a₁, b₁, c₁⟩ := h.shear (-(kl (z 0 1 0) (z 1 0 1) + kl (z 0 0 1) (z 1 1 0)) / 2)
    obtain ⟨y₂, h₂, a₂, b₂, c₂⟩ := h₁.cyc.shear (-(kl (z 1 0 0) (z 0 1 1) + kl (z 0 0 1) (z 1 1 0)) / 2)
    obtain ⟨y₃, h₃, a₃, b₃, c₃⟩ := h₂.cyc.shear (-(kl (z 1 0 0) (z 0 1 1) + kl (z 0 1 0) (z 1 0 1)) / 2)
    exact ⟨y₃, h₃, by linear_combination a₃ + b₂ + c₁, by linear_combination b₃ + c₂ + a₁, by linear_combination c₃ + a₂ + b₁⟩
  have β₁ := h.beta ne b c; have β₂ := h.cyc.beta ne c a; have β₃ := h.cyc.cyc.beta ne a b
  have o : kl (z 0 0 0) (z 1 1 1) = 0 := by linear_combination h.rel 0 0 0 1 1 1 - a - b - c
  have iso := fun x hx e => or_self_iff.1 (h.perp c x x hx hx e)
  have e := iso (z 1 1 1) (by simp [Fin.forall_fin_succ, β₁, β₂, β₃, o, h.rel.e₃]) (h.rel.e₁ ..)
  exact ne (iso δ (by simp [Fin.forall_fin_succ, h.o₁, h.o₃]) (by simpa [e] using h.top))

theorem Rel.orth (h : Rel z) (h' : Rel z') (a : ∀ i j, z' 0 i j = z 0 i j) (b : ∀ i j, z' j 0 i = z j 0 i) (c : ∀ i j, z' i j 0 = z i j 0)
    (i j) : kl (z 0 i j) (z' 1 1 1 - z 1 1 1) = 0 := by
  have r := h 0 i j 1 1 1; have r' := h' 0 i j 1 1 1
  rw [map_sub]
  fin_cases i <;> fin_cases j <;> simp [a, b, c, kl_comm (z 1 1 1) (z 0 1 1), kl_comm (z' 1 1 1) (z 0 1 1)] at r r' ⊢ <;>
    first | linear_combination r' - r | linear_combination (r' - r) / 2 | linear_combination (r' - r) / 4

theorem Rel.unique (h : Rel z) (h' : Rel z') (a : ∀ i j, z' 0 i j = z 0 i j) (b : ∀ i j, z' j 0 i = z j 0 i) (c : ∀ i j, z' i j 0 = z i j 0)
    (n : kl (z 0 1 0) (z 0 0 1) * kl (z 0 0 1) (z 1 0 0) * kl (z 1 0 0) (z 0 1 0) ≠ 0) : z' 1 1 1 = z 1 1 1 := by
  simp only [mul_ne_zero_iff] at n
  refine sub_eq_zero.1 (Cube.eq_zero ⟨h, h.orth h' a b c, (h.cyc.orth h'.cyc b c a :), (h.cyc.cyc.orth h'.cyc.cyc c a b :), ?_, n.1.1, n.1.2, n.2⟩)
  simp [h.e₁, h'.e₁, kl_comm (z' 1 1 1) (z 1 1 1)]; ring

variable [DecidableEq ι] {Z Z' : (ι → k) → Fin 6 → k}

structure Klein (Z : (ι → k) → Fin 6 → k) : Prop where
  ma : ∀ i, IsMultiAffine₂ fun t => Z t i
  iso : ∀ t, kl (Z t) (Z t) = 0

theorem Klein.rel (h : Klein Z) (x : ι → k) (a b c : ι) (u v w : Fin 2 → k) :
    Rel fun i j l => Z (x + Pi.single a (u i) + Pi.single b (v j) + Pi.single c (w l)) := by
  have mid : ∀ (x : ι → k) (a : ι) (u v : k), Z (x + Pi.single a ((u + v) / 2)) = (2⁻¹ : k) • (Z (x + Pi.single a u) + Z (x + Pi.single a v)) :=
    fun x a u v => funext fun i => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination h.ma i x a ((u + v) / 2) - (h.ma i x a u + h.ma i x a v) / 2
  obtain ⟨y, hy⟩ : ∃ y : k → k → k → Fin 6 → k, ∀ i j l, y i j l = Z (x + Pi.single a i + Pi.single b j + Pi.single c l) := ⟨_, fun _ _ _ => rfl⟩
  have m₁ : ∀ i i' j l, y ((i + i') / 2) j l = (2⁻¹ : k) • (y i j l + y i' j l) := fun i i' j l => by
    simp only [show ∀ i, y i j l = Z (x + Pi.single b j + Pi.single c l + Pi.single a i) from fun i => by rw [hy]; congr 1; abel, mid]
  have m₂ : ∀ i j j' l, y i ((j + j') / 2) l = (2⁻¹ : k) • (y i j l + y i j' l) := fun i i' j l => by
    simp only [show ∀ j, y i j l = Z (x + Pi.single a i + Pi.single c l + Pi.single b j) from fun j => by rw [hy]; congr 1; abel, mid]
  have m₃ : ∀ i j l l', y i j ((l + l') / 2) = (2⁻¹ : k) • (y i j l + y i j l') := fun i i' j l => by simp only [hy, mid]
  have r₀ : ∀ i j l, kl (y i j l) (y i j l) = 0 := by simp [hy, h.iso]
  have r₁ : ∀ i i' j l, kl (y i j l) (y i' j l) = 0 := fun i i' j l => by
    have := r₀ ((i + i') / 2) j l
    rw [m₁] at this
    simpa [r₀, kl_comm (y i' j l) (y i j l)] using this
  have r₂ : ∀ i i' j j' l, kl (y i j l) (y i' j' l) + kl (y i j' l) (y i' j l) = 0 := fun i i' j j' l => by
    have := r₁ i i' ((j + j') / 2) l
    simp [m₂, r₁] at this
    linear_combination 4 * this
  intro i j l i' j' l'
  have r := r₂ (u i) (u i') (v j) (v j')
  have := r ((w l + w l') / 2)
  simp [m₃] at this
  simp only [← hy]
  linear_combination 4 * this - r (w l) - r (w l') + kl_comm (y (u i') (v j) (w l)) (y (u i) (v j') (w l'))

theorem Klein.unique [Fintype ι] (h : Klein Z) (h' : Klein Z') [Nontrivial ι]
    (face : ∀ a b u v, a ≠ b → Z' (Pi.single a u + Pi.single b v) = Z (Pi.single a u + Pi.single b v))
    (ne : ∀ a b u v, a ≠ b → u ≠ 0 → v ≠ 0 → kl (Z (Pi.single a u)) (Z (Pi.single b v)) ≠ 0) (t) : Z' t = Z t := by
  suffices ∀ (I : Finset ι) t, (∀ i ∉ I, t i = 0) → Z' t = Z t from this .univ t (by simp)
  intro I
  induction I using Finset.strongInduction with | H I ih => ?_
  intro t ht
  replace ih : ∀ a ∈ I, ∀ t : ι → k, (∀ i ∉ I, t i = 0) → t a = 0 → Z' t = Z t := fun a ha t ht e =>
    ih _ (Finset.erase_ssubset ha) t (by grind)
  by_cases! z : ∃ a ∈ I, t a = 0
  · obtain ⟨a, ha, e⟩ := z; exact ih a ha t ht e
  rcases le_or_gt I.card 2 with le | gt
  · obtain ⟨J, s, e⟩ := Finset.exists_superset_card_eq le Fintype.one_lt_card
    obtain ⟨a, b, n, rfl⟩ := Finset.card_eq_two.1 e
    rw [show t = Pi.single a (t a) + Pi.single b (t b) from funext fun i => by simp [Pi.single_apply]; grind]
    exact face _ _ _ _ n
  obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 gt
  ext o; by_contra n
  let e (a) : ι → k := Pi.single a (t a)
  have lp : ∀ a b, IsPolynomialOnLines fun x => kl (Z (x + e a)) (Z (x + e b)) := fun a b =>
    have m := fun i j => ((h.ma i).lp.shift (e a)).mul ((h.ma j).lp.shift (e b))
    (((((m 0 5).add (m 5 0)).sub (m 1 4)).sub (m 4 1)).add (m 2 3)).add (m 3 2)
  obtain ⟨s, n₁, n₂⟩ := (((lp b c).mul (lp c a)).mul (lp a b)).between (((h'.ma o).lp.sub (h.ma o).lp).shift (e a + e b + e c))
    (a := 0) (b := t - (e a + e b + e c)) (by
      simp only [zero_add]
      exact mul_ne_zero (mul_ne_zero (ne _ _ _ _ bc (z b hb) (z c hc)) (ne _ _ _ _ ac.symm (z c hc) (z a ha))) (ne _ _ _ _ ab (z a ha) (z b hb)))
    (by simpa [sub_eq_zero] using n)
  generalize hx : 0 + s • (t - (e a + e b + e c)) = x at n₁ n₂
  have out : ∀ u v w, ∀ i ∉ I, (x + Pi.single a u + Pi.single b v + Pi.single c w : ι → k) i = 0 := fun u v w i hi => by
    simp [← hx, e, ht i hi, ne_of_mem_of_not_mem ha hi, ne_of_mem_of_not_mem hb hi, ne_of_mem_of_not_mem hc hi]
  have := (h.rel x a b c ![0, t a] ![0, t b] ![0, t c]).unique (h'.rel x a b c ![0, t a] ![0, t b] ![0, t c])
    (fun i j => ih a ha _ (out _ _ _) (by simp [← hx, e, ab, ac])) (fun i j => ih b hb _ (out _ _ _) (by simp [← hx, e, ab, bc]))
    (fun i j => ih c hc _ (out _ _ _) (by simp [← hx, e, bc, ac])) (by simpa using n₁)
  exact n₂ (sub_eq_zero.2 (by simpa [e, add_assoc] using congrFun this o))

end ArtinSoluble.L.Purity₂.GluingLines
