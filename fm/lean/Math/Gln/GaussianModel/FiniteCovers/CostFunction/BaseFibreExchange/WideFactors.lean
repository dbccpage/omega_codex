import Gln.GaussianModel.FiniteCovers.Square.GenericPoints

noncomputable section
namespace FiniteCoverTheory.Cost.Exchange
open GaussianFoundations GaussianFoundations.Rules Filter Topology MeasureTheory Set

variable {L : Lin} [World L] {Z : Flow} {A B M N : L.Sub Unit} {α γ γ' : Z → ℝ} {a b : ℝ}

section
variable {C : Rules.Square L Z} (G : Factor C)

structure Fills (A M : L.Sub Unit) (a : ℝ) : Prop where
  off : G.Off A
  const : C.Const M
  le : M ≤ G.Γ A
  rk_le : G.width * (rk A - rk M) ≤ a

theorem rk_le_of_sections (o : G.Off A) (l : M ≤ G.Γ A) : G.width * rk M ≤ G.width * rk A :=
  (mul_le_mul_of_nonneg_left (rk_mono l) G.width_pos.le).trans ((G.rk_Γ A o).trans_le (h0_bot_le' _ G.width_pos.le))

namespace Fills
variable {G}

theorem self (o : G.Off A) (h : Bdl A) : Fills G A (G.Γ A) (ht A) :=
  ⟨o, G.const_Γ _, le_rfl, by linarith [G.rk_Γ A o, le_h0_bot h le_rfl G.width]⟩

theorem lattice (h : Fills G A M a) (k : Fills G B N b) : Fills G (A ⊔ B) (M ⊔ N) (a + b) ∧ Fills G (A ⊓ B) (M ⊓ N) (a + b) := by
  have o : G.Off (A ⊔ B) := ⟨Class.sup _ h.off.1 k.off.1, Class.sup _ h.off.2 k.off.2⟩
  have o' : G.Off (A ⊓ B) := ⟨Class.inf _ h.off.1 k.off.1, Class.inf _ h.off.2 k.off.2⟩
  have l : M ⊔ N ≤ G.Γ (A ⊔ B) := sup_le (h.le.trans (G.Γ_mono le_sup_left)) (k.le.trans (G.Γ_mono le_sup_right))
  have l' : M ⊓ N ≤ G.Γ (A ⊓ B) := G.Γ_inf A B ▸ inf_le_inf h.le k.le
  refine ⟨⟨o, Class.sup _ h.const k.const, l, ?_⟩, o', Class.inf _ h.const k.const, l', ?_⟩ <;>
    linarith [h.rk_le, k.rk_le, rk_le_of_sections G o l, rk_le_of_sections G o' l', congr(G.width * $(rk_sup_add_inf A B)),
      congr(G.width * $(rk_sup_add_inf M N))]

end Fills

theorem exists_many (m : C.Const M) (g : IsProfile γ) (n : ℕ) : ∃ J, C.degree J = n * mass γ ∧ exc M (G.van J) ≤ n * exc M (G.K γ) := by
  induction n with
  | zero => exact ⟨0, by simp [exc]⟩
  | succ n ih =>
    obtain ⟨J, d, h⟩ := ih
    obtain ⟨y, k, v, dom, e⟩ := (G.val_K.and <| (G.van_add_graph J).and <| (C.eventually_dom (C.const_alg m)).and (C.val_const m)).exists
    have := (C.val y).exc_apply_apply dom (k _ g).1
    rw [e, (k _ g).2] at this
    refine ⟨J + C.graph y γ, by simp [d, C.degree_graph y g, add_mul], ?_⟩
    rw [v _ g]; push_cast; linarith [excess_inf_le₂ M (G.van J) (G.van (C.graph y γ))]

theorem Fills.width_mul_width_mul_exc_le {G : Factor C} (h : Fills G A M a) (g : IsProfile γ) (p : 0 < mass γ) (l : mass γ ≤ G.width / 2) :
    G.width * (G.width * exc (G.Γ A) (M ⊔ G.K γ)) ≤ 2 * mass γ * a := by
  have w := G.width_pos
  obtain ⟨n, le, lt⟩ : ∃ n : ℕ, n * mass γ ≤ G.width ∧ G.width < (n + 1) * mass γ :=
    ⟨⌊G.width / mass γ⌋₊, (le_div_iff₀ p).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ p).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨J, d, e⟩ := exists_many G h.const g n
  have s := G.rk_sections h.off.1 h.off.2 le_rfl J
  have t := G.rk_Γ_K A g le_rfl h.off
  rw [G.T_width, inf_top_eq] at s t
  rw [d] at s; rw [excess_eq_rank_sub_rank_inf₂] at e
  have one : G.width * (exc (G.Γ A) (M ⊔ G.K γ) + exc M (G.K γ)) ≤ mass γ * rk A := by
    rw [exc, exc, ← sup_assoc, sup_eq_left.2 h.le]
    linarith [congr(G.width * $(rk_sup_add_inf (G.Γ A) (G.K γ))), G.rk_Γ A h.off, h0_le_add' A (sub_le_self G.width p.le)]
  have all : n * (G.width * exc (G.Γ A) (M ⊔ G.K γ)) ≤ a := by
    linarith [mul_le_mul_of_nonneg_left one n.cast_nonneg, mul_le_mul_of_nonneg_left e w.le, h.rk_le, h0_bot_le' A (sub_nonneg.2 le),
      mul_le_mul_of_nonneg_left (rk_mono (inf_le_inf_right (G.van J) h.le)) w.le]
  linarith [mul_le_mul_of_nonneg_left all p.le,
    mul_le_mul_of_nonneg_right (by linarith : G.width ≤ 2 * n * mass γ) (mul_nonneg w.le (exc_nonneg (G.Γ A) (M ⊔ G.K γ)))]

theorem eventually_h1 [C.Wide] [C.Flat] (f : C.Fin α) (p : 0 < a) : ∀ᶠ W : ℝ in atTop, ∀ G : Factor C, G.width = W → W * h1 ⊥ (G.K α) (W / 2) ≤ a := by
  obtain ⟨b, lt, n⟩ := (((Rules.Square.Flat.out f one_pos).eventually (lt_mem_nhds (sub_lt_self (C.E α) p))).and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (mass α + 1), eventually_ge_atTop (2 * (comass α + b))] with W l l' G e
  subst e
  have d := G.defect_eq f.1 (a := G.width - mass α) (by linarith) (by linarith) (G.width / 2 - comass α)
  have h := (G.bundle_kernel_inf_truncation f le_rfl).2
  simp only [add_sub_cancel, G.T_width, inf_top_eq] at d h
  rw [max_eq_left (by linarith)] at h
  linarith [Rules.Square.defect_mono (C := C) f.1 zero_le_one n (b := G.width - mass α) (b' := G.width / 2 - comass α) (by linarith) (by linarith)]

end

variable [Sheaves L] [Places L] (P : Plane L Z)

theorem excess_le_of_fills {F G : Factor P.c.square} (d : Disjoint G.sites F.sites) (e : G.width = F.width) (f : P.Fin α) (g : P.Fin γ) (g' : P.Fin γ')
    (h : ∀ z u, 0 < α z → 0 < γ u → α z + γ u / Z.exp z ≤ γ' (z * u)) (m : mass γ < F.width / 2) (m' : mass γ' ∈ Ioc 0 (F.width / 2))
    (k : Fills G A M a) (l : M ≤ F.Γ B) (l' : G.K α ≤ B) :
    F.width * (F.width * exc (G.Γ A) (F.Γ B ⊔ F.K γ)) ≤ 2 * mass γ' * a + F.width * h1 ⊥ (G.K α) (F.width / 2) := by
  have t := Cross.tower d .zero g g.profile g' f (zero_add γ).ge (P.fits_adj f.1.nonneg g.1.nonneg g'.1.nonneg h) m
  rw [F.K_zero, inf_top_eq] at t
  have s := k.width_mul_width_mul_exc_le g'.profile m'.1 (e ▸ m'.2)
  rw [e] at s
  have r : exc (G.Γ A) (F.Γ B ⊔ F.K γ) ≤ exc (G.Γ A) (M ⊔ G.K γ') + exc (G.K γ') (F.Γ (G.K α) ⊔ F.K γ) := by
    refine (excess_triangle₄ _ (M ⊔ G.K γ') _).trans (add_le_add le_rfl ((excess_sup_le₂ ..).trans ?_))
    rw [excess_eq_zero₂.2 (le_sup_of_le_left l), zero_add]; exact excess_mono₃ le_rfl (sup_le_sup_right (F.Γ_mono l') _)
  have w := F.width_pos.le
  linarith [mul_le_mul_of_nonneg_left t w, mul_le_mul_of_nonneg_left r (mul_nonneg w w)]

end FiniteCoverTheory.Cost.Exchange
