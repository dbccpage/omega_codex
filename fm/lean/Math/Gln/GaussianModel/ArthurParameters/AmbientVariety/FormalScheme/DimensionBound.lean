import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.CanonicalWeights
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.InvariantForms

noncomputable section

namespace ArthurParameters.Ambient.Setup

open RamanujanBound Legs Legs.Gauge Display

variable {𝔖 : Setup} {S : Type} {A : Affine 𝔖.k 𝔖.F.p S} {x : 𝔖.Display 𝔖.k} {j : ℕ}

@[irreducible] def ofMark : Marked 𝔖.kind → 𝔖.Display 𝔖.k := Function.surjInv mark_surjective

theorem mark_ofMark (m : Marked 𝔖.kind) : (ofMark m).mark = m := by rw [ofMark]; exact Function.surjInv_eq ..
@[simp] theorem ofMark_mark : ofMark x.mark = x := mark_injective (mark_ofMark _)

theorem eqn_mem {m : S → Marked 𝔖.kind} (h : Family A m) (j : ℕ) :
    (fun s => 𝔖.eqn (ofMark (m s)).window j) ∈ A.ring ∧ (fun s => (ofMark (m s)).window.unit.1) ∈ A.ring := by
  have f : ∀ m : Marked 𝔖.kind, 𝔖.Fits (ofMark m).window m.x m.y := mark_surjective.forall.2 fun x => by rw [ofMark_mark]; exact x.fits
  obtain ⟨W, e⟩ := exists_window h.x h.y (fun s _ => f (m s)) fun s _ => (congrArg _ (m s).left.2).trans (m s).pair.level_lower
  simp only [← e, 𝔖.eqn_map, Window.unit_map]
  exact ⟨(𝔖.eqn W j).2, W.unit.1.2⟩

variable (𝔖) in
def deep (j : ℕ) : Set (Pair 𝔖.kind) := {z | ∀ x : 𝔖.Display 𝔖.k, z = x.pair → ∀ i < j, 𝔖.eqn x.window i = 0}

theorem mem_deep {m : Marked 𝔖.kind} : m.pair ∈ 𝔖.deep j ↔ ∀ i < j, 𝔖.eqn (ofMark m).window i = 0 := by
  obtain ⟨x, rfl⟩ := mark_surjective m
  rw [ofMark_mark]
  refine ⟨fun h => h x rfl, fun z y e i l => ?_⟩
  obtain ⟨h, rfl⟩ := pair_eq_iff.1 e
  rw [window_smul, eqn_smul_eq h fun _ m => z _ (m.trans l), z i l, mul_zero]

theorem closed_deep (j : ℕ) : Pair.Closed (𝔖.deep j) := fun h s p n => by
  obtain ⟨f, r, m, ne, e, h⟩ := h.exists_family p
  simp only [Set.mem_preimage, ← e, mem_deep] at n ⊢
  obtain ⟨i, l, n⟩ := not_forall₂.1 n
  obtain ⟨N, r⟩ := (eqn_mem h i).1
  exact ⟨_, r, mul_ne_zero (pow_ne_zero _ ne) n, fun _ _ z => mul_eq_zero_of_right _ (z i l)⟩

variable (𝔖) in
def hasseForm (j : ℕ) (m : Marked 𝔖.kind) : 𝔖.k := 𝔖.eqn (ofMark m).window j ^ 𝔖.turn * ((ofMark m).factor ^ 𝔖.weight j)⁻¹

theorem isForm_hasse (j : ℕ) : Pair.IsForm (𝔖.deep j) (𝔖.weight j * 𝔖.low) (𝔖.weight j * 𝔖.high) (𝔖.hasseForm j) where
  regular h _ := mul_mem (pow_mem (eqn_mem h j).1 _) (Affine.inv_mem (pow_mem (pow_mem (eqn_mem h j).2 _) _) (by simp [factor_ne_zero]))
  weight m m' u v t e a b := by
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (mark_surjective m) (mark_surjective m')
    obtain ⟨h, rfl⟩ := pair_eq_iff.1 e.symm
    rw [mem_deep, ofMark_mark] at t
    rw [(eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (factor_ne_zero _))).2 (x.factor_smul h a b _)]
    have := x.factor_ne_zero
    simp only [hasseForm, ofMark_mark, window_smul, eqn_smul_eq h t]; field_simp; ring

theorem Base.parameters (𝔅 : 𝔖.Base) :
    ∃ j > 0, ∃ f : Fin (𝔖.r + 1) → 𝔅.L.X.A, (∀ i, f i ∈ 𝔅.L.X.deg ((j : ℕ) • 𝔅.L.H)) ∧ ∀ m, ∃ i, 𝔅.L.val (f i) m ≠ 0 := by
  have (i : ℕ) : ∃ j > 0, ∃ f ∈ 𝔅.L.X.deg ((j : ℕ) • 𝔅.L.H), ∀ m, m.pair ∈ 𝔖.deep i → 𝔖.eqn (ofMark m).window i ≠ 0 → 𝔅.L.val f m ≠ 0 := by
    have p := 𝔖.weight_pos i
    obtain ⟨e, g, w, v⟩ := (isForm_hasse i).exists_modular 𝔅.Γ (by nlinarith [𝔖.low_lt.1]) (by nlinarith [𝔖.low_lt.2]) (closed_deep i) fun γ _ m => by
      obtain ⟨x, rfl⟩ := mark_surjective m
      simp only [mem_deep, hasseForm, ← mark_sl, ofMark_mark]; exact fun h => ⟨h, rfl⟩
    obtain ⟨l, f, d, u⟩ := 𝔅.L.exists_val (Nat.mul_pos (pow_pos 𝔖.F.p_pos e) p) (w.pow 𝔅.L.d).of_eq fun γ i m => by simp [w.2 γ i]
    exact ⟨_, by simp [p, 𝔖.F.p_pos], f, d, fun m t n => by simp [u, v m t, hasseForm, n, factor_ne_zero]⟩
  choose j p f d n using this
  choose l e using fun i => Finset.dvd_prod_of_mem (fun i : Fin (𝔖.r + 1) => j (i + 𝔖.c)) (Finset.mem_univ i)
  refine ⟨∏ i : Fin (𝔖.r + 1), j (i + 𝔖.c), Finset.prod_pos fun _ _ => p _, fun i => f (i + 𝔖.c) ^ l i,
    fun i => by rw [e i, mul_nsmul]; exact 𝔅.L.X.pow_mem (d _) _, fun m => ?_⟩
  obtain ⟨a, le, z⟩ := 𝔖.exists_ne (ofMark m).window
  obtain ⟨b, l, z⟩ := exists_minimal_le_of_wellFoundedLT (𝔖.eqn (ofMark m).window · ≠ 0) a z
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (mt ((ofMark m).short (.id _ _) b) z.1))
  exact ⟨⟨i, by omega⟩, by rw [map_pow]; exact pow_ne_zero _ (n _ m (mem_deep.2 fun _ l => not_not.1 (z.not_prop_of_lt l)) z.1)⟩

end ArthurParameters.Ambient.Setup
