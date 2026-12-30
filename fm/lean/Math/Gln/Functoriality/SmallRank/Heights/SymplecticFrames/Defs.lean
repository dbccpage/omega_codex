import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}
abbrev Rows (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n ⊕ Fin n) F
def IsInt {κ : Type} (x : κ → F) : Prop := ∀ j, ∃ a : 𝓞 F, (a : F) = x j
def LocInt {κ : Type} (v : Pl F) (x : κ → F) : Prop := ∀ j, CellEstimates.finitePlaceAbs₂ v (x j) ≤ 1
def Prim (v : Pl F) (R : Rows F n) : Prop := ∀ y, LocInt v (y ᵥ* R) ↔ LocInt v y
def RowsHeight (R : Rows F n) : ℝ :=
  ∏ w : InfinitePlace F, ⨆ σ : Fin n → Fin n ⊕ Fin n, w (R.submatrix id σ).det
theorem hH_eq_HR_toRows (g : Mat n F) : hH g = RowsHeight g.toRows₂ := rfl
def Red (C : ℝ) (R : Rows F n) : Prop := 1 ≤ C * RowsHeight R ∧ ∀ w : InfinitePlace F,
  (∀ i j, w (R i j) ≤ C * RowsHeight R) ∧ ∀ u : Fin n → ℝ, ‖u‖ ≤ C * ‖u ᵥ* R.map (re w)‖
def HasBoundedIndex (e : ℕ) (R : Rows F n) : Prop :=
  (∀ i, IsInt (R i)) ∧ ∀ y, IsInt (y ᵥ* R) → IsInt ((e : F) • y)

def StCore (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) : Prop :=
  ∃ (e : ℕ) (C : ℝ), 1 ≤ e ∧ 0 ≤ C ∧ ∀ R : Rows F n, (∀ y, y ᵥ* R = 0 → y = 0) →
    ∃ a : GL (Fin n) F, HasBoundedIndex e (a.val * R) ∧ Red C (a.val * R)
def StClasses (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F))
    (n : ℕ) : Prop :=
  ∀ e : ℕ, 1 ≤ e → ∃ (ι : Type) (_ : Finite ι) (δ : ι → GL (Fin n) F)
    (cls : ι → Pl F → GL (Fin n) F), (∀ i, {v | cls i v ≠ 1}.Finite) ∧
    (∀ i, ∀ v ∈ S0, cls i v = 1) ∧ ∀ R : Rows F n, HasBoundedIndex e R →
      ∃ i, ∀ v, Prim v ((cls i v).valᵀ * ((δ i).val * R))
def StFrame (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) : Prop :=
  ∀ g ∈ Sp n F, ∀ (c : GL (Fin n) F) (v : Pl F), Prim v (c.valᵀ * g.toRows₂) →
    ∃ (b : Matrix (Fin n) (Fin n) F) (k : Mat n F), b.IsSymm ∧ InLocalMaxCompactSp (k.map (toV v)) ∧
      g = siegelUnipotentMatrix b * siegelLeviBlockMatrix c * k
end Fr
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {κ : Type} [Fintype κ]

def ev (x : κ → F) : InfinitePlace F → κ → ℝ := fun w j => re w (x j)
theorem ev_sub (x y : κ → F) : ev (x - y) = ev x - ev y := by ext w j; simp [ev]
theorem IsInt.sub1 {x y : κ → F} (hx : IsInt x) (hy : IsInt y) : IsInt (x - y) := fun j => by
  obtain ⟨a, ha⟩ := hx j
  obtain ⟨b, hb⟩ := hy j
  exact ⟨a - b, by simp [← ha, ← hb]⟩
theorem IsInt.nsmul1 {x : κ → F} (hx : IsInt x) (q : ℕ) : IsInt ((q : F) • x) := fun j => by
  obtain ⟨a, ha⟩ := hx j
  exact ⟨q * a, by simp [← ha]⟩
theorem IsInt.vecMul1 {l : Type} {x : κ → F} (hx : IsInt x) {R : Matrix κ l F}
    (hR : ∀ i, IsInt (R i)) : IsInt (x ᵥ* R) := fun j => by
  choose a ha using hx
  choose b hb using hR
  refine ⟨∑ i, a i * b i j, ?_⟩
  simp [Matrix.vecMul, dotProduct, ← ha, ← hb]
theorem abs_apply_apply_le_pi_norm (u : InfinitePlace F → κ → ℝ) (w : InfinitePlace F) (j : κ) :
    |u w j| ≤ ‖u‖ := (norm_le_pi_norm (u w) j).trans (norm_le_pi_norm u w)
theorem pi_pi_norm_le_of_abs_le {u : InfinitePlace F → κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ w j, |u w j| ≤ c) :
    ‖u‖ ≤ c := (pi_norm_le_iff_of_nonneg hc).2 fun w => (pi_norm_le_iff_of_nonneg hc).2 (h w)
theorem IsInt.one_le {x : κ → F} (hx : IsInt x) (h0 : x ≠ 0) : 1 ≤ ‖ev x‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  obtain ⟨a, ha⟩ := hx j
  have ha0 : a ≠ 0 := by rintro rfl; exact hj (by simpa using ha.symm)
  obtain ⟨σ, hσ⟩ := CellEstimates.exists_one_le_abs ha0
  refine le_trans ?_ (abs_apply_apply_le_pi_norm (ev x) ((plE F).symm σ) j)
  rwa [ev, re_symm, ← ha]

theorem near_int (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (κ : Type) [Fintype κ] :
    ∃ C : ℝ, ∀ u : InfinitePlace F → κ → ℝ, ∃ z : κ → F, IsInt z ∧ ‖u - ev z‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := CellEstimates.exists_near_int (F := F)
  refine ⟨C, fun u => ?_⟩
  choose a ha using fun j => h fun σ => u ((plE F).symm σ) j
  refine ⟨fun j => a j, fun j => ⟨a j, rfl⟩, pi_pi_norm_le_of_abs_le (by linarith) fun w j => ?_⟩
  have := ha j (re w)
  rw [symm_re, abs_sub_comm] at this
  exact this

theorem dirichlet (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (κ : Type) [Fintype κ]
    {ε : ℝ} (hε : 0 < ε) : ∃ Q : ℕ, ∀ u : InfinitePlace F → κ → ℝ, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧
      ∃ z : κ → F, IsInt z ∧ ‖(q : ℝ) • u - ev z‖ ≤ ε := by
  classical
  obtain ⟨C, hC⟩ := near_int F κ
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : InfinitePlace F → κ → ℝ) C).totallyBounded (ε / 2) (half_pos hε)
  refine ⟨ht.toFinset.card, fun u => ?_⟩
  choose z hz hz' using fun j : ℕ => hC ((j : ℝ) • u)
  have : ∀ j : ℕ, ∃ y ∈ t, ‖(j : ℝ) • u - ev (z j) - y‖ < ε / 2 := fun j => by
    have := hcov (mem_closedBall_zero_iff.2 (hz' j))
    simpa [dist_eq_norm] using this
  choose f hf hf' using this
  have key : ∀ i j : ℕ, i < j → j ≤ ht.toFinset.card → f i = f j → ∃ q : ℕ, 1 ≤ q ∧
      q ≤ ht.toFinset.card ∧ ∃ z : κ → F, IsInt z ∧ ‖(q : ℝ) • u - ev z‖ ≤ ε := by
    intro i j hij hj e
    refine ⟨j - i, by omega, by omega, z j - z i, (hz j).sub1 (hz i), ?_⟩
    have e2 : ((j - i : ℕ) : ℝ) • u - ev (z j - z i) =
        ((j : ℝ) • u - ev (z j) - f j) - ((i : ℝ) • u - ev (z i) - f i) := by
      rw [Nat.cast_sub hij.le, sub_smul, ev_sub, e]; abel
    rw [e2]
    linarith [norm_sub_le ((j : ℝ) • u - ev (z j) - f j) ((i : ℝ) • u - ev (z i) - f i), hf' i, hf' j]
  obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (ht.toFinset.card + 1)) (t := ht.toFinset) (f := f) (by simp)
    (fun j _ => by simpa using hf j)
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (by omega) e
  · exact key j i h (by omega) e.symm
end Fr
end AdelicSymplecticBasics
end
end
