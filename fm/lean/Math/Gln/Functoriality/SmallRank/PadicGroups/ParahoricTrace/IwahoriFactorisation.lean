import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeIsomorphisms
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

def lowerColumnMatrix (y : Fin N → Ew E w) : Matrix (Fin N) (Fin N) (Ew E w) :=
  Matrix.of fun i j => if j = 0 ∧ i ≠ 0 then y i else 0
def upperRowMatrix (x : Fin N → Ew E w) : Matrix (Fin N) (Fin N) (Ew E w) :=
  Matrix.of fun i j => if i = 0 ∧ j ≠ 0 then x j else 0

theorem lowerColumnMatrix_mul_eq_zero (y y' : Fin N → Ew E w) : lowerColumnMatrix y * lowerColumnMatrix y' = 0 := by
  refine Matrix.ext fun i j => ?_
  simp only [mul_apply, lowerColumnMatrix, of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

theorem upperRowMatrix_mul_eq_zero (x x' : Fin N → Ew E w) : upperRowMatrix x * upperRowMatrix x' = 0 := by
  refine Matrix.ext fun i j => ?_
  simp only [mul_apply, upperRowMatrix, of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk]

theorem lowerColumnMatrix_add (y y' : Fin N → Ew E w) : lowerColumnMatrix (y + y') = lowerColumnMatrix y + lowerColumnMatrix y' := by
  refine Matrix.ext fun i j => ?_; simp only [lowerColumnMatrix, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

theorem upperRowMatrix_add (x x' : Fin N → Ew E w) : upperRowMatrix (x + x') = upperRowMatrix x + upperRowMatrix x' := by
  refine Matrix.ext fun i j => ?_; simp only [upperRowMatrix, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

theorem lowerColumnMatrix_neg (y : Fin N → Ew E w) : lowerColumnMatrix (-y) = -lowerColumnMatrix y := by
  refine Matrix.ext fun i j => ?_; simp only [lowerColumnMatrix, of_apply, Matrix.neg_apply, Pi.neg_apply]; split_ifs <;> simp

theorem upperRowMatrix_neg (x : Fin N → Ew E w) : upperRowMatrix (-x) = -upperRowMatrix x := by
  refine Matrix.ext fun i j => ?_; simp only [upperRowMatrix, of_apply, Matrix.neg_apply, Pi.neg_apply]; split_ifs <;> simp

def nbar (y : Fin N → Ew E w) : GLw w N :=
  ⟨1 + lowerColumnMatrix y, 1 - lowerColumnMatrix y, by rw [add_mul, one_mul, mul_sub, mul_one, lowerColumnMatrix_mul_eq_zero]; abel,
    by rw [sub_mul, one_mul, mul_add, mul_one, lowerColumnMatrix_mul_eq_zero]; abel⟩
def upperUnipotentUnit (x : Fin N → Ew E w) : GLw w N :=
  ⟨1 + upperRowMatrix x, 1 - upperRowMatrix x, by rw [add_mul, one_mul, mul_sub, mul_one, upperRowMatrix_mul_eq_zero]; abel,
    by rw [sub_mul, one_mul, mul_add, mul_one, upperRowMatrix_mul_eq_zero]; abel⟩

theorem nbar_val (y : Fin N → Ew E w) : (nbar y).val = 1 + lowerColumnMatrix y := rfl
theorem upperUnipotent_val (x : Fin N → Ew E w) : (upperUnipotentUnit x).val = 1 + upperRowMatrix x := rfl

theorem nbar_add (y y' : Fin N → Ew E w) : nbar (y + y') = nbar y * nbar y' := Units.ext (by
  simp only [nbar_val, Units.val_mul, lowerColumnMatrix_add, add_mul, one_mul, mul_add, mul_one, lowerColumnMatrix_mul_eq_zero]; abel)
theorem upperUnipotent_add (x x' : Fin N → Ew E w) : upperUnipotentUnit (x + x') = upperUnipotentUnit x * upperUnipotentUnit x' := Units.ext (by
  simp only [upperUnipotent_val, Units.val_mul, upperRowMatrix_add, add_mul, one_mul, mul_add, mul_one, upperRowMatrix_mul_eq_zero]; abel)
theorem nbar_zero : nbar (0 : Fin N → Ew E w) = 1 := Units.ext (by
  refine Matrix.ext fun i j => ?_; simp [nbar_val, lowerColumnMatrix])
theorem upperUnipotent_zero₃ : upperUnipotentUnit (0 : Fin N → Ew E w) = 1 := Units.ext (by
  refine Matrix.ext fun i j => ?_; simp [upperUnipotent_val, upperRowMatrix])
theorem nbar_neg (y : Fin N → Ew E w) : nbar (-y) = (nbar y)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← nbar_add, neg_add_cancel, nbar_zero])
theorem upperUnipotent_neg (x : Fin N → Ew E w) : upperUnipotentUnit (-x) = (upperUnipotentUnit x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← upperUnipotent_add, neg_add_cancel, upperUnipotent_zero₃])

theorem nbar_apply (y : Fin N → Ew E w) (i j : Fin N) :
    (nbar y).val i j = (if i = j then 1 else 0) + (if j = 0 ∧ i ≠ 0 then y i else 0) := by
  simp [nbar_val, lowerColumnMatrix, one_apply]
theorem upperUnipotent_apply (x : Fin N → Ew E w) (i j : Fin N) :
    (upperUnipotentUnit x).val i j = (if i = j then 1 else 0) + (if i = 0 ∧ j ≠ 0 then x j else 0) := by
  simp [upperUnipotent_val, upperRowMatrix, one_apply]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem integralMatrix_mul₅ {A B : Matrix (Fin N) (Fin N) (Ew E w)} (hA : IsIntegralLocalMatrix₂ A) (hB : IsIntegralLocalMatrix₂ B) : IsIntegralLocalMatrix₂ (A * B) := by
  intro i j
  rw [mul_apply]
  refine le_trans (Valuation.map_sum_le _ fun k _ => ?_) le_rfl
  rw [map_mul]; exact mul_le_one' (hA i k) (hB k j)

theorem integralMatrix_one₂ : IsIntegralLocalMatrix₂ (1 : Matrix (Fin N) (Fin N) (Ew E w)) := fun i j => by
  rw [one_apply]; split_ifs <;> simp

def IsInParahoric (g : GLw w N) : Prop := g ∈ IntegralGLSet w N ∧ ∀ i : Fin N, i ≠ 0 → Valued.v (g.val i 0) < 1

theorem IsInParahoric.mul {g h : GLw w N} (hg : IsInParahoric g) (hh : IsInParahoric h) : IsInParahoric (g * h) := by
  refine ⟨⟨?_, ?_⟩, fun i hi => ?_⟩
  · rw [Units.val_mul]; exact integralMatrix_mul₅ hg.1.1 hh.1.1
  · rw [_root_.mul_inv_rev, Units.val_mul]; exact integralMatrix_mul₅ hh.1.2 hg.1.2
  · rw [Units.val_mul, mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [map_mul]
    by_cases hk : k = 0
    · subst hk
      exact mul_lt_one_of_lt_of_le (hg.2 i hi) (hh.1.1 0 0)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg.1.1 i k)) (hh.2 k hk)

theorem IsInParahoric.v00 {g : GLw w N} (hg : IsInParahoric g) : Valued.v (g.val 0 0) = 1 := by
  refine le_antisymm (hg.1.1 0 0) (not_lt.1 fun h => ?_)
  have e : ((g⁻¹).val * g.val) 0 0 = 1 := by rw [← Units.val_mul, inv_mul_cancel]; simp
  rw [mul_apply] at e
  have : Valued.v (∑ k, (g⁻¹).val 0 k * g.val k 0) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [map_mul]
    by_cases hk : k = 0
    · subst hk; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg.1.2 0 0)) h
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg.1.2 0 k)) (hg.2 k hk)
  rw [e, map_one] at this
  exact lt_irrefl _ this

theorem entry_zero_zero_ne_zero_of_parahoric {g : GLw w N} (hg : IsInParahoric g) : g.val 0 0 ≠ 0 := fun h => by
  have := hg.v00; rw [h, map_zero] at this; exact zero_ne_one this

theorem IsInParahoric.fac {g : GLw w N} (hg : IsInParahoric g) : ∃ y : Fin N → Ew E w, (∀ i, Valued.v (y i) < 1) ∧ ∃ p : GLw w N,
    p ∈ IntegralGLSet w N ∧ (∀ i : Fin N, i ≠ 0 → p.val i 0 = 0) ∧ g = nbar y * p := by
  let y : Fin N → Ew E w := fun i => if i = 0 then 0 else g.val i 0 / g.val 0 0
  have hy : ∀ i, Valued.v (y i) < 1 := fun i => by
    by_cases hi : i = 0
    · simp [y, hi]
    · simp only [y, hi, if_false, map_div₀, hg.v00, div_one]; exact hg.2 i hi
  have hint : ∀ z : Fin N → Ew E w, (∀ i, Valued.v (z i) ≤ 1) → IsIntegralLocalMatrix₂ (nbar z).val := fun z hz i j => by
    rw [nbar_apply]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> split_ifs <;> simp [hz]
  refine ⟨y, hy, nbar (-y) * g, ⟨?_, ?_⟩, fun i hi => ?_, ?_⟩
  · rw [Units.val_mul]
    exact integralMatrix_mul₅ (hint _ fun i => by simpa using (hy i).le) hg.1.1
  · rw [_root_.mul_inv_rev, Units.val_mul, nbar_neg, inv_inv]
    exact integralMatrix_mul₅ hg.1.2 (hint _ fun i => (hy i).le)
  · rw [Units.val_mul, nbar_val, add_mul, one_mul, Matrix.add_apply, mul_apply, Finset.sum_eq_single (0 : Fin N)]
    · simp only [lowerColumnMatrix, of_apply, y, Pi.neg_apply, hi, if_false]
      rw [if_pos ⟨trivial, hi⟩]
      field_simp [entry_zero_zero_ne_zero_of_parahoric hg]
      ring
    · intro k _ hk0; simp [lowerColumnMatrix, hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [← mul_assoc, ← nbar_add, add_neg_cancel, nbar_zero, one_mul]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem inv_mem_integralGLSet {g : GLw w N} (hg : g ∈ IntegralGLSet w N) : g⁻¹ ∈ IntegralGLSet w N := ⟨hg.2, by rw [inv_inv]; exact hg.1⟩
theorem mul_mem_integralGLSet {g h : GLw w N} (hg : g ∈ IntegralGLSet w N) (hh : h ∈ IntegralGLSet w N) : g * h ∈ IntegralGLSet w N :=
  ⟨by rw [Units.val_mul]; exact integralMatrix_mul₅ hg.1 hh.1, by
    rw [_root_.mul_inv_rev, Units.val_mul]; exact integralMatrix_mul₅ hh.2 hg.2⟩

def nu (N : ℕ) [NeZero N] : Fin N → ℤ := fun a => if a = 0 then 1 else 0

theorem nu_lt {a b : Fin N} : nu N a < nu N b ↔ a ≠ 0 ∧ b = 0 := by
  unfold nu; split_ifs <;> simp_all

theorem mem_par {p : GLw w N} : p ∈ LocalHarmonicAnalysis.Jac.weightParabolicGL w (nu N) ↔ ∀ i : Fin N, i ≠ 0 → p.val i 0 = 0 :=
  ⟨fun h i hi => h i 0 (nu_lt.2 ⟨hi, rfl⟩), fun h a b e => by
    obtain ⟨ha, rfl⟩ := nu_lt.1 e; exact h a ha⟩

theorem IsInParahoric.inv {g : GLw w N} (hg : IsInParahoric g) : IsInParahoric g⁻¹ := by
  obtain ⟨y, hy, p, hp, hp0, rfl⟩ := hg.fac
  have hpi : IsInParahoric p⁻¹ := ⟨inv_mem_integralGLSet hp, fun i hi => by
    rw [mem_par.1 (inv_mem (mem_par.2 hp0)) i hi, map_zero]; exact zero_lt_one⟩
  have hn : IsInParahoric (nbar (-y)) := by
    refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun i hi => ?_⟩
    · rw [nbar_apply]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> split_ifs <;> simp [(hy _).le]
    · rw [← nbar_neg, neg_neg, nbar_apply]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> split_ifs <;> simp [(hy _).le]
    · rw [nbar_apply, if_neg hi, if_pos ⟨rfl, hi⟩, zero_add, Pi.neg_apply, Valuation.map_neg]; exact hy i
  rw [_root_.mul_inv_rev, ← nbar_neg]
  exact hpi.mul hn

def KPs : Subgroup (GLw w N) where
  carrier := {g | IsInParahoric g}
  mul_mem' := IsInParahoric.mul
  one_mem' := ⟨⟨by simpa using integralMatrix_one₂, by simpa using integralMatrix_one₂⟩, fun i hi => by simp [one_apply, hi]⟩
  inv_mem' := IsInParahoric.inv

theorem localParahoric_eq_subgroup : KPw w N = KPs := Subgroup.closure_eq (KPs (w := w) (N := N))

theorem mem_localParahoric_iff {g : GLw w N} : g ∈ KPw w N ↔ IsInParahoric g := by rw [localParahoric_eq_subgroup]; rfl

theorem localParahoric_le_integral : KPw w N ≤ KOs w N := fun g h => by
  rw [LocalHeckeLift.mem_kos]; exact (mem_localParahoric_iff.1 h).1

def Nbg : Subgroup (GLw w N) where
  carrier := Set.range nbar
  mul_mem' := by rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩; exact ⟨y + y', nbar_add y y'⟩
  one_mem' := ⟨0, nbar_zero⟩
  inv_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨-y, nbar_neg y⟩
def Nug : Subgroup (GLw w N) where
  carrier := Set.range upperUnipotentUnit
  mul_mem' := by rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩; exact ⟨y + y', upperUnipotent_add y y'⟩
  one_mem' := ⟨0, upperUnipotent_zero₃⟩
  inv_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨-y, upperUnipotent_neg y⟩
def LowerUnipotentParahoric : Subgroup (GLw w N) := Nbg ⊓ KPw w N
def NOg : Subgroup (GLw w N) := Nug ⊓ KOs w N
def KMg : Subgroup (GLw w N) := Mw w N ⊓ KOs w N

theorem lowerUnipotent_parahoric_of_valuation_lt_one {y : Fin N → Ew E w} (hy : ∀ i, i ≠ 0 → Valued.v (y i) < 1) : IsInParahoric (nbar y) := by
  have h1 : ∀ z : Fin N → Ew E w, (∀ i, i ≠ 0 → Valued.v (z i) < 1) → IsIntegralLocalMatrix₂ (nbar z).val := fun z hz i j => by
    rw [nbar_apply]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs with h
      · exact (hz i h.2).le
      · simp
  refine ⟨⟨h1 y hy, ?_⟩, fun i hi => ?_⟩
  · rw [← nbar_neg]; exact h1 _ fun i hi => by rw [Pi.neg_apply, Valuation.map_neg]; exact hy i hi
  · rw [nbar_apply, if_neg hi, if_pos ⟨rfl, hi⟩, zero_add]; exact hy i hi

theorem mem_lowerUnipotentParahoric_iff {g : GLw w N} : g ∈ LowerUnipotentParahoric ↔ ∃ y : Fin N → Ew E w, (∀ i, i ≠ 0 → Valued.v (y i) < 1) ∧ g = nbar y := by
  constructor
  · rintro ⟨⟨y, rfl⟩, h⟩
    refine ⟨y, fun i hi => ?_, rfl⟩
    have := (mem_localParahoric_iff.1 h).2 i hi
    rwa [nbar_apply, if_neg hi, if_pos ⟨rfl, hi⟩, zero_add] at this
  · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, rfl⟩, mem_localParahoric_iff.2 (lowerUnipotent_parahoric_of_valuation_lt_one hy)⟩

theorem Qg_le_subgroup : LowerUnipotentParahoric (w := w) (N := N) ≤ KPw w N := inf_le_right

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem nu_ne {a b : Fin N} : nu N a ≠ nu N b ↔ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by
  unfold nu; split_ifs <;> simp_all

theorem localLevi_eq_levGL : Mw w N = LocalHarmonicAnalysis.Jac.weightLeviGL w (nu N) := by
  have : {g : GLw w N | ∀ i : Fin N, i ≠ 0 → g.val i 0 = 0 ∧ g.val 0 i = 0} =
      (LocalHarmonicAnalysis.Jac.weightLeviGL w (nu N) : Set (GLw w N)) := by
    ext g
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, LocalHarmonicAnalysis.Jac.mem_weightLeviGL, nu_ne]
    constructor
    · rintro h a b (⟨rfl, hb⟩ | ⟨ha, rfl⟩)
      exacts [(h b hb).2, (h a ha).1]
    · intro h i hi; exact ⟨h i 0 (Or.inr ⟨hi, rfl⟩), h 0 i (Or.inl ⟨rfl, hi⟩)⟩
  unfold Mw; rw [this, Subgroup.closure_eq]

theorem mem_localLevi_iff {g : GLw w N} : g ∈ Mw w N ↔ ∀ i : Fin N, i ≠ 0 → g.val i 0 = 0 ∧ g.val 0 i = 0 := by
  rw [localLevi_eq_levGL, LocalHarmonicAnalysis.Jac.mem_weightLeviGL]
  constructor
  · intro h i hi; exact ⟨h i 0 (nu_ne.2 (Or.inr ⟨hi, rfl⟩)), h 0 i (nu_ne.2 (Or.inl ⟨rfl, hi⟩))⟩
  · intro h a b e
    rcases nu_ne.1 e with ⟨rfl, hb⟩ | ⟨ha, rfl⟩
    exacts [(h b hb).2, (h a ha).1]

theorem integralMatrix_upperUnipotent {x : Fin N → Ew E w} (hx : ∀ j, j ≠ 0 → Valued.v (x j) ≤ 1) : IsIntegralLocalMatrix₂ (upperUnipotentUnit x).val := fun i j => by
  rw [upperUnipotent_apply]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · split_ifs <;> simp
  · split_ifs with h
    · exact hx j h.2
    · simp

theorem nup_mem_KO {x : Fin N → Ew E w} (hx : ∀ j, j ≠ 0 → Valued.v (x j) ≤ 1) : upperUnipotentUnit x ∈ IntegralGLSet w N :=
  ⟨integralMatrix_upperUnipotent hx, by rw [← upperUnipotent_neg]; exact integralMatrix_upperUnipotent fun j hj => by rw [Pi.neg_apply, Valuation.map_neg]; exact hx j hj⟩

theorem integral_parabolic_decomposition {p : GLw w N} (hp : p ∈ IntegralGLSet w N) (h0 : ∀ i : Fin N, i ≠ 0 → p.val i 0 = 0) :
    ∃ l ∈ KMg (w := w) (N := N), ∃ x : Fin N → Ew E w, (∀ j, j ≠ 0 → Valued.v (x j) ≤ 1) ∧ p = l * upperUnipotentUnit x := by
  have hs : IsInParahoric p := ⟨hp, fun i hi => by rw [h0 i hi, map_zero]; exact zero_lt_one⟩
  let x : Fin N → Ew E w := fun j => if j = 0 then 0 else p.val 0 j / p.val 0 0
  have hx : ∀ j, j ≠ 0 → Valued.v (x j) ≤ 1 := fun j hj => by
    simp only [x, hj, if_false, map_div₀, hs.v00, div_one]; exact hp.1 0 j
  have hx' : ∀ j, j ≠ 0 → Valued.v ((-x) j) ≤ 1 := fun j hj => by
    rw [Pi.neg_apply, Valuation.map_neg]; exact hx j hj
  refine ⟨p * upperUnipotentUnit (-x), ⟨mem_localLevi_iff.2 fun i hi => ⟨?_, ?_⟩, ?_⟩, x, hx, ?_⟩
  · rw [Units.val_mul, upperUnipotent_val, mul_add, mul_one, Matrix.add_apply, mul_apply, h0 i hi, zero_add]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [upperRowMatrix]
  · rw [Units.val_mul, upperUnipotent_val, mul_add, mul_one, Matrix.add_apply, mul_apply, Finset.sum_eq_single (0 : Fin N)]
    · simp only [upperRowMatrix, of_apply, hi, Ne, not_false_eq_true, and_true, if_true, x, Pi.neg_apply, if_false]
      field_simp [entry_zero_zero_ne_zero_of_parahoric hs]; ring
    · intro k _ hk; simp [upperRowMatrix, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact (LocalHeckeLift.mem_kos _).2 (mul_mem_integralGLSet hp (nup_mem_KO hx'))
  · rw [mul_assoc, ← upperUnipotent_add, neg_add_cancel, upperUnipotent_zero₃, mul_one]

theorem integralLevi_le : KMg (w := w) (N := N) ≤ KPw w N := fun l hl => by
  refine mem_localParahoric_iff.2 ⟨(LocalHeckeLift.mem_kos l).1 hl.2, fun i hi => ?_⟩
  rw [(mem_localLevi_iff.1 hl.1 i hi).1, map_zero]; exact zero_lt_one

theorem integralUpperUnipotent_le : NOg (w := w) (N := N) ≤ KPw w N := by
  rintro _ ⟨⟨x, rfl⟩, h⟩
  refine mem_localParahoric_iff.2 ⟨(LocalHeckeLift.mem_kos _).1 h, fun i hi => ?_⟩
  rw [upperUnipotent_apply, if_neg hi, if_neg (fun h => hi h.1), add_zero, map_zero]; exact zero_lt_one

theorem upperUnipotent_mem_integralUpperUnipotent {x : Fin N → Ew E w} (hx : ∀ j, j ≠ 0 → Valued.v (x j) ≤ 1) : upperUnipotentUnit x ∈ NOg (w := w) (N := N) :=
  ⟨⟨x, rfl⟩, (LocalHeckeLift.mem_kos _).2 (nup_mem_KO hx)⟩

theorem iwahori_factorisation₂ {g : GLw w N} (hg : g ∈ KPw w N) :
    ∃ q ∈ LowerUnipotentParahoric (w := w) (N := N), ∃ l ∈ KMg (w := w) (N := N), ∃ n ∈ NOg (w := w) (N := N), g = q * l * n := by
  obtain ⟨y, hy, p, hp, hp0, rfl⟩ := (mem_localParahoric_iff.1 hg).fac
  obtain ⟨l, hl, x, hx, rfl⟩ := integral_parabolic_decomposition hp hp0
  exact ⟨nbar y, mem_lowerUnipotentParahoric_iff.2 ⟨y, fun i _ => hy i, rfl⟩, l, hl, upperUnipotentUnit x, upperUnipotent_mem_integralUpperUnipotent hx, by rw [mul_assoc]⟩

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem lowerColumnMatrix_mul_apply (y : Fin N → Ew E w) (A : Matrix (Fin N) (Fin N) (Ew E w)) (k j : Fin N) :
    (lowerColumnMatrix y * A) k j = if k ≠ 0 then y k * A 0 j else 0 := by
  rw [mul_apply, Finset.sum_eq_single (0 : Fin N)]
  · by_cases hk : k = 0 <;> simp [lowerColumnMatrix, hk]
  · intro l _ hl; simp [lowerColumnMatrix, hl]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_upperRowMatrix_apply (x : Fin N → Ew E w) (A : Matrix (Fin N) (Fin N) (Ew E w)) (i l : Fin N) :
    (A * upperRowMatrix x) i l = if l ≠ 0 then A i 0 * x l else 0 := by
  rw [mul_apply, Finset.sum_eq_single (0 : Fin N)]
  · by_cases hl : l = 0 <;> simp [upperRowMatrix, hl]
  · intro k _ hk; simp [upperRowMatrix, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem inv_mem_localLevi {m : GLw w N} (hm : m ∈ Mw w N) : m⁻¹ ∈ Mw w N := inv_mem hm

theorem conj_nbar {m : GLw w N} (hm : m ∈ Mw w N) (y : Fin N → Ew E w) :
    m * nbar y * m⁻¹ = nbar (fun i => (∑ k, m.val i k * (if k = 0 then 0 else y k)) * (m⁻¹).val 0 0) := by
  have hi := mem_localLevi_iff.1 (inv_mem_localLevi hm)
  have h := mem_localLevi_iff.1 hm
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, nbar_val, nbar_val, mul_add, mul_one, add_mul, Units.mul_inv, Matrix.mul_assoc]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [mul_apply]
  simp_rw [lowerColumnMatrix_mul_apply]
  simp only [lowerColumnMatrix, of_apply]
  by_cases hj : j = 0
  · subst hj
    by_cases hi0 : i = 0
    · subst hi0
      simp only [ne_eq, not_true_eq_false, and_false, if_false]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = 0
      · simp only [hk, ne_eq, not_true_eq_false, if_false, mul_zero]
      · simp only [hk, ne_eq, not_false_eq_true, if_true, (h k hk).2, zero_mul]
    · rw [if_pos ⟨rfl, hi0⟩, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = 0
      · simp only [hk, ne_eq, not_true_eq_false, if_false, if_true, mul_zero, zero_mul]
      · simp only [hk, ne_eq, not_false_eq_true, if_true, if_false, mul_assoc]
  · simp only [hj, false_and, if_false]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · simp only [hk, ne_eq, not_true_eq_false, if_false, mul_zero]
    · simp only [hk, ne_eq, not_false_eq_true, if_true, (hi j hj).2, mul_zero]

theorem levi_conj_upperUnipotent {m : GLw w N} (hm : m ∈ Mw w N) (x : Fin N → Ew E w) :
    m⁻¹ * upperUnipotentUnit x * m = upperUnipotentUnit (fun j => (m⁻¹).val 0 0 * ∑ l, (if l = 0 then 0 else x l) * m.val l j) := by
  have hi := mem_localLevi_iff.1 (inv_mem_localLevi hm)
  have h := mem_localLevi_iff.1 hm
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, upperUnipotent_val, upperUnipotent_val, mul_add, mul_one, add_mul, Units.inv_mul]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [mul_apply]
  simp_rw [mul_upperRowMatrix_apply]
  simp only [upperRowMatrix, of_apply]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj : j = 0
    · subst hj
      simp only [ne_eq, not_true_eq_false, and_false, if_false]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = 0
      · simp only [hl, ne_eq, not_true_eq_false, if_false, zero_mul]
      · simp only [hl, ne_eq, not_false_eq_true, if_true, (h l hl).1, mul_zero]
    · rw [if_pos ⟨rfl, hj⟩, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = 0
      · simp only [hl, ne_eq, not_true_eq_false, if_false, if_true, zero_mul, mul_zero]
      · simp only [hl, ne_eq, not_false_eq_true, if_true, if_false, mul_assoc]
  · simp only [hi0, false_and, if_false]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = 0
    · simp only [hl, ne_eq, not_true_eq_false, if_false, zero_mul]
    · simp only [hl, ne_eq, not_false_eq_true, if_true, (hi i hi0).1, zero_mul]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem mul_lowerColumnMatrix_apply (y : Fin N → Ew E w) (A : Matrix (Fin N) (Fin N) (Ew E w)) (i j : Fin N) :
    (A * lowerColumnMatrix y) i j = if j = 0 then ∑ k, A i k * (if k = 0 then 0 else y k) else 0 := by
  rw [mul_apply]
  by_cases hj : j = 0
  · subst hj; rw [if_pos rfl]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0 <;> simp [lowerColumnMatrix, hk]
  · rw [if_neg hj]; refine Finset.sum_eq_zero fun k _ => ?_; simp [lowerColumnMatrix, hj]

theorem int_of_nbar_mul {z : Fin N → Ew E w} {l : GLw w N} (hl : l ∈ Mw w N) (h : IsIntegralLocalMatrix₂ (nbar z * l).val) :
    IsIntegralLocalMatrix₂ l.val := fun i j => by
  have e := h i j
  rw [Units.val_mul, nbar_val, add_mul, one_mul, Matrix.add_apply, lowerColumnMatrix_mul_apply] at e
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = 0
    · subst hi; simpa using e
    · rw [(mem_localLevi_iff.1 hl i hi).1, map_zero]; exact zero_le
  · by_cases hi : i = 0
    · subst hi; simpa using e
    · rwa [if_pos hi, (mem_localLevi_iff.1 hl j hj).2, mul_zero, add_zero] at e

theorem int_of_mul_nbar {z : Fin N → Ew E w} {l : GLw w N} (hl : l ∈ Mw w N) (h : IsIntegralLocalMatrix₂ (l * nbar z).val) :
    IsIntegralLocalMatrix₂ l.val := fun i j => by
  have e := h i j
  rw [Units.val_mul, nbar_val, mul_add, mul_one, Matrix.add_apply, mul_lowerColumnMatrix_apply] at e
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = 0
    · subst hi
      rwa [if_pos rfl, Finset.sum_eq_zero (fun k _ => by
        by_cases hk : k = 0
        · simp [hk]
        · simp [hk, (mem_localLevi_iff.1 hl k hk).2]), add_zero] at e
    · rw [(mem_localLevi_iff.1 hl i hi).1, map_zero]; exact zero_le
  · rwa [if_neg hj, add_zero] at e

theorem levi_mem_KMg_of_mem_KO {m₁ m₂ : GLw w N} (h1 : m₁ ∈ Mw w N) (h2 : m₂ ∈ Mw w N) (y : Fin N → Ew E w)
    (h : m₂⁻¹ * nbar y * m₁ ∈ IntegralGLSet w N) : m₂⁻¹ * m₁ ∈ KMg (w := w) (N := N) := by
  have hl : m₂⁻¹ * m₁ ∈ Mw w N := mul_mem (inv_mem h2) h1
  obtain ⟨z, hz⟩ : ∃ z, m₂⁻¹ * nbar y * m₂ = nbar z := ⟨_, by
    have := conj_nbar (inv_mem h2) y; rwa [inv_inv] at this⟩
  have e : m₂⁻¹ * nbar y * m₁ = nbar z * (m₂⁻¹ * m₁) := by rw [← hz]; group
  rw [e] at h
  refine ⟨hl, (LocalHeckeLift.mem_kos _).2 ⟨int_of_nbar_mul hl h.1, ?_⟩⟩
  have := h.2
  rw [_root_.mul_inv_rev, ← nbar_neg] at this
  exact int_of_mul_nbar (inv_mem hl) this

theorem levi_mem_KMg_of_mem_KPw {m₁ m₂ : GLw w N} (h1 : m₁ ∈ Mw w N) (h2 : m₂ ∈ Mw w N) (y : Fin N → Ew E w)
    (h : m₂⁻¹ * nbar y * m₁ ∈ KPw w N) : m₂⁻¹ * m₁ ∈ KMg (w := w) (N := N) ∧ m₂⁻¹ * nbar y * m₂ ∈ LowerUnipotentParahoric := by
  have hk := levi_mem_KMg_of_mem_KO h1 h2 y (mem_localParahoric_iff.1 h).1
  refine ⟨hk, ⟨?_, ?_⟩⟩
  · have := conj_nbar (inv_mem h2) y; rw [inv_inv] at this; rw [this]; exact ⟨_, rfl⟩
  · have e : m₂⁻¹ * nbar y * m₂ = (m₂⁻¹ * nbar y * m₁) * (m₂⁻¹ * m₁)⁻¹ := by group
    rw [e]; exact (KPw w N).mul_mem h ((KPw w N).inv_mem (integralLevi_le hk))

theorem levi_entry_mul_inv_entry {m : GLw w N} (hm : m ∈ Mw w N) : m.val 0 0 * (m⁻¹).val 0 0 = 1 := by
  have e : (m.val * (m⁻¹).val) 0 0 = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
  rw [mul_apply, Finset.sum_eq_single (0 : Fin N)] at e
  · exact e
  · intro k _ hk; rw [(mem_localLevi_iff.1 hm k hk).2, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem entry_zero_zero_ne_zero_of_mem_localLevi {m : GLw w N} (hm : m ∈ Mw w N) : m.val 0 0 ≠ 0 := fun h => by
  have := levi_entry_mul_inv_entry hm; rw [h, zero_mul] at this; exact zero_ne_one this

def HasWeakSlope (m : GLw w N) : Prop := m ∈ Mw w N ∧ ∀ i j : Fin N, i ≠ 0 → j ≠ 0 → Valued.v (m.val i j) ≤ Valued.v (m.val 0 0)

theorem conj_mem_lowerUnipotentParahoric_of_hasWeakSlope {m : GLw w N} (hm : HasWeakSlope m) {q : GLw w N} (hq : q ∈ LowerUnipotentParahoric) : m * q * m⁻¹ ∈ LowerUnipotentParahoric := by
  obtain ⟨y, hy, rfl⟩ := mem_lowerUnipotentParahoric_iff.1 hq
  rw [conj_nbar hm.1]
  refine mem_lowerUnipotentParahoric_iff.2 ⟨_, fun i hi => ?_, rfl⟩
  have h0 := entry_zero_zero_ne_zero_of_mem_localLevi hm.1
  have hv : Valued.v (m.val 0 0) ≠ 0 := by simpa using h0
  have hs : Valued.v (∑ k, m.val i k * (if k = 0 then 0 else y k)) < Valued.v (m.val 0 0) := by
    refine Valuation.map_sum_lt _ hv fun k _ => ?_
    by_cases hk : k = 0
    · simp only [hk, if_true, mul_zero, map_zero]; exact zero_lt_iff.2 hv
    · rw [if_neg hk, map_mul]
      calc Valued.v (m.val i k) * Valued.v (y k) ≤ Valued.v (m.val 0 0) * Valued.v (y k) :=
            mul_le_mul_of_nonneg_right (hm.2 i k hi hk) zero_le
        _ < Valued.v (m.val 0 0) * 1 := mul_lt_mul_of_pos_left (hy k hk) (zero_lt_iff.2 hv)
        _ = _ := mul_one _
  have e1 : Valued.v (m.val 0 0) * Valued.v ((m⁻¹).val 0 0) = 1 := by rw [← map_mul, levi_entry_mul_inv_entry hm.1, map_one]
  rw [map_mul]
  calc _ < Valued.v (m.val 0 0) * Valued.v ((m⁻¹).val 0 0) :=
        mul_lt_mul_of_pos_right hs (zero_lt_iff.2 fun e => by rw [e, mul_zero] at e1; exact zero_ne_one e1)
    _ = 1 := e1

theorem conj_mem_integralUpperUnipotent_of_hasWeakSlope {m : GLw w N} (hm : HasWeakSlope m) {n : GLw w N} (hn : n ∈ NOg) : m⁻¹ * n * m ∈ NOg := by
  obtain ⟨⟨x, rfl⟩, hk⟩ := hn
  have hx : ∀ j, j ≠ 0 → Valued.v (x j) ≤ 1 := fun j hj => by
    have := ((LocalHeckeLift.mem_kos _).1 hk).1 0 j
    rwa [upperUnipotent_apply, if_neg (Ne.symm hj), if_pos ⟨rfl, hj⟩, zero_add] at this
  rw [levi_conj_upperUnipotent hm.1]
  refine upperUnipotent_mem_integralUpperUnipotent fun j hj => ?_
  have h0 := entry_zero_zero_ne_zero_of_mem_localLevi hm.1
  have hv : Valued.v (m.val 0 0) ≠ 0 := by simpa using h0
  have hs : Valued.v (∑ l, (if l = 0 then 0 else x l) * m.val l j) ≤ Valued.v (m.val 0 0) := by
    refine Valuation.map_sum_le _ fun l _ => ?_
    by_cases hl : l = 0
    · simp [hl]
    · rw [if_neg hl, map_mul]
      exact le_trans (mul_le_of_le_one_left' (hx l hl)) (hm.2 l j hl hj)
  have e1 : Valued.v ((m⁻¹).val 0 0) * Valued.v (m.val 0 0) = 1 := by rw [← map_mul, mul_comm, levi_entry_mul_inv_entry hm.1, map_one]
  rw [map_mul]
  calc _ ≤ Valued.v ((m⁻¹).val 0 0) * Valued.v (m.val 0 0) := mul_le_mul_of_nonneg_left hs zero_le
    _ = 1 := e1

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem closed_lt_one : IsClosed {x : Ew E w | Valued.v x < 1} := by
  have : {x : Ew E w | Valued.v x < 1} = Metric.ball 0 1 := by
    ext x; simp [Valued.toNormedField.norm_lt_one_iff]
  rw [this]; exact IsUltrametricDist.isClosed_ball 0 1

theorem kos_closed : IsClosed (KOs w N : Set (GLw w N)) := by
  rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact.isClosed

theorem kos_cpt : IsCompact (KOs w N : Set (GLw w N)) := by
  rw [LocalHeckeLift.kos_eq]; exact SymplecticTransfer.integralGLSubgroup_compact

theorem isClosed_localParahoric : IsClosed (KPw w N : Set (GLw w N)) := by
  have : (KPw w N : Set (GLw w N)) = (KOs w N : Set (GLw w N)) ∩
      ⋂ i : Fin N, ⋂ _ : i ≠ 0, (fun g : GLw w N => g.val i 0) ⁻¹' {x | Valued.v x < 1} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
    rw [mem_localParahoric_iff, LocalHeckeLift.mem_kos]; rfl
  rw [this]
  exact kos_closed.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
    closed_lt_one.preimage (SymplecticTransfer.gl_entry_cont i 0))

theorem isCompact_localParahoric : IsCompact (KPw w N : Set (GLw w N)) := kos_cpt.of_isClosed_subset isClosed_localParahoric localParahoric_le_integral

theorem mem_Nbg {g : GLw w N} : g ∈ Nbg ↔ ∀ i j : Fin N, ¬ (j = 0 ∧ i ≠ 0) → g.val i j = if i = j then 1 else 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i j h; rw [nbar_apply, if_neg h, add_zero]
  · intro h
    refine ⟨fun i => g.val i 0, Units.ext (Matrix.ext fun i j => ?_)⟩
    rw [nbar_apply]
    by_cases e : j = 0 ∧ i ≠ 0
    · obtain ⟨rfl, hi⟩ := e; simp [hi]
    · rw [if_neg e, add_zero, h i j e]

theorem isClosed_lowerUnipotentGroup : IsClosed ((Nbg (w := w) (N := N)) : Set (GLw w N)) := by
  have : ((Nbg (w := w) (N := N)) : Set (GLw w N)) = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ _ : ¬ (j = 0 ∧ i ≠ 0),
      (fun g : GLw w N => g.val i j) ⁻¹' {if i = j then 1 else 0} := by
    ext g; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]; exact mem_Nbg
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (SymplecticTransfer.gl_entry_cont i j)

theorem isCompact_Qg : IsCompact (LowerUnipotentParahoric (w := w) (N := N) : Set (GLw w N)) :=
  isCompact_localParahoric.of_isClosed_subset (isClosed_lowerUnipotentGroup.inter isClosed_localParahoric) inf_le_right

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

theorem fixedVectors_eq_fx (K : Subgroup (GLw w N)) : subgroupFixedVectors K ρ = fx ρ K := by
  ext x; rw [Hk.mem_subgroupFixedVectors₂]; rfl

def eb (hs : IsSmoothRepresentation₂ w N ρ) : V →ₗ[ℂ] V := LocalHarmonicAnalysis.Jac.ej hs isCompact_Qg

variable (hs : IsSmoothRepresentation₂ w N ρ)

theorem eb_mem_fx (z : V) : eb hs z ∈ fx ρ LowerUnipotentParahoric := LocalHarmonicAnalysis.Jac.ej_mem_fx hs isCompact_Qg z
theorem eb_eq_self_of_mem_fx {z : V} (h : z ∈ fx ρ LowerUnipotentParahoric) : eb hs z = z := LocalHarmonicAnalysis.Jac.ej_eq_self_of_mem_fx hs isCompact_Qg h
theorem eb_apply_rep_of_mem_Qg {q : GLw w N} (hq : q ∈ LowerUnipotentParahoric) (z : V) : eb hs (ρ q z) = eb hs z := LocalHarmonicAnalysis.Jac.ej_apply_translate hs isCompact_Qg hq z
theorem eb_eq_zero_of_mem_cv {z : V} (h : z ∈ cv ρ LowerUnipotentParahoric) : eb hs z = 0 := LocalHarmonicAnalysis.Jac.ej_eq_zero_of_mem_cv hs isCompact_Qg h
theorem lowerUnipotentAverage_idem (z : V) : eb hs (eb hs z) = eb hs z := eb_eq_self_of_mem_fx hs (eb_mem_fx hs z)

theorem lowerUnipotentAverage_act_average {m : GLw w N} (hm : ∀ q ∈ LowerUnipotentParahoric, m * q * m⁻¹ ∈ LowerUnipotentParahoric) (z : V) :
    eb hs (ρ m (eb hs z)) = eb hs (ρ m z) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact eb_eq_zero_of_mem_cv hs (action_mem_coinvariantsKer_of_conj hm (LocalHarmonicAnalysis.Jac.ej_sub_mem_cv hs isCompact_Qg z))

theorem sum_Q {J : Subgroup (GLw w N)} [Finite (LowerUnipotentParahoric ⧸ J.subgroupOf LowerUnipotentParahoric)] {z : V} (hz : z ∈ fx ρ J) :
    ∑ᶠ θ : (LowerUnipotentParahoric (w := w) (N := N)) ⧸ J.subgroupOf LowerUnipotentParahoric, ρ (θ.out : GLw w N) z =
      (Nat.card (LowerUnipotentParahoric (w := w) (N := N) ⧸ J.subgroupOf LowerUnipotentParahoric) : ℂ) • eb hs z := by
  have := Fintype.ofFinite (LowerUnipotentParahoric (w := w) (N := N) ⧸ J.subgroupOf LowerUnipotentParahoric)
  rw [finsum_eq_sum_of_fintype]
  set s := ∑ θ : (LowerUnipotentParahoric (w := w) (N := N)) ⧸ J.subgroupOf LowerUnipotentParahoric, ρ (θ.out : GLw w N) z
  have h1 : s ∈ fx ρ LowerUnipotentParahoric := fun q hq => by
    rw [map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨q, hq⟩ : LowerUnipotentParahoric (w := w) (N := N))) _ _ fun θ => ?_
    simp only [MulAction.toPerm_apply]
    have e : ((⟨q, hq⟩ : LowerUnipotentParahoric (w := w) (N := N)) • θ).out⁻¹ * (⟨q, hq⟩ * θ.out) ∈ J.subgroupOf LowerUnipotentParahoric :=
      QuotientGroup.eq.mp (by
        rw [QuotientGroup.out_eq']
        conv_lhs => rw [← QuotientGroup.out_eq' θ]
        rfl)
    have e' : ((((⟨q, hq⟩ : LowerUnipotentParahoric (w := w) (N := N)) • θ).out : GLw w N))⁻¹ * (q * (θ.out : GLw w N)) ∈ J := by
      have := Subgroup.mem_subgroupOf.mp e; simpa using this
    set a : GLw w N := (((⟨q, hq⟩ : LowerUnipotentParahoric (w := w) (N := N)) • θ).out : GLw w N)
    calc ρ q (ρ (θ.out : GLw w N) z) = ρ (q * (θ.out : GLw w N)) z := (pi_mul _ _ _).symm
      _ = ρ (a * (a⁻¹ * (q * (θ.out : GLw w N)))) z := by rw [mul_inv_cancel_left]
      _ = ρ a z := by rw [pi_mul, hz _ e']
  have h2 : s - (Nat.card (LowerUnipotentParahoric (w := w) (N := N) ⧸ J.subgroupOf LowerUnipotentParahoric) : ℂ) • z ∈ cv ρ LowerUnipotentParahoric := by
    rw [Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun θ _ => action_sub_mem_coinvariantsKer θ.out.2 z
  have h3 := eb_eq_zero_of_mem_cv hs h2
  rw [map_sub, eb_eq_self_of_mem_fx hs h1, map_smul, sub_eq_zero] at h3
  exact h3

theorem eb_fixed_by_parahoric {x : V} (hl : ∀ l ∈ KMg (w := w) (N := N), ρ l x = x) (hn : ∀ n ∈ NOg (w := w) (N := N), ρ n x = x) :
    eb hs x ∈ subgroupFixedVectors (KPw w N) ρ := by
  have hsub := LocalHarmonicAnalysis.Jac.ej_sub_mem_cv_of_orbit_subset hs isCompact_localParahoric (B := LowerUnipotentParahoric) inf_le_right x fun j hj => by
    obtain ⟨q, hq, l, hl', n, hn', rfl⟩ := iwahori_factorisation₂ hj
    exact ⟨q, hq, by rw [pi_mul, pi_mul, hn n hn', hl l hl']⟩
  have e1 := eb_eq_zero_of_mem_cv hs hsub
  rw [map_sub, sub_eq_zero, eb_eq_self_of_mem_fx hs (fun q hq => LocalHarmonicAnalysis.Jac.ej_mem_fx hs isCompact_localParahoric x q (Qg_le_subgroup hq))] at e1
  rw [← e1, fixedVectors_eq_fx]
  exact LocalHarmonicAnalysis.Jac.ej_mem_fx hs isCompact_localParahoric x

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

abbrev KMs : Subgroup (Mw w N) := (KOs w N).subgroupOf (Mw w N)

theorem mem_integralLeviSubgroup_iff {m : Mw w N} : m ∈ KMs (w := w) (N := N) ↔ m.1 ∈ KMg (w := w) (N := N) :=
  ⟨fun h => ⟨m.2, h⟩, fun h => h.2⟩

theorem blk_mul_00 {a b : GLw w N} (ha : a ∈ Mw w N) : (a * b).val 0 0 = a.val 0 0 * b.val 0 0 := by
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single (0 : Fin N)]
  · intro k _ hk; rw [(mem_localLevi_iff.1 ha k hk).2, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem localLevi_mul_apply_of_ne_zero {a b : GLw w N} (ha : a ∈ Mw w N) {i : Fin N} (hi : i ≠ 0) (j : Fin N) :
    (a * b).val i j = ∑ k, if k = 0 then 0 else a.val i k * b.val k j := by
  rw [Units.val_mul, mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · subst hk; rw [(mem_localLevi_iff.1 ha i hi).1, zero_mul, if_pos rfl]
  · rw [if_neg hk]

theorem valuation_entry_zero_zero_of_mem_integralLevi {l : GLw w N} (hl : l ∈ KMg (w := w) (N := N)) : Valued.v (l.val 0 0) = 1 :=
  (mem_localParahoric_iff.1 (integralLevi_le hl)).v00

theorem integralMatrix_of_mem_integralLevi {l : GLw w N} (hl : l ∈ KMg (w := w) (N := N)) : IsIntegralLocalMatrix₂ l.val := ((LocalHeckeLift.mem_kos _).1 hl.2).1

theorem valuation_entry_zero_zero_ne_zero_of_slope {m : GLw w N} (hm : SlopeW w N m) (h1 : (1 : ℕ) < N) : Valued.v (m.val 0 0) ≠ 0 := fun e => by
  have := hm.2 ⟨1, h1⟩ ⟨1, h1⟩ (fun h => by simp [Fin.ext_iff] at h) (fun h => by simp [Fin.ext_iff] at h)
  rw [e] at this; exact not_lt_zero' this

theorem slope_lmul {l m : GLw w N} (hl : l ∈ KMg (w := w) (N := N)) (hm : SlopeW w N m) :
    SlopeW w N (l * m) := by
  refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
  · rw [localLevi_mul_apply_of_ne_zero hl.1 hi, Finset.sum_eq_zero]; intro k _; split_ifs with hk
    · rfl
    · rw [hm.1 k hk, mul_zero]
  · rw [localLevi_mul_apply_of_ne_zero hl.1 hi, blk_mul_00 hl.1, map_mul, valuation_entry_zero_zero_of_mem_integralLevi hl, one_mul]
    have hv : Valued.v (m.val 0 0) ≠ 0 := fun e => by
      have := hm.2 i j hi hj; rw [e] at this; exact not_lt_zero' this
    refine Valuation.map_sum_lt _ hv fun k _ => ?_
    split_ifs with hk
    · rw [map_zero]; exact zero_lt_iff.2 hv
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (integralMatrix_of_mem_integralLevi hl i k)) (hm.2 k j hk hj)

theorem slope_rmul {l m : GLw w N} (hl : l ∈ KMg (w := w) (N := N)) (hm : SlopeW w N m) (hmM : m ∈ Mw w N) :
    SlopeW w N (m * l) := by
  refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
  · rw [localLevi_mul_apply_of_ne_zero hmM hi, Finset.sum_eq_zero]; intro k _; split_ifs with hk
    · rfl
    · rw [(mem_localLevi_iff.1 hl.1 k hk).1, mul_zero]
  · rw [localLevi_mul_apply_of_ne_zero hmM hi, blk_mul_00 hmM, map_mul, valuation_entry_zero_zero_of_mem_integralLevi hl, mul_one]
    have hv : Valued.v (m.val 0 0) ≠ 0 := fun e => by
      have := hm.2 i j hi hj; rw [e] at this; exact not_lt_zero' this
    refine Valuation.map_sum_lt _ hv fun k _ => ?_
    split_ifs with hk
    · rw [map_zero]; exact zero_lt_iff.2 hv
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (integralMatrix_of_mem_integralLevi hl k j)) (hm.2 i k hi hk)

theorem weakSlope_of_slopeW {m : GLw w N} (hm : SlopeW w N m) (hmM : m ∈ Mw w N) : HasWeakSlope m :=
  ⟨hmM, fun i j hi hj => (hm.2 i j hi hj).le⟩

def ConjLowerUnipotent (m : GLw w N) : Subgroup (GLw w N) := (LowerUnipotentParahoric (w := w) (N := N)).map (MulAut.conj m).toMonoidHom

theorem mem_conjLowerUnipotent_iff {m g : GLw w N} : g ∈ ConjLowerUnipotent m ↔ ∃ q ∈ LowerUnipotentParahoric (w := w) (N := N), m * q * m⁻¹ = g := by
  simp [ConjLowerUnipotent, MulAut.conj_apply]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

theorem J_fix (m : GLw w N) {y : V} (hy : y ∈ subgroupFixedVectors (KPw w N) ρ) : ρ m y ∈ fx ρ (ConjLowerUnipotent m) := by
  intro j hj
  obtain ⟨q, hq, rfl⟩ := mem_conjLowerUnipotent_iff.1 hj
  rw [← pi_mul, show m * q * m⁻¹ * m = m * q by group, pi_mul, (Hk.mem_subgroupFixedVectors₂.1 hy) q (Qg_le_subgroup hq)]

theorem coset_eq {m₁ m₂ q₁ q₂ : GLw w N} (h1 : m₁ ∈ Mw w N) (h2 : m₂ ∈ Mw w N) (hq₁ : q₁ ∈ LowerUnipotentParahoric (w := w) (N := N))
    (hq₂ : q₂ ∈ LowerUnipotentParahoric (w := w) (N := N)) (h : (q₂ * m₂)⁻¹ * (q₁ * m₁) ∈ KPw w N) :
    m₂⁻¹ * m₁ ∈ KMg (w := w) (N := N) ∧ q₂⁻¹ * q₁ ∈ ConjLowerUnipotent m₂ := by
  have hq : q₂⁻¹ * q₁ ∈ LowerUnipotentParahoric (w := w) (N := N) := mul_mem (inv_mem hq₂) hq₁
  obtain ⟨y, -, hy⟩ := mem_lowerUnipotentParahoric_iff.1 hq
  have e : (q₂ * m₂)⁻¹ * (q₁ * m₁) = m₂⁻¹ * nbar y * m₁ := by rw [← hy]; group
  rw [e] at h
  obtain ⟨hk, hQ⟩ := levi_mem_KMg_of_mem_KPw h1 h2 y h
  refine ⟨hk, mem_conjLowerUnipotent_iff.2 ⟨_, hQ, ?_⟩⟩
  rw [hy]; group

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

def cc (m : GLw w N) : ℕ := Nat.card (LowerUnipotentParahoric (w := w) (N := N) ⧸ (ConjLowerUnipotent m).subgroupOf LowerUnipotentParahoric)

section
variable {f : Mw w N → ℤ} {F : GLw w N → ℤ} (hE : IsParahoricExtensionOfLeviFunction w N f F)
include hE

theorem F_eq_f (m : Mw w N) (h : f m ≠ 0) : F m.1 = f m := hE.res m (hE.sl m h)

theorem apply_parahoric_mul_mul_parahoric (a b : GLw w N) (ha : a ∈ KPw w N) (hb : b ∈ KPw w N) (g : GLw w N) : F (a * g * b) = F g := by
  rw [(hE.hF.1 b hb _).2, (hE.hF.1 a ha g).1]

theorem coset_F (μ : Mw w N ⧸ KMs) (hμ : f μ.out ≠ 0) (q : GLw w N) (hq : q ∈ LowerUnipotentParahoric (w := w) (N := N)) :
    F (((q * μ.out.1 : GLw w N) : GLw w N ⧸ KPw w N).out) = f μ.out := by
  obtain ⟨k, hk, e⟩ : ∃ k ∈ KPw w N, ((q * μ.out.1 : GLw w N) : GLw w N ⧸ KPw w N).out = q * μ.out.1 * k := by
    refine ⟨(q * μ.out.1)⁻¹ * ((q * μ.out.1 : GLw w N) : GLw w N ⧸ KPw w N).out, ?_, by group⟩
    exact QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
  have e1 : F (q * μ.out.1 * k) = F μ.out.1 := apply_parahoric_mul_mul_parahoric hE q k (Qg_le_subgroup hq) hk μ.out.1
  rw [e, e1, F_eq_f hE _ hμ]

theorem fin_fib (μ : Mw w N ⧸ KMs) (hμ : f μ.out ≠ 0) :
    Finite (LowerUnipotentParahoric (w := w) (N := N) ⧸ (ConjLowerUnipotent μ.out.1).subgroupOf LowerUnipotentParahoric) := by
  let S := Hk.sup hE.hF
  let φ : LowerUnipotentParahoric (w := w) (N := N) ⧸ (ConjLowerUnipotent μ.out.1).subgroupOf LowerUnipotentParahoric → S := fun θ =>
    ⟨((θ.out.1 * μ.out.1 : GLw w N) : GLw w N ⧸ KPw w N), (Hk.mem_sup hE.hF).2 (by
      rw [coset_F hE μ hμ _ θ.out.2]; exact hμ)⟩
  refine Finite.of_injective φ fun θ₁ θ₂ e => ?_
  have e' : ((θ₁.out.1 * μ.out.1 : GLw w N) : GLw w N ⧸ KPw w N) = ((θ₂.out.1 * μ.out.1 : GLw w N) : GLw w N ⧸ KPw w N) :=
    congrArg Subtype.val e
  have h := coset_eq μ.out.2 μ.out.2 θ₂.out.2 θ₁.out.2 (QuotientGroup.eq.mp e')
  rw [← QuotientGroup.out_eq' θ₁, ← QuotientGroup.out_eq' θ₂, QuotientGroup.eq]
  exact Subgroup.mem_subgroupOf.2 (by simpa using h.2)

end

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : GLw w N →* Module.End ℂ V}

theorem hk_apply_eq_sum_support {K : Subgroup (GLw w N)} {φ : GLw w N → ℤ} (hφ : HFn K φ) (x : V) :
    hk K ρ φ x = ∑ δ ∈ Hk.sup hφ, (φ δ.out : ℂ) • ρ δ.out x := by
  rw [Hk.hk_eq hφ, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [LinearMap.smul_apply, Int.cast_smul_eq_zsmul]

theorem K1 (hs : IsSmoothRepresentation₂ w N ρ) {f : Mw w N → ℤ} {F : GLw w N → ℤ} (hE : IsParahoricExtensionOfLeviFunction w N f F) {y : V}
    (hy : y ∈ subgroupFixedVectors (KPw w N) ρ) :
    hk (KPw w N) ρ F y = eb hs (∑ᶠ μ : Mw w N ⧸ KMs, ((f μ.out : ℂ) * (cc μ.out.1 : ℂ)) • ρ μ.out.1 y) := by
  set T := hE.hf.2.toFinset
  have hT : ∀ μ, μ ∈ T ↔ f μ.out ≠ 0 := fun μ => by simp [T]
  let fib : ∀ μ : Mw w N ⧸ KMs, Finset (LowerUnipotentParahoric (w := w) (N := N) ⧸ (ConjLowerUnipotent μ.out.1).subgroupOf LowerUnipotentParahoric) := fun μ =>
    if h : f μ.out ≠ 0 then @Finset.univ _ (@Fintype.ofFinite _ (fin_fib hE μ h)) else ∅
  have exists_place_above₆ : ∀ μ (h : f μ.out ≠ 0) θ, θ ∈ fib μ := fun μ h θ => by
    simp only [fib, dif_pos h]; exact @Finset.mem_univ _ (@Fintype.ofFinite _ (fin_fib hE μ h)) θ
  have hR : eb hs (∑ᶠ μ : Mw w N ⧸ KMs, ((f μ.out : ℂ) * (cc μ.out.1 : ℂ)) • ρ μ.out.1 y) =
      ∑ x ∈ T.sigma fib, (f x.1.out : ℂ) • ρ (x.2.out.1 * x.1.out.1) y := by
    rw [finsum_eq_sum_of_support_subset _ (s := T) (fun μ h => by
      rw [Finset.mem_coe, hT]; intro e; exact h (by simp [e])), map_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have h := (hT μ).1 hμ
    haveI := fin_fib hE μ h
    haveI := Fintype.ofFinite (LowerUnipotentParahoric (w := w) (N := N) ⧸ (ConjLowerUnipotent μ.out.1).subgroupOf LowerUnipotentParahoric)
    rw [map_smul, mul_smul, cc, ← sum_Q hs (J_fix μ.out.1 hy), finsum_eq_sum_of_fintype, Finset.smul_sum]
    simp only [fib, dif_pos h]
    refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun θ _ => ?_
    rw [pi_mul]
  rw [hR, hk_apply_eq_sum_support hE.hF]
  symm
  refine Finset.sum_bij (fun x _ => ((x.2.out.1 * x.1.out.1 : GLw w N) : GLw w N ⧸ KPw w N)) ?_ ?_ ?_ ?_
  · rintro ⟨μ, θ⟩ hx
    have h := (hT μ).1 (Finset.mem_sigma.1 hx).1
    exact (Hk.mem_sup hE.hF).2 (by rw [coset_F hE μ h _ θ.out.2]; exact h)
  · rintro ⟨μ₁, θ₁⟩ h₁ ⟨μ₂, θ₂⟩ h₂ e
    have h := coset_eq μ₁.out.2 μ₂.out.2 θ₁.out.2 θ₂.out.2 (QuotientGroup.eq.mp e.symm)
    have hμ : μ₁ = μ₂ := by
      rw [← QuotientGroup.out_eq' μ₁, ← QuotientGroup.out_eq' μ₂, QuotientGroup.eq]
      exact mem_integralLeviSubgroup_iff.2 (by simpa using (mul_mem (inv_mem h.1) (one_mem _) : (μ₂.out.1⁻¹ * μ₁.out.1)⁻¹ * 1 ∈ _))
    subst hμ
    have hθ : θ₁ = θ₂ := by
      rw [← QuotientGroup.out_eq' θ₁, ← QuotientGroup.out_eq' θ₂, QuotientGroup.eq]
      exact Subgroup.mem_subgroupOf.2 (by
        have := inv_mem h.2; simpa [_root_.mul_inv_rev] using this)
    rw [hθ]
  · intro δ hδ
    have hF := (Hk.mem_sup hE.hF).1 hδ
    obtain ⟨a, ha, b, hb, m, hm, e⟩ := hE.supp _ hF
    obtain ⟨q, hq, l, hl, n, hn, rfl⟩ := iwahori_factorisation₂ ha
    let m'' : Mw w N := ⟨l * m.1, mul_mem hl.1 m.2⟩
    let μ : Mw w N ⧸ KMs := m''
    have hk1 : m''⁻¹ * μ.out ∈ KMs (w := w) (N := N) := QuotientGroup.eq.mp (QuotientGroup.out_eq' μ).symm
    have hk1' := mem_integralLeviSubgroup_iff.1 hk1
    set kk : GLw w N := (m''⁻¹ * μ.out : Mw w N).1
    have eμ : μ.out.1 = l * m.1 * kk := by simp only [kk, m'', Subgroup.coe_mul, Subgroup.coe_inv]; group
    have hslope : SlopeW w N μ.out.1 := by
      rw [eμ]; exact slope_rmul hk1' (slope_lmul hl hm) (mul_mem hl.1 m.2)
    have hFμ : F μ.out.1 = F δ.out := by
      rw [e, eμ, apply_parahoric_mul_mul_parahoric hE l kk (integralLevi_le hl) (integralLevi_le hk1'), apply_parahoric_mul_mul_parahoric hE (q * l * n) b (by
        exact (KPw w N).mul_mem ((KPw w N).mul_mem (Qg_le_subgroup hq) (integralLevi_le hl)) (integralUpperUnipotent_le hn)) hb]
    have hfμ : f μ.out ≠ 0 := by rw [← hE.res _ hslope, hFμ]; exact hF
    let θ : LowerUnipotentParahoric (w := w) (N := N) ⧸ (ConjLowerUnipotent μ.out.1).subgroupOf LowerUnipotentParahoric := ((⟨q, hq⟩ : LowerUnipotentParahoric (w := w) (N := N)) : _)
    refine ⟨⟨μ, θ⟩, Finset.mem_sigma.2 ⟨(hT μ).2 hfμ, exists_place_above₆ μ hfμ θ⟩, ?_⟩
    have hj : (⟨q, hq⟩ : LowerUnipotentParahoric (w := w) (N := N))⁻¹ * θ.out ∈ (ConjLowerUnipotent μ.out.1).subgroupOf LowerUnipotentParahoric :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' θ).symm
    obtain ⟨q', hq', e'⟩ := mem_conjLowerUnipotent_iff.1 (Subgroup.mem_subgroupOf.1 hj)
    have hnm : m.1⁻¹ * n * m.1 ∈ NOg (w := w) (N := N) := conj_mem_integralUpperUnipotent_of_hasWeakSlope (weakSlope_of_slopeW hm m.2) hn
    rw [← QuotientGroup.out_eq' δ, QuotientGroup.eq, e]
    have eθ : (θ.out : GLw w N) = q * (μ.out.1 * q' * μ.out.1⁻¹) := by
      rw [e']; simp
    rw [eθ, eμ]
    have : (q * (l * m.1 * kk * q' * (l * m.1 * kk)⁻¹) * (l * m.1 * kk))⁻¹ * (q * l * n * m.1 * b) =
        (q'⁻¹ * kk⁻¹) * (m.1⁻¹ * n * m.1) * b := by group
    rw [this]
    exact (KPw w N).mul_mem ((KPw w N).mul_mem ((KPw w N).mul_mem ((KPw w N).inv_mem (Qg_le_subgroup hq'))
      ((KPw w N).inv_mem (integralLevi_le hk1'))) (integralUpperUnipotent_le hnm)) hb
  · rintro ⟨μ, θ⟩ hx
    have h := (hT μ).1 (Finset.mem_sigma.1 hx).1
    rw [coset_F hE μ h _ θ.out.2]
    congr 1
    obtain ⟨k, hk, e⟩ : ∃ k ∈ KPw w N, ((θ.out.1 * μ.out.1 : GLw w N) : GLw w N ⧸ KPw w N).out =
        θ.out.1 * μ.out.1 * k := by
      refine ⟨(θ.out.1 * μ.out.1)⁻¹ * ((θ.out.1 * μ.out.1 : GLw w N) : GLw w N ⧸ KPw w N).out, ?_, by group⟩
      exact QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
    rw [e, Hk.fix_mul hy _ hk]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Matrix SymplecticTransfer.LB
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

variable (w) in
def pw : Ew E w := ((w.valuation_exists_uniformizer E).choose : Ew E w)

theorem valuation_uniformizer₂ : Valued.v (pw w) = WithZero.exp (-1 : ℤ) := by
  rw [pw, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact (w.valuation_exists_uniformizer E).choose_spec

theorem uniformizer_ne_zero₁₄ : pw w ≠ 0 := fun h => by
  have := valuation_uniformizer₂ (w := w); rw [h, map_zero] at this; exact WithZero.exp_ne_zero this.symm

variable (w) in
def pu : (Ew E w)ˣ := Units.mk0 (pw w) uniformizer_ne_zero₁₄

variable (w N) in
def t0 : GLw w N := LocalHeckeLift.dj 1 (pu w)⁻¹

theorem lt1 (i : Fin N) : i.val < 1 ↔ i = 0 := by
  rw [← Fin.val_eq_zero_iff]; omega

theorem firstDiagonal_val (x : (Ew E w)ˣ) (i j : Fin N) :
    (LocalHeckeLift.dj 1 x : GLw w N).val i j = if i = j then (if i = 0 then x.val else 1) else 0 := by
  rw [LocalHeckeLift.partialDiagonal_val, diagonal_apply]
  simp only [lt1]

theorem firstDiagonal_mem_localLevi (x : (Ew E w)ˣ) : (LocalHeckeLift.dj 1 x : GLw w N) ∈ Mw w N :=
  mem_localLevi_iff.2 fun i hi => by rw [firstDiagonal_val, firstDiagonal_val]; simp [hi, Ne.symm hi]

theorem firstDiagonal_pow (x : (Ew E w)ˣ) (s : ℕ) : (LocalHeckeLift.dj 1 x : GLw w N) ^ s = LocalHeckeLift.dj 1 (x ^ s) := by
  induction s with
  | zero => exact Units.ext (by rw [LocalHeckeLift.partialDiagonal_val]; simp)
  | succ s ih => rw [pow_succ, ih, ← LocalHeckeLift.dj_map_mul, pow_succ]

theorem firstDiagonal_comm_localLevi (x : (Ew E w)ˣ) {m : GLw w N} (hm : m ∈ Mw w N) : LocalHeckeLift.dj 1 x * m = m * LocalHeckeLift.dj 1 x := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Units.val_mul, Units.val_mul, LocalHeckeLift.partialDiagonal_val, diagonal_mul, mul_diagonal]
  simp only [lt1]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; simp [mul_comm]
  · subst hi; rw [(mem_localLevi_iff.1 hm j hj).2]; simp
  · subst hj; rw [(mem_localLevi_iff.1 hm i hi).1]; simp
  · simp [hi, hj]

theorem uniformizerDiagonal_mem_localLevi : t0 w N ∈ Mw w N := firstDiagonal_mem_localLevi _

theorem t0_comm {m : GLw w N} (hm : m ∈ Mw w N) : t0 w N * m = m * t0 w N := firstDiagonal_comm_localLevi _ hm

theorem t0_00 : (t0 w N).val 0 0 = (pw w)⁻¹ := by rw [t0, firstDiagonal_val]; simp [pu]

theorem t0_slope : SlopeW w N (t0 w N) := by
  refine ⟨fun i hi => by rw [t0, firstDiagonal_val]; simp [hi], fun i j hi hj => ?_⟩
  rw [t0_00, map_inv₀, valuation_uniformizer₂, t0, firstDiagonal_val]
  have : (1 : WithZero (Multiplicative ℤ)) < (WithZero.exp (-1 : ℤ))⁻¹ := by
    rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  split_ifs <;> simp_all

theorem t0_isDiagFirstEntryValuation : IsDiagFirstEntryValuation w N 1 (t0 w N) := by
  refine ⟨uniformizerDiagonal_mem_localLevi, ?_, fun i j hi hj => ?_⟩
  · rw [t0_00, map_inv₀, valuation_uniformizer₂, ← WithZero.exp_neg]; norm_num
  · rw [t0, firstDiagonal_val]; simp [hi]

end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
