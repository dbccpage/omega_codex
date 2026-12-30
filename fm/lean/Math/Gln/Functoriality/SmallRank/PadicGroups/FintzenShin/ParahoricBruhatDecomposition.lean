import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.ParahoricOrders
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section
open scoped Matrix Classical
open Matrix
set_option linter.unusedSimpArgs false
namespace ArithmeticGroupCohomology.FintzenShinCharacter
noncomputable section
open TameTaylorWilesSystems.ParahoricHeckeTheory
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {a : ℕ}

theorem upperTriangular_mul_apply_eq_zero₂ {x y : Matrix (Fin a) (Fin a) F} (hx : ∀ i j, j < i → x i j = 0) (hy : ∀ i j, j < i → y i j = 0) :
    ∀ i j, j < i → (x * y) i j = 0 := by
  intro i j h
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases e : k < i
  · rw [hx i k e, zero_mul]
  · rw [hy k j (lt_of_lt_of_le h (not_lt.1 e)), mul_zero]

def UTri (F : Type) [Field F] (a : ℕ) : Subgroup (GL (Fin a) F) where
  carrier := {g | (∀ i j, j < i → g.val i j = 0) ∧ ∀ i j, j < i → (g⁻¹).val i j = 0}
  mul_mem' := fun {x y} hx hy => ⟨by simpa using upperTriangular_mul_apply_eq_zero₂ hx.1 hy.1, by
    rw [_root_.mul_inv_rev]; simpa using upperTriangular_mul_apply_eq_zero₂ hy.2 hx.2⟩
  one_mem' := ⟨fun i j h => by simp [Matrix.one_apply_ne (ne_of_gt h)],
    fun i j h => by simp [Matrix.one_apply_ne (ne_of_gt h)]⟩
  inv_mem' := fun {x} hx => ⟨hx.2, by simpa using hx.1⟩

theorem uR_mem_upperTriangular (r : Fin a → F) (j0 : Fin a) (hr : r j0 = 0) (hlow : ∀ j, j < j0 → r j = 0) (s : F) :
    uR r j0 hr s ∈ UTri F a := by
  have key : ∀ s : F, ∀ i j, j < i → (uR r j0 hr s).val i j = 0 := fun s i j h => by
    rw [uR_val_apply, if_neg (ne_of_gt h)]
    by_cases e : i = j0
    · subst e; simp [hlow j h]
    · simp [e]
  exact ⟨key s, by rw [uR_inv_eq_uR_neg]; exact key (-s)⟩

theorem uL_mem_Pb (b : Fin a → ℕ) (c : Fin a → F) (i0 : Fin a) (hc : c i0 = 0) (hle : ∀ i, w (c i) ≤ 1)
    (hlt : ∀ i, b i0 < b i → w (c i) < 1) (s : F) (hs : w s = 1) : uL c i0 hc s ∈ ParahoricUnitGroup w b := by
  have key : ∀ s : F, w s = 1 → ∀ i k, w ((uL c i0 hc s).val i k) ≤ 1 ∧
      (b k < b i → w ((uL c i0 hc s).val i k) < 1) := fun s hs i k => by
    rw [uL_apply]
    by_cases e : k = i0
    · subst e
      by_cases e' : i = k
      · subst e'; simp [hc]
      · simp only [e', if_false, zero_add, if_true, map_mul, hs, one_mul]
        exact ⟨hle i, fun h => hlt i h⟩
    · simp only [e, if_false, add_zero]
      by_cases e' : i = k
      · subst e'; simp
      · simp [e']
  rw [mem_Pb']
  refine ⟨fun i k => ⟨(key s hs i k).1, ?_⟩, fun i k h => (key s hs i k).2 h⟩
  rw [uL_inv_eq_uL_neg]; exact (key (-s) (by simpa using hs) i k).1

theorem elim_step (b : Fin a → ℕ) (g : GL (Fin a) F) (j1 : Fin a) (hj1 : ¬ isPivotColumn₂ g.val j1) :
    ∃ L ∈ ParahoricUnitGroup w b, ∃ U ∈ UTri F a,
      (Finset.univ.filter fun j => ¬ isPivotColumn₂ (L * g * U).val j) ⊂
        Finset.univ.filter fun j => ¬ isPivotColumn₂ g.val j := by
  set x := g.val with hx
  have hdet : x.det ≠ 0 := fun e => by
    have := congrArg det g.mul_inv
    rw [det_mul, ← hx, e, zero_mul, det_one] at this; exact zero_ne_one this
  obtain ⟨j0, hj0, hmin⟩ := (Finset.univ.filter fun j => ¬ isPivotColumn₂ x j).exists_min_image id
    ⟨j1, by simpa using hj1⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hj0 hmin
  have hpiv0 := hj0
  obtain ⟨i2, hi2⟩ : ∃ i, x i j0 ≠ 0 := by
    by_contra h; push Not at h; exact hdet (det_eq_zero_of_column_eq_zero j0 h)
  obtain ⟨i0, hp0, hmax⟩ := (Finset.univ.filter fun i => x i j0 ≠ 0).exists_max_image
    (fun i => toLex (w (x i j0), (b i : ℤ))) ⟨i2, by simpa using hi2⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp0 hmax
  have hm := hp0
  set m := x i0 j0
  have hmax' : ∀ i, x i j0 ≠ 0 → w (x i j0) < w m ∨ (w (x i j0) = w m ∧ (b i : ℤ) ≤ b i0) :=
    fun i h => le_of_lex (hmax i h)
  let c : Fin a → F := fun i => if i = i0 then 0 else x i j0 / m
  let r : Fin a → F := fun j => if j = j0 then 0 else x i0 j / m
  have hc0 : c i0 = 0 := by simp [c]
  have hr0 : r j0 = 0 := by simp [r]
  have hL : uL c i0 hc0 (-1) ∈ ParahoricUnitGroup w b := by
    refine uL_mem_Pb b c i0 hc0 (fun i => ?_) (fun i hi => ?_) _ (by simp)
    · simp only [c]; split_ifs; · simp
      by_cases h : x i j0 = 0; · simp [h]
      rcases hmax' i h with h' | h'
      · exact valuation_div_le_one hm h'.le
      · exact valuation_div_le_one hm h'.1.le
    · have hne : i ≠ i0 := fun e => by rw [e] at hi; exact lt_irrefl _ hi
      simp only [c, if_neg hne]
      by_cases h : x i j0 = 0; · simp [h]
      rcases hmax' i h with h' | h'
      · exact valuation_div_lt_one hm h'
      · have : (b i : ℤ) ≤ b i0 := h'.2
        omega
  have hU : uR r j0 hr0 (-1) ∈ UTri F a := by
    refine uR_mem_upperTriangular r j0 hr0 (fun j hj => ?_) _
    simp only [r, if_neg (ne_of_lt hj)]
    have hp : isPivotColumn₂ x j := by
      by_contra h
      exact absurd (hmin j h) (not_le.2 hj)
    rw [entry_eq_zero_of_piv hp hm (ne_of_lt hj), zero_div]
  refine ⟨_, hL, _, hU, ?_⟩
  set y := (uL c i0 hc0 (-1) * g * uR r j0 hr0 (-1)).val
  have hy : ∀ i j, y i j = if i = i0 then (if j = j0 then m else 0) else x i j - c i * x i0 j := by
    intro i j
    simp only [y, Units.val_mul, mul_columnOperation_apply, uL_neg_one_mul_apply, ← hx]
    by_cases hi : i = i0
    · subst hi
      by_cases hj : j = j0
      · subst hj; simp [hc0, hr0, m]
      · simp [hc0, hj, r, m]; exact dc1 hm
    · simp only [if_neg hi, c, r]
      by_cases hj : j = j0
      · subst hj; simp [m]
      · simp [hj, m]; exact Or.inl (dc2 hm)
  have pres : ∀ j, isPivotColumn₂ x j → isPivotColumn₂ y j := by
    rintro j ⟨i1, h1, h2, h3⟩
    have hj : j ≠ j0 := fun e => hpiv0 (e ▸ ⟨i1, h1, h2, h3⟩)
    have hi1 : i1 ≠ i0 := fun e => hm (by show x i0 j0 = 0; rw [← e]; exact h3 j0 (Ne.symm hj))
    have col : ∀ i, y i j = x i j := fun i => by
      rw [hy]
      by_cases hi : i = i0
      · subst hi; simp [hj, entry_eq_zero_of_piv ⟨i1, h1, h2, h3⟩ hm hj]
      · simp [hi, entry_eq_zero_of_piv ⟨i1, h1, h2, h3⟩ hm hj]
    have row : ∀ j', y i1 j' = x i1 j' := fun j' => by
      rw [hy, if_neg hi1]; simp [c, hi1, h3 j0 (Ne.symm hj)]
    exact ⟨i1, by rw [col]; exact h1, fun i' e => by rw [col]; exact h2 i' e,
      fun j' e => by rw [row]; exact h3 j' e⟩
  have new : isPivotColumn₂ y j0 := ⟨i0, by rw [hy]; simpa using hm, fun i' e => by
    rw [hy, if_neg e]; simp [c, e]; exact dc2 hm, fun j' e => by rw [hy]; simp [e]⟩
  rw [Finset.ssubset_iff_of_subset (fun j => by simpa using mt (pres j))]
  exact ⟨j0, by simpa using hpiv0, by simpa using new⟩

theorem elim (b : Fin a → ℕ) (g : GL (Fin a) F) : ∃ L ∈ ParahoricUnitGroup w b, ∃ U ∈ UTri F a, IsMonomialMatrix₃ (L * g * U) := by
  induction h : (Finset.univ.filter fun j => ¬ isPivotColumn₂ g.val j).card using Nat.strong_induction_on
    generalizing g with
  | _ k ih =>
  by_cases hp : ∀ j, isPivotColumn₂ g.val j
  · exact ⟨1, one_mem _, 1, one_mem _, by simpa using mn_of_forall_piv g hp⟩
  push Not at hp
  obtain ⟨j1, hj1⟩ := hp
  obtain ⟨L, hL, U, hU, hs⟩ := elim_step (w := w) b g j1 hj1
  obtain ⟨L', hL', U', hU', e⟩ := ih _ (h ▸ Finset.card_lt_card hs) _ rfl
  exact ⟨L' * L, mul_mem hL' hL, U * U', mul_mem hU hU', by simpa [mul_assoc] using e⟩
end
end ArithmeticGroupCohomology.FintzenShinCharacter
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.FintzenShinCharacter
variable {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)} {l m : ℕ}

theorem det_one_add {n : ℕ} {x : Matrix (Fin n) (Fin n) (Fv w)} (hx : ∀ i j, Valued.v (x i j) < 1) :
    Valued.v (1 + x).det = 1 := by
  have hle : ∀ i j, Valued.v ((1 + x) i j) ≤ 1 := fun i j => by
    rw [Matrix.add_apply]
    refine Valuation.map_add_le _ ?_ (hx i j).le
    by_cases e : i = j
    · subst e; simp
    · simp [Matrix.one_apply_ne e]
  rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
  have h1 : Valued.v (Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) • ∏ i, (1 + x) ((1 : Equiv.Perm (Fin n)) i) i) = 1 := by
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    exact Valuation.map_one_add_of_lt _ (hx i i)
  have h2 : Valued.v (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      Equiv.Perm.sign σ • ∏ i, (1 + x) (σ i) i) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun σ hσ => ?_
    have hne : σ ≠ 1 := (Finset.mem_erase.1 hσ).1
    obtain ⟨i0, hi0⟩ : ∃ i, σ i ≠ i := by
      by_contra h; push Not at h; exact hne (Equiv.ext h)
    have h3 : Valued.v (∏ i, (1 + x) (σ i) i) < 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), map_mul, map_prod]
      refine lt_mul_le ?_ (Finset.prod_le_one' fun i _ => hle _ _)
      rw [Matrix.add_apply, Matrix.one_apply_ne hi0, zero_add]
      exact hx _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · simpa using h3
    · simpa using h3
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact h2), h1]

variable (w l m) in
def fintzenShinLinearForm (x : Matrix (Fin 4) (Fin 4) (Fv w)) : Fv w :=
  (x 0 2 + x 2 1 + x 1 3 + x 3 0 / l) / (l : Fv w) ^ m

theorem phi_add (x y : Matrix (Fin 4) (Fin 4) (Fv w)) : fintzenShinLinearForm w l m (x + y) = fintzenShinLinearForm w l m x + fintzenShinLinearForm w l m y := by
  simp only [fintzenShinLinearForm, Matrix.add_apply]; ring
theorem phi_sub (x y : Matrix (Fin 4) (Fin 4) (Fv w)) : fintzenShinLinearForm w l m (x - y) = fintzenShinLinearForm w l m x - fintzenShinLinearForm w l m y := by
  simp only [fintzenShinLinearForm, Matrix.sub_apply]; ring
theorem phi_one : fintzenShinLinearForm w l m 1 = 0 := by
  simp [fintzenShinLinearForm, Matrix.one_apply]

theorem phi_le (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) {j : ℕ} {x : Matrix (Fin 4) (Fin 4) (Fv w)}
    (h : InP w (4 * (m : ℤ) + 4 * (j : ℤ)) x) : Valued.v (fintzenShinLinearForm w l m x) ≤ WithZero.exp (-(j : ℤ)) := by
  have p0 : fsPos 0 = 0 := rfl
  have p1 : fsPos 1 = 2 := rfl
  have p2 : fsPos 2 = 1 := rfl
  have p3 : fsPos 3 = 3 := rfl
  have h02 := h 0 2 (m + j) (by rw [p0, p2]; omega)
  have h21 := h 2 1 (m + j) (by rw [p2, p1]; omega)
  have h13 := h 1 3 (m + j) (by rw [p1, p3]; omega)
  have h30 := h 3 0 (m + j + 1) (by rw [p3, p0]; omega)
  have hl : Valued.v (x 3 0 / l) ≤ WithZero.exp (-((m : ℤ) + j)) := by
    rw [map_div₀, hv, div_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), ← WithZero.exp_add]
    exact h30.trans_eq (by congr 1; ring)
  have hn := Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ h02 h21) h13) hl
  rw [fintzenShinLinearForm, map_div₀, FintzenShinCharacter.v_pow hv, div_le_iff₀ (zero_lt_iff.2 WithZero.exp_ne_zero), ← WithZero.exp_add]
  exact hn.trans_eq (by congr 1; ring)

theorem mem_cyclicIwahori_of_filtration (hm : 0 < m) {k : GL (Fin 4) (Fv w)} (h : InP w (4 * (m : ℤ)) (k.val - 1)) : k ∈ CyclicIwahori w := by
  have hlt : ∀ i j, Valued.v ((k.val - 1) i j) < 1 := fun i j => by
    have := fsPos_le i
    have := fsPos_le j
    refine lt_of_le_of_lt (h i j m (by omega)) ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have e : k.val = 1 + (k.val - 1) := by abel
  have hle : ∀ i j, Valued.v (k.val i j) ≤ 1 := fun i j => by
    rw [e, Matrix.add_apply]
    refine Valuation.map_add_le _ ?_ (hlt i j).le
    by_cases e' : i = j
    · subst e'; simp
    · simp [Matrix.one_apply_ne e']
  refine ⟨⟨hle, fun i j hb => ?_⟩, ?_⟩
  · have hne : i ≠ j := fun e' => by rw [e'] at hb; exact lt_irrefl _ hb
    have := hlt i j
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at this
  · rw [e]; exact det_one_add hlt

variable (w m) in
def FintzenShinGroup (hm : 0 < m) : Subgroup (GL (Fin 4) (Fv w)) where
  carrier := {k | InP w (4 * (m : ℤ)) (k.val - 1)}
  mul_mem' := fun {a b} ha hb => by
    have e : (a * b).val - 1 = (a.val - 1) + (b.val - 1) + (a.val - 1) * (b.val - 1) := by
      rw [Units.val_mul]; noncomm_ring
    have ha' : InP w (4 * (m : ℤ)) (a.val - 1) := ha
    have hb' : InP w (4 * (m : ℤ)) (b.val - 1) := hb
    show InP w _ _
    rw [e]
    exact InP.filtration_add₂ (InP.filtration_add₂ ha' hb') (InP.mono (InP.filtration_mul ha' hb') (by omega))
  one_mem' := fun a b n _ => by simp
  inv_mem' := fun {a} ha => by
    have hi : InP w 0 (a⁻¹).val := mem_filtration_zero_of_mem_cyclicIwahori (inv_mem (mem_cyclicIwahori_of_filtration hm ha))
    have e : (a⁻¹).val - 1 = -((a.val - 1) * (a⁻¹).val) := by
      rw [sub_mul, one_mul, ← Units.val_mul, mul_inv_cancel]; simp
    have ha' : InP w (4 * (m : ℤ)) (a.val - 1) := ha
    show InP w _ _
    rw [e]
    exact InP.mono (InP.filtration_neg (InP.filtration_mul ha' hi)) (by omega)

theorem mem_Jfs {hm : 0 < m} {k : GL (Fin 4) (Fv w)} : k ∈ FintzenShinGroup w m hm ↔ InP w (4 * (m : ℤ)) (k.val - 1) := Iff.rfl

theorem phi_val (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) {hm : 0 < m} (k : FintzenShinGroup w m hm) :
    Valued.v (fintzenShinLinearForm w l m k.1.val) ≤ 1 := by
  have : fintzenShinLinearForm w l m k.1.val = fintzenShinLinearForm w l m (k.1.val - 1) := by rw [phi_sub, phi_one, sub_zero]
  rw [this]
  have h0 : InP w (4 * (m : ℤ) + 4 * ((0 : ℕ) : ℤ)) (k.1.val - 1) := by simpa using mem_Jfs.1 k.2
  simpa using phi_le hv h0
end ArithmeticGroupCohomology.FintzenShinCharacter
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.FintzenShinCharacter
variable {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)} {l m : ℕ}

def lamFs (hp : l.Prime) (hl : (l : 𝓞 F) ∈ w.asIdeal) (hc : Nat.card (𝓞 F ⧸ w.asIdeal) = l)
    (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (hm : 0 < m) :
    FintzenShinGroup w m hm →* Multiplicative (ZMod (l ^ m)) where
  toFun k := Multiplicative.ofAdd (reduceModPrimePow₂ w l m (fintzenShinLinearForm w l m k.1.val))
  map_one' := by
    have h : reduceModPrimePow₂ w l m (fintzenShinLinearForm w l m (1 : FintzenShinGroup w m hm).1.val) = ((0 : ℤ) : ZMod (l ^ m)) :=
      reduceModPrimePow_eq hp hv (by simp [phi_one])
    rw [h]; simp
  map_mul' a b := by
    have ha : InP w (4 * (m : ℤ)) (a.1.val - 1) := a.2
    have hb : InP w (4 * (m : ℤ)) (b.1.val - 1) := b.2
    have e : (a * b).1.val = a.1.val + b.1.val + ((a.1.val - 1) * (b.1.val - 1) - 1) := by
      simp only [Subgroup.coe_mul, Units.val_mul]; noncomm_ring
    rw [← ofAdd_add, e, phi_add, phi_add, phi_sub, phi_one, sub_zero]
    congr 1
    exact reduceModPrimePow_add hp hl hc hv (phi_val hv a) (phi_val hv b) (phi_le hv (InP.filtration_mul ha hb))

theorem mem_filtration_of_valued_le {k : ℕ} {x : Matrix (Fin 4) (Fin 4) (Fv w)}
    (h : ∀ a b, Valued.v (x a b) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ))) : InP w (4 * (k : ℤ)) x :=
  fun a b n hn => (h a b).trans (WithZero.exp_le_exp.2 (by
    have := fsPos_le a
    have := fsPos_le b
    push_cast; omega))

theorem Jfs_open (hm : 0 < m) : IsOpen (FintzenShinGroup w m hm : Set (TameTaylorWilesSystems.Gv w 4)) := by
  refine Subgroup.isOpen_mono (H₁ := TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w 4 (m + 1)) ?_ (TameTaylorWilesSystems.UnitaryDatumConstruction₂.isOpen_principalCongruenceSubgroup₂ w 4 (m + 1))
  refine (Subgroup.closure_le _).2 fun g hg => ?_
  exact mem_filtration_of_valued_le hg.2

theorem Jfs_le (hm : 0 < m) : FintzenShinGroup w m hm ≤ TameTaylorWilesSystems.Kx w 4 := fun k hk => by
  have h := mem_cyclicIwahori_of_filtration hm hk
  exact Subgroup.subset_closure ⟨fun i j => ⟨valued_le_one_of_mem_cyclicIwahori h i j, valued_le_one_of_mem_cyclicIwahori (inv_mem h) i j⟩,
    fun i j e => absurd e (lt_irrefl _)⟩

theorem ker_open (hp : l.Prime) (hl : (l : 𝓞 F) ∈ w.asIdeal) (hc : Nat.card (𝓞 F ⧸ w.asIdeal) = l)
    (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (hm : 0 < m) :
    IsOpen (((lamFs hp hl hc hv hm).ker.map (FintzenShinGroup w m hm).subtype : Subgroup (TameTaylorWilesSystems.Gv w 4)) : Set (TameTaylorWilesSystems.Gv w 4)) := by
  refine Subgroup.isOpen_mono (H₁ := TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w 4 (2 * m + 1)) ?_ (TameTaylorWilesSystems.UnitaryDatumConstruction₂.isOpen_principalCongruenceSubgroup₂ w 4 (2 * m + 1))
  refine (Subgroup.closure_le _).2 fun g hg => ?_
  have h2 : InP w (4 * ((2 * m : ℕ) : ℤ)) (g.val - 1) := mem_filtration_of_valued_le hg.2
  have hJ : g ∈ FintzenShinGroup w m hm := InP.mono h2 (by push_cast; omega)
  refine ⟨⟨g, hJ⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  have h3 : InP w (4 * (m : ℤ) + 4 * (m : ℤ)) (g.val - 1) := InP.mono h2 (by push_cast; omega)
  have h4 : Valued.v (fintzenShinLinearForm w l m g.val) ≤ WithZero.exp (-(m : ℤ)) := by
    have := phi_le hv h3
    rwa [phi_sub, phi_one, sub_zero] at this
  have h5 : reduceModPrimePow₂ w l m (fintzenShinLinearForm w l m g.val) = ((0 : ℤ) : ZMod (l ^ m)) := reduceModPrimePow_eq hp hv (by simpa using h4)
  show Multiplicative.ofAdd (reduceModPrimePow₂ w l m (fintzenShinLinearForm w l m g.val)) = 1
  rw [h5]; simp
end ArithmeticGroupCohomology.FintzenShinCharacter
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.FintzenShinCharacter
variable {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)} {l m : ℕ}

def cyclicSucc : Fin 4 → Fin 4 := ![2, 3, 1, 0]

theorem cyclicSucc_ne (a : Fin 4) : cyclicSucc a ≠ a := by revert a; decide

theorem cyc_step (s : Fin 4 → Bool) (h1 : ∃ a, s a = true) (h2 : ∃ b, s b = false) :
    ∃ a, s a = true ∧ s (cyclicSucc a) = false := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  by_contra hc
  push Not at hc
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  simp only [cyclicSucc, Bool.not_eq_false] at h0 h1 h2 h3
  have e0 : (![2, 3, 1, 0] : Fin 4 → Fin 4) 0 = 2 := rfl
  have e1 : (![2, 3, 1, 0] : Fin 4 → Fin 4) 1 = 3 := rfl
  have e2 : (![2, 3, 1, 0] : Fin 4 → Fin 4) 2 = 1 := rfl
  have e3 : (![2, 3, 1, 0] : Fin 4 → Fin 4) 3 = 0 := rfl
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  fin_cases a <;> fin_cases b <;> simp_all

theorem single_mid (M N : Matrix (Fin 4) (Fin 4) (Fv w)) (a b : Fin 4) (t : Fv w) (p q : Fin 4) :
    (M * Matrix.single a b t * N) p q = M p a * t * N b q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · congr 1
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [Matrix.single_apply, hk.symm]
    · simp
  · intro k _ hk
    have : (M * Matrix.single a b t) p k = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun i _ => by simp [Matrix.single_apply, hk.symm]
    rw [this, zero_mul]
  · simp

theorem mono_inv {n : GL (Fin 4) (Fv w)} {π : Equiv.Perm (Fin 4)} (h : ∀ i j, i ≠ π j → n.val i j = 0)
    {k a : Fin 4} (hk : k ≠ π.symm a) : (n⁻¹).val k a = 0 := by
  set j := π.symm a with hj
  have ha : π j = a := by simp [hj]
  have hdet : n.val.det ≠ 0 := fun e => by
    have := congrArg det n.mul_inv
    rw [det_mul, e, zero_mul, det_one] at this; exact zero_ne_one this
  have hne : n.val a j ≠ 0 := fun e => hdet (det_eq_zero_of_column_eq_zero j fun i => by
    by_cases hi : i = a
    · rw [hi]; exact e
    · exact h i j (by rw [ha]; exact hi))
  have h1 : ((n⁻¹).val * n.val) k j = 0 := by
    rw [← Units.val_mul, inv_mul_cancel]; simp [Matrix.one_apply_ne hk]
  rw [Matrix.mul_apply, Finset.sum_eq_single a] at h1
  · exact (mul_eq_zero.1 h1).resolve_right hne
  · intro i _ hi; rw [h i j (by rw [ha]; exact hi), mul_zero]
  · simp

theorem ex_pair (g : GL (Fin 4) (Fv w)) (c : ℕ) (h0 : 0 < c) (h4 : c < 4) : ∃ L ∈ CyclicIwahori w, ∃ a : Fin 4, ∀ (t : Fv w) (p q : Fin 4),
    ¬ (p.val < c ∧ c ≤ q.val) → ((g⁻¹).val * ((L⁻¹).val * Matrix.single a (cyclicSucc a) t * L.val) * g.val) p q = 0 := by
  obtain ⟨L, hL, U, hU, π, hπ⟩ := elim (w := (Valued.v : Valuation (Fv w) _)) fsPosN g
  obtain ⟨a, ha, hb⟩ := cyc_step (fun a => decide ((π.symm a).val < c))
    ⟨π ⟨0, by omega⟩, by simpa using h0⟩ ⟨π ⟨3, by omega⟩, by simpa using (by omega : c ≤ 3)⟩
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at ha hb
  refine ⟨L, hL, a, fun t p q hpq => ?_⟩
  set n := L * g * U with hn
  have e : (g⁻¹).val * ((L⁻¹).val * Matrix.single a (cyclicSucc a) t * L.val) * g.val =
      ((L * g)⁻¹).val * Matrix.single a (cyclicSucc a) t * (L * g).val := by
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]; simp only [Matrix.mul_assoc]
  rw [e, single_mid]
  have eB : L * g = n * U⁻¹ := by rw [hn]; group
  have eI : (L * g)⁻¹ = U * n⁻¹ := by rw [eB]; group
  by_cases hq : q.val < c
  · have : (L * g).val (cyclicSucc a) q = 0 := by
      rw [eB, Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : cyclicSucc a = π k
      · have hk' : π.symm (cyclicSucc a) = k := by simp [hk]
        rw [hU.2 k q (Fin.lt_def.2 (by rw [← hk']; omega)), mul_zero]
      · rw [hπ _ _ hk, zero_mul]
    rw [this, mul_zero]
  · have hp : c ≤ p.val := by
      by_contra h; exact hpq ⟨not_le.1 h, not_lt.1 hq⟩
    have : ((L * g)⁻¹).val p a = 0 := by
      rw [eI, Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = π.symm a
      · rw [hU.1 p k (Fin.lt_def.2 (by rw [hk]; omega)), zero_mul]
      · rw [mono_inv hπ hk, mul_zero]
    rw [this, zero_mul, zero_mul]
end ArithmeticGroupCohomology.FintzenShinCharacter
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.FintzenShinCharacter
variable {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)} {l m : ℕ}

def tExp : Fin 4 → ℕ := ![0, 0, 0, 1]
theorem tExp_spec (a : Fin 4) : fsPos a - fsPos (cyclicSucc a) ≤ 4 * (tExp a : ℤ) := by
  revert a; decide

theorem v_four {x y z u : Fv w} (hx : Valued.v x < 1) (hy : Valued.v y < 1) (hz : Valued.v z < 1)
    (hu : Valued.v u = 1) : Valued.v (x + y + z + u) = 1 := by
  have h : Valued.v (x + y + z) < 1 := Valuation.map_add_lt _ (Valuation.map_add_lt _ hx hy) hz
  rw [Valuation.map_add_eq_of_lt_right _ (by rw [hu]; exact h), hu]

theorem exp_neg_lt : WithZero.exp (-1 : ℤ) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem small_div (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) {x y : Fv w} (hx : Valued.v x < 1)
    (hy : Valued.v y < 1) : Valued.v (x * y / l) < 1 := by
  rw [map_div₀, map_mul, hv, div_lt_one₀ (zero_lt_iff.2 WithZero.exp_ne_zero)]
  calc Valued.v x * Valued.v y ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-1 : ℤ) :=
        mul_le_mul' (lt_one_le hx) (lt_one_le hy)
    _ < WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add, WithZero.exp_lt_exp]; omega

theorem small_l (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) {x : Fv w} (hx : Valued.v x ≤ 1) :
    Valued.v ((l : Fv w) * x) < 1 := by
  rw [map_mul, hv]; exact lt_mul_le exp_neg_lt hx

theorem v_mul_lt {x y : Fv w} (hx : Valued.v x < 1) (hy : Valued.v y ≤ 1) : Valued.v (x * y) < 1 := by
  rw [map_mul]; exact lt_mul_le hx hy
theorem v_mul_lt' {x y : Fv w} (hx : Valued.v x ≤ 1) (hy : Valued.v y < 1) : Valued.v (x * y) < 1 := by
  rw [map_mul]; exact le_mul_lt hx hy

theorem phi_X (A C : Matrix (Fin 4) (Fin 4) (Fv w)) (a b : Fin 4) (t : Fv w) :
    fintzenShinLinearForm w l m (A * Matrix.single a b t * C) = (t / (l : Fv w) ^ m) *
      (A 0 a * C b 2 + A 2 a * C b 1 + A 1 a * C b 3 + A 3 a * C b 0 / l) := by
  simp only [fintzenShinLinearForm, single_mid]; ring

theorem val_X (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) {A C : GL (Fin 4) (Fv w)} (hA : A ∈ CyclicIwahori w)
    (hC : C ∈ CyclicIwahori w) (a : Fin 4) :
    Valued.v (fintzenShinLinearForm w l m (A.val * Matrix.single a (cyclicSucc a) ((l : Fv w) ^ (m + tExp a)) * C.val)) = 1 := by
  have hl := l_ne hv
  have hm0 : (l : Fv w) ^ m ≠ 0 := pow_ne_zero _ hl
  have main : ∀ i j, Valued.v (A.val i i * C.val j j) = 1 := fun i j => by
    rw [map_mul, valued_diag_eq_one_of_mem_cyclicIwahori hA, valued_diag_eq_one_of_mem_cyclicIwahori hC, one_mul]
  rw [phi_X]
  have h0 : Valued.v ((1 : Fv w) * (A.val 0 0 * C.val 2 2 + A.val 2 0 * C.val 2 1 + A.val 1 0 * C.val 2 3 +
      A.val 3 0 * C.val 2 0 / l)) = 1 := by
    rw [one_mul, show A.val 0 0 * C.val 2 2 + A.val 2 0 * C.val 2 1 + A.val 1 0 * C.val 2 3 +
      A.val 3 0 * C.val 2 0 / l = A.val 2 0 * C.val 2 1 + A.val 1 0 * C.val 2 3 +
      A.val 3 0 * C.val 2 0 / l + A.val 0 0 * C.val 2 2 by ring]
    exact v_four (v_mul_lt (valued_lt_one_of_mem_cyclicIwahori hA (by decide)) (valued_le_one_of_mem_cyclicIwahori hC _ _)) (v_mul_lt (valued_lt_one_of_mem_cyclicIwahori hA (by decide)) (valued_le_one_of_mem_cyclicIwahori hC _ _))
      (small_div hv (valued_lt_one_of_mem_cyclicIwahori hA (by decide)) (valued_lt_one_of_mem_cyclicIwahori hC (by decide))) (main 0 2)
  have h2 : Valued.v ((1 : Fv w) * (A.val 0 2 * C.val 1 2 + A.val 2 2 * C.val 1 1 + A.val 1 2 * C.val 1 3 +
      A.val 3 2 * C.val 1 0 / l)) = 1 := by
    rw [one_mul, show A.val 0 2 * C.val 1 2 + A.val 2 2 * C.val 1 1 + A.val 1 2 * C.val 1 3 +
      A.val 3 2 * C.val 1 0 / l = A.val 0 2 * C.val 1 2 + A.val 1 2 * C.val 1 3 +
      A.val 3 2 * C.val 1 0 / l + A.val 2 2 * C.val 1 1 by ring]
    exact v_four (v_mul_lt' (valued_le_one_of_mem_cyclicIwahori hA _ _) (valued_lt_one_of_mem_cyclicIwahori hC (by decide))) (v_mul_lt (valued_lt_one_of_mem_cyclicIwahori hA (by decide)) (valued_le_one_of_mem_cyclicIwahori hC _ _))
      (small_div hv (valued_lt_one_of_mem_cyclicIwahori hA (by decide)) (valued_lt_one_of_mem_cyclicIwahori hC (by decide))) (main 2 1)
  have h1 : Valued.v ((1 : Fv w) * (A.val 0 1 * C.val 3 2 + A.val 2 1 * C.val 3 1 + A.val 1 1 * C.val 3 3 +
      A.val 3 1 * C.val 3 0 / l)) = 1 := by
    rw [one_mul, show A.val 0 1 * C.val 3 2 + A.val 2 1 * C.val 3 1 + A.val 1 1 * C.val 3 3 +
      A.val 3 1 * C.val 3 0 / l = A.val 0 1 * C.val 3 2 + A.val 2 1 * C.val 3 1 +
      A.val 3 1 * C.val 3 0 / l + A.val 1 1 * C.val 3 3 by ring]
    exact v_four (v_mul_lt' (valued_le_one_of_mem_cyclicIwahori hA _ _) (valued_lt_one_of_mem_cyclicIwahori hC (by decide))) (v_mul_lt' (valued_le_one_of_mem_cyclicIwahori hA _ _) (valued_lt_one_of_mem_cyclicIwahori hC (by decide)))
      (small_div hv (valued_lt_one_of_mem_cyclicIwahori hA (by decide)) (valued_lt_one_of_mem_cyclicIwahori hC (by decide))) (main 1 3)
  have h3 : Valued.v ((l : Fv w) * (A.val 0 3 * C.val 0 2 + A.val 2 3 * C.val 0 1 + A.val 1 3 * C.val 0 3 +
      A.val 3 3 * C.val 0 0 / l)) = 1 := by
    rw [show (l : Fv w) * (A.val 0 3 * C.val 0 2 + A.val 2 3 * C.val 0 1 + A.val 1 3 * C.val 0 3 +
      A.val 3 3 * C.val 0 0 / l) = (l : Fv w) * (A.val 0 3 * C.val 0 2) + (l : Fv w) * (A.val 2 3 * C.val 0 1) +
      (l : Fv w) * (A.val 1 3 * C.val 0 3) + A.val 3 3 * C.val 0 0 by field_simp]
    have hI : ∀ i j i' j', Valued.v (A.val i j * C.val i' j') ≤ 1 := fun i j i' j' => by
      rw [map_mul]; exact mul_le_one' (valued_le_one_of_mem_cyclicIwahori hA _ _) (valued_le_one_of_mem_cyclicIwahori hC _ _)
    exact v_four (small_l hv (hI _ _ _ _)) (small_l hv (hI _ _ _ _)) (small_l hv (hI _ _ _ _)) (main 3 0)
  have t0 : ∀ a : Fin 4, tExp a = 0 → (l : Fv w) ^ (m + tExp a) / (l : Fv w) ^ m = 1 := fun a e => by
    rw [e, add_zero, div_self hm0]
  have t3 : (l : Fv w) ^ (m + tExp 3) / (l : Fv w) ^ m = l := by
    rw [show tExp 3 = 1 from rfl, pow_add, pow_one, mul_div_cancel_left₀ _ hm0]
  fin_cases a
  · show Valued.v ((l : Fv w) ^ (m + tExp 0) / (l : Fv w) ^ m * (A.val 0 0 * C.val 2 2 + A.val 2 0 * C.val 2 1 +
      A.val 1 0 * C.val 2 3 + A.val 3 0 * C.val 2 0 / l)) = 1
    rw [t0 0 rfl]; exact h0
  · show Valued.v ((l : Fv w) ^ (m + tExp 1) / (l : Fv w) ^ m * (A.val 0 1 * C.val 3 2 + A.val 2 1 * C.val 3 1 +
      A.val 1 1 * C.val 3 3 + A.val 3 1 * C.val 3 0 / l)) = 1
    rw [t0 1 rfl]; exact h1
  · show Valued.v ((l : Fv w) ^ (m + tExp 2) / (l : Fv w) ^ m * (A.val 0 2 * C.val 1 2 + A.val 2 2 * C.val 1 1 +
      A.val 1 2 * C.val 1 3 + A.val 3 2 * C.val 1 0 / l)) = 1
    rw [t0 2 rfl]; exact h2
  · show Valued.v ((l : Fv w) ^ (m + tExp 3) / (l : Fv w) ^ m * (A.val 0 3 * C.val 0 2 + A.val 2 3 * C.val 0 1 +
      A.val 1 3 * C.val 0 3 + A.val 3 3 * C.val 0 0 / l)) = 1
    rw [t3]; exact h3

theorem single_cyclicSucc_mem_filtration (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (a : Fin 4) :
    InP w (4 * (m : ℤ)) (Matrix.single a (cyclicSucc a) ((l : Fv w) ^ (m + tExp a))) := by
  refine single_mem_filtration a _ ?_
  rw [v_pow hv, WithZero.exp_le_exp]
  have := tExp_spec a
  push_cast; omega

theorem cusp_fs (hp : l.Prime) (hl : (l : 𝓞 F) ∈ w.asIdeal) (hc : Nat.card (𝓞 F ⧸ w.asIdeal) = l)
    (hv : Valued.v (l : Fv w) = WithZero.exp (-1 : ℤ)) (hm : 0 < m) (y : Multiplicative (ZMod (l ^ m)) →* ℂˣ)
    (hy : y ≠ 1) (g : TameTaylorWilesSystems.Gv w 4) (c : ℕ) (h0 : 0 < c) (h4 : c < 4) :
    ∃ u : FintzenShinGroup w m hm, (∀ a b : Fin 4, ¬ (a.val < c ∧ c ≤ b.val) →
      (g⁻¹ * u * g).val a b = (1 : Matrix (Fin 4) (Fin 4) (Fv w)) a b) ∧ y (lamFs hp hl hc hv hm u) ≠ 1 := by
  obtain ⟨L, hL, a, hX⟩ := ex_pair g c h0 h4
  set Y := Matrix.single a (cyclicSucc a) ((l : Fv w) ^ (m + tExp a)) with hY
  set X := (L⁻¹).val * Y * L.val with hXd
  have hXP : InP w (4 * (m : ℤ)) X :=
    InP.mono (InP.filtration_mul (InP.filtration_mul (mem_filtration_zero_of_mem_cyclicIwahori (inv_mem hL)) (single_cyclicSucc_mem_filtration hv a)) (mem_filtration_zero_of_mem_cyclicIwahori hL)) (by omega)
  have hYY : Y * Y = 0 := by
    rw [hY, Matrix.single_mul_single_of_ne _ _ _ _ (cyclicSucc_ne a)]
  have hLL : L.val * (L⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; simp
  have hXX : X * X = 0 := by
    have : X * X = (L⁻¹).val * Y * (L.val * (L⁻¹).val) * Y * L.val := by simp only [hXd, Matrix.mul_assoc]
    rw [this, hLL, Matrix.mul_one, Matrix.mul_assoc ((L⁻¹).val), hYY]; simp
  let u : GL (Fin 4) (Fv w) := ⟨1 + X, 1 - X, by
    rw [show (1 + X) * (1 - X) = 1 - X * X by noncomm_ring, hXX, sub_zero], by
    rw [show (1 - X) * (1 + X) = 1 - X * X by noncomm_ring, hXX, sub_zero]⟩
  have huv : u.val = 1 + X := rfl
  have huJ : u ∈ FintzenShinGroup w m hm := by
    rw [mem_Jfs, huv, add_sub_cancel_left]; exact hXP
  refine ⟨⟨u, huJ⟩, fun p q hpq => ?_, ?_⟩
  · have e : (g⁻¹ * u * g).val = 1 + (g⁻¹).val * X * g.val := by
      rw [Units.val_mul, Units.val_mul, huv, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
        ← Units.val_mul, inv_mul_cancel]; simp
    rw [e, Matrix.add_apply, hX _ p q hpq, add_zero]
  · have : NeZero (l ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
    show y (Multiplicative.ofAdd (reduceModPrimePow₂ w l m (fintzenShinLinearForm w l m u.val))) ≠ 1
    refine psi_ne y hy (isUnit_reduceModPrimePow hp hl hc hv hm ?_)
    rw [huv, phi_add, phi_one, zero_add]
    exact val_X hv (inv_mem hL) hL a
end ArithmeticGroupCohomology.FintzenShinCharacter
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.FintzenShinCharacter
variable {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)} {s : ℕ}

def SmallM (w : HeightOneSpectrum (𝓞 F)) (s : ℕ) (x : Matrix (Fin 2) (Fin 2) (Fv w)) : Prop :=
  (∀ i j, Valued.v (x i j) ≤ WithZero.exp (-(s : ℤ))) ∧ Valued.v (x 1 0) ≤ WithZero.exp (-(s + 1 : ℤ))

def IsIwahoriOrderElement (w : HeightOneSpectrum (𝓞 F)) (x : Matrix (Fin 2) (Fin 2) (Fv w)) : Prop :=
  (∀ i j, Valued.v (x i j) ≤ 1) ∧ Valued.v (x 1 0) ≤ WithZero.exp (-1 : ℤ)

theorem exp_s_le : WithZero.exp (-(s : ℤ)) ≤ 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega

theorem v_mul_exp {a b : Fv w} {p q : ℤ} (ha : Valued.v a ≤ WithZero.exp p) (hb : Valued.v b ≤ WithZero.exp q) :
    Valued.v (a * b) ≤ WithZero.exp (p + q) := by
  rw [map_mul, WithZero.exp_add]; exact mul_le_mul' ha hb

theorem v_mul_one {a b : Fv w} {p : ℤ} (ha : Valued.v a ≤ WithZero.exp p) (hb : Valued.v b ≤ 1) :
    Valued.v (a * b) ≤ WithZero.exp p := by
  have := v_mul_exp (q := 0) ha (by simpa using hb)
  simpa using this

theorem one_mul_v {a b : Fv w} {p : ℤ} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ WithZero.exp p) :
    Valued.v (a * b) ≤ WithZero.exp p := by
  rw [mul_comm]; exact v_mul_one hb ha

theorem small_conj {k k' x : Matrix (Fin 2) (Fin 2) (Fv w)} (hk : IsIwahoriOrderElement w k) (hk' : IsIwahoriOrderElement w k') (hx : SmallM w s x) :
    SmallM w s (k * x * k') := by
  have ent : ∀ i j, (k * x * k') i j = k i 0 * x 0 0 * k' 0 j + k i 0 * x 0 1 * k' 1 j +
      (k i 1 * x 1 0 * k' 0 j + k i 1 * x 1 1 * k' 1 j) := fun i j => by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  refine ⟨fun i j => ?_, ?_⟩
  · rw [ent]
    have t : ∀ a b, Valued.v (k i a * x a b * k' b j) ≤ WithZero.exp (-(s : ℤ)) := fun a b =>
      v_mul_one (one_mul_v (hk.1 i a) (hx.1 a b)) (hk'.1 b j)
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (t 0 0) (t 0 1)) (Valuation.map_add_le _ (t 1 0) (t 1 1))
  · rw [ent]
    have e : (-(s : ℤ)) + -1 = -(s + 1 : ℤ) := by ring
    have t0 : ∀ b, Valued.v (k 1 0 * x 0 b * k' b 0) ≤ WithZero.exp (-(s + 1 : ℤ)) := fun b => by
      rw [show k 1 0 * x 0 b * k' b 0 = x 0 b * k 1 0 * k' b 0 by ring, ← e]
      exact v_mul_one (v_mul_exp (hx.1 0 b) hk.2) (hk'.1 b 0)
    have t1 : Valued.v (k 1 1 * x 1 0 * k' 0 0) ≤ WithZero.exp (-(s + 1 : ℤ)) :=
      v_mul_one (one_mul_v (hk.1 1 1) hx.2) (hk'.1 0 0)
    have t2 : Valued.v (k 1 1 * x 1 1 * k' 1 0) ≤ WithZero.exp (-(s + 1 : ℤ)) := by
      rw [← e]; exact v_mul_exp (one_mul_v (hk.1 1 1) (hx.1 1 1)) hk'.2
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (t0 0) (t0 1)) (Valuation.map_add_le _ t1 t2)

theorem small_add {x y : Matrix (Fin 2) (Fin 2) (Fv w)} (hx : SmallM w s x) (hy : SmallM w s y) : SmallM w s (x + y) :=
  ⟨fun i j => Valuation.map_add_le _ (hx.1 i j) (hy.1 i j), Valuation.map_add_le _ hx.2 hy.2⟩

theorem small_int (hs : 0 < s) {x : Matrix (Fin 2) (Fin 2) (Fv w)} (hx : SmallM w s x) : IsIwahoriOrderElement w (1 + x) := by
  have h1 : ∀ i j, Valued.v ((1 : Matrix (Fin 2) (Fin 2) (Fv w)) i j) ≤ 1 := fun i j => by
    by_cases e : i = j
    · subst e; simp
    · simp [Matrix.one_apply_ne e]
  refine ⟨fun i j => Valuation.map_add_le _ (h1 i j) ((hx.1 i j).trans exp_s_le), ?_⟩
  rw [Matrix.add_apply, Matrix.one_apply_ne (by decide), zero_add]
  exact hx.2.trans (WithZero.exp_le_exp.2 (by omega))

theorem small_right {x k : Matrix (Fin 2) (Fin 2) (Fv w)} (hx : SmallM w s x) (hk : IsIwahoriOrderElement w k) : SmallM w s (x * k) := by
  have h1 : IsIwahoriOrderElement w (1 : Matrix (Fin 2) (Fin 2) (Fv w)) := by
    refine ⟨fun i j => ?_, by simp⟩
    by_cases e : i = j
    · subst e; simp
    · simp [Matrix.one_apply_ne e]
  simpa using small_conj h1 hk hx

theorem isIwahoriOrderElement_one : IsIwahoriOrderElement w (1 : Matrix (Fin 2) (Fin 2) (Fv w)) := by
  refine ⟨fun i j => ?_, by simp⟩
  by_cases e : i = j
  · subst e; simp
  · simp [Matrix.one_apply_ne e]

theorem mem_iwahori_of_sub_one_small (hs : 0 < s) {a : GL (Fin 2) (Fv w)} (h : SmallM w s (a.val - 1)) :
    a ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup (Valued.v : Valuation (Fv w) _) (fun i : Fin 2 => i.val) := by
  have hlt : ∀ i j, Valued.v ((a.val - 1) i j) < 1 := fun i j => by
    refine lt_of_le_of_lt (h.1 i j) ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have e : a.val = 1 + (a.val - 1) := by abel
  have hi : IsIwahoriOrderElement w a.val := by rw [e]; exact small_int hs h
  refine ⟨⟨hi.1, fun i j hb => ?_⟩, ?_⟩
  · have hne : i ≠ j := fun e' => by rw [e'] at hb; exact lt_irrefl _ hb
    have := hlt i j
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at this
  · rw [e]; exact det_one_add hlt

theorem isIwahoriOrderElement_of_mem_parahoric {a : GL (Fin 2) (Fv w)} (h : a ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup (Valued.v : Valuation (Fv w) _) (fun i : Fin 2 => i.val)) :
    IsIwahoriOrderElement w a.val :=
  ⟨fun i j => ((TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 h).1 i j).1, lt_one_le ((TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 h).2 1 0 (by simp))⟩

variable (w s) in
def SmallCongruenceGroup (hs : 0 < s) : Subgroup (GL (Fin 2) (Fv w)) where
  carrier := {k | SmallM w s (k.val - 1)}
  mul_mem' := fun {a b} ha hb => by
    have e : (a * b).val - 1 = (a.val - 1) * b.val + (b.val - 1) := by
      rw [Units.val_mul]; noncomm_ring
    have hb' : IsIwahoriOrderElement w b.val := isIwahoriOrderElement_of_mem_parahoric (mem_iwahori_of_sub_one_small hs hb)
    show SmallM w s _
    rw [e]
    exact small_add (small_right ha hb') hb
  one_mem' := by
    show SmallM w s _
    simp [SmallM]
  inv_mem' := fun {a} ha => by
    have hi : IsIwahoriOrderElement w (a⁻¹).val := isIwahoriOrderElement_of_mem_parahoric (inv_mem (mem_iwahori_of_sub_one_small hs ha))
    have e : (a⁻¹).val - 1 = (-(a.val - 1)) * (a⁻¹).val := by
      rw [neg_mul, sub_mul, one_mul, ← Units.val_mul, mul_inv_cancel]; simp
    have hn : SmallM w s (-(a.val - 1)) :=
      ⟨fun i j => by rw [Matrix.neg_apply, Valuation.map_neg]; exact ha.1 i j, by
        rw [Matrix.neg_apply, Valuation.map_neg]; exact ha.2⟩
    show SmallM w s _
    rw [e]
    exact small_right hn hi

theorem isJm_smallCongruenceGroup (hs : 0 < s) : IsIwahoriCongruenceSubgroup w s (SmallCongruenceGroup w s hs) := fun g => by
  have e : (g.val - 1) 1 0 = g.val 1 0 := by
    rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]
  show SmallM w s _ ↔ _
  rw [SmallM, e]

theorem Jsm_open (hs : 0 < s) : IsOpen (SmallCongruenceGroup w s hs : Set (TameTaylorWilesSystems.Gv w 2)) := by
  refine Subgroup.isOpen_mono (H₁ := TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w 2 (s + 1)) ?_ (TameTaylorWilesSystems.UnitaryDatumConstruction₂.isOpen_principalCongruenceSubgroup₂ w 2 (s + 1))
  refine (Subgroup.closure_le _).2 fun g hg => ?_
  have h2 := hg.2
  refine ⟨fun i j => (h2 i j).trans (WithZero.exp_le_exp.2 (by push_cast; omega)), ?_⟩
  exact (h2 1 0).trans (WithZero.exp_le_exp.2 (by push_cast; omega))

theorem Jsm_le (hs : 0 < s) : SmallCongruenceGroup w s hs ≤ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := fun k hk =>
  Subgroup.subset_closure (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 (mem_iwahori_of_sub_one_small hs hk))

theorem isIwahoriOrderElement_of_mem_iwahori {k : GL (Fin 2) (Fv w)} (h : k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) : IsIwahoriOrderElement w k.val := by
  have h' := ((TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx F w 2 (fun i => i.val) (fun i => i.val) 1).2.1 k).1 h
  exact ⟨fun i j => (h'.1 i j).1, lt_one_le (h'.2 1 0 (by simp))⟩

theorem Jsm_normal (hs : 0 < s) : ((SmallCongruenceGroup w s hs).subgroupOf (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  have hk := isIwahoriOrderElement_of_mem_iwahori g.2
  have hk' := isIwahoriOrderElement_of_mem_iwahori (inv_mem g.2)
  have hx : SmallM w s ((n : GL (Fin 2) (Fv w)).val - 1) := hn
  have e : (((g * n * g⁻¹ : TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) : GL (Fin 2) (Fv w))).val - 1 =
      (g : GL (Fin 2) (Fv w)).val * ((n : GL (Fin 2) (Fv w)).val - 1) * ((g : GL (Fin 2) (Fv w))⁻¹).val := by
    have h1 : (g : GL (Fin 2) (Fv w)).val * ((g : GL (Fin 2) (Fv w))⁻¹).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]; simp
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
  show SmallM w s _
  rw [e]
  exact small_conj hk hk' hx
end ArithmeticGroupCohomology.FintzenShinCharacter
end
end
section
open NumberField
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
theorem fsEx : FintzenShinPairExists₂ := by
  intro F _ _ w l m hp hm hd
  obtain ⟨hl, hc, hv⟩ := hd
  refine ⟨⟨FintzenShinCharacter.FintzenShinGroup w m hm, FintzenShinCharacter.lamFs hp hl hc hv hm, fun k => Iff.rfl, fun k n h => ?_, ?_⟩,
    FintzenShinCharacter.SmallCongruenceGroup w m hm, FintzenShinCharacter.isJm_smallCongruenceGroup hm, FintzenShinCharacter.Jsm_open hm, FintzenShinCharacter.Jsm_le hm, FintzenShinCharacter.Jsm_normal hm⟩
  · exact FintzenShinCharacter.reduceModPrimePow_eq hp hv h
  · exact ⟨⟨FintzenShinCharacter.Jfs_open hm, FintzenShinCharacter.Jfs_le hm, FintzenShinCharacter.ker_open hp hl hc hv hm⟩,
      fun y hy g c h0 h4 => FintzenShinCharacter.cusp_fs hp hl hc hv hm y hy g c h0 h4⟩
end ArithmeticGroupCohomology
end
end
