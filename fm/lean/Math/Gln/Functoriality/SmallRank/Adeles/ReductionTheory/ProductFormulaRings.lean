import Mathlib
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ClassGroupAndUnits
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
section
open Matrix Set
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Red
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {R : Type} [CommRing R] (p : ι → Prop) [DecidablePred p]
def T (f : ι → ι) (M : Matrix ι ι R) : Matrix ι ι R := of fun a => if p a then M a else Pi.single (f a) 1
def Blk (M : Matrix ι ι R) : Prop := ∀ a c, p a → ¬ p c → M a c = 0
variable {p}
theorem T_mul {P : Matrix ι ι R} (h : Blk p P) (f) (M : Matrix ι ι R) : T p f (P * M) = T p id P * T p f M := by
  ext a c
  by_cases ha : p a
  · simp only [T, of_apply, ha, if_true, mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : p x
    · simp [hx]
    · simp [h a x ha hx]
  · simp [T, mul_apply, ha, Pi.single_apply]
theorem T_map {S : Type} [CommRing S] (φ : R →+* S) (f) (M : Matrix ι ι R) : (T p f M).map φ = T p f (M.map φ) := by
  ext a c
  by_cases ha : p a <;> simp [T, ha, Pi.single_apply, apply_ite φ]
theorem T_up [LinearOrder ι] {b : Matrix ι ι R} (h : b.IsUpperTriangular) :
    (T p id b).det = ∏ a, if p a then b a a else 1 := by
  rw [det_of_isUpperTriangular]
  · exact Finset.prod_congr rfl fun a _ => by by_cases ha : p a <;> simp [T, ha]
  · intro a c hc
    by_cases ha : p a
    · simp [T, ha, h hc]
    · simp [T, ha, Pi.single_apply, (show c < a from hc).ne]
theorem Blk.inv {g : GL ι R} (h : Blk p g.val) : Blk p (g⁻¹).val := by
  have : Invertible g.val := g.invertible
  have h1 : g.val.BlockTriangular fun a => if p a then (1 : ℕ) else 0 := fun a c e => by
    refine h a c ?_ ?_ <;> by_cases ha : p a <;> by_cases hc : p c <;> simp_all
  intro a c ha hc
  rw [Matrix.coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular h1 (by simp [ha, hc])
theorem Blk.mul {a b : Matrix ι ι R} (h : Blk p a) (h' : Blk p b) : Blk p (a * b) := fun i j hi hj => by
  rw [mul_apply]
  exact Finset.sum_eq_zero fun x _ => by
    by_cases hx : p x
    · rw [h' x j hx hj, mul_zero]
    · rw [h i x hi hx, zero_mul]
theorem exists_f {F : Type} [Field F] {γ : Matrix ι ι F} (h : γ.det ≠ 0) : ∃ f, (T p f γ).det ≠ 0 := by
  suffices H : ∀ s : Finset ι, ∃ f, (T (· ∉ s) f γ).det ≠ 0 by
    obtain ⟨f, hf⟩ := H (Finset.univ.filter (¬ p ·))
    refine ⟨f, ?_⟩
    convert hf using 2
    ext a c; simp [T]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, by convert h using 2; ext a c; simp [T]⟩
  | insert a s ha ih =>
    obtain ⟨f, hf⟩ := ih
    rw [det_eq_sum_mul_adjugate_row _ a] at hf
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    refine ⟨Function.update f a c, ?_⟩
    convert right_ne_zero_of_mul hc using 1
    rw [adjugate_apply]
    congr 1
    ext x y
    by_cases e : x = a
    · subst e; simp [T]
    · simp [T, e, updateRow_ne e]
end
variable {F A : Type} [Field F] [CommRing A] [Nontrivial A] [TopologicalSpace A] [IsTopologicalRing A]
def IsLogModule (φ : F →+* A) (L : A → ℝ) : Prop := (∀ x y, IsUnit x → IsUnit y → L (x * y) = L x + L y) ∧
  (∀ x, x ≠ 0 → L (φ x) = 0) ∧ ∀ C, IsCompact C → ∃ B, ∀ x ∈ C, IsUnit x → L x ≤ B
variable {φ : F →+* A} {L : A → ℝ}
theorem IsLogModule.one (h : IsLogModule φ L) : L 1 = 0 := by simpa using h.2.1 1 one_ne_zero
theorem IsLogModule.prod (h : IsLogModule φ L) {κ : Type} (s : Finset κ) {x : κ → A} (hx : ∀ a, IsUnit (x a)) :
    L (∏ a ∈ s, x a) = ∑ a ∈ s, L (x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, h.1 _ _ (hx a) (IsUnit.prod_iff.2 fun a _ => hx a), ih]
theorem ent_cpt {C : Set A} (hC : IsCompact C) : IsCompact {m : Matrix ι ι A | ∀ a b, m a b ∈ C} :=
  isCompact_pi_infinite (s := fun _ : ι => {r : ι → A | ∀ b, r b ∈ C}) fun _ => isCompact_pi_infinite fun _ => hC
theorem IsLogModule.bd (h : IsLogModule φ L) {C : Set A} (hC : IsCompact C) (p : ι → Prop) [DecidablePred p] (g : Matrix ι ι A) :
    ∃ B, ∀ f (M : Matrix ι ι A), (∀ a b, M a b ∈ C) → IsUnit (T p f (M * g)).det → L (T p f (M * g)).det ≤ B := by
  obtain ⟨B, hB⟩ := h.2.2 _ (isCompact_iUnion fun f : ι → ι => (ent_cpt (ι := ι) hC).image
    (f := fun M => (T p f (M * g)).det) (Continuous.matrix_det (continuous_matrix fun a c => by
      by_cases ha : p a
      · simp only [T, of_apply, ha, if_true]
        exact (continuous_id.matrix_mul continuous_const).matrix_elem a c
      · simp only [T, of_apply, ha, if_false]; exact continuous_const)))
  exact ⟨B, fun f M h1 h2 => hB _ (mem_iUnion.2 ⟨f, M, h1, rfl⟩) h2⟩
variable [LinearOrder ι]
theorem up_unit {b : GL ι A} (h : b.val.IsUpperTriangular) (a : ι) : IsUnit (b.val a a) := by
  have := (isUnit_iff_isUnit_det _).1 b.isUnit
  rw [det_of_isUpperTriangular h] at this
  exact IsUnit.prod_iff.1 this a (Finset.mem_univ a)
def DiagonalLogSum (L : A → ℝ) (p : ι → Prop) [DecidablePred p] (b : GL ι A) : ℝ := ∑ a, if p a then L (b.val a a) else 0
theorem IsLogModule.isUnit_det_T_and_eq_Ds (h : IsLogModule φ L) (p : ι → Prop) [DecidablePred p] {b : GL ι A} (hb : b.val.IsUpperTriangular) :
    IsUnit (T p id b.val).det ∧ L (T p id b.val).det = DiagonalLogSum L p b := by
  have : ∀ a, IsUnit (if p a then b.val a a else 1) := fun a => by
    split_ifs; exacts [up_unit hb a, isUnit_one]
  rw [T_up hb, h.prod _ this]
  exact ⟨IsUnit.prod_iff.2 fun a _ => this a, Finset.sum_congr rfl fun a _ => by split_ifs; exacts [rfl, h.one]⟩
theorem up_blk {p : ι → Prop} (hp : ∀ a c, p a → ¬ p c → c < a) {b : Matrix ι ι A} (hb : b.IsUpperTriangular) :
    Blk p b := fun a c h1 h2 => hb (hp a c h1 h2)
theorem IsLogModule.low (h : IsLogModule φ L) {C : Set A} (hC : IsCompact C) {p : ι → Prop} [DecidablePred p]
    (hp : ∀ a c, p a → ¬ p c → c < a) (g : GL ι A) : ∃ B, ∀ (γ : GL ι F) (b k : GL ι A), (∀ a c, k.val a c ∈ C) →
    b.val.IsUpperTriangular → GeneralLinearGroup.map φ γ * g = b * k → -B ≤ DiagonalLogSum L p b := by
  obtain ⟨B, hB⟩ := h.bd hC p (g⁻¹).val
  refine ⟨B, fun γ b k hk hb e => ?_⟩
  obtain ⟨f, hf⟩ := exists_f (p := p) γ.det_ne_zero
  have e1 : γ.val.map φ = b.val * (k.val * (g⁻¹).val) := by
    rw [← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← e, mul_inv_cancel_right]; rfl
  have e2 : φ (T p f γ.val).det = (T p id b.val).det * (T p f (k.val * (g⁻¹).val)).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, T_map, e1, T_mul (up_blk hp hb), det_mul]
  have u : IsUnit (T p f (k.val * (g⁻¹).val)).det := isUnit_of_mul_isUnit_right (e2 ▸ (IsUnit.mk0 _ hf).map φ)
  have := h.2.1 _ hf
  rw [e2, h.1 _ _ (h.isUnit_det_T_and_eq_Ds p hb).1 u, (h.isUnit_det_T_and_eq_Ds p hb).2] at this
  linarith [hB f _ hk u]
theorem IsLogModule.step (h : IsLogModule φ L) {C : Set A} (hC : IsCompact C) {p : ι → Prop} [DecidablePred p]
    (hp : ∀ a c, p a → ¬ p c → c < a) : ∃ B, ∀ (β : Matrix ι ι F) (b b' k : GL ι A), (∀ a c, k.val a c ∈ C) →
    b.val.IsUpperTriangular → b'.val.IsUpperTriangular → Blk p β → b'.val = β.map φ * (b.val * k.val) →
    DiagonalLogSum L p b' ≤ DiagonalLogSum L p b + B := by
  obtain ⟨B, hB⟩ := h.bd hC p 1
  refine ⟨B, fun β b b' k hk hb hb' hβ e => ?_⟩
  have hβ' : Blk p (β.map φ) := fun a c x y => by simp [hβ a c x y]
  have e2 : (T p id b'.val).det = φ (T p id β).det * ((T p id b.val).det * (T p id (k.val * 1)).det) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, T_map, e, T_mul hβ', T_mul (up_blk hp hb), det_mul, det_mul,
      Matrix.mul_one]
  have u := (h.isUnit_det_T_and_eq_Ds p hb').1
  rw [e2] at u
  have u1 := isUnit_of_mul_isUnit_left u
  have u2 := isUnit_of_mul_isUnit_right u
  have u3 := isUnit_of_mul_isUnit_right u2
  rw [← (h.isUnit_det_T_and_eq_Ds p hb').2, e2, h.1 _ _ u1 u2, h.1 _ _ (h.isUnit_det_T_and_eq_Ds p hb).1 u3, (h.isUnit_det_T_and_eq_Ds p hb).2,
    h.2.1 _ fun e => by simp [e] at u1]
  linarith [hB id _ hk u3]
def MinkowskiRankTwo (φ : F →+* A) (L : A → ℝ) : Prop := ∃ Q, IsCompact Q ∧ ∀ M : ℝ, ∃ c, ∀ t1 t2 u : A, IsUnit t1 → IsUnit t2 →
  L t1 ≤ L t2 - c → ∃ x1 x2 : F, x1 ≠ 0 ∧ ∃ s, IsUnit s ∧ L s ≤ L t2 - M ∧ ∃ q1 ∈ Q, ∃ q2 ∈ Q,
    φ x1 * t1 = s * q1 ∧ φ x1 * u + φ x2 * t2 = s * q2
theorem exists_β {i j : ι} (hij : i < j) {x1 : F} (h : x1 ≠ 0) (x2 : F) : ∃ β : GL ι F,
    (∀ c, β.val j c = (if c = i then x1 else 0) + if c = j then x2 else 0) ∧
    ∀ a c, c < a → ¬ (a = j ∧ c = i) → β.val a c = 0 := by
  let E : Matrix ι ι F := updateRow 1 i fun c => (if c = i then x1 else 0) + if c = j then x2 else 0
  have hE : E.det ≠ 0 := by
    rw [det_of_isUpperTriangular]
    · refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
      by_cases e : a = i
      · subst e; simp [E, h, hij.ne]
      · simp [E, updateRow_ne e]
    · intro a c (hc : c < a)
      by_cases e : a = i
      · subst e; simp [E, hc.ne, (hc.trans hij).ne]
      · simp [E, updateRow_ne e, hc.ne']
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (E.submatrix (Equiv.swap i j) id) (by
    rw [det_permute]; exact mul_ne_zero (by simp [hij.ne]) hE), fun c => by simp [E], fun a c hc h => ?_⟩
  show E (Equiv.swap i j a) c = 0
  by_cases e : a = j
  · subst e; simp [E, hc.ne, show c ≠ i from fun e => h ⟨rfl, e⟩]
  by_cases e' : a = i
  · subst e'; simp [E, updateRow_ne hij.ne', (hc.trans hij).ne']
  · simp [E, Equiv.swap_apply_of_ne_of_ne e' e, updateRow_ne e', hc.ne']
theorem red (h : IsLogModule φ L) (hM : MinkowskiRankTwo φ L) (K : Subgroup (GL ι A)) {C : Set A} (hC : IsCompact C)
    (hK : ∀ k ∈ K, ∀ a c, k.val a c ∈ C) (hI : ∀ g : GL ι A, ∃ b, ∃ k ∈ K, b.val.IsUpperTriangular ∧ g = b * k) :
    ∃ c, ∀ g : GL ι A, ∃ γ : GL ι F, ∃ b, ∃ k ∈ K, b.val.IsUpperTriangular ∧
      GeneralLinearGroup.map φ γ * g = b * k ∧ ∀ i j, i ⋖ j → L (b.val j j) - c ≤ L (b.val i i) := by
  obtain ⟨Q, hQ, hM⟩ := hM
  have p1 : ∀ l a c : ι, l ≤ a → ¬ l ≤ c → c < a := fun l a c x y => (not_le.1 y).trans_le x
  have p2 : ∀ l a c : ι, l < a → ¬ l < c → c < a := fun l a c x y => (not_lt.1 y).trans_lt x
  choose B1 h1 using fun l : ι => h.step hC (p1 l)
  choose B2 h2 using fun l : ι => h.step hC (p2 l)
  obtain ⟨B3, h3⟩ := h.2.2 _ (((hQ.prod hC).prod (hQ.prod hC)).image
    (f := fun x => x.1.1 * x.1.2 + x.2.1 * x.2.2) (by fun_prop))
  set M := ∑ l, |B1 l| + ∑ l, |B2 l| + B3 + 1 with eM
  obtain ⟨c, hc⟩ := hM M
  refine ⟨c, fun g => ?_⟩
  choose B0 h0 using fun l : ι => h.low hC (p1 l) g
  let S : Set ℝ := {r | ∃ γ : GL ι F, ∃ b, ∃ k ∈ K, b.val.IsUpperTriangular ∧
      GeneralLinearGroup.map φ γ * g = b * k ∧ r = ∑ l, DiagonalLogSum L (l ≤ ·) b}
  have Sb : BddBelow S := ⟨∑ l, -B0 l, by
    rintro _ ⟨γ, b, k, hk, hb, e, rfl⟩
    exact Finset.sum_le_sum fun l _ => h0 l γ b k (hK k hk) hb e⟩
  have Sn : S.Nonempty := by
    obtain ⟨b, k, hk, hb, e⟩ := hI g
    exact ⟨_, 1, b, k, hk, hb, by simpa using e, rfl⟩
  obtain ⟨_, ⟨γ, b, k, hk, hb, e, rfl⟩, hr⟩ := exists_lt_of_csInf_lt Sn (lt_add_one _)
  refine ⟨γ, b, k, hk, hb, e, fun i j hij => ?_⟩
  by_contra! hlt
  obtain ⟨x1, x2, x0, s, su, sl, q1, hq1, q2, hq2, f1, f2⟩ :=
    hc _ _ (b.val i j) (up_unit hb i) (up_unit hb j) hlt.le
  obtain ⟨β, β1, β2⟩ := exists_β hij.lt x0 x2
  obtain ⟨b', k', hk', hb', e'⟩ := hI (GeneralLinearGroup.map φ β * b)
  have e1 : b'.val = β.val.map φ * (b.val * (k'⁻¹).val) := by
    rw [← Units.val_mul, ← mul_inv_eq_iff_eq_mul.2 e', mul_assoc]; rfl
  have hκ := hK _ (inv_mem hk')
  have βj : Blk (j < ·) β.val := fun a c x y => β2 a c (p2 j a c x y) fun e => x.ne' e.1
  have κb : Blk (j < ·) (k'⁻¹).val := by
    have : Blk (j < ·) (GeneralLinearGroup.map φ β * b).val :=
      Blk.mul (fun a c x y => by simp [βj a c x y]) (up_blk (p2 j) hb)
    rw [show k'⁻¹ = (GeneralLinearGroup.map φ β * b)⁻¹ * b' by rw [e']; group]
    exact this.inv.mul (up_blk (p2 j) hb')
  have e2 : b'.val j j = s * (q1 * (k'⁻¹).val i j + q2 * (k'⁻¹).val j j) := by
    have r : ∀ c, (β.val.map φ * b.val) j c = φ x1 * b.val i c + φ x2 * b.val j c := fun c => by
      simp [mul_apply, β1, add_mul, Finset.sum_add_distrib, apply_ite φ]
    rw [e1, ← Matrix.mul_assoc, mul_apply, Finset.sum_eq_add i j hij.ne _ (by simp) (by simp), r, r, hb hij.lt, f2,
      mul_zero, add_zero, f1]
    · ring
    · intro c _ ⟨c1, c2⟩
      rcases lt_or_gt_of_ne c2 with c3 | c3
      · rw [r, hb c3, hb (lt_of_le_of_ne (hij.le_of_lt c3) c1)]; simp
      · rw [κb c j c3 (lt_irrefl _), mul_zero]
  have u := up_unit hb' j
  rw [e2] at u
  have u' := isUnit_of_mul_isUnit_right u
  have l1 : L (b'.val j j) ≤ L (b.val j j) - M + B3 := by
    rw [e2, h.1 _ _ su u']
    have : L (q1 * (k'⁻¹).val i j + q2 * (k'⁻¹).val j j) ≤ B3 :=
      h3 _ ⟨((q1, _), (q2, _)), ⟨⟨hq1, hκ i j⟩, hq2, hκ j j⟩, rfl⟩ u'
    linarith
  have sp : ∀ x : GL ι A, DiagonalLogSum L (j ≤ ·) x = L (x.val j j) + DiagonalLogSum L (j < ·) x := fun x => by
    rw [DiagonalLogSum, DiagonalLogSum, ← Finset.sum_ite_eq_of_mem Finset.univ j (fun a => L (x.val a a)) (Finset.mem_univ _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases lt_trichotomy j a with o | o | o
    · simp [o, o.le, o.ne]
    · simp [o]
    · simp [o.ne', not_le.2 o, not_lt.2 o.le]
  have l2 : ∀ l, DiagonalLogSum L (l ≤ ·) b' ≤ DiagonalLogSum L (l ≤ ·) b + |B1 l| + if j = l then ∑ l, |B2 l| + B3 - M else 0 := fun l => by
    split_ifs with o
    · subst o
      have := h2 j β.val b b' _ hκ hb hb' βj e1
      have := Finset.single_le_sum (f := fun l => |B2 l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      rw [sp, sp]
      linarith [le_abs_self (B2 j), abs_nonneg (B1 j)]
    · have := h1 l β.val b b' _ hκ hb hb' (fun a c x y => β2 a c (p1 l a c x y) fun ⟨a1, a2⟩ => by
        subst a1 a2
        exact o (le_antisymm (hij.ge_of_gt (not_le.1 y)) x)) e1
      linarith [le_abs_self (B1 l)]
  have l3 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => l2 l
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)] at l3
  have := csInf_le Sb ⟨β * γ, b', k' * k, mul_mem hk' hk, hb', by
    rw [map_mul, mul_assoc, e, ← mul_assoc, e', mul_assoc], rfl⟩
  linarith
end LocalHarmonicAnalysis.Red
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Red
open SymplecticTransfer AdelicSymplecticBasics
abbrev AA (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) := RR F S0 × Af F S0
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
open WhittakerFunctionals
def evW (w : InfinitePlace F) : AA F S0 →+* ℝ := (evR w).comp (RingHom.fst _ _)
open Classical in
def evA (v : Pl F) : AA F S0 →+* Fv F v :=
  if h : v ∈ S0 then (evS ⟨v, h⟩).comp (RingHom.fst _ _) else (finiteAdeleEval ⟨v, h⟩).comp (RingHom.snd _ _)
theorem evA_of_mem_finset (v : S0) (x : AA F S0) : evA v.1 x = x.1.2 v := by rw [evA, dif_pos v.2]; rfl
theorem evA_eq_evf (v : Pf F S0) (x : AA F S0) : evA v.1 x = finiteAdeleEval v x.2 := by rw [evA, dif_neg v.2]; rfl
theorem place_induction {P : Pl F → Prop} (h1 : ∀ v : S0, P v.1) (h2 : ∀ v : Pf F S0, P v.1) (v) : P v := by
  by_cases h : v ∈ S0; exacts [h1 ⟨v, h⟩, h2 ⟨v, h⟩]
@[simp] theorem evA_toA (v) (q : F) : evA v (toA F S0 q) = toV v q :=
  place_induction (S0 := S0) (P := fun v => evA v (toA F S0 q) = toV v q) (fun v => evA_of_mem_finset v _) (fun v => evA_eq_evf v _) v
@[simp] theorem evW_toA (w) (q : F) : evW w (toA F S0 q) = re w q := rfl
theorem continuous_evW (w) : Continuous (evW w : AA F S0 → ℝ) := (continuous_apply w).comp continuous_fst.fst
theorem continuous_evA (v) : Continuous (evA v : AA F S0 → _) :=
  place_induction (S0 := S0) (P := fun v => Continuous (evA v : AA F S0 → _))
    (fun v => ((continuous_apply v).comp continuous_fst.snd).congr fun x => (evA_of_mem_finset v x).symm)
    (fun v => ((continuous_finiteAdeleEval v).comp continuous_snd).congr fun x => (evA_eq_evf v x).symm) v
theorem AA_ext_evW_evA {x y : AA F S0} (h1 : ∀ w, evW w x = evW w y) (h2 : ∀ v, evA v x = evA v y) : x = y :=
  Prod.ext (Prod.ext (funext h1) (funext fun v => by rw [← evA_of_mem_finset, ← evA_of_mem_finset, h2]))
    (finiteAdelesAway_ext fun v => by rw [← evA_eq_evf, ← evA_eq_evf, h2])
theorem eventually_norm_evA_eq_one (t : (AA F S0)ˣ) : ∀ᶠ v in cofinite, ‖evA v t.val‖ = 1 := by
  have := eventually_norm_finiteAdeleEval_unit_eq_one (Units.map (RingHom.snd (RR F S0) (Af F S0)).toMonoidHom t)
  refine (S0.finite_toSet.union ((Filter.eventually_cofinite.1 this).image Subtype.val)).subset fun v hv => ?_
  by_cases h : v ∈ S0
  · exact .inl h
  · exact .inr ⟨⟨v, h⟩, fun e => hv ((congrArg norm (evA_eq_evf ⟨v, h⟩ _)).trans e), rfl⟩
def box (R : ℝ) : Set (AA F S0) := {x | (∀ w, |evW w x| ≤ R) ∧ ∀ v, ‖evA v x‖ ≤ 1}
theorem box_cpt (R : ℝ) : IsCompact (box R : Set (AA F S0)) := by
  convert ((isCompact_univ_pi fun _ : InfinitePlace F => isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ_pi fun v : S0 => isCompact_closedBall (0 : Fv F v.1) 1)).prod (isCompact_integralFiniteAdeles₃ (S0 := S0)) using 1
  ext x
  simp only [box, mem_setOf_eq, mem_prod, mem_univ_pi, mem_Icc, ← abs_le, mem_closedBall_zero_iff, SetLike.mem_coe,
    mem_integralFiniteAdeles_iff, and_assoc, ← evA_of_mem_finset, ← evA_eq_evf]
  exact and_congr Iff.rfl ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h => place_induction h.1 h.2⟩
def LA (x : AA F S0) : ℝ := Real.log (semilocalAbs F S0 x.1 * finiteAdelicAbs F S0 x.2)
theorem ab_pos {x : AA F S0} (h : IsUnit x) : 0 < semilocalAbs F S0 x.1 * finiteAdelicAbs F S0 x.2 :=
  mul_pos (semilocalAbs_pos (h.map (RingHom.fst _ _))) (finiteAdelicAbs_pos (h.map (RingHom.snd _ _)))
theorem finiteAdelicAbs_le {x : Af F S0} (u : IsUnit x) {T} (h : x ∈ AfT T) : finiteAdelicAbs F S0 x ≤ ∏ v ∈ T, ‖finiteAdeleEval v x‖ := by
  classical
  have hf := finiteAdelicAbs_fin u
  rw [finiteAdelicAbs, finprod_eq_prod_of_mulSupport_subset (s := T ∪ hf.toFinset) _ (fun v hv => by
    simp only [Finset.coe_union, Finite.coe_toFinset]; exact .inr hv), ← Finset.prod_sdiff Finset.subset_union_left]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) fun v hv => h v (Finset.mem_sdiff.1 hv).2)
theorem lg : IsLogModule (toA F S0) LA := by
  refine ⟨fun x y hx hy => ?_, fun x hx => (congrArg Real.log (prod_formula (S0 := S0) hx)).trans Real.log_one,
    fun C hC => ?_⟩
  · rw [LA, LA, LA, ← Real.log_mul (ab_pos hx).ne' (ab_pos hy).ne', Prod.fst_mul, Prod.snd_mul, semilocalAbs_mul,
      finiteAdelicAbs_mul (x := x.2) (y := y.2) (hx.map (RingHom.snd _ _)) (hy.map (RingHom.snd _ _))]
    exact congrArg Real.log (by ring)
  obtain ⟨T, hT⟩ := exists_subset_adelesIntegralOutside_of_isCompact (hC.image continuous_snd)
  have c1 : Continuous fun x : AA F S0 => ∏ v ∈ T, ‖finiteAdeleEval v x.2‖ :=
    continuous_finsetProd _ fun v _ => ((continuous_finiteAdeleEval v).comp continuous_snd).norm
  have c2 : Continuous fun x : AA F S0 => semilocalAbs F S0 x.1 := semilocalAbs_cont.comp continuous_fst
  obtain ⟨B, hB⟩ := hC.bddAbove_image (c2.mul c1).continuousOn
  refine ⟨Real.log B, fun x hx u => Real.log_le_log (ab_pos u) (le_trans ?_ (hB ⟨x, hx, rfl⟩))⟩
  exact mul_le_mul_of_nonneg_left (finiteAdelicAbs_le (x := x.2) (u.map (RingHom.snd _ _)) (hT ⟨x, hx, rfl⟩))
    (semilocalAbs_pos (x := x.1) (u.map (RingHom.fst _ _))).le
def eA' (τ : ℝ) : AA F S0 := ((fun _ => Real.exp τ, 1), 1)
@[simp] theorem evW_eA_eq_exp (w) (τ) : evW w (eA' τ : AA F S0) = Real.exp τ := rfl
@[simp] theorem evA_eA_eq_one (v) (τ) : evA v (eA' τ : AA F S0) = 1 :=
  place_induction (S0 := S0) (P := fun v => evA v (eA' τ : AA F S0) = 1) (fun v => evA_of_mem_finset v _)
    (fun v => (evA_eq_evf v _).trans (map_one _)) v
theorem e_add (a b : ℝ) : (eA' (a + b) : AA F S0) = eA' a * eA' b :=
  AA_ext_evW_evA (fun w => by simp [Real.exp_add]) fun v => by simp
theorem e_zero : (eA' 0 : AA F S0) = 1 := AA_ext_evW_evA (fun w => by simp) fun v => by simp
theorem e_neg (a : ℝ) : (eA' (-a) : AA F S0) * eA' a = 1 := by rw [← e_add, neg_add_cancel, e_zero]
theorem e_unit (a : ℝ) : IsUnit (eA' a : AA F S0) := IsUnit.of_mul_eq_one _ (by rw [mul_comm, e_neg])
theorem LA_eA_eq_card_mul (τ : ℝ) : LA (eA' τ : AA F S0) = Fintype.card (InfinitePlace F) * τ := by
  simp [LA, eA', finiteAdelicAbs_one, semilocalAbs]
theorem idele : ∃ C : Set (AA F S0), IsCompact C ∧ ∀ t : (AA F S0)ˣ, ∃ (q : F) (τ : ℝ) (c : (AA F S0)ˣ), q ≠ 0 ∧
    c.val ∈ C ∧ (c⁻¹).val ∈ C ∧ t.val = toA F S0 q * eA' τ * c.val := by
  obtain ⟨j, j0, hj⟩ := fin_part (F := F)
  obtain ⟨R, hR⟩ := unit_part (F := F)
  have j0' : (j : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 j0
  refine ⟨_, (box_cpt (Real.exp R)).union ((box_cpt ((∑ w, |re w (j : F)|) * Real.exp R)).image
    (continuous_const_mul (toA F S0 (j : F)⁻¹))), fun t => ?_⟩
  obtain ⟨q, q0, hq⟩ := hj (fun v => evA v t.val) (fun v => (t.isUnit.map _).ne_zero) (eventually_norm_evA_eq_one t)
  obtain ⟨u, τ, hu⟩ := hR fun w => Real.log |re w q * evW w t.val|
  have u0 : ((u : 𝓞 F) : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 u.ne_zero
  obtain ⟨c, hc⟩ : IsUnit (toA F S0 (((u : 𝓞 F) : F) * q) * t.val * eA' (-τ)) :=
    (((IsUnit.mk0 _ (mul_ne_zero u0 q0)).map _).mul t.isUnit).mul (e_unit _)
  have c0 : ∀ w, 0 < |evW w c.val| := fun w => abs_pos.2 (c.isUnit.map _).ne_zero
  have c1 : ∀ w, |Real.log (|evW w c.val|)| ≤ R := fun w => by
    have a : re w q * evW w t.val ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).2 q0) (t.isUnit.map _).ne_zero
    have b : re w ((u : 𝓞 F) : F) ≠ 0 := (_root_.map_ne_zero _).2 u0
    convert hu w using 2
    rw [← abs_re, Real.log_abs, Real.log_abs, Real.log_abs, hc, map_mul, map_mul, evW_toA, map_mul, mul_assoc (re w _),
      Real.log_mul (mul_ne_zero b a) (by simp), Real.log_mul b a, evW_eA_eq_exp, Real.log_exp, sub_eq_add_neg]
  have c2 : ∀ v, ‖evA v c.val‖ = ‖toV v q * evA v t.val‖ := fun v => by
    have a := norm_toCompletion_integer_le_one (v := v) (u : 𝓞 F)
    have b := norm_toCompletion_integer_le_one (v := v) ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)
    have e : ‖toV v ((u : 𝓞 F) : F)‖ * ‖toV v (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)‖ = 1 := by
      rw [← norm_mul, ← map_mul, show ((u : 𝓞 F) : F) * (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = ((u * u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) from rfl]
      simp
    have : ‖toV v ((u : 𝓞 F) : F)‖ = 1 := by
      nlinarith [norm_nonneg (toV v ((u : 𝓞 F) : F)), norm_nonneg (toV v (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F))]
    rw [hc, map_mul, map_mul, evA_toA, evA_eA_eq_one, map_mul, mul_one, mul_assoc, norm_mul, this, one_mul]
  refine ⟨(((u : 𝓞 F) : F) * q)⁻¹, τ, c, inv_ne_zero (mul_ne_zero u0 q0),
    .inl ⟨fun w => (Real.log_le_iff_le_exp (c0 w)).1 (abs_le.1 (c1 w)).2, fun v => c2 v ▸ (hq v).1⟩,
    .inr ⟨toA F S0 j * (c⁻¹).val, ⟨fun w => ?_, fun v => ?_⟩, ?_⟩, ?_⟩
  · rw [map_mul, abs_mul, map_units_inv, abs_inv]
    refine mul_le_mul (Finset.single_le_sum (f := fun w => |re w (j : F)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ w)) ?_ (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [← Real.log_le_iff_le_exp (inv_pos.2 (c0 w)), Real.log_inv]
    linarith [(abs_le.1 (c1 w)).1]
  · rw [map_mul, norm_mul, map_units_inv, norm_inv, evA_toA,
      mul_inv_le_iff₀ (norm_pos_iff.2 (c.isUnit.map _).ne_zero), one_mul, c2]
    exact (hq v).2
  · show toA F S0 _ * _ = _
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ j0', map_one, one_mul]
  · rw [hc]
    have := e_neg (F := F) (S0 := S0) τ
    have h2 : toA F S0 (((u : 𝓞 F) : F) * q)⁻¹ * toA F S0 (((u : 𝓞 F) : F) * q) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero u0 q0), map_one]
    linear_combination (-t.val) * this - t.val * (eA' (-τ) * eA' τ) * h2
theorem logModule_inv (c : (AA F S0)ˣ) : LA (c⁻¹).val = -LA c.val := by
  have := lg.1 _ _ (c⁻¹).isUnit c.isUnit
  rw [Units.inv_mul, lg.one] at this; linarith
theorem dpos : (0 : ℝ) < Fintype.card (InfinitePlace F) := by positivity
theorem minkowskiRankTwo_toA : MinkowskiRankTwo (toA F S0) LA := by
  obtain ⟨C, hC, h⟩ := idele (F := F) (S0 := S0)
  obtain ⟨B, hB⟩ := lg.2.2 C hC
  refine ⟨_, (box_cpt 1).union ((box_cpt 1).mul hC), fun M => ?_⟩
  have d0 := dpos (F := F)
  set d : ℝ := (Fintype.card (InfinitePlace F) : ℝ)
  obtain ⟨N, hN⟩ := EisensteinContinuation.C.dirichlet (F := F) (S0 := S0) (Real.exp_pos (-(M / d)))
  refine ⟨B + d * (M / d + N), ?_⟩
  rintro _ _ u ⟨t1, rfl⟩ ⟨t2, rfl⟩ hl
  obtain ⟨q, τ, c, q0, c1, c2, e⟩ := h (t1 * t2⁻¹)
  obtain ⟨p, p1, p2, x2, a1, a2, a3⟩ := hN (toA F S0 q⁻¹ * u * (t2⁻¹).val)
  have l1 : τ + M / d ≤ -N := by
    have a := lg.1 _ _ t1.isUnit (t2⁻¹).isUnit
    have uq : IsUnit (toA F S0 q) := (IsUnit.mk0 _ q0).map _
    rw [← Units.val_mul, e, lg.1 _ _ (uq.mul (e_unit _)) c.isUnit, lg.1 _ _ uq (e_unit _), lg.2.1 _ q0, LA_eA_eq_card_mul,
      logModule_inv] at a
    have := hB _ c2 (c⁻¹).isUnit
    rw [logModule_inv] at this
    refine le_of_mul_le_mul_left ?_ d0
    linarith
  have h1 := e_neg (F := F) (S0 := S0) (M / d)
  have h2 : toA F S0 q⁻¹ * toA F S0 q = 1 := by rw [← map_mul, inv_mul_cancel₀ q0, map_one]
  have h3 := t2.inv_mul
  rw [Units.val_mul] at e
  refine ⟨p * q⁻¹, x2, mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (inv_ne_zero q0), t2.val * eA' (-(M / d)),
    t2.isUnit.mul (e_unit _), ?_, ((p : AA F S0) * eA' (τ + M / d)) * c.val, .inr ⟨_, ⟨fun w => ?_, fun v => ?_⟩, _, c1, rfl⟩,
    eA' (M / d) * (toA F S0 x2 + (p : AA F S0) * (toA F S0 q⁻¹ * u * (t2⁻¹).val)), .inl ⟨fun w => ?_, place_induction (S0 := S0) (fun v => ?_) fun v => ?_⟩,
    ?_, ?_⟩
  · rw [lg.1 _ _ t2.isUnit (e_unit _), LA_eA_eq_card_mul]
    apply le_of_eq; field_simp; ring
  · rw [map_mul, map_natCast, evW_eA_eq_exp, abs_of_nonneg (by positivity)]
    have : (p : ℝ) ≤ Real.exp N := by
      have : (p : ℝ) ≤ N := by exact_mod_cast p2
      linarith [Real.add_one_le_exp (N : ℝ)]
    refine (mul_le_mul this (Real.exp_le_exp.2 l1) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.exp_add]; simp
  · rw [map_mul, map_natCast, evA_eA_eq_one, mul_one]
    simpa using norm_toCompletion_integer_le_one (v := v) (p : 𝓞 F)
  · rw [map_mul, evW_eA_eq_exp, abs_mul, abs_of_pos (Real.exp_pos _), map_add, map_mul, map_natCast]
    refine (mul_le_mul_of_nonneg_left (a1 w) (by positivity)).trans_eq ?_
    rw [← Real.exp_add]; simp
  · rw [map_mul, evA_eA_eq_one, one_mul, map_add, map_mul, map_natCast, evA_toA, evA_of_mem_finset]; exact a2 v
  · rw [map_mul, evA_eA_eq_one, one_mul, map_add, map_mul, map_natCast, evA_toA, evA_eq_evf]; exact a3 v
  · rw [map_mul, map_natCast, e_add]
    linear_combination (p * toA F S0 q⁻¹ * t2.val) * e - (p * toA F S0 q⁻¹ * t1.val) * h3 +
      (p * t2.val * eA' τ * c.val) * h2 - (p * t2.val * eA' τ * c.val) * h1
  · rw [map_mul, map_natCast]
    linear_combination (-(t2.val * (toA F S0 x2 + p * (toA F S0 q⁻¹ * u * (t2⁻¹).val)))) * h1 -
      (p * toA F S0 q⁻¹ * u) * h3
end LocalHarmonicAnalysis.Red
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
theorem exists_fd {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [MeasurableSpace U]
    [BorelSpace U] [SecondCountableTopology U] (Γ' : Subgroup U) [Countable Γ'] [DiscreteTopology Γ'] :
    ∃ E : Set U, MeasurableSet E ∧ ∀ μ : Measure U, IsFundamentalDomain Γ' E μ := by
  classical
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set Γ'))
  have o1 : (1 : U) ∈ O := show (1 : Γ') ∈ Subtype.val ⁻¹' O from e ▸ rfl
  obtain ⟨V1, v1, v2⟩ := exists_nhds_split_inv (hO.mem_nhds o1)
  obtain ⟨W, hW, Wo, W1⟩ := mem_nhds_iff.1 v1
  obtain ⟨s, s2, s3⟩ := TopologicalSpace.countable_cover_nhds (f := fun x : U => (· * x⁻¹) ⁻¹' W)
    fun x => ((Wo.preimage (continuous_mul_const _)).mem_nhds (by simpa using W1))
  have sn : s.Nonempty := by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (s3 ▸ mem_univ (1 : U))
    exact ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := s2.exists_eq_range sn
  let V : ℕ → Set U := fun k => (· * (x k)⁻¹) ⁻¹' W
  let T : ℕ → Set U := fun k => ⋃ γ : Γ', (γ.1 * ·) ⁻¹' V k
  have Vo : ∀ k, IsOpen (V k) := fun k => Wo.preimage (continuous_mul_const _)
  have To : ∀ k, IsOpen (T k) := fun k => isOpen_iUnion fun γ => (Vo k).preimage (continuous_const_mul _)
  have Ti : ∀ k (γ : Γ') u, γ.1 * u ∈ T k ↔ u ∈ T k := fun k γ u => by
    simp only [T, mem_iUnion, mem_preimage]
    exact ⟨fun ⟨a, ha⟩ => ⟨a * γ, by simpa [mul_assoc] using ha⟩,
      fun ⟨a, ha⟩ => ⟨a * γ⁻¹, by simpa [mul_assoc] using ha⟩⟩
  let E : Set U := ⋃ k, V k \ ⋃ j, ⋃ _ : j < k, T j
  have Em : MeasurableSet E := MeasurableSet.iUnion fun k => (Vo k).measurableSet.diff
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => To j).measurableSet
  refine ⟨E, Em, fun μ => IsFundamentalDomain.mk' Em.nullMeasurableSet fun u => ?_⟩
  have ex : ∃ k, u ∈ T k := by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := mem_iUnion₂.1 (s3 ▸ mem_univ u)
    exact ⟨k, mem_iUnion.2 ⟨1, by simpa [V] using hk⟩⟩
  have key : ∀ γ : Γ', γ • u ∈ E → γ.1 * u ∈ V (Nat.find ex) := fun γ hγ => by
    obtain ⟨k, h1, h2⟩ := mem_iUnion.1 hγ
    have : Nat.find ex = k := (Nat.find_eq_iff ex).2 ⟨mem_iUnion.2 ⟨γ, h1⟩, fun j hj hh =>
      h2 (mem_iUnion₂.2 ⟨j, hj, (Ti j γ u).2 hh⟩)⟩
    rw [this]; exact h1
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 (Nat.find_spec ex)
  refine ⟨γ, mem_iUnion.2 ⟨_, hγ, fun hh => ?_⟩, fun γ' h' => ?_⟩
  · obtain ⟨j, hj, hh⟩ := mem_iUnion₂.1 hh
    exact Nat.find_min ex hj ((Ti j γ u).1 hh)
  · have := v2 _ (hW (key γ' h')) _ (hW hγ)
    have : γ' / γ ∈ Subtype.val ⁻¹' O := by simpa [div_eq_mul_inv, mul_assoc] using this
    rw [e] at this
    exact div_eq_one.1 this
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
theorem nonempty_LMeas (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] : Nonempty (GeneralLinearMeasureData F S0 ι) := by
  obtain ⟨E, -, h⟩ := exists_fd ((ΓL F S0 ι).subgroupOf (G1 F S0 ι))
  exact ⟨⟨haar, inferInstance, E, h _⟩⟩
theorem nonempty_LM : Nonempty (LeviMeasureData F S0 n) := by
  obtain ⟨m⟩ := nonempty_LMeas F S0 (Fin n)
  obtain ⟨ν, E, h, -⟩ := WhittakerFunctionals.e1Quot (F := F) (S0 := S0) (n := n) fun i => -(i : ℤ)
  exact ⟨⟨m, ν, E, h⟩⟩
theorem exists_quotient_measure : ∃ ν E, IsQ (ΓG (F := F) S0 n) (adelicUnipotentRadicalSp S0 (wtB n)) ν E := by
  obtain ⟨K, k1, k2, k3⟩ := EisensteinContinuation.C.cocompact_rational_maximal_unipotent (F := F) (S0 := S0) (n := n)
  refine WhittakerFunctionals.exists_quotient_measure_of_cocompact ((isClosed_adelicRadicalSp _).isClosedEmbedding_subtypeVal.isCompact_preimage k1) fun u => ?_
  obtain ⟨γ, h⟩ := k3 u.1 u.2
  exact ⟨⟨ιG S0 γ, (mul_mem_cancel_right u.2).1 (k2 h)⟩, mem_ΓG.2 ⟨_, rfl⟩, h⟩
theorem nonempty_GMeas : Nonempty (SymplecticMeasureData F S0 n) := by
  obtain ⟨D, -, h⟩ := exists_fd (ΓG (F := F) S0 n)
  obtain ⟨ν, E, q⟩ := exists_quotient_measure F S0 n
  exact ⟨⟨haar, inferInstance, D, h _, ν, E, q⟩⟩
end LocalHarmonicAnalysis
end
end
