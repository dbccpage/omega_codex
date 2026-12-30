import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.HarrisTaylorDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
section
open scoped Classical
noncomputable section
namespace LocalCorrespondence.GaloisUniquenessCombinatorics
variable {α : Type}

def wt (x : (α × ℕ) × ℝ) : ℝ := x.2 + (x.1.2 : ℝ) / 2
def cnt (φ : Multiset ((α × ℕ) × ℝ)) (a : α) (l : ℕ) (e : ℝ) : ℕ :=
  (φ.filter fun x => x.1.1 = a ∧ l ≤ x.1.2 ∧ wt x = e).card
def dx (d : α → ℕ) (x : (α × ℕ) × ℝ) : ℕ := d x.1.1 * (x.1.2 + 1)
def dm (d : α → ℕ) (φ : Multiset ((α × ℕ) × ℝ)) : ℕ := (φ.map (dx d)).sum
def fl1 (d : α → ℕ) (n : ℕ) (x : (α × ℕ) × ℝ) : Multiset (α × ℕ × ℝ) :=
  ((Multiset.range (x.1.2 + 1)).filter fun l => d x.1.1 * (l + 1) < n).map fun l => (x.1.1, l, wt x)
def flat (d : α → ℕ) (n : ℕ) (φ : Multiset ((α × ℕ) × ℝ)) : Multiset (α × ℕ × ℝ) := φ.bind (fl1 d n)
def sz (d : α → ℕ) (n : ℕ) (x : (α × ℕ) × ℝ) : ℕ := ((fl1 d n x).map fun y => d y.1).sum

theorem mem_fl1 {d : α → ℕ} {n x a l e} : (a, l, e) ∈ fl1 d n x ↔
    x.1.1 = a ∧ l ≤ x.1.2 ∧ wt x = e ∧ d a * (l + 1) < n := by
  simp only [fl1, Multiset.mem_map, Multiset.mem_filter, Multiset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨l', ⟨h1, h2⟩, rfl, rfl, rfl⟩; exact ⟨rfl, by omega, rfl, h2⟩
  · rintro ⟨rfl, h1, rfl, h2⟩; exact ⟨l, ⟨by omega, h2⟩, rfl, rfl, rfl⟩

theorem nodup_fl1 (d : α → ℕ) (n x) : (fl1 d n x).Nodup :=
  Multiset.Nodup.map (fun _ _ e => (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1)
    (Multiset.Nodup.filter _ (Multiset.nodup_range _))

theorem cnt_pos {φ : Multiset ((α × ℕ) × ℝ)} {x a l e} (h : x.1.1 = a ∧ l ≤ x.1.2 ∧ wt x = e) :
    cnt (x ::ₘ φ) a l e = cnt φ a l e + 1 := by
  simp only [cnt]
  rw [Multiset.filter_cons_of_pos (p := fun x : (α × ℕ) × ℝ => x.1.1 = a ∧ l ≤ x.1.2 ∧ wt x = e) φ h, Multiset.card_cons]
theorem cnt_neg {φ : Multiset ((α × ℕ) × ℝ)} {x a l e} (h : ¬ (x.1.1 = a ∧ l ≤ x.1.2 ∧ wt x = e)) :
    cnt (x ::ₘ φ) a l e = cnt φ a l e := by
  simp only [cnt]
  rw [Multiset.filter_cons_of_neg (p := fun x : (α × ℕ) × ℝ => x.1.1 = a ∧ l ≤ x.1.2 ∧ wt x = e) φ h]

theorem count_flat (d : α → ℕ) (n φ a l e) : (flat d n φ).count (a, l, e) =
    if d a * (l + 1) < n then cnt φ a l e else 0 := by
  induction φ using Multiset.induction_on with
  | empty => simp [flat, cnt]
  | cons x φ ih =>
    have h1 : (flat d n (x ::ₘ φ)).count (a, l, e) = (fl1 d n x).count (a, l, e) + (flat d n φ).count (a, l, e) := by
      simp [flat, Multiset.cons_bind]
    rw [h1, ih, Multiset.count_eq_of_nodup (nodup_fl1 d n x)]
    by_cases hx : x.1.1 = a ∧ l ≤ x.1.2 ∧ wt x = e
    · rw [cnt_pos hx]
      by_cases hn : d a * (l + 1) < n
      · simp [mem_fl1, hx, hn]; omega
      · simp [mem_fl1, hn]
    · rw [cnt_neg hx, if_neg (fun h => hx ⟨(mem_fl1.1 h).1, (mem_fl1.1 h).2.1, (mem_fl1.1 h).2.2.1⟩)]
      simp

theorem count_cnt (φ : Multiset ((α × ℕ) × ℝ)) (x : (α × ℕ) × ℝ) :
    φ.count x + cnt φ x.1.1 (x.1.2 + 1) (wt x) = cnt φ x.1.1 x.1.2 (wt x) := by
  induction φ using Multiset.induction_on with
  | empty => simp [cnt]
  | cons y φ ih =>
    by_cases hy : y = x
    · subst hy
      rw [cnt_pos ⟨rfl, le_rfl, rfl⟩, cnt_neg (fun h => by omega), Multiset.count_cons_self]; omega
    · have h0 : (y ::ₘ φ).count x = φ.count x := Multiset.count_cons_of_ne (Ne.symm hy) _
      by_cases hp : y.1.1 = x.1.1 ∧ x.1.2 + 1 ≤ y.1.2 ∧ wt y = wt x
      · rw [h0, cnt_pos hp, cnt_pos (x := y) (a := x.1.1) (l := x.1.2) (e := wt x) ⟨hp.1, by omega, hp.2.2⟩]; omega
      · have h1 : cnt (y ::ₘ φ) x.1.1 x.1.2 (wt x) = cnt φ x.1.1 x.1.2 (wt x) := by
          refine cnt_neg ?_
          rintro ⟨a1, a2, a3⟩
          rcases Nat.lt_or_ge x.1.2 y.1.2 with h | h
          · exact hp ⟨a1, h, a3⟩
          · have hk : y.1.2 = x.1.2 := by omega
            refine hy (Prod.ext (Prod.ext a1 hk) ?_)
            simp only [wt] at a3; rw [hk] at a3; linarith
        rw [h0, h1, cnt_neg hp]; exact ih

theorem dx_le_dm_of_mem {d : α → ℕ} {φ x} (h : x ∈ φ) : dx d x ≤ dm d φ :=
  Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ h)

theorem eq_single {d : α → ℕ} (hd : ∀ a, 0 < d a) {φ x} (h : x ∈ φ) (e : dx d x = dm d φ) : φ = {x} := by
  obtain ⟨ψ, rfl⟩ := Multiset.exists_cons_of_mem h
  have h1 : dm d (x ::ₘ ψ) = dx d x + dm d ψ := by simp [dm]
  have h2 : ψ = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun y hy => ?_
    have h3 := dx_le_dm_of_mem (d := d) hy
    have h4 : 0 < dx d y := Nat.mul_pos (hd _) (by omega)
    omega
  rw [h2]; rfl

theorem sz_small {d : α → ℕ} {n x} (h : dx d x < n) : sz d n x = dx d x := by
  have h1 : ((Multiset.range (x.1.2 + 1)).filter fun l => d x.1.1 * (l + 1) < n) = Multiset.range (x.1.2 + 1) := by
    refine Multiset.filter_eq_self.2 fun l hl => lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) h
    have := Multiset.mem_range.1 hl; omega
  simp only [sz, fl1, Multiset.map_map, Function.comp_def, h1, Multiset.map_const', Multiset.sum_replicate,
    Multiset.card_range, dx, smul_eq_mul]
  ring

theorem sz_big {d : α → ℕ} (hd : ∀ a, 0 < d a) {x} : sz d (dx d x) x < dx d x := by
  have h1 : ((Multiset.range (x.1.2 + 1)).filter fun l => d x.1.1 * (l + 1) < dx d x)
      = (Multiset.range x.1.2).filter fun l => d x.1.1 * (l + 1) < dx d x := by
    rw [Multiset.range_succ]; exact Multiset.filter_cons_of_neg _ (lt_irrefl _)
  have h2 := Multiset.card_le_card (Multiset.filter_le (fun l => d x.1.1 * (l + 1) < dx d x) (Multiset.range x.1.2))
  simp only [sz, fl1, Multiset.map_map, Function.comp_def, h1, Multiset.map_const', Multiset.sum_replicate,
    Multiset.card_range, smul_eq_mul] at h2 ⊢
  calc _ ≤ x.1.2 * d x.1.1 := Nat.mul_le_mul_right _ h2
    _ < dx d x := by have := hd x.1.1; simp only [dx]; nlinarith

theorem sum_flat (d : α → ℕ) (n φ) : ((flat d n φ).map fun y => d y.1).sum = (φ.map (sz d n)).sum := by
  simp only [flat, Multiset.map_bind, Multiset.sum_bind]; rfl

theorem sum_small {d : α → ℕ} {n φ} (h : ∀ x ∈ φ, dx d x < n) : ((flat d n φ).map fun y => d y.1).sum = dm d φ := by
  rw [sum_flat, dm, Multiset.map_congr rfl fun x hx => sz_small (h x hx)]

theorem cnt_zero {d : α → ℕ} {n φ a l e} (h : ∀ x ∈ φ, dx d x < n) (hl : ¬ d a * (l + 1) < n) : cnt φ a l e = 0 := by
  refine Multiset.card_eq_zero.2 (Multiset.filter_eq_nil.2 fun x hx hp => hl ?_)
  refine lt_of_le_of_lt ?_ (h x hx)
  rw [dx, hp.1]; exact Nat.mul_le_mul_left _ (by omega)

theorem both_small {d : α → ℕ} {φ φ'}
    (hM : ∀ a l e, d a * (l + 1) < dm d φ → cnt φ a l e = cnt φ' a l e)
    (h : ∀ x ∈ φ, dx d x < dm d φ) (h' : ∀ x ∈ φ', dx d x < dm d φ) : φ = φ' := by
  refine Multiset.ext.2 fun x => ?_
  by_cases hx : d x.1.1 * (x.1.2 + 1) < dm d φ
  · have c1 := count_cnt φ x
    have c2 := count_cnt φ' x
    have c3 := hM _ _ (wt x) hx
    have c4 : cnt φ x.1.1 (x.1.2 + 1) (wt x) = cnt φ' x.1.1 (x.1.2 + 1) (wt x) := by
      by_cases hy : d x.1.1 * (x.1.2 + 1 + 1) < dm d φ
      · exact hM _ _ _ hy
      · rw [cnt_zero h hy, cnt_zero h' hy]
    omega
  · rw [Multiset.count_eq_zero_of_notMem fun m => hx (h x m),
      Multiset.count_eq_zero_of_notMem fun m => hx (h' x m)]

theorem big_pos {d : α → ℕ} (hd : ∀ a, 0 < d a) {x y : (α × ℕ) × ℝ} (h : dx d x = dx d y) (hk : 0 < x.1.2)
    (hf : flat d (dx d x) {x} = flat d (dx d x) {y}) : x = y := by
  have h0 : d x.1.1 * (0 + 1) < dx d x := by
    have := hd x.1.1; simp only [dx]; nlinarith
  have h1 : (x.1.1, 0, wt x) ∈ fl1 d (dx d x) x := mem_fl1.2 ⟨rfl, by omega, rfl, h0⟩
  have h2 : (x.1.1, 0, wt x) ∈ fl1 d (dx d x) y := by
    have : (x.1.1, 0, wt x) ∈ flat d (dx d x) {x} := by simpa [flat] using h1
    rw [hf] at this; simpa [flat] using this
  obtain ⟨e1, -, e3, -⟩ := mem_fl1.1 h2
  have e4 : x.1.2 = y.1.2 := by
    have : d x.1.1 * (x.1.2 + 1) = d x.1.1 * (y.1.2 + 1) := by simpa only [dx, e1] using h
    have := Nat.eq_of_mul_eq_mul_left (hd _) this; omega
  refine Prod.ext (Prod.ext e1.symm e4) ?_
  simp only [wt] at e3; rw [e4] at e3; linarith

theorem comb (d : α → ℕ) (hd : ∀ a, 0 < d a) (φ φ' : Multiset ((α × ℕ) × ℝ)) (hn : dm d φ = dm d φ')
    (hM : ∀ a l e, d a * (l + 1) < dm d φ → cnt φ a l e = cnt φ' a l e) :
    φ = φ' ∨ (∃ a t, φ = {((a, 0), t)}) ∧ ∃ a t, φ' = {((a, 0), t)} := by
  have hf : flat d (dm d φ) φ = flat d (dm d φ) φ' := by
    refine Multiset.ext.2 ?_
    rintro ⟨a, l, e⟩
    rw [count_flat, count_flat]
    by_cases h : d a * (l + 1) < dm d φ
    · rw [if_pos h, if_pos h, hM a l e h]
    · rw [if_neg h, if_neg h]
  have hs : ((flat d (dm d φ) φ).map fun y => d y.1).sum = ((flat d (dm d φ) φ').map fun y => d y.1).sum := by rw [hf]
  by_cases b : ∃ x ∈ φ, dx d x = dm d φ <;> by_cases b' : ∃ x ∈ φ', dx d x = dm d φ
  · obtain ⟨x, hx, ex⟩ := b
    obtain ⟨y, hy, ey⟩ := b'
    have fx := eq_single hd hx ex
    have fy := eq_single hd hy (ey.trans hn)
    have hxy : dx d x = dx d y := ex.trans ey.symm
    rw [← ex] at hf
    subst fx fy
    by_cases k : 0 < x.1.2
    · exact Or.inl (congrArg _ (big_pos hd hxy k hf))
    by_cases k' : 0 < y.1.2
    · rw [hxy] at hf
      exact Or.inl (congrArg _ (big_pos hd hxy.symm k' hf.symm).symm)
    · refine Or.inr ⟨⟨x.1.1, x.2, ?_⟩, y.1.1, y.2, ?_⟩
      · exact congrArg _ (Prod.ext (Prod.ext rfl (by simp; omega)) rfl)
      · exact congrArg _ (Prod.ext (Prod.ext rfl (by simp; omega)) rfl)
  · obtain ⟨x, hx, ex⟩ := b
    have fx := eq_single hd hx ex
    have h' : ∀ y ∈ φ', dx d y < dm d φ := fun y hy =>
      lt_of_le_of_ne (hn ▸ dx_le_dm_of_mem hy) fun e => b' ⟨y, hy, e⟩
    rw [sum_small h', ← hn, sum_flat] at hs
    exfalso
    have := sz_big hd (d := d) (x := x)
    rw [ex] at this
    rw [fx] at hs
    simp only [Multiset.map_singleton, Multiset.sum_singleton] at hs
    rw [← fx] at hs
    omega
  · obtain ⟨x, hx, ex⟩ := b'
    have fx := eq_single hd hx (ex.trans hn)
    have h' : ∀ y ∈ φ, dx d y < dm d φ := fun y hy =>
      lt_of_le_of_ne (dx_le_dm_of_mem hy) fun e => b ⟨y, hy, e⟩
    rw [sum_small h', sum_flat] at hs
    exfalso
    have := sz_big hd (d := d) (x := x)
    rw [ex] at this
    rw [fx] at hs
    simp only [Multiset.map_singleton, Multiset.sum_singleton] at hs
    omega
  · left
    refine both_small hM (fun y hy => lt_of_le_of_ne (dx_le_dm_of_mem hy) fun e => b ⟨y, hy, e⟩)
      fun y hy => lt_of_le_of_ne (hn ▸ dx_le_dm_of_mem hy) fun e => b' ⟨y, hy, e⟩
end LocalCorrespondence.GaloisUniquenessCombinatorics
end
end
section
open Polynomial
noncomputable section
namespace LocalCorrespondence.GaloisUniquenessPolynomials
def pl (A : Multiset ℂ) : ℂ[X] := (A.map fun a => 1 - C a * X).prod

theorem eval_eulerPolynomial_eq_prod₃ (A : Multiset ℂ) (z : ℂ) : (pl A).eval z = (A.map fun a => 1 - a * z).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [pl]
  | cons a A ih =>
    simp only [pl, Multiset.map_cons, Multiset.prod_cons, eval_mul] at ih ⊢
    rw [ih]; simp

theorem mem_of_eval_inv_eq_zero {A : Multiset ℂ} {a : ℂ} (ha : a ≠ 0) (h : (pl A).eval a⁻¹ = 0) : a ∈ A := by
  rw [eval_eulerPolynomial_eq_prod₃, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
  obtain ⟨b, hb, e⟩ := h
  have : b = a := by field_simp at e; linear_combination -e
  exact this ▸ hb

theorem multiset_eq_of_eulerPolynomial_eq (A : Multiset ℂ) : ∀ B : Multiset ℂ, (∀ a ∈ A, a ≠ 0) → (∀ b ∈ B, b ≠ 0) → pl A = pl B → A = B := by
  induction A using Multiset.induction_on with
  | empty =>
    intro B _ hB h
    refine (Multiset.eq_zero_of_forall_notMem fun b hb => ?_).symm
    obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hb
    have h2 : (pl (b ::ₘ B')).eval b⁻¹ = 0 := by
      rw [eval_eulerPolynomial_eq_prod₃]; simp [mul_inv_cancel₀ (hB b hb)]
    rw [← h] at h2; simp [pl] at h2
  | cons a A ih =>
    intro B hA hB h
    have ha := hA a (Multiset.mem_cons_self _ _)
    have h1 : (pl (a ::ₘ A)).eval a⁻¹ = 0 := by
      rw [eval_eulerPolynomial_eq_prod₃]; simp [mul_inv_cancel₀ ha]
    rw [h] at h1
    obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem (mem_of_eval_inv_eq_zero ha h1)
    have hne : (1 - C a * X : ℂ[X]) ≠ 0 := fun e => by
      have := congrArg (eval 0) e; simp at this
    have h3 : pl A = pl B' := by
      simp only [pl, Multiset.map_cons, Multiset.prod_cons] at h
      exact mul_left_cancel₀ hne h
    rw [ih B' (fun x hx => hA x (Multiset.mem_cons_of_mem hx)) (fun x hx => hB x (Multiset.mem_cons_of_mem hx)) h3]

theorem multiset_eq_of_prod_one_sub_mul_eq {A B : Multiset ℂ} (hA : ∀ a ∈ A, a ≠ 0) (hB : ∀ b ∈ B, b ≠ 0)
    (h : ∀ z : ℂ, z ≠ 0 → (A.map fun a => 1 - a * z).prod = (B.map fun a => 1 - a * z).prod) : A = B := by
  refine multiset_eq_of_eulerPolynomial_eq A B hA hB (eq_of_infinite_eval_eq _ _ ?_)
  refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun z hz => ?_
  simp only [Set.mem_ofPred_eq, eval_eulerPolynomial_eq_prod₃]
  exact h z hz

theorem exists_cpow {q : ℝ} (hq : 1 < q) {z : ℂ} (hz : z ≠ 0) : ∃ s : ℂ, (q : ℂ) ^ (-s) = z := by
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have hl : Complex.log (q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log (by linarith)]
    exact_mod_cast (Real.log_pos hq).ne'
  refine ⟨-(Complex.log z / Complex.log q), ?_⟩
  rw [Complex.cpow_def_of_ne_zero h0, neg_neg, mul_div_cancel₀ _ hl, Complex.exp_log hz]
end LocalCorrespondence.GaloisUniquenessPolynomials
end
end
section
open scoped Classical
open SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence.GaloisUniquenessZeros
open LocalCorrespondence.GaloisUniquenessCombinatorics WeilDeligneTheory
variable (x : Pt)

def al (χ : Multiset (IrrF x × ℝ)) : Multiset ℂ :=
  (χ.filter fun y => IsUnramifiedIrreducible y.1.1).map fun y => y.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-((wt y : ℝ) : ℂ))

theorem hqn : 1 < x.q := by
  have := x.max
  exact one_lt_residueCard₁₃ x.k x.P
theorem hq : (1 : ℝ) < (x.q : ℝ) := by exact_mod_cast hqn x
theorem hq0 : (x.q : ℂ) ≠ 0 := by
  have := hqn x
  exact_mod_cast (by omega : x.q ≠ 0)

theorem unr_one : IsUnramifiedIrreducible (trivialIrreducibleWeilCharacter x.k x.P) := fun _ hg => by
  have := x.max
  exact trivialIrreducibleWeilCharacter_apply (localInertiaGroup_le_weilGroup hg)

theorem one_of_unr (hW : T.Weil) {c : BoundedIrreducibleWeilCharacter x.k x.P} (h : IsUnramifiedIrreducible c) (e : c.1 (Phi x.k x.P) = 1) :
    c = trivialIrreducibleWeilCharacter x.k x.P := by
  refine Subtype.ext (funext fun g => ?_)
  by_cases hg : g ∈ x.W
  · rw [IsUnramifiedIrreducible.val hW x h hg, e, one_zpow, trivialIrreducibleWeilCharacter_apply hg]
  · rw [BoundedIrreducibleWeilCharacter.not_mem _ hg, BoundedIrreducibleWeilCharacter.not_mem _ hg]

theorem parameterLFactorInv_formula (χ : Multiset (IrrF x × ℝ)) (s : ℂ) :
    ParameterLFactorInv (l := locOf x) χ s = ((al x χ).map fun a => 1 - a * (x.q : ℂ) ^ (-s)).prod := by
  induction χ using Multiset.induction_on with
  | empty => simp [ParameterLFactorInv, al]
  | cons y χ ih =>
    have h1 : ParameterLFactorInv (l := locOf x) (y ::ₘ χ) s = (locOf x).Linv y.1 (s + y.2) * ParameterLFactorInv (l := locOf x) χ s := by
      simp [ParameterLFactorInv]
    rw [h1, ih]
    by_cases hy : IsUnramifiedIrreducible y.1.1
    · have h2 : al x (y ::ₘ χ) = (y.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-((wt y : ℝ) : ℂ))) ::ₘ al x χ := by
        simp only [al]; rw [Multiset.filter_cons_of_pos (p := fun y : IrrF x × ℝ => IsUnramifiedIrreducible y.1.1) χ hy, Multiset.map_cons]
      rw [h2, Multiset.map_cons, Multiset.prod_cons]
      congr 1
      show (if IsUnramifiedIrreducible y.1.1 then 1 - y.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-((s + y.2) + (y.1.2 : ℂ) / 2)) else 1) = _
      rw [if_pos hy, mul_assoc, ← Complex.cpow_add _ _ (hq0 x)]
      congr 3
      simp only [wt]; push_cast; ring
    · have h2 : al x (y ::ₘ χ) = al x χ := by
        simp only [al]; rw [Multiset.filter_cons_of_neg (p := fun y : IrrF x × ℝ => IsUnramifiedIrreducible y.1.1) χ hy]
      rw [h2]
      show (if IsUnramifiedIrreducible y.1.1 then 1 - y.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-((s + y.2) + (y.1.2 : ℂ) / 2)) else 1) * _ = _
      rw [if_neg hy, one_mul]

theorem al_ne (hW : T.Weil) (χ : Multiset (IrrF x × ℝ)) : ∀ a ∈ al x χ, a ≠ 0 := by
  intro a ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
  have h1 := IsUnramifiedIrreducible.norm hW x (Multiset.mem_filter.1 hy).2
  have h2 : y.1.1.1 (Phi x.k x.P) ≠ 0 := fun e => by simp [e] at h1
  exact mul_ne_zero h2 (by simp [Complex.cpow_eq_zero_iff, hq0 x])

theorem norm_q (e : ℝ) : ‖(x.q : ℂ) ^ (-(e : ℂ))‖ = (x.q : ℝ) ^ (-e) := by
  have := hqn x
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp

theorem key (hW : T.Weil) (y : IrrF x × ℝ) (e : ℝ) :
    ((x.q : ℂ) ^ (-(e : ℂ)) = y.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-((wt y : ℝ) : ℂ)) ∧ IsUnramifiedIrreducible y.1.1) ↔
      y.1.1 = trivialIrreducibleWeilCharacter x.k x.P ∧ 0 ≤ y.1.2 ∧ wt y = e := by
  have hq1 := hq x
  constructor
  · rintro ⟨h, hu⟩
    have h1 := congrArg norm h
    rw [norm_mul, IsUnramifiedIrreducible.norm hW x hu, one_mul, norm_q, norm_q] at h1
    have h2 : wt y = e := by
      have := (Real.rpow_right_inj (by linarith) hq1.ne').1 h1
      linarith
    rw [h2] at h
    have h3 : (x.q : ℂ) ^ (-(e : ℂ)) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hq0 x]
    have h4 : y.1.1.1 (Phi x.k x.P) = 1 := (mul_right_cancel₀ h3 ((one_mul _).trans h)).symm
    exact ⟨one_of_unr x hW hu h4, Nat.zero_le _, h2⟩
  · rintro ⟨h, -, h2⟩
    rw [h, h2, trivialIrreducibleWeilCharacter_apply (hW.phi x).1, one_mul]
    exact ⟨rfl, unr_one x⟩

theorem count_residueCard_pow_eq_count_trivial (hW : T.Weil) (χ : Multiset (IrrF x × ℝ)) (e : ℝ) :
    (al x χ).count ((x.q : ℂ) ^ (-(e : ℂ))) = cnt χ (trivialIrreducibleWeilCharacter x.k x.P) 0 e := by
  rw [al, Multiset.count_map, Multiset.filter_filter, cnt]
  exact congrArg _ (Multiset.filter_congr fun y _ => key x hW y e)

theorem zeros (hW : T.Weil) {χ χ' : Multiset (IrrF x × ℝ)}
    (h : ∀ s, ParameterLFactorInv (l := locOf x) χ s = ParameterLFactorInv (l := locOf x) χ' s) (e : ℝ) :
    cnt χ (trivialIrreducibleWeilCharacter x.k x.P) 0 e = cnt χ' (trivialIrreducibleWeilCharacter x.k x.P) 0 e := by
  have : al x χ = al x χ' := by
    refine GaloisUniquenessPolynomials.multiset_eq_of_prod_one_sub_mul_eq (al_ne x hW χ) (al_ne x hW χ') fun z hz => ?_
    obtain ⟨s, rfl⟩ := GaloisUniquenessPolynomials.exists_cpow (hq x) hz
    have h' := h s
    rw [parameterLFactorInv_formula, parameterLFactorInv_formula] at h'
    push_cast at h' ⊢
    exact h'
  rw [← count_residueCard_pow_eq_count_trivial x hW, ← count_residueCard_pow_eq_count_trivial x hW, this]
end LocalCorrespondence.GaloisUniquenessZeros
end
end
section
open scoped Classical
open SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence.GaloisUniquenessCounting
open LocalCorrespondence.GaloisUniquenessCombinatorics LocalCorrespondence.GaloisUniquenessZeros WeilDeligneTheory
variable {α : Type}

theorem cnt_add (A B : Multiset ((α × ℕ) × ℝ)) (a l e) : cnt (A + B) a l e = cnt A a l e + cnt B a l e := by
  simp [cnt, Multiset.filter_add]

theorem cnt_ite (y : (α × ℕ) × ℝ) (φ a l e) : cnt (y ::ₘ φ) a l e =
    (if y.1.1 = a ∧ l ≤ y.1.2 ∧ wt y = e then 1 else 0) + cnt φ a l e := by
  by_cases h : y.1.1 = a ∧ l ≤ y.1.2 ∧ wt y = e
  · rw [cnt_pos h, if_pos h]; omega
  · rw [cnt_neg h, if_neg h]; omega

theorem cnt_seg (D : Multiset α) (o : α) (m : ℕ) (g : ℕ → ℕ) (t e : ℝ) :
    cnt ((D.bind fun c => (Multiset.range m).map fun i => (c, g i)).map fun c => (c, t)) o 0 e =
      D.count o * ((Multiset.range m).filter fun i => t + (g i : ℝ) / 2 = e).card := by
  induction D using Multiset.induction_on with
  | empty => simp [cnt]
  | cons c D ih =>
    rw [Multiset.cons_bind, Multiset.map_add, cnt_add, ih]
    have h1 : cnt (((Multiset.range m).map fun i => (c, g i)).map fun c => (c, t)) o 0 e =
        (if c = o then 1 else 0) * ((Multiset.range m).filter fun i => t + (g i : ℝ) / 2 = e).card := by
      induction (Multiset.range m) using Multiset.induction_on with
      | empty => simp [cnt]
      | cons i R ih' =>
        rw [Multiset.map_cons, Multiset.map_cons, cnt_ite, ih']
        by_cases hi : t + (g i : ℝ) / 2 = e <;> by_cases hc : c = o <;>
          simp [wt, hi, hc, Multiset.filter_cons_of_pos, Multiset.filter_cons_of_neg]; omega
    rw [h1, Multiset.count_cons]
    by_cases hc : c = o
    · subst hc; simp; ring
    · simp [hc, Ne.symm hc]

variable (x : Pt)

theorem seg_card (y : IrrF x × ℝ) (l : ℕ) (z t : ℝ) (ht : t = y.2) :
    ((Multiset.range (min y.1.2 l + 1)).filter
      fun i => t + ((y.1.2 + l - 2 * i : ℕ) : ℝ) / 2 = z + (l : ℝ) / 2).card =
      ∑ i ∈ Finset.range (l + 1), if i ≤ y.1.2 ∧ wt y = z + i then 1 else 0 := by
  subst ht
  rw [Finset.sum_boole, Nat.cast_id]
  show ((Finset.range (min y.1.2 l + 1)).filter _).card = _
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, wt]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 2 * i ≤ y.1.2 + l := by omega
    rw [Nat.cast_sub h3] at h2
    push_cast at h2
    exact ⟨by omega, by omega, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 : 2 * i ≤ y.1.2 + l := by omega
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub h4]
    push_cast
    linarith

theorem tensorParameter_singleton (y : IrrF x × ℝ) (b : BoundedIrreducibleWeilCharacter x.k x.P) (l : ℕ) :
    tenP (l := locOf x) {y} {((b, l), 0)} =
      ((boundedConstituents x.k x.P (y.1.1.1 * b.1)).bind fun c => (Multiset.range (min y.1.2 l + 1)).map
        fun i => (c, y.1.2 + l - 2 * i)).map fun c => (c, y.2 + 0) := by
  simp only [tenP, Multiset.singleton_bind]
  rfl

theorem cnt_single (y : IrrF x × ℝ) (a b : BoundedIrreducibleWeilCharacter x.k x.P) (l : ℕ) (z : ℝ)
    (hb : ∀ a', a' ≠ a → trivialIrreducibleWeilCharacter x.k x.P ∉ boundedConstituents x.k x.P (a'.1 * b.1)) :
    cnt (tenP (l := locOf x) {y} {((b, l), 0)} : Multiset (IrrF x × ℝ)) (trivialIrreducibleWeilCharacter x.k x.P) 0 (z + (l : ℝ) / 2) =
      (boundedConstituents x.k x.P (a.1 * b.1)).count (trivialIrreducibleWeilCharacter x.k x.P) *
        ∑ i ∈ Finset.range (l + 1), if y.1.1 = a ∧ i ≤ y.1.2 ∧ wt y = z + i then 1 else 0 := by
  rw [tensorParameter_singleton, cnt_seg]
  rw [seg_card x y l z _ (add_zero _)]
  by_cases h : y.1.1 = a
  · simp only [h, true_and]
  · simp only [h, false_and, if_false, Finset.sum_const_zero, mul_zero]
    rw [Multiset.count_eq_zero_of_notMem (hb _ h), zero_mul]

theorem count_tensorParameter (φ : Multiset (IrrF x × ℝ)) (a b : BoundedIrreducibleWeilCharacter x.k x.P) (l : ℕ) (z : ℝ)
    (hb : ∀ a', a' ≠ a → trivialIrreducibleWeilCharacter x.k x.P ∉ boundedConstituents x.k x.P (a'.1 * b.1)) :
    cnt (tenP (l := locOf x) φ {((b, l), 0)} : Multiset (IrrF x × ℝ)) (trivialIrreducibleWeilCharacter x.k x.P) 0 (z + (l : ℝ) / 2) =
      (boundedConstituents x.k x.P (a.1 * b.1)).count (trivialIrreducibleWeilCharacter x.k x.P) * ∑ i ∈ Finset.range (l + 1), cnt φ a i (z + i) := by
  induction φ using Multiset.induction_on with
  | empty => simp [cnt]
  | cons y φ ih =>
    have h1 : tenP (l := locOf x) (y ::ₘ φ) {((b, l), 0)} =
        tenP (l := locOf x) {y} {((b, l), 0)} + tenP (l := locOf x) φ {((b, l), 0)} := by
      rw [← Multiset.singleton_add, add_tensorParameter]
    rw [h1, cnt_add, ih, cnt_single x y a b l z hb, ← mul_add, ← Finset.sum_add_distrib]
    simp only [cnt_ite]

def dv (a : BoundedIrreducibleWeilCharacter x.k x.P) : BoundedIrreducibleWeilCharacter x.k x.P := ((locOf x).dual (a, 0)).1

theorem eq_of_mem_tensor_one (H : (locOf x).Laws) {z w : (locOf x).Irr} (h : w ∈ (locOf x).ten z (locOf x).one) : w = z := by
  have h1 := H.tensorParameter_one {(z, 0)}
  simp only [tenP, Multiset.singleton_bind] at h1
  have h2 := Multiset.mem_map_of_mem (fun c => (c, (0 : ℝ) + 0)) h
  rw [h1] at h2
  exact congrArg Prod.fst (Multiset.mem_singleton.1 h2)

theorem one_dec (H : (locOf x).Laws) (a a' : BoundedIrreducibleWeilCharacter x.k x.P) (h : trivialIrreducibleWeilCharacter x.k x.P ∈ boundedConstituents x.k x.P (a'.1 * (dv x a).1)) :
    a' = a := by
  have h1 : (locOf x).one ∈ (locOf x).ten (a', 0) (dv x a, 0) :=
    Multiset.mem_bind.2 ⟨_, h, Multiset.mem_map.2 ⟨0, by simp, rfl⟩⟩
  have h2 := eq_of_mem_tensor_one x H (H.frob _ _ _ h1)
  have h3 : (locOf x).dual (a, 0) = (locOf x).dual (a', 0) := h2
  have h4 := congrArg (locOf x).dual h3
  rw [H.dual_dual, H.dual_dual] at h4
  exact (congrArg Prod.fst h4).symm

theorem dec_one (H : (locOf x).Laws) (a : BoundedIrreducibleWeilCharacter x.k x.P) : trivialIrreducibleWeilCharacter x.k x.P ∈ boundedConstituents x.k x.P (a.1 * (dv x a).1) := by
  have h1 := H.one_mem ((locOf x).dual (a, 0))
  rw [H.dual_dual] at h1
  obtain ⟨c, hc, h2⟩ := Multiset.mem_bind.1 h1
  obtain ⟨i, -, h3⟩ := Multiset.mem_map.1 h2
  have : c = trivialIrreducibleWeilCharacter x.k x.P := congrArg Prod.fst h3
  exact this ▸ hc

def dd (a : BoundedIrreducibleWeilCharacter x.k x.P) : ℕ := ⌊(a.1 1).re⌋₊

theorem auxInvariant_pos (H : (locOf x).Laws) (a) : 0 < dd x a := by
  have : 0 < dd x a * (0 + 1) := H.dim_pos (a, 0)
  omega

theorem auxInvariant_auxMap (H : (locOf x).Laws) (a) : dd x (dv x a) = dd x a := by
  have : dd x (dv x a) * (0 + 1) = dd x a * (0 + 1) := H.dim_dual (a, 0)
  omega

theorem cnt_eq (H : (locOf x).Laws) (φ φ' : WeilDeligneTheory.Par x)
    (h : ∀ ψ : WeilDeligneTheory.Par x, parameterDim ψ < parameterDim φ → ∀ s, ParameterLFactorInv (tenP φ ψ) s = ParameterLFactorInv (tenP φ' ψ) s) (a : BoundedIrreducibleWeilCharacter x.k x.P) (l : ℕ) :
    dd x a * (l + 1) < parameterDim φ → ∀ e, cnt φ a l e = cnt φ' a l e := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl e
    have hb : ∀ a', a' ≠ a → trivialIrreducibleWeilCharacter x.k x.P ∉ boundedConstituents x.k x.P (a'.1 * (dv x a).1) :=
      fun a' ne m => ne (one_dec x H a a' m)
    have hψ : parameterDim (l := locOf x) {((dv x a, l), (0 : ℝ))} < parameterDim φ := by
      have : parameterDim (l := locOf x) {((dv x a, l), (0 : ℝ))} = dd x (dv x a) * (l + 1) := by simp [parameterDim]; rfl
      rw [this, auxInvariant_auxMap x H]; exact hl
    have hz := zeros x WeilDeligneTheory.weil (h _ hψ) (e - l + (l : ℝ) / 2)
    rw [count_tensorParameter x φ a _ l _ hb, count_tensorParameter x φ' a _ l _ hb] at hz
    have hμ : 0 < (boundedConstituents x.k x.P (a.1 * (dv x a).1)).count (trivialIrreducibleWeilCharacter x.k x.P) :=
      Multiset.count_pos.2 (dec_one x H a)
    have hs := Nat.eq_of_mul_eq_mul_left hμ hz
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hs
    have h1 : ∑ i ∈ Finset.range l, cnt φ a i (e - l + i) = ∑ i ∈ Finset.range l, cnt φ' a i (e - l + i) :=
      Finset.sum_congr rfl fun i hi => by
        have hi' := Finset.mem_range.1 hi
        refine ih i hi' (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hl) _
    rw [h1] at hs
    have h2 := Nat.add_left_cancel hs
    rwa [sub_add_cancel] at h2
end LocalCorrespondence.GaloisUniquenessCounting
namespace LocalCorrespondence
open LocalCorrespondence.GaloisUniquenessCounting
theorem galoisLFactorsDetermineParameter_holds : GaloisLFactorsDetermineParameter := by
  intro pt φ φ' hn h
  have H : (WeilDeligneTheory.locOf pt).Laws := WeilDeligneTheory.laws_fin WeilDeligneTheory.weil pt (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.1
  exact GaloisUniquenessCombinatorics.comb (dd pt) (auxInvariant_pos pt H) φ φ' hn fun a l e hl => cnt_eq pt H φ φ' h a l hl e
end LocalCorrespondence
end
end
