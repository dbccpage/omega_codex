import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLatticeStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open FiniteLengthSystem PP Classical
namespace Gr
variable {A : Arith} {dg : Degree A} {C : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

def pv {M : Type u} [_root_.Zero M] (E : ι → Prop) (x : ι → M) : ι → M := fun i => if E i then x i else 0
def prj (E : ι → Prop) : Matrix ι ι ℚ := intCastMatrix₂ ℚ (.of fun a b => if a = b ∧ E a then (1 : ℤ) else 0)
omit [Fintype ι] in
theorem prj_apply (E : ι → Prop) (a b) : prj E a b = if a = b then (if E a then 1 else 0) else 0 := by
  by_cases h : a = b <;> by_cases h' : E a <;> simp [prj, intCastMatrix₂, h, h'] <;> simp_all
theorem act_prj (E : ι → Prop) (x : ι → A.M.W) : act A.M.W (prj E) x = pv E x := by
  funext a; simp [act_apply, prj_apply, pv, ite_smul]
theorem re_prj (E : ι → Prop) (x : ι → ℝ) : re (prj E) *ᵥ x = pv E x := by
  funext a; simp [re, mulVec, dotProduct, prj_apply, pv, apply_ite (Rat.cast : ℚ → ℝ)]
theorem euclideanForm_coordProj_le (E : ι → Prop) (x) : euc ι (pv E x) ≤ euc ι x := by
  rw [euclideanForm_apply, euclideanForm_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold pv; split_ifs
  exacts [le_rfl, by simpa using sq_nonneg _]
omit [Fintype κ] in
theorem mulVec_coordProj {E : ι → Prop} {E' : κ → Prop} {M M' : Matrix κ ι ℝ}
    (h : ∀ a b, (if E b then M a b else 0) = if E' a then M' a b else 0) (x) : M *ᵥ pv E x = pv E' (M' *ᵥ x) := by
  funext a
  have : ∀ b, M a b * pv E x b = (if E' a then M' a b else 0) * x b := fun b => by
    rw [← h]; unfold pv; split_ifs <;> simp
  simp only [mulVec, dotProduct, this]
  unfold pv; split_ifs <;> simp [mulVec, dotProduct]
omit [Fintype κ] in
theorem mul_off {E : ι → Prop} {M M' : Matrix κ ι ℝ} (h : ∀ a b, ¬E b → M a b = M' a b) {x} (hx : pv E x = 0) :
    M *ᵥ x = M' *ᵥ x := funext fun a => Finset.sum_congr rfl fun b _ => by
  by_cases e : E b
  · have : x b = 0 := by simpa [pv, e] using congrFun hx b
    simp [this]
  · simp [h a b e]

def cut (E : ι → Prop) (S : A.M.Sub ι) : A.M.Sub ι := kerQ (prj E) S ⊔ S.map (prj E)
variable {E : ι → Prop} {S : A.M.Sub ι}
theorem cut_mono {S' : A.M.Sub ι} (h : S ≤ S') : cut E S ≤ cut E S' :=
  sup_le_sup (inf_le_inf_right _ h) (Sub.map_mono _ h)
theorem cut_word (h : A.Word S) : A.Word (cut E S) := Word.sup (word_kerQ4 _ h) (Word.map _ h)
theorem cut_inf : kerQ (prj E) S ⊓ S.map (prj E) = ⊥ := bot_unique (by
  rintro _ ⟨⟨-, a⟩, y, -, rfl⟩
  change act A.M.W _ _ = 0 at a ⊢
  rw [act_prj] at a
  rw [← a, act_prj]
  funext i; unfold pv; split_ifs <;> rfl)
theorem length_cut₂ : lg (cut E S) = lg S := by
  have := length_modular₂ (kerQ (prj E) S) (S.map (prj E))
  rw [cut_inf, length_bot₂] at this
  rw [length_eq_map_add_ker (prj E) S, cut]; linarith
theorem cut_eq (h : S.map (prj E) ≤ S) : cut E S = S :=
  ValLat.eq_of_le_of_val_le (sup_le inf_le_left h) length_cut₂.ge
theorem cut_oplus (E' : κ → Prop) (Z : A.M.Sub κ) :
    cut (Sum.elim E E') (S.oplus Z : A.M.Sub (ι ⊕ κ)) = (cut E S).oplus (cut E' Z) := by
  refine ValLat.eq_of_le_of_val_le (sup_le ?_ ?_) (by
    change lg _ ≤ lg _
    rw [length_cut₂, length_oplus, length_oplus, length_cut₂, length_cut₂])
  · rintro x ⟨a, b⟩
    change act A.M.W _ _ = 0 at b
    rw [act_prj] at b
    exact ⟨Submodule.mem_sup_left ⟨a.1, (act_prj _ _).trans (funext fun i => congrFun b (.inl i))⟩,
      Submodule.mem_sup_left ⟨a.2, (act_prj _ _).trans (funext fun i => congrFun b (.inr i))⟩⟩
  · rintro _ ⟨x, a, rfl⟩
    rw [act_prj]
    exact ⟨Submodule.mem_sup_right ⟨_, a.1, act_prj _ _⟩, Submodule.mem_sup_right ⟨_, a.2, act_prj _ _⟩⟩

theorem ht_cut (T : TauLaws dg) (H : HtLaws dg C) {Q Q' : Form ι} (hS : A.Word S) (hQ : Q.PosDef) (hQ' : Q'.PosDef)
    (h₁ : ∀ x, Q' (pv E x) ≤ Q x) (h₂ : ∀ x, pv E x = 0 → Q' x ≤ Q x) :
    HeightForForm dg (cut E S) Q' ≤ HeightForForm dg S Q + 4 * (C * mu (2 * card ι)) := by
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  have g := H.gate (prj E) S Q Q' 0 hS hQ hQ' fun x => by simpa [re_prj] using h₁ x
  have t := T.int (.of fun a b => if a = b ∧ E a then (1 : ℤ) else 0) S hS
  have t' : 0 ≤ tauQ (prj E) S := t.2.trans t.1.ge
  have s := H.sup_inf _ _ Q' (word_kerQ4 (prj E) hS) (Word.map (prj E) hS) hQ'
  rw [cut_inf, H.bot _ hQ'] at s
  let u : Matrix ι {i // ¬E i} ℚ := fun a b => if a = b then 1 else 0
  have ui : Function.Injective u.mulVec := fun x y e => funext fun b => by
    simpa [u, mulVec, dotProduct, Subtype.coe_inj] using congrFun e b
  have e : (S.comap u).map u = kerQ (prj E) S := by
    rw [Sub.map_comap, inf_comm]
    congr 1
    refine le_antisymm ?_ fun x hx => ⟨fun b => x b, trivial, funext fun a => ?_⟩
    · rintro _ ⟨y, -, rfl⟩
      refine (act_prj _ _).trans (funext fun a => ?_)
      unfold pv; split_ifs with h
      · rw [act_apply]
        exact Finset.sum_eq_zero fun b _ => by rw [show u a b = 0 from if_neg fun e : a = b => b.2 (e ▸ h), zero_smul]
      · rfl
    · rw [act_apply]
      by_cases h : E a
      · have := congrFun ((act_prj _ _).symm.trans hx) a
        rw [pv, if_pos h] at this
        rw [this]
        exact Finset.sum_eq_zero fun b _ => by rw [show u a b = 0 from if_neg fun e : a = b => b.2 (e ▸ h), zero_smul]
      · rw [Finset.sum_eq_single ⟨a, h⟩ (fun b _ n => by
          rw [show u a b = 0 from if_neg fun e : a = b => n (Subtype.ext e.symm), zero_smul]) (by simp)]
        simp [u]
  have w : A.Word (S.comap u : A.M.Sub _) := Word.comap u hS
  have pd : ∀ {F : Form ι}, F.PosDef → (pull (re u) F).PosDef := fun h x hx =>
    h _ fun e => hx ((formLaws.inj u).1 ui (e.trans (mulVec_zero _).symm))
  have i₁ := abs_le.1 (H.inj u _ Q w hQ ui)
  have i₂ := abs_le.1 (H.inj u _ Q' w hQ' ui)
  have m := H.mono _ _ _ 0 w (pd hQ') (pd hQ) fun x => by
    rw [mul_zero, Real.exp_zero, one_mul]
    refine h₂ _ (funext fun a => ?_)
    unfold pv; split_ifs with h
    · exact Finset.sum_eq_zero fun b _ => by
        simp [re, show u a b = 0 from if_neg fun e : a = b => b.2 (e ▸ h)]
    · rfl
  rw [e] at i₁ i₂
  have c₁ := mul_le_mul_of_nonneg_left (mu_mono (show card {i // ¬E i} + card ι ≤ 2 * card ι by
    have := card_subtype_le fun i => ¬E i; omega)) C0
  have c₂ := mul_le_mul_of_nonneg_left (mu_mono (show card ι ≤ 2 * card ι by omega)) C0
  rw [← two_mul] at g
  unfold cut
  linarith [i₁.2, i₂.1]

def cuts (E : ℕ → ι → Prop) : ℕ → A.M.Sub ι → A.M.Sub ι
  | 0, S => S
  | k + 1, S => cuts E k (cut (E k) S)
variable {E : ℕ → ι → Prop}
theorem cuts_ind {p : A.M.Sub ι → Prop} (h : ∀ i S, p S → p (cut (E i) S)) : ∀ k S, p S → p (cuts E k S)
  | 0, _, a => a
  | k + 1, S, a => cuts_ind h k _ (h k S a)
theorem cuts_mono : ∀ k {S S' : A.M.Sub ι}, S ≤ S' → cuts E k S ≤ cuts E k S'
  | 0, _, _, a => a
  | k + 1, _, _, a => cuts_mono k (cut_mono a)
theorem length_cuts (k) : lg (cuts E k S) = lg S :=
  cuts_ind (p := fun U => lg U = lg S) (fun _ _ a => length_cut₂.trans a) k S rfl
theorem cuts_word (k) (h : A.Word S) : A.Word (cuts E k S) := cuts_ind (p := fun U => A.Word U) (fun _ _ => cut_word) k S h
theorem cuts_oplus {E' : ℕ → κ → Prop} {Z : A.M.Sub κ} (h : ∀ i, Z.map (prj (E' i)) ≤ Z) : ∀ k (S : A.M.Sub ι),
    cuts (fun i => Sum.elim (E i) (E' i)) k (S.oplus Z : A.M.Sub (ι ⊕ κ)) = (cuts E k S).oplus Z
  | 0, _ => rfl
  | k + 1, S => by rw [cuts, cut_oplus, cut_eq (h k), cuts_oplus h k, cuts]
theorem ht_cuts (T : TauLaws dg) (H : HtLaws dg C) {Q : ℕ → Form ι} (hQ : ∀ i, (Q i).PosDef)
    (h₁ : ∀ i x, Q i (pv (E i) x) ≤ Q (i + 1) x) (h₂ : ∀ i x, pv (E i) x = 0 → Q i x ≤ Q (i + 1) x) :
    ∀ k (S : A.M.Sub ι), A.Word S → HeightForForm dg (cuts E k S) (Q 0) ≤ HeightForForm dg S (Q k) + k * (4 * (C * mu (2 * card ι)))
  | 0, _, _ => by simp [cuts]
  | k + 1, S, a => by
    have := ht_cuts T H hQ h₁ h₂ k _ (cut_word (E := E k) a)
    have := ht_cut T H a (hQ (k + 1)) (hQ k) (h₁ k) (h₂ k)
    rw [cuts]; push_cast; linarith

abbrev ob (Q : Form ι) (M : Matrix κ ι ℝ) (S : A.M.Sub ι) : Obj A κ := { ι := ι, S := S, Q := Q + normSqForm M, a := M }
theorem len_cuts (T : TauLaws dg) (H : HtLaws dg C) {Q : Form ι} (hQ : Q.PosDef) {E' : ℕ → κ → Prop} {M : ℕ → Matrix κ ι ℝ}
    (q : ∀ i x, Q (pv (E i) x) ≤ Q x) (m₁ : ∀ i x, M i *ᵥ pv (E i) x = pv (E' i) (M (i + 1) *ᵥ x))
    (m₂ : ∀ i x, pv (E i) x = 0 → M i *ᵥ x = M (i + 1) *ᵥ x) {Z : A.M.Sub κ} (hZ : A.Word Z)
    (z : ∀ i, Z.map (prj (E' i)) ≤ Z) (hS : A.Word S) (k : ℕ) (r : ℝ) {h : ℝ} (h0 : 0 ≤ h)
    (b : ∀ x, euc κ (M k *ᵥ x) ≤ Real.exp (2 * h) * Q x) :
    ((ob Q (M 0) (cuts E k S)).add (.plain Z)).len dg r ≤ ((ob Q (M k) S).add (.plain Z)).len dg r +
      (HeightForForm dg S Q - HeightForForm dg (cuts E k S) Q) + (h + 1) * card ι + (4 * k + 2) * (C * mu (2 * card (ι ⊕ κ))) := by
  have C0 : 0 ≤ C := zero_le_one.trans H.one_le
  have p₀ : ∀ i, (Q + normSqForm (M i)).PosDef := fun i => posDef_add hQ fun _ => euclideanForm_nonneg _
  have p₁ : ∀ i, (orthogonalSumForm (Q + normSqForm (M i)) (euc κ)).PosDef := fun i => posDef_orthogonalSumForm (p₀ i) euclideanForm_posDef
  let F : ℕ → Form (ι ⊕ κ) := fun i => (2 : ℝ) • orthogonalSumForm (Q + normSqForm (M i)) (euc κ) + Real.exp (2 * r) • normSqForm (fromCols (M i) 1)
  have Fa : ∀ i x, F i x = 2 * (Q (fun a => x (.inl a)) + euc κ (M i *ᵥ fun a => x (.inl a)) + euc κ fun a => x (.inr a)) +
      Real.exp (2 * r) * euc κ ((M i *ᵥ fun a => x (.inl a)) + fun a => x (.inr a)) := fun i x => by
    simp [F, fromCols_mulVec, Function.comp_def]
  have key := ht_cuts (E := fun i => Sum.elim (E i) (E' i)) (Q := F) T H
    (fun i => posDef_add ((p₁ i).smul two_pos) fun _ => mul_nonneg (Real.exp_pos _).le (euclideanForm_nonneg _)) (fun i x => by
      rw [Fa, Fa]
      change 2 * (Q (pv (E i) fun a => x (.inl a)) + euc κ (M i *ᵥ pv (E i) fun a => x (.inl a)) +
        euc κ (pv (E' i) fun a => x (.inr a))) + _ * euc κ ((M i *ᵥ pv (E i) fun a => x (.inl a)) + pv (E' i) fun a => x (.inr a)) ≤ _
      rw [m₁, show ∀ u v : κ → ℝ, pv (E' i) u + pv (E' i) v = pv (E' i) (u + v) from fun u v => funext fun a => by
        simp only [pv, Pi.add_apply]; split_ifs <;> simp]
      gcongr
      exacts [q _ _, euclideanForm_coordProj_le _ _, euclideanForm_coordProj_le _ _, euclideanForm_coordProj_le _ _])
    (fun i x e => by rw [Fa, Fa, m₂ i _ (funext fun a => congrFun e (.inl a))]) k _ (Word.oplus hS hZ)
  rw [cuts_oplus z] at key
  have w := cuts_word (E := E) k hS
  have two : (2 : ℝ) = Real.exp (2 * (Real.log 2 / 2)) := by rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log two_pos]
  have s₁ := H.scale _ _ (Real.log 2 / 2) (Word.oplus hS hZ) (p₁ k)
  have s₂ := H.scale _ _ (Real.log 2 / 2) (Word.oplus w hZ) (p₁ 0)
  rw [← two, length_oplus] at s₁ s₂
  rw [length_cuts] at s₂
  have o₁ := (abs_le.1 (H.osum _ _ _ _ hS hZ (p₀ k) euclideanForm_posDef)).2
  have o₂ := (abs_le.1 (H.osum _ _ _ _ w hZ (p₀ 0) euclideanForm_posDef)).1
  have n₁ := H.mono S _ Q (h + 1) hS (p₀ k) hQ fun x => by
    have := b x
    have a := hQ.nonneg x
    have c := mul_le_mul_of_nonneg_right (Real.one_le_exp (by linarith : 0 ≤ 2 * h)) a
    rw [mul_add, Real.exp_add, mul_right_comm]
    change Q x + euc κ (M k *ᵥ x) ≤ _
    nlinarith [four_le_exp]
  have n₂ := H.mono _ Q _ 0 w hQ (p₀ 0) fun x => by simpa using euclideanForm_nonneg _
  have l := mul_le_mul_of_nonneg_left (length_le_card₃ S) (by linarith : 0 ≤ h + 1)
  have c := mul_le_mul_of_nonneg_left (mu_mono (show card ι + card κ ≤ 2 * card (ι ⊕ κ) by rw [card_sum]; omega)) C0
  change HeightForForm dg _ (F 0) - HeightForForm dg ((cuts E k S).oplus Z : A.M.Sub (ι ⊕ κ)) ((2 : ℝ) • orthogonalSumForm (Q + normSqForm (M 0)) (euc κ)) ≤
    HeightForForm dg _ (F k) - HeightForForm dg (S.oplus Z : A.M.Sub (ι ⊕ κ)) ((2 : ℝ) • orthogonalSumForm (Q + normSqForm (M k)) (euc κ)) + _ + _ + _
  change HeightForForm dg ((cuts E k S).oplus Z : A.M.Sub (ι ⊕ κ)) _ - _ ≤ HeightForForm dg (S.oplus Z : A.M.Sub (ι ⊕ κ)) _ - _ + _ + _ + _
  linarith

end Gr
end PeriodBoundGradedLattices
