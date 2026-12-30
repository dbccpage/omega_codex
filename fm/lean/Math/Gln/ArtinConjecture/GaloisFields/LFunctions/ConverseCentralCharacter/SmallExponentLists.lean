import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.CentralCharacterArchimedeanData
set_option autoImplicit false
open scoped Classical
open Complex
noncomputable section
namespace ArtinGaloisProofs.ConverseArchimedeanParameters
open Finset

abbrev El := SymmetricPowerDeduction.RI × ℝ

def D (L : List El) : ℕ := (L.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum

def E : List El → ℕ → ℕ
  | [], _ => 0
  | (⟨.inl b, _⟩ :: _), 0 => if b.1 then 1 else 0
  | (⟨.inl _, _⟩ :: L), i + 1 => E L i
  | (⟨.inr _, _⟩ :: _), 0 => 0
  | (⟨.inr k, _⟩ :: _), 1 => ((k.1 : ℕ) + 1) % 2
  | (⟨.inr _, _⟩ :: L), i + 2 => E L i

def K : List El → ℕ → ℕ
  | [], _ => 0
  | (⟨.inl _, _⟩ :: _), 0 => 0
  | (⟨.inl _, _⟩ :: L), i + 1 => K L i
  | (⟨.inr k, _⟩ :: _), 0 => k.1
  | (⟨.inr _, _⟩ :: _), 1 => 0
  | (⟨.inr _, _⟩ :: L), i + 2 => K L i

def C : List El → ℕ → ℂ
  | [], _ => 0
  | (⟨.inl b, r⟩ :: _), 0 => r + b.2 * I
  | (⟨.inl _, _⟩ :: L), i + 1 => C L i
  | (⟨.inr k, r⟩ :: _), 0 => r + k.2 * I
  | (⟨.inr k, r⟩ :: _), 1 => r + k.2 * I
  | (⟨.inr _, _⟩ :: L), i + 2 => C L i

def HasPositivePredecessor (k : ℕ → ℕ) (i : ℕ) : Prop := 0 < i ∧ 0 < k (i - 1)
def ST (k : ℕ → ℕ) (i : ℕ) : ℕ := if HasPositivePredecessor k i then i - 1 else i
def HalfWeightOffset (k : ℕ → ℕ) (i : ℕ) : ℂ := if HasPositivePredecessor k i then -(k (i - 1) : ℂ) / 2 else (k i : ℂ) / 2
def G (L : List El) (i : ℕ) : El :=
  (if h : 0 < K L i then .inr (⟨K L i, h⟩, (C L i).im) else .inl (decide (Odd (E L i)), (C L i).im), (C L i).re)

theorem sc0 (k : ℕ → ℕ) : ¬ HasPositivePredecessor k 0 := fun h => (lt_irrefl 0 h.1)

theorem second_shift_one_iff {k k' : ℕ → ℕ} (h0 : k' 0 = 0) (hs : ∀ i, k' (i + 1) = k i) (i : ℕ) : HasPositivePredecessor k' (i + 1) ↔ HasPositivePredecessor k i := by
  cases i with
  | zero => simp [HasPositivePredecessor, h0]
  | succ j => simp [HasPositivePredecessor, hs]

theorem second_shift_two_iff {k k' : ℕ → ℕ} (h1 : k' 1 = 0) (hs : ∀ i, k' (i + 2) = k i) (i : ℕ) : HasPositivePredecessor k' (i + 2) ↔ HasPositivePredecessor k i := by
  cases i with
  | zero => simp [HasPositivePredecessor, h1]
  | succ j => simp only [HasPositivePredecessor, show j + 1 + 2 - 1 = j + 2 by omega, hs, show j + 1 - 1 = j by omega]; simp

theorem start_shift_one {k k' : ℕ → ℕ} (h0 : k' 0 = 0) (hs : ∀ i, k' (i + 1) = k i) (i : ℕ) : ST k' (i + 1) = ST k i + 1 := by
  unfold ST; rw [second_shift_one_iff h0 hs]
  split_ifs with h
  · have := h.1; omega
  · rfl

theorem start_shift_two {k k' : ℕ → ℕ} (h1 : k' 1 = 0) (hs : ∀ i, k' (i + 2) = k i) (i : ℕ) : ST k' (i + 2) = ST k i + 2 := by
  unfold ST; rw [second_shift_two_iff h1 hs]
  split_ifs with h
  · have := h.1; omega
  · rfl

theorem halfWeightOffset_shift_one {k k' : ℕ → ℕ} (h0 : k' 0 = 0) (hs : ∀ i, k' (i + 1) = k i) (i : ℕ) : HalfWeightOffset k' (i + 1) = HalfWeightOffset k i := by
  unfold HalfWeightOffset; rw [second_shift_one_iff h0 hs]
  split_ifs with h
  · have := h.1
    rw [show i + 1 - 1 = (i - 1) + 1 by omega, hs]
  · rw [hs]

theorem halfWeightOffset_shift_two {k k' : ℕ → ℕ} (h1 : k' 1 = 0) (hs : ∀ i, k' (i + 2) = k i) (i : ℕ) : HalfWeightOffset k' (i + 2) = HalfWeightOffset k i := by
  unfold HalfWeightOffset; rw [second_shift_two_iff h1 hs]
  split_ifs with h
  · have := h.1
    rw [show i + 2 - 1 = (i - 1) + 2 by omega, hs]
  · rw [hs]


theorem D_inl (b : Bool × ℝ) (r : ℝ) (L : List El) : D (⟨.inl b, r⟩ :: L) = D L + 1 := by
  simp [D, SymmetricPowerDeduction.RI.dim]; omega
theorem D_inr (k : ℕ+ × ℝ) (r : ℝ) (L : List El) : D (⟨.inr k, r⟩ :: L) = D L + 2 := by
  simp [D, SymmetricPowerDeduction.RI.dim]; omega

def Inv (L : List El) : Prop :=
  (∀ i < D L, 0 < K L i → i + 1 < D L ∧ K L (i + 1) = 0) ∧
  (∀ i < D L, 0 < K L i → (E L i + E L (i + 1) + K L i + 1) % 2 = 0) ∧
  (∀ i < D L, |(C L i).re| < 1 / 2) ∧
  (∑ i ∈ range (D L), if HasPositivePredecessor (K L) i then (0 : Multiset El) else {G L i}) = (L : Multiset El) ∧
  (ArtinGalois.Par.detReal (L : Multiset El)).1 = (-1) ^ (∑ i ∈ range (D L), E L i) ∧
  (ArtinGalois.Par.detReal (L : Multiset El)).2 = ∑ i ∈ range (D L), (C L (ST (K L) i) + HalfWeightOffset (K L) i)

theorem inv_nil : Inv [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [D, ArtinGalois.Par.detReal]

theorem realDet_cons (a : El) (L : List El) : ArtinGalois.Par.detReal ((a :: L : List El) : Multiset El) =
    ((Sum.elim (fun b : Bool × ℝ => if b.1 then (-1 : ℤ) else 1) (fun b : ℕ+ × ℝ => (-1) ^ ((b.1 : ℕ) + 1)) a.1) *
      (ArtinGalois.Par.detReal (L : Multiset El)).1,
     (Sum.elim (fun b : Bool × ℝ => (a.2 : ℂ) + b.2 * I) (fun b : ℕ+ × ℝ => 2 * ((a.2 : ℂ) + b.2 * I)) a.1) +
      (ArtinGalois.Par.detReal (L : Multiset El)).2) := by
  simp [ArtinGalois.Par.detReal, ← Multiset.cons_coe]

theorem inv_inl (b : Bool × ℝ) (r : ℝ) (L : List El) (hr : |r| < 1 / 2) (h : Inv L) : Inv (⟨.inl b, r⟩ :: L) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k0 : K (⟨.inl b, r⟩ :: L) 0 = 0 := rfl
  have ks : ∀ i, K (⟨.inl b, r⟩ :: L) (i + 1) = K L i := fun i => rfl
  have es : ∀ i, E (⟨.inl b, r⟩ :: L) (i + 1) = E L i := fun i => rfl
  have cs : ∀ i, C (⟨.inl b, r⟩ :: L) (i + 1) = C L i := fun i => rfl
  have gs : ∀ i, G (⟨.inl b, r⟩ :: L) (i + 1) = G L i := fun i => rfl
  rw [Inv, D_inl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hk
    cases i with
    | zero => simp [k0] at hk
    | succ j => rw [ks] at hk ⊢; have := h1 j (by omega) hk; exact ⟨by omega, this.2⟩
  · intro i hi hk
    cases i with
    | zero => simp [k0] at hk
    | succ j => rw [ks] at hk; rw [es, es, ks]; exact h2 j (by omega) hk
  · intro i hi
    cases i with
    | zero => show |((r : ℂ) + b.2 * I).re| < 1 / 2; simpa using hr
    | succ j => rw [cs]; exact h3 j (by omega)
  · rw [sum_range_succ']
    simp only [second_shift_one_iff k0 ks, gs, h4, if_neg (sc0 _)]
    have : G (⟨.inl b, r⟩ :: L) 0 = ⟨.inl b, r⟩ := by
      obtain ⟨b1, b2⟩ := b
      cases b1 <;> simp [G, k0, E, C]
    rw [this, ← Multiset.cons_coe, add_comm, Multiset.singleton_add]
  · rw [realDet_cons, h5, sum_range_succ', pow_add]
    simp only [es]
    obtain ⟨b1, b2⟩ := b
    cases b1 <;> simp [E, mul_comm]
  · rw [realDet_cons, h6, sum_range_succ']
    simp only [start_shift_one k0 ks, halfWeightOffset_shift_one k0 ks, cs]
    have : C (⟨.inl b, r⟩ :: L) (ST (K (⟨.inl b, r⟩ :: L)) 0) + HalfWeightOffset (K (⟨.inl b, r⟩ :: L)) 0 = (r : ℂ) + b.2 * I := by
      simp [ST, HalfWeightOffset, sc0, k0, C]
    rw [this]; simp [add_comm]

theorem inv_inr (k : ℕ+ × ℝ) (r : ℝ) (L : List El) (hr : |r| < 1 / 2) (h : Inv L) : Inv (⟨.inr k, r⟩ :: L) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k0 : K (⟨.inr k, r⟩ :: L) 0 = k.1 := rfl
  have k1 : K (⟨.inr k, r⟩ :: L) 1 = 0 := rfl
  have ks : ∀ i, K (⟨.inr k, r⟩ :: L) (i + 2) = K L i := fun i => rfl
  have e0 : E (⟨.inr k, r⟩ :: L) 0 = 0 := rfl
  have e1 : E (⟨.inr k, r⟩ :: L) 1 = ((k.1 : ℕ) + 1) % 2 := rfl
  have es : ∀ i, E (⟨.inr k, r⟩ :: L) (i + 2) = E L i := fun i => rfl
  have c0 : C (⟨.inr k, r⟩ :: L) 0 = r + k.2 * I := rfl
  have c1 : C (⟨.inr k, r⟩ :: L) 1 = r + k.2 * I := rfl
  have cs : ∀ i, C (⟨.inr k, r⟩ :: L) (i + 2) = C L i := fun i => rfl
  have gs : ∀ i, G (⟨.inr k, r⟩ :: L) (i + 2) = G L i := fun i => rfl
  have two : ∀ i : ℕ, i + 1 + 1 = i + 2 := fun i => rfl
  have sc1 : HasPositivePredecessor (K (⟨.inr k, r⟩ :: L)) 1 := ⟨Nat.one_pos, by rw [Nat.sub_self, k0]; exact k.1.pos⟩
  rw [Inv, D_inr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hk
    match i, hi, hk with
    | 0, hi, hk => exact ⟨by omega, k1⟩
    | 1, hi, hk => rw [k1] at hk; omega
    | j + 2, hi, hk =>
      rw [ks] at hk
      have := h1 j (by omega) hk
      exact ⟨by omega, this.2⟩
  · intro i hi hk
    match i, hi, hk with
    | 0, hi, hk => rw [e0, e1, k0]; omega
    | 1, hi, hk => rw [k1] at hk; omega
    | j + 2, hi, hk =>
      rw [ks] at hk
      have e3 : E (⟨.inr k, r⟩ :: L) (j + 2 + 1) = E L (j + 1) := rfl
      rw [es, e3, ks]; exact h2 j (by omega) hk
  · intro i hi
    match i, hi with
    | 0, _ => rw [c0]; simpa using hr
    | 1, _ => rw [c1]; simpa using hr
    | j + 2, hi => rw [cs]; exact h3 j (by omega)
  · rw [sum_range_succ', sum_range_succ']
    simp only [two, second_shift_two_iff k1 ks, gs, h4, if_neg (sc0 _), if_pos sc1]
    have : G (⟨.inr k, r⟩ :: L) 0 = ⟨.inr k, r⟩ := by
      simp [G, k0, c0, k.1.pos]
      rfl
    rw [this, ← Multiset.cons_coe, add_zero, add_comm, Multiset.singleton_add]
  · rw [realDet_cons, h5, sum_range_succ', sum_range_succ']
    simp only [two, es, e0, e1, pow_add, add_zero]
    rw [← neg_one_pow_eq_pow_mod_two]
    simp only [Sum.elim_inr]
    ring
  · rw [realDet_cons, h6, sum_range_succ', sum_range_succ']
    simp only [two, start_shift_two k1 ks, halfWeightOffset_shift_two k1 ks, cs]
    have a0 : ST (K (⟨.inr k, r⟩ :: L)) 0 = 0 := by simp [ST, sc0]
    have a1 : ST (K (⟨.inr k, r⟩ :: L)) 1 = 0 := by simp [ST, sc1]
    have o0 : HalfWeightOffset (K (⟨.inr k, r⟩ :: L)) 0 = (k.1 : ℂ) / 2 := by simp [HalfWeightOffset, sc0, k0]
    have o1 : HalfWeightOffset (K (⟨.inr k, r⟩ :: L)) 1 = -(k.1 : ℂ) / 2 := by simp [HalfWeightOffset, sc1, k0]
    rw [a0, a1, o0, o1, c0]
    simp only [Sum.elim_inr]
    ring

theorem inv_all (L : List El) (hs : ∀ a ∈ L, |a.2| < 1 / 2) : Inv L := by
  induction L with
  | nil => exact inv_nil
  | cons a L ih =>
    have ih' := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
    have ha := hs a (List.mem_cons_self ..)
    obtain ⟨b | k, r⟩ := a
    · exact inv_inl b r L ha ih'
    · exact inv_inr k r L ha ih'

end ArtinGaloisProofs.ConverseArchimedeanParameters
