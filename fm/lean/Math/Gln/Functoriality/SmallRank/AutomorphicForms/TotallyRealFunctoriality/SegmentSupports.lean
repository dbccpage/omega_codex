import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.LocalParameters
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality
open SymmetricPowerDeduction.Loc
variable {l : SymmetricPowerDeduction.Loc}
theorem mem_sup {φ : l.Par} {p : l.Irr × ℝ} : p ∈ sup φ ↔
    ∃ a ∈ φ, ∃ j : ℕ, j < l.len a.1 ∧ p = (l.cu a.1, a.2 + (((l.len a.1 : ℝ) - 1) / 2 - j)) := by
  simp only [sup, Multiset.mem_bind, Multiset.mem_map, Multiset.mem_range]
  exact exists_congr fun a => and_congr_right fun _ =>
    ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
theorem sup_cons (a : l.Irr × ℝ) (φ : l.Par) : sup (a ::ₘ φ) = sup ({a} : l.Par) + sup φ := by
  simp [sup, Multiset.cons_bind]
theorem seg_real {t t' e : ℝ} {L L' j j' : ℕ} (ht : |t| < 1 / 2) (ht' : |t'| < 1 / 2) (hj : j < L) (hj' : j' < L')
    (e1 : e = t + (((L : ℝ) - 1) / 2 - j)) (e2 : e = t' + (((L' : ℝ) - 1) / 2 - j'))
    (b : ∀ i : ℕ, i < L → |t + (((L : ℝ) - 1) / 2 - i)| ≤ |e|)
    (b' : ∀ i : ℕ, i < L' → |t' + (((L' : ℝ) - 1) / 2 - i)| ≤ |e|) : L = L' ∧ t = t' := by
  have p : 0 < L := by omega
  have p' : 0 < L' := by omega
  have b0 := b 0 p
  have b1 := b (L - 1) (by omega)
  have c0 := b' 0 p'
  have c1 := b' (L' - 1) (by omega)
  rw [Nat.cast_sub (by omega)] at b1 c1
  simp only [Nat.cast_zero, Nat.cast_one, sub_zero] at b0 b1 c0 c1
  have jl : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
  have jl' : (j' : ℝ) + 1 ≤ L' := by exact_mod_cast hj'
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have j0' : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  obtain ⟨h3, h4⟩ := abs_lt.1 ht'
  have key : (L : ℝ) < L' + 1 ∧ (L' : ℝ) < L + 1 ∧ ((L : ℝ) = L' → t = t') := by
    rcases le_total 0 e with h | h
    · rw [abs_of_nonneg h] at b0 b1 c0 c1
      have a0 := (le_abs_self _).trans b0
      have a1 := (neg_le_abs _).trans b1
      have a2 := (le_abs_self _).trans c0
      have a3 := (neg_le_abs _).trans c1
      refine ⟨?_, ?_, fun q => ?_⟩
      · linarith
      · linarith
      · linarith
    · rw [abs_of_nonpos h] at b0 b1 c0 c1
      have a0 := (le_abs_self _).trans b0
      have a1 := (neg_le_abs _).trans b1
      have a2 := (le_abs_self _).trans c0
      have a3 := (neg_le_abs _).trans c1
      refine ⟨?_, ?_, fun q => ?_⟩
      · linarith
      · linarith
      · linarith
  obtain ⟨k1, k2, k3⟩ := key
  have : L = L' := by
    have u1 : L < L' + 1 := by exact_mod_cast k1
    have u2 : L' < L + 1 := by exact_mod_cast k2
    omega
  exact ⟨this, k3 (by rw [this])⟩
theorem sup_inj (hc : ∀ a b : l.Irr, l.cu a = l.cu b → l.len a = l.len b → a = b) (hp : ∀ a, 0 < l.len a) :
    ∀ (n : ℕ) (φ ψ : l.Par), Multiset.card φ = n → SymmetricPowerDeduction.Loc.Small φ → SymmetricPowerDeduction.Loc.Small ψ → sup φ = sup ψ → φ = ψ := by
  intro n
  induction n with
  | zero =>
    intro φ ψ h _ _ e
    obtain rfl := Multiset.card_eq_zero.1 h
    refine (Multiset.eq_zero_of_forall_notMem fun a m => ?_).symm
    have : (l.cu a.1, a.2 + (((l.len a.1 : ℝ) - 1) / 2 - (0 : ℕ))) ∈ sup ψ := mem_sup.2 ⟨a, m, 0, hp _, rfl⟩
    rw [← e] at this
    simp [sup] at this
  | succ n ih =>
    intro φ ψ h s s' e
    obtain ⟨a₀, m₀⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [h]; exact Nat.succ_pos n)
    have ne : (sup φ).toFinset.Nonempty := ⟨_, Multiset.mem_toFinset.2 (mem_sup.2 ⟨a₀, m₀, 0, hp _, rfl⟩)⟩
    obtain ⟨p, hp1, hmax⟩ := (sup φ).toFinset.exists_max_image (fun p => |p.2|) ne
    have hmax' : ∀ q ∈ sup φ, |q.2| ≤ |p.2| := fun q m => hmax q (Multiset.mem_toFinset.2 m)
    have m1 := Multiset.mem_toFinset.1 hp1
    have m2 := e ▸ m1
    obtain ⟨a, ha, j, hj, ea⟩ := mem_sup.1 m1
    obtain ⟨b, hb, j', hj', eb⟩ := mem_sup.1 m2
    have ee : p.2 = a.2 + (((l.len a.1 : ℝ) - 1) / 2 - j) := congrArg Prod.snd ea
    have ee' : p.2 = b.2 + (((l.len b.1 : ℝ) - 1) / 2 - j') := congrArg Prod.snd eb
    obtain ⟨q1, q2⟩ := seg_real (s a ha) (s' b hb) hj hj' ee ee'
      (fun i hi => hmax' _ (mem_sup.2 ⟨a, ha, i, hi, rfl⟩))
      (fun i hi => hmax' _ (e ▸ mem_sup.2 ⟨b, hb, i, hi, rfl⟩) |>.trans le_rfl)
    have ab : a = b := Prod.ext (hc _ _ ((congrArg Prod.fst ea).symm.trans (congrArg Prod.fst eb)) q1) q2
    subst ab
    obtain ⟨φ', rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨ψ', rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [sup_cons, sup_cons a ψ'] at e
    rw [ih φ' ψ' (by simpa using h) (fun c m => s c (Multiset.mem_cons_of_mem m))
      (fun c m => s' c (Multiset.mem_cons_of_mem m)) (add_left_cancel e)]
end TotallyRealFunctoriality
