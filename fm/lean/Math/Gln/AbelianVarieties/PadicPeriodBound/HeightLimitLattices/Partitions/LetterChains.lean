import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.FourierOperatorStatements

open Fintype
open scoped NNReal
noncomputable section
namespace HeightLimitLattices.Ending
open AbcFoundations HCone

variable {A : Arith} {Ω Lo Ha Hb Hg Cs : Type} {I : ℕ}

def K3 (lo : Ω → Lo) (a : Ω → Fin I → Ha) (b : Ω → Fin I → Hb) (g : Ω → Fin I → Hg) (p q r : ℕ) : Setoid Ω where
  r ω ω' := lo ω = lo ω' ∧ (∀ j : Fin I, j.1 < p → a ω j = a ω' j) ∧ (∀ j : Fin I, j.1 < q → b ω j = b ω' j) ∧
    ∀ j : Fin I, j.1 < r → g ω j = g ω' j
  iseqv := ⟨fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun h => ⟨h.1.symm, fun j l => (h.2.1 j l).symm, fun j l => (h.2.2.1 j l).symm, fun j l => (h.2.2.2 j l).symm⟩,
    fun h k => ⟨h.1.trans k.1, fun j l => (h.2.1 j l).trans (k.2.1 j l),
      fun j l => (h.2.2.1 j l).trans (k.2.2.1 j l), fun j l => (h.2.2.2 j l).trans (k.2.2.2 j l)⟩⟩

theorem boxSum_congr {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {x y : ℕ → X} :
    ∀ n, (∀ b < n, x b = y b) → boxSum x n = boxSum y n
  | 0, _ => rfl
  | n + 1, h => by
    rw [boxSum, boxSum, boxSum_congr n fun b l => h b (l.trans n.lt_succ_self), h n n.lt_succ_self]

theorem unif_bij {Γ Γ' : Type} [Fintype Ω] {f : Ω → Γ} (h : Unif f) {e : Γ → Γ'} (he : Function.Bijective e) :
    Unif fun ω => e (f ω) := by
  intro a b
  obtain ⟨a, rfl⟩ := he.2 a
  obtain ⟨b, rfl⟩ := he.2 b
  have := h a b
  convert this <;> exact he.1.eq_iff

theorem unif_fst {Γ Γ' : Type} [Fintype Ω] [Fintype Γ'] {f : Ω → Γ} {g : Ω → Γ'} (h : Unif fun ω => (f ω, g ω)) :
    Unif f := by
  classical
  have key : ∀ a, (Finset.univ.filter fun ω => f ω = a).card =
      ∑ c, (Finset.univ.filter fun ω => (f ω, g ω) = (a, c)).card := fun a => by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    simp [Finset.filter_filter]
  intro a b
  have e : (Finset.univ.filter fun ω => f ω = a).card = (Finset.univ.filter fun ω => f ω = b).card := by
    rw [key, key]
    refine Finset.sum_congr rfl fun c _ => ?_
    convert h (a, c) (b, c)
  convert e

abbrev LetterChainIndex (I : ℕ) := (Unit ⊕ Unit) ⊕ (Fin I ⊕ Fin I ⊕ Fin I)
def Gam (Lo Ha Hb Hg Cs : Type) : LetterChainIndex I → Type
  | .inl (.inl _) => Lo
  | .inl (.inr _) => Cs
  | .inr (.inl _) => Ha
  | .inr (.inr (.inl _)) => Hb
  | .inr (.inr (.inr _)) => Hg
def pack (t : Lo × (Fin I → Ha) × (Fin I → Hb) × (Fin I → Hg) × Cs) : ∀ i : LetterChainIndex I, Gam Lo Ha Hb Hg Cs i
  | .inl (.inl _) => t.1
  | .inl (.inr _) => t.2.2.2.2
  | .inr (.inl j) => t.2.1 j
  | .inr (.inr (.inl j)) => t.2.2.1 j
  | .inr (.inr (.inr j)) => t.2.2.2.1 j
theorem pack_bij : Function.Bijective (pack (I := I) (Lo := Lo) (Ha := Ha) (Hb := Hb) (Hg := Hg) (Cs := Cs)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun f => (f (.inl (.inl ())), fun j => f (.inr (.inl j)),
    fun j => f (.inr (.inr (.inl j))), fun j => f (.inr (.inr (.inr j))), f (.inl (.inr ()))), fun _ => rfl, fun f => ?_⟩
  funext i
  rcases i with (_ | _) | _ | _ | _ <;> rfl
instance [Fintype Lo] [Fintype Ha] [Fintype Hb] [Fintype Hg] [Fintype Cs] :
    ∀ i : LetterChainIndex I, Fintype (Gam Lo Ha Hb Hg Cs i)
  | .inl (.inl _) => ‹Fintype Lo›
  | .inl (.inr _) => ‹Fintype Cs›
  | .inr (.inl _) => ‹Fintype Ha›
  | .inr (.inr (.inl _)) => ‹Fintype Hb›
  | .inr (.inr (.inr _)) => ‹Fintype Hg›
def sel (l c : Prop) (p q r : ℕ) : Set (LetterChainIndex I) := {i | match i with
  | .inl (.inl _) => l
  | .inl (.inr _) => c
  | .inr (.inl j) => j.1 < p
  | .inr (.inr (.inl j)) => j.1 < q
  | .inr (.inr (.inr j)) => j.1 < r}

theorem ker_selection_iff (t : Ω → Lo × (Fin I → Ha) × (Fin I → Hb) × (Fin I → Hg) × Cs) (l c : Prop) (p q r : ℕ) (ω ω') :
    (Setoid.ker fun ω (i : (sel l c p q r : Set (LetterChainIndex I))) => pack (t ω) i) ω ω' ↔
      ((l → (t ω).1 = (t ω').1) ∧ (c → (t ω).2.2.2.2 = (t ω').2.2.2.2)) ∧
      (∀ j : Fin I, j.1 < p → (t ω).2.1 j = (t ω').2.1 j) ∧ (∀ j : Fin I, j.1 < q → (t ω).2.2.1 j = (t ω').2.2.1 j) ∧
      ∀ j : Fin I, j.1 < r → (t ω).2.2.2.1 j = (t ω').2.2.2.1 j := by
  rw [Setoid.ker_def, funext_iff, Subtype.forall, Sum.forall, Sum.forall, Sum.forall, Sum.forall,
    Unique.forall_iff (α := Unit), Unique.forall_iff (α := Unit)]
  rfl

theorem count (j : Fin I) : (∑ b ∈ Finset.range I, if j.1 < b + 1 then (1 : ℝ≥0) else 0) =
    1 + ∑ b ∈ Finset.range I, if j.1 < b then (1 : ℝ≥0) else 0 := by
  have : (1 : ℝ≥0) = ∑ b ∈ Finset.range I, if j.1 = b then (1 : ℝ≥0) else 0 := by simp
  conv_rhs => rw [this]
  rw [← this]
  nth_rewrite 2 [this]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> first | omega | simp

theorem weighted_sum_sq_sub_eq (l : LetterChainIndex I → ℝ) (v v' : LetterChainIndex I → ℝ≥0) (x y : ℝ) (hx : ∀ j, l (.inr (.inl j)) = x)
    (hy : ∀ j, l (.inr (.inr (.inl j))) = y) (h₁ : ∀ j, v (.inl (.inl j)) = v' (.inl (.inl j)))
    (h₂ : ∀ j, v (.inl (.inr j)) = v' (.inl (.inr j))) (h₃ : ∀ j, v (.inr (.inl j)) = 1 + v' (.inr (.inl j)))
    (h₄ : ∀ j, v' (.inr (.inr (.inl j))) = 1 + v (.inr (.inr (.inl j))))
    (h₅ : ∀ j, v (.inr (.inr (.inr j))) = v' (.inr (.inr (.inr j)))) :
    ∑ i, l i * ((v i : ℝ) - v' i) ^ 2 = I * (x + y) := by
  simp [Fintype.sum_sum_type, hx, hy, h₁, h₂, h₃, h₄, h₅, mul_add]

theorem flat5 [Fintype Ω] [Fintype Lo] [Fintype Ha] [Fintype Hb] [Fintype Hg] [Fintype Cs] (Ps : PartitionPartySystem A Ω)
    (lo : Ω → Lo) (a : Ω → Fin I → Ha) (b : Ω → Fin I → Hb) (g : Ω → Fin I → Hg) (c : Ω → Cs)
    (h : Unif fun ω => (lo ω, a ω, b ω, g ω, c ω)) :
    Ps.F (Setoid.ker fun ω => (a ω, c ω)) ⊞₂ boxSum (fun n => Ps.F (K3 lo a b g n n n)) I =
      Ps.F (Setoid.ker c) ⊞₂ boxSum (fun n => Ps.F (K3 lo a b g (n + 1) n n)) I ∧
    dist (Ps.F (Setoid.ker c) ⊞₂ boxSum (fun n => Ps.F (K3 lo a b g (n + 1) n (n + 1))) I)
      (Ps.F (Setoid.ker c) ⊞₂ boxSum (fun n => Ps.F (K3 lo a b g n (n + 1) (n + 1))) I) ^ 2 =
      I * (Real.log (card Ha) + Real.log (card Hb)) := by
  classical
  obtain ⟨Ψ, add, smul, dst, ind⟩ := Ps.flat (ι := LetterChainIndex I) (Γ := Gam Lo Ha Hb Hg Cs)
    (fun i ω => pack (lo ω, a ω, b ω, g ω, c ω) i) (unif_bij h pack_bij)
  have h0 : Ψ 0 = 0 := by simpa using smul 0 0
  have hs : ∀ (v : ℕ → LetterChainIndex I → ℝ≥0) n, boxSum (fun b => Ψ (v b)) n = Ψ (∑ b ∈ Finset.range n, v b) := by
    intro v n
    induction n with
    | zero => simp [boxSum, h0]
    | succ n ih => rw [boxSum, ih, Finset.sum_range_succ, add]
  have hK : ∀ p q r, Ps.F (K3 lo a b g p q r) = Ψ ((sel True False p q r).indicator 1) := fun p q r => by
    rw [ind]; congr 1; ext ω ω'
    rw [ker_selection_iff fun ω => (lo ω, a ω, b ω, g ω, c ω)]
    simp only [true_imp_iff, false_imp_iff, and_true]
    rfl
  have hc : Ps.F (Setoid.ker c) = Ψ ((sel False True 0 0 0).indicator 1) := by
    rw [ind]; congr 1; ext ω ω'
    rw [ker_selection_iff fun ω => (lo ω, a ω, b ω, g ω, c ω)]
    simp [Setoid.ker_def]
  have ha : Ps.F (Setoid.ker fun ω => (a ω, c ω)) = Ψ ((sel False True I 0 0).indicator 1) := by
    rw [ind]; congr 1; ext ω ω'
    rw [ker_selection_iff fun ω => (lo ω, a ω, b ω, g ω, c ω)]
    simp [Setoid.ker_def, funext_iff, and_comm]
  simp only [hK, hc, ha, hs, ← add, dst]
  constructor
  · congr 1
    funext i
    rcases i with (_ | _) | j | j | j <;>
      simp only [Pi.add_apply, Finset.sum_apply, Set.indicator_apply, sel, Set.mem_setOf_eq, Pi.one_apply]
    have := count j
    simp only [j.2, if_true, Nat.not_lt_zero, if_false, zero_add]
    convert this.symm
  · refine weighted_sum_sq_sub_eq _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ <;> intro j <;>
      simp only [Pi.add_apply, Finset.sum_apply, Set.indicator_apply, sel, Set.mem_setOf_eq, Pi.one_apply]
    all_goals
      have := count j
      simp only [Nat.not_lt_zero, if_false, zero_add]
      convert this

end HeightLimitLattices.Ending
