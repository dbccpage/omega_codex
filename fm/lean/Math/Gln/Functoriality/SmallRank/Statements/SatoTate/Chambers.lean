import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
section
variable {n : ℕ}
def Gap (C : ℤ) (β : W n) : Prop := ∀ i j, i ≠ j → C ≤ |β i - β j|
def eI (I : Finset (Fin n)) : IntLaurentPolynomialRing n := ∑ i ∈ I, laurentMonomial₃ (er i)
def IsSupportedWeightOfDegree (I : Finset (Fin n)) (d : ℤ) (β : W n) : Prop := (∀ i ∉ I, β i = 0) ∧ ∑ i, β i = d
def Orth (A : W n → W n → ℂ) : Prop := ∀ η > (0 : ℝ), ∀ a a' : W n, ∃ C, ∀ β, Gap C β →
  ‖A (β + a) (β + a') - (if a = a' then 1 else 0)‖ ≤ η
def Half (P : (Fin n → ℝ) → Prop) (Y : Set (W n)) : Prop := ∀ (U : Ultrafilter ℕ) (γ : ℕ → W n) (l : Fin n → ℝ), P l →
  (∀ C, ∀ᶠ t in U, Gap C (γ t)) → (∀ β : W n, 0 < ∑ i, l i * β i → ∀ᶠ t in U, γ t + β ∈ Y) → ∀ᶠ t in U, γ t ∈ Y
def InChamberAtDepth (s : Perm (Fin n)) (C : ℤ) (β : W n) : Prop := ∀ i j, i < j → C ≤ β (s i) - β (s j)
def Cube (Y : Set (W n)) (C : ℤ) (β : W n) : Prop := ∀ w : W n, (∀ i, |w i| ≤ C) → β + w ∈ Y
def Fill (Y : Set (W n)) : Prop := ∃ C : ℤ, ∀ s β₀, InChamberAtDepth s C β₀ → Cube Y C β₀ → ∀ β, InChamberAtDepth s C β → β ∈ Y
end
structure Cx (n : ℕ) (B : Type) where
  Y : Set (W n)
  r : W n → B
  P : B → B →₀ ℤ
  c : B → W n → ℂ
  A : W n → W n → ℂ
  h : IntLaurentPolynomialRing n
  Pp : ∀ a a', 0 ≤ P a a'
  e3 : ∀ β ∈ Y, ∀ ρ, c ρ β = if ρ = r β then 1 else 0
  adj : ∀ β ∈ Y, ∀ ρ, (P (r β) ρ : ℂ) = ∑ i, c ρ (β - er i)
  cA : ∀ β ∈ Y, ∀ β', c (r β) β' = A β β'
  sumCoeffEqShiftSum : ∀ β ∈ Y, ∀ β', ((P (r β)).sum fun ρ m => (m : ℂ) * c ρ β') = ∑ i, A (β - er i) β'
  orth : Orth A
  cl : ∀ η > (0 : ℝ), ∀ F : Finset (W n), ∃ C, ∀ γ, Gap C γ → ∀ ρ, ∑ a ∈ F, ‖c ρ (γ + a)‖ ^ 2 ≤ 1 + η
  f1 : ∃ η > (0 : ℝ), ∃ C, ∀ β ρ, Gap C β → ‖c ρ β - 1‖ ≤ η → β ∈ Y
  int : ∀ ρ β, ∃ z : ℤ, (h.coeff.sum fun w a => (a : ℂ) * c ρ (β - w)) = z
  h0 : h ≠ 0
  l2 : ∃ m : ℕ, MemLp (fun t => ev t (Del n ^ m) / ev t h) 2 (dz n)
def Lim {n : ℕ} (h : IntLaurentPolynomialRing n) (I : Finset (Fin n)) (v : W n → ℂ) : Prop :=
  (∀ F : Finset (W n), ∑ a ∈ F, ‖v a‖ ^ 2 ≤ 1) ∧ (∀ β, ∃ z : ℤ, (h.coeff.sum fun w a => (a : ℂ) * v (β - w)) = z) ∧
  ∃ (N : W n → ℕ) (r : Fin n), r ∈ I ∧ N (er r) ≠ 0 ∧ (∀ β, IsSupportedWeightOfDegree I 1 β → ∑ i ∈ I, v (β - er i) = N β) ∧
    ∀ β β', IsSupportedWeightOfDegree I 1 β → IsSupportedWeightOfDegree I 1 β' → β ≠ β' → N β * N β' ≤ 1 ∧
      (N β * N β' ≠ 0 → ∃ i ∈ I, ∃ j ∈ I, β - er i = β' - er j)
def LA : Prop := ∀ (n : ℕ) (B : Type) (X : Cx n B), ¬ Half (fun l => ∃ i, 0 < l i) X.Y →
  ∃ I v, Lim X.h I v ∧ ∀ a, v a ≠ 1
def L2 : Prop := ∀ (n m : ℕ) (I : Finset (Fin n)), 2 ≤ I.card →
  ¬ MemLp (fun t => ev t (Del n ^ m) / ev t (eI I)) 2 (dz n)
def L2' : Prop := L2 → ∀ (n : ℕ) (I I' : Finset (Fin n)), 2 ≤ I.card → ¬ MemLp (fun t => 1 / ev t (eI I)) 2 (dz n) ∧
  (I'.Nonempty → I' ⊂ I → ¬ MemLp (fun t => ev t (eI I') / ev t (eI I)) 2 (dz n))
def VariableSumPrime : Prop := ∀ (n : ℕ) (I : Finset (Fin n)), 3 ≤ I.card → Prime (eI I) ∧ ¬ eI I ∣ bar (eI I)
def RootGraphCliques : Prop := ∀ (n : ℕ) (I : Finset (Fin n)) (S : Set (W n)), S.Nonempty →
  (∀ β ∈ S, ∀ β' ∈ S, β ≠ β' → ∃ i ∈ I, ∃ j ∈ I, β - er i = β' - er j) → (∃ β, S = {β}) ∨
  ∃ (a : W n) (I' : Finset (Fin n)), I' ⊆ I ∧ 2 ≤ I'.card ∧
    (S = (fun i => a + er i) '' I' ∨ S = (fun i => a - er i) '' I')
def LimitObjectIsMonomial : Prop := L2 → L2' → VariableSumPrime → RootGraphCliques → ∀ (n m : ℕ) (h : IntLaurentPolynomialRing n) (I : Finset (Fin n)) (v : W n → ℂ), h ≠ 0 →
  MemLp (fun t => ev t (Del n ^ m) / ev t h) 2 (dz n) → Lim h I v → ∃ a, v a = 1
def FillOfHalf : Prop := ∀ (n : ℕ) (Y : Set (W n)), Half (· ≠ 0) Y → Fill Y
def WallCrossingStatement : Prop := ∀ (n : ℕ) (A : Set (W n)) (Y : ℤˣ → Set (W n)) (C₁ : ℤ), 2 ≤ n → (∀ e, Y e ⊆ A) →
  (∀ β a, β + er a ∈ A → (∀ r, r ≠ a → β + er a - er r ∈ A) → β ∈ A) → (∀ β ∈ A, Gap C₁ β → ∃ e, β ∈ Y e) →
  (∀ β r e e', Gap C₁ β → β ∈ Y e → β - er r ∈ Y e' → e = e') → (∀ e, Fill (Y e)) →
  (∀ C, ∃ β, InChamberAtDepth 1 C β ∧ Cube (Y 1) C β) → ∃ C, ∀ β, Gap C β → ∃ e, β ∈ Y e
section
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)
def Gal.co (f : IntLaurentPolynomialRing n) (β : W n) : ℂ := fc (fun t => ev t f * g.u t) β
def Gal.J (s : Perm (Fin n)) (γ : W n) : ℂ := fc (fun t => ev t (act s g.h) / ev t g.h) γ
def Gal.Y (e : ℤˣ) : Set (W n) := {β | ∃ ρ, g.k (D.b ρ) = (e : ℤ) • g.Φ β}
def Gal.CoefficientLinearity : Prop := (∀ f f' β, g.co (f + f') β = g.co f β + g.co f' β) ∧ (∀ (z : ℤ) f β, g.co (z • f) β = z * g.co f β) ∧
  (∀ p f β, g.co (p * f) β = p.coeff.sum fun w a => (a : ℂ) * g.co f (β - w)) ∧
  (∀ f β, (g.h.coeff.sum fun w a => (a : ℂ) * g.co f (β - w)) = ((Del n ^ g.m * f).coeff β : ℂ)) ∧
  (∀ β, e1 n * g.Φ β = ∑ r, g.Φ (β + er r)) ∧ (∀ β, bar (e1 n) * g.Φ β = ∑ r, g.Φ (β - er r)) ∧
  ∀ s ∈ g.G, ∀ β, act s (g.Φ β) = g.Φ β
def Gal.CoefficientOrbitExpansion : Prop := (∀ β β', g.co (g.Φ β) β' = ∑ s : g.G, g.J s (β' - pw s β)) ∧
  (∀ s ∈ g.G, Tendsto (g.J s) cofinite (𝓝 0)) ∧ (∀ γ, g.J 1 γ = if γ = 0 then 1 else 0) ∧
  (∀ s ∈ g.G, (∀ γ, ∃ z : ℤ, g.J s γ = z) → ∃ γ, act s g.h = laurentMonomial₃ γ * g.h ∨ act s g.h = -(laurentMonomial₃ γ * g.h)) ∧
  Orth fun β β' => g.co (g.Φ β) β'
def Gal.CoefficientNormBounds : Prop := (∀ η > (0 : ℝ), ∀ F : Finset (W n), ∃ C, ∀ γ, Gap C γ → ∀ ρ,
    ∑ a ∈ F, ‖g.co (g.k (D.b ρ)) (γ + a)‖ ^ 2 ≤ 1 + η) ∧
  ∃ η > (0 : ℝ), ∃ C, ∀ β ρ (e : ℤˣ), Gap C β → ‖((e : ℤ) : ℂ) * g.co (g.k (D.b ρ)) β - 1‖ ≤ η →
    g.k (D.b ρ) = (e : ℤ) • g.Φ β
end
def Dat.ScalarProductProperties {R B : Type} [CommRing R] (D : Dat R B) : Prop := (∀ x y, D.ip x y = (D.b.repr x).sum fun a c => c * D.b.repr y a) ∧
  (∀ x, D.θ (D.θ x) = x) ∧ (∀ x y z, D.ip (x * y) z = D.ip x (D.θ y * z)) ∧ (∀ c, 0 ≤ D.b.repr (D.θ D.π) c) ∧
  (∀ x a, D.ip x (D.b a) = D.b.repr x a) ∧ (∀ x y, D.ip x y = D.ip y x) ∧
  (∀ x, D.ip x x = 1 → ∃ a, x = D.b a ∨ x = -D.b a) ∧
  ∀ x y : R, (∀ c, 0 ≤ D.b.repr x c) → (∀ c, 0 ≤ D.b.repr y c) → ∀ c, 0 ≤ D.b.repr (x * y) c
def FIu : Prop := ∀ (R B : Type) [CommRing R] (D : Dat R B), D.ScalarProductProperties
def CoefficientLinearityAndExpansion : Prop := ForAllBasedRingData fun n _ _ _ D => ∀ g : Gal D n, g.E → g.CoefficientLinearity ∧ g.CoefficientOrbitExpansion
def CoefficientNormBoundsReduction : Prop := ForAllBasedRingData fun n _ _ _ D => ∀ g : Gal D n, D.ScalarProductProperties → g.E → g.CoefficientLinearity → g.CoefficientOrbitExpansion → g.CoefficientNormBounds
def ChamberSettingsExist : Prop := ForAllBasedRingData fun n _ B _ D => ∀ g : Gal D n, D.ScalarProductProperties → g.E → g.CoefficientLinearity → g.CoefficientOrbitExpansion → g.CoefficientNormBounds → ∀ e ε : ℤˣ,
  ∃ X : Cx n B, X.Y = {β | (ε : ℤ) • β ∈ g.Y e}
def WallCrossingConclusion : Prop := WallCrossingStatement → ForAllBasedRingData fun n _ _ _ D => ∀ g : Gal D n, D.ScalarProductProperties → g.E → g.CoefficientLinearity → g.CoefficientOrbitExpansion → (∀ e, Fill (g.Y e)) → g.U
end SchurFunctorLifts
end
end
section
open Filter
namespace SchurFunctorLifts
namespace GapHalfLemmas
theorem gap_neg {n : ℕ} {C : ℤ} {β : W n} (h : Gap C β) : Gap C (-β) := by
  intro i j hij
  have := h i j hij
  simp only [Pi.neg_apply]
  rw [show -β i - -β j = -(β i - β j) by ring, abs_neg]; exact this
theorem half_comb {n : ℕ} (Y : Set (W n)) (h1 : Half (fun l => ∃ i, 0 < l i) Y)
    (h2 : Half (fun l => ∃ i, 0 < l i) {β | -β ∈ Y}) : Half (· ≠ 0) Y := by
  intro U γ l hl hg hβ
  by_cases hp : ∃ i, 0 < l i
  · exact h1 U γ l hp hg hβ
  · push Not at hp
    have hn : ∃ i, 0 < (-l) i := by
      by_contra hc
      push Not at hc
      exact hl (funext fun i => le_antisymm (hp i) (by simpa using hc i))
    have := h2 U (fun t => -γ t) (-l) hn (fun C => (hg C).mono fun t ht => gap_neg ht) (fun β hb => by
      have hb' : 0 < ∑ i, l i * ((-β) i : ℤ) := by
        simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib] at hb ⊢
        simpa [Pi.neg_apply, neg_mul] using hb
      filter_upwards [hβ (-β) hb'] with t ht
      show -(-γ t + β) ∈ Y
      rw [show -(-γ t + β) = γ t + -β by abel]; exact ht)
    filter_upwards [this] with t ht
    simpa using ht
end GapHalfLemmas
end SchurFunctorLifts
end
section
open Filter
namespace SchurFunctorLifts
namespace GapHalfLemmas
theorem galoisDataChamberImplication_of_parts (l2 : L2) (l2' : L2') (pr : VariableSumPrime) (cq : RootGraphCliques) (la : LA) (sb : LimitObjectIsMonomial) (geo : FillOfHalf) (fi : FIu) (fa : CoefficientLinearityAndExpansion) (fc : CoefficientNormBoundsReduction)
    (cxe : ChamberSettingsExist) (cr : WallCrossingStatement) (en : WallCrossingConclusion) : GaloisDataChamberImplication := by
  intro n R B _ D hn g hE
  have hfi := fi R B D
  obtain ⟨hfa, hfj⟩ := fa n R B D hn g hE
  have hfc := fc n R B D hn g hfi hE hfa hfj
  have half : ∀ (X : Cx n B), Half (fun l => ∃ i, 0 < l i) X.Y := fun X => by
    by_contra h
    obtain ⟨I, v, hL, hv⟩ := la n B X h
    obtain ⟨m, hm⟩ := X.l2
    obtain ⟨a, ha⟩ := sb l2 l2' pr cq n m X.h I v X.h0 hm hL
    exact hv a ha
  refine en cr n R B D hn g hfi hE hfa hfj fun e => geo n _ ?_
  obtain ⟨X1, h1⟩ := cxe n R B D hn g hfi hE hfa hfj hfc e 1
  obtain ⟨X2, h2⟩ := cxe n R B D hn g hfi hE hfa hfj hfc e (-1)
  apply half_comb
  · have := half X1; rw [h1] at this; simpa using this
  · have := half X2; rw [h2] at this; simpa using this
end GapHalfLemmas
end SchurFunctorLifts
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace VariableSumPrimeLemmas
variable {n : ℕ}

theorem basisWeight_apply (a x : Fin n) : er a x = if x = a then 1 else 0 := by
  simp [er, Pi.single_apply]

theorem key {a b c d p q : Fin n} (hab : a ≠ b) (hcd : c ≠ d) (hpq : p ≠ q)
    (h : er a - er b + er c - er d = er p - er q) :
    (b = c ∧ a = p ∧ d = q) ∨ (a = d ∧ c = p ∧ b = q) := by
  have E := fun x => congrFun h x
  simp only [Pi.add_apply, Pi.sub_apply, basisWeight_apply] at E
  by_cases hcb : c = b
  · subst hcb
    by_cases had : a = d
    · subst had; exfalso; have e := E p; clear E h; split_ifs at e <;> subst_vars <;> omega
    have e1 := E a; have e2 := E d; clear E h
    left
    refine ⟨rfl, ?_, ?_⟩
    · by_contra hap; split_ifs at e1 <;> subst_vars <;> omega
    · by_contra hdq; split_ifs at e2 <;> subst_vars <;> omega
  by_cases had : a = d
  · subst had
    have e1 := E c; have e2 := E b; clear E h
    right
    refine ⟨rfl, ?_, ?_⟩
    · by_contra hcp; split_ifs at e1 <;> subst_vars <;> omega
    · by_contra hbq; split_ifs at e2 <;> subst_vars <;> omega
  exfalso
  have e1 := E a; have e2 := E c; clear E h
  split_ifs at e1 e2 <;> subst_vars <;> omega

theorem ne_of_sub_unitVector_eq {β β' : W n} {x y : Fin n} (h : β - er x = β' - er y) (hne : β ≠ β') : x ≠ y := by
  rintro rfl; exact hne (by linear_combination h)

theorem tri {I : Finset (Fin n)} {S : Set (W n)}
    (hS : ∀ β ∈ S, ∀ β' ∈ S, β ≠ β' → ∃ i ∈ I, ∃ j ∈ I, β - er i = β' - er j)
    {β₀ β₁ : W n} {i j : Fin n} (h0 : β₀ ∈ S) (h1 : β₁ ∈ S) (hij : i ≠ j)
    (hji : β₁ - er j = β₀ - er i) : ∀ β ∈ S, β = β₀ ∨ β = β₁ ∨
      (∃ q ∈ I, q ≠ i ∧ q ≠ j ∧ β = β₀ + er j - er q) ∨ (∃ c ∈ I, c ≠ i ∧ c ≠ j ∧ β = β₀ + er c - er i) := by
  intro β hβ
  by_cases b0 : β = β₀; · exact Or.inl b0
  by_cases b1 : β = β₁; · exact Or.inr (Or.inl b1)
  right; right
  obtain ⟨c, hc, d, hd, hcd⟩ := hS β hβ β₀ h0 b0
  obtain ⟨p, hp, q, hq, hpq⟩ := hS β hβ β₁ h1 b1
  have c_ne_d := ne_of_sub_unitVector_eq hcd b0
  have p_ne_q := ne_of_sub_unitVector_eq hpq b1
  rcases key hij.symm p_ne_q c_ne_d (by linear_combination hcd - hpq - hji) with
    ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · left
    refine ⟨q, hq, ?_, ?_, ?_⟩ <;> subst h1' h2' h3' <;>
      first | exact p_ne_q | exact p_ne_q.symm | exact c_ne_d | exact c_ne_d.symm | linear_combination hcd
  · right
    refine ⟨c, hc, ?_, ?_, ?_⟩ <;> subst h1' h2' h3' <;>
      first | exact p_ne_q | exact p_ne_q.symm | exact c_ne_d | exact c_ne_d.symm | linear_combination hcd

theorem mix {I : Finset (Fin n)} {S : Set (W n)}
    (hS : ∀ β ∈ S, ∀ β' ∈ S, β ≠ β' → ∃ i ∈ I, ∃ j ∈ I, β - er i = β' - er j)
    {β₀ : W n} {i j q c : Fin n} (hqi : q ≠ i) (hqj : q ≠ j) (hci : c ≠ i) (hcj : c ≠ j)
    (hA : β₀ + er j - er q ∈ S) (hB : β₀ + er c - er i ∈ S) : False := by
  have hne : β₀ + er j - er q ≠ β₀ + er c - er i := by
    intro h
    have e := congrFun h j
    simp only [Pi.add_apply, Pi.sub_apply, basisWeight_apply] at e
    clear h hA hB hS
    split_ifs at e <;> subst_vars <;> omega
  obtain ⟨x, -, y, -, hxy⟩ := hS _ hA _ hB hne
  rcases key hqj.symm hci.symm (ne_of_sub_unitVector_eq hxy hne) (by linear_combination hxy) with h | h
  · exact hqi h.1
  · exact hcj h.1.symm

theorem root_graph_cliques : RootGraphCliques := by
  intro n I S ⟨β₀, h0⟩ hS
  by_cases hall : ∀ β ∈ S, β = β₀
  · left; exact ⟨β₀, Set.eq_singleton_iff_unique_mem.2 ⟨h0, hall⟩⟩
  push Not at hall
  obtain ⟨β₁, h1, h10⟩ := hall
  obtain ⟨j, hj, i, hi, hji⟩ := hS β₁ h1 β₀ h0 h10
  have hij : i ≠ j := (ne_of_sub_unitVector_eq hji h10).symm
  have eq1 : β₁ = β₀ + er j - er i := by linear_combination hji
  have T := tri hS h0 h1 hij hji
  by_cases hA : ∀ β ∈ S, ∃ k ∈ I, β = (β₀ + er j) - er k
  · right
    refine ⟨β₀ + er j, I.filter (fun k => β₀ + er j - er k ∈ S), Finset.filter_subset _ _, ?_, Or.inr ?_⟩
    · have hsub : ({i, j} : Finset (Fin n)) ⊆ I.filter (fun k => β₀ + er j - er k ∈ S) := by
        intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact Finset.mem_filter.2 ⟨hi, eq1 ▸ h1⟩
        · rw [Finset.mem_singleton.1 hk]
          exact Finset.mem_filter.2 ⟨hj, by simpa using h0⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hij] at this
    · ext β; constructor
      · intro hβ; obtain ⟨k, hk, rfl⟩ := hA β hβ
        exact ⟨k, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hk, hβ⟩), rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
  · push Not at hA
    obtain ⟨β', hβ', hβ'A⟩ := hA
    rcases T β' hβ' with rfl | rfl | ⟨q, hq, -, -, rfl⟩ | ⟨c', -, hc'i, hc'j, rfl⟩
    · exact absurd (by simp) (hβ'A j hj)
    · exact absurd eq1 (hβ'A i hi)
    · exact absurd rfl (hβ'A q hq)
    right
    refine ⟨β₀ - er i, I.filter (fun k => β₀ - er i + er k ∈ S), Finset.filter_subset _ _, ?_, Or.inl ?_⟩
    · have hsub : ({i, j} : Finset (Fin n)) ⊆ I.filter (fun k => β₀ - er i + er k ∈ S) := by
        intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact Finset.mem_filter.2 ⟨hi, by simpa using h0⟩
        · rw [Finset.mem_singleton.1 hk]
          refine Finset.mem_filter.2 ⟨hj, ?_⟩
          rw [show β₀ - er i + er j = β₁ by rw [eq1]; abel]; exact h1
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hij] at this
    · ext β; constructor
      · intro hβ
        have fin : ∀ k ∈ I, β = β₀ - er i + er k →
            β ∈ (fun k => β₀ - er i + er k) '' ↑(I.filter (fun k => β₀ - er i + er k ∈ S)) :=
          fun k hk e => ⟨k, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hk, e ▸ hβ⟩), e.symm⟩
        rcases T β hβ with rfl | rfl | ⟨q, -, hqi, hqj, rfl⟩ | ⟨c, hc, -, -, rfl⟩
        · exact fin i hi (by abel)
        · exact fin j hj (by rw [eq1]; abel)
        · exact (mix hS hqi hqj hc'i hc'j hβ hβ').elim
        · exact fin c hc (by abel)
      · rintro ⟨k, hk, rfl⟩; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2

end VariableSumPrimeLemmas
end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterChamberSetting

theorem evInt {α : Type*} {F : Filter α} [F.NeBot] {f : α → ℤ} {z : ℂ}
    (h : Tendsto (fun t => (f t : ℂ)) F (𝓝 z)) : ∃ k : ℤ, z = k ∧ ∀ᶠ t in F, f t = k := by
  have h1 : ∀ᶠ t in F, dist (f t : ℂ) z < 1 / 2 := h (Metric.ball_mem_nhds z (by norm_num))
  obtain ⟨t0, ht0⟩ := h1.exists
  have h2 : ∀ᶠ t in F, f t = f t0 := by
    filter_upwards [h1] with t ht
    have h4 : dist (f t : ℂ) (f t0 : ℂ) < 1 := by
      calc _ ≤ dist (f t : ℂ) z + dist (f t0 : ℂ) z := dist_triangle_right _ _ _
        _ < 1 := by linarith
    rw [Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast] at h4
    have h3 : |(f t - f t0 : ℤ)| < 1 := by exact_mod_cast h4
    rw [abs_lt] at h3; omega
  have h5 : Tendsto (fun t => (f t : ℂ)) F (𝓝 (f t0 : ℂ)) :=
    tendsto_const_nhds.congr' (h2.mono fun t ht => by simp [ht])
  exact ⟨f t0, tendsto_nhds_unique h h5, h2⟩

theorem tl (U : Ultrafilter ℕ) (f : ℕ → ℂ) (M : ℝ) (h : ∀ᶠ t in (U : Filter ℕ), ‖f t‖ ≤ M) :
    Tendsto f U (𝓝 (lim (Filter.map f U))) := by
  obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds (U.map f)
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact h.mono fun t ht => by simpa using ht)
  exact le_nhds_lim ⟨x, by simpa using hx⟩

theorem gapAdd {n : ℕ} (a : W n) (C : ℤ) (γ : W n) (h : Gap (C + 2 * ∑ k, |a k|) γ) :
    Gap C (γ + a) := by
  intro i j hij
  have hi : |a i| ≤ ∑ k, |a k| :=
    Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
  have hj : |a j| ≤ ∑ k, |a k| :=
    Finset.single_le_sum (f := fun k => |a k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have h1 := h i j hij
  have k := abs_sub_abs_le_abs_sub (γ i - γ j) (a j - a i)
  have k2 : |a j - a i| ≤ |a j| + |a i| := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le (a j), le_abs_self (a j), neg_abs_le (a i), le_abs_self (a i)]
  have e : (γ + a) i - (γ + a) j = γ i - γ j - (a j - a i) := by simp only [Pi.add_apply]; ring
  rw [e]; linarith

theorem mul_le_finsupp_inner {B : Type} (f g : B →₀ ℤ) (hf : ∀ b, 0 ≤ f b) (hg : ∀ b, 0 ≤ g b) (b : B) :
    f b * g b ≤ f.sum fun ρ m => m * g ρ := by
  by_cases hb : b ∈ f.support
  · exact Finset.single_le_sum (f := fun ρ => f ρ * g ρ) (fun i _ => mul_nonneg (hf i) (hg i)) hb
  · rw [Finsupp.notMem_support_iff.1 hb, zero_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (hg i)

theorem sum_le_finsupp_inner_self {B : Type} (f : B →₀ ℤ) (hf : ∀ b, 0 ≤ f b) :
    (f.sum fun _ m => m) ≤ f.sum fun ρ m => m * f ρ := by
  apply Finset.sum_le_sum
  intro i _
  rcases (hf i).eq_or_lt with h | h
  · simp [← h]
  · have : 1 ≤ f i := h
    nlinarith

theorem inner_coeff_eq_sum_sum {n : ℕ} {B : Type} (X : Cx n B) (x y : W n) (hx : x ∈ X.Y) (hy : y ∈ X.Y) :
    (((X.P (X.r x)).sum fun ρ m => m * X.P (X.r y) ρ : ℤ) : ℂ) =
      ∑ j, ∑ i, X.A (x - er i) (y - er j) := by
  rw [Finsupp.sum, Int.cast_sum]
  simp only [Int.cast_mul, X.adj y hy, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← X.sumCoeffEqShiftSum x hx]; rfl

theorem tendsto_orthonormal_of_gap {n : ℕ} {A : W n → W n → ℂ} (ho : Orth A) {F : Filter ℕ} {γ : ℕ → W n}
    (hg : ∀ C, ∀ᶠ t in F, Gap C (γ t)) (a a' : W n) :
    Tendsto (fun t => A (γ t + a) (γ t + a')) F (𝓝 (if a = a' then 1 else 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC⟩ := ho (ε / 2) (by positivity) a a'
  filter_upwards [hg C] with t ht
  rw [Complex.dist_eq]
  exact lt_of_le_of_lt (hC _ ht) (by linarith)

theorem unitVector_inj {n : ℕ} (i j : Fin n) : er i = er j ↔ i = j := by
  constructor
  · intro h
    have := congrFun h i
    simp only [er, Pi.single_apply] at this
    by_contra hc
    simp [hc] at this
  · rintro rfl; rfl

def cnt {n : ℕ} (β β' : W n) : ℕ := ∑ j, ∑ i, if β - er i = β' - er j then 1 else 0

theorem cnt_key {n : ℕ} {β β' : W n} (h : β ≠ β') {i j i0 j0 : Fin n}
    (h0 : β - er i0 = β' - er j0) (h1 : β - er i = β' - er j) : i = i0 ∧ j = j0 := by
  have e : er i - er j = er i0 - er j0 := by
    rw [← sub_eq_sub_iff_sub_eq_sub.1 h0, ← sub_eq_sub_iff_sub_eq_sub.1 h1]
  have hne : i0 ≠ j0 := by
    rintro rfl; exact h (sub_left_inj.1 h0)
  have a1 := congrFun e i0
  have a2 := congrFun e j0
  simp only [Pi.sub_apply, er, Pi.single_apply] at a1 a2
  by_contra hc
  split_ifs at a1 a2 <;> subst_vars <;> simp_all

theorem cnt_le {n : ℕ} {β β' : W n} (h : β ≠ β') : cnt β β' ≤ 1 := by
  by_cases hex : ∃ i j, β - er i = β' - er j
  · obtain ⟨i0, j0, h0⟩ := hex
    have : cnt β β' = ∑ j, ∑ i, if (i = i0 ∧ j = j0) then 1 else 0 := by
      unfold cnt
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : β - er i = β' - er j
      · rw [if_pos hij, if_pos (cnt_key h h0 hij)]
      · rw [if_neg hij, if_neg]; rintro ⟨rfl, rfl⟩; exact hij h0
    rw [this]; simp [ite_and]
  · push Not at hex
    simp [cnt, hex]

theorem cnt_pos {n : ℕ} {I : Finset (Fin n)} {β β' : W n} (hb : IsSupportedWeightOfDegree I 1 β) (hb' : IsSupportedWeightOfDegree I 1 β')
    (h : β ≠ β') (h0 : cnt β β' ≠ 0) : ∃ i ∈ I, ∃ j ∈ I, β - er i = β' - er j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have e : β - er i = β' - er j := by by_contra hc; exact hi (if_neg hc)
  have hij : i ≠ j := by rintro rfl; exact h (sub_left_inj.1 e)
  refine ⟨i, ?_, j, ?_, e⟩
  · by_contra hc
    have := congrFun e i
    simp only [Pi.sub_apply, er, Pi.single_apply, hb.1 i hc, hb'.1 i hc] at this
    simp [hij] at this
  · by_contra hc
    have := congrFun e j
    simp only [Pi.sub_apply, er, Pi.single_apply, hb.1 j hc, hb'.1 j hc] at this
    simp [Ne.symm hij] at this

theorem LI_one_unitVector_of_mem {n : ℕ} {I : Finset (Fin n)} {r : Fin n} (h : r ∈ I) : IsSupportedWeightOfDegree I 1 (er r) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have : i ≠ r := fun e => hi (e ▸ h)
    simp [er, this]
  · simp [er]

end UltrafilterChamberSetting
end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterChamberSetting

structure BoundaryUltrafilterData (n : ℕ) (B : Type) where
  X : Cx n B
  U : Ultrafilter ℕ
  γ : ℕ → W n
  l : Fin n → ℝ
  hl : ∃ i, 0 < l i
  hg : ∀ C, ∀ᶠ t in (U : Filter ℕ), Gap C (γ t)
  hY : ∀ β : W n, 0 < ∑ i, l i * β i → ∀ᶠ t in (U : Filter ℕ), γ t + β ∈ X.Y
  hn : ∀ᶠ t in (U : Filter ℕ), γ t ∉ X.Y

variable {n : ℕ} {B : Type} (S : BoundaryUltrafilterData n B)

theorem BoundaryUltrafilterData.ne (S : BoundaryUltrafilterData n B) : (Finset.univ : Finset (Fin n)).Nonempty := ⟨S.hl.choose, Finset.mem_univ _⟩
def BoundaryUltrafilterData.lam : ℝ := Finset.univ.sup' S.ne S.l
def BoundaryUltrafilterData.I : Finset (Fin n) := Finset.univ.filter fun i => S.l i = S.lam
def BoundaryUltrafilterData.r : Fin n := (Finset.exists_mem_eq_sup' S.ne S.l).choose
def BoundaryUltrafilterData.Good (a : W n) : Prop := ∀ᶠ t in (S.U : Filter ℕ), S.γ t + a ∈ S.X.Y
def BoundaryUltrafilterData.P (β : W n) (t : ℕ) : B →₀ ℤ := S.X.P (S.X.r (S.γ t + β))
def BoundaryUltrafilterData.IsAdmissibleBasisChoice (t : ℕ) (ρ : B) : Prop :=
  1 ≤ S.P (er S.r) t ρ ∧ ∀ i, S.Good (er S.r - er i) → ρ ≠ S.X.r (S.γ t + (er S.r - er i))
def BoundaryUltrafilterData.ρ (t : ℕ) : B := @Classical.epsilon B ⟨S.X.r 0⟩ (S.IsAdmissibleBasisChoice t)
def BoundaryUltrafilterData.v (a : W n) : ℂ := lim (Filter.map (fun t => S.X.c (S.ρ t) (S.γ t + a)) S.U)

theorem BoundaryUltrafilterData.le_lam (i : Fin n) : S.l i ≤ S.lam := Finset.le_sup' S.l (Finset.mem_univ i)
theorem BoundaryUltrafilterData.lam_pos : 0 < S.lam := lt_of_lt_of_le S.hl.choose_spec (S.le_lam _)
theorem BoundaryUltrafilterData.r_mem : S.r ∈ S.I := by
  simp only [BoundaryUltrafilterData.I, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ((Finset.exists_mem_eq_sup' S.ne S.l).choose_spec.2).symm
theorem BoundaryUltrafilterData.bad {a : W n} (h : ¬ S.Good a) : ∀ᶠ t in (S.U : Filter ℕ), S.γ t + a ∉ S.X.Y :=
  Ultrafilter.eventually_not.2 h
theorem BoundaryUltrafilterData.not_good_zero : ¬ S.Good 0 := by
  intro h
  obtain ⟨t, h1, h2⟩ := (S.hn.and h).exists
  simp at h2; exact h1 h2
theorem BoundaryUltrafilterData.lsum {β : W n} (hb : IsSupportedWeightOfDegree S.I 1 β) : ∑ i, S.l i * (β i : ℝ) = S.lam := by
  have : ∀ i, S.l i * (β i : ℝ) = S.lam * β i := by
    intro i
    by_cases hi : i ∈ S.I
    · simp only [BoundaryUltrafilterData.I, Finset.mem_filter] at hi; rw [hi.2]
    · rw [hb.1 i hi]; simp
  simp only [this, ← Finset.mul_sum]
  have h2 : ∑ i, (β i : ℝ) = 1 := by exact_mod_cast hb.2
  rw [h2, mul_one]
theorem BoundaryUltrafilterData.goodLI {β : W n} (hb : IsSupportedWeightOfDegree S.I 1 β) : S.Good β :=
  S.hY β (by rw [S.lsum hb]; exact S.lam_pos)
theorem BoundaryUltrafilterData.goodLI' {β : W n} (hb : IsSupportedWeightOfDegree S.I 1 β) {i : Fin n} (hi : i ∉ S.I) :
    S.Good (β - er i) := by
  apply S.hY
  have e : ∑ k, S.l k * (((β - er i) k : ℤ) : ℝ) = S.lam - S.l i := by
    simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, S.lsum hb]
    congr 1
    simp [er, Pi.single_apply]
  rw [e]
  have : S.l i ≠ S.lam := by simpa [BoundaryUltrafilterData.I] using hi
  exact sub_pos.2 (lt_of_le_of_ne (S.le_lam i) this)
theorem BoundaryUltrafilterData.good_basisWeight_r : S.Good (er S.r) := S.goodLI (LI_one_unitVector_of_mem S.r_mem)

theorem BoundaryUltrafilterData.eventually_norm_coeff_le_two (a : W n) : ∀ᶠ t in (S.U : Filter ℕ), ∀ ρ, ‖S.X.c ρ (S.γ t + a)‖ ≤ 2 := by
  obtain ⟨C, hC⟩ := S.X.cl 1 one_pos {a}
  filter_upwards [S.hg C] with t ht ρ
  have h := hC _ ht ρ
  simp only [Finset.sum_singleton] at h
  nlinarith [norm_nonneg (S.X.c ρ (S.γ t + a))]
theorem BoundaryUltrafilterData.vT (a : W n) : Tendsto (fun t => S.X.c (S.ρ t) (S.γ t + a)) S.U (𝓝 (S.v a)) :=
  tl S.U _ 2 ((S.eventually_norm_coeff_le_two a).mono fun t h => h _)

theorem BoundaryUltrafilterData.ipT {β β' : W n} (hb : S.Good β) (hb' : S.Good β') :
    ∀ᶠ t in (S.U : Filter ℕ), ((S.P β t).sum fun ρ m => m * S.P β' t ρ) = (cnt β β' : ℤ) := by
  have hc : (cnt β β' : ℂ) = ∑ j, ∑ i, (if β - er i = β' - er j then 1 else 0 : ℂ) := by
    unfold cnt; push_cast; rfl
  have hT : Tendsto (fun t => (((S.P β t).sum fun ρ m => m * S.P β' t ρ : ℤ) : ℂ)) S.U
      (𝓝 (cnt β β' : ℂ)) := by
    rw [hc]
    refine (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ =>
      tendsto_orthonormal_of_gap S.X.orth S.hg (β - er i) (β' - er j)).congr' ?_
    filter_upwards [hb, hb'] with t h h'
    rw [BoundaryUltrafilterData.P, BoundaryUltrafilterData.P, inner_coeff_eq_sum_sum S.X _ _ h h']
    simp only [add_sub_assoc]
  obtain ⟨k, hk, hev⟩ := evInt hT
  have : (cnt β β' : ℤ) = k := by exact_mod_cast hk
  rw [this]; exact hev

theorem BoundaryUltrafilterData.eventually_exists_admissible_index : ∀ᶠ t in (S.U : Filter ℕ), ∃ ρ, S.IsAdmissibleBasisChoice t ρ := by
  by_contra hc
  have hc' := Ultrafilter.eventually_not.2 hc
  have hGe : S.Good (er S.r) := S.good_basisWeight_r
  have F2 : ∀ᶠ t in (S.U : Filter ℕ), ∀ i, S.Good (er S.r - er i) →
      S.γ t + (er S.r - er i) ∈ S.X.Y := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : S.Good (er S.r - er i)
    · exact hi.mono fun t ht _ => ht
    · exact Filter.Eventually.of_forall fun t h => absurd h hi
  let δ : ℕ → ℝ := fun t => ∑ i, if S.Good (er S.r - er i) then
    ‖S.X.A (S.γ t + (er S.r - er i)) (S.γ t + 0)‖ else 0
  have hδ : Tendsto δ S.U (𝓝 0) := by
    have : Tendsto δ S.U (𝓝 (∑ i : Fin n, (0:ℝ))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      by_cases hi : S.Good (er S.r - er i)
      · simp only [if_pos hi]
        have hne : er S.r - er i ≠ 0 := fun h0 => S.not_good_zero (h0 ▸ hi)
        have := (tendsto_orthonormal_of_gap S.X.orth S.hg (er S.r - er i) 0).norm
        rwa [if_neg hne, norm_zero] at this
      · simp only [if_neg hi]; exact tendsto_const_nhds
    simpa using this
  have hS : Tendsto (fun t => (S.P (er S.r) t).sum fun ρ m => (m : ℂ) * S.X.c ρ (S.γ t)) S.U
      (𝓝 1) := by
    have h1 : Tendsto (fun t => ∑ i, S.X.A (S.γ t + (er S.r - er i)) (S.γ t + 0)) S.U
        (𝓝 (∑ i, if er S.r - er i = 0 then (1:ℂ) else 0)) :=
      tendsto_finsetSum _ fun i _ => tendsto_orthonormal_of_gap S.X.orth S.hg (er S.r - er i) 0
    have h2 : (∑ i, if er S.r - er i = (0 : W n) then (1:ℂ) else 0) = 1 := by
      simp [sub_eq_zero, unitVector_inj]
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [hGe] with t h
    rw [BoundaryUltrafilterData.P, S.X.sumCoeffEqShiftSum _ h]
    simp only [add_zero, add_sub_assoc]
  have hip := S.ipT hGe hGe
  have hB : ∀ᶠ t in (S.U : Filter ℕ), ‖(S.P (er S.r) t).sum fun ρ m => (m : ℂ) * S.X.c ρ (S.γ t)‖
      ≤ (cnt (er S.r) (er S.r) : ℝ) * δ t := by
    filter_upwards [hc', F2, hip] with t hct hF ht
    push Not at hct
    have hb : ∀ ρ ∈ (S.P (er S.r) t).support, ‖S.X.c ρ (S.γ t)‖ ≤ δ t := by
      intro ρ hρ
      have h1 : 1 ≤ S.P (er S.r) t ρ := by
        have h0 : S.P (er S.r) t ρ ≠ 0 := Finsupp.mem_support_iff.1 hρ
        have hp : 0 ≤ S.P (er S.r) t ρ := S.X.Pp _ _
        omega
      have := hct ρ
      simp only [BoundaryUltrafilterData.IsAdmissibleBasisChoice] at this
      push Not at this
      obtain ⟨i, hi, rfl⟩ := this h1
      rw [S.X.cA _ (hF i hi)]
      have := Finset.single_le_sum (f := fun i => if S.Good (er S.r - er i) then
          ‖S.X.A (S.γ t + (er S.r - er i)) (S.γ t + 0)‖ else 0)
        (fun j _ => by split_ifs <;> simp) (Finset.mem_univ i)
      simp only [if_pos hi] at this
      refine le_trans (le_of_eq ?_) this
      simp
    calc ‖(S.P (er S.r) t).sum fun ρ m => (m : ℂ) * S.X.c ρ (S.γ t)‖
        ≤ ∑ ρ ∈ (S.P (er S.r) t).support, ‖(S.P (er S.r) t ρ : ℂ) * S.X.c ρ (S.γ t)‖ := by
          rw [Finsupp.sum]; exact norm_sum_le _ _
      _ ≤ ∑ ρ ∈ (S.P (er S.r) t).support, (S.P (er S.r) t ρ : ℝ) * δ t := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hp : (0 : ℝ) ≤ (S.P (er S.r) t ρ : ℝ) := by exact_mod_cast S.X.Pp _ ρ
          rw [norm_mul, Complex.norm_intCast, abs_of_nonneg hp]
          exact mul_le_mul_of_nonneg_left (hb ρ hρ) hp
      _ = (((S.P (er S.r) t).sum fun _ m => m : ℤ) : ℝ) * δ t := by
          rw [Finsupp.sum, Int.cast_sum, Finset.sum_mul]
      _ ≤ (cnt (er S.r) (er S.r) : ℝ) * δ t := by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => by split_ifs <;> simp)
          have := sum_le_finsupp_inner_self (S.P (er S.r) t) (S.X.Pp _)
          have h5 := this.trans ht.le
          exact_mod_cast h5
  have hB0 : Tendsto (fun t => (cnt (er S.r) (er S.r) : ℝ) * δ t) S.U (𝓝 0) := by
    simpa using hδ.const_mul (cnt (er S.r) (er S.r) : ℝ)
  have e1 : ∀ᶠ t in (S.U : Filter ℕ),
      dist ((S.P (er S.r) t).sum fun ρ m => (m : ℂ) * S.X.c ρ (S.γ t)) 1 < 1 / 2 :=
    hS (Metric.ball_mem_nhds _ (by norm_num))
  have e2 : ∀ᶠ t in (S.U : Filter ℕ), dist ((cnt (er S.r) (er S.r) : ℝ) * δ t) 0 < 1 / 2 :=
    hB0 (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨t, h1, h2, h3⟩ := (e1.and (e2.and hB)).exists
  rw [Complex.dist_eq] at h1
  rw [Real.dist_eq, sub_zero] at h2
  have k := norm_sub_norm_le (1 : ℂ) ((S.P (er S.r) t).sum fun ρ m => (m : ℂ) * S.X.c ρ (S.γ t))
  rw [norm_sub_rev, norm_one] at k
  linarith [le_abs_self ((cnt (er S.r) (er S.r) : ℝ) * δ t)]

theorem BoundaryUltrafilterData.ρspec : ∀ᶠ t in (S.U : Filter ℕ), S.IsAdmissibleBasisChoice t (S.ρ t) :=
  S.eventually_exists_admissible_index.mono fun t h => Classical.epsilon_spec h

end UltrafilterChamberSetting
end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterChamberSetting
variable {n : ℕ} {B : Type} (S : BoundaryUltrafilterData n B)

theorem BoundaryUltrafilterData.neq_ev {a : W n} (ha : S.Good a) :
    ∀ᶠ t in (S.U : Filter ℕ), S.ρ t ≠ S.X.r (S.γ t + a) := by
  by_contra hc
  have hc' : ∀ᶠ t in (S.U : Filter ℕ), S.ρ t = S.X.r (S.γ t + a) := by
    have := Ultrafilter.eventually_not.2 hc; simpa using this
  by_cases hex : ∃ i, a = er S.r - er i
  · obtain ⟨i, rfl⟩ := hex
    obtain ⟨t, h1, h2⟩ := (hc'.and S.ρspec).exists
    exact h2.2 i ha h1
  · push Not at hex
    have hT : Tendsto (fun t => ((S.P (er S.r) t (S.X.r (S.γ t + a)) : ℤ) : ℂ)) S.U (𝓝 0) := by
      have h1 : Tendsto (fun t => ∑ i, S.X.A (S.γ t + a) (S.γ t + (er S.r - er i))) S.U
          (𝓝 (∑ i : Fin n, (0:ℂ))) :=
        tendsto_finsetSum _ fun i _ => by
          have := tendsto_orthonormal_of_gap S.X.orth S.hg a (er S.r - er i); rwa [if_neg (hex i)] at this
      rw [Finset.sum_const_zero] at h1
      refine h1.congr' ?_
      filter_upwards [S.good_basisWeight_r, ha] with t h h'
      rw [BoundaryUltrafilterData.P, S.X.adj _ h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [S.X.cA _ h', add_sub_assoc]
    obtain ⟨k, hk, hev⟩ := evInt hT
    have k0 : k = 0 := by exact_mod_cast hk.symm
    obtain ⟨t, h1, h2, h3⟩ := (hc'.and (S.ρspec.and hev)).exists
    have := h2.1; rw [h1, h3, k0] at this; omega

theorem BoundaryUltrafilterData.v_eq_zero_of_good {a : W n} (ha : S.Good a) : S.v a = 0 := by
  refine tendsto_nhds_unique (S.vT a) (tendsto_const_nhds.congr' ?_)
  filter_upwards [ha, S.neq_ev ha] with t h h'
  rw [S.X.e3 _ h, if_neg h']

theorem BoundaryUltrafilterData.vne (a : W n) : S.v a ≠ 1 := by
  by_cases ha : S.Good a
  · rw [S.v_eq_zero_of_good ha]; exact zero_ne_one
  intro h1
  obtain ⟨η, hη, C, hC⟩ := S.X.f1
  have hT := S.vT a; rw [h1] at hT
  have e1 : ∀ᶠ t in (S.U : Filter ℕ), dist (S.X.c (S.ρ t) (S.γ t + a)) 1 < η :=
    hT (Metric.ball_mem_nhds 1 hη)
  obtain ⟨t, h2, h3, h4⟩ := (e1.and ((S.hg (C + 2 * ∑ k, |a k|)).and (S.bad ha))).exists
  apply h4
  apply hC _ (S.ρ t) (gapAdd a C _ h3)
  rw [← Complex.dist_eq]; exact h2.le

theorem BoundaryUltrafilterData.exists_nat_sum_eq_eventually_coeff {β : W n} (hb : IsSupportedWeightOfDegree S.I 1 β) : ∃ k : ℕ, ∑ i ∈ S.I, S.v (β - er i) = k ∧
    ∀ᶠ t in (S.U : Filter ℕ), S.P β t (S.ρ t) = k := by
  have hs : ∑ i ∈ S.I, S.v (β - er i) = ∑ i, S.v (β - er i) :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => S.v_eq_zero_of_good (S.goodLI' hb hi)
  have hT : Tendsto (fun t => ((S.P β t (S.ρ t) : ℤ) : ℂ)) S.U (𝓝 (∑ i ∈ S.I, S.v (β - er i))) := by
    rw [hs]
    refine (tendsto_finsetSum _ fun i _ => S.vT (β - er i)).congr' ?_
    filter_upwards [S.goodLI hb] with t h
    rw [BoundaryUltrafilterData.P, S.X.adj _ h]
    simp only [add_sub_assoc]
  obtain ⟨k, hk, hev⟩ := evInt hT
  have k0 : 0 ≤ k := by
    obtain ⟨t, ht⟩ := hev.exists
    rw [← ht]; exact S.X.Pp _ _
  refine ⟨k.toNat, ?_, hev.mono fun t ht => ?_⟩
  · rw [hk]; exact_mod_cast (Int.toNat_of_nonneg k0).symm
  · rw [ht]; omega

theorem BoundaryUltrafilterData.sum_norm_sq_le_one (F : Finset (W n)) : ∑ a ∈ F, ‖S.v a‖ ^ 2 ≤ 1 := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨C, hC⟩ := S.X.cl η hη F
  have hT : Tendsto (fun t => ∑ a ∈ F, ‖S.X.c (S.ρ t) (S.γ t + a)‖ ^ 2) S.U
      (𝓝 (∑ a ∈ F, ‖S.v a‖ ^ 2)) :=
    tendsto_finsetSum _ fun a _ => ((S.vT a).norm).pow 2
  exact le_of_tendsto hT ((S.hg C).mono fun t ht => hC _ ht _)

theorem BoundaryUltrafilterData.convolution_limit_integer (β : W n) : ∃ z : ℤ, (S.X.h.coeff.sum fun w a => (a : ℂ) * S.v (β - w)) = z := by
  choose z hz using fun t => S.X.int (S.ρ t) (S.γ t + β)
  have hT : Tendsto (fun t => (z t : ℂ)) S.U
      (𝓝 (S.X.h.coeff.sum fun w a => (a : ℂ) * S.v (β - w))) := by
    rw [Finsupp.sum]
    refine (tendsto_finsetSum _ fun w _ => (S.vT (β - w)).const_mul _).congr'
      (Eventually.of_forall fun t => ?_)
    show _ = (z t : ℂ)
    rw [← hz t, Finsupp.sum]
    simp only [add_sub_assoc]
  obtain ⟨k, hk, -⟩ := evInt hT
  exact ⟨k, hk⟩

theorem BoundaryUltrafilterData.pair {β β' : W n} (hb : IsSupportedWeightOfDegree S.I 1 β) (hb' : IsSupportedWeightOfDegree S.I 1 β') :
    ∃ k k' : ℕ, ∑ i ∈ S.I, S.v (β - er i) = k ∧ ∑ i ∈ S.I, S.v (β' - er i) = k' ∧
      k * k' ≤ cnt β β' := by
  obtain ⟨k, hk, hev⟩ := S.exists_nat_sum_eq_eventually_coeff hb
  obtain ⟨k', hk', hev'⟩ := S.exists_nat_sum_eq_eventually_coeff hb'
  obtain ⟨t, h1, h2, h3⟩ := (hev.and (hev'.and (S.ipT (S.goodLI hb) (S.goodLI hb')))).exists
  have := mul_le_finsupp_inner (S.P β t) (S.P β' t) (S.X.Pp _) (S.X.Pp _) (S.ρ t)
  rw [h1, h2, h3] at this
  exact ⟨k, k', hk, hk', by exact_mod_cast this⟩

end UltrafilterChamberSetting

theorem la : LA := by
  intro n B X hH
  obtain ⟨U, hU⟩ := not_forall.1 hH
  obtain ⟨γ, hγ⟩ := not_forall.1 hU
  obtain ⟨l, hl⟩ := not_forall.1 hγ
  obtain ⟨h1, hl⟩ := Classical.not_imp.1 hl
  obtain ⟨h2, hl⟩ := Classical.not_imp.1 hl
  obtain ⟨h3, h4⟩ := Classical.not_imp.1 hl
  let S : UltrafilterChamberSetting.BoundaryUltrafilterData n B := ⟨X, U, γ, l, h1, h2, h3, Ultrafilter.eventually_not.2 h4⟩
  have hN : ∀ β (k : ℕ), ∑ i ∈ S.I, S.v (β - er i) = k →
      ⌊(∑ i ∈ S.I, S.v (β - er i)).re⌋₊ = k := by
    intro β k hk; rw [hk]; simp
  refine ⟨S.I, S.v, ⟨S.sum_norm_sq_le_one, S.convolution_limit_integer, (fun β => ⌊(∑ i ∈ S.I, S.v (β - er i)).re⌋₊), S.r, S.r_mem,
    ?_, ?_, ?_⟩, S.vne⟩
  · obtain ⟨k, hk, hev⟩ := S.exists_nat_sum_eq_eventually_coeff (UltrafilterChamberSetting.LI_one_unitVector_of_mem S.r_mem)
    dsimp only
    rw [hN _ k hk]
    obtain ⟨t, ht1, ht2⟩ := (hev.and S.ρspec).exists
    have := ht2.1
    rw [ht1] at this
    omega
  · intro β hb
    obtain ⟨k, hk, -⟩ := S.exists_nat_sum_eq_eventually_coeff hb
    dsimp only
    rw [hN _ k hk, hk]
  · intro β β' hb hb' hne
    obtain ⟨k, k', hk, hk', hkk⟩ := S.pair hb hb'
    dsimp only
    rw [hN _ k hk, hN _ k' hk']
    refine ⟨hkk.trans (UltrafilterChamberSetting.cnt_le hne), fun h0 => UltrafilterChamberSetting.cnt_pos hb hb' hne fun hc0 => ?_⟩
    exact h0 (Nat.le_zero.1 (hc0 ▸ hkk))

end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace ChamberPathConnection
variable {n : ℕ}

def nsq (v : W n) : ℤ := ∑ i, (v i) ^ 2

def Gd (Y : Set (W n)) (y : W n) (N : ℤ) : Prop := ∀ β, nsq (β - y) < N → β ∈ Y

theorem abs_le_sq_int (x : ℤ) : |x| ≤ x ^ 2 := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · have : 1 ≤ |x| := Int.one_le_abs h
    nlinarith [abs_nonneg x, sq_abs x]

theorem coord_sq_le_normSq (v : W n) (i : Fin n) : (v i) ^ 2 ≤ nsq v :=
  Finset.single_le_sum (f := fun j => (v j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem abs_coord_le (v : W n) (i : Fin n) : |v i| ≤ nsq v :=
  (abs_le_sq_int _).trans (coord_sq_le_normSq v i)

theorem weightNormSq_nonneg (v : W n) : 0 ≤ nsq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem roll {Y : Set (W n)} (hY : Half (· ≠ 0) Y) : ∃ N₀ : ℕ, ∀ N : ℤ, (N₀ : ℤ) ≤ N → ∀ y : W n,
    (∀ i j, i ≠ j → 4 * N ≤ |y i - y j|) → Gd Y y N → Gd Y y (N + 1) := by
  by_contra hc
  push Not at hc
  choose N hN y hy hg hb using hc
  have hγ : ∀ t, ∃ γ : W n, nsq (γ - y t) = N t ∧ γ ∉ Y := by
    intro t
    have h := hb t
    unfold Gd at h
    push Not at h
    obtain ⟨β, h1, h2⟩ := h
    refine ⟨β, ?_, h2⟩
    by_contra h
    exact h2 (hg t β (by omega))
  choose γ hγN hγY using hγ
  set U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : ∀ K : ℕ, ∀ᶠ t in (U : Filter ℕ), K ≤ t := fun K =>
    Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite
      (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop K)
  set d : ℕ → Fin n → ℤ := fun t i => y t i - γ t i with hd
  have hdN : ∀ t, ∑ i, (d t i) ^ 2 = N t := by
    intro t; rw [← hγN t]; unfold nsq; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hd, Pi.sub_apply]; ring
  set l : ℕ → Fin n → ℝ := fun t i => (d t i : ℝ) / Real.sqrt (N t) with hl
  have hlb : ∀ t i, l t i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t i
    rw [Set.mem_Icc, ← abs_le]
    have h1 : ((d t i : ℝ)) ^ 2 ≤ (N t : ℝ) := by
      have : (d t i) ^ 2 ≤ N t := by
        rw [← hdN t]
        exact Finset.single_le_sum (f := fun j => (d t j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact_mod_cast this
    have h2 := Real.abs_le_sqrt h1
    simp only [hl, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (N t : ℝ)) with h | h
    · rw [← h, div_zero]; norm_num
    · exact (div_le_one h).2 h2
  obtain ⟨L, -, hL⟩ := (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).ultrafilter_le_nhds
    (U.map l) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      exact Filter.univ_mem' fun t => Set.mem_univ_pi.2 (hlb t))
  rw [Ultrafilter.coe_map] at hL
  have hL' : Tendsto l (U : Filter ℕ) (𝓝 L) := hL
  have hLi : ∀ i, Tendsto (fun t => l t i) (U : Filter ℕ) (𝓝 (L i)) := fun i => tendsto_pi_nhds.1 hL' i
  have hs1 : ∀ t, 1 ≤ t → ∑ i, (l t i) ^ 2 = 1 := by
    intro t ht
    have hNp : (0 : ℝ) < N t := by have := hN t; exact_mod_cast (by omega : (0 : ℤ) < N t)
    simp only [hl, div_pow, Real.sq_sqrt hNp.le, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hNp.ne']
    exact_mod_cast hdN t
  have hL0 : L ≠ 0 := by
    intro h0
    have hT : Tendsto (fun t => ∑ i, (l t i) ^ 2) (U : Filter ℕ) (𝓝 (∑ i, (L i) ^ 2)) :=
      tendsto_finsetSum _ fun i _ => (hLi i).pow 2
    have hT1 : Tendsto (fun t => ∑ i, (l t i) ^ 2) (U : Filter ℕ) (𝓝 1) :=
      tendsto_const_nhds.congr' ((hU 1).mono fun t ht => (hs1 t ht).symm)
    have := tendsto_nhds_unique hT hT1
    simp [h0] at this
  have hgap : ∀ C, ∀ᶠ t in (U : Filter ℕ), Gap C (γ t) := by
    intro C
    filter_upwards [hU C.toNat] with t ht
    intro i j hij
    have h4 := hy t i j hij
    have hi : |γ t i - y t i| ≤ N t := by rw [← hγN t]; simpa using abs_coord_le (γ t - y t) i
    have hj : |γ t j - y t j| ≤ N t := by rw [← hγN t]; simpa using abs_coord_le (γ t - y t) j
    have e1 := abs_sub_le (y t i) (γ t i) (y t j)
    have e2 := abs_sub_le (γ t i) (γ t j) (y t j)
    rw [abs_sub_comm (y t i) (γ t i)] at e1
    have := hN t
    have : C ≤ t := by omega
    linarith
  have hhalf : ∀ β : W n, 0 < ∑ i, L i * β i → ∀ᶠ t in (U : Filter ℕ), γ t + β ∈ Y := by
    intro β hc
    set c := ∑ i, L i * (β i : ℝ) with hcdef
    have hT : Tendsto (fun t => ∑ i, l t i * β i) (U : Filter ℕ) (𝓝 c) :=
      tendsto_finsetSum _ fun i _ => (hLi i).mul_const _
    have hb0 : 0 ≤ nsq β := weightNormSq_nonneg β
    filter_upwards [hT.eventually (lt_mem_nhds (half_lt_self hc)),
      hU (⌈((nsq β : ℝ) / c) ^ 2⌉₊ + 1)] with t h1 h2
    have hNt := hN t
    have hNp : (0 : ℝ) < N t := by exact_mod_cast (by omega : (0 : ℤ) < N t)
    have hs : (0 : ℝ) < Real.sqrt (N t) := Real.sqrt_pos.2 hNp
    have hbc : (nsq β : ℝ) / c < Real.sqrt (N t) := by
      rw [Real.lt_sqrt (div_nonneg (by exact_mod_cast hb0) hc.le)]
      have : (⌈((nsq β : ℝ) / c) ^ 2⌉₊ : ℝ) + 1 ≤ (N t : ℝ) := by
        have : ((⌈((nsq β : ℝ) / c) ^ 2⌉₊ + 1 : ℕ) : ℤ) ≤ N t := le_trans (by exact_mod_cast h2) hNt
        exact_mod_cast this
      linarith [Nat.le_ceil (((nsq β : ℝ) / c) ^ 2)]
    have hsum : ∑ i, l t i * β i = (∑ i, (d t i : ℝ) * β i) / Real.sqrt (N t) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; simp only [hl]; ring
    have ha : (nsq β : ℝ) < 2 * ∑ i, (d t i : ℝ) * β i := by
      rw [hsum, lt_div_iff₀ hs] at h1
      rw [div_lt_iff₀ hc] at hbc
      nlinarith
    have ha' : nsq β < 2 * ∑ i, d t i * β i := by exact_mod_cast ha
    have hid : nsq (γ t + β - y t) = nsq (γ t - y t) - 2 * ∑ i, d t i * β i + nsq β := by
      simp only [nsq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hd, Pi.add_apply, Pi.sub_apply]; ring
    exact hg t _ (by rw [hid, hγN t]; linarith)
  obtain ⟨t, ht⟩ := (hY U γ L hL0 hgap hhalf).exists
  exact hγY t ht

end ChamberPathConnection
end SchurFunctorLifts
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace ChamberPathConnection
variable {n : ℕ}

theorem grow {Y : Set (W n)} {A : ℤ}
    (h : ∀ N : ℤ, A ≤ N → ∀ y : W n, (∀ i j, i ≠ j → 4 * N ≤ |y i - y j|) → Gd Y y N → Gd Y y (N + 1))
    (y : W n) (M : ℤ) (hy : ∀ i j, i ≠ j → 4 * M ≤ |y i - y j|) (h0 : Gd Y y A) :
    ∀ k : ℕ, A + k ≤ M → Gd Y y (A + k) := by
  intro k
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    push_cast at hk ⊢
    rw [← add_assoc]
    exact h (A + k) (by omega) y (fun i j hij => le_trans (by omega) (hy i j hij)) (ih (by omega))

theorem move {Y : Set (W n)} {y y' : W n} {N : ℤ} (h : Gd Y y (2 * N + 2 * n))
    (hy : ∀ i, |y' i - y i| ≤ 1) : Gd Y y' N := by
  intro β hβ
  apply h β
  have hp : ∀ i, ((β - y) i) ^ 2 ≤ 2 * ((β - y') i) ^ 2 + 2 := by
    intro i
    have he : (y' i - y i) ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact hy i
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (β i - y' i - (y' i - y i))]
  have : nsq (β - y) ≤ 2 * nsq (β - y') + 2 * n := by
    unfold nsq
    calc ∑ i, ((β - y) i) ^ 2 ≤ ∑ i, (2 * ((β - y') i) ^ 2 + 2) := Finset.sum_le_sum fun i _ => hp i
      _ = 2 * ∑ i, ((β - y') i) ^ 2 + 2 * n := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]; simp; ring_nf
  linarith

theorem gap_of_chamber {s : Equiv.Perm (Fin n)} {C : ℤ} {β : W n} (h : InChamberAtDepth s C β) : Gap C β := by
  intro a b hab
  have hne : s.symm a ≠ s.symm b := fun e => hab (s.symm.injective e)
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := h _ _ hl
    simp only [Equiv.apply_symm_apply] at this
    exact this.trans (le_abs_self _)
  · have := h _ _ hl
    simp only [Equiv.apply_symm_apply] at this
    rw [abs_sub_comm]
    exact this.trans (le_abs_self _)

def pth (K : ℤ) (β₀ β : W n) (k : ℤ) : W n := fun i => ((K - k) * β₀ i + k * β i) / K

theorem pth_zero {K : ℤ} (hK : 0 < K) (β₀ β : W n) : pth K β₀ β 0 = β₀ := by
  funext i; simp [pth, Int.mul_ediv_cancel_left _ hK.ne']

theorem pth_end {K : ℤ} (hK : 0 < K) (β₀ β : W n) : pth K β₀ β K = β := by
  funext i; simp [pth, Int.mul_ediv_cancel_left _ hK.ne']

theorem ediv_step {x e K : ℤ} (hK : 0 < K) (he : |e| ≤ K) : |(x + e) / K - x / K| ≤ 1 := by
  have he' := abs_le.mp he
  have h1 : (x + e) / K ≤ (x + 1 * K) / K := Int.ediv_le_ediv hK (by linarith)
  have h2 : (x + (-1) * K) / K ≤ (x + e) / K := Int.ediv_le_ediv hK (by linarith)
  rw [Int.add_mul_ediv_right _ _ hK.ne'] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem pth_step {K : ℤ} (hK : 0 < K) (β₀ β : W n) (hb : ∀ i, |β i - β₀ i| ≤ K) (k : ℤ) (i : Fin n) :
    |pth K β₀ β (k + 1) i - pth K β₀ β k i| ≤ 1 := by
  have := ediv_step (x := (K - k) * β₀ i + k * β i) hK (hb i)
  simp only [pth]
  convert this using 3
  ring

theorem chamber_pth {K : ℤ} (hK : 0 < K) {s : Equiv.Perm (Fin n)} {C : ℤ} {β₀ β : W n}
    (h0 : InChamberAtDepth s C β₀) (h1 : InChamberAtDepth s C β) {k : ℤ} (hk0 : 0 ≤ k) (hkK : k ≤ K) : InChamberAtDepth s C (pth K β₀ β k) := by
  intro i j hij
  have a0 := h0 i j hij
  have a1 := h1 i j hij
  simp only [pth]
  have hle : (K - k) * β₀ (s j) + k * β (s j) + C * K ≤ (K - k) * β₀ (s i) + k * β (s i) := by
    nlinarith [mul_le_mul_of_nonneg_left a0 (sub_nonneg.2 hkK), mul_le_mul_of_nonneg_left a1 hk0]
  have := Int.ediv_le_ediv hK hle
  rw [Int.add_mul_ediv_right _ _ hK.ne'] at this
  linarith

end ChamberPathConnection
end SchurFunctorLifts
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem geo : FillOfHalf := by
  intro n Y hY
  obtain ⟨N₀, hr⟩ := ChamberPathConnection.roll hY
  set A : ℤ := N₀ + 1 with hAdef
  set M : ℤ := 2 * A + 2 * n with hMdef
  refine ⟨4 * M, fun s β₀ h0 hc β hβ => ?_⟩
  have hA : 0 < A := by omega
  have hr' : ∀ N : ℤ, A ≤ N → ∀ y : W n, (∀ i j, i ≠ j → 4 * N ≤ |y i - y j|) →
      ChamberPathConnection.Gd Y y N → ChamberPathConnection.Gd Y y (N + 1) := fun N hN => hr N (by omega)
  set K : ℤ := 1 + ∑ i, |β i - β₀ i| with hKdef
  have hK : 0 < K := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (β i - β₀ i)); omega
  have hb : ∀ i, |β i - β₀ i| ≤ K := fun i => by
    have := Finset.single_le_sum (f := fun j => |β j - β₀ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    omega
  have hstart : ChamberPathConnection.Gd Y β₀ A := by
    intro β' hβ'
    have := hc (β' - β₀) (fun i => by have := ChamberPathConnection.abs_coord_le (β' - β₀) i; omega)
    simpa using this
  have key : ∀ k : ℕ, (k : ℤ) ≤ K → ChamberPathConnection.Gd Y (ChamberPathConnection.pth K β₀ β k) A := by
    intro k
    induction k with
    | zero => intro _; simpa [ChamberPathConnection.pth_zero hK] using hstart
    | succ k ih =>
      intro hk
      have hk' : (k : ℤ) ≤ K := by omega
      have hg := ChamberPathConnection.gap_of_chamber (ChamberPathConnection.chamber_pth hK h0 hβ (Nat.cast_nonneg k) hk')
      have hgrow := ChamberPathConnection.grow hr' _ M hg (ih hk') (M - A).toNat (by omega)
      have e : A + ((M - A).toNat : ℤ) = 2 * A + 2 * n := by omega
      rw [e] at hgrow
      push_cast
      exact ChamberPathConnection.move hgrow (ChamberPathConnection.pth_step hK β₀ β hb k)
  have := key K.toNat (by omega)
  rw [Int.toNat_of_nonneg hK.le, ChamberPathConnection.pth_end hK] at this
  exact this β (by simp [ChamberPathConnection.nsq, hA])

end SchurFunctorLifts

end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LinearExpansionPositivity
variable {R B : Type} [CommRing R] (D : Dat R B)

theorem lin_expand (L : R →ₗ[ℤ] ℤ) (x : R) :
    L x = (D.b.repr x).sum fun a k => k * L (D.b a) := by
  conv_lhs => rw [← D.b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [map_zsmul, smul_eq_mul]

def tl : R →ₗ[ℤ] R := D.θ.toAddMonoidHom.toIntLinearMap

@[simp] theorem involutionLinear_apply (x : R) : tl D x = D.θ x := rfl

def cf (c : B) : R →ₗ[ℤ] ℤ := Finsupp.lapply c ∘ₗ D.b.repr.toLinearMap

@[simp] theorem basisCoeff_apply (c : B) (x : R) : cf D c x = D.b.repr x c := rfl

theorem d_iff (a c : B) : D.d a = c ↔ a = D.d c :=
  ⟨fun h => by rw [← h, D.dd], fun h => by rw [h, D.dd]⟩

theorem d_inj {a c : B} : D.d a = D.d c ↔ a = c := by rw [d_iff, D.dd]

theorem tt (x : R) : D.θ (D.θ x) = x := by
  have : (tl D) ∘ₗ (tl D) = LinearMap.id := D.b.ext fun a => by simp [D.θb, D.dd]
  exact LinearMap.congr_fun this x

theorem repr_t (x : R) (c : B) : D.b.repr (D.θ x) c = D.b.repr x (D.d c) := by
  have : cf D c ∘ₗ tl D = cf D (D.d c) := D.b.ext fun a => by
    simp only [LinearMap.comp_apply, involutionLinear_apply, basisCoeff_apply, D.θb, Module.Basis.repr_self,
      Finsupp.single_apply, d_iff]
  exact LinearMap.congr_fun this x

theorem inner_basis_eq_repr (x : R) (a : B) : D.ip x (D.b a) = D.b.repr x a := by
  have : cf D D.o ∘ₗ LinearMap.mulRight ℤ (D.b (D.d a)) = cf D a := D.b.ext fun c => by
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, basisCoeff_apply, D.tr,
      Module.Basis.repr_self, Finsupp.single_apply, d_inj]
    simp only [eq_comm]
  have h := LinearMap.congr_fun this x
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, basisCoeff_apply] at h
  rw [Dat.ip, D.θb, h]

theorem d_o : D.d D.o = D.o :=
  D.b.injective (by rw [← D.θb, D.bo, map_one])

theorem basedRing_inner_comm (x y : R) : D.ip x y = D.ip y x := by
  have h := repr_t D (x * D.θ y) D.o
  rw [d_o, map_mul, tt, mul_comm] at h
  exact h.symm

theorem inner_eq_sum_repr (x y : R) : D.ip x y = (D.b.repr x).sum fun a c => c * D.b.repr y a := by
  have h := lin_expand D (cf D D.o ∘ₗ LinearMap.mulRight ℤ (D.θ y)) x
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, basisCoeff_apply] at h
  refine h.trans (Finsupp.sum_congr fun a _ => ?_)
  congr 1
  exact (basedRing_inner_comm D (D.b a) y).trans (inner_basis_eq_repr D y a)

theorem inner_mul_left_eq_inner_involution_mul (x y z : R) : D.ip (x * y) z = D.ip x (D.θ y * z) := by
  simp only [Dat.ip, map_mul, tt, mul_assoc]

theorem eq_basis_or_neg_of_inner_self_eq_one (x : R) (h : D.ip x x = 1) : ∃ a, x = D.b a ∨ x = -D.b a := by
  have h1 := inner_eq_sum_repr D x x
  rw [h] at h1
  set f := D.b.repr x with hf
  have h2 : ∑ a ∈ f.support, f a * f a = 1 := h1.symm
  have hc : ∀ a ∈ f.support, (1 : ℤ) ≤ f a * f a := fun a ha => by
    have := Finsupp.mem_support_iff.1 ha
    have h3 : 0 < f a * f a := mul_self_pos.2 this
    omega
  have hcard := Finset.card_nsmul_le_sum _ _ _ hc
  rw [h2] at hcard
  have hne : f.support.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    rw [hn] at h2
    simp at h2
  have hcard1 : f.support.card = 1 := by
    have := hne.card_pos
    simp only [nsmul_eq_mul, mul_one] at hcard
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard1
  rw [ha, Finset.sum_singleton] at h2
  have hfa : f = Finsupp.single a (f a) := by
    ext c
    by_cases hca : c = a
    · subst hca; simp
    · have : c ∉ f.support := by rw [ha]; simpa using hca
      rw [Finsupp.notMem_support_iff.1 this, Finsupp.single_apply, if_neg (Ne.symm hca)]
  have hx : x = f a • D.b a := by
    have h3 : D.b.repr.symm f = x := by rw [hf]; simp
    rw [← h3]
    conv_lhs => rw [hfa]
    exact Module.Basis.repr_symm_single _ _ _
  refine ⟨a, ?_⟩
  rcases mul_self_eq_one_iff.1 h2 with h3 | h3
  · left; rw [hx, h3, one_smul]
  · right; rw [hx, h3, neg_smul, one_smul]

theorem pos_b (a : B) (y : R) (hy : ∀ c, 0 ≤ D.b.repr y c) (c : B) :
    0 ≤ D.b.repr (D.b a * y) c := by
  have h := lin_expand D (cf D c ∘ₗ LinearMap.mulLeft ℤ (D.b a)) y
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, basisCoeff_apply] at h
  rw [h]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hy e) (D.pos a e c)

theorem pos_mul (x y : R) (hx : ∀ c, 0 ≤ D.b.repr x c) (hy : ∀ c, 0 ≤ D.b.repr y c) (c : B) :
    0 ≤ D.b.repr (x * y) c := by
  have h := lin_expand D (cf D c ∘ₗ LinearMap.mulRight ℤ y) x
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, basisCoeff_apply] at h
  rw [h]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hx e) (pos_b D e y hy c)

end LinearExpansionPositivity

theorem fI : FIu := fun _ _ _ D =>
  ⟨LinearExpansionPositivity.inner_eq_sum_repr D, LinearExpansionPositivity.tt D, LinearExpansionPositivity.inner_mul_left_eq_inner_involution_mul D,
    fun c => by rw [LinearExpansionPositivity.repr_t]; exact D.πp _, LinearExpansionPositivity.inner_basis_eq_repr D, LinearExpansionPositivity.basedRing_inner_comm D,
    LinearExpansionPositivity.eq_basis_or_neg_of_inner_self_eq_one D, LinearExpansionPositivity.pos_mul D⟩
end SchurFunctorLifts
end
end
