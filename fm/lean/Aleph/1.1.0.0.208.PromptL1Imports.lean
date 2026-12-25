import Init.Grind

/-!
# Aleph.«1.1.0.0.208.PromptL1Imports» — promotion batch 1 (Track 2 Slice B2)

Core-only Lean 4 (Init.Grind only; no Mathlib). AuthorityEffect: None.
Promoted 2026-12-25 from
`fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/PromptL1Imports.lean`
at main `3d93b2fa0f6f60763463f2448127ca1f35f04017` (source sha256 `618080388c03383487df742edb490a14c67d1223bf67c4225a970e99ecfcdf74`),
classified tactic-only in `AlephExternalCensus/CENSUS.md`. Porting diff, complete:
Mathlib tactic imports + `Init.Omega` -> `import Init.Grind`; `ℚ/ℤ/ℕ` ->
`Rat/Int/Nat` (same types); `norm_num/ring/linarith/nlinarith/field_simp` ->
`grind`; Mathlib `|x|`, `abs_neg`, `abs_add_le`, `abs_nonneg` replaced by the
local notation and three `abs_*'` lemmas below (proved by `grind [Rat.abs]`);
`sq_nonneg` hints -> core `Int` lemmas; one `rcases` -> nested `cases/subst`.
Every original declaration statement is otherwise verbatim. The AlephExternal
original is NOT deleted (retirement is Jeremy's; fence + ledger in the census
doc; no shim). Aggregate registration owed to the B1 owner:
`import Aleph.«1.1.0.0.208.PromptL1Imports»`.
-/

/-!
# AlephExternal.Sciences.Physics.Quantum.PromptL1Imports

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/PromptL1Imports.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-tactic-only-fence.
AuthorityEffect: None. Original sha256: c5deac9a936fe57d7e60e87505dd860b0dee35f403b4ad08044d42b0e6f81dfd
-/

/- Literal scalar and finite controls. Full native-array refinement and original
   imported structures remain separate obligations in the per-prompt records. -/
namespace QuantumMechanics.PromptL1Imports

/-- Core replacement for Mathlib's `|x|` notation on `Rat` (porting glue, B2). -/
local notation "|" x "|" => Rat.abs x

theorem abs_neg' (a : Rat) : Rat.abs (-a) = Rat.abs a := by grind [Rat.abs]
theorem abs_add_le' (a b : Rat) : Rat.abs (a + b) ≤ Rat.abs a + Rat.abs b := by
  grind [Rat.abs]
theorem abs_nonneg' (a : Rat) : 0 ≤ Rat.abs a := by grind [Rat.abs]
theorem sq_nonneg' (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have := Int.mul_nonneg (Int.neg_nonneg.mpr h) (Int.neg_nonneg.mpr h); grind

theorem chain_law (a b c : Rat) : (b-a)+(c-b)+(a-c)=0 := by grind
theorem chain_control : (1 : Rat)+0+(-1)=0 ∧ (1 : Rat)≠0 := by grind

theorem kkt_law (P D : Rat) (f : Rat→Rat) (lower : ∀ t,D≤f t)
    (gap : P=D) : ∀ t,P≤f t := by intro t; rw [gap]; exact lower t
theorem kkt_control : ¬ (|(2 : Rat)|≤1) := by grind [Rat.abs]

theorem edge_law (a b p q : Rat) : (p*b+q*a)-(p*a+q*b)=(p-q)*(b-a) := by grind
theorem edge_control : max (1 : Rat) 1 ≠ max (1 : Rat) 0 + max (0 : Rat) 1 := by grind

theorem gauge_law (a b p : Rat) : p*|-a|+p*|b|=p*|b|+p*|a| := by rw [abs_neg']; grind
theorem gauge_control : (3 : Rat)^2+4^2=5^2 ∧ (3 : Rat)+4≠5 := by grind

theorem observer_law (a b : Rat) : (2*a)^2+(2*b)^2-2*(a^2+b^2)=2*(a^2+b^2) := by grind
theorem observer_control : max (1 : Rat) 1=1 ∧ (1 : Rat)+1=2 := by grind

theorem quotient_law (a b c m p q t : Rat) (hm : 0≤m)
    (hp : m≤p) (hq : m≤q) (ht : m≤t) :
    m*|a+b+c|≤p*|a|+q*|b|+t*|c| := by
  have h1 := abs_add_le' a b
  have h2 := abs_add_le' (a+b) c
  have h3 := abs_nonneg' a
  have h4 := abs_nonneg' b
  have h5 := abs_nonneg' c
  have h6 : m * |a+b+c| ≤ m * (|a| + |b| + |c|) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) hm
  have h7 : m * |a| ≤ p * |a| := Rat.mul_le_mul_of_nonneg_right hp h3
  have h8 : m * |b| ≤ q * |b| := Rat.mul_le_mul_of_nonneg_right hq h4
  have h9 : m * |c| ≤ t * |c| := Rat.mul_le_mul_of_nonneg_right ht h5
  grind

theorem quotient_control (a b c u v w : Rat) :
    (a+v-u)+(b+w-v)+(c+u-w)=a+b+c := by grind

theorem replica_law (a b n : Rat) : (n*a)^2+(n*b)^2=n^2*(a^2+b^2) := by grind
theorem replica_control : (2 : Rat)*(3^2+4^2)=50 ∧ ((2 : Rat)*3)^2+(2*4)^2=100 := by grind

theorem window_law (a b c : Rat) : |(b-a)+(c-b)+(a-c)|=0 := by rw [chain_law]; grind
theorem window_control : (0 : Rat)=0 ∧ ¬ ((0 : Rat)≠0) := by grind

theorem mass_law (a b c d : Rat) (h : a+b+c+d≠0) :
    a/(a+b+c+d)+b/(a+b+c+d)+c/(a+b+c+d)+d/(a+b+c+d)=1 := by
  grind

theorem mass_control : (1 : Rat)/10+2/10+3/10+4/10=1 ∧ (0 : Rat)=0 := by grind

theorem circle_law : (2*1)%3≠0 ∧ (2*1)%4≠0 ∧ (2*1)%2=0 := by decide
theorem circle_control : (1+1 : Rat)^2=4 ∧ (1-1 : Rat)^2=0 := by grind

theorem gauss_law (u v : Int) : ¬ (u-v=1 ∧ u+v=0) := by omega
theorem gauss_control (u : Int) : u*u≠2 := by
  intro h
  have h1 := sq_nonneg' (u-1)
  have h2 := sq_nonneg' (u+1)
  have e1 : (u-1)*(u-1) = u*u - 2*u + 1 := by grind
  have e2 : (u+1)*(u+1) = u*u + 2*u + 1 := by grind
  have hu : -1≤u ∧ u≤1 := by omega
  have cases : u = -1 ∨ u = 0 ∨ u = 1 := by omega
  cases cases with
  | inl h1 => subst h1; grind
  | inr h1 => cases h1 with
    | inl h2 => subst h2; grind
    | inr h2 => subst h2; grind

theorem time_law (s : Rat) (hs : s*s=1) :
    ((1/2 : Rat)^2-(s/2)^2)+((1/2 : Rat)^2-(-s/2)^2)=0 ∧
      2*((1/2 : Rat)*(1/2)-(s/2)*(-s/2))=1 := by
  constructor <;> grind

def boolSquare (a b : Bool) (q : Bool) : Bool :=
  let f := fun x : Bool => if x then b else a
  f (f q)
theorem time_control : ∀ a b : Bool,¬ (boolSquare a b false=true ∧ boolSquare a b true=false) := by decide

theorem hilbert_law (S T : Rat) (h : S+T=1/3) : (S+3*T/4)+T/4=1/3 := by grind
theorem hilbert_control (T : Rat) (h : 0<T) : ¬ (T=0) := by grind

theorem dilation_law {T : Type} (f g : T→T) (h : ∀ t,g (f t)=t) :
    Function.Injective f := by intro a b e; have := congrArg g e; simpa only [h] using this

theorem dilation_control (a d : Rat) (h : a+d=1) : a+d=1 ∧ (a+d)*1=1 := by constructor; exact h; simpa using h

theorem gleason_law (a b : Rat) : (a+b)^2+(a-b)^2=2*(a^2+b^2) := by grind
theorem gleason_control (a b : Rat) : (a+b)^4+(a-b)^4-2*(a^2+b^2)^2=8*a^2*b^2 := by grind

theorem tensor_law (a b c d : Rat) : (a*c)^2+(a*d)^2+(b*c)^2+(b*d)^2=(a^2+b^2)*(c^2+d^2) := by grind
theorem tensor_control : ((1 : Rat)*(1+0),0) = ((1 : Rat)*(0+1),0) ∧ ((1 : Rat)*0,1*1) ≠ ((1 : Rat)*1,1*0) := by grind

theorem lift_law (a b c d : Rat) : (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2=(a*d-b*c)^2 := by grind
theorem lift_control : (1 : Rat)*0+0*1=0 ∧ (1 : Rat)-0=1 ∧ (1 : Rat)*0+0*1=|1*0|+|0*1| := by grind

theorem complex_law (a b c d : Rat) : (a*c-b*d)^2+(a*d+b*c)^2=(a^2+b^2)*(c^2+d^2) := by grind
theorem complex_control (N : Nat) : 5*N≠1 := by omega

theorem average_law (a b : Rat) : ((a+b)^2+(a-b)^2+2*(a^2+b^2))/4=a^2+b^2 := by grind
theorem average_control (a b : Rat) : (a+b)^2-(a^2+b^2)=2*a*b := by grind

theorem gram_law (a b c d : Rat) : (a*c+2*b*d)-(a*c+b*d)=b*d := by grind
theorem gram_control : ((0 : Rat)^2+1^2)=1 ∧ ((0 : Rat)^2+2*1^2)=2 := by grind

#print axioms abs_neg'
#print axioms abs_add_le'
#print axioms abs_nonneg'
#print axioms sq_nonneg'
#print axioms chain_law
#print axioms chain_control
#print axioms kkt_law
#print axioms kkt_control
#print axioms edge_law
#print axioms edge_control
#print axioms gauge_law
#print axioms gauge_control
#print axioms observer_law
#print axioms observer_control
#print axioms quotient_law
#print axioms quotient_control
#print axioms replica_law
#print axioms replica_control
#print axioms window_law
#print axioms window_control
#print axioms mass_law
#print axioms mass_control
#print axioms circle_law
#print axioms circle_control
#print axioms gauss_law
#print axioms gauss_control
#print axioms time_law
#print axioms time_control
#print axioms hilbert_law
#print axioms hilbert_control
#print axioms dilation_law
#print axioms dilation_control
#print axioms gleason_law
#print axioms gleason_control
#print axioms tensor_law
#print axioms tensor_control
#print axioms lift_law
#print axioms lift_control
#print axioms complex_law
#print axioms complex_control
#print axioms average_law
#print axioms average_control
#print axioms gram_law
#print axioms gram_control
end QuantumMechanics.PromptL1Imports
