import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.VirtualRepresentations
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om]
abbrev P (ka K : Type) [Field ka] [Field K] [Algebra ka K] := B.HPlace ka K
def Kx (k : ℕ) (V : P ka K) : Subgroup (GL (Fin k) K) := (Matrix.GeneralLinearGroup.map V.1.subtype).range
def Cong {k : ℕ} (V : P ka K) (N : ℤ) (g : GL (Fin k) K) : Prop := g ∈ Kx k V ∧ ∀ t, B.IsUnif V t → ∀ i j,
  V.1.valuation (((g : Matrix (Fin k) (Fin k) K) - 1) i j) ≤ V.1.valuation t ^ N
abbrev Fam (ka K : Type) [Field ka] [Field K] [Algebra ka K] (k : ℕ) := P ka K → GL (Fin k) K
def IsAdelicFamily {k : ℕ} (g : Fam ka K k) : Prop := {V | g V ∉ Kx k V}.Finite
def IsParabolicUnipotentBlock {k : ℕ} (j : ℕ) (u : Fin k × Fin k → P ka K → K) (n : Fam ka K k) : Prop := ∀ V a b,
  (n V : Matrix (Fin k) (Fin k) K) a b = if a = b then 1 else if (a : ℕ) < j ∧ j ≤ b then u (a, b) V else 0
def IsFiniteOrderCuspForm {k : ℕ} (N : B.HDiv ka K) (φ : Fam ka K k → Om) : Prop := 0 ≤ N ∧
  (∀ g, IsAdelicFamily g → ∀ γ : GL (Fin k) K, φ (fun V => γ * g V) = φ g) ∧
  (∀ g h, IsAdelicFamily g → (∀ V, Cong V (N V) (h V)) → φ (g * h) = φ g) ∧
  (∃ M, 1 ≤ M ∧ ∀ g z, IsAdelicFamily g → IsAdelicFamily z → z ∈ Subgroup.center (Fam ka K k) → φ (z ^ M * g) = φ g) ∧
  ∀ j, 0 < j → j < k → ∀ g, IsAdelicFamily g → ∃ D₀ : B.HDiv ka K, ∀ D ≤ D₀, ∀ R, FunctionFieldLFunctionRoots.IsRep D R →
    ∀ nu : (Fin k × Fin k → R) → Fam ka K k, (∀ u, IsParabolicUnipotentBlock j (fun ab => (u ab).1) (nu u)) → ∑ u, φ (nu u * g) = 0
abbrev Sat (ka K Om : Type) [Field ka] [Field K] [Algebra ka K] := P ka K → Multiset Om
def EigAt {k : ℕ} (sq : Om) (φ : Fam ka K k → Om) (V : P ka K) (A : Multiset Om) : Prop := A.card = k ∧
  ∀ (n : ℕ) t, B.IsUnif V t → ∀ g, IsAdelicFamily g → ∑ᶠ (c : GL (Fin k) K ⧸ Kx k V) (_ : (∀ i j, (Quotient.out c).val i j ∈ V.1) ∧
      V.1.valuation (Quotient.out c).val.det = V.1.valuation t ^ n), φ (g * Pi.mulSingle V (Quotient.out c)) =
    sq ^ ((k - 1) * V.deg * n) * FunctionFieldLFunctionRoots.hC A n * φ g
def Eig {k : ℕ} (sq : Om) (S : ValuationSubringSet K) (φ : Fam ka K k → Om) (A : Sat ka K Om) : Prop :=
  ∃ N, IsFiniteOrderCuspForm N φ ∧ (∃ g, IsAdelicFamily g ∧ φ g ≠ 0) ∧ ∀ V : P ka K, V.1 ∉ S → N V = 0 ∧ EigAt sq φ V (A V)
def Cusp (k : ℕ) (sq : Om) (S : ValuationSubringSet K) (A : Sat ka K Om) : Prop := 1 ≤ k ∧ ∃ φ : Fam ka K k → Om, Eig sq S φ A
def ScAt {k : ℕ} (v : P ka K) (φ : Fam ka K (k + 1) → Om) : Prop := ∃ (t : K) (ψ : AddChar K Om), B.IsUnif v t ∧
  (∀ x, v.1.valuation x < 1 → ψ x = 1) ∧ (∃ x ∈ v.1, ψ x ≠ 1) ∧ ∀ g, IsAdelicFamily g → ∀ h ∈ Kx (k + 1) v,
    (∀ a b, b ≤ a → v.1.valuation ((h.val - 1) a b) < 1) → φ (g * Pi.mulSingle v h) =
      ψ ((∑ i : Fin k, h.val i.castSucc i.succ) + (h.val - 1) (Fin.last k) 0 / t) * φ g
def IsSupercuspidalEigensystem (k : ℕ) (sq : Om) (S : ValuationSubringSet K) (A : Sat ka K Om) : Prop :=
  ∃ (φ : Fam ka K (k + 1) → Om) (v : P ka K), v.1 ∈ S ∧ 2 ≤ v.deg ∧ Nat.Coprime v.deg (k + 1) ∧ Eig sq S φ A ∧ ScAt v φ
def Sat.mul (A A' : Sat ka K Om) : Sat ka K Om := fun V => (A V).bind fun a => (A' V).map (a * ·)
def Sat.inv (A : Sat ka K Om) : Sat ka K Om := fun V => (A V).map (·⁻¹)
def Sat.tw (A : Sat ka K Om) (c : Om) : Sat ka K Om := fun V => (A V).map (c ^ V.deg * ·)
def Sat.IsUnramifiedTwist₂ (S : ValuationSubringSet K) (A A' : Sat ka K Om) : Prop := ∃ c, ∀ V : P ka K, V.1 ∉ S → A' V = A.tw c V
def psm (A : Multiset Om) (n : ℕ) : Om := (A.map (· ^ n)).sum
def Sat.sn (A : Sat ka K Om) (S : ValuationSubringSet K) (n : ℕ) : Om := ∑ᶠ (V : P ka K) (_ : V.1 ∉ S ∧ V.deg ∣ n), V.deg * psm (A V) (n / V.deg)
def Sat.IsPartialLFunction₄ (A : Sat ka K Om) (S : ValuationSubringSet K) (B B' : Multiset Om) : Prop := 0 ∉ B ∧ ∀ n, 1 ≤ n → A.sn S n = psm B' n - psm B n
def Sat.av (C : CoordinateChart K) (A : Sat ka K Om) (n : ℕ) (z : ClosureCoordinateTuple C) : Om :=
  if h : ∃ V : P ka K, ∃ s, ValuationLiesOverPoint C s z ∧ below s = V.1 then psm (A h.choose) (n / h.choose.deg) else 0
def Sys.sat (ka : Type) [Field ka] [Algebra ka K] {C : CoordinateChart K} {l : ℕ} [Fact l.Prime] {S : ValuationSubringSet K} (R : Sys C l S) : Sat ka K (PadicAlgCl l) := fun V =>
  if h : ∃ g : ConstantExtensionFixingSubgroup C R.c, ∃ s, below s = V.1 ∧ FrobAt (g : GK K) s then (R.ρ h.choose⁻¹).val.charpoly.roots else 0
def Prim (C : CoordinateChart K) (n : ℕ) (y : ClosureCoordinateTuple C) : Prop := ∀ b, 0 < b → b < n → th C b y ≠ y
def Apart (C : CoordinateChart K) (x y : ClosureCoordinateTuple C) : Prop := ∀ b, th C b x ≠ y
section
variable (l : ℕ) [Fact l.Prime] (ka : Type) [Field ka] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime] (S : ValuationSubringSet K) (j : HR.Qb →+* PadicAlgCl l) (sq : PadicAlgCl l)
def RankinSelbergProperties₂ : Prop := (∀ k (A : Sat ka K (PadicAlgCl l)), Cusp k sq S A → ∃ (E : IntermediateField ℚ HR.Qb) (b : ℕ), FiniteDimensional ℚ E ∧ ∀ V : P ka K, V.1 ∉ S →
    ∃ A' : Multiset HR.Qb, A V = A'.map j ∧ (∀ i, A'.esymm i ∈ E) ∧ ∀ a ∈ A', IsIntegral ℤ ((C.p : HR.Qb) ^ (b * V.deg) * a) ∧ IsIntegral ℤ ((C.p : HR.Qb) ^ (b * V.deg) * a⁻¹)) ∧
  (∀ k (A : Sat ka K (PadicAlgCl l)), Cusp k sq S A → ∀ V : P ka K, V.1 ∉ S → (∀ a ∈ A V, a ∈ j.range ∧ a ≠ 0) ∧
    ∀ io : PadicAlgCl l →+* ℂ, (A V).map (fun a => (starRingEnd ℂ) (io a)) = (A V).map fun a => io a⁻¹) ∧
  (∀ k k' (A A' : Sat ka K (PadicAlgCl l)), Cusp k sq S A → Cusp k' sq S A' → ∃ B B', (A.mul A'.inv).IsPartialLFunction₄ S B B' ∧ B'.Nodup ∧ (∀ b ∈ B', b ∉ B) ∧
    ∀ c, sq ^ 2 * c ∈ B' ↔ ∀ V : P ka K, V.1 ∉ S → A V = A'.tw c V) ∧
  ∀ k (A : Sat ka K (PadicAlgCl l)), Cusp k sq S A → ∀ (io : PadicAlgCl l →+* ℂ) (n₀ : ℕ) (ε : ℝ), 1 ≤ n₀ → 0 < ε →
    (∀ V : P ka K, V.1 ∉ S → ∀ a ∈ A V, ‖io a‖ < ‖io sq‖ ^ V.deg) ∧ ∃ e₀, ∀ e, e.Prime → e₀ ≤ e →
      (∑ᶠ z ∈ {z ∈ RationalChartPoints C S (n₀ * e) | ¬ Prim C (n₀ * e) z}, ‖io (A.av C (n₀ * e) z)‖ ^ 2) ≤ ε * ‖io sq‖ ^ (2 * (n₀ * e)) ∧
      ∀ z ∈ RationalChartPoints C S (n₀ * e), ((n₀ * e : ℕ) : ℝ) * (if Prim C (n₀ * e) z then ‖io (A.av C (n₀ * e) z)‖ ^ 2 else 0) ≤ ε * ‖io sq‖ ^ (2 * (n₀ * e))
def CuspidalPointCount : Prop := ∀ k (A : Sat ka K (PadicAlgCl l)), Cusp k sq S A → ∃ (b N M w : ℕ) (h : ℕ → (Fin 2 → ClosureCoordinateTuple C) → HR.Qb) (A₁ : Fin N → Sat ka K (PadicAlgCl l)) (c₁ : Fin N → PadicAlgCl l)
    (A₂ : Fin M → Sat ka K (PadicAlgCl l)) (c₂ : ℕ → Fin M → Fin M → PadicAlgCl l), 1 ≤ b ∧ 1 ≤ w ∧ IsFiniteSumOfTermsOnPoints C S 1 2 h ∧
  ((∀ c, (∀ V : P ka K, V.1 ∉ S → A V = A.tw c V) → c = 1) → w = b) ∧
  (∀ n, 1 ≤ n → ∀ x : Fin 2 → ClosureCoordinateTuple C, (∀ i, x i ∈ RationalChartPoints C S n) → ∀ i, h n (Function.update x i (th C b (x i))) = h n x) ∧
  (∀ i, Cusp k sq S (A₁ i) ∧ ¬ A.IsUnramifiedTwist₂ S (A₁ i)) ∧ (∀ i, ∃ k' < k, Cusp k' sq S (A₂ i)) ∧
  ∀ n, 1 ≤ n → ∀ x ∈ RationalChartPoints C S n, ∀ y ∈ RationalChartPoints C S n, Prim C n y → Apart C x y → ∑ i ∈ Finset.range b, j (h n ![th C i x, y]) =
    w * A.av C n x * A.inv.av C n y + ∑ i, c₁ i * (A₁ i).av C n x * (A₁ i).inv.av C n y + ∑ i, ∑ i', c₂ n i i' * (A₂ i).av C n x * (A₂ i').inv.av C n y
def SupercuspidalPointCount : Prop := ∀ k (A : Sat ka K (PadicAlgCl l)), IsSupercuspidalEigensystem k sq S A → ∃ (b N : ℕ) (A₁ : Fin (N + 1) → Sat ka K (PadicAlgCl l)) (c₁ : Fin (N + 1) → HR.Qb), 1 ≤ b ∧ A.IsUnramifiedTwist₂ S (A₁ 0) ∧
  (∀ i, Cusp (k + 1) sq S (A₁ i) ∧ c₁ i ≠ 0) ∧ (∀ i i', (A₁ i).IsUnramifiedTwist₂ S (A₁ i') → i = i') ∧ (∀ i c, (∀ V : P ka K, V.1 ∉ S → A₁ i V = (A₁ i).tw c V) → c = 1) ∧
  ∀ (s : ℕ) (up : Fin s → Bool), (b : ℤ) ∣ (∑ i, if up i then 1 else -1) → ∃ h : ℕ → (Fin s → ClosureCoordinateTuple C) → HR.Qb, IsFiniteSumOfTermsOnPoints C S 1 s h ∧
    (∀ n, 1 ≤ n → ∀ x : Fin s → ClosureCoordinateTuple C, (∀ i, x i ∈ RationalChartPoints C S n) → ∀ i, h n (Function.update x i (th C 1 (x i))) = h n x) ∧
    ∀ n, 1 ≤ n → ∀ x : Fin s → ClosureCoordinateTuple C, (∀ i, x i ∈ RationalChartPoints C S n) → (∀ i i', i ≠ i' → Apart C (x i) (x i')) →
      j (h n x) = ∑ i, j (c₁ i) * ∏ a, if up a then (A₁ i).av C n (x a) else (A₁ i).inv.av C n (x a)
def BaseChangeWithReciprocity : Prop := ∀ k (A : Sat ka K (PadicAlgCl l)), IsSupercuspidalEigensystem k sq S A → ∃ e₀, ∀ e, e.Prime → e₀ ≤ e → ∀ ta : Sys C l S, ta.c = e → ta.d = 1 → (Set.range ta.ρ).Finite →
  ∃ B B' : Multiset (PadicAlgCl l), (B' = 0 ∨ k = 0 ∧ ∃ c, ∀ n, 1 ≤ n → e ∣ n → ∀ z ∈ RationalChartPoints C S n, A.av C n z * ta.tr n z = c ^ (n / e)) ∧ ∀ n, 1 ≤ n → e ∣ n → ∑ᶠ z ∈ RationalChartPoints C S n, A.av C n z * ta.tr n z = psm B' (n / e) - psm B (n / e)
def Span : Prop := ∀ k (A : Sat ka K (PadicAlgCl l)), Cusp k sq S A → ∃ (S' : ValuationSubringSet K) (N n₀ : ℕ) (R : Fin N → Sys C l S') (mu : ℕ → Fin N → PadicAlgCl l), S ⊆ S' ∧ S'.Finite ∧ IsSimplePureDistinctList R ∧
  (∀ V : P ka K, V.1 ∉ S' → ∀ a ∈ A V, ∀ io : PadicAlgCl l →+* ℂ, ‖io a‖ = 1) ∧ ∀ n, n₀ ≤ n → ∀ x ∈ RationalChartPoints C S' n, A.av C n x = ∑ i, mu n i * (R i).tr n x
def GalSc (all : Bool) : Prop := ∀ k (A : Sat ka K (PadicAlgCl l)), IsSupercuspidalEigensystem k sq S A → ∃ (S' : ValuationSubringSet K) (R : Sys C l S'), S'.Finite ∧ (all → S' = S) ∧ R.c = 1 ∧ ∀ V : P ka K, V.1 ∉ S' → R.sat ka V = A V
def IsArtinSchreierCharacter (m : ℕ) (ch : Sys C l S) (D : B.HDiv ka K) : Prop := ch.c = 1 ∧ ch.d = 1 ∧ ¬ C.p ∣ 2 * m - 1 ∧ ∃ (f : K) (y : Cl K) (ψ : AddChar (Cl K) (PadicAlgCl l)),
  ψ 1 ≠ 1 ∧ y ^ C.p - y = algebraMap K (Cl K) f ∧ (∀ g, (ch.ρ g).val.det = ψ ((g : GK K) y - y)) ∧
  ∀ (V : P ka K) t, B.IsUnif V t → (V.1 ∈ S → D V = 0 ∧ V.1.valuation f * V.1.valuation t ^ (2 * m - 1) = 1) ∧
    (V.1 ∉ S → f ∈ V.1 ∧ ∀ δ : Derivation ka K K, δ t = 1 → V.1.valuation (δ f) = V.1.valuation t ^ D V)
def loc (Rr : Finset (P ka K)) (A : Sat ka K (PadicAlgCl l)) : (PadicAlgCl l)[X] := ∏ x ∈ Rr, ((A x).map fun y => 1 - Polynomial.C y * X ^ x.deg).prod
def ProductFormulaForTwist : Prop := ∀ (Rr : Finset (P ka K)) (σ : Sys C l {V | ∃ x ∈ Rr, x.1 = V}), Rr.Nonempty → (∃ V : P ka K, V.1 ∈ S) → (∀ x ∈ Rr, x.1 ∉ S) → σ.c = 1 →
  ∃ (a : P ka K → ℤ) (Y Y' : Sat ka K (PadicAlgCl l)), (∀ x ∈ Rr, (Y x).card ≤ σ.d ∧ (Y' x).card ≤ σ.d ∧ ((Y x).card = σ.d →
      Y x = σ.sat ka x ∧ ∀ s, below s = x.1 → ∀ g : ConstantExtensionFixingSubgroup C σ.c, InertAt (g : GK K) s → σ.ρ g = 1)) ∧
    ∀ W : Sys C l S, W.c = 1 → ∃ m₀, ∀ m, m₀ ≤ m → ∀ ch D, IsArtinSchreierCharacter l ka C S m ch D → ∃ B₀ Bw Bd : Multiset (PadicAlgCl l),
      ((σ.sat ka).mul (ch.sat ka)).IsPartialLFunction₄ (S ∪ {V | ∃ x ∈ Rr, x.1 = V}) B₀ 0 ∧
      ((σ.sat ka).mul ((ch.sat ka).mul (W.sat ka))).IsPartialLFunction₄ (S ∪ {V | ∃ x ∈ Rr, x.1 = V}) Bw 0 ∧
      ((σ.sat ka).mul ((ch.sat ka).mul (W.sat ka))).inv.IsPartialLFunction₄ (S ∪ {V | ∃ x ∈ Rr, x.1 = V}) Bd 0 ∧ Bw.card = W.d * B₀.card ∧
      loc l ka Rr (Y.mul ((ch.sat ka).mul (W.sat ka))) ∣ (Bw.map fun b => 1 - Polynomial.C b * X).prod ∧ (∀ x, 0 ∉ Y x ∧ 0 ∉ Y' x) ∧
      Bw.prod = B₀.prod ^ W.d * (D.prod fun x n => (W.sat ka x).prod ^ (σ.d * n)) * ∏ x ∈ Rr, (W.sat ka x).prod ^ a x ∧
      (Bw.map fun b => 1 - Polynomial.C b * X).prod * loc l ka Rr (Y'.mul ((ch.sat ka).mul (W.sat ka))) =
        (Bd.map fun b => 1 - Polynomial.C (sq ^ 2 / b) * X).prod * loc l ka Rr (Y.mul ((ch.sat ka).mul (W.sat ka)))
def Conv : Prop := ∀ W : Sys C l S, W.c = 1 → 1 ≤ W.d → (Set.range fun g => Matrix.GeneralLinearGroup.det (W.ρ g)).Finite →
  ∀ v : P ka K, v.1 ∉ S → v.deg.Prime → W.d < v.deg → ∃ (s : ℕ) (k : Fin s → ℕ) (A : Fin s → Sat ka K (PadicAlgCl l)) (la : Fin s → PadicAlgCl l),
    (∀ i, Cusp (k i) sq (insert v.1 S) (A i)) ∧ ∀ V : P ka K, V.1 ∉ insert v.1 S → W.sat ka V = ∑ i, (A i).tw (la i) V
end
def All (H : (l : ℕ) → [Fact l.Prime] → (ka K : Type) → [Field ka] → [Field K] → [Algebra ka K] → (C : CoordinateChart K) → [Fact C.p.Prime] → ValuationSubringSet K →
    (HR.Qb →+* PadicAlgCl l) → PadicAlgCl l → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime] (S : ValuationSubringSet K) j sq,
    IsAdmissibleCurveCoordinates C ka S → l ≠ C.p → sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l) → H l ka K C S j sq
def RankinSelbergForAll := All fun l _ ka _ _ _ _ C _ S j sq => RankinSelbergProperties₂ l ka C S j sq
def CuspidalPointCountForAll := All fun l _ ka _ _ _ _ C _ S j sq => CuspidalPointCount l ka C S j sq
def SupercuspidalPointCountForAll := All fun l _ ka _ _ _ _ C _ S j sq => SupercuspidalPointCount l ka C S j sq
def BaseChangeForAll := All fun l _ ka _ _ _ _ C _ S _ sq => BaseChangeWithReciprocity l ka C S sq
def SpanForAll := All fun l _ ka _ _ _ _ C _ S _ sq => Span l ka C S sq
def GaloisSupercuspidalForAll (b : Bool) := All fun l _ ka _ _ _ _ C _ S _ sq => GalSc l ka C S sq b
def ProductFormulaForAll := All fun l _ ka _ _ _ _ C _ S _ sq => ProductFormulaForTwist l ka C S sq
def ConverseTheoremForAll := All fun l _ ka _ _ _ _ C _ S _ sq => Conv l ka C S sq
def L4w : Prop := VirtualProductForAll → OrthogonalityOnCurve → RankinSelbergForAll → CuspidalPointCountForAll → SpanForAll
def L4s : Prop := VirtualProductForAll → OrthogonalityOnCurve → TestCharactersExist → RankinSelbergForAll → SupercuspidalPointCountForAll → BaseChangeForAll → SpanForAll → GaloisSupercuspidalForAll false
def L4a : Prop := RankinSelbergForAll → ProductFormulaForAll → GaloisSupercuspidalForAll false → GaloisSupercuspidalForAll true
def L6 : Prop := RankinSelbergForAll → ProductFormulaForAll → GaloisSupercuspidalForAll true → ConverseTheoremForAll
def IsotypicSumOfConverseTheorem : Prop := VirtualProductForAll → OrthogonalityOnCurve → RankinSelbergForAll → CuspidalPointCountForAll → SpanForAll → ConverseTheoremForAll → IsotypicSumOnSquare
def LanglandsCorrespondenceForAll := All fun l _ ka K _ _ _ C _ S _ sq => (∀ k (A : Sat ka K (PadicAlgCl l)), Cusp k sq S A → ∃ R : Sys C l S, R.c = 1 ∧ R.d = k ∧ R.Pure ∧ (Set.range fun g => Matrix.GeneralLinearGroup.det (R.ρ g)).Finite ∧
    Submodule.span (PadicAlgCl l) (Set.range fun g => (R.ρ g).val) = ⊤ ∧ ∀ V : P ka K, V.1 ∉ S → R.sat ka V = A V) ∧
  ∀ R : Sys C l S, R.c = 1 → 1 ≤ R.d → Submodule.span (PadicAlgCl l) (Set.range fun g => (R.ρ g).val) = ⊤ →
    (Set.range fun g => Matrix.GeneralLinearGroup.det (R.ρ g)).Finite → Cusp R.d sq S (R.sat ka)
theorem conclusion_of_baseChange_of_productFormula (h1 : VirtualProductForAll) (h2 : OrthogonalityOnCurve) (h3 : TestCharactersExist) (h7 : HDw) (r : RankinSelbergForAll) (cp : CuspidalPointCountForAll) (cs : SupercuspidalPointCountForAll) (bc : BaseChangeForAll) (pf : ProductFormulaForAll)
    (a : L4w) (b : L4s) (c : L4a) (d : L6) (e : IsotypicSumOfConverseTheorem) (f : IsotypicSumImplication) : URv :=
  f (e h1 h2 r cp (a h1 h2 r cp) (d r pf (c r pf (b h1 h2 h3 r cs bc (a h1 h2 r cp))))) h3 h7
end PadicSections.G.FunctionFieldLanglands
