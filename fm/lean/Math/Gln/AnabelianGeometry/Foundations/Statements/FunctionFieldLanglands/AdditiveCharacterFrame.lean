import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.PoissonSummation
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.LocalNorms
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv
structure AdditiveCharacterFrame (ka K Om : Type) [Field ka] [Field K] [Algebra ka K] [Field Om] where
  gen : ℤ
  D : B.HDiv ka K
  om : (P ka K → K) →ₗ[ka] ka
  ψ : AddChar ka Om
  pi : P ka K → Kˣ
  S : Finset (P ka K)
  m : ℕ
  v : P ka K
  ch : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ
  sq : Om
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] (F : AdditiveCharacterFrame ka K Om) {k : ℕ}
def IsFiniteOrderHeckeCharacter (S : Finset (P ka K)) (pi : P ka K → Kˣ) (N : ℕ) (ch : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ) : Prop := IsOfFinOrder ch ∧ (∀ x : FunctionFieldLFunctionRoots.Ide ka K, (∃ a, ∀ V, x.1 V = a) → ch x = 1) ∧
  ∀ x : FunctionFieldLFunctionRoots.Ide ka K, (∀ V : P ka K, V.1.valuation (x.1 V : K) = 1) → (∀ V ∈ S, Lo.IsDivisibleByUniformizerPow V.1 (pi V) ((x.1 V : K) - 1) N) → ch x = 1
def chS (pi : P ka K → Kˣ) (ch : FunctionFieldLFunctionRoots.Ide ka K →* Omˣ) : Sat ka K Om := fun V => {(ch (FunctionFieldLFunctionRoots.piE pi (Finsupp.single V 1)) : Om)}
def AdditiveCharacterFrame.ps (V : P ka K) (x : K) : Om := F.ψ (F.om (Pi.single V x))
def AdditiveCharacterFrame.IsAdmissibleAdditiveCharacterFrame : Prop := IsGlobalCharacterFrame ka K Om F.gen (F.D - (2 * F.m) • FunctionFieldLFunctionRoots.fD F.S) F.om F.ψ ∧ (∀ V, B.IsUnif V (F.pi V : K)) ∧ F.S.Nonempty ∧ 1 ≤ F.m ∧ F.v ∉ F.S ∧ F.D F.v = 0 ∧ (∀ z ∈ F.S, F.D z = 0) ∧
  F.sq ^ 2 = Nat.card ka ∧ IsFiniteOrderHeckeCharacter F.S F.pi (2 * F.m) F.ch ∧ ∀ z ∈ F.S, ∀ x : FunctionFieldLFunctionRoots.Ide ka K, (∀ V, V ≠ z → x.1 V = 1) → Lo.IsDivisibleByUniformizerPow z.1 (F.pi z) ((x.1 z : K) - 1) F.m → (F.ch x : Om) = F.ps z ((x.1 z : K) - 1)
def AdditiveCharacterFrame.T : Finset (P ka K) := insert F.v F.S
def pl (T : Finset (P ka K)) : ValuationSubringSet K := {V | ∃ z ∈ T, z.1 = V}
def off (g : Fam ka K k) : Fam ka K k := fun V => if V ∈ F.T then 1 else g V
def on (g : Fam ka K k) : Fam ka K k := fun V => if V ∈ F.T then g V else 1
def IsUp (h : GL (Fin (k + 1)) K) (g : GL (Fin (k + 2)) K) : Prop := (∀ a b, g.val a.castSucc b.castSucc = h.val a b) ∧ ∀ a, g.val a (Fin.last (k + 1)) = (if a = Fin.last (k + 1) then 1 else 0) ∧ g.val (Fin.last (k + 1)) a = (if a = Fin.last (k + 1) then 1 else 0)
def up (h : GL (Fin (k + 1)) K) : GL (Fin (k + 2)) K := if e : ∃ g, IsUp h g then e.choose else 1
def cy (k : ℕ) (K : Type) [Field K] : GL (Fin k) K := if e : ∃ g : GL (Fin k) K, ∀ a b, g.val a b = if a = finRotate k b then 1 else 0 then e.choose else 1
def col (u : Fin (k + 1) → K) : GL (Fin (k + 2)) K := if e : ∃ g : GL (Fin (k + 2)) K, g.val = 1 + ∑ i, single i.castSucc (Fin.last _) (u i) then e.choose else 1
def Sph (w : Sat ka K Om) (Wh : Fam ka K (k + 1) → Om) : Prop := (∀ g, Wh g = Wh (off F g)) ∧ (∀ n g, Up n → IsAdelicFamily g → Wh (n * g) = psN F.om F.ψ (off F n) * Wh g) ∧
  (∀ g h, IsAdelicFamily g → IsInPrincipalCongruenceLevel 0 h → Wh (g * h) = Wh g) ∧ (∀ V ∉ F.T, EigAt F.sq Wh V (w V)) ∧ Wh (fun V => Lo.pw (F.pi V) fun i => (i : ℕ) * F.D V) = 1
def Kap (t : Fam ka K (k + 1)) (κ : Fam ka K (k + 1) → Om) : Prop := (∀ g, κ g = κ (on F g)) ∧ (∀ n g, Up n → κ (n * g) = psN F.om F.ψ (on F n) * κ g) ∧ κ t ≠ 0 ∧
  (∀ g h, (∀ z ∈ F.S, h z ∈ Kx _ z) → Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) (h F.v) → κ (g * h) = F.ps F.v (Lo.sd (h F.v) / F.pi F.v + ((h F.v).val - 1) (Fin.last k) 0 / F.pi F.v ^ 2) * κ g) ∧
  ∀ g, κ g ≠ 0 → ∃ n h, Up n ∧ (∀ z ∈ F.S, h z ∈ Kx _ z) ∧ Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) (h F.v) ∧ on F g = on F (n * t * h)
def WhittakerCosetSum (s : GL (Fin (k + 2)) K) (Wh : Fam ka K (k + 2) → Om) (κ : Fam ka K (k + 1) → Om) (g : Fam ka K (k + 2)) (h : Fam ka K (k + 1)) : Om :=
  ∑ᶠ c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K, Wh (fun V => s * up ((Quotient.out c)⁻¹ * h V) * g V) * κ (cst (Quotient.out c)⁻¹ * h)
def Deep (N : ℕ) (γ : GL (Fin k) K) : Prop := ∀ z ∈ F.T, Cong z N γ
def gx (x : P ka K) (ξ : Fin (k + 1) → x.1) : Fam ka K (k + 2) := Pi.mulSingle x (col (fun i => (ξ i : K) / F.pi x))
def Good (T : Finset (P ka K)) (g : Fam ka K (k + 2)) : Prop := ∃ x ∉ T, ∃ (ξ : Fin (k + 1) → x.1) (z u : Fam ka K (k + 2)) (h : Fam ka K (k + 1)),
  IsAdelicFamily z ∧ IsAdelicFamily h ∧ z ∈ Subgroup.center _ ∧ IsInPrincipalCongruenceLevel 0 u ∧ off F g = off F (z * (fun V => up (h V)) * gx F x ξ * u)
def HasRankAndHeckeDeterminant (r : ℕ) (w : Sat ka K Om) : Prop := ∃ N dt, IsFiniteOrderHeckeCharacter F.S F.pi N dt ∧ ∀ V ∉ F.S, (w V).card = r ∧ ({(w V).prod} : Multiset Om) = chS F.pi dt V
def ForAllCharacterFrames (H : (ka K Om : Type) → [Field ka] → [Field K] → [Algebra ka K] → [Field Om] → AdditiveCharacterFrame ka K Om → ℕ → Prop) : Prop :=
  ∀ (ka K Om : Type) [Field ka] [Field K] [Algebra ka K] [Field Om] (F : AdditiveCharacterFrame ka K Om) k, F.IsAdmissibleAdditiveCharacterFrame → Nonempty (Om ≃+* ℂ) → H ka K Om F k
def MultivariableSenOperator := ForAllCharacterFrames fun ka K Om _ _ _ _ F k => ∀ w, HasRankAndHeckeDeterminant F (k + 1) w → ∃ Wh : Fam ka K (k + 1) → Om, Sph F w Wh
def WhittakerSumInvariance := ForAllCharacterFrames fun ka K Om _ _ _ _ F k => ∀ w (Wh : Fam ka K (k + 2) → Om) t κ, HasRankAndHeckeDeterminant F (k + 2) w → Sph F w Wh → Kap F t κ → ∀ s, (s = 1 ∨ s = cy (k + 2) K) →
  (∀ g h, IsAdelicFamily g → IsAdelicFamily h → {c : GL (Fin (k + 1)) K ⧸ UpperUnitriangularSubgroup₂ (k + 1) K | Wh (fun V => s * up ((Quotient.out c)⁻¹ * h V) * g V) * κ (cst (Quotient.out c)⁻¹ * h) ≠ 0}.Finite) ∧
  (∀ V ∉ F.T, ∀ h, IsAdelicFamily h → EigAt F.sq (fun g => WhittakerCosetSum s Wh κ g h) V (w V)) ∧ (s = 1 → ∃ g, IsAdelicFamily g ∧ WhittakerCosetSum s Wh κ g 1 ≠ 0) ∧
  ∃ N, ∀ (γ : GL (Fin (k + 2)) K) g, Deep F N γ → IsAdelicFamily g → (∀ a : Fin (k + 1), (if s = 1 then γ.val (Fin.last _) a.castSucc else γ.val a.castSucc (Fin.last _)) = 0) → WhittakerCosetSum s Wh κ (cst γ * g) 1 = WhittakerCosetSum s Wh κ g 1
def ProPSurfaceGroupDuality := ForAllCharacterFrames fun ka K _ _ _ _ _ F k => ∀ (N : ℕ) (T : Finset (P ka K)) (γ : GL (Fin (k + 2)) K) (g : Fam ka K (k + 2)), 1 ≤ N → Deep F N γ → IsAdelicFamily g → ∃ (u u' : Fin (k + 1) → K) (q : GL (Fin (k + 2)) K), Deep F N (col u) ∧ Deep F N (col u') ∧ Deep F N q ∧
  (∀ a : Fin (k + 1), q.val a.castSucc (Fin.last _) = 0) ∧ col u' * γ = q * col u ∧ Good F T (cst (col u) * g) ∧ Good F T (cst (col u' * γ) * g)
def UV (w : Sat ka K Om) (k : ℕ) : Prop := ∀ Wh : Fam ka K (k + 2) → Om, Sph F w Wh → ∃ (T : Finset (P ka K)) (t t' : Fam ka K (k + 1)) (κ κ' : Fam ka K (k + 1) → Om), Kap F t κ ∧ Kap F t' κ' ∧
  ∀ x ∉ T, ∀ ξ h, IsAdelicFamily h → WhittakerCosetSum 1 Wh κ (gx F x ξ) h = WhittakerCosetSum (cy (k + 2) K) Wh κ' (gx F x ξ) h
def AbelRelationTateTwists := ForAllCharacterFrames fun ka K Om _ _ _ _ F k => ∀ w, HasRankAndHeckeDeterminant F (k + 2) w → UV F (w.mul (chS F.pi F.ch)) k → ∃ (N : ℕ) (φ : Fam ka K (k + 2) → Om), (∃ g, IsAdelicFamily g ∧ φ g ≠ 0) ∧
  (∀ g, IsAdelicFamily g → ∀ γ, φ (cst γ * g) = φ g) ∧ (∀ g h, IsAdelicFamily g → IsInPrincipalCongruenceLevel (N • FunctionFieldLFunctionRoots.fD F.T) h → φ (g * h) = φ g) ∧ ∀ V ∉ F.T, EigAt F.sq φ V (w V)
def IsFrameShiftElement (b : Fam ka K (k + 1)) : Prop := (∀ V, V ≠ F.v → b V = Lo.pw (F.pi V) fun _ => F.D V) ∧
  (b F.v).val = -(∑ i : Fin k, single i.castSucc i.succ (F.pi F.v : K) + single (Fin.last k) 0 ((F.pi F.v : K) ^ 2))
def Dat (R : Finset (P ka K)) (A : Sat ka K Om) (η : Om) (φ : Fam ka K (k + 1) → Om) : Prop := (∀ g, ¬ IsAdelicFamily g → φ g = 0) ∧ (φ = 0 ∨ Eig F.sq (pl R) φ A) ∧
  (∀ g h, Lo.InProUnipotentIwahori F.v.1 (F.pi F.v) h → φ (g * Pi.mulSingle F.v h) * F.ps F.v (Lo.sd h / F.pi F.v + (h.val - 1) (Fin.last k) 0 / F.pi F.v ^ 2) = φ g) ∧ ∀ b g, IsFrameShiftElement F b → φ (g * b) = η * φ g
def InverseLocalEulerFactorValue (B : Multiset Om) (T : Om) : Om := (B.map fun b => 1 - b * T).prod
def LFunctionFunctionalEquation (k : ℕ) (x : P ka K) (Z : Finset (P ka K)) (A w : Sat ka K Om) (η c : Om) (n d : Polynomial Om) : Prop := ∃ B B', (A.mul w).IsPartialLFunction₄ (pl Z) B 0 ∧ (A.mul w).inv.IsPartialLFunction₄ (pl Z) B' 0 ∧
  (∃ (e : ℕ) (Q : Polynomial Om), ∀ T, T ^ e * InverseLocalEulerFactorValue B T = Q.eval T * ((w x).map fun y => n.eval (y * T ^ x.deg)).prod) ∧ ∀ T, T ≠ 0 → InverseLocalEulerFactorValue B T * ((w x).map fun y => d.eval (y * T ^ x.deg)).prod =
    c * (η * T ^ ((k + 1 : ℤ) * F.D.deg + (k + 2) * F.v.deg)) ^ (w x).card * ((w x).map fun y => n.eval (y * T ^ x.deg)).prod * InverseLocalEulerFactorValue B' (F.sq ^ 2 * T)⁻¹
def FunctionalEquationHypothesis₂ (w : Sat ka K Om) (k : ℕ) : Prop := ∃ ε c : Om, ε ≠ 0 ∧ c ≠ 0 ∧ ∀ x ∉ F.S, F.D x = 0 → ∀ A η (φ : Fam ka K (k + 1) → Om), φ ≠ 0 → Dat F {F.v, x} A η φ → ∃ n d : Polynomial Om, n ≠ 0 ∧ d ≠ 0 ∧
  (x = F.v → n = 1 ∧ d = 1) ∧ LFunctionFunctionalEquation F k x (insert x F.T) A (chS F.pi F.ch) η ε n d ∧ LFunctionFunctionalEquation F k x (insert x F.T) A (w.mul (chS F.pi F.ch)) η c n d
def CoprimeFunctionalEquationStep := ForAllCharacterFrames fun _ _ _ _ _ _ _ F k => ∀ w, Nat.Coprime F.v.deg (k + 1) → HasRankAndHeckeDeterminant F (k + 2) w → FunctionalEquationHypothesis₂ F w k → UV F (w.mul (chS F.pi F.ch)) k
end PadicSections.G.FunctionFieldLanglands.Cv
