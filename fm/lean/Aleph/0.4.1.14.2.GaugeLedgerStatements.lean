import Aleph.«0.4.1.14.0.Undischarged»
import Aleph.«0.4.1.12.2.CycleQuotient»

/-!
# Ledger statements for GS-000, GS-001, and GS-002 that the finite cores do not already state

The proved finite cores stay in `CoordinateWiseGauge`, `SignedCoordinateGauge`,
`OrbitWeights`, `GaugeCountermodels`, `MCompatibleGauge`, and the `0.4.1.12.*`
modules. This file names the remaining ledger rows: definitions, open
candidates, cited standard facts, scope fences, packaging ids, and withdrawn
rows. Nothing here upgrades an open or withdrawn row to a theorem.

AuthorityEffect: None.
-/

namespace Aleph.Discovery

open Aleph.CycleQuotient

/-! ## GS-000 definitions and open rows -/

/-- GS-000 C2. Finite reading of the cochain space `C¹ = ⊕_e ℤ^k`. -/
def gs000_c2_cochain (E : Type) (k : Nat) : Type :=
  E → Fin k → Int

/-- GS-000 C3. Edge locality: the diagnostic is a sum of per-coordinate terms. -/
def gs000_c3_edgeLocal {n : Nat} (J : (Fin n → Int) → Int) : Prop :=
  ∃ ν : Fin n → Int → Int, ∀ ω, J ω = finSum (fun i => ν i (ω i))

/-- GS-000 C12b. The `0 < p < 1` power-gauge candidate is open.
`IsPower p j` is the manuscript's power formula, supplied rather than constructed. -/
def gs000_c12b_open (IsPower : Rat → (Int × Int → Int) → Prop) :
    Undischarged
      (∀ p : Rat, 0 < p → p < 1 → ∀ j : Int × Int → Int, IsPower p j →
        (∀ a b, j (a, b) = j (b, a)) ∧
        (∀ a b, j (a, b) = j (a, 0) + j (0, b)) ∧
        (∀ a b c d, j (a + c, b + d) ≤ j (a, b) + j (c, d)) ∧
        (∀ a b, 0 ≤ j (a, b)) ∧
        j (0, 0) = 0 ∧
        ¬ ∀ (c a b : Int), j (c * a, c * b) = j (a, b)) :=
  undischarged _

/-- GS-000 C13. Cross-graph comparison of one weight profile is not verified. -/
def gs000_c13_open :
    Undischarged
      (∀ (w : Fin 2 → Nat) (x y : Fin 2 → Int)
        (transport : (Fin 2 → Int) → (Fin 2 → Int)),
        (∀ i, w i * (x i).natAbs = w i * ((transport y) i).natAbs) →
        ∀ i, (x i).natAbs = ((transport y) i).natAbs) :=
  undischarged _

/-- GS-000 C17. No bridge from coordinate-additivity failure to a PCC obstruction is claimed. -/
def gs000_c17_open : OpenSentence
    "Coordinate-additivity failures imply PCC returning obstructions only after a separate bridge, which is not supplied" :=
  ⟨()⟩

/-- GS-000 packaging id. Open, not a theorem. -/
def gs000_packaging : PackagingOnly "GS-000" :=
  ⟨()⟩

/-! ## GS-001 definitions, cited facts, conjecture, scope -/

/-- GS-001 claim 2. Finite direct sum of edge stalks. -/
def gs001_claim2_cochain (E : Type) (F : E → Type) : Type :=
  ∀ e : E, F e

/-- GS-001 claim 2b. Cat_Res identity and associativity are not claimed. -/
def gs001_claim2b_scope :
    Undischarged
      (¬ ∀ (obj : Type) (hom : obj → obj → Type)
          (comp : ∀ {a b c}, hom a b → hom b c → hom a c)
          (id : ∀ a, hom a a),
          (∀ a b (f : hom a b), comp (id a) f = f) ∧
          (∀ a b c d (f : hom a b) (g : hom b c) (h : hom c d),
            comp (comp f g) h = comp f (comp g h))) :=
  undischarged _

/-- GS-001 claim 4. A gauge and the body it cuts out correspond.
Cited convex-body recovery is not constructed. -/
def gs001_claim4_minkowski :
    Undischarged
      (∀ j : Int × Int → Int,
        (∀ a b, 0 ≤ j (a, b)) →
        (∀ a b, j (a, b) = 0 ↔ a = 0 ∧ b = 0) →
        (∀ a b c d, j (a + c, b + d) ≤ j (a, b) + j (c, d)) →
        (∀ (c a b : Int), j (c * a, c * b) = c.natAbs * j (a, b)) →
        ∃ body : Int × Int → Prop,
          (∀ a b, body (a, b) ↔ j (a, b) ≤ 1) ∧
          (∀ a b, body (a, b) → body (-a, -b)) ∧
          body (0, 0)) :=
  undischarged _

/-- GS-001 claim 7 and GS-002 C6. A finite signed-permutation average is invariant.
The compact-group integral is not constructed. -/
def gs001_claim7_haar :
    Undischarged
      (∀ j : Int × Int → Int, ∃ jG : Int × Int → Int,
        (∀ a b, jG (a, b) = jG (b, a)) ∧
        (∀ a b, jG (-a, b) = jG (a, b)) ∧
        (∀ a b, jG (a, -b) = jG (a, b)) ∧
        (∀ a b, j (a, b) ≤ jG (a, b))) :=
  undischarged _

/-- GS-001 claim 13. Singular values determine a two-sided unitarily invariant gauge. Cited. -/
def gs001_claim13_singular :
    Undischarged
      (∀ (gauge : Int × Int → Int) (singular : Int × Int → Int × Int),
        (∀ a b, gauge (a, b) = gauge (singular (a, b))) →
        ∀ a b c d, singular (a, b) = singular (c, d) → gauge (a, b) = gauge (c, d)) :=
  undischarged _

/-- GS-001 claim 22. The additive edge sum is the contractive coproduct. Cited. -/
def gs001_claim22_coproduct :
    Undischarged
      (∀ (n : Nat) (block : Fin n → Int → Int) (bound : Fin n → Int),
        (∀ i x, 0 ≤ block i x) →
        (∀ i (x : Int), block i x ≤ bound i * x.natAbs) →
        ∀ x : Fin n → Int,
          Fin.foldr n (fun i acc => acc + block i (x i)) 0 ≤
            Fin.foldr n (fun i acc => acc + bound i * ((x i).natAbs : Int)) 0) :=
  undischarged _

/-- GS-001 claim 23. Reflective completion is congruence-complete. -/
def gs001_claim23_conjecture : OpenSentence
    "Reflective completion is congruence-complete" :=
  ⟨()⟩

/-- GS-001 claim 24. Observer passivity constrains downstream quotients. Imported scope fence. -/
def gs001_claim24_scope : ScopeFence
    "Observer passivity constrains downstream quotients and is not derived here" :=
  ⟨()⟩

/-- GS-001 claim 25. The regime tuple is an admitted input, not a derived object. -/
def gs001_claim25_regime (E : Type) (F : E → Type) (_norm : ∀ e, F e → Int) : Type :=
  ∀ e, F e

/-- GS-001 packaging id. -/
def gs001_packaging : PackagingOnly "GS-001" :=
  ⟨()⟩

/-! ## GS-002 imported, interpretive, conjecture, withdrawn, packaging -/

/-- GS-002 C6. Same finite signed-permutation average as GS-001 claim 7. -/
def gs002_c6_haar : Undischarged
    (∀ j : Int × Int → Int, ∃ jG : Int × Int → Int,
      (∀ a b, jG (a, b) = jG (b, a)) ∧
      (∀ a b, jG (-a, b) = jG (a, b)) ∧
      (∀ a b, jG (a, -b) = jG (a, b)) ∧
      (∀ a b, j (a, b) ≤ jG (a, b))) :=
  gs001_claim7_haar

/-- GS-002 C7. The balanced hull of a finite orbit is a gauge body. Standard support. -/
def gs002_c7_orbitBody :
    Undischarged
      (∀ (seed : Int × Int → Prop) (orbit : Int × Int → Prop),
        (∀ a b, seed (a, b) → orbit (a, b) ∧ orbit (-a, -b) ∧ orbit (b, a)) →
        ∃ j : Int × Int → Int,
          ∀ a b, orbit (a, b) → j (a, b) ≤ 1) :=
  undischarged _

/-- GS-002 C11. Flat primal quotient cost is the infimum of positive-weight repairs. -/
def gs002_c11_primalQuotient
    {E : Type} (cost : (E → Int) → Int) (repairs : (E → Int) → (E → Int) → Prop) : Prop :=
  ∀ ω, ∃ θ, repairs ω θ ∧ ∀ θ', repairs ω θ' → cost θ ≤ cost θ'

/-- GS-002 C19. Observer passivity and network or sheaf wording are interpretive. -/
def gs002_c19_interpretive : ScopeFence
    "Observer passivity and sheaf wording do not identify a transported adjoint with a divergence" :=
  ⟨()⟩

/-- GS-002 C20. The same reflective-completion conjecture as GS-001 claim 23. -/
def gs002_c20_conjecture : OpenSentence
    "Reflective completion is congruence-complete" :=
  gs001_claim23_conjecture

/-- GS-002 C21. A declared Euclidean squared length is invariant under an integer rotation of determinant 1. -/
def gs002_c21_euclideanImport :
    Undischarged
      (∀ (a b x y : Int), a * a + b * b = 1 →
        (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y) =
          x * x + y * y) :=
  undischarged _

/-- GS-002 C22. A real square root of 2 is not a rational. Imported. -/
def gs002_c22_continuumImport :
    Undischarged (¬ ∃ q : Rat, q * q = 2) :=
  undischarged _

/-- GS-002 C23. Applied vocabulary is not a detector or dynamics theorem. -/
def gs002_c23_scope : ScopeFence
    "Strain, sensor, and rotation name no physical detector or dynamics result" :=
  ⟨()⟩

/-- GS-002 C24. Packaging mints no semantic authority. -/
def gs002_c24_noAuthority : ScopeFence
    "Evidence does not mint semantic or publication authority" :=
  ⟨()⟩

/-- GS-002 C25. Historical non-Abelian holonomy inequality. Withdrawn. -/
def gs002_c25_withdrawn :
    WithdrawnClaim "C25 non-Abelian holonomy obstruction inequality" :=
  ⟨()⟩

/-- GS-002 C26. Historical extreme-weight stability theorem. Withdrawn. -/
def gs002_c26_withdrawn :
    WithdrawnClaim "C26 unqualified extreme-weight numerical stability" :=
  ⟨()⟩

/-- GS-002 C27. Historical McLachlan trace-norm extension. Withdrawn. -/
def gs002_c27_withdrawn :
    WithdrawnClaim "C27 McLachlan trace-norm projection extension" :=
  ⟨()⟩

def gs002_packaging : PackagingOnly "GS-002" :=
  ⟨()⟩

def gs002_p003c1_packaging : PackagingOnly "P003-C1" :=
  ⟨()⟩

def gs002_utf8_packaging : PackagingOnly "UTF-8-clean" :=
  ⟨()⟩

end Aleph.Discovery
