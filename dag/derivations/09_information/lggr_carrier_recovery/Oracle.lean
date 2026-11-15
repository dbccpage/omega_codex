import CarrierRecovery
namespace LggrCarrierOracle
open LggrCarrierRecovery

def bit (m k : Nat) : Bool := (m / 2^k) % 2 == 1
def mapBool (m : Nat) (b : Bool) : Bool := bit m (if b then 1 else 0)
def trace (i : Nat) : PaperAE004.Composed Bool Bool := ⟨bit i 0, bit i 1⟩
def index (c : PaperAE004.Composed Bool Bool) : Nat := (if c.g1 then 1 else 0) + (if c.g2 then 2 else 0)
def global (m : Nat) (c : PaperAE004.Composed Bool Bool) := bit m (index c)
def flag (b : Bool) : Nat := if b then 1 else 0

def pairs : IO Unit := do
  for p in List.range 4 do
    for q in List.range 4 do
      for a in List.range 4 do
        for b in List.range 4 do
          for g in List.range 16 do
            for i in List.range 4 do
              for j in List.range 4 do
                let x := trace i
                let y := trace j
                let px := PaperAE004.jointCarrier (mapBool p) (mapBool q) x
                let py := PaperAE004.jointCarrier (mapBool p) (mapBool q) y
                let same := px == py
                let green := mapBool a px.1 && mapBool b px.2
                let mixed := global g x != global g y
                let sx := PaperAE004.deltaComposed (mapBool p) (mapBool q) (mapBool a) (mapBool b) (global g) x
                let sy := PaperAE004.deltaComposed (mapBool p) (mapBool q) (mapBool a) (mapBool b) (global g) y
                let ox := WitnessedDifference.EvaluatorGluingDefect.deltaC (mapBool p) (mapBool q) (mapBool a) (mapBool b) (fun d => global g (fromOmega d)) (toOmega x)
                let oy := WitnessedDifference.EvaluatorGluingDefect.deltaC (mapBool p) (mapBool q) (mapBool a) (mapBool b) (fun d => global g (fromOmega d)) (toOmega y)
                let lx := PaperAE004.localProductComposed (mapBool p) (mapBool q) (mapBool a) (mapBool b) x
                let ly := PaperAE004.localProductComposed (mapBool p) (mapBool q) (mapBool a) (mapBool b) y
                IO.println s!"P {p} {q} {a} {b} {g} {i} {j} {flag same} {flag green} {flag mixed} {sx} {sy} {ox} {oy} {lx} {ly} {flag (global g x)} {flag (global g y)}"

def ceilings : IO Unit := do
  for p in List.range 4 do
    for e in List.range 4 do
      for t in List.range 4 do
        for i in [false,true] do
          for j in [false,true] do
            IO.println s!"C {p} {e} {t} {flag i} {flag j} {flag (mapBool p i == mapBool p j)} {flag (PaperAE004.inducedEvaluator (mapBool p) (mapBool e) i)} {flag (PaperAE004.inducedEvaluator (mapBool p) (mapBool e) j)} {flag (mapBool t i)} {flag (mapBool t j)}"

def packetReadout (m : Nat) (pair : Bool × Bool) : Bool := bit m ((if pair.1 then 1 else 0)+(if pair.2 then 2 else 0))

def quotientFactors : IO Unit := do
  for p in List.range 4 do
    for q in List.range 4 do
      for a in List.range 4 do
        for b in List.range 4 do
          for g in List.range 16 do
            let globalOn := fun c : PaperAE004.Composed Bool Bool => packetReadout g (PaperAE004.jointCarrier (mapBool p) (mapBool q) c)
            let invariant : (PaperAE004.jointCarrierPD (mapBool p) (mapBool q)).InvariantCongruent globalOn :=
              fun _ _ same => congrArg (packetReadout g) same
            let factor := diagnosticFactor (mapBool p) (mapBool q) (mapBool a) (mapBool b) globalOn invariant
            for i in List.range 4 do
              let result := factor ((PaperAE004.jointCarrierPD (mapBool p) (mapBool q)).classOf (trace i))
              IO.println s!"Q {p} {q} {a} {b} {g} {i} {result.1} {flag result.2}"

#eval pairs
#eval ceilings
#eval quotientFactors
end LggrCarrierOracle
