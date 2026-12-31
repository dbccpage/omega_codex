import Gln.Functoriality.Statements.RealGroups.StandardModuleMaps.Invariants
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.StandardModuleInvariants
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
variable {n : ℕ}
def rightTranslationOn (P : Submodule ℂ (Fn n)) (gk : IsGK P) (k : G ℝ n) (hk : k ∈ MaximalCompactGL ℝ n) : P →ₗ[ℂ] P where
  toFun f := ⟨rt k f.1, (gk f.1 f.2).2.2.1 k hk⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def lieDerivativeOn (P : Submodule ℂ (Fn n)) (gk : IsGK P) (Y : MM n) : P →ₗ[ℂ] P where
  toFun f := ⟨lD Y f.1, (gk f.1 f.2).2.2.2 Y⟩
  map_add' f h := Subtype.ext (funext fun g => lD_eq_of_hasDerivAt ((hasDerivAt_lD_of_smoothG (gk f.1 f.2).1 Y g).add (hasDerivAt_lD_of_smoothG (gk h.1 h.2).1 Y g)))
  map_smul' c f := Subtype.ext (funext fun g => lD_eq_of_hasDerivAt ((hasDerivAt_lD_of_smoothG (gk f.1 f.2).1 Y g).const_mul c))
variable (P N : Submodule ℂ (Fn n)) (gk : IsGK P) (gN : IsGK N)
open Classical in
def quotientCompactAction (k : G ℝ n) : (P ⧸ N.comap P.subtype) →ₗ[ℂ] (P ⧸ N.comap P.subtype) :=
  if hk : k ∈ MaximalCompactGL ℝ n then (N.comap P.subtype).mapQ (N.comap P.subtype) (rightTranslationOn P gk k hk)
    (fun x hx => (gN x.1 hx).2.2.1 k hk) else 0
def dQ (Y : MM n) : (P ⧸ N.comap P.subtype) →ₗ[ℂ] (P ⧸ N.comap P.subtype) :=
  (N.comap P.subtype).mapQ (N.comap P.subtype) (lieDerivativeOn P gk Y) (fun x hx => (gN x.1 hx).2.2.2 Y)
theorem quotientCompactAction_mk {k : G ℝ n} (hk : k ∈ MaximalCompactGL ℝ n) (x : P) :
    quotientCompactAction P N gk gN k ((N.comap P.subtype).mkQ x) = (N.comap P.subtype).mkQ (rightTranslationOn P gk k hk x) := by
  simp only [quotientCompactAction, dif_pos hk]; rfl
theorem dQ_mkQ (Y : MM n) (x : P) :
    dQ P N gk gN Y ((N.comap P.subtype).mkQ x) = (N.comap P.subtype).mkQ (lieDerivativeOn P gk Y x) := rfl
theorem mk_eq {x y : P} (h : (N.comap P.subtype).mkQ x = (N.comap P.subtype).mkQ y) : x.1 - y.1 ∈ N :=
  (Submodule.Quotient.eq (N.comap P.subtype)).1 h
end InducedModule.StandardModuleInvariants
