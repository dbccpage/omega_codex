import Mathlib

noncomputable section

namespace PadicSections
namespace G

variable {A T Ω : Type} [CommRing A] [CommRing T] [CommRing Ω]

def PairListValue (iA : A →+* Ω) (iT : T →+* Ω) (l : List (A × T)) : Ω :=
  (l.map fun p => iA p.1 * iT p.2).sum

def PairListMul (l m : List (A × T)) : List (A × T) :=
  l.flatMap fun p => m.map fun q => (p.1 * q.1, p.2 * q.2)

def PairListNeg (l : List (A × T)) : List (A × T) :=
  l.map fun p => (-p.1, p.2)

variable (iA : A →+* Ω) (iT : T →+* Ω)

@[simp] theorem pairListValue_nil : PairListValue iA iT [] = 0 := by simp [PairListValue]

@[simp] theorem pairListValue_cons (p : A × T) (l : List (A × T)) :
    PairListValue iA iT (p :: l) = iA p.1 * iT p.2 + PairListValue iA iT l := by
  simp [PairListValue]

@[simp] theorem pairListValue_append (l m : List (A × T)) :
    PairListValue iA iT (l ++ m) = PairListValue iA iT l + PairListValue iA iT m := by
  simp [PairListValue]

theorem pairListValue_single (a : A) (t : T) : PairListValue iA iT [(a, t)] = iA a * iT t := by
  simp

theorem pairListValue_neg (l : List (A × T)) : PairListValue iA iT (PairListNeg l) = - PairListValue iA iT l := by
  induction l with
  | nil => simp [PairListNeg]
  | cons p l ih =>
    simp only [PairListNeg, List.map_cons, pairListValue_cons, map_neg] at ih ⊢
    rw [ih]; ring

theorem pairListValue_smul (p : A × T) (m : List (A × T)) :
    PairListValue iA iT (m.map fun q => (p.1 * q.1, p.2 * q.2)) = iA p.1 * iT p.2 * PairListValue iA iT m := by
  induction m with
  | nil => simp
  | cons q m ih =>
    simp only [List.map_cons, pairListValue_cons, map_mul] at ih ⊢
    rw [ih]; ring

theorem pairListValue_mul (l m : List (A × T)) :
    PairListValue iA iT (PairListMul l m) = PairListValue iA iT l * PairListValue iA iT m := by
  induction l with
  | nil => simp [PairListMul]
  | cons p l ih =>
    simp only [PairListMul, List.flatMap_cons, pairListValue_append, pairListValue_cons] at ih ⊢
    rw [pairListValue_smul, ih]; ring

theorem pairListValue_one : PairListValue iA iT [(1, 1)] = 1 := by simp

theorem pairListValue_map (si : A →+* A) (h : T →+* T) (l : List (A × T)) :
    PairListValue iA iT (l.map fun p => (si p.1, h p.2)) = PairListValue (iA.comp si) (iT.comp h) l := by
  simp [PairListValue, Function.comp_def]

end G
end PadicSections
