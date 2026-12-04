namespace SubgroupCertificates

-- F₇ is presented by F₇[X]/(X). Inputs below are the six nonzero residues.
def power (g x : Nat) := g ^ x % 7

def logOK (g h x : Nat) : Bool :=
  x < 6 && power g x == h

def outsideOK (g h e : Nat) : Bool :=
  1 ≤ e && e ≤ 6 && power g e == 1 && power h e != 1

def inputs := [1,2,3,4,5,6]

theorem both_verdicts_cover_the_field :
    inputs.all (fun g => inputs.all (fun h =>
      ((List.range 6).any (logOK g h)) != (inputs.any (outsideOK g h)))) = true := by decide

theorem same_base_opposite_answers :
    logOK 2 4 2 = true ∧ outsideOK 2 4 3 = false ∧
    logOK 2 3 2 = false ∧ outsideOK 2 3 3 = true := by decide

theorem output_range_matters :
    power 2 6 = 1 ∧ logOK 2 1 6 = false ∧ outsideOK 2 3 9 = false := by decide

#print axioms both_verdicts_cover_the_field
#print axioms same_base_opposite_answers
#print axioms output_range_matters

end SubgroupCertificates
