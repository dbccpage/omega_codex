namespace PairMarginals

structure Table where
  zz : Nat
  zo : Nat
  oz : Nat
  oo : Nat
  deriving DecidableEq

def marginals (t : Table) : (Nat × Nat) × (Nat × Nat) :=
  ((t.zz + t.zo, t.oz + t.oo), (t.zz + t.oz, t.zo + t.oo))

def equalCount (t : Table) : Nat := t.zz + t.oo

def coupling (d k : Nat) : Table := ⟨k, d - k, d - k, k⟩

-- The four counts are scaled by a common total 2d.
theorem fair_iff (t : Table) (d : Nat) :
    marginals t = ((d, d), (d, d)) ↔ t.zz ≤ d ∧ t = coupling d t.zz := by
  cases t with
  | mk a b c e =>
    simp only [marginals, coupling, Prod.mk.injEq, Table.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨by omega, True.intro, by omega, by omega, by omega⟩
    · rintro ⟨bound, _, hb, hc, he⟩
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

theorem coupling_reports (d k : Nat) (bound : k ≤ d) :
    marginals (coupling d k) = ((d, d), (d, d)) := by
  exact (fair_iff _ d).mpr ⟨bound, rfl⟩

theorem equality_distinguishes (d i j : Nat) :
    equalCount (coupling d i) = equalCount (coupling d j) ↔ i = j := by
  constructor
  · intro same
    simp only [coupling, equalCount] at same
    omega
  · intro eq
    exact congrArg (fun k => equalCount (coupling d k)) eq

theorem no_equality_decoder (d : Nat) (positive : 0 < d) :
    ¬ ∃ decode : ((Nat × Nat) × (Nat × Nat)) → Nat,
      ∀ t, marginals t = ((d, d), (d, d)) → decode (marginals t) = equalCount t := by
  rintro ⟨decode, works⟩
  have left := works (coupling d 0) (coupling_reports d 0 (Nat.zero_le _))
  have right := works (coupling d d) (coupling_reports d d (Nat.le_refl _))
  rw [coupling_reports d 0 (Nat.zero_le _)] at left
  rw [coupling_reports d d (Nat.le_refl _)] at right
  simp only [coupling, equalCount] at left right
  omega

end PairMarginals
