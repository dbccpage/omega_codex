import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.FrobeniusEquation
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R n : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
  [Fintype n] [DecidableEq n] {Φ : weil K} {I J : Ivl}

structure Fund (Φ : weil K) (I J : Ivl) : Prop where
  frob : IsFrob Φ
  fst : J.fst = I.fst
  snd : J.snd = I.snd + deg Φ.1

namespace Fund
variable (h : Fund Φ I J) (ρ : ContinuousWeilRep K R n)
include h

omit [FiniteDimensional ℚ_[p] K] in
theorem le : I ≤ J := ⟨h.fst.le, (le_add_of_nonneg_right (Int.cast_pos.2 h.frob.1).le).trans h.snd.ge⟩
omit [FiniteDimensional ℚ_[p] K] in
theorem mem : ∀ s ∈ I, s + deg Φ.1 ∈ J := fun s hs => by
  have : (0 : ℝ) < deg Φ.1 := Int.cast_pos.2 h.frob.1
  exact ⟨by linarith [h.fst, hs.1], by linarith [h.snd, hs.2]⟩

def diff (y : n → Ann p R J) : n → Ann p R I := twA ρ Φ h.mem y - fun i => Ann.res h.le (y i)

def IsPair (c : inertia K → n → Ann p R J) (b : n → Ann p R I) : Prop :=
  c ∈ InertiaCocycles J ρ ∧ ∀ g g' : inertia K, g.1 * Φ.1 = Φ.1 * g'.1 → inertiaCoboundary₃ I ρ b g = twA ρ Φ h.mem (c g') - fun i => Ann.res h.le (c g i)

variable {ρ} {z : weil K → n → Per p R}

open FrobeniusEquationRadii

theorem fits : Fits Φ J I := ⟨(h.mem _ ⟨le_rfl, I.2⟩).1, h.snd.ge⟩

theorem diff_eq_op (y) : h.diff ρ y = op ρ Φ J I h.fits y - op ρ 1 J I (fits_one h.le) y := by rw [op_one]; rfl

theorem isPair (hz : z ∈ Z1 ρ) : h.IsPair ρ (inertiaRestrict₂ J z) fun i => Per.res I (z Φ i) := by
  refine ⟨⟨continuous_periodRestrict.comp (hz.1.comp ofI.continuous), fun v w => by simp [inertiaRestrict_eq, twI, hz.2]⟩, fun g g' e => ?_⟩
  have := congrArg (fun w => rs I (z w)) (show ofI g * Φ = Φ * ofI g' from Subtype.ext e)
  change inertiaCoboundary₃ I ρ (rs I (z Φ)) g = _
  rw [← op_one (ρ := ρ) (fits_one h.le)]
  simp only [hz.2, map_add, inertiaCoboundary_apply, twI, inertiaRestrict_eq, annulusTwist_periodRestrict, op_periodRestrict, tw_one] at this ⊢
  linear_combination this

theorem exists_cocycle {c b} (k : h.IsPair ρ c b) :
    ∃ z ∈ Z1 ρ, ∃ y, inertiaRestrict₂ J z = c + inertiaCoboundary₃ J ρ y ∧ (fun i => Per.res I (z Φ i)) = b + h.diff ρ y := by
  obtain ⟨u, y, e⟩ := mittag (ρ := ρ) (Int.cast_pos.2 h.frob.1) h.fst h.snd h.fits (fits_one h.le) b
  suffices ∃ z ∈ Z1 ρ, inertiaRestrict₂ J z = c + inertiaCoboundary₃ J ρ y ∧ z Φ = u from this.imp fun z k => ⟨k.1, y, k.2.1, by rw [k.2.2, diff_eq_op]; exact e⟩
  have key (g : inertia K) : op ρ Φ J I h.fits ((c + inertiaCoboundary₃ J ρ y) g) - op ρ 1 J I (fits_one h.le) ((c + inertiaCoboundary₃ J ρ y) (cj Φ g)) = inertiaCoboundary₃ I ρ (rs I u) (cj Φ g) := by
    rw [e, map_add, Pi.add_apply (inertiaCoboundary₃ I ρ b), k.2 (cj Φ g) g (by simp [cj]), ← op_one (ρ := ρ) (fits_one h.le), show twA ρ Φ h.mem = op ρ Φ J I h.fits from rfl]
    simp [inertiaCoboundary_apply, inertiaTwist_eq_op, ofInertia_conj]; abel
  have m := add_mem k.1 (inertiaCoboundary_mem_inertiaCocycles y)
  generalize c + inertiaCoboundary₃ J ρ y = c' at key m
  obtain ⟨x, cx, ex⟩ := spread (Int.cast_pos.2 h.frob.1) h.fst h.snd (cjH Φ) m.1 ((cob_mem ρ u).1.comp (ofI.continuous.comp (continuous_inertiaConj₂ (w := Φ))))
    h.fits (fits_one h.le) fun g => (key g).trans (by simp [inertiaCoboundary_apply, twI, cob_apply])
  refine (exists_z1 (ρ := ρ) h.frob cx (fun g g' => periodRestrict_injective J (by simpa [← ex, twI] using m.2 g g')) u fun g => periodRestrict_injective I ?_).imp
    fun z k => ⟨k.1, funext fun g => by rw [inertiaRestrict_eq, k.2.1, ex], k.2.2⟩
  simp only [← ex, map_add, inertiaCoboundary_apply, twI, annulusTwist_periodRestrict, op_periodRestrict, tw_one] at key ⊢
  linear_combination -key g

theorem exists_cob (hz : z ∈ Z1 ρ) {y} (e : inertiaRestrict₂ J z = inertiaCoboundary₃ J ρ y) (e' : (fun i => Per.res I (z Φ i)) = h.diff ρ y) :
    ∃ x, cob ρ x = z ∧ ∀ i, Per.res J (x i) = y i := by
  obtain ⟨x, -, ex⟩ := spread (ρ := ρ) (Int.cast_pos.2 h.frob.1) h.fst h.snd (.refl Unit) (continuous_const (y := y)) (continuous_const (y := z Φ))
    h.fits (fits_one h.le) fun _ => (e'.trans (h.diff_eq_op y)).symm
  obtain rfl := ex ()
  exact ⟨x (), .symm (z1_ext h.frob hz (cob_mem ρ _) (fun g => periodRestrict_injective J ((congrFun e g).trans (by simp [inertiaCoboundary_apply, twI, cob_apply])))
    (periodRestrict_injective I (e'.trans (by simp [diff_eq_op, cob_apply])))), fun _ => rfl⟩

end Fund

end ArtinSoluble.L.Blk
