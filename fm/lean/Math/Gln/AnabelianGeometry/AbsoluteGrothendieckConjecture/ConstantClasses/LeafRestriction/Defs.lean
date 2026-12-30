import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Substitution

namespace AbsoluteGrothendieck.ConstantClassPlane.Rho
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
noncomputable section

section Gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G K] (S : W4Base p K G)

def leafExpCharacter (c : Fin S.g → K) : Multiplicative (padicRationalSpace p S.h) →* IteratedPowerSeries K where
  toFun a := ex (c 0 * S.be a.toAdd) (∑ l : Fin S.e, c l.succ * S.up l a.toAdd)
  map_one' := by simp [W4Base.be, ex_zero]
  map_mul' a b := by
    rw [← ex_add]
    congr 1
    · simp [W4Base.be, add_mul, Finset.sum_add_distrib, mul_add]
    · simp [mul_add, Finset.sum_add_distrib]

def leafGroupRingToPlane (c : Fin S.g → K) : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+* IteratedPowerSeries K :=
  AddMonoidAlgebra.liftNCRingHom (leafSeriesToPlane S c) (leafExpCharacter S c) (fun _ _ => Commute.all _ _)

theorem span_rel_le_ker_leafGroupRingToPlane (c : Fin S.g → K) : Ideal.span S.rel ≤ RingHom.ker (leafGroupRingToPlane S c) := by
  rw [Ideal.span_le]
  rintro r ⟨t, _, rfl⟩
  show leafGroupRingToPlane S c _ = 0
  rw [map_sub, leafGroupRingToPlane, AddMonoidAlgebra.liftNCRingHom_single, AddMonoidAlgebra.liftNCRingHom_single,
    levelLeafSeriesToPlane_expLin, map_one]
  simp only [leafExpCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, W4Base.lin, Fin.cons_zero, Fin.cons_succ]
  simp [W4Base.be, ex_zero]

def leafRingToPlane (c : Fin S.g → K) : S.Ainf →+* IteratedPowerSeries K :=
  Ideal.Quotient.lift _ (leafGroupRingToPlane S c) fun _ hx => (RingHom.mem_ker).1 (span_rel_le_ker_leafGroupRingToPlane S c hx)

theorem leafRingToPlane_mono (c : Fin S.g → K) (a : padicRationalSpace p S.h) (f : S.PS) :
    leafRingToPlane S c (S.mono a f) = ex (c 0 * S.be a) (∑ l : Fin S.e, c l.succ * S.up l a) * leafSeriesToPlane S c f := by
  unfold W4Base.mono
  rw [leafRingToPlane, Ideal.Quotient.lift_mk, leafGroupRingToPlane, AddMonoidAlgebra.liftNCRingHom_single, mul_comm]
  rfl
end Gen

section Src
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M} (s : Src z)

def firstGaussVariable₂ : s.G.CC := s.G.θ (Fin.castAdd M.e 0)
def transverseGaussVariable (l : Fin s.S.e) : s.G.CC := s.G.θ (Fin.natAdd (M.d + 1) (Fin.cast s.O.he l))
def levelSubstScalar (n : ℕ) : Fin s.S.g → s.G.CC :=
  Fin.cons ((p : s.G.CC) ^ n * firstGaussVariable₂ s) fun l => (p : s.G.CC) ^ n * s.S.vr' l * transverseGaussVariable s l
def rho (n : ℕ) : s.S.Ainf →+* IteratedPowerSeries s.G.CC := leafRingToPlane s.S (levelSubstScalar s n)
def levelLeafSeriesToPlane (n : ℕ) : s.S.PS →+* IteratedPowerSeries s.G.CC := leafSeriesToPlane s.S (levelSubstScalar s n)
def scaledLatticeVector₄ (n : ℕ) (b : M.B) : padicRationalSpace p s.S.h := ((p ^ n : ℕ) : ℚ_[p])⁻¹ • fun i => toV p b (Fin.cast s.O.hh i)
end Src

end
end AbsoluteGrothendieck.ConstantClassPlane.Rho
