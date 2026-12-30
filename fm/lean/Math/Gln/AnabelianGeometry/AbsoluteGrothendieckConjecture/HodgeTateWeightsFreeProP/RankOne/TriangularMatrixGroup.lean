import Mathlib

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

def triangularMatrixGroup (R μ : Type*) [CommRing R] [CommGroup μ] (_u : μ →* R) : Type _ := R × μ × R × R

namespace triangularMatrixGroup

variable {R μ : Type*} [CommRing R] [CommGroup μ] {u : μ →* R}

def ea (m : triangularMatrixGroup R μ u) : R := m.1
def ez (m : triangularMatrixGroup R μ u) : μ := m.2.1
def eb (m : triangularMatrixGroup R μ u) : R := m.2.2.1
def ed (m : triangularMatrixGroup R μ u) : R := m.2.2.2

def mk (a : R) (z : μ) (b d : R) : triangularMatrixGroup R μ u := (a, z, b, d)

theorem ext' {m n : triangularMatrixGroup R μ u} (h1 : m.ea = n.ea) (h2 : m.ez = n.ez) (h3 : m.eb = n.eb)
    (h4 : m.ed = n.ed) : m = n := by
  obtain ⟨a, z, b, d⟩ := m
  obtain ⟨a', z', b', d'⟩ := n
  simp only [ea, ez, eb, ed] at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

instance instMul : Mul (triangularMatrixGroup R μ u) where
  mul m n := mk (n.ea + m.ea * u n.ez) (m.ez * n.ez) (m.eb + n.eb + m.ea * n.ed)
    (m.ed + u m.ez * n.ed)

instance instOne : One (triangularMatrixGroup R μ u) where
  one := mk 0 1 0 0

instance instInv : Inv (triangularMatrixGroup R μ u) where
  inv m := mk (-(m.ea * u m.ez⁻¹)) m.ez⁻¹ (-m.eb + m.ea * u m.ez⁻¹ * m.ed) (-(u m.ez⁻¹ * m.ed))

@[simp] theorem mk_entryA (a : R) (z : μ) (b d : R) : (mk a z b d : triangularMatrixGroup R μ u).ea = a := rfl
@[simp] theorem mk_entryZ (a : R) (z : μ) (b d : R) : (mk a z b d : triangularMatrixGroup R μ u).ez = z := rfl
@[simp] theorem mk_entryB (a : R) (z : μ) (b d : R) : (mk a z b d : triangularMatrixGroup R μ u).eb = b := rfl
@[simp] theorem mk_entryD (a : R) (z : μ) (b d : R) : (mk a z b d : triangularMatrixGroup R μ u).ed = d := rfl

@[simp] theorem mul_entryA (m n : triangularMatrixGroup R μ u) : (m * n).ea = n.ea + m.ea * u n.ez := rfl
@[simp] theorem mul_entryZ (m n : triangularMatrixGroup R μ u) : (m * n).ez = m.ez * n.ez := rfl
@[simp] theorem mul_entryB (m n : triangularMatrixGroup R μ u) : (m * n).eb = m.eb + n.eb + m.ea * n.ed := rfl
@[simp] theorem mul_entryD (m n : triangularMatrixGroup R μ u) : (m * n).ed = m.ed + u m.ez * n.ed := rfl
@[simp] theorem one_entryA : (1 : triangularMatrixGroup R μ u).ea = 0 := rfl
@[simp] theorem one_entryZ : (1 : triangularMatrixGroup R μ u).ez = 1 := rfl
@[simp] theorem one_entryB : (1 : triangularMatrixGroup R μ u).eb = 0 := rfl
@[simp] theorem one_entryD : (1 : triangularMatrixGroup R μ u).ed = 0 := rfl
@[simp] theorem inv_entryA (m : triangularMatrixGroup R μ u) : m⁻¹.ea = -(m.ea * u m.ez⁻¹) := rfl
@[simp] theorem inv_entryZ (m : triangularMatrixGroup R μ u) : m⁻¹.ez = m.ez⁻¹ := rfl
@[simp] theorem inv_entryB (m : triangularMatrixGroup R μ u) : m⁻¹.eb = -m.eb + m.ea * u m.ez⁻¹ * m.ed := rfl
@[simp] theorem inv_entryD (m : triangularMatrixGroup R μ u) : m⁻¹.ed = -(u m.ez⁻¹ * m.ed) := rfl

instance instGroup : Group (triangularMatrixGroup R μ u) :=
  Group.ofLeftAxioms
    (fun m n k => by
      refine ext' ?_ ?_ ?_ ?_ <;> simp only [mul_entryA, mul_entryZ, mul_entryB, mul_entryD, map_mul] <;>
        first | ring1 | exact mul_assoc _ _ _)
    (fun m => by
      refine ext' ?_ ?_ ?_ ?_ <;> simp only [mul_entryA, mul_entryZ, mul_entryB, mul_entryD, one_entryA, one_entryZ,
        one_entryB, one_entryD, map_one] <;> first | ring1 | exact one_mul _)
    (fun m => by
      have h : u m.ez⁻¹ * u m.ez = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      refine ext' ?_ ?_ ?_ ?_ <;> simp only [mul_entryA, mul_entryZ, mul_entryB, mul_entryD, inv_entryA, inv_entryZ,
        inv_entryB, inv_entryD, one_entryA, one_entryZ, one_entryB, one_entryD] <;>
        first | exact inv_mul_cancel _ | ring1 | linear_combination m.ea * h |
          linear_combination (-m.ea) * h)

def zHom : triangularMatrixGroup R μ u →* μ where
  toFun := ez
  map_one' := rfl
  map_mul' _ _ := rfl

def map {S : Type*} [CommRing S] {v : μ →* S} (f : R →+* S) (hf : ∀ z, f (u z) = v z) :
    triangularMatrixGroup R μ u →* triangularMatrixGroup S μ v where
  toFun m := mk (f m.ea) m.ez (f m.eb) (f m.ed)
  map_one' := by refine ext' ?_ ?_ ?_ ?_ <;> simp
  map_mul' m n := by
    refine ext' ?_ ?_ ?_ ?_ <;> simp [hf]

@[simp] theorem map_entryA {S : Type*} [CommRing S] {v : μ →* S} (f : R →+* S)
    (hf : ∀ z, f (u z) = v z) (m : triangularMatrixGroup R μ u) : (map f hf m).ea = f m.ea := rfl
@[simp] theorem map_entryZ {S : Type*} [CommRing S] {v : μ →* S} (f : R →+* S)
    (hf : ∀ z, f (u z) = v z) (m : triangularMatrixGroup R μ u) : (map f hf m).ez = m.ez := rfl
@[simp] theorem map_componentB {S : Type*} [CommRing S] {v : μ →* S} (f : R →+* S)
    (hf : ∀ z, f (u z) = v z) (m : triangularMatrixGroup R μ u) : (map f hf m).eb = f m.eb := rfl
@[simp] theorem map_entryD {S : Type*} [CommRing S] {v : μ →* S} (f : R →+* S)
    (hf : ∀ z, f (u z) = v z) (m : triangularMatrixGroup R μ u) : (map f hf m).ed = f m.ed := rfl

instance instFinite [Finite R] [Finite μ] : Finite (triangularMatrixGroup R μ u) :=
  inferInstanceAs (Finite (R × μ × R × R))

theorem isPGroup (p : ℕ) [Fact p.Prime] [Finite R] [Finite μ] (i : ℕ) (hR : Nat.card R = p ^ i)
    (hμ : IsPGroup p μ) : IsPGroup p (triangularMatrixGroup R μ u) := by
  obtain ⟨j, hj⟩ := (IsPGroup.iff_card).mp hμ
  refine (IsPGroup.iff_card).mpr ⟨i + (j + (i + i)), ?_⟩
  change Nat.card (R × μ × R × R) = _
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, hR, hj, pow_add, pow_add, pow_add]

end triangularMatrixGroup

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
