import Gln.ArtinConjecture.AllFields.Lifts.TameLevel.Control.ContractingHeckeOperators
import Gln.ArtinConjecture.AllFields.Lifts.TameLevel.Control.Levels
import Gln.ArtinConjecture.AllFields.Lifts.TameLevel.OrdinaryHomologyDefs
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.TameLevel.TameControl
open Top Top.InductionDescent₂ Classicality₂ Classicality₂.ClassicalControl
open ArtinAllFieldsLemmas.TriangularLevelData (IsCongruentOneModPrimePower)
open ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups (lowerUnitriangular)
open MulAction
variable {K : Type} [Field K] [NumberField K] {p N b : ℕ} {v : Pl K} {x : GL (Fin N) (Fv K v)} {t : Fin N → (Fv K v)ˣ}

theorem it_mem_big : x ∈ big N b v → it x ∈ big N b v := fun ⟨t, h, m⟩ => ⟨t⁻¹, by simpa, by
  rw [map_inv, ← it_diag_eq_inv, ← map_mul]
  exact mem_principalCongruenceSubgroup_iff₃.2 fun i j => by simp only [eq_comm (a := i)]; exact mem_principalCongruenceSubgroup_iff₃.1 (inv_mem m) j i⟩

theorem finite_of_open {J : Subgroup (GL (Fin N) (Fv K v))} (o : IsOpen (J : Set (GL (Fin N) (Fv K v)))) (le : J ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (x : _ ⧸ J) : (orbit J x).Finite := by
  have := QuotientGroup.discreteTopology o
  exact (SymplecticTransfer.integralGLSubgroup_compact.image (f := fun g : GL (Fin N) (Fv K v) => g • x) (by fun_prop)).finite_of_discrete.subset fun _ ⟨j, e⟩ => ⟨j, le j.2, e⟩

theorem open_big : IsOpen (big N b v : Set (GL (Fin N) (Fv K v))) := Subgroup.isOpen_mono principal_le_big isOpen_principal₂

theorem mem_up : x ∈ upU ↔ it x ∈ lowerUnitriangular _ N := Subgroup.mem_comap

theorem pos_low (h : Antitone fun i => ‖(t i).1‖) : Pos (big N b v) (lowerUnitriangular _ N) (Loc.diag t) := by
  have con {t : Fin N → (Fv K v)ˣ} {x} (m : x ∈ big N b v) (h : ∀ i j, x.1 i j ≠ 0 → ‖(t i).1‖ ≤ ‖(t j).1‖) : Loc.diag t * x * (Loc.diag t)⁻¹ ∈ big N b v := by
    obtain ⟨s, hs, m⟩ := m
    have := diag_conj_mem_principal m (t := t) (by simpa [val_diag] using h)
    exact ⟨s, hs, by simpa only [mul_assoc, ← map_inv, ← map_mul, mul_comm s] using this⟩
  refine ⟨⟨fun n => ?_, fun n m l => con m fun i j ne => h (not_lt.1 (mt (l.1 i j) ne))⟩, fun j m => ?_, finite_of_open open_big big_le _⟩
  · simpa only [mem_up, map_mul, map_inv, it_diag_eq_inv, invTranspose_invTranspose₁₁, inv_inv] using diag_conj_mem_upU_iff t⁻¹ (it n)
  obtain ⟨L, l, D, d, U, u, rfl⟩ := exists_ldu_decomposition_of_mem_big m
  refine ⟨L, ⟨principal_le_big l.2, l.1⟩, ?_⟩
  simpa [mul_assoc] using mul_mem (con (t := t⁻¹) d.2 fun i j ne => by rw [of_not_not (mt (mem_diag.1 d.1 (i := i) (j := j)) ne)])
    (con (t := t⁻¹) (principal_le_big u.2) fun i j ne => by simpa [inv_le_inv₀] using h (a := i) (b := j) (not_lt.1 fun l => ne ((mem_upperUnipotent_iff₂.1 u.1).1 l)))

theorem pos_up (h : Antitone fun i => ‖(t i).1‖) : Pos (big N b v) upU (Loc.diag t)⁻¹ := by
  have P := pos_low (b := b) h
  refine ⟨⟨fun n => by simpa using diag_conj_mem_upU_iff t⁻¹ n, fun n m u => by simpa [it_diag_eq_inv, invTranspose_invTranspose₁₁] using it_mem_big (P.con _ (it_mem_big m) (mem_up.1 u))⟩, fun j m => ?_, finite_of_open open_big big_le _⟩
  obtain ⟨n, m, e⟩ := P.fac _ (it_mem_big m)
  exact ⟨it n, Subgroup.mem_inf.2 ⟨it_mem_big m.1, by rw [mem_up, invTranspose_invTranspose₁₁]; exact m.2⟩, by simpa [it_diag_eq_inv, invTranspose_invTranspose₁₁] using it_mem_big e⟩

def tail (v : Pl K) (i : Fin N) : Fin N → (Fv K v)ˣ := ∏ j ∈ Finset.Ici i, Pi.mulSingle j (heckeUniformizer v)

theorem tail_apply (i j : Fin N) : tail v i j = if i ≤ j then heckeUniformizer v else 1 := by simp [tail]

theorem anti_tail (v : Pl K) (i : Fin N) : Antitone fun j => ‖(tail v i j).1‖ := fun j l le => by
  simp only [tail_apply]; split_ifs with a c c
  exacts [le_rfl, (Classical.epsilon_spec (Loc.exists_isUniformizer v)).1.le.trans norm_one.ge, (a (c.trans le)).elim, le_rfl]

def IsEig {Y : Type} [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ (GL (Fin N) (Fv K v)) Y) (c : Fin N → ℂ) : Prop :=
  ∃ b, ∃ y ≠ 0, (∀ k ∈ big N b v, π k y = y) ∧ ∀ i, hs (big N b v) (Loc.diag (tail v i)) (π · y) = (∏ j ∈ Finset.Ici i, c j) • y

end ArtinAllFields.GaloisLifts.TameLevel.TameControl
