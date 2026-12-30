import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusRank
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FiniteOverAdjoin

namespace PadicSections.G.Mv.FrobeniusRangeRank

open PadicSections.B

section

variable (E : Type) [Field E] (p : ℕ) [ExpChar E p]

def R (m : ℕ) : Subfield E := (iterateFrobenius E p m).fieldRange

variable {E p}

theorem mem_R {m : ℕ} {y : E} : y ∈ R E p m ↔ ∃ x, x ^ p ^ m = y := by
  simp [R, RingHom.mem_fieldRange, iterateFrobenius_def]

theorem R_le (m : ℕ) : R E p (m + 1) ≤ R E p 1 := by
  intro y hy
  obtain ⟨x, rfl⟩ := mem_R.1 hy
  exact mem_R.2 ⟨x ^ p ^ m, by rw [← pow_mul, pow_one, pow_succ]⟩

noncomputable def fi (m : ℕ) : R E p m ≃+* R E p (m + 1) :=
  RingEquiv.ofBijective
    (((frobenius E p).comp (R E p m).subtype).codRestrict (R E p (m + 1)) (fun y => by
      obtain ⟨x, hx⟩ := mem_R.1 y.2
      exact mem_R.2 ⟨x, by simp [frobenius_def, ← hx, ← pow_mul, pow_succ]⟩))
    ⟨fun a b h => (RingHom.injective _) h, fun y => by
      obtain ⟨x, hx⟩ := mem_R.1 y.2
      refine ⟨⟨x ^ p ^ m, mem_R.2 ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
      simp [frobenius_def, ← hx, ← pow_mul, pow_succ]⟩

noncomputable def fe : E ≃+* R E p 1 :=
  RingEquiv.ofBijective
    ((frobenius E p).codRestrict (R E p 1) (fun x => mem_R.2 ⟨x, by simp [frobenius_def]⟩))
    ⟨fun a b h => (frobenius E p).injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := mem_R.1 y.2
      exact ⟨x, Subtype.ext (by simp [frobenius_def, ← hx])⟩⟩


theorem finrank_powerSubfield_one_le (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra k E] (hp : p.Prime)
    (hE : IsFunField k E) : Module.finrank (R E p 1) E ≤ p := by
  by_cases hfin : FiniteDimensional (R E p 1) E
  · by_contra hlt
    push Not at hlt
    let b := Module.finBasis (R E p 1) E
    let f : Fin (p + 1) → E := fun i => b (Fin.castLE hlt i)
    have hli : LinearIndependent (R E p 1) f :=
      b.linearIndependent.comp _ (Fin.castLE_injective hlt)
    obtain ⟨c, hc0, hc⟩ := PadicSections.Z.frobeniusRankLeImplication_holds.{0} p (PadicSections.Z.finiteOverTranscendentalUnconditional_holds.{0} p) k E hp hE f
    let d : Fin (p + 1) → R E p 1 := fun i => ⟨c i ^ p, mem_R.2 ⟨c i, by rw [pow_one]⟩⟩
    have hd : ∑ i, d i • f i = 0 := by
      rw [← hc]; rfl
    have := (Fintype.linearIndependent_iff.1 hli) d hd
    apply hc0
    funext i
    have h1 : (c i) ^ p = 0 := congrArg Subtype.val (this i)
    exact pow_eq_zero_iff hp.ne_zero |>.1 h1
  · rw [Module.finrank_of_not_finite hfin]; exact Nat.zero_le _


theorem finrank_powerSubfield_zero_le_one : Module.finrank (R E p 0) E ≤ 1 :=
  finrank_le_one (1 : E) fun w => ⟨⟨w, mem_R.2 ⟨w, by simp⟩⟩, by simp [Algebra.smul_def]; rfl⟩

theorem finrank_frobeniusRange_le_pow (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra k E] (hp : p.Prime)
    (hE : IsFunField k E) (m : ℕ) : Module.finrank (R E p m) E ≤ p ^ m := by
  induction m with
  | zero => simpa using finrank_powerSubfield_zero_le_one
  | succ m ih =>
    letI : Algebra (R E p (m + 1)) (R E p 1) := (Subfield.inclusion (R_le m)).toAlgebra
    haveI : IsScalarTower (R E p (m + 1)) (R E p 1) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have htow := Module.finrank_mul_finrank (R E p (m + 1)) (R E p 1) E
    have heq : Module.finrank (R E p m) E = Module.finrank (R E p (m + 1)) (R E p 1) :=
      Algebra.finrank_eq_of_equiv_equiv (fi m) fe (by
        ext y
        rfl)
    rw [← htow, ← heq, pow_succ]
    exact Nat.mul_le_mul ih (finrank_powerSubfield_one_le k hp hE)

end

end PadicSections.G.Mv.FrobeniusRangeRank
