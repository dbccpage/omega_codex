import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.PowerSubfieldRank

namespace PadicSections.G.Mv.FrobeniusRangeFinite

open PadicSections.B PadicSections.G.Mv.FrobeniusRangeRank

variable {E : Type} [Field E] {p : ℕ} [ExpChar E p]

theorem not_linearIndependent_powerSubfield_succ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra k E] (hp : p.Prime)
    (hE : IsFunField k E) (f : Fin (p + 1) → E) : ¬ LinearIndependent (R E p 1) f := by
  intro hli
  obtain ⟨c, hc0, hc⟩ := PadicSections.Z.frobeniusRankLeImplication_holds.{0} p (PadicSections.Z.finiteOverTranscendentalUnconditional_holds.{0} p) k E hp hE f
  let d : Fin (p + 1) → R E p 1 := fun i => ⟨c i ^ p, mem_R.2 ⟨c i, by rw [pow_one]⟩⟩
  have hd : ∑ i, d i • f i = 0 := by
    rw [← hc]; rfl
  have := (Fintype.linearIndependent_iff.1 hli) d hd
  apply hc0
  funext i
  have h1 : (c i) ^ p = 0 := congrArg Subtype.val (this i)
  exact pow_eq_zero_iff hp.ne_zero |>.1 h1

theorem fin1 (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra k E] (hp : p.Prime)
    (hE : IsFunField k E) : FiniteDimensional (R E p 1) E := by
  have hr : Module.rank (R E p 1) E ≤ p := by
    apply rank_le
    intro s hs
    by_contra hlt
    push Not at hlt
    have hle : p + 1 ≤ s.card := hlt
    let f : Fin (p + 1) → E := fun i => (s.equivFin.symm (Fin.castLE hle i) : E)
    have hinj : Function.Injective fun i : Fin (p + 1) => s.equivFin.symm (Fin.castLE hle i) :=
      s.equivFin.symm.injective.comp (Fin.castLE_injective hle)
    exact not_linearIndependent_powerSubfield_succ k hp hE f (hs.comp _ hinj)
  exact Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hr (Cardinal.natCast_lt_aleph0 (n := p)))


theorem finiteDimensional_over_power_subfield (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra k E] (hp : p.Prime)
    (hE : IsFunField k E) (m : ℕ) : FiniteDimensional (R E p m) E := by
  induction m with
  | zero =>
    refine ⟨⟨{1}, eq_top_iff.2 fun w _ => ?_⟩⟩
    rw [Finset.coe_singleton]
    exact Submodule.mem_span_singleton.2 ⟨⟨w, mem_R.2 ⟨w, by simp⟩⟩, by simp [Algebra.smul_def]; rfl⟩
  | succ m ih =>
    let _ : Algebra (R E p (m + 1)) (R E p 1) := (Subfield.inclusion (R_le m)).toAlgebra
    have _ : IsScalarTower (R E p (m + 1)) (R E p 1) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have heq : Module.finrank (R E p m) E = Module.finrank (R E p (m + 1)) (R E p 1) :=
      Algebra.finrank_eq_of_equiv_equiv (fi m) fe (by ext y; rfl)
    have h1 : FiniteDimensional (R E p (m + 1)) (R E p 1) :=
      Module.finite_of_finrank_pos (heq ▸ Module.finrank_pos)
    have h2 := fin1 k hp hE
    exact Module.Finite.trans (R E p 1) E

end PadicSections.G.Mv.FrobeniusRangeFinite
