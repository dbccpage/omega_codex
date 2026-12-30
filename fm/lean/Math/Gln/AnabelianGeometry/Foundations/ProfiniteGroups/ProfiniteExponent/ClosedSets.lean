import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteExponent.DegreeResidues

namespace PadicSections
namespace G

variable {G : Type} [Group G] [TopologicalSpace G]

theorem freeT8_ker_open {deg : G → ProfiniteInteger} (hd : IsProfiniteDegree deg) (n : ℕ+) :
    IsOpen (((freeT8DegHom hd n).ker : Subgroup G) : Set G) := by
  have e : (((freeT8DegHom hd n).ker : Subgroup G) : Set G) = {g | (deg g).1 n = 0} := by
    ext g; exact freeT8_mem_ker hd n g
  rw [e]; exact (hd n).2

variable [IsTopologicalGroup G]

theorem freeT8_res_closed {deg : G → ProfiniteInteger} (hd : IsProfiniteDegree deg) (n : ℕ+) (P : ZMod n → Prop) :
    IsClosed {g : G | P ((deg g).1 n)} := by
  have : DiscreteTopology (G ⧸ (freeT8DegHom hd n).ker) :=
    QuotientGroup.discreteTopology (freeT8_ker_open hd n)
  have e : {g : G | P ((deg g).1 n)} = (QuotientGroup.mk : G → G ⧸ (freeT8DegHom hd n).ker) ⁻¹'
      {c | P (Multiplicative.toAdd
        (QuotientGroup.lift (freeT8DegHom hd n).ker (freeT8DegHom hd n) (le_refl _) c))} := by
    ext g; rfl
  rw [e]; exact (isClosed_discrete _).preimage QuotientGroup.continuous_mk

theorem freeT8_epow_closed (a : ProfiniteInteger) : IsClosed {p : G × G | IsProfinitePow p.1 a p.2} := by
  have e : {p : G × G | IsProfinitePow p.1 a p.2} = ⋂ (N : Subgroup G), ⋂ (_ : IsOpenNormalSubgroup N),
      ⋂ (hi : 0 < N.index),
      {p : G × G | ∃ k : ℕ, (k : ZMod N.index) = a.1 ⟨N.index, hi⟩ ∧ p.2⁻¹ * p.1 ^ k ∈ N} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; rfl
  rw [e]
  refine isClosed_iInter fun N => isClosed_iInter fun hN => isClosed_iInter fun hi => ?_
  have := hN.2
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN.1
  let q : G × G → (G ⧸ N) × (G ⧸ N) := fun p => ((p.1 : G ⧸ N), (p.2 : G ⧸ N))
  have hq : Continuous q := (QuotientGroup.continuous_mk.comp continuous_fst).prodMk
    (QuotientGroup.continuous_mk.comp continuous_snd)
  have e2 : {p : G × G | ∃ k : ℕ, (k : ZMod N.index) = a.1 ⟨N.index, hi⟩ ∧ p.2⁻¹ * p.1 ^ k ∈ N} =
      q ⁻¹' {r | ∃ k : ℕ, (k : ZMod N.index) = a.1 ⟨N.index, hi⟩ ∧ r.2⁻¹ * r.1 ^ k = 1} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, q]
    refine exists_congr fun k => and_congr Iff.rfl ?_
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_pow]
  rw [e2]; exact (isClosed_discrete _).preimage hq

omit [IsTopologicalGroup G] in
theorem freeT8_comp_deg {G' : Type} [Group G'] [TopologicalSpace G'] {deg : G → ProfiniteInteger}
    (hd : IsProfiniteDegree deg) (th : G' →* G) (hc : Continuous th) : IsProfiniteDegree (fun g => deg (th g)) := by
  intro n
  refine ⟨fun g h => by simp only [map_mul]; exact (hd n).1 _ _, ?_⟩
  exact (hd n).2.preimage hc

end G
end PadicSections
