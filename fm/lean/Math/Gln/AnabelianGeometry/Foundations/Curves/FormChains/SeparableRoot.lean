import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.InfinitelyDivisiblePowers
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.TranscendentalNotPower
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.InseparableDegreeBound

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusPowerSeparableRoot

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem exists_root_of_mem_powerSubfield {p : ℕ} (hp : p.Prime) {k : Type} [Field k] [CharP k p] (L : Subfield k) (i : ℕ)
    {c : k} (hc : c ∈ Lpw p i L) : ∃ e ∈ L, e ^ p ^ i = c := by
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar k p := ExpChar.prime hp
  have hle : Lpw p i L ≤ L.map (iterateFrobenius k p i) := by
    apply Subfield.closure_le.2
    rintro x ⟨e, he, rfl⟩
    exact ⟨e, he, by rw [iterateFrobenius_def]⟩
  obtain ⟨e, he, hce⟩ := hle hc
  exact ⟨e, he, by rw [← hce, iterateFrobenius_def]⟩

theorem root_mem {p : ℕ} (hp : p.Prime) {k : Type} [Field k] [CharP k p] (L : Subfield k)
    (s : Finset L) (hsep : Algebra.IsSeparable (Subfield.closure (s : Set L)) L) (c e : L) (i : ℕ)
    (he : e ^ p ^ i = c) : e ∈ Subfield.closure ((s : Set L) ∪ {c}) := by
  have : Fact p.Prime := ⟨hp⟩
  have hCL : CharP L p := (RingHom.charP_iff (L.subtype) L.subtype_injective p).2 inferInstance
  set M := Subfield.closure (s : Set L)
  have hCM : CharP M p := (RingHom.charP_iff (M.subtype) M.subtype_injective p).2 hCL
  set N := IntermediateField.adjoin M ({c} : Set L)
  have hCN : CharP N p := charP_of_injective_algebraMap (algebraMap M N).injective p
  have : ExpChar N p := ExpChar.prime hp
  have hsepN : IsSeparable N e := (Algebra.IsSeparable.isSeparable M e).tower_top N
  have h1 : (minpoly N e).natSepDegree = 1 := by
    refine (minpoly.natSepDegree_eq_one_iff_pow_mem p).2 ⟨i, ⟨c, IntermediateField.mem_adjoin_simple_self M c⟩, ?_⟩
    rw [he]
    rfl
  rw [Polynomial.natSepDegree_eq_natDegree_of_separable _ hsepN] at h1
  obtain ⟨w, hw⟩ := minpoly.natDegree_eq_one_iff.1 h1
  have heN : e ∈ N := by rw [← hw]; exact w.2
  have hNle : N.toSubfield ≤ Subfield.closure ((s : Set L) ∪ {c}) := by
    rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.2
    rintro z (⟨m, rfl⟩ | hz)
    · exact Subfield.closure_mono Set.subset_union_left m.2
    · exact Subfield.subset_closure (Or.inr hz)
  exact hNle heN

end PadicSections.G.FrobeniusPowerSeparableRoot
