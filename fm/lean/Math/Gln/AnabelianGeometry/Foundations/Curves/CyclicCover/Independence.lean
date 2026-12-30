import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCover.Statement
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z

theorem BSplitI_powInd {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] {l : ℕ} (hl : 0 < l)
    (c : KummerCyclicCover (k := k) (F := F) l E) (h : ℕ → F)
    (hs : ∑ i ∈ Finset.range l, c.y ^ i * algebraMap F E (h i) = 0) : ∀ i, i < l → h i = 0 := by
  have hfin : Module.Finite F E := Module.finite_of_finrank_pos (c.deg ▸ hl)
  have hy : IsIntegral F c.y := IsIntegral.of_finite F c.y
  have htop : IntermediateField.adjoin F {c.y} = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ (IntermediateField.adjoin F {c.y}).toSubalgebra :=
      IntermediateField.algebra_adjoin_le_adjoin F {c.y} (c.gen ▸ Algebra.mem_top)
    exact hx
  have hdeg : (minpoly F c.y).natDegree = l := by
    rw [← IntermediateField.adjoin.finrank hy, htop, IntermediateField.finrank_top', c.deg]
  have hLI := Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := F) c.y)
  have hs' : ∑ i ∈ Finset.range (minpoly F c.y).natDegree, c.y ^ i * algebraMap F E (h i) = 0 := by
    rw [hdeg]; exact hs
  rw [Finset.sum_range] at hs'
  intro i hi
  have := hLI (fun j => h j) (by
    rw [← hs']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]) ⟨i, by omega⟩
  exact this

theorem BSplitI_formInd {p l : ℕ} {k F E : Type} [Field k] [IsAlgClosed k] [CharP k p]
    [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (hF : IsFunField k F) (hE : IsFunField k E)
    (c : KummerCyclicCover (k := k) (F := F) l E) (θ : ℕ → KaehlerDifferential k F)
    (hθ : ∑ i ∈ Finset.range l, c.y ^ i • pull E (θ i) = 0) : ∀ i, i < l → θ i = 0 := by
  have hDA := placesDiscreteImplication_holds.{0} p (placeHasTranscendentalUnconditional_holds.{0} p) (finiteOverTranscendentalUnconditional_holds.{0} p)
    (valueCosetsBoundUnconditional_holds.{0} p) (discreteOfCosetBoundUnconditional_holds.{0} p)
  have hPl := OCaInPlaceLOf_pf.{0} p hDA
  have hFr := frobeniusUniformizerPowersSpanImplication_holds.{0} p (frobeniusRankLeImplication_holds.{0} p (finiteOverTranscendentalUnconditional_holds.{0} p))
    (frobeniusNonPowerPowersIndepUnconditional_holds.{0} p) (uniformizerNotQthPowerUnconditional_holds.{0} p)
  have hSp := formsSpannedByDUniformizerImplication_holds.{0} p hFr
  have hDU := frobeniusCoeffUniqueImplication_holds.{0} p (frobeniusTermOrderGeImplication_holds.{0} p (valueZPowUniformizerImplication_holds.{0} p hDA))
    (infiniteOrderEqZeroImplication_holds.{0} p (valueZPowUniformizerImplication_holds.{0} p hDA))
  have hDt := dUniformizerNeZeroImplication_holds.{0} p hFr hDU
  have hSep := formPullbackInjCoprimeDegImplication_holds.{0} p (separableOfCoprimeDegreeUnconditional_holds.{0} p) (formPullbackInjSeparableUnconditional_holds.{0} p)
  have hcop : l.Coprime p := (Nat.coprime_primes hl hp).2 hlp
  obtain ⟨V, t, ht⟩ := hPl k F hp hF
  choose h hh using fun i => hSp k F hp hF V t ht (θ i)
  have hinj := hSep k F E hp hF hE l hl.pos hcop c.deg
  have hP : pull E (dd (k := k) t) ≠ 0 := by
    intro h0
    apply hDt k F hp hF V t ht
    apply hinj
    rw [h0, map_zero]
  have hps : ∀ i, c.y ^ i • pull E (θ i) =
      (c.y ^ i * algebraMap F E (h i)) • pull E (dd (k := k) t) := by
    intro i
    rw [hh i, LinearMap.map_smul, ← algebraMap_smul E (h i), smul_smul]
  simp only [hps, ← Finset.sum_smul, smul_eq_zero, hP, or_false] at hθ
  intro i hi
  rw [hh i, BSplitI_powInd hl.pos c h hθ i hi, zero_smul]

theorem BSplitI_rep {l : ℕ} {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] (c : KummerCyclicCover (k := k) (F := F) l E) :
    ∀ x ∈ c.newForms, ∃ θ : ℕ → KaehlerDifferential k F, θ 0 = 0 ∧
      x = ∑ i ∈ Finset.range l, c.y ^ i • pull E (θ i) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj0, hjl, η, rfl⟩ := hx
    refine ⟨Function.update 0 j η, by simp [Function.update, hj0.ne], ?_⟩
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Function.update, hb]
    · intro hj; exact absurd (Finset.mem_range.2 hjl) hj
  | zero => exact ⟨0, rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨θ, h0, rfl⟩ := hx
    obtain ⟨θ', h0', rfl⟩ := hy
    refine ⟨θ + θ', by simp [h0, h0'], ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_add, smul_add]
  | smul a x _ hx =>
    obtain ⟨θ, h0, rfl⟩ := hx
    refine ⟨a • θ, by simp [h0], ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : pull E ((a • θ) i) = a • pull E (θ i) := by
      show ((pull (k := k) (F := F) E).restrictScalars k) (a • θ i) = _
      rw [map_smul]; rfl
    rw [e, smul_comm]

theorem BSplitI_main : BSplitA_Indep := by
  intro p l k F E _ _ _ _ _ _ _ _ _ hp hl hlp hF hE c θ hθ
  obtain ⟨ψ, h0, hψ⟩ := BSplitI_rep c _ hθ
  have hs : ∑ i ∈ Finset.range l, c.y ^ i • pull E (((Pi.single 0 θ : ℕ → KaehlerDifferential k F) - ψ) i) = 0 := by
    simp only [Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib, ← hψ]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_range.2 hl.pos) h
  have := BSplitI_formInd hp hl hlp hF hE c _ hs 0 hl.pos
  simpa [h0] using this

end G
end PadicSections
