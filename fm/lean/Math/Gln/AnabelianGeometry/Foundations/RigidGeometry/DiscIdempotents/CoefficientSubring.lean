import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscIdempotents.Transport
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscIdempotents.Projection
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem const_mem_polarCover_B {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) (s : S) : C.c s ∈ C.B := by
  rw [(C.ft _).2.1]; funext p
  simp only [po, C.cs, Pi.zero_apply]
  rw [if_neg (by omega)]

theorem const_mem_polarCover_A {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) (s : S) : C.c s ∈ C.A := by
  rw [(C.ft _).1]; intro j n
  have h0 : po (C.co (C.c s)) = 0 := (C.ft _).2.1.1 (const_mem_polarCover_B C s)
  rw [h0]; simp only [Pi.zero_apply, zero_mul, C.cs]
  convert hasSum_zero using 1
  by_cases hn : n = 0 <;> simp [hn]

theorem coeffCombination_free_of_zero_extension {Pk WK : Type} [CommRing Pk] [CommRing WK] (c : Pk →+* WK) {IA IB : Type} [Fintype IA] [Fintype IB]
    (ga : IA → WK) (gb : IB → WK) (emb : IA → IB) (he : Function.Injective emb) (hg : ∀ p, gb (emb p) = ga p)
    (hinj : ∀ v, CoeffCombination c gb v = 0 → v = 0) : ∀ v, CoeffCombination c ga v = 0 → v = 0 := by
  intro v hv
  have hs : CoeffCombination c ga v = CoeffCombination c gb (Function.extend emb v 0) := by
    unfold CoeffCombination
    refine Fintype.sum_of_injective emb he _ _ (fun b hb => ?_) (fun a => ?_)
    · rw [Function.extend_apply' _ _ _ hb]; simp
    · rw [he.extend_apply, hg]
  rw [hs] at hv
  have h1 := hinj _ hv
  funext p
  have h2 := congrFun h1 (emb p)
  rwa [he.extend_apply] at h2

def GeneratorIndexEmbedding {r' : ℕ} {O : Type} [NormedCommRing O] (D : PolarGapData r' O) {q₀ Q : ℕ} (h : q₀ ≤ Q) : PoleGeneratorIndex D q₀ → PoleGeneratorIndex D Q :=
  Option.map fun e => ⟨(e.1.1, Fin.castLE h e.1.2), e.2⟩

theorem generatorIndexEmbedding_injective {r' : ℕ} {O : Type} [NormedCommRing O] (D : PolarGapData r' O) {q₀ Q : ℕ} (h : q₀ ≤ Q) :
    Function.Injective (GeneratorIndexEmbedding D h) := by
  refine Option.map_injective fun a b hab => ?_
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at hab
  exact Subtype.ext (Prod.ext hab.1 (Fin.castLE_injective h hab.2))

section W
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {S : Sv P r} {S' : Sv P r'} {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F']
  {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} (X' : ModelInDiscsAtInfinity M' τ' S'.C) (W : DoubleSeries S S')

theorem generator_generatorIndexEmbedding {q₀ Q : ℕ} (h : q₀ ≤ Q) (p : PoleGeneratorIndex S'.D q₀) :
    PoleGenerator X' Q (GeneratorIndexEmbedding S'.D h p) = PoleGenerator X' q₀ p := by
  cases p <;> rfl

def SeriesOverDiscSeriesRing : Subring W.K := CoeffSubringSeries W.C (RationalSeriesSubring₂ S) (isClosed_coeffSubringSeries S.C (CoeffFieldSubring k) (isClosed_coeffFieldSubring k))

theorem const_mem_seriesOverDiscSeriesRing (x : RationalSeriesSubring₂ S) : W.C.c x.1 ∈ SeriesOverDiscSeriesRing W := fun j' i => by
  show W.C.co (W.C.c x.1) j' i ∈ RationalSeriesSubring₂ S
  rw [W.C.cs]; split_ifs
  · exact x.2
  · exact (RationalSeriesSubring₂ S).zero_mem

theorem generator_mem_seriesOverDiscSeriesRing (q : ℕ) (p : PoleGeneratorIndex S'.D q) : W.ψ (X'.ex (PoleGenerator X' q p)) ∈ SeriesOverDiscSeriesRing W := fun j' i => by
  show W.C.co (W.ψ (X'.ex (PoleGenerator X' q p))) j' i ∈ RationalSeriesSubring₂ S
  rw [W.ok.2 _ j' i]
  intro j n
  show S.C.co (S.C.c _) j n ∈ CoeffFieldSubring k
  rw [S.C.cs]; split_ifs
  · cases p with
    | none =>
      show S'.C.co (X'.ex 1) j' i ∈ CoeffFieldSubring k
      rw [map_one, co_one_apply_eq_ite S'.C.toLr]; split_ifs
      · exact (CoeffFieldSubring k).one_mem
      · exact (CoeffFieldSubring k).zero_mem
    | some e =>
      show S'.C.co (X'.ex (X'.fn (e.1.1, e.1.2))) j' i ∈ CoeffFieldSubring k
      rw [X'.xp.2.1]
      exact Subring.closure_le.2 (fun c hc => hc.1) (S'.D.a _ j' i).2
  · exact (CoeffFieldSubring k).zero_mem

theorem combination_mem_seriesOverDiscSeriesRing (q : ℕ) (v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S) : SeriesGeneratorCombination X' W q (fun p => (v p).1) ∈ SeriesOverDiscSeriesRing W :=
  (SeriesOverDiscSeriesRing W).sum_mem fun p _ => (SeriesOverDiscSeriesRing W).mul_mem (const_mem_seriesOverDiscSeriesRing W (v p)) (generator_mem_seriesOverDiscSeriesRing X' W q p)

end W
end PadicSections.G.LocalCurveModels.Q
