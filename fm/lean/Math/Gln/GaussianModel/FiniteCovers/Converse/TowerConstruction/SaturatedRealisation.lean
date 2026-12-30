import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Covers
import Gln.GaussianModel.Foundations.Motives.Reductions.Order

noncomputable section
namespace FiniteCoverTheory.Converse.Build
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction Lin.Sub Filter Galois Places MeasureTheory Set Probe
variable {L : Lin} [World L] {Z : Flow}

theorem exists_curve {b : Bounds Z} {A : Z → L.Sub Unit} (D : PrimeDivisors L Nat.Primes) (s : (Neutral : Class L).HasSwaps)
    (rich : Rich b Neutral A) (inj : A.Injective) (sym : Probe.Symmetric Neutral A) :
    ∃ (K : Lin) (_ : World K) (φ : Ext L K) (c : GaussianFoundations.Curve K Z), φ.Keeps ∧ (Neutral : Class K).HasSwaps ∧ Saturated K ∧
      c.A = (fun z => φ (A z)) ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → c.C (φ X) := by
  obtain ⟨_, _, φ, k, s', h⟩ := RichFamilyGivesCurve.out rich inj sym
  obtain ⟨c, e, const, -⟩ := h
  obtain ⟨K, _, ψ, k', large, copies⟩ := GaloisCurveConstruction.exists_large (φ.weak.primes D) (s' s)
  obtain ⟨C, l, ⟨σ⟩⟩ := c.σ.exists_map ψ k'.slopes
  rw [e] at σ
  obtain ⟨c', rfl, e', -⟩ := (rich.map (ψ.comp φ) (Q := C.toClass) fun _ n => l (const n)).exists_curve
    ((ψ.comp φ).isometry.injective.comp inj) σ fun u n g z K k => sym.map rich _ u n g z K (C.neutral k)
  exact ⟨K, _, ψ.comp φ, c', k'.comp k, large.swaps, CopiesDivisors.saturated copies large.swaps, e', fun n => l (const n)⟩

theorem exists_saturated [HasCopies L] {Θ : Integers.Theta L} (N : Cover Θ Z) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L'), Saturated L' ∧ Nonempty (Realisation N L') := by
  obtain ⟨L₁, _, φ, k₁, s, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨L₂, _, ψ, b', k₂, s, lip, isRich_field₂⟩ := (Θ.map φ.weak).exists_rich_extension₂ (s HasCopies.swaps)
  obtain ⟨A, a, fin, inj, gen⟩ := N.exists_generator
  obtain ⟨θ, -, code⟩ := N.exists_classes a inj
  obtain ⟨b, rich, sym, -⟩ := all θ (code a fin) fin
    (eq_univ_of_forall fun u => ⟨(N.act u).restrict gen.le, fun _ _ _ => N.act.const u, fun z => N.act.apply_apply z u a⟩)
  obtain ⟨L₃, _, χ, c, k₃, s, sat, e, const⟩ := exists_curve ((ψ.comp φ).weak.primes Θ.primes) s
    (rich.map ψ (Q := Neutral) fun _ => ψ.neutral_iff.2) (fun u u' e => inj (by simpa using e)) (sym.map rich ψ)
  let j := χ.comp (ψ.comp φ)
  have const' {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : c.C (j X) := const (by simpa)
  replace isRich_field₂ := isRich_field₂.map χ (Q := c.C.toClass) fun _ => const
  obtain ⟨S, count, o⟩ := exists_on_of_continuous c.continuous
  obtain ⟨T, count', o'⟩ := exists_on_of_continuous Θ.uniformContinuous.continuous
  obtain ⟨π, d⟩ := Site.exists_disjoint c.σ.countable (count.union count')
  refine ⟨L₃, _, _, _, sat, ⟨j, k₃.comp (k₂.comp k₁.keeps), s, { c with σ := c.σ.copy π, off := fun z => On.compl (On.inl (o z)) d.symm }, const',
    fun m => ?_, ⟨A, a, congrFun e⟩, fun t => j.on_iff.2 (On.compl (On.inr (o' t)) d.symm), ⟨b', lip, isRich_field₂⟩, fun D G l cD cG => ?_⟩⟩
  · exact (fieldOf_le (F := .preimage j.toFieldEmbedding ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩)).2
      ⟨fun _ _ _ n => c.alg_of_const (const' n), fun z => by have := c.alg_code z; rwa [e] at this⟩ (gen.ge m)
  · obtain ⟨p, u, g⟩ := isRich_field₂.exists_generic (fun _ _ _ m => c.C.neutral (l m)) cD cG
    exact ⟨_, g, frequently_ae_iff.1 (frequently_pure p (j.continuous.comp Θ.code.uniformContinuous.continuous) u)⟩

theorem ae_regular [Sheaves L] [Places L] [Saturated L] (c : GaussianFoundations.Curve L Z) : ∀ᵐ v, c.κ v ≠ 0 → RegularPlace v := by
  obtain ⟨K, compact, all⟩ : IsSigmaCompact ({1}ᶜ : Set Z) :=
    have := (isOpen_compl_singleton (x := (1 : Z))).locallyCompactSpace
    isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  have sub n : K n ⊆ {1}ᶜ := all ▸ subset_iUnion K n
  have one n : ∀ᵐ v, c.κ v (K n) ≠ 0 → RegularPlace v := by
    have m := (compact n).measurableSet
    obtain ⟨V, pos, e⟩ := Saturated.out (J := fun v => (c.κ v).real (K n)) fun t p => by
      obtain ⟨I, -, h⟩ := c.regular_κ (P := (K n).indicator fun _ => t) (indicator_nonneg fun _ _ => p)
        ((integrable_indicator_iff m).2 (integrableOn_const (c.crosses_total.radon.finite (compact n) (sub n)).ne))
      exact ⟨I, by simpa [integral_indicator_const _ m, mul_comm, Pi.smul_def] using h⟩
    filter_upwards [e, ae_hasOrder pos] with v e h ne
    exact h.regular (e ▸ ENNReal.toReal_pos ne ((c.radon_κ v).finite (compact n) (sub n)).ne)
  filter_upwards [ae_all_iff.2 one] with v h ne
  contrapose! ne
  rw [← Measure.measure_univ_eq_zero, ← union_compl_self {1}ᶜ]
  exact measure_union_null (all ▸ measure_iUnion_null fun n => not_not.1 (mt (h n) ne)) (c.radon_κ v).null

end FiniteCoverTheory.Converse.Build
