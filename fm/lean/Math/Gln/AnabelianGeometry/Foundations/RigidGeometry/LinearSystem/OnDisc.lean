import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelLine
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.DiscRestriction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.EvaluationConstants
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.UnitSeries
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.SpanningRows
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.LevelBound
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscGluing.Injectivity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.OverSubring
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientRows
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.KernelCongruence
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.LinearIndependence
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.ConstantSections
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section Cm6
variable {l f r r' : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ}
  {S : Sv P r} {S' : Sv P r'} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)
  {F : Type} [Field F] [Algebra Ω F] {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} (X : ModelInDiscsAtInfinity M τ S.C) (W : DoubleSeries S S')
  {d d' : ℕ} {t₁ : Fin (d + 1) → W.K} {t₂ : Fin (d' + 1) → W.K} {u₁ u₂ : W.K} {ν : Fin (r' + 1) → ℤ}

include X in
theorem linear_system_on_disc (h3c : KernelLineTransfer) (h4b : PivotRowsOnDisc) (hB1 : KernelLineBaseChange) (hLm : GenericRiemannRochConstantSystem) (hTw : IsJoinedLineData W t₁ t₂ u₁ u₂ ν)
    (n n' m q q' q'' G0 : ℕ) (hG0 : ∀ p ∈ S'.D.Γ, p.2 < G0) (hq1 : n + G0 ≤ q) (hq2 : n' + G0 ≤ q)
    (hq3 : ∀ j', (n : ℤ) + ν j' + G0 ≤ q) (hq4 : ∀ j', (n' : ℤ) + ν j' + G0 ≤ q)
    (j : Fin (r + 1)) (Ph : Type) [iPh : Field Ph] (π : RationalSeriesSubring₂ S →+* Ph) (hπ : ∀ x, π x = 0 ↔ ∀ n, S.C.co x.1 j n = 0)
    (hinj : ∀ x : RationalSeriesSubring₂ S, x.1 ∈ S.C.A → π x = 0 → x = 0) (hsurj : Function.Surjective π)
    (ev : {z : Ω // ‖b.j z‖ < 1} → RationalOnDiscSubring S →+* Ω) (hev : ∀ z x, b.j (ev z x) = S.C.ev x.1 j (b.j z.1))
    (hevf : ∀ z (x x' : RationalOnDiscSubring S), π ⟨x.1, x.2.2⟩ = π ⟨x'.1, x'.2.2⟩ → ev z x = ev z x')
    (hz : ∀ x : RationalOnDiscSubring S, (∃ n, S.C.co x.1 j n ≠ 0) → {z | ev z x = 0}.Finite) [IsDomain (RationalOffDiscSubring S)]
    (E1n E2n E1n' E2n' : Set (PoleGeneratorIndex S'.D q → S.K)) (hE1n : ∀ e ∈ E1n, ∀ p, e p ∈ RationalOffDiscSubring S) (hE2n : ∀ e ∈ E2n, ∀ p, e p ∈ RationalOnDiscSubring S)
    (hE1n' : ∀ e ∈ E1n', ∀ p, e p ∈ RationalOffDiscSubring S) (hE2n' : ∀ e ∈ E2n', ∀ p, e p ∈ RationalOnDiscSubring S)
    (hk1n : ∀ v : PoleGeneratorIndex S'.D q → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → (IsTwistedSectionAtLevel W.C t₁ u₁ n (SeriesGeneratorCombination X' W q v) ↔ ∀ e ∈ E1n, ∑ p, e p * v p = 0))
    (hk2n : ∀ v : PoleGeneratorIndex S'.D q → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → (IsTwistedSectionAtLevel W.C t₂ u₂ n (SeriesGeneratorCombination X' W q v) ↔ ∀ e ∈ E2n, ∑ p, e p * v p = 0))
    (hk1n' : ∀ v : PoleGeneratorIndex S'.D q → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → (IsTwistedSectionAtLevel W.C t₁ u₁ n' (SeriesGeneratorCombination X' W q v) ↔ ∀ e ∈ E1n', ∑ p, e p * v p = 0))
    (hk2n' : ∀ v : PoleGeneratorIndex S'.D q → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → (IsTwistedSectionAtLevel W.C t₂ u₂ n' (SeriesGeneratorCombination X' W q v) ↔ ∀ e ∈ E2n', ∑ p, e p * v p = 0))
    (lf1 lf2 : Fin (r' + 1) → ℤ → PoleGeneratorIndex S'.D q → S.K) (hlf1U : ∀ j' i p, lf1 j' i p ∈ RationalOffDiscSubring S) (hlf2U : ∀ j' i p, lf2 j' i p ∈ RationalOnDiscSubring S)
    (hlf1c : ∀ j' i (v : PoleGeneratorIndex S'.D q → S.K), (∀ p, v p ∈ RationalSeriesSubring₂ S) → W.C.co (SeriesGeneratorCombination X' W q v * u₁) j' i = ∑ p, lf1 j' i p * v p)
    (hlf2c : ∀ j' i (v : PoleGeneratorIndex S'.D q → S.K), (∀ p, v p ∈ RationalSeriesSubring₂ S) → W.C.co (SeriesGeneratorCombination X' W q v * u₂) j' i = ∑ p, lf2 j' i p * v p)
    (kk : ℕ) (s₁ : PoleGeneratorIndex S'.D q → RationalOffDiscSubring S) (hs₁ : s₁ ≠ 0)
    (hline : SystemKernel₂ (algebraMap (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S))) (SystemOverSubring (RationalOffDiscSubring S) (SystemWithCoeffRows E1n (lf1 0) n kk)) =
      {y | ∃ a : FractionRing (RationalOffDiscSubring S), y = a • fun i => algebraMap (RationalOffDiscSubring S) _ (s₁ i)})
    (o : Fin (r' + 1) → ℤ) (hoV : ∀ j', ∀ i < o j', W.C.co (SeriesGeneratorCombination X' W q (fun p => (s₁ p : S.K)) * u₁) j' i = 0)
    (hoN : ∀ j', W.C.co (SeriesGeneratorCombination X' W q (fun p => (s₁ p : S.K)) * u₁) j' (o j') ≠ 0)
    (Em : Set (PoleGeneratorIndex S'.D m → Ω)) (hEmk : ∀ e ∈ Em, ∀ a, b.j (e a) ∈ k.1) (hEm : ∀ x, ExpansionIsSectionAtLevel X' m x ↔ ∃ v, x = GeneratorCombination X' m v ∧ ∀ e ∈ Em, ∑ a, e a * v a = 0)
    (μ : PoleGeneratorIndex S'.D m → PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q'' → Ω) (μ' : PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q' → PoleGeneratorIndex S'.D q'' → Ω)
    (hμk : ∀ a b' c, b.j (μ a b' c) ∈ k.1) (hμ'k : ∀ a b' c, b.j (μ' a b' c) ∈ k.1)
    (hμ : ∀ a b', PoleGenerator X' m a * PoleGenerator X' q b' = GeneratorCombination X' q'' (μ a b')) (hμ' : ∀ a b', PoleGenerator X' q a * PoleGenerator X' q' b' = GeneratorCombination X' q'' (μ' a b'))
    (EmR : Set (PoleGeneratorIndex S'.D m → RationalOffDiscSubring S)) (hEmR : EmR = {e | ∃ e' ∈ Em, ∀ a, (e a : S.K) = S.C.c (b.j (e' a))})
    (μR : PoleGeneratorIndex S'.D m → PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q'' → RationalOffDiscSubring S) (hμR : ∀ a b' c, (μR a b' c : S.K) = S.C.c (b.j (μ a b' c)))
    (μ'R : PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q' → PoleGeneratorIndex S'.D q'' → RationalOffDiscSubring S) (hμ'R : ∀ a b' c, (μ'R a b' c : S.K) = S.C.c (b.j (μ' a b' c)))
    (p : ℕ) (cn cd : Fin p → PoleGeneratorIndex S'.D m → RationalOffDiscSubring S) (piv : Fin p → PoleGeneratorIndex S'.D m) (hcd : ∀ i a, cd i a ≠ 0)
    (hpiv : ∀ i i', algebraMap (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S)) (cn i (piv i')) / algebraMap (RationalOffDiscSubring S) _ (cd i (piv i')) = if i = i' then 1 else 0)
    (hrows : (Submodule.span (FractionRing (RationalOffDiscSubring S)) (Set.range fun i a => algebraMap (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S)) (cn i a) / algebraMap (RationalOffDiscSubring S) _ (cd i a)) :
        Set (PoleGeneratorIndex S'.D m → FractionRing (RationalOffDiscSubring S))) =
      KernelTransporter (algebraMap (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S))) EmR (SystemOverSubring (RationalOffDiscSubring S) E1n') μR μ'R (fun i => algebraMap (RationalOffDiscSubring S) _ (s₁ i))) :
    ∃ (s₂ : PoleGeneratorIndex S'.D q → RationalOnDiscSubring S) (cn2 cd2 : Fin p → PoleGeneratorIndex S'.D m → RationalOnDiscSubring S) (Zj : Set Ω), Zj.Finite ∧
      (∀ i a, π ⟨(cd2 i a : S.K), (cd2 i a).2.2⟩ ≠ 0 ∧
        π ⟨(cn i a : S.K), (cn i a).2.2⟩ * π ⟨(cd2 i a : S.K), (cd2 i a).2.2⟩ = π ⟨(cd i a : S.K), (cd i a).2.2⟩ * π ⟨(cn2 i a : S.K), (cn2 i a).2.2⟩) ∧
      ∀ (z : Ω) (hz1 : ‖b.j z‖ < 1), z ∉ Zj →
        (fun p => ev ⟨z, hz1⟩ (s₂ p)) ≠ 0 ∧
        (∀ e ∈ E2n, ∑ p, S.C.ev (e p) j (b.j z) * b.j (ev ⟨z, hz1⟩ (s₂ p)) = 0) ∧
        (∀ j', ∀ i < o j', ∑ p, S.C.ev (lf2 j' i p) j (b.j z) * b.j (ev ⟨z, hz1⟩ (s₂ p)) = 0) ∧
        (∀ j', ∑ p, S.C.ev (lf2 j' (o j') p) j (b.j z) * b.j (ev ⟨z, hz1⟩ (s₂ p)) ≠ 0) ∧
        (∀ i a, ev ⟨z, hz1⟩ (cd2 i a) ≠ 0) ∧
        (∀ i i', ev ⟨z, hz1⟩ (cn2 i (piv i')) / ev ⟨z, hz1⟩ (cd2 i (piv i')) = if i = i' then 1 else 0) ∧
        (Submodule.span Ω (Set.range fun i a => ev ⟨z, hz1⟩ (cn2 i a) / ev ⟨z, hz1⟩ (cd2 i a)) : Set (PoleGeneratorIndex S'.D m → Ω)) =
          {ξ | (∀ e ∈ Em, ∑ a, e a * ξ a = 0) ∧ ∀ σ' : PoleGeneratorIndex S'.D q → Ω, (∀ e ∈ E2n', ∑ p, S.C.ev (e p) j (b.j z) * b.j (σ' p) = 0) →
            ∃ x' : PoleGeneratorIndex S'.D q' → Ω, ∀ c, ∑ a, ∑ b', μ a b' c * ξ a * σ' b' = ∑ a, ∑ b', μ' a b' c * ev ⟨z, hz1⟩ (s₂ a) * x' b'} := by

  have hι : Function.Injective (OffDiscSubringMap π) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have h := hinj ⟨x.1, x.2.2⟩ x.2.1 hx
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  have hfirstRingLe : ∀ x : S.K, x ∈ RationalOffDiscSubring S → x ∈ RationalSeriesSubring₂ S := fun x hx => hx.2
  have hsecondRingLe : ∀ x : S.K, x ∈ RationalOnDiscSubring S → x ∈ RationalSeriesSubring₂ S := fun x hx => hx.2
  have hW1 : ∀ e ∈ SystemWithCoeffRows E1n (lf1 0) n kk, ∀ p, e p ∈ RationalOffDiscSubring S := systemWithCoeffRows_mem _ hE1n (hlf1U 0) n kk
  have hW2 : ∀ e ∈ SystemWithCoeffRows E2n (lf2 0) n kk, ∀ p, e p ∈ RationalOnDiscSubring S := systemWithCoeffRows_mem _ hE2n (hlf2U 0) n kk
  have hline' := hB1 Ph (RationalOffDiscSubring S) (OffDiscSubringMap π) hι _ _ s₁ hline
  have hlinePk : SystemKernel₂ π (SystemOverSubring (RationalSeriesSubring₂ S) (SystemWithCoeffRows E1n (lf1 0) n kk)) =
      {w | ∃ a : Ph, w = a • fun p => π (Subring.inclusion rationalOffDiscSubring_le (s₁ p))} := by
    have hfs : (fun p => π (Subring.inclusion rationalOffDiscSubring_le (s₁ p))) = fun i => OffDiscSubringMap π (s₁ i) := rfl
    rw [hfs, ← hline']
    ext y
    exact systemOverSubring_solution_iff_inclusion (RationalOffDiscSubring S) (RationalSeriesSubring₂ S) rationalOffDiscSubring_le π _ hW1 y
  obtain ⟨EmPk, hEmPk⟩ : ∃ EmPk : Set (PoleGeneratorIndex S'.D m → RationalSeriesSubring₂ S), EmPk = {e | ∃ e' ∈ Em, ∀ a, (e a : S.K) = S.C.c (b.j (e' a))} := ⟨_, rfl⟩
  let μPk : PoleGeneratorIndex S'.D m → PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q'' → RationalSeriesSubring₂ S := fun a b' c => ⟨S.C.c (b.j (μ a b' c)), const_mem_rationalSeriesSubring₂ (hμk a b' c)⟩
  let μ'Pk : PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q' → PoleGeneratorIndex S'.D q'' → RationalSeriesSubring₂ S := fun a b' c => ⟨S.C.c (b.j (μ' a b' c)), const_mem_rationalSeriesSubring₂ (hμ'k a b' c)⟩
  have hEmM : ∀ v : PoleGeneratorIndex S'.D m → RationalSeriesSubring₂ S, (∀ e ∈ EmPk, ∑ a, e a * v a = 0) ↔ IsTwistedSectionAtLevel (d := 0) W.C 1 1 m (SeriesGeneratorCombination X' W m fun p => (v p).1) := by
    intro v
    rw [hLm l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W m Em hEmk hEm _ (fun p => (v p).2), hEmPk]
    constructor
    · intro h e he
      have h' := congrArg Subtype.val (h (fun a => ⟨S.C.c (b.j (e a)), const_mem_rationalSeriesSubring₂ (hEmk e he a)⟩) ⟨e, he, fun a => rfl⟩)
      simpa using h'
    · rintro h e ⟨e', he', hee⟩
      apply Subtype.ext
      have := h e' he'
      simp only [AddSubmonoidClass.coe_finset_sum, Subring.coe_mul, ZeroMemClass.coe_zero]
      simp_rw [hee]; exact this
  have hμW : ∀ a b', W.ψ (X'.ex (PoleGenerator X' m a)) * W.ψ (X'.ex (PoleGenerator X' q b')) = SeriesGeneratorCombination X' W q'' fun c => (μPk a b' c).1 := by
    intro a b'
    rw [← map_mul, ← map_mul, hμ a b', psi_expansion_generatorCombination]
  have hμ'W : ∀ a b', W.ψ (X'.ex (PoleGenerator X' q a)) * W.ψ (X'.ex (PoleGenerator X' q' b')) = SeriesGeneratorCombination X' W q'' fun c => (μ'Pk a b' c).1 := by
    intro a b'
    rw [← map_mul, ← map_mul, hμ' a b', psi_expansion_generatorCombination]
  have hs1 : (fun p => π (Subring.inclusion rationalOffDiscSubring_le (s₁ p))) ≠ 0 := by
    intro h; apply hs₁; funext p; apply hι
    have := congrFun h p
    simp only [Pi.zero_apply] at this
    rw [Pi.zero_apply, map_zero]; exact this
  obtain ⟨y', hy'0, hy'line, hy'van, hNN⟩ := h3c l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W d d' t₁ t₂ u₁ u₂ ν hTw j Ph π hπ hsurj n n' q G0
    (-(n : ℤ) + kk) hG0 hq1 hq2 hq3 hq4 (SystemOverSubring (RationalSeriesSubring₂ S) (SystemWithCoeffRows E1n (lf1 0) n kk)) (SystemOverSubring (RationalSeriesSubring₂ S) (SystemWithCoeffRows E2n (lf2 0) n kk))
    (systemWithCoeffRows_ker X' W (RationalSeriesSubring₂ S) le_rfl (fun e he p => hfirstRingLe _ (hE1n e he p)) (fun i p => hfirstRingLe _ (hlf1U 0 i p)) hk1n (hlf1c 0) kk)
    (systemWithCoeffRows_ker X' W (RationalSeriesSubring₂ S) le_rfl (fun e he p => hsecondRingLe _ (hE2n e he p)) (fun i p => hsecondRingLe _ (hlf2U 0 i p)) hk2n (hlf2c 0) kk)
    (fun e he p => (hW1 _ he p).1) (fun e he p => (hW2 _ he p).1) m q' q'' (SystemOverSubring (RationalSeriesSubring₂ S) E1n') (SystemOverSubring (RationalSeriesSubring₂ S) E2n') EmPk μPk μ'Pk
    (fun v => (systemOverSubring_solution_iff _ E1n' (fun e he p => hfirstRingLe _ (hE1n' e he p)) v).trans ((hk1n' _ fun p => (v p).2).symm))
    (fun v => (systemOverSubring_solution_iff _ E2n' (fun e he p => hsecondRingLe _ (hE2n' e he p)) v).trans ((hk2n' _ fun p => (v p).2).symm))
    (fun e he p => (hE1n' _ he p).1) (fun e he p => (hE2n' _ he p).1) hEmM hμW hμ'W (fun p => Subring.inclusion rationalOffDiscSubring_le (s₁ p)) hs1 hlinePk

  have hz' : ∀ x : (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range, x ≠ 0 → {t | DiscRangeEvaluation π ev hevf t x = 0}.Finite := by
    intro x hx
    obtain ⟨x0, rfl⟩ := onDiscSubringRangeMap_surjective π x
    have h0 : ∃ n, S.C.co x0.1 j n ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hx (Subtype.ext ((hπ ⟨x0.1, x0.2.2⟩).2 hc))
    have hset : {t | DiscRangeEvaluation π ev hevf t (OnDiscSubringRangeMap π x0) = 0} = {t | ev t x0 = 0} := by
      ext t; simp only [Set.mem_setOf_eq, discRangeEvaluation_rangeMap]
    rw [hset]; exact hz x0 h0
  obtain ⟨Obj9, hyp138⟩ : ∃ E : Set (PoleGeneratorIndex S'.D q → (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range),
      E = (fun e => fun p => OnDiscSubringRangeMap π (e p)) '' SystemOverSubring (RationalOnDiscSubring S) (SystemWithCoeffRows E2n (lf2 0) n kk) := ⟨_, rfl⟩
  obtain ⟨E2'img, hE2'img⟩ : ∃ E : Set (PoleGeneratorIndex S'.D q → (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range),
      E = (fun e => fun p => OnDiscSubringRangeMap π (e p)) '' SystemOverSubring (RationalOnDiscSubring S) E2n' := ⟨_, rfl⟩
  obtain ⟨Obj10, hyp148⟩ : ∃ E : Set (PoleGeneratorIndex S'.D m → (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range),
      E = {e | ∃ e', ∃ he' : e' ∈ Em, ∀ a, (e a : Ph) = π ⟨S.C.c (b.j (e' a)), const_mem_rationalSeriesSubring₂ (hEmk e' he' a)⟩} := ⟨_, rfl⟩
  let μR2 : PoleGeneratorIndex S'.D m → PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q'' → (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range :=
    fun a b' c => OnDiscSubringRangeMap π ⟨S.C.c (b.j (μ a b' c)), const_mem_rationalOnDiscSubring (hμk a b' c)⟩
  let μ'R2 : PoleGeneratorIndex S'.D q → PoleGeneratorIndex S'.D q' → PoleGeneratorIndex S'.D q'' → (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range :=
    fun a b' c => OnDiscSubringRangeMap π ⟨S.C.c (b.j (μ' a b' c)), const_mem_rationalOnDiscSubring (hμ'k a b' c)⟩
  have himageEqInclusion : (fun e => (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range.subtype ∘ e) '' Obj9 =
      (fun e => π ∘ e) '' SystemOverSubring (RationalSeriesSubring₂ S) (SystemWithCoeffRows E2n (lf2 0) n kk) := by
    rw [hyp138, Set.image_image, ← image_systemOverSubring_inclusion (RationalOnDiscSubring S) (RationalSeriesSubring₂ S) rationalOnDiscSubring_le π _ hW2]; rfl
  have himageEqSecond : (fun e => (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range.subtype ∘ e) '' E2'img =
      (fun e => π ∘ e) '' SystemOverSubring (RationalSeriesSubring₂ S) E2n' := by
    rw [hE2'img, Set.image_image, ← image_systemOverSubring_inclusion (RationalOnDiscSubring S) (RationalSeriesSubring₂ S) rationalOnDiscSubring_le π _ hE2n']; rfl
  have himageEqFirst : (fun e => OffDiscSubringMap π ∘ e) '' SystemOverSubring (RationalOffDiscSubring S) E1n' = (fun e => π ∘ e) '' SystemOverSubring (RationalSeriesSubring₂ S) E1n' :=
    image_systemOverSubring_inclusion (RationalOffDiscSubring S) (RationalSeriesSubring₂ S) rationalOffDiscSubring_le π _ hE1n'
  have himageEqRing : (fun e => OffDiscSubringMap π ∘ e) '' EmR = (fun e => π ∘ e) '' EmPk := by
    rw [hEmR, hEmPk]
    ext w
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨e, ⟨e', he', hee⟩, rfl⟩
      refine ⟨fun a => ⟨S.C.c (b.j (e' a)), const_mem_rationalSeriesSubring₂ (hEmk e' he' a)⟩, ⟨e', he', fun a => rfl⟩, ?_⟩
      funext a; show π _ = π (Subring.inclusion rationalOffDiscSubring_le (e a)); congr 1; exact Subtype.ext (hee a).symm
    · rintro ⟨e, ⟨e', he', hee⟩, rfl⟩
      refine ⟨fun a => ⟨S.C.c (b.j (e' a)), const_mem_rationalOffDiscSubring (hEmk e' he' a)⟩, ⟨e', he', fun a => rfl⟩, ?_⟩
      funext a; show π (Subring.inclusion rationalOffDiscSubring_le _) = π (e a); congr 1; exact Subtype.ext (hee a).symm
  have hImEm2 : (fun e => (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range.subtype ∘ e) '' Obj10 = (fun e => π ∘ e) '' EmPk := by
    rw [hyp148, hEmPk]
    ext w
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨e, ⟨e', he', hee⟩, rfl⟩
      refine ⟨fun a => ⟨S.C.c (b.j (e' a)), const_mem_rationalSeriesSubring₂ (hEmk e' he' a)⟩, ⟨e', he', fun a => rfl⟩, ?_⟩
      funext a; exact (hee a).symm
    · rintro ⟨e, ⟨e', he', hee⟩, rfl⟩
      refine ⟨fun a => OnDiscSubringRangeMap π ⟨S.C.c (b.j (e' a)), const_mem_rationalOnDiscSubring (hEmk e' he' a)⟩, ⟨e', he', fun a => rfl⟩, ?_⟩
      funext a; show π _ = π (e a); congr 1; exact Subtype.ext (hee a).symm
  have hμ1 : ∀ a b' c, OffDiscSubringMap π (μR a b' c) = π (μPk a b' c) := fun a b' c => by
    show π _ = π _; congr 1; exact Subtype.ext (hμR a b' c)
  have hμ'1 : ∀ a b' c, OffDiscSubringMap π (μ'R a b' c) = π (μ'Pk a b' c) := fun a b' c => by
    show π _ = π _; congr 1; exact Subtype.ext (hμ'R a b' c)
  have hline2 : SystemKernel₂ (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range.subtype Obj9 = {w | ∃ a : Ph, w = a • fun p => π (y' p)} := by
    rw [systemKernel_congr _ π Obj9 _ himageEqInclusion, hy'line]
  have hNN2 : KernelTransporter (OffDiscSubringMap π) EmR (SystemOverSubring (RationalOffDiscSubring S) E1n') μR μ'R (fun i => OffDiscSubringMap π (s₁ i)) =
      KernelTransporter (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range.subtype Obj10 E2'img μR2 μ'R2 (fun p => π (y' p)) := by
    rw [kernelTransporter_congr (OffDiscSubringMap π) π EmR EmPk _ _ μR μPk μ'R μ'Pk himageEqRing himageEqFirst hμ1 hμ'1,
      kernelTransporter_congr _ π Obj10 EmPk _ _ μR2 μPk μ'R2 μ'Pk hImEm2 himageEqSecond (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
    exact hNN
  haveI : Infinite {z : Ω // ‖b.j z‖ < 1} := infinite_open_unit_disc b
  obtain ⟨s₂', a₀, cn2', cd2', Zt, ha₀, hs₂', hZt, hcd2', hpt⟩ := h4b Ph Ω {z : Ω // ‖b.j z‖ < 1} (RationalOffDiscSubring S) (OffDiscSubringMap π) hι
    (π.comp (Subring.inclusion (rationalOnDiscSubring_le (S := S)))).range (DiscRangeEvaluation π ev hevf) hz' _ _ _ _ _ Obj9 (SystemOverSubring (RationalOffDiscSubring S) E1n') E2'img EmR Obj10
    μR μR2 μ'R μ'R2 (by rw [himageEqRing]; exact hImEm2.symm) (fun a b' c => hμ1 a b' c) (fun a b' c => hμ'1 a b' c) s₁ (fun p => π (y' p)) hy'0 hline2 hNN2
    p cn cd piv hcd hpiv hrows

  choose pre hpre using onDiscSubringRangeMap_surjective π
  have hevpre : ∀ t y, ev t (pre y) = DiscRangeEvaluation π ev hevf t y := fun t y => by rw [← discRangeEvaluation_rangeMap π ev hevf t (pre y), hpre]
  have hπpre : ∀ y, π ⟨(pre y : S.K), (pre y).2.2⟩ = (y : Ph) := fun y => by
    have := congrArg Subtype.val (hpre y); exact this
  have hbinj : Function.Injective b.j := b.j.injective
  have hevc : ∀ t (s : Ω) (hs : b.j s ∈ k.1), ev t ⟨S.C.c (b.j s), const_mem_rationalOnDiscSubring hs⟩ = s := fun t s hs => by
    apply hbinj; rw [hev, series_eval_const]
  let L2 : Fin (r' + 1) → ℤ → PoleGeneratorIndex S'.D q → RationalOnDiscSubring S := fun j' i p => ⟨lf2 j' i p, hlf2U j' i p⟩
  let Z2 : Fin (r' + 1) → ℤ → RationalOnDiscSubring S := fun j' i => ∑ p, L2 j' i p * pre (s₂' p)
  let Y2 : Fin (r' + 1) → ℤ → RationalSeriesSubring₂ S := fun j' i => ∑ p, Subring.inclusion rationalOnDiscSubring_le (L2 j' i p) * y' p
  have hY2 : ∀ j' i, (Y2 j' i : S.K) = W.C.co (SeriesGeneratorCombination X' W q (fun p => (y' p : S.K)) * u₂) j' i := fun j' i => by
    rw [hlf2c j' i _ (fun p => (y' p).2)]
    simp [Y2, L2]
  have hZ2 : ∀ j' i, π ⟨(Z2 j' i : S.K), (Z2 j' i).2.2⟩ = a₀ * π (Y2 j' i) := fun j' i => by
    have h1 : (⟨(Z2 j' i : S.K), (Z2 j' i).2.2⟩ : RationalSeriesSubring₂ S) = ∑ p, Subring.inclusion rationalOnDiscSubring_le (L2 j' i p) * ⟨(pre (s₂' p) : S.K), (pre (s₂' p)).2.2⟩ := by
      apply Subtype.ext; simp [Z2]
    rw [h1, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, map_mul, hπpre, hs₂']; ring
  have hvan : ∀ j', ∀ i < o j', π (Y2 j' i) = 0 := by
    intro j' i hi
    have h := (hy'van j' (o j')).2 (fun i' hi' n'' => by
      show S.C.co (W.C.co (SeriesGeneratorCombination X' W q (fun p => (s₁ p : S.K)) * u₁) j' i') j n'' = 0
      rw [hoV j' i' hi', map_zero]; rfl) i hi
    rw [hπ]; intro n''; rw [hY2]; exact h n''
  have hnz : ∀ j', π (Y2 j' (o j')) ≠ 0 := by
    intro j' h0
    have hL : ∀ i < o j' + 1, ∀ n'', S.C.co (W.C.co (SeriesGeneratorCombination X' W q (fun p => (y' p : S.K)) * u₂) j' i) j n'' = 0 := by
      intro i hi n''
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hi) with h3 | rfl
      · rw [← hY2]; exact (hπ _).1 (hvan j' i h3) n''
      · rw [← hY2]; exact (hπ _).1 h0 n''
    have hR := (hy'van j' (o j' + 1)).1 hL
    apply hoN j'
    have hmem : W.C.co (SeriesGeneratorCombination X' W q (fun p => (s₁ p : S.K)) * u₁) j' (o j') ∈ RationalOffDiscSubring S := by
      rw [hlf1c j' (o j') _ (fun p => (s₁ p).2.2)]
      exact Subring.sum_mem _ fun p _ => Subring.mul_mem _ (hlf1U j' (o j') p) (s₁ p).2
    have := hinj ⟨_, hmem.2⟩ hmem.1 ((hπ _).2 (fun n'' => hR (o j') (by omega) n''))
    exact congrArg Subtype.val this

  have hexistsCoeffNeZero : ∀ j', ∃ n'', S.C.co (Z2 j' (o j') : S.K) j n'' ≠ 0 := by
    intro j'
    by_contra hc
    push_neg at hc
    have h0 := (hπ ⟨(Z2 j' (o j') : S.K), (Z2 j' (o j')).2.2⟩).2 hc
    rw [hZ2] at h0
    exact (mul_ne_zero ha₀ (hnz j')) h0
  have hπ0 : π ⟨((0 : RationalOnDiscSubring S) : S.K), (0 : RationalOnDiscSubring S).2.2⟩ = 0 := by
    rw [show (⟨((0 : RationalOnDiscSubring S) : S.K), (0 : RationalOnDiscSubring S).2.2⟩ : RationalSeriesSubring₂ S) = 0 from Subtype.ext rfl, map_zero]
  have hι0 : ∀ x : RationalOffDiscSubring S, x ≠ 0 → OffDiscSubringMap π x ≠ 0 := fun x hx h => hx (hι (by rw [h, map_zero]))
  refine ⟨fun p => pre (s₂' p), fun i a => pre (cn2' i a), fun i a => pre (cd2' i a),
    Subtype.val '' Zt ∪ ⋃ j', Subtype.val '' {t | ev t (Z2 j' (o j')) = 0}, ?_, ?_, ?_⟩
  · exact (hZt.image _).union (Set.finite_iUnion fun j' => (hz _ (hexistsCoeffNeZero j')).image _)
  · intro i a
    simp only [hπpre]
    exact ⟨fun h => (hcd2' i a).1 (Subtype.ext h), (hcd2' i a).2⟩
  intro z hz1 hzZ
  have htZ : (⟨z, hz1⟩ : {z : Ω // ‖b.j z‖ < 1}) ∉ Zt := fun h => hzZ (Or.inl ⟨_, h, rfl⟩)
  have htZ2 : ∀ j', ev ⟨z, hz1⟩ (Z2 j' (o j')) ≠ 0 := fun j' h => hzZ (Or.inr (Set.mem_iUnion.2 ⟨j', ⟨_, h, rfl⟩⟩))
  obtain ⟨hne, hker, hcdne, hspan⟩ := hpt ⟨z, hz1⟩ htZ
  have hsum : ∀ j' i, b.j (ev ⟨z, hz1⟩ (Z2 j' i)) = ∑ p, S.C.ev (lf2 j' i p) j (b.j z) * b.j (DiscRangeEvaluation π ev hevf ⟨z, hz1⟩ (s₂' p)) := by
    intro j' i
    simp only [Z2, map_sum, map_mul, hevpre]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hev]
  simp only [hevpre]
  refine ⟨hne, ?_, ?_, ?_, hcdne, ?_, ?_⟩
  · intro e he
    have he' : (fun p => OnDiscSubringRangeMap π ⟨e p, hE2n e he p⟩) ∈ Obj9 := by
      rw [hyp138]; exact ⟨fun p => ⟨e p, hE2n e he p⟩, Or.inl he, rfl⟩
    have h := congrArg b.j (hker _ he')
    simp only [map_sum, map_mul, map_zero, discRangeEvaluation_rangeMap, hev] at h
    exact h
  · intro j' i hi
    have h0 : ev ⟨z, hz1⟩ (Z2 j' i) = 0 := by
      rw [← map_zero (ev ⟨z, hz1⟩)]
      apply hevf
      rw [hZ2, hvan j' i hi, mul_zero, hπ0]
    rw [← hsum, h0, map_zero]
  · intro j'
    rw [← hsum]
    exact fun h => htZ2 j' (hbinj (by rw [h, map_zero]))
  · intro i i'
    have hp := hpiv i i'
    have hcdR : algebraMap (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S)) (cd i (piv i')) ≠ 0 :=
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (hcd i (piv i'))))
    have hc2 := (hcd2' i (piv i')).2
    have hιcd := hι0 _ (hcd i (piv i'))
    split_ifs at hp ⊢ with hii
    · have hc : cn i (piv i') = cd i (piv i') := IsFractionRing.injective (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S)) ((div_eq_one_iff_eq hcdR).1 hp)
      rw [hc] at hc2
      have h3 : cd2' i (piv i') = cn2' i (piv i') := Subtype.ext (mul_left_cancel₀ hιcd hc2)
      rw [h3]; exact div_self (by rw [← h3]; exact hcdne i (piv i'))
    · have hc : cn i (piv i') = 0 := by
        have := (div_eq_zero_iff.1 hp).resolve_right hcdR
        exact IsFractionRing.injective (RationalOffDiscSubring S) (FractionRing (RationalOffDiscSubring S)) (by rw [this, map_zero])
      rw [hc, map_zero, zero_mul] at hc2
      have h3 : cn2' i (piv i') = 0 := Subtype.ext ((mul_eq_zero.1 hc2.symm).resolve_left hιcd)
      rw [h3, map_zero, zero_div]
  · have hμev : ∀ a b' c, ev ⟨z, hz1⟩ ⟨S.C.c (b.j (μ a b' c)), const_mem_rationalOnDiscSubring (hμk a b' c)⟩ = μ a b' c := fun a b' c => hevc _ _ (hμk a b' c)
    have hμ'ev : ∀ a b' c, ev ⟨z, hz1⟩ ⟨S.C.c (b.j (μ' a b' c)), const_mem_rationalOnDiscSubring (hμ'k a b' c)⟩ = μ' a b' c := fun a b' c => hevc _ _ (hμ'k a b' c)
    rw [hspan]
    ext ξ
    simp only [KernelTransporter, SystemKernel₂, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hEm', hE'⟩
      refine ⟨fun e he => ?_, fun σ' hσ' => ?_⟩
      · have := hEm' (fun a => OnDiscSubringRangeMap π ⟨S.C.c (b.j (e a)), const_mem_rationalOnDiscSubring (hEmk e he a)⟩) (by rw [hyp148]; exact ⟨e, he, fun a => rfl⟩)
        have h2 : ∀ x, ev ⟨z, hz1⟩ ⟨S.C.c (b.j (e x)), const_mem_rationalOnDiscSubring (hEmk e he x)⟩ = e x := fun x => hevc _ _ (hEmk e he x)
        simp only [discRangeEvaluation_rangeMap, h2] at this
        exact this
      · have hσ'' : ∀ e ∈ E2'img, ∑ i, DiscRangeEvaluation π ev hevf ⟨z, hz1⟩ (e i) * σ' i = 0 := by
          rw [hE2'img]
          rintro _ ⟨e', he', rfl⟩
          apply hbinj
          have := hσ' _ he'
          simp only [map_sum, map_mul, map_zero, discRangeEvaluation_rangeMap, hev]
          exact this
        obtain ⟨x', hx'⟩ := hE' σ' hσ''
        exact ⟨x', fun c => by simpa only [μR2, μ'R2, discRangeEvaluation_rangeMap, hμev, hμ'ev, Function.comp] using hx' c⟩
    · rintro ⟨hEm', hE'⟩
      refine ⟨fun e he => ?_, fun σ' hσ' => ?_⟩
      · rw [hyp148] at he
        obtain ⟨e', he', hee⟩ := he
        have hea : ∀ a, DiscRangeEvaluation π ev hevf ⟨z, hz1⟩ (e a) = e' a := fun a => by
          have : e a = OnDiscSubringRangeMap π ⟨S.C.c (b.j (e' a)), const_mem_rationalOnDiscSubring (hEmk e' he' a)⟩ := Subtype.ext (hee a)
          rw [this, discRangeEvaluation_rangeMap, hevc _ _ (hEmk e' he' a)]
        simp only [hea]; exact hEm' e' he'
      · have hσ'' : ∀ e ∈ E2n', ∑ p, S.C.ev (e p) j (b.j z) * b.j (σ' p) = 0 := by
          intro e he
          have := congrArg b.j (hσ' (fun p => OnDiscSubringRangeMap π ⟨e p, hE2n' e he p⟩) (by rw [hE2'img]; exact ⟨fun p => ⟨e p, hE2n' e he p⟩, he, rfl⟩))
          simp only [map_sum, map_mul, map_zero, discRangeEvaluation_rangeMap, hev] at this
          exact this
        obtain ⟨x', hx'⟩ := hE' σ' hσ''
        exact ⟨x', fun c => by simpa only [μR2, μ'R2, discRangeEvaluation_rangeMap, hμev, hμ'ev, Function.comp] using hx' c⟩
end Cm6
end PadicSections.G.LocalCurveModels.Q
