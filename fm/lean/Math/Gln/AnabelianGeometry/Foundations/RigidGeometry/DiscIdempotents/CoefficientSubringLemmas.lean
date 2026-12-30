import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscIdempotents.CoefficientSubring
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscIdempotents.VanishingOrder
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.LineTransfer
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem SyP_3c_of (h2 : SectionModuleEquations) : KernelLineTransfer := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W d d' t₁ t₂ u₁ u₂ ν hT j Ph _ π hπ hsurj
    n n' q G0 o hG0 hn hn' hnν hn'ν E1 E2 hE1 hE2 _ _ m q' q'' E1' E2' Em μ μ' hE1' hE2' _ _ _ hμ hμ' s₁ hs₁ hK
  obtain ⟨γ, hγu, hγk, hγT⟩ := SyP_3_holds l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W d d' t₁ t₂ u₁ u₂ ν hT
  have hTU1 : {x | x ∈ S.C.A ∧ S.CoverSeriesCondition x} ⊆ (RationalOffDiscSubring S : Set S.K) := fun x hx => by
    show x ∈ S.C.A ⊓ RationalSeriesSubring₂ S; exact Subring.mem_inf.2 ⟨hx.1, fun j n => hx.2.2 j n⟩
  have hTU2 : {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} ⊆ (RationalOnDiscSubring S : Set S.K) := fun x hx => by
    show x ∈ S.C.B ⊓ RationalSeriesSubring₂ S; exact Subring.mem_inf.2 ⟨hx.1, fun j n => hx.2.2 j n⟩
  have cinj : ∀ {qq : ℕ}, (∀ v : PoleGeneratorIndex S'.D qq → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → SeriesGeneratorCombination X' W qq v = 0 → v = 0) →
      ∀ v : PoleGeneratorIndex S'.D qq → RationalSeriesSubring₂ S, CoeffCombination (W.C.c.comp (RationalSeriesSubring₂ S).subtype) (fun p => W.ψ (X'.ex (PoleGenerator X' qq p))) v = 0 → v = 0 :=
    fun h v hv => funext fun p => Subtype.ext (congrFun (h (fun p => (v p).1) (fun p => (v p).2) hv) p)
  obtain ⟨_, -, hi1, -, ho1, -⟩ := h2 l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W _ _ (Or.inl rfl) hTU1 d t₁ u₁ 0 hT.1 n q G0 hG0
    (fun j' => by simp only [Pi.zero_apply, add_zero]; omega)
  obtain ⟨_, -, -, -, ho1', -⟩ := h2 l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W _ _ (Or.inl rfl) hTU1 d t₁ u₁ 0 hT.1 n' q G0 hG0
    (fun j' => by simp only [Pi.zero_apply, add_zero]; omega)
  obtain ⟨_, -, -, -, ho2, -⟩ := h2 l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W _ _ (Or.inr rfl) hTU2 d' t₂ u₂ ν hT.2.1 n q G0 hG0 hnν
  obtain ⟨_, -, -, -, ho2', -⟩ := h2 l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W _ _ (Or.inr rfl) hTU2 d' t₂ u₂ ν hT.2.1 n' q G0 hG0 hn'ν
  obtain ⟨_, -, hiQ, -, -, -⟩ := h2 l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W _ _ (Or.inl rfl) hTU1 d t₁ u₁ 0 hT.1 n (q + q'') G0 hG0
    (fun j' => by simp only [Pi.zero_apply, add_zero]; omega)
  have hinj'' := coeffCombination_free_of_zero_extension (W.C.c.comp (RationalSeriesSubring₂ S).subtype) (fun p => W.ψ (X'.ex (PoleGenerator X' q'' p)))
    (fun p => W.ψ (X'.ex (PoleGenerator X' (q + q'') p))) (GeneratorIndexEmbedding S'.D (Nat.le_add_left q'' q)) (generatorIndexEmbedding_injective S'.D _)
    (fun p => congrArg (fun x => W.ψ (X'.ex x)) (generator_generatorIndexEmbedding X' _ p)) (cinj hiQ)
  have conto : ∀ {dd : ℕ} (t : Fin (dd + 1) → W.K) (u : W.K) (nn : ℕ),
      (∀ s : W.K, (∀ j n' j' n'', S.C.co (W.C.co s j n') j' n'' ∈ k.1) → IsTwistedSectionAtLevel W.C t u nn s → ∃ v, (∀ p, v p ∈ RationalSeriesSubring₂ S) ∧ s = SeriesGeneratorCombination X' W q v) →
      ∀ s ∈ SeriesOverDiscSeriesRing W, IsTwistedSectionAtLevel W.C t u nn s → ∃ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S,
        s = CoeffCombination (W.C.c.comp (RationalSeriesSubring₂ S).subtype) (fun p => W.ψ (X'.ex (PoleGenerator X' q p))) v := by
    intro dd t u nn h s hs hSg
    obtain ⟨v, hv, he⟩ := h s (fun j n' j' n'' => hs j n' j' n'') hSg
    exact ⟨fun p => ⟨v p, hv p⟩, he⟩
  have sgε : ∀ {dd : ℕ} (t : Fin (dd + 1) → W.K) (u : W.K) (nn : ℕ) (s : W.K), IsTwistedSectionAtLevel W.C t u nn s →
      IsTwistedSectionAtLevel W.C t u nn (W.C.c (DiscIdempotent S.C.toLr j) * s) := by
    intro dd t u nn s ⟨h1, h3⟩
    refine ⟨fun i => ?_, ?_⟩
    · rw [mul_assoc]; exact W.C.A.mul_mem (const_mem_polarCover_A W.C _) (h1 i)
    · rw [mul_assoc, mul_assoc, ← mul_assoc s]; exact W.C.B.mul_mem (const_mem_polarCover_B W.C _) h3
  have ordε : ∀ (uu s : W.K), (∀ i < o, W.C.co (s * uu) 0 i = 0) → ∀ i < o, W.C.co (W.C.c (DiscIdempotent S.C.toLr j) * s * uu) 0 i = 0 := by
    intro uu s h i hi
    rw [mul_assoc, coeff_const_mul_idempotent W.C.toLr, h i hi, mul_zero]
  have hεε : W.C.c (DiscIdempotent S.C.toLr j) * W.C.c (DiscIdempotent S.C.toLr j) = W.C.c (DiscIdempotent S.C.toLr j) := by
    rw [← map_mul, discIdempotent_mul_self]
  have hγ : γ * Ring.inverse γ = 1 := Ring.mul_inverse_cancel γ hγu
  obtain ⟨y', v₁, hnz, hline, hNN, hv₁e, hy'⟩ := LtL_SyN_A_main π (W.C.c.comp (RationalSeriesSubring₂ S).subtype) (RationalDiscIdempotent S j) hsurj
    (proj_eq_zero_iff_rationalDiscIdempotent_mul hπ) (proj_rationalDiscIdempotent hπ) (rationalDiscIdempotent_mul_self S j)
    (fun p => W.ψ (X'.ex (PoleGenerator X' q p))) (fun p => W.ψ (X'.ex (PoleGenerator X' m p))) (fun p => W.ψ (X'.ex (PoleGenerator X' q' p)))
    (fun p => W.ψ (X'.ex (PoleGenerator X' q'' p))) (cinj hi1) hinj'' (SeriesOverDiscSeriesRing W) (fun v => combination_mem_seriesOverDiscSeriesRing X' W q v)
    γ (Ring.inverse γ) (fun j' i j n => (hγk j' i j n).1) (fun j' i j n => (hγk j' i j n).2) (const_mem_seriesOverDiscSeriesRing W _) hγ
    (fun s => IsTwistedSectionAtLevel W.C t₁ u₁ n s ∧ ∀ i < o, W.C.co (s * u₁) 0 i = 0) (fun s => IsTwistedSectionAtLevel W.C t₂ u₂ n s ∧ ∀ i < o, W.C.co (s * u₂) 0 i = 0)
    (fun s => IsTwistedSectionAtLevel W.C t₁ u₁ n' s) (fun s => IsTwistedSectionAtLevel W.C t₂ u₂ n' s)
    (fun s => and_congr (hγT n s).1 ((hγT n s).2 0 o)) (fun s => (hγT n' s).1)
    (fun s h => ⟨sgε t₁ u₁ n s h.1, ordε u₁ s h.2⟩) (fun s h => ⟨sgε t₂ u₂ n s h.1, ordε u₂ s h.2⟩)
    (fun s h => sgε t₁ u₁ n' s h) (fun s h => sgε t₂ u₂ n' s h)
    (fun s hs h => conto t₁ u₁ n ho1 s hs h.1) (fun s hs h => conto t₂ u₂ n ho2 s hs h.1)
    (fun s hs h => conto t₁ u₁ n' ho1' s hs h) (fun s hs h => conto t₂ u₂ n' ho2' s hs h)
    E1 E2 E1' E2' hE1 hE2 hE1' hE2' Em μ μ' hμ hμ' s₁ hs₁ hK
  refine ⟨y', hnz, hline, fun j' o' => ?_, hNN⟩
  have hD : ∀ z : W.K, (∀ i < o', ∀ n'', S.C.co (W.C.co z j' i) j n'' = 0) ↔
      ∀ i < o', W.C.co (W.C.c (DiscIdempotent S.C.toLr j) * z) j' i = 0 := fun z => by
    simp only [coeff_const_mul_idempotent W.C.toLr, discIdempotent_mul_eq_zero_iff S.C.toLr j]
  have hy'' : SeriesGeneratorCombination X' W q (fun p => (y' p).1) =
      W.C.c (DiscIdempotent S.C.toLr j) * Ring.inverse γ * SeriesGeneratorCombination X' W q (fun p => (v₁ p).1) := hy'
  have hv₁e' : W.C.c (DiscIdempotent S.C.toLr j) * SeriesGeneratorCombination X' W q (fun p => (v₁ p).1) =
      W.C.c (DiscIdempotent S.C.toLr j) * SeriesGeneratorCombination X' W q (fun p => (s₁ p).1) := hv₁e
  rw [hD, hD]
  have e1 : W.C.c (DiscIdempotent S.C.toLr j) * (SeriesGeneratorCombination X' W q (fun p => (y' p).1) * u₂) = SeriesGeneratorCombination X' W q (fun p => (y' p).1) * u₂ := by
    rw [hy'']; linear_combination (Ring.inverse γ * SeriesGeneratorCombination X' W q (fun p => (v₁ p).1) * u₂) * hεε
  have e2 : γ * SeriesGeneratorCombination X' W q (fun p => (y' p).1) * u₁ = W.C.c (DiscIdempotent S.C.toLr j) * (SeriesGeneratorCombination X' W q (fun p => (s₁ p).1) * u₁) := by
    rw [hy'', ← mul_assoc (W.C.c _) _ u₁, ← hv₁e']
    linear_combination (W.C.c (DiscIdempotent S.C.toLr j) * SeriesGeneratorCombination X' W q (fun p => (v₁ p).1) * u₁) * hγ
  rw [e1, (hγT n _).2 j' o', e2]

theorem SyP_3e_of (h2 : SectionModuleEquations) : NonzeroKernelTransfer := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W d d' t₁ t₂ u₁ u₂ ν hT j Ph _ π hπ hsurj
    n n' q G0 o hG0 hn hn' hnν hn'ν E1 E2 hE1 hE2 _ _ hw
  obtain ⟨γ, hγu, hγk, hγT⟩ := SyP_3_holds l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W d d' t₁ t₂ u₁ u₂ ν hT
  have hTU1 : {x | x ∈ S.C.A ∧ S.CoverSeriesCondition x} ⊆ (RationalOffDiscSubring S : Set S.K) := fun x hx => by
    show x ∈ S.C.A ⊓ RationalSeriesSubring₂ S; exact Subring.mem_inf.2 ⟨hx.1, fun j n => hx.2.2 j n⟩
  have hTU2 : {x | x ∈ S.C.B ∧ S.CoverSeriesCondition x} ⊆ (RationalOnDiscSubring S : Set S.K) := fun x hx => by
    show x ∈ S.C.B ⊓ RationalSeriesSubring₂ S; exact Subring.mem_inf.2 ⟨hx.1, fun j n => hx.2.2 j n⟩
  have cinj : ∀ {qq : ℕ}, (∀ v : PoleGeneratorIndex S'.D qq → S.K, (∀ p, v p ∈ RationalSeriesSubring₂ S) → SeriesGeneratorCombination X' W qq v = 0 → v = 0) →
      ∀ v : PoleGeneratorIndex S'.D qq → RationalSeriesSubring₂ S, CoeffCombination (W.C.c.comp (RationalSeriesSubring₂ S).subtype) (fun p => W.ψ (X'.ex (PoleGenerator X' qq p))) v = 0 → v = 0 :=
    fun h v hv => funext fun p => Subtype.ext (congrFun (h (fun p => (v p).1) (fun p => (v p).2) hv) p)
  obtain ⟨_, -, hi1, -, ho1, -⟩ := h2 l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W _ _ (Or.inl rfl) hTU1 d t₁ u₁ 0 hT.1 n q G0 hG0
    (fun j' => by simp only [Pi.zero_apply, add_zero]; omega)
  obtain ⟨_, -, -, -, ho2, -⟩ := h2 l f r k ρ R Ω κ P b S F M τ X r' S' F' M' τ' X' W _ _ (Or.inr rfl) hTU2 d' t₂ u₂ ν hT.2.1 n q G0 hG0 hnν
  have conto : ∀ {dd : ℕ} (t : Fin (dd + 1) → W.K) (u : W.K) (nn : ℕ),
      (∀ s : W.K, (∀ j n' j' n'', S.C.co (W.C.co s j n') j' n'' ∈ k.1) → IsTwistedSectionAtLevel W.C t u nn s → ∃ v, (∀ p, v p ∈ RationalSeriesSubring₂ S) ∧ s = SeriesGeneratorCombination X' W q v) →
      ∀ s ∈ SeriesOverDiscSeriesRing W, IsTwistedSectionAtLevel W.C t u nn s → ∃ v : PoleGeneratorIndex S'.D q → RationalSeriesSubring₂ S,
        s = CoeffCombination (W.C.c.comp (RationalSeriesSubring₂ S).subtype) (fun p => W.ψ (X'.ex (PoleGenerator X' q p))) v := by
    intro dd t u nn h s hs hSg
    obtain ⟨v, hv, he⟩ := h s (fun j n' j' n'' => hs j n' j' n'') hSg
    exact ⟨fun p => ⟨v p, hv p⟩, he⟩
  have sgε : ∀ {dd : ℕ} (t : Fin (dd + 1) → W.K) (u : W.K) (nn : ℕ) (s : W.K), IsTwistedSectionAtLevel W.C t u nn s →
      IsTwistedSectionAtLevel W.C t u nn (W.C.c (DiscIdempotent S.C.toLr j) * s) := by
    intro dd t u nn s ⟨h1, h3⟩
    refine ⟨fun i => ?_, ?_⟩
    · rw [mul_assoc]; exact W.C.A.mul_mem (const_mem_polarCover_A W.C _) (h1 i)
    · rw [mul_assoc, mul_assoc, ← mul_assoc s]; exact W.C.B.mul_mem (const_mem_polarCover_B W.C _) h3
  have ordε : ∀ (uu s : W.K), (∀ i < o, W.C.co (s * uu) 0 i = 0) → ∀ i < o, W.C.co (W.C.c (DiscIdempotent S.C.toLr j) * s * uu) 0 i = 0 := by
    intro uu s h i hi
    rw [mul_assoc, coeff_const_mul_idempotent W.C.toLr, h i hi, mul_zero]
  have hγ : γ * Ring.inverse γ = 1 := Ring.mul_inverse_cancel γ hγu
  exact exists_ne_zero_mem_systemKernel_transport π (W.C.c.comp (RationalSeriesSubring₂ S).subtype) (RationalDiscIdempotent S j) hsurj
    (proj_eq_zero_iff_rationalDiscIdempotent_mul hπ) (proj_rationalDiscIdempotent hπ) (rationalDiscIdempotent_mul_self S j)
    (fun p => W.ψ (X'.ex (PoleGenerator X' q p))) (cinj hi1) (SeriesOverDiscSeriesRing W) (fun v => combination_mem_seriesOverDiscSeriesRing X' W q v)
    γ (Ring.inverse γ) (fun j' i j n => (hγk j' i j n).1) (fun j' i j n => (hγk j' i j n).2) (const_mem_seriesOverDiscSeriesRing W _) hγ
    (fun s => IsTwistedSectionAtLevel W.C t₁ u₁ n s ∧ ∀ i < o, W.C.co (s * u₁) 0 i = 0) (fun s => IsTwistedSectionAtLevel W.C t₂ u₂ n s ∧ ∀ i < o, W.C.co (s * u₂) 0 i = 0)
    (fun s => and_congr (hγT n s).1 ((hγT n s).2 0 o))
    (fun s h => ⟨sgε t₁ u₁ n s h.1, ordε u₁ s h.2⟩) (fun s h => ⟨sgε t₂ u₂ n s h.1, ordε u₂ s h.2⟩)
    (fun s hs h => conto t₁ u₁ n ho1 s hs h.1) (fun s hs h => conto t₂ u₂ n ho2 s hs h.1)
    E1 E2 hE1 hE2 hw

end PadicSections.G.LocalCurveModels.Q
