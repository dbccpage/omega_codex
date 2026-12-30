import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalUnipotent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ClassicalMaassForms

theorem map_uni {A B : Type} [CommRing A] [CommRing B] {n i : ℕ} (f : A →+* B) (x : Blk n i → A) :
    GeneralLinearGroup.map f (uni x) = uni (fun p => f (x p)) := by
  ext a b
  simp only [GeneralLinearGroup.map_apply, uni, blk, Matrix.add_apply, Matrix.of_apply, map_add, Matrix.one_apply]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp

theorem uni_zero {A : Type} [CommRing A] {n i : ℕ} : uni (fun _ : Blk n i => (0 : A)) = 1 := by
  ext a b
  simp [uni, blk]

theorem idx : ∃ b₀ : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ), ∀ b, b = b₀ := by
  have h : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, Module.finrank_self]
  obtain ⟨b₀, hb⟩ := Fintype.card_eq_one_iff.1 h
  exact ⟨b₀, hb⟩

theorem bas (b₀ : Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ)) (hb : ∀ b, b = b₀) :
    RingOfIntegers.basis ℚ b₀ = 1 ∨ RingOfIntegers.basis ℚ b₀ = -1 := by
  have h1 := (RingOfIntegers.basis ℚ).sum_repr 1
  rw [Finset.sum_eq_single b₀ (fun b _ h => absurd (hb b) h) (fun h => absurd (Finset.mem_univ _) h)] at h1
  have h2 := congrArg Rat.ringOfIntegersEquiv h1
  rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_id, map_one Rat.ringOfIntegersEquiv] at h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with h | h
  · left; apply Rat.ringOfIntegersEquiv.injective; rw [h.2, map_one]
  · right; apply Rat.ringOfIntegersEquiv.injective; rw [h.2, map_neg, map_one]

theorem main : ConverseTheoremPreliminaries.St_base → ClassicalMaassForms.St_q0 → ClassicalMaassForms.RationalIntegralBasisUnipotent := by
  intro hB h0 τ e
  obtain ⟨b₀, hb⟩ := idx
  have hs : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (mixedEmbedding.latticeBasis ℚ b₀).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ = s := by
    rw [mixedEmbedding.latticeBasis_apply, integralBasis_apply, mixedEmbedding.mixedEmbedding_apply_isReal]
    rcases bas b₀ hb with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
  obtain ⟨s, hs1, hs2⟩ := hs
  refine ⟨s, b₀, hs1, hb, fun n i t => ?_⟩
  obtain ⟨-, -, h3, -⟩ := h0 n τ e
  have hE := (hB.bas ℚ).infiniteEmbeddingComponents
  rw [h3 (uni (fun p => infiniteInclusion (TwistsAndSmoothing.pt (t p)))) (fun v => by
    unfold gv; rw [map_uni]; simp only [(hE _).2 v]; exact uni_zero)]
  congr 1
  unfold gr; rw [map_uni]
  congr 1; funext p
  simp only [RingHom.comp_apply, (hE _).1, RingHom.coe_fst, Pi.evalRingHom_apply]
  unfold TwistsAndSmoothing.pt
  rw [Finset.sum_eq_single b₀ (fun b _ h => absurd (hb b) h) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Prod.smul_fst, Pi.smul_apply, hs2, smul_eq_mul, mul_comm]

end GeneralLinearForms.Proofs₂.RationalUnipotent
