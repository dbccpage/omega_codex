import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.TameDivisionAlgebra.Main
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
open scoped Topology Classical NumberField
open Filter Matrix DefiniteUnitaryGroup

namespace BaseChangeAndInduction.LocalFieldAuxiliary
open AutomorphicComparison (Rp)

theorem hc_tw {H : Type} [Group H] [TopologicalSpace H] (σ : Rp H) (μ : H →* ℂˣ)
    (π' : Representation ℂ H σ.Y) (hπ : ∀ k y, π' k y = (μ k : ℂ) • σ.π k y)
    (hμ : ∀ᶠ g in 𝓝 (1 : H), μ g = 1) {g : H} {c : ℂ} (h : HasChar σ g c) :
    HasChar (⟨σ.Y, π'⟩ : Rp H) g ((μ g : ℂ) * c) := by
  obtain ⟨N, hN, hJ⟩ := h
  show ∃ N ∈ 𝓝 (1 : H), ∀ J : Subgroup H, IsOpen (J : Set H) → IsCompact (J : Set H) → (J : Set H) ⊆ N →
    FiniteDimensional ℂ (Representation.invariants (π'.comp J.subtype)) ∧
    ∃ T : Module.End ℂ (Representation.invariants (π'.comp J.subtype)), LinearMap.trace ℂ _ T = (μ g : ℂ) * c ∧
      ∀ x, (T x : σ.Y) - π' g x ∈ Submodule.span ℂ {z | ∃ k ∈ J, ∃ y, z = π' k y - y}
  refine ⟨N ∩ {g | μ g = 1}, inter_mem hN hμ, fun J ho hc hs => ?_⟩
  obtain ⟨fd, T, htr, hT⟩ := hJ J ho hc (hs.trans Set.inter_subset_left)
  have hJ1 : ∀ k ∈ J, μ k = 1 := fun k hk => (hs hk).2
  have e : Representation.invariants (π'.comp J.subtype) = Representation.invariants (σ.π.comp J.subtype) := by
    ext y
    change (∀ k : J, π' k y = y) ↔ ∀ k : J, σ.π k y = y
    refine forall_congr' fun k => ?_
    simp [hπ, hJ1 k k.2]
  let φ := LinearEquiv.ofEq _ _ e
  have sp : {z | ∃ k ∈ J, ∃ y, z = π' k y - y} = {z | ∃ k ∈ J, ∃ y, z = σ.π k y - y} := by
    ext z; simp only [Set.mem_ofPred_eq]
    refine exists_congr fun k => and_congr_right fun hk => ?_
    simp [hπ, hJ1 k hk]
  refine ⟨@LinearEquiv.finiteDimensional _ _ _ _ _ _ _ _ φ.symm fd, (μ g : ℂ) • (φ.symm.conj T), ?_, fun x => ?_⟩
  · rw [map_smul, LinearMap.trace_conj', htr, smul_eq_mul]
  · rw [sp]
    have := hT (φ x)
    change (μ g : ℂ) • ((T (φ x) : _) : σ.Y) - π' g x ∈ _
    rw [hπ, ← smul_sub]
    exact Submodule.smul_mem _ _ this

theorem det_eq_reducedNorm_of_match {E : Type} [Field E] [NumberField E] {w : AdelicSymplecticBasics.Pl E} {n : ℕ} {D : Type} [Ring D]
    [Algebra (AdelicSymplecticBasics.Fv E w) D] [Module.Free (AdelicSymplecticBasics.Fv E w) D] [Module.Finite (AdelicSymplecticBasics.Fv E w) D]
    {g : AutomorphicComparison.GLv (Fin n) w} {g' : Dˣ} (h : Match g g') (hu : IsUnit (n : AdelicSymplecticBasics.Fv E w)) :
    g.val.det = reducedNorm₂ n (AdelicSymplecticBasics.Fv E w) (g' : D) := by
  rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ hu h.2, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]

def TameDivisionAlgebraExists : Prop := ∀ (x : WeilDeligneTheory.Pt) (c : ℕ), 1 < c → c ∣ Ideal.absNorm x.v.asIdeal - 1 →
  ∃ (D : Type) (_ : Ring D) (_ : Algebra x.K D) (_ : FiniteDimensional x.K D) (_ : TopologicalSpace D)
    (_ : IsModuleTopology x.K D), (∀ y : D, y ≠ 0 → IsUnit y) ∧ Algebra.IsCentral x.K D ∧
    Module.finrank x.K D = c ^ 2 ∧
    ∀ r : Dˣ →* WeilDeligneTheory.Mat 1 ℂ, IsOpen {g | r g = 1} → SimpleTraceFormula.IsReducedNormCharacter x.v c fun g => (r g).trace

open LocalHarmonicAnalysis.LinkedSegments (cl dm_class_eq_card) in
theorem tame_of (hD : TameDivisionAlgebraExists) (J : SimpleTraceFormula.LocalJacquetLanglandsTransfer) : TameGL := by
  intro x a ha h1 hq
  obtain ⟨n, σ, hsc, rfl⟩ := ha
  have hn : LocalHarmonicAnalysis.LinkedSegments.dm (cl σ) = n := by rw [dm_class_eq_card hsc.2.1, Fintype.card_fin]
  rw [hn] at h1 hq ⊢
  obtain ⟨D, _, _, _, _, _, hdiv, hz, hd, hch⟩ := hD x n h1 hq
  obtain ⟨d, r, ⟨hro, hri⟩, ⟨a0, ha0, hjs⟩, hnr, huq, -⟩ := J x.k x.v n D (by omega) hdiv hz hd σ hsc
  rcases Nat.lt_or_ge 1 d with hd1 | hd1
  · obtain ⟨η, hc, hp, hdv, hv⟩ := BaseChangeAndInduction.tameStep n x.k x.v D h1 hdiv hz hd hq d r hd1 hro hri
    refine ⟨η, hc, hp, hdv, ?_⟩
    have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.k x.K).injective
    have hu : IsUnit (n : x.K) := IsUnit.mk0 _ (Nat.cast_ne_zero.2 (by omega))
    have hR := huq (AutomorphicRepresentationsGL.twC σ (η.comp Matrix.GeneralLinearGroup.det)) (AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_charTwist hsc hc)
      ⟨a0, ha0, fun g g' hm => ?_⟩
    · rw [tw_cl, ← LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso hR]
    · have h2 := hc_tw σ (η.comp Matrix.GeneralLinearGroup.det)
        (AutomorphicRepresentationsGL.twC σ (η.comp Matrix.GeneralLinearGroup.det)).π (fun _ _ => rfl)
        ((AutomorphicRepresentationsGL.ZelevinskyClassification.chi_nhds (ι := Fin n) hc).mono fun _ h => h) (hjs g g' hm)
      have h3 : ((η.comp Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ) * (a0 * (r g').trace) =
          a0 * (r g').trace := by
        by_cases he : η (Matrix.GeneralLinearGroup.det g) = 1
        · simp [he]
        · rw [hv g' (Matrix.GeneralLinearGroup.det g) (by simp [det_eq_reducedNorm_of_match hm hu]) he]; simp
      convert h2 using 1 <;> first | rfl | exact h3.symm
  · obtain rfl : d = 1 := le_antisymm hd1 hri.1
    exact absurd (hch r hro) (hnr h1)

end BaseChangeAndInduction.LocalFieldAuxiliary
