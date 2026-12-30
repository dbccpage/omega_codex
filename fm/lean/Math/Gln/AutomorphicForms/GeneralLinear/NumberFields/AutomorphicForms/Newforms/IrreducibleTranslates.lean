import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong aJ LevelPartOfTranslateSpan)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces)
open GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint (localMeasureActionLinear localMeasureActionLinear_apply aJ_cv_eq_aJ_aJ aJ_single_eq_mul)

namespace Gauss
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k} {L : Loc F v}

theorem cl {φ} (h : F.V φ) (h0 : φ ≠ 0) : InCuspidalClass F.f φ := h.resolve_left h0

theorem e_lin (O : L.Ops) (l : ℕ) (b : ℂ) {φ ψ} (h : F.V φ) (h' : F.V ψ) : L.e l (b • φ + ψ) = b • L.e l φ + L.e l ψ := by
  unfold Loc.e
  rw [(O.lin _ (O.ft l).1 _ (O.ft l).1 φ ψ 0 b h h').2.2, smul_add, smul_comm]

theorem fix0 (l : ℕ) : Fix v l (0 : G k (m + 1) → ℂ) := fun _ _ _ _ _ _ => rfl

theorem e_mem (B : L.Base) (O : L.Ops) (l : ℕ) {U φ} (hU : F.Stable v U) (h : φ ∈ U) : L.e l φ ∈ U :=
  U.smul_mem _ (B.spanLeOfStable U hU φ h (O.lin _ (O.ft l).1 _ (O.ft l).1 φ φ 0 0 (hU φ h).1 (hU φ h).1).1)

theorem line (B : L.Base) (ho : L.OldformBijection) {E φ ψ} (hE : F.Simple v E) (h : φ ∈ E) (h0 : φ ≠ 0) (hf : Fix v L.a.toNat φ) (h' : ψ ∈ E) (hf' : Fix v L.a.toNat ψ) :
    ∃ b : ℂ, ψ = b • φ := by
  have := (ho 0 E (B.simple E hE).2.1).2 hE
  rw [add_zero, add_zero, Nat.choose_self, Set.finrank] at this
  obtain ⟨b, hb⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℂ) ⟨φ, Submodule.subset_span ⟨h, hf⟩⟩ fun e => h0 (congrArg Subtype.val e)).1 this ⟨ψ, Submodule.subset_span ⟨h', hf'⟩⟩
  exact ⟨b, (congrArg Subtype.val hb).symm⟩

theorem simple (B : L.Base) (O : L.Ops) (hs : L.Simples) (hl : L.Least) (ho : L.OldformBijection) {φ} (hφ : L.New φ) (h0 : φ ≠ 0) : F.Simple v (spn {v} φ) := by
  have : TrivialFieldCondition k := ⟨trivial⟩
  have C := adelicAnalysis_aux_three_holds k (m + 1)
  have lj := s_LocalZetaFunction_levelIffLocalLevel k v (m + 1)
  obtain ⟨hm, hU⟩ := B.local_span_stable φ hφ.1
  obtain ⟨E, hle, hE⟩ : ∃ E ≤ spn {v} φ, F.Simple v E := by
    by_contra hn
    refine h0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ (hs.1 _ hU φ hm)))
    rintro ψ ⟨E, h1, h2, -⟩
    exact absurd ⟨E, h1, h2⟩ hn
  obtain ⟨n0, sE, irr, -⟩ := B.simple E hE
  obtain ⟨ψ, mψ, ψ0, fψ⟩ := (hl.2 E sE n0 L.a.toNat).2 (Int.self_le_toNat _)
  have t0 : L.ϖ.val ^ L.a.toNat ≠ 0 := pow_ne_zero _ L.ϖ.ne_zero
  obtain ⟨M, -, hM⟩ := s_LocalZetaFunction_modulusWithGivenComponent k v _ t0 (by rw [B.pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ B.q1.le))
  obtain ⟨ν₁, -, -, h₁⟩ := O.mean L.a.toNat _ t0
  have A : ∀ x, ∃ b : ℂ, L.e L.a.toNat (R v x φ) = b • φ := fun x => by
    obtain ⟨b, hb⟩ := line B ho hE mψ ψ0 fψ (e_mem B O _ sE ((sE ψ mψ).2 x)) (O.proj _ _).1
    obtain ⟨M', hM'⟩ := LocalCommonLevel.lvl C {v} M (Finsupp.mapDomain (finitePlaceEmbedding v) (Finsupp.single x 1))
    obtain ⟨ν₂, -, -, h₂⟩ := O.mean L.a.toNat (pv v M'.val) (M'.isUnit.map (pv v)).ne_zero
    have r : ∀ θ : G k (m + 1) → ℂ, aJ v (Finsupp.single x 1) θ = R v x θ := fun θ => by rw [aJ_single_eq_mul]; simp only [one_mul]; rfl
    obtain ⟨ν, hν⟩ : ∃ ν, ∀ θ, Lev {v} M θ → aJ v ν θ = L.e L.a.toNat (R v x (L.e L.a.toNat θ)) - b • L.e L.a.toNat θ := by
      refine ⟨LocalIntertwiningAdjoint.cv ν₂ (LocalIntertwiningAdjoint.cv (Finsupp.single x 1) ν₁) - b • ν₁, fun θ hθ => ?_⟩
      rw [← localMeasureActionLinear_apply, map_sub, map_smul, localMeasureActionLinear_apply, localMeasureActionLinear_apply, aJ_cv_eq_aJ_aJ, aJ_cv_eq_aJ_aJ, ← h₁ θ (hM ▸ (lj M θ).1 hθ), ← r, ← h₂]
      exact (lj _ _).1 (hM' _ ((lj _ _).2 (hM ▸ (B.fix_lev _ _ (O.proj _ _).1).1)))
    have lφ : Lev {v} M φ := (lj _ _).2 (hM ▸ (B.fix_lev _ _ hφ.2).1)
    have := s_LocalLevelBound_St_adm k v F.f ψ φ M (ν.mapDomain (finitePlaceEmbedding v)) (cl (sE ψ mψ).1 ψ0) (cl hφ.1 h0) (fun y hy => ?_) (fun θ hθ => ?_) lφ
    · exact ⟨b, sub_eq_zero.1 (by have e := (hν φ lφ).symm.trans this; rwa [(O.proj _ _).2 hφ.2] at e)⟩
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
      exact LocalLevelTopDegree.on_j C z
    · refine (hν θ hθ.2).trans ?_
      obtain ⟨c, hc⟩ := line B ho hE mψ ψ0 fψ (e_mem B O _ sE (irr ψ mψ ψ0 ▸ hθ.1)) (O.proj _ θ).1
      have := e_lin O L.a.toNat c (sE _ ((sE ψ mψ).2 x)).1 (Or.inl rfl)
      rw [add_zero, (O.proj _ _).2 (fix0 _), add_zero, hb] at this
      rw [hc, show R v x (c • ψ) = c • R v x ψ from rfl, this, smul_comm, sub_self]
  have A' : ∀ ν, ∃ b : ℂ, L.e L.a.toNat (aJ v ν φ) = b • φ := fun ν => by
    have V : ∀ ν, F.V (aJ v ν φ) := fun ν => (hU _ ((B.mem _ _).2 ⟨ν, rfl⟩)).1
    induction ν using Finsupp.induction with
    | zero => exact ⟨0, by rw [← localMeasureActionLinear_apply, map_zero, zero_smul, (O.proj _ _).2 (fix0 _)]⟩
    | single_add x c ν _ _ ih =>
      obtain ⟨b, hb⟩ := A x
      obtain ⟨b', hb'⟩ := ih
      refine ⟨c * b + b', ?_⟩
      rw [← localMeasureActionLinear_apply, map_add, localMeasureActionLinear_apply, localMeasureActionLinear_apply, aJ_single_eq_mul, add_smul, mul_smul, ← hb, ← hb', ← e_lin O _ c (hU _ ((hU φ hm).2 x)).1 (V ν)]
      rfl
  obtain ⟨ν, hν⟩ := (B.mem _ _).1 (hle mψ)
  obtain ⟨b, hb⟩ := A' ν
  rw [← hν, (O.proj _ _).2 fψ] at hb
  have b0 : b ≠ 0 := fun e => ψ0 (by rw [hb, e, zero_smul])
  rw [irr φ ((E.smul_mem_iff b0).1 (hb ▸ mψ)) h0]
  exact hE

end Gauss
end GeneralLinearForms.Newforms
