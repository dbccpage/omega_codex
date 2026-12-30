import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.Main
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SegmentSubmodule
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary.GenericRepresentationComparison
variable {x : LF} {n : ℕ}
theorem good (σ : Irr x n) : σ.rp.Good := by
  have hi := σ.irr
  refine ⟨σ.smooth, ?_, ?_⟩
  · by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨a, b, hab⟩ := hi.toNontrivial.exists_pair_ne
    have : Subsingleton σ.V := h
    exact hab (Subrepresentation.toSubmodule_injective
      ((Submodule.eq_bot_of_subsingleton (p := a.toSubmodule)).trans (Submodule.eq_bot_of_subsingleton (p := b.toSubmodule)).symm))
  · intro W hW
    rcases hi.eq_bot_or_eq_top (⟨W, fun g _ h => hW g _ h⟩ : Subrepresentation σ.π) with e | e
    · exact Or.inl (congrArg Subrepresentation.toSubmodule e)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule e)
theorem cov_iff (i j : Fin n) : i ⋖ j ↔ i.val + 1 = j.val := by
  rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
theorem sup_eq (u : Matrix (Fin n) (Fin n) x.K) :
    SymplecticTransfer.supA u = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
  unfold SymplecticTransfer.supA
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.val + 1 = j.val
  · rw [if_pos ((cov_iff i j).2 h), if_pos h]
  · rw [if_neg (fun k => h ((cov_iff i j).1 k)), if_neg h]
theorem uni_iff (u : x.G n) : SymplecticTransfer.UniT u ↔ u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1 := by
  constructor
  · intro h
    exact ⟨fun i j k => by
      have := h i j (le_of_lt k)
      rwa [one_apply_ne (ne_of_gt (show j < i from k))] at this, fun i => by simpa using h i i le_rfl⟩
  · rintro ⟨h, d⟩ i j k
    rcases k.eq_or_lt with rfl | k
    · simp [d]
    · rw [h k, one_apply_ne (ne_of_gt k)]
theorem whittaker_eq_whittaker_rep (σ : Irr x n) (ψ : AddChar x.K Circle) : σ.Wh ψ = AutomorphicRepresentationsGL.Wh σ.rp ψ := by
  have k : ∀ Λ : σ.V →ₗ[ℂ] ℂ, (∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
      Λ (σ.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b) ↔
      ∀ u, SymplecticTransfer.UniT u → ∀ y, Λ (σ.π u y) = (ψ (SymplecticTransfer.supA u.val) : ℂ) * Λ y := fun Λ => by
    refine forall_congr' fun u => ?_
    rw [uni_iff, sup_eq]
    exact ⟨fun h k => h k.1 k.2, fun h a b => h ⟨a, b⟩⟩
  ext W
  constructor
  · rintro ⟨Λ, a, h, e⟩
    exact ⟨Λ, (k Λ).1 h, a, e⟩
  · rintro ⟨Λ, h, a, e⟩
    exact ⟨Λ, a, (k Λ).2 h, e⟩
def cψ (M : LocalFieldModel x) (ψ : AddChar M.pt.K Circle) : AddChar x.K Circle := AutomorphicRepresentationsGL.Ld.pψ M.c.symm ψ
theorem pψ_cψ (M : LocalFieldModel x) (ψ : AddChar M.pt.K Circle) : AutomorphicRepresentationsGL.Ld.pψ M.c (cψ M ψ) = ψ :=
  AddChar.ext _ _ fun a => by simp [cψ, AutomorphicRepresentationsGL.Ld.pψ]
theorem good_cψ (M : LocalFieldModel x) {ψ : AddChar M.pt.K Circle} (g : WeilDeligneTheory.GoodPsi M.pt ψ) :
    Continuous (cψ M ψ) ∧ cψ M ψ ≠ 1 := by
  refine ⟨g.1.comp M.tp.symm.cont, fun e => g.2 ?_⟩
  rw [← pψ_cψ M ψ, e]
  exact AddChar.ext _ _ fun a => by simp [AutomorphicRepresentationsGL.Ld.pψ]
theorem good_pψ (M : LocalFieldModel x) {ψ : AddChar x.K Circle} (c : Continuous ψ) (h : ψ ≠ 1) :
    WeilDeligneTheory.GoodPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c ψ) := by
  refine ⟨c.comp M.tp.cont, fun e => h ?_⟩
  refine AddChar.ext _ _ fun a => ?_
  have := DFunLike.congr_fun e (M.c.symm a)
  simpa [AutomorphicRepresentationsGL.Ld.pψ] using this
theorem gen_pull (M : LocalFieldModel x) (σ : Irr x n) (ψ : AddChar x.K Circle) :
    AutomorphicRepresentationsGL.Generic (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) (AutomorphicRepresentationsGL.Ld.pψ M.c ψ) ↔ ∃ W ∈ σ.Wh ψ, W ≠ 0 := by
  unfold AutomorphicRepresentationsGL.Generic
  rw [AutomorphicRepresentationsGL.Ld.whittakerModel_pullback, whittaker_eq_whittaker_rep]
  constructor
  · rintro ⟨_, ⟨W, hW, rfl⟩, h⟩
    exact ⟨W, hW, fun e => h (by rw [e]; rfl)⟩
  · rintro ⟨W, hW, h⟩
    refine ⟨_, ⟨W, hW, rfl⟩, fun e => h (funext fun g => ?_)⟩
    obtain ⟨g, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := M.c) g
    exact congrFun e g
theorem gen_iff (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (M : LocalFieldModel x) (σ : Irr x n) {ψ} (g : WeilDeligneTheory.GoodPsi M.pt ψ) :
    σ.Generic ↔ AutomorphicRepresentationsGL.Generic (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) ψ := by
  have z := LocalHarmonicAnalysis.zelevinskyGenericUnlinked_of_localLanglandsGL LocalCoefficients.wlf (LocalCoefficients.ht S) M.pt n (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)
  have gd := AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso.good M.tp (good σ)
  constructor
  · intro h
    obtain ⟨c, d⟩ := good_cψ M g
    have := (gen_pull M σ _).2 (h _ c d)
    rwa [pψ_cψ] at this
  · intro h ψ' c d
    exact (gen_pull M σ ψ').1 ((z _ gd (good_pψ M c d)).2 ((z _ gd g).1 h))
end WeilDeligneDictionary.GenericRepresentationComparison
