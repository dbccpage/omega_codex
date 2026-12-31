import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTowerStability.IntermediateFieldImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTowerStability.InertiaTransport

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem frobeniusKeepsTower_compImg (l : ℕ) (S : Set (HPlace k L)) (x : HPlace k L)
    (e : twT k L A l (insert x S) ≃+* twT k L A l (insert x S))
    (he1 : ∀ a : L, ∃ a' : L, e (algebraMap L _ a) = algebraMap L _ a')
    (he2 : ∀ a : L, ∃ a' : L, e.symm (algebraMap L _ a) = algebraMap L _ a')
    (hk : ∀ c : k, ∃ c' : k,
      e (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c'))
    (hS : ∀ V ∈ S, ∀ U : ValuationSubring L,
      (∀ a a' : L, e (algebraMap L _ a) = algebraMap L _ a' → (a ∈ V.1 ↔ a' ∈ U)) →
      ∃ V' ∈ S, V'.1 = U)
    (E : IntermediateField L A) [FiniteDimensional L E] [IsGalois L E]
    (hdeg : ∃ a : ℕ, Module.finrank L E = l ^ a) (hun : twUnramOff k L A S E)
    (hE : E ≤ twT k L A l (insert x S)) :
    IntermediateFieldImageRingAut _ e E he2 ≤ twT k L A l S := by
  let T' := twT k L A l (insert x S)
  let ψ := InducedBaseRingAut e he1 he2
  let φ := IntermediateFieldImageRingEquiv T' e E hE he2
  have hφ : ∀ a, φ (algebraMap L E a) = algebraMap L _ (ψ a) :=
    intermediateFieldImageRingEquiv_alg T' e E hE he1 he2
  obtain ⟨hfd, hgal, hr⟩ := isGalois_and_finrank_eq_of_semilinear φ ψ hφ
  have hun' : twUnramOff k L A S (IntermediateFieldImageRingAut T' e E he2) := by
    intro W' hW'top hW'k hno
    apply galoisInertiaSet_eq_singleton_of_comap φ ψ hφ W'
    apply hun (W'.comap φ.toRingHom)
    · intro htop
      apply hW'top
      ext b
      simp only [ValuationSubring.mem_top, iff_true]
      have : φ.symm b ∈ W'.comap φ.toRingHom := htop ▸ ValuationSubring.mem_top _
      have h2 : φ (φ.symm b) ∈ W' := this
      rwa [RingEquiv.apply_symm_apply] at h2
    · intro c
      show φ (algebraMap L E (algebraMap k L c)) ∈ W'
      rw [hφ]
      obtain ⟨c', hc'⟩ := hk c
      have : ψ (algebraMap k L c) = algebraMap k L c' := by
        apply (algebraMap L T').injective
        rw [← inducedBaseRingAut_spec e he1 he2, hc']
      rw [this]
      exact hW'k c'
    · rintro ⟨V, hV, hVe⟩
      apply hno
      obtain ⟨V', hV', hV'e⟩ := hS V hV (W'.comap (algebraMap L _)) (fun a a' ha => by
        have ha' : a' = ψ a :=
          (algebraMap L T').injective (by rw [← ha, inducedBaseRingAut_spec e he1 he2])
        subst ha'
        rw [← hVe]
        show φ (algebraMap L E a) ∈ W' ↔ algebraMap L _ (ψ a) ∈ W'
        rw [hφ])
      exact ⟨V', hV', hV'e.symm⟩
  have hdeg' : ∃ a : ℕ, Module.finrank L (IntermediateFieldImageRingAut T' e E he2) = l ^ a := by
    obtain ⟨a, ha⟩ := hdeg
    exact ⟨a, hr.trans ha⟩
  unfold twT
  exact le_iSup_of_le (⟨_, hfd, hgal, hdeg', hun'⟩ : {E : IntermediateField L A //
    FiniteDimensional L E ∧ IsGalois L E ∧ (∃ a : ℕ, Module.finrank L E = l ^ a) ∧
      twUnramOff k L A S E}) le_rfl

end G
end PadicSections
