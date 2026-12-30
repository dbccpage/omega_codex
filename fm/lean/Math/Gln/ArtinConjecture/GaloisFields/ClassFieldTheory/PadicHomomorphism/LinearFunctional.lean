import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.PrincipalUnits
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R IsDedekindDomain NumberField PhiModuleTheory.PadicCompletionRank
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PadicHomomorphismExistence

variable {p : ℕ} [Fact p.Prime] {K : Fld} [NumberField K]

lemma exists_basisV {n : Type} [Fintype n] (b : Module.Basis n ℚ K) :
    ∃ β : Module.Basis n (F0 p) (CompletionsAboveP p K), ∀ i, β i = io (b i) := by
  obtain ⟨β, hβ⟩ := AutomorphicRepresentationsGL.exists_basis (K := ℚ) (L := K) (v := ratPlaceAt p) (TT p K) PhiModuleTheory.LocalDegreeSum.hTv
    (fun w => (completionExtensionHom_extends (mem_placesAboveP_iff.1 w.2)).1) (fun w a => (completionExtensionHom_extends (mem_placesAboveP_iff.1 w.2)).2 a) b
  exact ⟨β, fun i => funext fun w => hβ i w⟩

lemma four_ne : (4 : F0 p) ≠ 0 := by
  rw [show (4 : F0 p) = padicCompletionEquiv p (4 : ℚ_[p]) from (map_ofNat (padicCompletionEquiv p) 4).symm]
  exact (map_ne_zero (padicCompletionEquiv p)).2 (by norm_num)

theorem exists_phi {σ τ : K ≃+* K} {c c' : G} (hc : Acts c σ) (hc' : Acts c' τ) (h4 : ArtinGalois.AutomorphyLiftingGlobalData.Four σ τ) {m : ℕ}
    (hm : 4 * m < Module.finrank ℚ K) (vecs : Fin m → CompletionsAboveP p K) :
    ∃ φ : CompletionsAboveP p K →ₗ[F0 p] F0 p, (∀ y, φ (CompletionsTransport hc y) = -φ y) ∧ (∀ y, φ (CompletionsTransport hc' y) = φ y) ∧
      (∀ y, φ (CompletionsTransport (hc.mul hc') y) = -φ y) ∧ (∀ i, φ (vecs i) = 0) ∧ φ ≠ 0 := by
  obtain ⟨r, e, li, he1, he2, hr⟩ := eig h4
  have hs : LinearIndepOn ℚ id (Set.range e) := (linearIndepOn_id_range_iff li.injective).2 li
  let bb := Module.Basis.extend hs
  have : Finite (hs.extend (Set.subset_univ _)) := Module.Finite.finite_basis bb
  have : Fintype (hs.extend (Set.subset_univ _)) := Fintype.ofFinite _
  obtain ⟨β, hβ⟩ := exists_basisV (p := p) bb
  have : Module.Finite (F0 p) (CompletionsAboveP p K) := Module.Finite.of_basis β
  let idx : Fin r → hs.extend (Set.subset_univ _) := fun j => ⟨e j, hs.subset_extend _ ⟨j, rfl⟩⟩
  have idx_inj : Function.Injective idx := fun i j h => li.injective (congrArg Subtype.val h)
  have hβe : ∀ j, β (idx j) = io (e j) := fun j => by rw [hβ, Module.Basis.coe_extend]
  let Q : CompletionsAboveP p K →ₗ[F0 p] CompletionsAboveP p K := LinearMap.id - CompletionsTransport hc + CompletionsTransport hc' - CompletionsTransport (hc.mul hc')
  have Qio : ∀ x : K, Q (io x) = io x - io (σ x) + io (τ x) - io (σ (τ x)) := fun x => by
    simp only [Q, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, SS_apply_io, RingEquiv.trans_apply]
  have Q1 : Q ∘ₗ CompletionsTransport hc = -Q := β.ext fun i => by
    rw [LinearMap.comp_apply, LinearMap.neg_apply, hβ, SS_apply_io, Qio, Qio]
    simp only [h4.s2, ← h4.cm]
    abel
  have Q2 : Q ∘ₗ CompletionsTransport hc' = Q := β.ext fun i => by
    rw [LinearMap.comp_apply, hβ, SS_apply_io, Qio, Qio]
    simp only [h4.t2]
    abel
  have Q3 : Q ∘ₗ CompletionsTransport (hc.mul hc') = -Q := β.ext fun i => by
    rw [LinearMap.comp_apply, LinearMap.neg_apply, hβ, SS_apply_io, RingEquiv.trans_apply, Qio, Qio]
    simp only [h4.s2, h4.t2, ← h4.cm]
    abel
  let W := Submodule.span (F0 p) (Set.range fun i => Q (vecs i))
  have key : ∃ j, io (e j) ∉ W := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    have lin : LinearIndependent (F0 p) (fun j => (⟨io (e j), hn j⟩ : W)) := by
      apply LinearIndependent.of_comp W.subtype
      have := β.linearIndependent.comp idx idx_inj
      convert this using 1
      funext j
      simp [hβe]
    have h1 := lin.fintype_card_le_finrank
    have h2 : Module.finrank (F0 p) W ≤ m := (finrank_range_le_card _).trans (by simp)
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨j, hj⟩ := key
  obtain ⟨ψ, hψ, hW⟩ := Submodule.exists_le_ker_of_notMem hj
  refine ⟨ψ ∘ₗ Q, fun y => ?_, fun y => ?_, fun y => ?_, fun i => ?_, fun h0 => ?_⟩
  · show ψ (Q (CompletionsTransport hc y)) = -ψ (Q y)
    rw [← LinearMap.comp_apply Q, Q1, LinearMap.neg_apply, map_neg]
  · show ψ (Q (CompletionsTransport hc' y)) = ψ (Q y)
    rw [← LinearMap.comp_apply Q, Q2]
  · show ψ (Q (CompletionsTransport (hc.mul hc') y)) = -ψ (Q y)
    rw [← LinearMap.comp_apply Q, Q3, LinearMap.neg_apply, map_neg]
  · exact hW (Submodule.subset_span ⟨i, rfl⟩)
  · have := congrArg (fun f : CompletionsAboveP p K →ₗ[F0 p] F0 p => f (io (e j))) h0
    simp only [LinearMap.comp_apply, Qio, he1, he2, LinearMap.zero_apply, map_neg, map_sub, map_add] at this
    refine hψ ?_
    have h5 : (4 : F0 p) * ψ (io (e j)) = 0 := by linear_combination this
    exact (mul_eq_zero.1 h5).resolve_left four_ne

end ArtinGaloisProofs.PadicHomomorphismExistence
