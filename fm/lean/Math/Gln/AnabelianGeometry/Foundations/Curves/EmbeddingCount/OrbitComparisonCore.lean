import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Embeddings.FiniteTranscendenceDegree
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.ActionOnPlaces
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.OrbitComparisonCore

open PadicSections.B PadicSections.G.ThetaVarieties

theorem core {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hM : C.IsCurveModel) {Fk Fk' E : Type} [Field Fk] [Field Fk'] [Field E] [Algebra k E] [Algebra k Fk]
    [Algebra k Fk'] (j' : Fk' →+* C.F) (Q : C.CurvePlace₂) (L : Set Ω)
    (hkL : ∀ c : k, algebraMap k Ω c ∈ L) (hk0L : ∀ c ∈ k0 K k Ω, c ∈ L)
    (hjF : ∀ f, j' f ∈ C.FunctionSubfieldOver (k0 K k Ω)) (hF0 : ∀ x ∈ C.F₀, ∃ g, j' g = x)
    (hjQ : ∀ f, j' f ∈ Q.1) (a : Fk →ₐ[k] E) (b : Fk' →ₐ[k] E) (ι : E →ₐ[k] Ω)
    (haL : ∀ f, ι (a f) ∈ L) (hb : ∀ f, ι (b f) = C.vl Q (j' f))
    (hgen : IntermediateField.adjoin k (Set.range (fun f => ι (a f)) ∪ Set.range (fun f => ι (b f))) =
      ι.fieldRange)
    (hLfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ f, σ (ι (a f)) = ι (a f)) →
      (∀ c : k, σ (algebraMap k Ω c) = algebraMap k Ω c) → ∀ c ∈ L, σ c = c)
    (hext : ∀ τ : E →ₐ[k] Ω, ∃ σ : Ω ≃ₐ[K] Ω, ∀ x, σ (ι x) = τ x)
    (w : ValuationSubring Ω) (W : ValuationSubring E) :
    Nat.card {V : C.CurvePlace₂ // ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧
          C.gp σ Q = V ∧ w.comap ((σ : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) = W} =
      Nat.card {τ : E →ₐ[k] Ω // τ.comp a = ι.comp a ∧ w.comap τ.toRingHom = W} := by
  have K1 : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → ∀ c : k,
      σ (algebraMap k Ω c) = algebraMap k Ω c := fun σ hσ c => hσ _ (hkL c)
  have hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → ∀ f, (C.lift σ).σ (j' f) = j' f :=
    fun σ hσ f => PadicSections.G.GaloisLiftValuation.lift_fix C hM (k0 K k Ω) σ (fun c hc => hσ c (hk0L c hc)) (j' f) (hjF f)
  have K2 : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → ∀ f,
      σ (ι (b f)) = C.vl (C.gp σ Q) (j' f) := by
    intro σ hσ f
    rw [hb, PadicSections.G.GaloisLiftValuation.vl_gp_eq_of_lift_fixed C σ (hM.2.2.2.2.2.2.1 σ).1 Q (hfix σ hσ f)]
  have F3 : ∀ σ σ' : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → (∀ c ∈ L, σ' c = c) →
      C.gp σ Q = C.gp σ' Q → ∀ x, σ (ι x) = σ' (ι x) := by
    intro σ σ' hσ hσ' hQ x
    have hx : ι x ∈ IntermediateField.adjoin k
        (Set.range (fun f => ι (a f)) ∪ Set.range (fun f => ι (b f))) := by
      rw [hgen]; exact (AlgHom.mem_fieldRange).2 ⟨x, rfl⟩
    refine PadicSections.G.TranscendenceDegreeRange.eqOn_adjoin (F := k) (σ : Ω →+* Ω) (σ' : Ω →+* Ω)
      (fun c => by simp only [RingHom.coe_coe]; rw [K1 σ hσ, K1 σ' hσ']) _ ?_ _ hx
    rintro y (⟨f, rfl⟩ | ⟨f, rfl⟩)
    · simp only [RingHom.coe_coe]; rw [hσ _ (haL f), hσ' _ (haL f)]
    · simp only [RingHom.coe_coe]; rw [K2 σ hσ, K2 σ' hσ', hQ]
  have F4 : ∀ σ σ' : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → (∀ c ∈ L, σ' c = c) →
      (∀ x, σ (ι x) = σ' (ι x)) → C.gp σ Q = C.gp σ' Q := by
    intro σ σ' hσ hσ' hx
    apply (gn_holds₃ p K k Ω hp hU C hM).2.1
    intro f hf _
    obtain ⟨g, rfl⟩ := hF0 f hf
    refine ⟨(PadicSections.G.GaloisLiftValuation.mem_galoisPlaceAction_iff_of_fixed C σ Q (hfix σ hσ g)).2 (hjQ g), ?_⟩
    rw [← K2 σ hσ, ← K2 σ' hσ', hx]
  let A := {V : C.CurvePlace₂ // ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧
          C.gp σ Q = V ∧ w.comap ((σ : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) = W}
  let B' := {τ : E →ₐ[k] Ω // τ.comp a = ι.comp a ∧ w.comap τ.toRingHom = W}
  have hsig : ∀ τ : B', ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ ∀ x, σ (ι x) = τ.1 x := by
    intro τ
    obtain ⟨σ, hσ⟩ := hext τ.1
    refine ⟨σ, hLfix σ (fun f => ?_) (fun c => ?_), hσ⟩
    · rw [hσ]
      exact congrArg (fun φ : Fk →ₐ[k] Ω => φ f) τ.2.1
    · rw [← ι.commutes c, hσ, τ.1.commutes, ι.commutes]
  let sg : B' → (Ω ≃ₐ[K] Ω) := fun τ => Classical.choose (hsig τ)
  have sgL : ∀ τ, ∀ c ∈ L, sg τ c = c := fun τ => (Classical.choose_spec (hsig τ)).1
  have sgι : ∀ τ x, sg τ (ι x) = τ.1 x := fun τ => (Classical.choose_spec (hsig τ)).2
  let Fm : B' → A := fun τ => ⟨C.gp (sg τ) Q, sg τ, sgL τ, rfl, by
    have : ((sg τ : Ω ≃+* Ω).toRingHom.comp ι.toRingHom) = τ.1.toRingHom :=
      RingHom.ext (fun x => sgι τ x)
    rw [this]; exact τ.2.2⟩
  have hinj : Function.Injective Fm := by
    intro τ τ' h
    have h' : C.gp (sg τ) Q = C.gp (sg τ') Q := congrArg Subtype.val h
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    rw [← sgι τ x, ← sgι τ' x]
    exact F3 _ _ (sgL τ) (sgL τ') h' x
  have hsurj : Function.Surjective Fm := by
    rintro ⟨V, σ, hσ, hV, hW⟩
    let τ : E →ₐ[k] Ω :=
      { (σ : Ω ≃+* Ω).toRingHom.comp ι.toRingHom with
        commutes' := fun c => by
          show σ (ι (algebraMap k E c)) = algebraMap k Ω c
          rw [ι.commutes]; exact K1 σ hσ c }
    have hτa : τ.comp a = ι.comp a := AlgHom.ext fun f => hσ _ (haL f)
    refine ⟨⟨τ, hτa, hW⟩, Subtype.ext ?_⟩
    show C.gp (sg ⟨τ, hτa, hW⟩) Q = V
    rw [← hV]
    exact F4 _ _ (sgL _) hσ (fun x => sgι ⟨τ, hτa, hW⟩ x)
  exact (Nat.card_congr (Equiv.ofBijective Fm ⟨hinj, hsurj⟩)).symm

end PadicSections.G.OrbitComparisonCore
