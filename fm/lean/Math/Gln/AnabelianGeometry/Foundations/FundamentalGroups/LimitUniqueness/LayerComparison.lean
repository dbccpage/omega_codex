import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FrattiniImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitUniqueness.ConjugateEmbeddings
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitUniqueness.PrimitiveElementStabilizer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitUniqueness.PrimitiveElementConjugates

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

theorem ultraproduct_mk_eq_iff_eventually_eq {R : ℕ → Type} [∀ i, CommRing (R i)] {U : Ultrafilter ℕ} (f h : ∀ i, R i) :
    mk U f = mk U h ↔ ∀ᶠ i in (U : Filter ℕ), f i = h i := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ i in (U : Filter ℕ), (f - h) i = 0) ↔ _
  simp only [Pi.sub_apply, sub_eq_zero]

theorem fix_stable {F E : Type} [Field F] [Field E] [Algebra F E]
    (Hs : Subgroup (E ≃ₐ[F] E)) [Hs.Normal] (s : E ≃ₐ[F] E) (y : E)
    (hy : y ∈ IntermediateField.fixedField Hs) : s y ∈ IntermediateField.fixedField Hs := by
  rw [IntermediateField.mem_fixedField_iff] at hy ⊢
  intro f hf
  have hc : s⁻¹ * f * s⁻¹⁻¹ ∈ Hs := Subgroup.Normal.conj_mem inferInstance f hf s⁻¹
  have key := hy _ hc
  rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at key
  have := congrArg s key
  rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
  exact this

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {l m n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

theorem limit_hom_unique_of_bounded_layers [IsAlgClosed As] [Algebra.IsAlgebraic Sf As]
    (hsurj : ∀ i, Function.Surjective (nu i))
    (hker : ∀ i, (nu i).ker = FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)) l m)
    (J J' : As →+* UP U A) (nuL nuL' : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q)
    (hA : ∀ y : twT (UP U k) Sf As l (Sst S Sf pl), y ∈ FrattiniLayerField (UP U k) Sf As l m (Sst S Sf pl) →
      ∃ yi : ∀ i, twT (k i) (L i) (A i) l (Set.range fun c => S c i),
        (∀ᶠ i in (U : Filter ℕ), yi i ∈ FrattiniLayerField (k i) (L i) (A i) l m (Set.range fun c => S c i)) ∧
        J (y : As) = mk U (fun i => (yi i : A i)))
    (hB : ∃ d : ℕ, (∀ᶠ i in (U : Filter ℕ),
        FiniteDimensional (L i) (FrattiniLayerField (k i) (L i) (A i) l m (Set.range fun c => S c i)) ∧
        Module.finrank (L i) (FrattiniLayerField (k i) (L i) (A i) l m (Set.range fun c => S c i)) = d) ∧
      Module.finrank Sf (FrattiniLayerField (UP U k) Sf As l m (Sst S Sf pl)) = d)
    (hL : IsLimNu (m := m) S nu Sf iota pl As J nuL)
    (hL' : IsLimNu (m := m) S nu Sf iota pl As J' nuL') :
    ∃ q : Q, ∀ x, nuL' x = q * nuL x * q⁻¹ := by
  classical
  obtain ⟨d, hBi, hBs⟩ := hB
  obtain ⟨τ, hτ⟩ := EmbeddingsDifferByAutomorphism.exists_tau (K := Sf) J J' (fun x => by rw [hL.1 x, hL'.1 x])
  set Ts := twT (UP U k) Sf As l (Sst S Sf pl) with hTs
  have hGs : IsGalois Sf Ts := isGalois_proLTower _ _ _ l _
  let t : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) := τ.restrictNormal Ts
  have ht : ∀ y : Ts, ((t y : Ts) : As) = τ (y : As) := fun y =>
    AlgEquiv.restrictNormal_commutes τ Ts y
  obtain ⟨i0, hyp420, hi0d⟩ := hBi.exists
  have hdpos : 0 < d := by
    rw [← hi0d]
    exact Module.finrank_pos
  have : FiniteDimensional Sf (FrattiniLayerField (UP U k) Sf As l m (Sst S Sf pl)) :=
    Module.finite_of_finrank_pos (hBs ▸ hdpos)
  obtain ⟨θ, hθM, σ0, hσ0⟩ := PrimitiveElementConjugates.exists_conj Ts (FrattiniLayerField (UP U k) Sf As l m (Sst S Sf pl))
  let σ : Fin d → towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) := fun kk => σ0 (Fin.cast hBs.symm kk)
  have hσ : Function.Injective fun kk => σ kk θ := fun a b h => Fin.cast_injective _ (hσ0 h)
  obtain ⟨θi, hθi, hJθ⟩ := hA θ hθM
  have hlift : ∀ q : Q, ∃ gi : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i),
      ∀ i, nu i (gi i) = q :=
    fun q => ⟨fun i => (hsurj i q).choose, fun i => (hsurj i q).choose_spec⟩
  choose gk hgk using fun kk : Fin d => hlift (nuL (σ kk))
  have hJk : ∀ kk, J ((σ kk θ : Ts) : As) = mk U (fun i => ((gk kk i (θi i)) : A i)) :=
    fun kk => hL.2.2.2 (σ kk) (gk kk) (Filter.Eventually.of_forall (hgk kk)) θ θi hθM hθi hJθ
  have hdist : ∀ᶠ i in (U : Filter ℕ), ∀ a b : Fin d, a ≠ b →
      ((gk a i (θi i)) : A i) ≠ ((gk b i (θi i)) : A i) := by
    rw [Filter.eventually_all]; intro a
    rw [Filter.eventually_all]; intro b
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun i h => absurd hab h
    · have hne : mk U (fun i => ((gk a i (θi i)) : A i)) ≠ mk U (fun i => ((gk b i (θi i)) : A i)) := by
        rw [← hJk a, ← hJk b]
        intro h
        exact hab (hσ (Subtype.ext (J.injective h)))
      rw [Ne, ultraproduct_mk_eq_iff_eventually_eq] at hne
      have := Ultrafilter.eventually_not.mpr hne
      filter_upwards [this] with i hi _ using hi
  refine ⟨nuL t, fun x => ?_⟩
  obtain ⟨gi, hgi⟩ := hlift (nuL' x)
  obtain ⟨gi2, hgi2⟩ := hlift (nuL (t * x * t⁻¹))
  have hyM : t⁻¹ θ ∈ FrattiniLayerField (UP U k) Sf As l m (Sst S Sf pl) := fix_stable _ t⁻¹ θ hθM
  have hJ'y : J' ((t⁻¹ θ : Ts) : As) = mk U (fun i => (θi i : A i)) := by
    rw [hτ, ← ht, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hJθ]
  have e1 := hL'.2.2.2 x gi (Filter.Eventually.of_forall hgi) (t⁻¹ θ) θi hyM hθi hJ'y
  have e2 := hL.2.2.2 (t * x * t⁻¹) gi2 (Filter.Eventually.of_forall hgi2) θ θi hθM hθi hJθ
  have e3 : J' ((x (t⁻¹ θ) : Ts) : As) = J (((t * x * t⁻¹) θ : Ts) : As) := by
    rw [hτ, ← ht, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  rw [e1, e2, ultraproduct_mk_eq_iff_eventually_eq] at e3
  obtain ⟨i, hθi', ⟨hfd, hfr⟩, hdi, hei⟩ := (hθi.and (hBi.and (hdist.and e3))).exists
  have := hfd
  have : IsGalois (L i) (twT (k i) (L i) (A i) l (Set.range fun c => S c i)) := isGalois_proLTower _ _ _ l _
  have hδ : (gi2 i)⁻¹ * gi i ∈ FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)) l m := by
    apply FixedElementMembership.mem_of_fix _ _ (FrattiniSeriesMap.isClosed_frattiniSeries₂ l m) d hfr (θi i) hθi' (fun kk => gk kk i)
    · intro a b h
      by_contra hab
      exact hdi a b hab (congrArg Subtype.val h)
    · rw [AlgEquiv.mul_apply]
      have : gi i (θi i) = gi2 i (θi i) := Subtype.ext hei
      rw [this, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  rw [← hker i, MonoidHom.mem_ker, map_mul, map_inv, hgi, hgi2, inv_mul_eq_one] at hδ
  rw [← hδ, map_mul, map_mul, map_inv]

end UltralimitFunctionField
end G
end PadicSections
