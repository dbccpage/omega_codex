import Gln.ArtinConjecture.AllFields.EveryField.Operators.MeasureConstantTerm
import Gln.ArtinConjecture.AllFields.EveryField.Operators.SemilocalMeasure
import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ThetaMeasures.ThetaMap
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open ArtinSoluble.L.Loc (Curve Model Z2)
open IsLocalRing (maximalIdeal)

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈)
  {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L] (E : Model 𝔈 L) (s : Bool) (a b : ℕ) [NeZero a] [NeZero b]
  {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  [CommRing A] [Algebra Λ A]

open ArtinSoluble ArtinSoluble.L in
include Q in
theorem exists_univ_kappa [Nontrivial A] (root : ∃ ζ : L, IsPrimitiveRoot ζ p) (𝔟 : Bd Λ A L) {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    {D : Edge p G} {S : Vec.Site L D} (h : S.IsUniv) :
    ∃ (Φ : D.𝔸 (Witt p) →+* A) (ψ : Iwasawa (Witt p) G →+* Λ), (∀ x, Φ (algebraMap _ _ x) = algebraMap Λ A (ψ x)) ∧
      (∀ z : Witt p, ψ (algebraMap _ _ z) = algebraMap (Witt p) Λ z) ∧ (∀ u : Lˣ, ‖u.val‖ = 1 → algebraMap Λ A (ψ (Iwasawa.of _ (S.π u))) = 𝔟.char u) ∧
      (∀ U, Φ (kappa E s a b S (Witt p) U) = 𝔟.φ (kappa E s a b 𝔟.S 𝔟.Λ₀ U)) ∧
      (∀ g, ψ (Iwasawa.of _ g) - 1 ∈ maximalIdeal Λ) ∧ ∃ J : Ideal A, IsHausdorff J A ∧ ∀ x ∈ D.I (Witt p), Φ (algebraMap _ _ x) ∈ J := by
  obtain ⟨f, hf, e⟩ := h.exists_hom 𝔟.S
  obtain ⟨n, hn⟩ := 𝔟.nil
  refine ⟨𝔟.φ.comp (Edge.map hf (algebraMap _ _)), 𝔟.φ₀.comp ((Iwasawa.push _ f).toRingHom.comp (Iwasawa.mapCoeff G (algebraMap _ _))), fun x => by simp [𝔟.φ_eq],
    fun z => by simpa using 𝔟.φ₀_witt z, fun u h => by simp [Bd.char, 𝔟.φ_eq, e u h],
    fun U => congrArg 𝔟.φ (kappa_map E s a b S (Witt p) Q root 𝔟.S hf (algebraMap _ _) e (fun _ => rfl) U), fun g => ?_, (𝔟.E.𝕀 𝔟.Λ₀).map 𝔟.φ, ⟨fun x h => ?_⟩, fun x m => ?_⟩
  · have m : f g ∈ 𝔟.E.D := hf.mem g (h.D_eq.ge trivial)
    have a : Iwasawa.of _ (f g) - 1 ∈ Ideal.span {𝔟.E.T 𝔟.Λ₀} ⊔ 𝔟.E.I 𝔟.Λ₀ := ArtinSoluble.L.Edge.of_sub_one_mem_sup (E := 𝔟.E) (Λ := 𝔟.Λ₀) m
    suffices le : Ideal.span {𝔟.E.T 𝔟.Λ₀} ⊔ 𝔟.E.I 𝔟.Λ₀ ≤ (maximalIdeal Λ).comap 𝔟.φ₀ by simpa using le a
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 𝔟.small) fun x m (u : IsUnit _) => ((u.map (algebraMap Λ A)).pow n).ne_zero ?_
    rw [← 𝔟.φ_eq, ← map_pow]; exact hn (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ m) n)
  · simpa [← Ideal.map_pow, (Ideal.map_eq_bot_iff_le_ker _).2 hn] using h n
  · rw [RingHom.comp_apply, Edge.map_algebraMap]; exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (hf.I_le _ m))

variable {Λ' A' : Type} [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [IsAdicComplete (maximalIdeal Λ') Λ'] [ArtinSoluble.PComplete p Λ'] [Algebra (Witt p) Λ']
  [CommRing A'] [Algebra Λ' A']

include Q in
theorem kappa_bd_map (root : ∃ ζ : L, IsPrimitiveRoot ζ p) (φ₀ : Λ →ₐ[Witt p] Λ') [IsLocalHom φ₀] (φ : A →+* A')
    (comm : ∀ x, φ (algebraMap Λ A x) = algebraMap Λ' A' (φ₀ x)) (𝔟 : Bd Λ A L) (𝔟' : Bd Λ' A' L)
    (e : ∀ u : Lˣ, ‖u.val‖ = 1 → φ (𝔟.char u) = 𝔟'.char u) (U) :
    φ (𝔟.φ (kappa E s a b 𝔟.S 𝔟.Λ₀ U)) = 𝔟'.φ (kappa E s a b 𝔟'.S 𝔟'.Λ₀ U) := by
  obtain _ | _ := subsingleton_or_nontrivial A'
  · exact Subsingleton.elim _ _
  have := φ.domain_nontrivial
  obtain ⟨G, _, _, _, D, S, h⟩ := ArtinSoluble.L.Vec.exists_isUniv L
  obtain ⟨Φ, ψ, ha, hb, hc, hd, one, J, _, hJ⟩ := exists_univ_kappa Q E s a b root 𝔟' h
  obtain ⟨Φ', ψ', ha', hb', hc', hd', -⟩ := exists_univ_kappa Q E s a b root 𝔟 h
  have key : Φ = φ.comp Φ' := ArtinSoluble.L.Bdry.hom_ext J hJ fun x => by
    let q := (algebraMap Λ' A').rangeRestrict
    have su : Function.Surjective q := RingHom.rangeRestrict_surjective _
    have := IsLocalRing.of_surjective' q su; have := IsLocalHom.of_surjective q su
    have : q.comp ψ = q.comp (φ₀.toRingHom.comp ψ') :=
      ArtinSoluble.Iwasawa.ringHom_ext' (p := p) (maximalIdeal _) (by simpa using map_nonunit q _ (ArtinSoluble.PComplete.mem_maximalIdeal p Λ'))
        (fun g => by simpa using map_nonunit q _ (one g)) (fun z => by simp [hb, hb']) fun g => by
          obtain ⟨u, n, rfl⟩ := h.exists_unit g
          refine Subtype.ext ((hc u n).trans ?_)
          exact (e u n).symm.trans (by rw [← hc' u n, comm]; rfl)
    simpa [ha, ha', q, comm] using congrArg Subtype.val (RingHom.congr_fun this x)
  rw [← hd, ← hd', key]; rfl

end ThetaMeasures.ThetaMap
