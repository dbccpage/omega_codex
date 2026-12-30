import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Product
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Generic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open Transfer Product
open scoped Pointwise

namespace Product

theorem exists_etale_inv_mem {k K : Type} [CommRing k] [Field K] [Algebra k K] {R V : Subalgebra k K} (hV : R ≤ V)
    {b : R} (h₀ : b.1 ≠ 0) (hb : b.1⁻¹ ∈ V) :
    ∃ R' ≤ V, b.1⁻¹ ∈ R' ∧ ∃ h : R ≤ R', (Subalgebra.inclusion h).toRingHom.Etale := by
  let R' := Algebra.adjoin R {b.1⁻¹}
  have hinv : b.1⁻¹ ∈ R' := Algebra.self_mem_adjoin_singleton _ _
  have hpow : ∀ f ∈ R', ∃ n, f * b.1 ^ n ∈ R := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact ⟨1, by simp [Set.mem_singleton_iff.1 hf, h₀]⟩
    | algebraMap r => exact ⟨0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨⟨m, hm⟩, n, hn⟩ := And.intro hf hg
      exact ⟨m + n, by convert add_mem (mul_mem hm (pow_mem b.2 n)) (mul_mem hn (pow_mem b.2 m)) using 1; ring⟩
    | mul f g _ _ hf hg =>
      obtain ⟨⟨m, hm⟩, n, hn⟩ := And.intro hf hg
      exact ⟨m + n, by convert mul_mem hm hn using 1; ring⟩
  have : IsLocalization.Away b R' := .mk b (.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h₀)))
    (fun f => (hpow f f.2).imp fun _ hn => ⟨⟨_, hn⟩, rfl⟩)
    fun _ _ e => ⟨0, congrArg _ (Subtype.ext (congrArg (fun f : R' => f.1) e))⟩
  refine ⟨R'.restrictScalars k, fun f hf => ?_, hinv, fun f hf => R'.algebraMap_mem ⟨f, hf⟩,
    RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (A := R') b)⟩
  obtain ⟨n, hn⟩ := hpow f hf
  simpa [h₀] using mul_mem (hV hn) (pow_mem hb n)

theorem etale_of_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {f : A →+* B} {g : B →+* C}
    (h : (g.comp f).Etale) (hf : f.FormallyUnramified) (hfg : f.FiniteType) : g.Etale := by
  algebraize [f, g, g.comp f]
  exact ⟨.of_restrictScalars (R := A), .of_restrict_scalars_finitePresentation A B C⟩

theorem exists_etale_extension {k F K C : Type} [CommRing k] [Field F] [Field K] [CommRing C] [Algebra k F]
    [Algebra k K] [Algebra k C] {j : F →ₐ[k] K} {i : C →ₐ[k] K} {B B' : Subalgebra k F} {hB : B ≤ B'}
    (hur : (Subalgebra.inclusion hB).toRingHom.FormallyUnramified) {u : Finset F}
    (hu : Algebra.adjoin k (u : Set F) = B') {b : F} (hb : b ∈ B) (hbu : ∀ f ∈ u, b * f ∈ B) {R V : Subalgebra k K}
    (hV : R ≤ V) (h₀ : j b ≠ 0) (hinv : (j b)⁻¹ ∈ V) {ψ : C →ₐ[k] R} {φ : B →ₐ[k] R} (eψ : ∀ a, ψ a = i a)
    (eφ : ∀ f, φ f = j f) (hψ : ψ.toRingHom.Etale) (hφ : φ.toRingHom.Etale) :
    ∃ (R : Subalgebra k K) (ψ : C →ₐ[k] R) (φ : B' →ₐ[k] R),
      R ≤ V ∧ (∀ a, ψ a = i a) ∧ (∀ f, φ f = j f) ∧ ψ.toRingHom.Etale ∧ φ.toRingHom.Etale := by
  have hj : ∀ f ∈ B, j f ∈ R := fun f hf => eφ ⟨f, hf⟩ ▸ (φ _).2
  obtain ⟨R', hV', hinv', hle, he⟩ := exists_etale_inv_mem hV (b := ⟨_, hj b hb⟩) h₀ hinv
  have hj' : B' ≤ R'.comap j := hu ▸ Algebra.adjoin_le fun f hf => by
    simpa [h₀] using mul_mem hinv' (hle (hj _ (hbu f hf)))
  refine ⟨R', (Subalgebra.inclusion hle).comp ψ, (j.comp B'.val).codRestrict R' fun f => hj' f.2, hV', eψ,
    fun _ => rfl, RingHom.Etale.stableUnderComposition _ _ hψ he, etale_of_comp ?_ hur
      (.of_comp_finiteType (f := algebraMap k _) (RingHom.finiteType_algebraMap.2 (B'.fg_iff_finiteType.1 ⟨u, hu⟩)))⟩
  convert RingHom.Etale.stableUnderComposition _ _ hφ he using 1
  exact RingHom.ext fun f => Subtype.ext (eφ f).symm

variable {F : Type} [Field F] [Algebra Qbar F] {X : IntermediateField Qbar F} {t t' : Set F} {s s' : F}

theorem formallyUnramified_inclusion (ht : IsLinearSystem X t) (ht' : IsLinearSystem X t')
    (h : ∀ z : Point F, z.stalk X t ⊆ z.stalk X t') (hs : s ∈ t) (hs' : s' ∈ t') :
    (Subalgebra.inclusion (chart_right_le (K := X) ht ht' hs hs')).toRingHom.FormallyUnramified := by
  let := (Subalgebra.inclusion (chart_right_le (K := X) ht ht' hs hs')).toRingHom.toAlgebra
  refine ⟨(Submodule.subsingleton_iff (chart X (t * t') (s * s'))).1 (subsingleton_of_top_le_bot ?_)⟩
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le, Set.range_subset_iff]
  exact derivation_mem ht ht' h hs hs' _ (Derivation.map_algebraMap _)

end Product

theorem IsAbove.isCompactLevel_prod {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} {𝒳 : Moduli.GenericCurve g P}
    {N : OpenNormalSubgroup P} {A A' : Transfer.PeriodMap p 𝒳.F} (h : IsAbove A' A) (hψ : A'.ψ = A.ψ)
    (hA : 𝒳.IsCompactLevel N A'.X A'.t) : 𝒳.IsCompactLevel N (h.prod hψ).X (h.prod hψ).t := by
  change 𝒳.IsCompactLevel N A'.X (A.t * A'.t)
  have ht := h.isLinearSystem
  have ht' := A'.isLinearSystem
  refine ⟨hA.le, hA.fg, ht.mul ht', (h.prod hψ).one_mem, fun M w hw => ?_⟩
  obtain ⟨s', hs', R, ψ, φ, hR, eψ, eφ, hψe, hφe⟩ := hA.exists_etale M w hw
  have hφ : ∀ f ∈ chart A'.X A'.t s', 𝒳.val f ∈ R := fun f hf => eφ ⟨f, hf⟩ ▸ (φ _).2
  have hz' : (w.comap 𝒳.val).InChart A'.t s' := ⟨hs', fun _ ha => hR _ (hφ _ (div_mem_chart ht' hs' ha))⟩
  obtain ⟨s, hz⟩ := ht.exists_inChart (w.comap 𝒳.val)
  obtain ⟨u, hu⟩ := chart_fg (ht.mul ht') (hz.mul hz').1 hA.fg
  obtain ⟨b, hb, h₀, hbu⟩ := hz'.exists_denominator ht' u.finite_toSet fun f hf =>
    (stalk_mul ht ht' (h.stalk_eq _).ge).le ((hz.mul hz').mem_stalk (hu.le (Algebra.subset_adjoin hf)))
  rw [Point.value_comap] at h₀
  exact ⟨_, (hz.mul hz').1, exists_etale_extension (V := w.subalgebra)
    (formallyUnramified_inclusion ht ht' (fun z => (h.stalk_eq z).ge) hz.1 hs') hu hb hbu hR
    (w.ne_zero_of_value_ne_zero h₀) (w.inv_mem h₀) eψ eφ hψe hφe⟩

end MainClauses.AnabelianReciprocity.Forms.Hecke
