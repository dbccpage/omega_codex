import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.Genus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Genus
open CategoryTheory AlgebraicGeometry SectionsAndComplements.SchemesToFields SectionsAndComplements.FunctionField₂ KaehlerDifferential

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mem_range_of_regular (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra A F]
    [IsScalarTower k A F] [IsFractionRing A F] {ω : Ω[F⁄k]} (hω : ω ∈ regular k F) :
    ω ∈ LinearMap.range (map k k A F) := by
  set M := LinearMap.range (map k k A F)
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (M.comap (LinearMap.toSpanSingleton A _ ω))
    (by simpa [Ideal.ne_top_iff_one] using hn)
  have hbot : m ≠ ⊥ := by
    rintro rfl
    have := isLocalizedModule_map k A F (nonZeroDivisors A)
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors A) (map k k A F) ω
    exact nonZeroDivisors.ne_zero s.2 (hle ⟨x, hs.symm⟩)
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨m, hm.isPrime, hbot⟩
  have hv : IsPlace k (v.valuationSubringAtPrime F) := by
    refine ⟨?_, fun a => ⟨algebraMap k A a, 1, one_mem _, by
      simp [IsScalarTower.algebraMap_apply k A F]⟩⟩
    rw [v.valuationSubringAtPrime_eq_valuationSubring]
    simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    infer_instance
  have h := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hω _) hv
  suffices ∃ c ∈ m.primeCompl, c • ω ∈ M from let ⟨_, hc, h⟩ := this; hc (hle h)
  clear hle hn hω
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨a, a', ha, rfl⟩, _, ⟨b, b', hb, rfl⟩, rfl⟩ := hx
    have hne {c : A} (hc : c ∈ m.primeCompl) : algebraMap A F c ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (m.primeCompl_le_nonZeroDivisors hc)
    have ha₀ := hne ha
    have hb₀ := hne hb
    refine ⟨a' * (b' * b'), mul_mem ha (mul_mem hb hb), (a * b') • D k A b - (a * b) • D k A b', ?_⟩
    simp only [map_sub, map_smul, map_D, Derivation.leibniz, Derivation.leibniz_inv]
    simp only [← algebraMap_smul F (R := A), map_mul]
    match_scalars <;> field_simp
  | zero => exact ⟨1, one_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hx⟩ := hx
    obtain ⟨d, hd, hy⟩ := hy
    refine ⟨c * d, mul_mem hc hd, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm c d x]
    exact add_mem (M.smul_mem d hx) (M.smul_mem c hy)
  | smul a x _ hx =>
    obtain ⟨c, hc, hx⟩ := hx
    exact ⟨c, hc, smul_comm a c x ▸ M.smul_of_tower_mem a hx⟩

variable {X : Over (Spec (.of k))} [SmoothOfRelativeDimension 1 X.hom] (G : Generic X F)

theorem exists_form {ω : Ω[F⁄k]} (hω : ω ∈ regular k F) : ∃ s : SectionsAndComplements.forms X,
    ∀ (U : X.left.affineOpens) (h : (U.1 : Set X.left).Nonempty),
      kaehlerMap (evK G.overK U.2 (G.top_le h)) (s.1 U) = ω := by
  have (U : X.left.affineOpens) : ∃ s, ∀ h : (U.1 : Set X.left).Nonempty,
      kaehlerMap (evK G.overK U.2 (G.top_le h)) s = ω := by
    by_cases h : (U.1 : Set X.left).Nonempty
    · let := (evK G.overK U.2 (G.top_le h)).toAlgebra
      have := IsScalarTower.of_algHom (evK G.overK U.2 (G.top_le h))
      have := G.dedekind U.2 h
      have := G.frac U.2 h
      obtain ⟨s, hs⟩ := mem_range_of_regular (SectionsAndComplements.Fn X U.1) hω
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, (absurd · h)⟩
  choose s hs using this
  refine ⟨⟨s, fun U V hle => ?_⟩, hs⟩
  rcases (V.1 : Set X.left).eq_empty_or_nonempty with hV | hV
  · have : Subsingleton (SectionsAndComplements.Fn X V.1) := by
      rw [show V.1 = ⊥ from TopologicalSpace.Opens.ext hV]
      exact inferInstanceAs (Subsingleton Γ(X.left, ⊥))
    exact (Module.subsingleton (SectionsAndComplements.Fn X V.1) Ω[SectionsAndComplements.Fn X V.1⁄k]).elim _ _
  have hU : (U.1 : Set X.left).Nonempty := hV.mono hle
  have := G.dedekind V.2 hV
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  have : Algebra.Smooth k (SectionsAndComplements.Fn X V.1) :=
    (RingHom.Smooth.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of k)).inv _).2
      (X.hom.smooth_appLE (isAffineOpen_top _) V.2 le_top)
  refine kaehlerMap_injective _ (G.frac V.2 hV) ((kaehlerMap_kaehlerMap₂ (SectionsAndComplements.res X hle) _ _).trans ?_)
  rw [evalAlgHom_comp_res G.overK U.2 V.2 hle (G.top_le hU), hs U hU, hs V hV]

include G in
theorem genus_eq_functionField [IsProper X.hom] : SectionsAndComplements.genus X = genus k F := by
  obtain ⟨U, hU, hne, h⟩ := exists_affine G.η
  let Φ : SectionsAndComplements.forms X →ₗ[k] Ω[F⁄k] :=
    (kaehlerMap (evK G.overK hU h)).comp
      ((LinearMap.proj (⟨U, hU⟩ : X.left.affineOpens)).comp (SectionsAndComplements.forms X).subtype)
  refine G.genus_le.antisymm ((Submodule.rank_mono fun ω hω => ?_).trans (rank_range_le Φ))
  obtain ⟨s, hs⟩ := exists_form G hω
  exact ⟨s, hs ⟨U, hU⟩ hne⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.Genus
