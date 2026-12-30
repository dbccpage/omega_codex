import Gln.AlgebraicGeometry.Flattening.Separation.PrincipalIdeal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Scheme IdealSheafData

universe u

namespace FlatteningTheory
namespace Sep

variable {S X : Scheme.{u}} {f : X ⟶ S}

lemma side (hZ : RowCentre.{u}) (hM : RowModify.{u}) [CompactSpace S] [QuasiSeparatedSpace S] {V : X.Opens}
    (hV : IsCompact (V : Set X)) (c : Cpt f V) {G : V.toScheme.Opens} (hG : IsCompact (G : Set V.toScheme)) :
    ∃ a b : c.P.IdealSheafData, FinType b ∧ (∀ x, c.j x ∈ a.support ↔ x ∉ G) ∧
      (∀ y, y ∈ b.support ↔ y ∉ Set.range c.j) ∧ ∀ n, ∃ (d : Cpt f V) (β : d.P ⟶ c.P), d.j ≫ β = c.j ∧ β ≫ c.g = d.g ∧
        (∀ x, d.j x ∉ ((a ⊔ b ^ (n + 1)).comap β).support) ∧
        ∀ y, (∃ O : d.P.Opens, IsCompact (O : Set d.P) ∧ d.j ⁻¹ᵁ O ≤ G ∧ y ∈ O) ∨
          IsLeMulPointIdeal (a.comap β) ((a ⊔ b ^ (n + 1)).comap β) y := by
  have := QuasiCompact.compactSpace_of_compactSpace c.g
  have := quasiSeparatedSpace_of_quasiSeparated c.g
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.1 hV
  obtain ⟨a, fa, sa⟩ := (hZ c.P (c.j ''ᵁ G) (hG.image c.j.continuous)).1
  obtain ⟨b, fb, sb⟩ := (hZ c.P c.j.opensRange (isCompact_range c.j.continuous)).1
  have ma : ∀ x, c.j x ∈ a.support ↔ x ∉ G := fun x =>
    (Set.ext_iff.1 sa _).trans (not_congr c.j.isOpenEmbedding.injective.mem_set_image)
  refine ⟨a, b, fb, ma, Set.ext_iff.1 sb, fun n => ?_⟩
  have sK : ((a ⊔ b ^ (n + 1)).support : Set c.P) = (Set.range c.j)ᶜ := by
    rw [support_sup, support_pow_succ, Closeds.coe_inf, sa, sb]
    exact Set.inter_eq_right.2 (Set.compl_subset_compl.2 (Set.image_subset_range _ _))
  obtain ⟨d, β, bl, e₁, e₂, -⟩ := hM S X f V c _ (fun W => by
    rw [ideal_sup, ideal_pow]; exact Submodule.FG.sup (fa W) (Submodule.FG.pow (fb W) _)) sK
  have m : ∀ x, β (d.j x) = c.j x := fun x => by rw [← Hom.comp_apply, e₁]
  have nK : ∀ x, d.j x ∉ ((a ⊔ b ^ (n + 1)).comap β).support := fun x h => sK.le (mem_comap.1 h) ⟨x, (m x).symm⟩
  exact ⟨d, β, e₁, e₂, nK, fun y => (support_subset_or_isLeMulPointIdeal bl.cartier (comap_mono β le_sup_left) y).imp_left fun ⟨O, k, hy, H⟩ =>
    ⟨O, k, fun x hx => by_contra fun h => nK x (H _ hx (mem_comap.2 (m x ▸ (ma x).2 h))), hy⟩⟩

variable {U₁ U₂ : X.Opens}

lemma cpt [QuasiSeparatedSpace X] (k₁ : IsCompact (U₁ : Set X)) (k₂ : IsCompact (U₂ : Set X)) :
    IsCompact ((U₁.ι ⁻¹ᵁ U₂ : U₁.toScheme.Opens) : Set U₁.toScheme) :=
  U₁.ι.isOpenEmbedding.isInducing.isCompact_iff.2 (by
    rw [show ((U₁.ι ⁻¹ᵁ U₂ : U₁.toScheme.Opens) : Set U₁.toScheme) = U₁.ι ⁻¹' U₂ from rfl,
      Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    exact QuasiSeparatedSpace.inter_isCompact _ _ U₂.2 k₂ U₁.2 k₁)

variable (c₁ : Cpt f U₁) (c₂ : Cpt f U₂)

lemma e₁ (x) : p₁ c₁ c₂ ((gr c₁ c₂).toImage x) = c₁.j (X.homOfLE inf_le_left x) := by
  rw [← Hom.comp_apply, ← Hom.comp_apply, p₁, Hom.toImage_imageι_assoc, gr, pullback.lift_fst]

lemma e₂ (x) : p₂ c₁ c₂ ((gr c₁ c₂).toImage x) = c₂.j (X.homOfLE inf_le_right x) := by
  rw [← Hom.comp_apply, ← Hom.comp_apply, p₂, Hom.toImage_imageι_assoc, gr, pullback.lift_snd]

lemma cp [CompactSpace S] : CompactSpace (gr c₁ c₂).image :=
  QuasiCompact.compactSpace_of_compactSpace ((gr c₁ c₂).imageι ≫ pullback.fst _ _ ≫ c₁.g)

lemma ml {U V W : X.Opens} (h : U ≤ V) (h' : U ≤ W) (x) : X.homOfLE h x ∈ V.ι ⁻¹ᵁ W := by
  change V.ι (X.homOfLE h x) ∈ W
  rw [← Hom.comp_apply, homOfLE_ι]; exact h' x.2

end Sep
open _root_.FlatteningTheory.Sep

theorem rowSep (hC : RowComap.{u}) (hZ : RowCentre.{u}) (hM : RowModify.{u}) (hG : RowGraph.{u})
    (hP : RowPersist.{u}) : RowSep.{u} := by
  intro S X _ _ f _ _ U₁ U₂ k₁ k₂ c₁ c₂
  have := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨a₁, b₁, f₁, sa₁, sb₁, H₁⟩ := side hZ hM k₁ c₁ (cpt k₁ k₂)
  obtain ⟨a₂, b₂, f₂, sa₂, sb₂, H₂⟩ := side hZ hM k₂ c₂ (cpt k₂ k₁)
  have := cp c₁ c₂
  obtain ⟨n, hn⟩ := pw (A := a₁.comap (p₁ c₁ c₂) * a₂.comap (p₂ c₁ c₂)) (B := b₁.comap (p₁ c₁ c₂) * b₂.comap (p₂ c₁ c₂))
    (fun z hz => by_contra fun h => by
      rw [mem_mul, mem_comap, mem_comap] at hz h
      rw [sb₁, sb₂, ← not_and_or, not_not] at h
      obtain ⟨x, rfl⟩ := (hG S X f U₁ U₂ k₁ k₂ c₁ c₂).2.2 z (.inr (.inr h))
      rw [e₁, e₂, sa₁, sa₂] at hz
      exact hz.elim (· (ml _ inf_le_right x)) (· (ml _ inf_le_left x)))
    fun z => by
      obtain ⟨V₁, h₁, -⟩ := aff (z := p₁ c₁ c₂ z) (O := ⊤) trivial
      obtain ⟨V₂, h₂, -⟩ := aff (z := p₂ c₁ c₂ z) (O := ⊤) trivial
      obtain ⟨W, hz, le⟩ := aff (z := z) (O := p₁ c₁ c₂ ⁻¹ᵁ V₁.1 ⊓ p₂ c₁ c₂ ⁻¹ᵁ V₂.1) ⟨h₁, h₂⟩
      refine ⟨W, hz, ?_⟩
      rw [ideal_mul, Pi.mul_apply, hC _ _ _ _ V₁ W (le.trans inf_le_left), hC _ _ _ _ V₂ W (le.trans inf_le_right)]
      exact ((f₁ V₁).map _).mul ((f₂ V₂).map _)
  obtain ⟨d₁, β₁, j₁, g₁, n₁, D₁⟩ := H₁ n
  obtain ⟨d₂, β₂, j₂, g₂, n₂, D₂⟩ := H₂ n
  clear H₁ H₂
  rw [mul_pow] at hn
  obtain ⟨γ, γ₁, γ₂, -⟩ := (hP S X f U₁ U₂ k₁ k₂ c₁ c₂ d₁ d₂ β₁ β₂ j₁ j₂ g₁ g₂).1
  have := cp d₁ d₂
  have := (hG S X f U₁ U₂ k₁ k₂ d₁ d₂).2.1
  have : ∀ z, ∃ (O₁ : d₁.P.Opens) (O₂ : d₂.P.Opens), IsCompact (O₁ : Set d₁.P) ∧ IsCompact (O₂ : Set d₂.P) ∧
      d₁.j ⁻¹ᵁ O₁ ≤ U₁.ι ⁻¹ᵁ U₂ ∧ d₂.j ⁻¹ᵁ O₂ ≤ U₂.ι ⁻¹ᵁ U₁ ∧ z ∈ p₁ d₁ d₂ ⁻¹ᵁ O₁ ⊔ p₂ d₁ d₂ ⁻¹ᵁ O₂ := fun z => by
    obtain ⟨O, k, e, h⟩ | s₁ := D₁ (p₁ d₁ d₂ z)
    · exact ⟨O, ⊥, k, isCompact_empty, e, fun _ h => h.elim, Opens.mem_sup.2 (.inl h)⟩
    obtain ⟨O, k, e, h⟩ | s₂ := D₂ (p₂ d₁ d₂ z)
    · exact ⟨⊥, O, isCompact_empty, k, fun _ h => h.elim, e, Opens.mem_sup.2 (.inr h)⟩
    obtain ⟨O, hz, H⟩ := key hC _ _ s₁ s₂ (by
      have := comap_mono γ (alg hn)
      simp only [← comap_comp, ← γ₁, ← γ₂]
      simpa only [comap_comp, comap_sup, idealSheaf_comap_mul hC, cpow hC] using this)
    obtain ⟨x, hx⟩ := (gr d₁ d₂).toImage.denseRange.exists_mem_open O.2 ⟨z, hz⟩
    have := H _ hx
    rw [mem_mul, mem_comap, mem_comap (g := p₂ d₁ d₂), e₁, e₂] at this
    exact (this.elim (n₁ _) (n₂ _)).elim
  choose O₁ O₂ l₁ l₂ m₁ m₂ hz using this
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ fun z => (Opens.isOpen _).mem_nhds (hz z)
  obtain ⟨Q₁, q₁, r₁, s₁⟩ := fin d₁.j (cpt k₁ k₂) t l₁ m₁
  obtain ⟨Q₂, q₂, r₂, s₂⟩ := fin d₂.j (cpt k₂ k₁) t l₂ m₂
  refine ⟨d₁, d₂, Q₁, Q₂, q₁, q₂, r₁, r₂, fun y => ?_⟩
  obtain ⟨z, hz, h⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ y))
  exact (Opens.mem_sup.1 h).imp (s₁ z hz ·) (s₂ z hz ·)

end FlatteningTheory
