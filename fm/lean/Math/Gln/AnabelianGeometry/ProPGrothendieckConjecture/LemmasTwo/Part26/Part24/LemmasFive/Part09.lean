import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open scoped Classical
open Multiplicative
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {U V : Subgroup X.P} {l : ℕ} [nV : V.Normal] [Fintype (X.P ⧸ V)] {u : Subgroup (X.P ⧸ V) → ℤ_[p]}
theorem v1_fin {𝓗 : Set (Subgroup X.P)} (h : ∀ H ∈ 𝓗, V ≤ H) : 𝓗.Finite := by
  have : Finite (Subgroup (X.P ⧸ V)) := Finite.of_injective (fun B : Subgroup (X.P ⧸ V) => (B : Set (X.P ⧸ V))) SetLike.coe_injective
  refine Set.Finite.of_finite_image (f := fun H : Subgroup X.P => H.map (QuotientGroup.mk' V)) (Set.toFinite _) fun H hH H' hH' e => ?_
  have := congrArg (Subgroup.comap (QuotientGroup.mk' V)) e
  rwa [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 (h H hH), sup_eq_left.2 (h H' hH')] at this
variable (hy : ElementaryAbelianQuotient X U V l u)
include hy
theorem v1_ind {𝓗 : Set (Subgroup X.P)} (h : ∀ H ∈ 𝓗, IsLineSubgroup X U V l H) : iSupIndep fun H : 𝓗 => ClassSubmoduleOfSubgroups X U V l {H.1} := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have le : (⨆ (j : 𝓗) (_ : j ≠ i), ClassSubmoduleOfSubgroups X U V l {j.1}) ≤ (LinearMap.ker (lineIdempotent X U V u i.1)).map (HomClassModule p).subtype := iSup₂_le fun j hj y hy' => by
    obtain ⟨h1, e⟩ := (v1_t1 hy (h j j.2)).1 hy'
    exact ⟨⟨y, h1⟩, by rw [SetLike.mem_coe, LinearMap.mem_ker, ← e, ← Module.End.mul_apply, lineIdempotent_mul_eq_zero_of_ne hy (h i i.2) (h j j.2) fun c => hj (Subtype.ext c.symm), LinearMap.zero_apply], rfl⟩
  obtain ⟨y, y0, rfl⟩ := le hx'
  obtain ⟨h1, e⟩ := (v1_t1 hy (h i i.2)).1 hx
  have : y = 0 := e.symm.trans (LinearMap.mem_ker.1 y0)
  rw [this]; rfl
theorem v1_dec (s : Finset (Subgroup X.P)) (hs : ∀ H ∈ s, IsLineSubgroup X U V l H) (S : Submodule ℤ_[p] (V → ℤ_[p]))
    (hS : ∀ g ∈ U, ∃ g', g' * g⁻¹ ∈ V ∧ ∀ E ∈ S, ∀ E', IsClassMovedBy X V (g' * · * g'⁻¹) E E' → E' ∈ S) :
    S ⊓ ClassSubmoduleOfSubgroups X U V l (s : Set (Subgroup X.P)) = ⨆ H ∈ (s : Set (Subgroup X.P)), S ⊓ ClassSubmoduleOfSubgroups X U V l {H} := by
  refine le_antisymm (fun x hx => ?_) (iSup₂_le fun H hH => inf_le_inf_left S (Submodule.span_mono (Set.biUnion_subset_biUnion_left (Set.singleton_subset_iff.2 hH))))
  obtain ⟨h1, e⟩ := (v1_to hy s hs).1 hx.2
  have st : ∀ c ∈ imageInQuotient X V U, ∀ y ∈ S.comap (HomClassModule p).subtype, quotientActionOnClasses V c y ∈ S.comap (HomClassModule p (P := V)).subtype := by
    rintro _ ⟨g, hg, rfl⟩ y hy'
    obtain ⟨g', m, k⟩ := hS g⁻¹ (U.inv_mem hg)
    have eq : ((g : X.P) : X.P ⧸ V) = ((g'⁻¹ : X.P) : X.P ⧸ V) := (QuotientGroup.eq.2 (by simpa using m)).symm
    show (quotientActionOnClasses V ((g : X.P) : X.P ⧸ V) y).1 ∈ S
    rw [eq]
    exact k y.1 hy' _ fun d d' w => congrArg y.1 (Subtype.ext (by simp [v1c, w]))
  have := congrArg Subtype.val e
  rw [LinearMap.sum_apply, Submodule.coe_sum] at this
  rw [← show _ = x from this]
  refine Submodule.sum_mem _ fun H hH => Submodule.mem_iSup_of_mem H (Submodule.mem_iSup_of_mem hH ⟨?_, ?_⟩)
  · exact relativeAverageProjection_mem_of_stable st (Subgroup.map_mono (hs H hH).2.1) (x := ⟨x, h1⟩) hx.1
  · exact (v1_t1 hy (hs H hH)).2 ⟨Subtype.property _, by rw [Subtype.coe_eta, ← Module.End.mul_apply, lineIdempotent_mul_self hy (hs H hH)]⟩
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
