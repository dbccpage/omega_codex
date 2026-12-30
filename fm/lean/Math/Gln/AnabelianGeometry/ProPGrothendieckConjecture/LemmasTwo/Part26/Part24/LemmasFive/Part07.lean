import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open scoped Classical
open Multiplicative
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {U V : Subgroup X.P} {l : ℕ} [nV : V.Normal] [Fintype (X.P ⧸ V)] {u : Subgroup (X.P ⧸ V) → ℤ_[p]} (hy : ElementaryAbelianQuotient X U V l u)
include hy
omit [Fintype (X.P ⧸ V)] in
theorem imageInQuotient_sup_of_ne_lines {H H' : Subgroup X.P} (hH : IsLineSubgroup X U V l H) (hH' : IsLineSubgroup X U V l H') (ne : H ≠ H') : imageInQuotient X V H ⊔ imageInQuotient X V H' = imageInQuotient X V U := by
  rw [← Subgroup.map_sup]
  refine congrArg _ (le_antisymm (sup_le hH.2.1 hH'.2.1) (le_of_isLineSubgroup_lt hy hH le_sup_left (sup_le hH.2.1 hH'.2.1) fun c => ?_))
  have h1 : H' ≤ H := le_sup_right.trans c
  by_cases h2 : H ≤ H'
  · exact ne (le_antisymm h2 h1)
  · have := Subgroup.relIndex_eq_one.2 (le_of_isLineSubgroup_lt hy hH' h1 hH.2.1 h2)
    rw [hH.2.2] at this
    exact hy.lp.one_lt.ne' this
theorem lineIdempotent_mul_eq_zero_of_ne {H H' : Subgroup X.P} (hH : IsLineSubgroup X U V l H) (hH' : IsLineSubgroup X U V l H') (ne : H ≠ H') : lineIdempotent X U V u H * lineIdempotent X U V u H' = 0 :=
  relativeAverageProjection_mul_eq_zero hy.hu (Subgroup.map_mono hH.2.1) (Subgroup.map_mono hH'.2.1) (imageInQuotient_sup_of_ne_lines hy hH hH' ne) (imageInQuotient_mul_comm hy)
theorem lineIdempotent_mul_self {H : Subgroup X.P} (hH : IsLineSubgroup X U V l H) : lineIdempotent X U V u H * lineIdempotent X U V u H = lineIdempotent X U V u H := relativeAverageProjection_idempotent hy.hu (Subgroup.map_mono hH.2.1)
variable (s : Finset (Subgroup X.P)) (hs : ∀ H ∈ s, IsLineSubgroup X U V l H)
include hs
theorem homClassModule_subgroup_family_lemma {H : Subgroup X.P} (hH : H ∈ s) {x : HomClassModule p (P := V)} (h : lineIdempotent X U V u H x = x) : (∑ K ∈ s, lineIdempotent X U V u K) x = x := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single H (fun K hK n => by rw [← h, ← Module.End.mul_apply, lineIdempotent_mul_eq_zero_of_ne hy (hs K hK) (hs H hH) n, LinearMap.zero_apply]) fun n => (n hH).elim, h]
theorem v1_es2 {H : Subgroup X.P} (hH : H ∈ s) (x : HomClassModule p (P := V)) : lineIdempotent X U V u H ((∑ K ∈ s, lineIdempotent X U V u K) x) = lineIdempotent X U V u H x := by
  rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single H (fun K hK n => by rw [← Module.End.mul_apply, lineIdempotent_mul_eq_zero_of_ne hy (hs H hH) (hs K hK) n.symm, LinearMap.zero_apply]) fun n => (n hH).elim,
    ← Module.End.mul_apply, lineIdempotent_mul_self hy (hs H hH)]
theorem v1_to {E : V → ℤ_[p]} : E ∈ ClassSubmoduleOfSubgroups X U V l (s : Set (Subgroup X.P)) ↔ ∃ h : E ∈ HomClassModule p, (∑ K ∈ s, lineIdempotent X U V u K) ⟨E, h⟩ = ⟨E, h⟩ := by
  refine ⟨fun h => Submodule.span_induction (p := fun E _ => ∃ h : E ∈ HomClassModule p, (∑ K ∈ s, lineIdempotent X U V u K) ⟨E, h⟩ = ⟨E, h⟩) (fun E hE => ?_) ⟨(HomClassModule p).zero_mem, map_zero _⟩ (fun x y _ _ a b => ?_) (fun t x _ a => ?_) h, fun ⟨h, e⟩ => ?_⟩
  · obtain ⟨H, hH, m⟩ := Set.mem_iUnion₂.1 hE
    obtain ⟨h, e⟩ := v1_tl1 hy (hs H hH) m
    exact ⟨h, homClassModule_subgroup_family_lemma hy s hs hH e⟩
  · obtain ⟨h1, e1⟩ := a
    obtain ⟨h2, e2⟩ := b
    exact ⟨(HomClassModule p).add_mem h1 h2, (map_add _ (⟨x, h1⟩ : HomClassModule p (P := V)) ⟨y, h2⟩).trans (by rw [e1, e2]; rfl)⟩
  · obtain ⟨h1, e1⟩ := a
    exact ⟨(HomClassModule p).smul_mem t h1, (map_smul _ t (⟨x, h1⟩ : HomClassModule p (P := V))).trans (by rw [e1]; rfl)⟩
  · have := congrArg Subtype.val e
    rw [LinearMap.sum_apply, Submodule.coe_sum] at this
    rw [← show _ = E from this]
    exact Submodule.sum_mem _ fun H hH => Submodule.subset_span (Set.mem_iUnion₂.2 ⟨H, hH, v1_tl2 hy (hs H hH) _ (by rw [← Module.End.mul_apply, lineIdempotent_mul_self hy (hs H hH)])⟩)
omit hs in
theorem v1_t1 {H : Subgroup X.P} (hH : IsLineSubgroup X U V l H) {E : V → ℤ_[p]} : E ∈ ClassSubmoduleOfSubgroups X U V l {H} ↔ ∃ h : E ∈ HomClassModule p, lineIdempotent X U V u H ⟨E, h⟩ = ⟨E, h⟩ := by
  have := v1_to hy {H} (fun K hK => (Finset.mem_singleton.1 hK) ▸ hH) (E := E)
  rwa [Finset.coe_singleton, Finset.sum_singleton] at this
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
