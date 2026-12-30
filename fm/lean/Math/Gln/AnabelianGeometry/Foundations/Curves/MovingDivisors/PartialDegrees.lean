import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.OnePointFunction
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem partial_degree_one_add_simple_pole (h2 : M2) (M : GaussModel b F) (T : Set M.SpecialFibrePlace) (hbad : ∀ v, ¬ M.Gd v → v ∈ T)
    (Q : HPlace Ω F) (w : M.SpecialFibrePlace) (hw : M.Gd w) (hwT : w ∈ T) (hQ : M.PlaceReducesTo₂ Q w)
    (Ef : HDiv Ω F) (e' : ∀ j, HDiv κ (M.Fb j)) (hEfQ : Ef Q = -1)
    (hsupp : ∀ R, R ≠ Q → Ef R ≠ 0 → ∀ v, M.PlaceReducesTo₂ R v → v ∉ T)
    (hcn : ∀ v, M.Gd v → (Ef.sum fun R n => if M.PlaceReducesTo₂ R v then n else 0) = e' v.1 v.2)
    (h0 : ∀ j, j ≠ w.1 → e' j = 0) (hT : ∀ v ∈ T, v ≠ w → e' v.1 v.2 = 0) (hew : e' w.1 w.2 = -1)
    (hdeg : ((e' w.1).sum fun _ n => n) = 0) (δ : HPlace Ω F → M.SpecialFibrePlace) (hδ : ∀ R, M.PlaceReducesTo₂ R (δ R)) :
    (∀ R ∈ (Ef + Finsupp.single Q 1).support, M.Gd (δ R) ∧ δ R ∉ T) ∧
    ∀ j, ((Ef + Finsupp.single Q 1).sum fun R n => if (δ R).1 = j then n else 0) =
      if j = w.1 then 1 else 0 := by
  set D0 := Ef + Finsupp.single Q (1 : ℤ) with hD0
  have hD0Q : D0 Q = 0 := by rw [hD0, Finsupp.add_apply, Finsupp.single_eq_same, hEfQ]; norm_num
  have hD0R : ∀ R, R ≠ Q → D0 R = Ef R := fun R h => by
    rw [hD0, Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero]
  have hS : ∀ R ∈ D0.support, R ≠ Q ∧ Ef R ≠ 0 := by
    intro R hR
    have hR' := Finsupp.mem_support_iff.1 hR
    have hRQ : R ≠ Q := fun h => hR' (h ▸ hD0Q)
    exact ⟨hRQ, by rw [← hD0R R hRQ]; exact hR'⟩
  have hgood : ∀ R ∈ D0.support, M.Gd (δ R) ∧ δ R ∉ T := by
    intro R hR
    obtain ⟨hRQ, hE⟩ := hS R hR
    have hnT := hsupp R hRQ hE (δ R) (hδ R)
    exact ⟨Classical.byContradiction fun h => hnT (hbad _ h), hnT⟩
  refine ⟨hgood, fun j => ?_⟩
  set S := D0.support with hSdef
  have exists_place_above₆ : ∀ v ∈ S.image δ, ∑ R ∈ S with δ R = v, D0 R = e' v.1 v.2 := by
    intro v hv
    obtain ⟨R0, hR0, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨hg0, hnT0⟩ := hgood R0 hR0
    have e1 : ∑ R ∈ S with δ R = δ R0, D0 R = ∑ R ∈ S, if M.PlaceReducesTo₂ R (δ R0) then D0 R else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun R hR => ?_
      have hiff : δ R = δ R0 ↔ M.PlaceReducesTo₂ R (δ R0) := ⟨fun h => h ▸ hδ R,
        fun h => (eq_of_Ov_of_Gd h2 M (hgood R hR).1 (hδ R) h).symm⟩
      simp only [hiff]
    rw [e1]
    have e2 : (∑ R ∈ S, if M.PlaceReducesTo₂ R (δ R0) then D0 R else 0) =
        D0.sum fun R n => if M.PlaceReducesTo₂ R (δ R0) then n else 0 := by simp only [Finsupp.sum, hSdef]
    rw [e2, hD0, Finsupp.sum_add_index' (fun _ => by simp) (fun R a c => by split_ifs <;> simp),
      Finsupp.sum_single_index (by simp), hcn _ hg0]
    have hQn : ¬ M.PlaceReducesTo₂ Q (δ R0) := fun h => hnT0 (by rw [eq_of_Ov_of_Gd h2 M hw hQ h]; exact hwT)
    rw [if_neg hQn, add_zero]
  have hmain : (D0.sum fun R n => if (δ R).1 = j then n else 0) =
      ∑ v ∈ S.image δ, if v.1 = j then e' v.1 v.2 else 0 := by
    have e1 : (D0.sum fun R n => if (δ R).1 = j then n else 0) =
        ∑ R ∈ S, if (δ R).1 = j then D0 R else 0 := by simp only [Finsupp.sum, hSdef]
    rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := δ) (t := S.image δ)
      (fun R hR => Finset.mem_image_of_mem δ hR)]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← exists_place_above₆ v hv]
    split_ifs with hvj
    · refine Finset.sum_congr rfl fun R hR => ?_
      rw [if_pos (by rw [(Finset.mem_filter.1 hR).2]; exact hvj)]
    · refine Finset.sum_eq_zero fun R hR => ?_
      rw [if_neg (fun h => hvj (by rw [← (Finset.mem_filter.1 hR).2]; exact h))]
  rw [hmain]
  obtain ⟨i, W0⟩ := w
  by_cases hj : j = i
  · subst hj
    rw [if_pos rfl]
    set Z := (e' j).support.map (Function.Embedding.sigmaMk (β := fun k => HPlace κ (M.Fb k)) j) with hZ
    have hZs : ∑ v ∈ Z, e' v.1 v.2 = 0 := by
      rw [hZ, Finset.sum_map]
      exact hdeg
    have hwZ : (⟨j, W0⟩ : M.SpecialFibrePlace) ∈ Z := by
      rw [hZ, Finset.mem_map]
      exact ⟨W0, Finsupp.mem_support_iff.2 (by rw [hew]; norm_num), rfl⟩
    have hsub : Z.erase ⟨j, W0⟩ ⊆ (S.image δ).filter (fun v => v.1 = j) := by
      intro v hv
      obtain ⟨hvw, hvZ⟩ := Finset.mem_erase.1 hv
      rw [hZ, Finset.mem_map] at hvZ
      obtain ⟨W, hW, rfl⟩ := hvZ
      have hWne : e' j W ≠ 0 := Finsupp.mem_support_iff.1 hW
      have hvT : (⟨j, W⟩ : M.SpecialFibrePlace) ∉ T := fun h => hWne (hT _ h hvw)
      have hvg : M.Gd ⟨j, W⟩ := Classical.byContradiction fun h => hvT (hbad _ h)
      have hs := hcn _ hvg
      obtain ⟨R, hRs, hRv⟩ : ∃ R ∈ Ef.support, M.PlaceReducesTo₂ R ⟨j, W⟩ := by
        by_contra hno
        push Not at hno
        apply hWne
        rw [← hs]
        simp only [Finsupp.sum]
        exact Finset.sum_eq_zero fun R hR => if_neg (hno R hR)
      have hRQ : R ≠ Q := by
        rintro rfl; exact hvw (eq_of_Ov_of_Gd h2 M hw hQ hRv)
      have hRS : R ∈ S := Finsupp.mem_support_iff.2 (by rw [hD0R R hRQ]; exact Finsupp.mem_support_iff.1 hRs)
      have hδR : δ R = ⟨j, W⟩ := eq_of_Ov_of_Gd h2 M hvg hRv (hδ R)
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨R, hRS, hδR⟩, rfl⟩
    have hzero : ∀ v ∈ (S.image δ).filter (fun v => v.1 = j), v ∉ Z.erase ⟨j, W0⟩ → e' v.1 v.2 = 0 := by
      intro v hv hvn
      obtain ⟨hvi, hv1⟩ := Finset.mem_filter.1 hv
      obtain ⟨R, hRS, rfl⟩ := Finset.mem_image.1 hvi
      have hnT := (hgood R hRS).2
      have hvw : δ R ≠ ⟨j, W0⟩ := fun h => hnT (by rw [h]; exact hwT)
      generalize hx : δ R = x at hv1 hvw hvn ⊢
      obtain ⟨j', W⟩ := x
      simp only at hv1
      subst hv1
      by_contra hne
      exact hvn (Finset.mem_erase.2 ⟨hvw, by
        rw [hZ, Finset.mem_map]; exact ⟨W, Finsupp.mem_support_iff.2 hne, rfl⟩⟩)
    rw [← Finset.sum_filter, ← Finset.sum_subset hsub hzero, Finset.sum_erase_eq_sub hwZ, hZs]
    simp only at hew
    rw [hew]; norm_num
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with hvj
    · rw [h0 v.1 (by rw [hvj]; exact hj)]; rfl
    · rfl

end
end PadicSections.G.LocalCurveModels
