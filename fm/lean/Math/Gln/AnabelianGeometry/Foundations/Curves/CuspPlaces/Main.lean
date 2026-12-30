import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.ResidueCover
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.InverseLimit
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

open B

theorem algEquiv_apply_mem_of_layer {L T : Type} [Field L] [Field T] [Algebra L T]
    (N : IntermediateField L T) (hN : grdOneLayer N) (σ : T ≃ₐ[L] T) {a : T} (ha : a ∈ N) : σ a ∈ N := by
  haveI := hN.2
  have := AlgEquiv.restrictNormal_commutes σ N ⟨a, ha⟩
  have e : σ a = ((σ.restrictNormal N ⟨a, ha⟩ : N) : T) := by
    rw [show ((σ.restrictNormal N ⟨a, ha⟩ : N) : T) = algebraMap N T (σ.restrictNormal N ⟨a, ha⟩) from rfl,
      this]; rfl
  rw [e]; exact (σ.restrictNormal N ⟨a, ha⟩).2

theorem cuspGroupStabilizesResidueFieldPlace_of_layers (hL : CuspGroupLayerStablePlacesFinite) : CuspGroupStabilizesResidueFieldPlace := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt i
  obtain ⟨w, hw⟩ := exists_valuationSubring_comap_eq₁₁ (algebraMap L (twT k₁ L A l (Set.range S))) (S i).1
  have hwtop : w ≠ ⊤ := by
    rintro rfl
    apply (S i).2.2
    rw [← hw]; rfl
  let Wp : towerPlace k₁ L A l (Set.range S) := ⟨w, hwtop, fun c => by
    change algebraMap k₁ L c ∈ w.comap (algebraMap L (twT k₁ L A l (Set.range S)))
    rw [hw]; exact (S i).2.1 c⟩
  have hWp : twOverSet k₁ L {S i} _ Wp.1 := ⟨S i, rfl, hw⟩
  have hWpR : twOverSet k₁ L (Set.range S) _ Wp.1 := ⟨S i, ⟨i, rfl⟩, hw⟩
  set Z := twStab Wp with hZ
  obtain ⟨σ₀, hσ₀, hσ₀1⟩ : ∃ σ ∈ Z, σ ≠ 1 := by
    by_contra h
    push_neg at h
    apply hG.2.1 Wp hWpR
    exact Set.Finite.subset (Set.finite_singleton 1) fun σ hσ => h σ hσ
  obtain ⟨x₀, hx₀⟩ : ∃ x, σ₀ x ≠ x := by
    by_contra h
    push_neg at h
    exact hσ₀1 (AlgEquiv.ext h)
  obtain ⟨N₀, hN₀, hx₀N⟩ := exists_layer_mem x₀
  let J := {N : IntermediateField L (twT k₁ L A l (Set.range S)) //
    grdOneLayer N ∧ ∃ σ ∈ Z, ∃ x ∈ N, σ x ≠ x}
  have up : ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), grdOneLayer N →
      ∃ j : J, N ≤ j.1 := by
    intro N hN
    obtain ⟨N', hN', h1, h2⟩ := exists_layer_ge_of_layers N N₀ hN hN₀
    exact ⟨⟨N', hN', σ₀, hσ₀, x₀, h2 hx₀N, hx₀⟩, h1⟩
  haveI : Nonempty J := ⟨(up N₀ hN₀).choose⟩
  haveI : IsDirected J (· ≤ ·) := ⟨fun j j' => by
    obtain ⟨N', hN', h1, h2⟩ := exists_layer_ge_of_layers j.1 j'.1 j.2.1 j'.2.1
    obtain ⟨σ, hσ, x, hx, hσx⟩ := j.2.2
    exact ⟨⟨N', hN', σ, hσ, x, h1 hx, hσx⟩, h1, h2⟩⟩
  let D : J → Set (IsLocalRing.ResidueField W) := fun j => layerResidueSet W j.1
  let F : J → Set (Set (IsLocalRing.ResidueField W)) := fun j => layerResidueStablePlaces hW hSt Z j.1
  have hD : Monotone D := fun j j' h => layerResidueSet_mono W h
  have hF : ∀ j, (F j).Finite ∧ (F j).Nonempty := fun j =>
    hL hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt i Wp hWp j.1 j.2.1 j.2.2
  have hc : ∀ j j', j ≤ j' → ∀ P ∈ F j', P ∩ D j ∈ F j := by
    intro j j' hjj P hP
    obtain ⟨_, h0, h1, hAM, hN, hI, ⟨b, hb⟩, hK, hS⟩ := hP
    refine ⟨Set.inter_subset_right, ⟨h0, layerResidueSet_zero W _⟩, ⟨h1, layerResidueSet_one W _⟩,
      fun x hx y hy => ⟨⟨(hAM x hx.1 y hy.1).1, layerResidueSet_add W _ hx.2 hy.2⟩,
        ⟨(hAM x hx.1 y hy.1).2, layerResidueSet_mul W _ hx.2 hy.2⟩⟩,
      fun x hx => ⟨hN x hx.1, layerResidueSet_neg W _ hx.2⟩, fun x hx => ?_, ⟨b, fun h => hb h.1⟩,
      fun c => ⟨hK c, layerResidueSet_LM W _ _⟩, fun σ hσ a ha => ?_⟩
    · rcases hI x (layerResidueSet_mono W hjj hx) with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, layerResidueSet_inv W _ hx⟩
    · have h1 : IsLocalRing.residue W a ∈ D j := ⟨a, ha, rfl⟩
      have h2 : IsLocalRing.residue W ⟨σ a, (hSt σ a).2 a.2⟩ ∈ D j :=
        ⟨_, algEquiv_apply_mem_of_layer j.1 j.2.1 σ ha, rfl⟩
      have := hS σ hσ a (hjj ha)
      simp only [Set.mem_inter_iff, h1, h2, and_true]
      exact this
  obtain ⟨Y, hY⟩ := exists_set_inter_mem_of_directed_finite D hD F hF hc
  have cov2 : ∀ x y : IsLocalRing.ResidueField W, ∃ j : J, x ∈ D j ∧ y ∈ D j := by
    intro x y
    obtain ⟨N₁, hN₁, hx⟩ := layerResidueSet_cover W x
    obtain ⟨N₂, hN₂, hy⟩ := layerResidueSet_cover W y
    obtain ⟨N', hN', h1, h2⟩ := exists_layer_ge_of_layers N₁ N₂ hN₁ hN₂
    obtain ⟨j, hj⟩ := up N' hN'
    exact ⟨j, layerResidueSet_mono W (h1.trans hj) hx, layerResidueSet_mono W (h2.trans hj) hy⟩
  let Yv : ValuationSubring (IsLocalRing.ResidueField W) :=
    { carrier := Y
      zero_mem' := by
        obtain ⟨j, -⟩ := cov2 0 0
        exact (hY j).2.1.1
      one_mem' := by
        obtain ⟨j, -⟩ := cov2 0 0
        exact (hY j).2.2.1.1
      add_mem' := by
        intro x y hx hy
        obtain ⟨j, hxj, hyj⟩ := cov2 x y
        exact ((hY j).2.2.2.1 x ⟨hx, hxj⟩ y ⟨hy, hyj⟩).1.1
      mul_mem' := by
        intro x y hx hy
        obtain ⟨j, hxj, hyj⟩ := cov2 x y
        exact ((hY j).2.2.2.1 x ⟨hx, hxj⟩ y ⟨hy, hyj⟩).2.1
      neg_mem' := by
        intro x hx
        obtain ⟨j, hxj, -⟩ := cov2 x x
        exact ((hY j).2.2.2.2.1 x ⟨hx, hxj⟩).1
      mem_or_inv_mem' := by
        intro x
        obtain ⟨j, hxj, -⟩ := cov2 x x
        rcases (hY j).2.2.2.2.2.1 x hxj with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1 }
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  obtain ⟨b, hb⟩ := (hY j₀).2.2.2.2.2.2.1
  refine ⟨Yv, ?_, fun c => ((hY j₀).2.2.2.2.2.2.2.1 c).1, Wp, hWp, fun σ hσ a => ?_⟩
  · intro htop
    apply hb
    have : IsLocalRing.residue (towerRingComapBase W) b ∈ Yv.comap (grdOneLM W) := by rw [htop]; trivial
    exact ⟨this, layerResidueSet_LM W _ _⟩
  · obtain ⟨N₁, hN₁, ha⟩ := exists_layer_mem (a : twT k₁ L A l (Set.range S))
    obtain ⟨j, hj⟩ := up N₁ hN₁
    have h1 : IsLocalRing.residue W a ∈ D j := ⟨a, hj ha, rfl⟩
    have h2 : IsLocalRing.residue W ⟨σ a, (hSt σ a).2 a.2⟩ ∈ D j :=
      ⟨_, algEquiv_apply_mem_of_layer j.1 j.2.1 σ (hj ha), rfl⟩
    have := (hY j).2.2.2.2.2.2.2.2 σ hσ a (hj ha)
    simp only [Set.mem_inter_iff, h1, h2, and_true] at this
    exact this

end G
end PadicSections
