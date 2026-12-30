import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.ResidueImage
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.HurwitzDefs

noncomputable section

namespace PadicSections
namespace G

open B

section Br

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}
  {W : ValuationSubring (twT k₁ L A l (Set.range S))}
  [Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))]
  (N : IntermediateField L (twT k₁ L A l (Set.range S)))
  [Algebra (IsLocalRing.ResidueField O) (layerResidueField W N)]

def layerResidueElementsUnderPlace (Q : HPlace (IsLocalRing.ResidueField O) (layerResidueField W N)) :
    Set (IsLocalRing.ResidueField W) :=
  {x | ∃ y : layerResidueField W N,
    (y : AlgebraicClosure (IsLocalRing.ResidueField W)) =
      algebraMap (IsLocalRing.ResidueField W) _ x ∧ y ∈ Q.1}

theorem exists_layerResidueField_coe_eq_and_mem_iff (Q : HPlace (IsLocalRing.ResidueField O) (layerResidueField W N))
    (v : AlgebraicClosure (IsLocalRing.ResidueField W)) (h : v ∈ layerResidueField W N) :
    (∃ y : layerResidueField W N, (y : AlgebraicClosure (IsLocalRing.ResidueField W)) = v ∧ y ∈ Q.1) ↔
      (⟨v, h⟩ : layerResidueField W N) ∈ Q.1 := by
  constructor
  · rintro ⟨y, hy, hq⟩
    have e : (⟨v, h⟩ : layerResidueField W N) = y := Subtype.ext hy.symm
    rw [e]; exact hq
  · intro hq; exact ⟨_, rfl, hq⟩

omit [Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))] in
theorem exists_algebraMap_residue_eq_iff_mem (P : Set (IsLocalRing.ResidueField W))
    (r : IsLocalRing.ResidueField W) :
    (∃ x ∈ P, algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W)) x =
      algebraMap (IsLocalRing.ResidueField W) _ r) ↔ r ∈ P := by
  constructor
  · rintro ⟨x, hx, e⟩
    rwa [← (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).injective e]
  · intro hr; exact ⟨r, hr, rfl⟩

theorem placeCorrespondence_mem (hW : TowerValuationLiesOver O W) (hSt : IsGaloisStableTowerValuation W)
    (hA : ∀ z, algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) z
      = algebraMap (IsLocalRing.ResidueField W) _ (grdOneLM W z))
    (hK : ∀ c, ((algebraMap (IsLocalRing.ResidueField O) (layerResidueField W N) c : layerResidueField W N) :
      AlgebraicClosure (IsLocalRing.ResidueField W)) =
        algebraMap (IsLocalRing.ResidueField W) _ (grdOneLM W (constantResidueToBaseResidue hW c)))
    (halg : Algebra.IsAlgebraic (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)))
    (Z : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))
    (γ : layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N)
    (hact : ∀ τ ∈ Z, ∀ a : W, ∀ haN : (a : twT k₁ L A l (Set.range S)) ∈ N, ∃ m : ℤ,
      (((γ ^ m) ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ : layerResidueField W N) :
        AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨τ a, (hSt τ a).2 a.2⟩)
    (Q : HPlace (IsLocalRing.ResidueField O) (layerResidueField W N))
    (hQ : Q ∈ galoisFixedPlaces (K := IsLocalRing.ResidueField O) γ) :
    layerResidueElementsUnderPlace N Q ∈ layerResidueStablePlaces hW hSt Z N := by
  have hD : ∀ x, x ∈ layerResidueSet W N →
      algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W)) x ∈
        layerResidueField W N := fun x hx =>
    (mem_layerResidueField_iff W N hA _).2 ⟨x, hx, rfl⟩
  refine ⟨?_, ⟨0, by simp, Q.1.zero_mem⟩, ⟨1, by simp, Q.1.one_mem⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨y, hy, -⟩
    obtain ⟨d, hd, e⟩ := (mem_layerResidueField_iff W N hA _).1 y.2
    rw [hy] at e
    rwa [← (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).injective e]
  · rintro x ⟨y, hy, hq⟩ x' ⟨y', hy', hq'⟩
    exact ⟨⟨y + y', by simp [hy, hy'], Q.1.add_mem _ _ hq hq'⟩, ⟨y * y', by simp [hy, hy'], Q.1.mul_mem _ _ hq hq'⟩⟩
  · rintro x ⟨y, hy, hq⟩
    exact ⟨-y, by simp [hy], Q.1.neg_mem _ hq⟩
  · intro x hx
    rcases Q.1.mem_or_inv_mem ⟨_, hD x hx⟩ with hq | hq
    · exact Or.inl ⟨_, rfl, hq⟩
    · exact Or.inr ⟨_, by simp, hq⟩
  · by_contra hall
    push Not at hall
    have hmem : ∀ z, algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) z ∈ Q.1 := by
      intro z
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective z
      obtain ⟨y, hy, hq⟩ := hall b
      have e : algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) (IsLocalRing.residue _ b) = y :=
        Subtype.ext (by rw [hy]; exact hA _)
      rw [e]; exact hq
    apply Q.2.2
    rw [eq_top_iff]
    intro y _
    let f : IsLocalRing.ResidueField (towerRingComapBase W) →+* Q.1 :=
      { toFun := fun z => ⟨_, hmem z⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ a b)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ a b) }
    have hcomp : (algebraMap Q.1 (layerResidueField W N)).comp f =
        algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) := RingHom.ext fun _ => rfl
    have hy : IsIntegral (IsLocalRing.ResidueField (towerRingComapBase W)) y :=
      (IntermediateField.isAlgebraic_iff.2 (halg.isAlgebraic (y : AlgebraicClosure (IsLocalRing.ResidueField W)))).isIntegral
    obtain ⟨p, hpm, hp⟩ := hy
    have hyQ : IsIntegral Q.1 y := ⟨p.map f, hpm.map f, by rw [Polynomial.eval₂_map, hcomp]; exact hp⟩
    have hv : Valuation.Integers Q.1.valuation Q.1 :=
      ⟨Subtype.val_injective, fun a => (Q.1.valuation_le_one_iff _).2 a.2,
        fun {x} h => ⟨⟨x, (Q.1.valuation_le_one_iff _).1 h⟩, rfl⟩⟩
    exact (Q.1.valuation_le_one_iff _).1 (hv.mem_of_integral hyQ)
  · intro c
    exact ⟨_, hK c, Q.2.1 c⟩
  · intro τ hτ a haN
    obtain ⟨m, hm⟩ := hact τ hτ a haN
    have hs : γ ∈ galoisPlaceStabilizer (F := IsLocalRing.ResidueField (towerRingComapBase W)) Q := hQ
    have hQm' : ∀ y, (γ ^ m) y ∈ Q.1 ↔ y ∈ Q.1 := Subgroup.zpow_mem _ hs m
    have hQm := hQm' ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩
    have h0 : grdOneRed W a ∈ layerResidueField W N := IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩
    have h1 : grdOneRed W ⟨τ a, (hSt τ a).2 a.2⟩ ∈ layerResidueField W N :=
      hm ▸ ((γ ^ m) ⟨grdOneRed W a, h0⟩).2
    have e : ((γ ^ m) ⟨grdOneRed W a, h0⟩ : layerResidueField W N) =
        ⟨grdOneRed W ⟨τ a, (hSt τ a).2 a.2⟩, h1⟩ := Subtype.ext hm
    exact (exists_layerResidueField_coe_eq_and_mem_iff N Q (grdOneRed W a) h0).trans
      (hQm.symm.trans (by rw [e]; exact (exists_layerResidueField_coe_eq_and_mem_iff N Q _ h1).symm))

theorem placeCorrespondence_onto (hW : TowerValuationLiesOver O W) (hSt : IsGaloisStableTowerValuation W)
    (hA : ∀ z, algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) z
      = algebraMap (IsLocalRing.ResidueField W) _ (grdOneLM W z))
    (hK : ∀ c, ((algebraMap (IsLocalRing.ResidueField O) (layerResidueField W N) c : layerResidueField W N) :
      AlgebraicClosure (IsLocalRing.ResidueField W)) =
        algebraMap (IsLocalRing.ResidueField W) _ (grdOneLM W (constantResidueToBaseResidue hW c)))
    (Z : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))
    (γ : layerResidueField W N ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N)
    (σ₀ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (hσ₀ : σ₀ ∈ Z)
    (hact : ∀ a : W, ∀ haN : (a : twT k₁ L A l (Set.range S)) ∈ N,
      ((γ ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ : layerResidueField W N) :
        AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨σ₀ a, (hSt σ₀ a).2 a.2⟩)
    (P : Set (IsLocalRing.ResidueField W)) (hP : P ∈ layerResidueStablePlaces hW hSt Z N) :
    ∃ Q ∈ galoisFixedPlaces (K := IsLocalRing.ResidueField O) γ, layerResidueElementsUnderPlace N Q = P := by
  obtain ⟨hPD, h0, h1, hcl, hneg, hval, ⟨b, hb⟩, hKP, hZ⟩ := hP
  let V : ValuationSubring (layerResidueField W N) :=
    { carrier := {y | ∃ x ∈ P, algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W)) x =
        (y : AlgebraicClosure (IsLocalRing.ResidueField W))}
      mul_mem' := by
        rintro _ _ ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
        exact ⟨x * y, (hcl x hx y hy).2, by simp [ex, ey]⟩
      one_mem' := ⟨1, h1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
        exact ⟨x + y, (hcl x hx y hy).1, by simp [ex, ey]⟩
      zero_mem' := ⟨0, h0, by simp⟩
      neg_mem' := by
        rintro _ ⟨x, hx, ex⟩
        exact ⟨-x, hneg x hx, by simp [ex]⟩
      mem_or_inv_mem' := by
        intro y
        obtain ⟨d, hd, e⟩ := (mem_layerResidueField_iff W N hA y).1 y.2
        rcases hval d hd with h | h
        · exact Or.inl ⟨d, h, e⟩
        · exact Or.inr ⟨d⁻¹, h, by simp [e]⟩ }
  have hVmem : ∀ y, y ∈ V ↔ ∃ x ∈ P, algebraMap (IsLocalRing.ResidueField W)
      (AlgebraicClosure (IsLocalRing.ResidueField W)) x = (y : AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    fun _ => Iff.rfl
  have hne : V ≠ ⊤ := by
    intro htop
    have hm : algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) (IsLocalRing.residue _ b) ∈ V := by
      rw [htop]; exact ValuationSubring.mem_top _
    obtain ⟨x, hx, e⟩ := (hVmem _).1 hm
    have e' : algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W)) x =
        algebraMap (IsLocalRing.ResidueField W) _ (grdOneLM W (IsLocalRing.residue _ b)) := e.trans (hA _)
    exact hb ((exists_algebraMap_residue_eq_iff_mem P _).1 ⟨x, hx, e'⟩)
  let Q : HPlace (IsLocalRing.ResidueField O) (layerResidueField W N) :=
    ⟨V, fun c => (hVmem _).2 ⟨_, hKP c, (hK c).symm⟩, hne⟩
  refine ⟨Q, ?_, ?_⟩
  · intro y
    obtain ⟨d, ⟨a, haN, rfl⟩, e⟩ := (mem_layerResidueField_iff W N hA y).1 y.2
    have ey : y = ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ := Subtype.ext e.symm
    subst ey
    change (∃ x ∈ P, _ = _) ↔ (∃ x ∈ P, _ = _)
    rw [hact a haN]
    exact ((exists_algebraMap_residue_eq_iff_mem P _).trans (hZ σ₀ hσ₀ a haN).symm).trans
      (exists_algebraMap_residue_eq_iff_mem P _).symm
  · ext x
    constructor
    · rintro ⟨y, hy, hq⟩
      obtain ⟨x', hx', e⟩ := (hVmem y).1 hq
      rw [hy] at e
      exact (exists_algebraMap_residue_eq_iff_mem P x).1 ⟨x', hx', e⟩
    · intro hx
      exact ⟨⟨_, (mem_layerResidueField_iff W N hA _).2 ⟨x, hPD hx, rfl⟩⟩, rfl, (hVmem _).2 ⟨x, hx, rfl⟩⟩

end Br

end G
end PadicSections
