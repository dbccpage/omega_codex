import Gln.AnabelianGeometry.SectionConjecture.Jacobians.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.FiniteSubgroups
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GraphsAndIsogenies
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative

section
variable {κ : Type} [Field κ] [IsAlgClosed κ] {A B : AbelianVariety κ}

theorem surjective_of_points (φ : A.X ⟶ B.X) (h : ∀ y : B.Pt, ∃ x : A.Pt, x ≫ φ = y) : Surjective φ.left := by
  have : IsProper (φ.left ≫ B.X.hom) := by rw [Over.w]; infer_instance
  have : IsProper φ.left := IsProper.of_comp φ.left B.X.hom
  have : JacobsonSpace B.X.left := LocallyOfFiniteType.jacobsonSpace B.X.hom
  have hc : IsClosed (Set.range φ.left) := φ.left.isClosedMap.isClosed_range
  refine ⟨Set.range_eq_univ.1 (Set.univ_subset_iff.1 ?_)⟩
  rw [← closure_closedPoints, hc.closure_subset_iff]
  intro b hb
  obtain ⟨x, hx⟩ := h (Over.homMk (pointOfClosedPoint B.X.hom b hb) ((pointOfClosedPoint_comp B.X.hom b hb).trans (spec_id κ).symm))
  exact ⟨x.left (IsLocalRing.closedPoint κ), (Scheme.Hom.comp_apply _ _ _).symm.trans
    ((congrArg (fun g : B.Pt => g.left (IsLocalRing.closedPoint κ)) hx).trans (pointOfClosedPoint_apply B.X.hom b hb _))⟩

theorem isIso_of_points [CharZero κ] (φ : A.X ⟶ B.X) [IsMonHom φ] (hi : ∀ x : A.Pt, x ≫ φ = 1 → x = 1) (hs : ∀ y : B.Pt, ∃ x : A.Pt, x ≫ φ = y) :
    IsIso φ := by
  let e : AlgebraicClosure κ ≃ₐ[κ] κ := IsAlgClosure.equiv κ _ _
  let u : specOver κ κ ⟶ specOver κ (AlgebraicClosure κ) := Over.homMk (spec (e : AlgebraicClosure κ →+* κ))
    ((spec_comp _ _).trans (congrArg spec (RingHom.ext e.commutes)))
  let v : specOver κ (AlgebraicClosure κ) ⟶ specOver κ κ := Over.homMk (spec (e.symm : κ →+* AlgebraicClosure κ))
    ((spec_comp _ _).trans (congrArg spec (RingHom.ext e.symm.commutes)))
  have vu : v ≫ u = 𝟙 _ := Over.OverMorphism.ext (((spec_comp _ _).trans (congrArg spec (RingHom.ext e.symm_apply_apply))).trans (spec_id _))
  have : IsClosedImmersion φ.left := injective_closed κ A B φ inferInstance fun y hy => by
    have h1 : u ≫ y = 1 := hi _ (by rw [Category.assoc, hy, MonObj.comp_one])
    rw [← Category.id_comp y, ← vu, Category.assoc, h1, MonObj.comp_one]
  have := surjective_of_points φ hs
  have := MGraph.isReduced B
  have : IsIso ((Over.forget _).map φ) := isIso_of_isClosedImmersion_of_surjective φ.left
  exact isIso_of_reflects_iso _ (Over.forget _)
end

theorem albaneseClosed (hv : StValue) (ha : StAbel) (hg : StGenerate) : StAlbaneseClosed := by
  intro κ F _ _ _ _ _ hF A B x s x' s' hj hs'
  obtain ⟨P, i, j, p, q, hi, hj', hp, hq, ip, jq, iq, jp, -⟩ := product κ A B
  obtain ⟨t, ht, -⟩ := hv.sum κ F hF κ P ((x ≫ i) * (x' ≫ j))
  have e1 : ((x ≫ i) * (x' ≫ j)) ≫ p = x := by
    rw [MonObj.mul_comp, Category.assoc, Category.assoc, ip, jp, MonObj.comp_one, Category.comp_id, _root_.mul_one]
  have e2 : ((x ≫ i) * (x' ≫ j)) ≫ q = x' := by
    rw [MonObj.mul_comp, Category.assoc, Category.assoc, iq, jq, MonObj.comp_one, Category.comp_id, _root_.one_mul]
  have t1 : ∀ D, t D ≫ p = s D := fun D => DFunLike.congr_fun ((hv.sum κ F hF κ A x).unique (e1 ▸ ht.comp p) hj.sum) D
  have t2 : ∀ D, t D ≫ q = s' D := fun D => DFunLike.congr_fun ((hv.sum κ F hF κ B x').unique (e2 ▸ ht.comp q) hs') D
  obtain ⟨G, w, z, u, hw, -, hu, uw, uo⟩ := hg κ F hF P _ t ht
  have u1 : ∀ D, deg D = 0 → u (ofAdd D) ≫ w ≫ p = s (ofAdd D) := fun D hD => by rw [← Category.assoc, uw D hD, t1]
  have : IsIso (w ≫ p) := isIso_of_points (w ≫ p) (fun y hy => by
      obtain ⟨D, hD, rfl⟩ := uo y
      exact ha κ F hF κ G z u hu D ((hj.ker D hD).1 ((u1 D hD).symm.trans hy))) fun y => by
    obtain ⟨D, hD, rfl⟩ := hj.onto y
    exact ⟨_, u1 D hD⟩
  have : IsMonHom (inv (w ≫ p)) := inferInstanceAs (IsMonHom (asIso (w ≫ p)).inv)
  refine ⟨inv (w ≫ p) ≫ w ≫ q, inferInstance, fun D hD => ?_⟩
  rw [← u1 D hD, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, uw D hD, t2]

theorem albanese (h : StAlbaneseClosed) (hd : StDescend) : Albanese := by
  intro κ F _ _ _ _ _ hF K _ _ _ _ halg J A B x s x' s' hl hj hs hc hc'
  have : CharZero K := (algebraMap K κ).charZero
  have : IsAlgClosure K κ := ⟨inferInstance, halg⟩
  obtain ⟨A', pr, hA, -⟩ := base_change.1 K κ (algebraMap K κ) A.X
  obtain ⟨B', qr, hB, -⟩ := base_change.1 K κ (algebraMap K κ) B.X
  obtain ⟨a, u, au⟩ := exists_above hA x s
  obtain ⟨b, v, bv⟩ := exists_above hB x' s'
  have ja := (au.isJacobian hA).2 hj
  obtain ⟨φ', hφ', e⟩ := h κ F hF A' B' a u b v ja ((bv.isSum hB).2 hs)
  have e' : ∀ D, deg D = 0 → (u (ofAdd D)).left ≫ φ'.left ≫ qr = (s' (ofAdd D)).left := fun D hD => by
    rw [bv.sum, ← e D hD]
    exact (Category.assoc _ _ _).symm
  obtain ⟨φ, hφ, eφ⟩ := hd.hom K κ A B A' B' pr qr φ' hA hB hφ' fun σ y y' hy => by
    obtain ⟨D, hD, rfl⟩ := ja.onto y
    obtain ⟨t, ht⟩ := hl σ
    obtain ⟨r, hr⟩ := ht.places
    have c : (s (ofAdd (D.mapDomain r))).left = spec (σ : κ →+* κ) ≫ (s (ofAdd D)).left := congrArg (·.left) (hc σ t r ht hr D hD)
    have c' : (s' (ofAdd (D.mapDomain r))).left = spec (σ : κ →+* κ) ≫ (s' (ofAdd D)).left := congrArg (·.left) (hc' σ t r ht hr D hD)
    obtain rfl : y' = u (ofAdd (D.mapDomain r)) :=
      hA.hom_ext (hy.trans (((congrArg (spec (σ : κ →+* κ) ≫ ·) (au.sum _)).symm.trans c.symm).trans (au.sum _)))
    exact ((e' _ ((deg_mapDomain r D).trans hD)).trans c').trans (congrArg (spec (σ : κ →+* κ) ≫ ·) (e' D hD).symm)
  refine ⟨φ, hφ, fun D hD => Over.OverMorphism.ext ?_⟩
  rw [← e' D hD, eφ]
  exact (congrArg (· ≫ φ.left) (au.sum _)).trans (Category.assoc _ _ _)

end SectionsAndComplements.Jac
