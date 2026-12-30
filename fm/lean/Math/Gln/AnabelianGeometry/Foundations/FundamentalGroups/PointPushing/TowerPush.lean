import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.FrobeniusPush

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def IsTowerPointPush {S : Set (HPlace k L)} {x : HPlace k L} (W : towerPlace k L A l (insert x S)) {r : ℕ}
    (Wc : Fin r → towerPlace k L A l (insert x S)) (D : SdDatum l)
    (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (Q : ℕ)
    (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S)) (phD : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D)
    (rt : DatumQuotientGroup D → ℕ → (towerGaloisGroup₂ k L A l (insert x S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S))) : Prop :=
  (∀ (g g' : DatumQuotientGroup D) (s s' : ℕ),
    ∃ j ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      ∀ σ, rt g s (rt g' s' σ) = j * rt (g * (⇑phD)^[s] g') (s + s') σ * j⁻¹) ∧
  (∀ (g : DatumQuotientGroup D) (s : ℕ) (x : D.E),
    sdPi D (e.symm (rt g s (e x))) = g * (⇑phD)^[s] (sdPi D x) * g⁻¹) ∧
  (∀ (g : DatumQuotientGroup D) (s : ℕ),
    ∃ j ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      rt g s (e D.de) = j * (e D.de) ^ (Q ^ s) * j⁻¹) ∧
  (∀ (g : DatumQuotientGroup D) (s : ℕ) (i : Fin r), ∃ (i' : Fin r) (w : towerGaloisGroup₂ k L A l (insert x S)),
      (twStab (Wc i)).map (rt g s).toMulEquiv.toMonoidHom =
        (twStab (Wc i')).map (MulAut.conj w).toMonoidHom) ∧
  (∀ U : Subgroup (towerGaloisGroup₂ k L A l (insert x S)), U.Normal → IsOpen (U : Set (towerGaloisGroup₂ k L A l (insert x S))) →
    ∃ V : Set (DatumQuotientGroup D), IsOpen V ∧ (1 : DatumQuotientGroup D) ∈ V ∧ ∀ g ∈ V,
      ∃ j ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
        ∀ σ, rt g 0 σ * (j * σ * j⁻¹)⁻¹ ∈ U) ∧
  ∀ σ σ', twIsConj php σ σ' → rt 1 1 σ = σ'

def TowerPointPushAt : Prop :=
  ∀ (S : Set (HPlace k L)) (x : HPlace k L) (z : ℕ → k) (W : towerPlace k L A l (insert x S)) (r : ℕ)
    (Wc : Fin r → towerPlace k L A l (insert x S)), towerDatumHypotheses S x z W Wc →
    ∀ (D : SdDatum l) (e : D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hr : D.r = r)
      (eb : DatumQuotientGroup D ≃ₜ* towerGaloisGroup₂ k L A l S), isTowerDatum z W Wc D e hr eb →
    ∀ (Q : ℕ) (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S)), twFrob Q php →
      Q % l = 1 → W.1.comap php.toRingHom = W.1 →
    ∀ phD : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D,
      (∀ g g' : D.E, twIsConj php (e g) (e g') → phD (g : DatumQuotientGroup D) = (g' : DatumQuotientGroup D)) →
      ∃ rt, IsTowerPointPush W Wc D e Q php phD rt

def TowerPointPushExists : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    TowerPointPushAt (k := k) (L := L) (A := A) (l := l)

end G
end PadicSections

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem map_topologicalClosure_zpowers {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] (e : G₁ ≃ₜ* G₂) (g : G₁) :
    ((Subgroup.zpowers g).topologicalClosure).map e.toMulEquiv.toMonoidHom =
      (Subgroup.zpowers (e g)).topologicalClosure := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe]
  have h1 : (⇑e.toMulEquiv.toMonoidHom : G₁ → G₂) = ⇑e.toHomeomorph := rfl
  rw [h1, Homeomorph.image_closure]
  congr 1
  have h2 := MonoidHom.map_zpowers e.toMulEquiv.toMonoidHom g
  rw [← SetLike.coe_set_eq] at h2
  rw [Subgroup.coe_map] at h2
  exact h2

theorem towerPointPush_at (h : TowerPointPushAt (k := k) (L := L) (A := A) (l := l)) :
    frobeniusPushAt (k := k) (L := L) (A := A) (l := l) := by
  intro S x z W r Wc hD D e hr eb hdat Q php hF hQ hW phD hph
  obtain ⟨rt, hm, ho, hd, hc, ht, h11⟩ := h S x z W r Wc hD D e hr eb hdat Q php hF hQ hW phD hph
  have hJ := hdat.2.2.2.2.2
  have memJ : ∀ j ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l (insert x S)))).topologicalClosure,
      e.symm j ∈ sdJ D := by
    intro j hj
    rw [← hJ] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    change e.symm (e a) ∈ sdJ D
    rw [ContinuousMulEquiv.symm_apply_apply]; exact ha
  refine ⟨fun g s => (e.trans (rt g s)).trans e.symm, ⟨hQ, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g g' s s'
    obtain ⟨j, hj, hj'⟩ := hm g g' s s'
    refine ⟨e.symm j, memJ j hj, fun y => ?_⟩
    simp only [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]
    rw [hj']
    simp
  · intro g s y
    exact ho g s y
  · intro g s
    obtain ⟨j, hj, hj'⟩ := hd g s
    refine ⟨e.symm j, memJ j hj, ?_⟩
    simp only [ContinuousMulEquiv.trans_apply]
    rw [hj']
    simp
  · intro g s i
    obtain ⟨i₁, w, hw⟩ := hc g s (Fin.cast hr i)
    refine ⟨Fin.cast hr.symm i₁, e.symm w, ?_⟩
    have hX : (generatorClosedSubgroup D (some i)).map e.toMulEquiv.toMonoidHom = twStab (Wc (Fin.cast hr i)) := by
      rw [hdat.2.2.2.2.1 (Fin.cast hr i)]
      simp only [generatorClosedSubgroup, sdGen, Fin.cast_cast, Fin.cast_eq_self]
      exact map_topologicalClosure_zpowers e _
    have hY : (generatorClosedSubgroup D (some (Fin.cast hr.symm i₁))).map e.toMulEquiv.toMonoidHom = twStab (Wc i₁) := by
      rw [hdat.2.2.2.2.1 i₁]
      simp only [generatorClosedSubgroup, sdGen]
      exact map_topologicalClosure_zpowers e _
    apply Subgroup.map_injective (f := e.toMulEquiv.toMonoidHom) e.injective
    rw [Subgroup.map_map, Subgroup.map_map]
    have e1 : e.toMulEquiv.toMonoidHom.comp ((e.trans (rt g s)).trans e.symm).toMulEquiv.toMonoidHom =
        (rt g s).toMulEquiv.toMonoidHom.comp e.toMulEquiv.toMonoidHom := by
      refine MonoidHom.ext fun y => ?_
      show e (e.symm (rt g s (e y))) = rt g s (e y)
      exact e.apply_symm_apply _
    have e2 : e.toMulEquiv.toMonoidHom.comp (MulAut.conj (e.symm w)).toMonoidHom =
        (MulAut.conj w).toMonoidHom.comp e.toMulEquiv.toMonoidHom := by
      refine MonoidHom.ext fun y => ?_
      show e (e.symm w * y * (e.symm w)⁻¹) = w * e y * w⁻¹
      simp
    rw [e1, e2, ← Subgroup.map_map, ← Subgroup.map_map, hX, hY, hw]
  · intro U hU hUo
    have hU' : (U.map e.toMulEquiv.toMonoidHom).Normal := Subgroup.Normal.map hU _ e.surjective
    have hUo' : IsOpen ((U.map e.toMulEquiv.toMonoidHom : Subgroup _) : Set (towerGaloisGroup₂ k L A l (insert x S))) := by
      rw [Subgroup.coe_map]
      exact e.toHomeomorph.isOpenMap _ hUo
    obtain ⟨V, hV, h1, hV'⟩ := ht _ hU' hUo'
    refine ⟨V, hV, h1, fun g hg => ?_⟩
    obtain ⟨j, hj, hj'⟩ := hV' g hg
    refine ⟨e.symm j, memJ j hj, fun y => ?_⟩
    have := hj' (e y)
    obtain ⟨u, hu, hu'⟩ := this
    have : e.symm (rt g 0 (e y) * (j * e y * j⁻¹)⁻¹) = e.symm (e u) := by
      rw [show (rt g 0 (e y) * (j * e y * j⁻¹)⁻¹) = e u from hu'.symm]
    simp only [ContinuousMulEquiv.symm_apply_apply, map_mul, map_inv] at this
    simp only [ContinuousMulEquiv.trans_apply]
    rw [this]; exact hu
  · intro g g' hgg
    simp only [ContinuousMulEquiv.trans_apply]
    rw [h11 _ _ hgg]
    simp

theorem point_push_of_tower_point_push (h : TowerPointPushExists) : frobeniusPush :=
  fun k L A _ _ _ _ _ l => towerPointPush_at (h k L A l)

end G
end PadicSections
