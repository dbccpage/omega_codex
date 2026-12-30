import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace TowerFixedFieldGalois

variable {K k T F G : Type} [Field K] [Field k] [Algebra K k] [Field F] [Field T] [Algebra F T]
  [Group G]

theorem mem_Sab (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut T) (J : Set T) (g : G) :
    g ∈ Sab d ρ J ↔ d g = 1 ∧ ∀ x ∈ J, ρ g x = x := by
  simp [Sab, Subgroup.mem_inf, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff, RingAut.smul_def,
    MonoidHom.mem_ker]

def toGal (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut T)
    (hb : ∀ g : G, d g = 1 → ∀ x : F, ρ g (algebraMap F T x) = algebraMap F T x) :
    d.ker →* (T ≃ₐ[F] T) where
  toFun g := AlgEquiv.ofRingEquiv (f := ρ g) (hb g g.2)
  map_one' := by
    ext x
    show ρ ((1 : d.ker) : G) x = x
    rw [OneMemClass.coe_one, map_one]
    rfl
  map_mul' g h := by
    ext x
    show ρ ((g * h : d.ker) : G) x = ρ g (ρ h x)
    rw [Subgroup.coe_mul, map_mul]
    rfl

theorem toGal_apply (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut T)
    (hb : ∀ g : G, d g = 1 → ∀ x : F, ρ g (algebraMap F T x) = algebraMap F T x) (g : d.ker)
    (x : T) : toGal d ρ hb g x = ρ g x := rfl

def GaloisImage₂ (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut T)
    (hb : ∀ g : G, d g = 1 → ∀ x : F, ρ g (algebraMap F T x) = algebraMap F T x)
    (N : Subgroup G) : Subgroup (T ≃ₐ[F] T) :=
  (N.subgroupOf d.ker).map (toGal d ρ hb)

theorem mem_Gm (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut T)
    (hb : ∀ g : G, d g = 1 → ∀ x : F, ρ g (algebraMap F T x) = algebraMap F T x)
    (N : Subgroup G) (σ : T ≃ₐ[F] T) :
    σ ∈ GaloisImage₂ d ρ hb N ↔ ∃ g ∈ N, d g = 1 ∧ ∀ x, ρ g x = σ x := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, g.2, fun x => rfl⟩
  · rintro ⟨g, hg, hd, hx⟩
    exact ⟨⟨g, hd⟩, hg, AlgEquiv.ext hx⟩

theorem fixedSet_eq_fixedField (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut T)
    (hb : ∀ g : G, d g = 1 → ∀ x : F, ρ g (algebraMap F T x) = algebraMap F T x)
    (N : Subgroup G) (hN : N ≤ d.ker) :
    Fxd ρ N = (IntermediateField.fixedField (GaloisImage₂ d ρ hb N) : Set T) := by
  ext x
  simp only [Fxd, Set.mem_setOf_eq, SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h σ hσ
    obtain ⟨g, hg, -, hx⟩ := (mem_Gm d ρ hb N σ).1 hσ
    rw [← hx]
    exact h g hg
  · intro h g hg
    exact h (toGal d ρ hb ⟨g, hN hg⟩) ((mem_Gm d ρ hb N _).2 ⟨g, hg, hN hg, fun _ => rfl⟩)

theorem fix_le [IsGalois F T] (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut T)
    (hb : ∀ g : G, d g = 1 → ∀ x : F, ρ g (algebraMap F T x) = algebraMap F T x)
    (J₀ : Finset T) (hc : ∀ σ : RingAut T, (∀ x : F, σ (algebraMap F T x) = algebraMap F T x) →
      (∀ y ∈ J₀, σ y = y) → ∃ g : G, d g = 1 ∧ ρ g = σ) (J : Set T) :
    IntermediateField.fixedField (GaloisImage₂ d ρ hb (Sab d ρ J)) ≤
      IntermediateField.adjoin F ((J₀ : Set T) ∪ J) := by
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin F ((J₀ : Set T) ∪ J))]
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  obtain ⟨g, hg1, hg2⟩ := hc σ.toRingEquiv (fun x => σ.commutes x)
    (fun y hy => hσ y (IntermediateField.subset_adjoin F _ (Or.inl hy)))
  have hgS : g ∈ Sab d ρ J := (mem_Sab d ρ J g).2 ⟨hg1, fun y hy => by
    rw [hg2]; exact hσ y (IntermediateField.subset_adjoin F _ (Or.inr hy))⟩
  rw [IntermediateField.mem_fixedField_iff] at hx
  exact hx σ ((mem_Gm d ρ hb _ σ).2 ⟨g, hgS, hg1, fun y => by rw [hg2]; rfl⟩)

end TowerFixedFieldGalois

end PadicSections.G.Mv
