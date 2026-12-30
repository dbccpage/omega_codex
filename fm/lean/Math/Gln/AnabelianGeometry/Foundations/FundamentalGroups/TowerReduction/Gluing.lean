import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Statement

noncomputable section

namespace PadicSections
namespace G
namespace ReductionCompatibility₂

open SpecialisationDatum GenusZeroSpecialisation HR

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

def wMap (D : Dat l a u) (gh : MarkedLineTower l a ≃+* MarkedLineTower l a) (hk : ∀ x, gh x ∈ D.w ↔ x ∈ D.w) : D.w ≃+* D.w where
  toFun x := ⟨gh x, (hk x).2 x.2⟩
  invFun x := ⟨gh.symm x, (hk _).1 (by simpa using x.2)⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

def residueToReducedTower (D : Dat l a u) (hR : ∀ m, ∃ y : MarkedLineTower l (abar u a), (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j m) :
    IsLocalRing.ResidueField D.w →+* MarkedLineTower l (abar u a) where
  toFun m := ⟨D.j m, by obtain ⟨y, hy⟩ := hR m; rw [← hy]; exact y.2⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

def jE (D : Dat l a u) (hR : ∀ m, ∃ y : MarkedLineTower l (abar u a), (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j m) :
    IsLocalRing.ResidueField D.w ≃+* MarkedLineTower l (abar u a) :=
  RingEquiv.ofBijective (residueToReducedTower D hR)
    ⟨(residueToReducedTower D hR).injective, fun y => by
      obtain ⟨m, hm⟩ := D.onto y
      exact ⟨m, Subtype.ext hm⟩⟩

theorem coe_jE_eq_j (D : Dat l a u) (hR : ∀ m, ∃ y : MarkedLineTower l (abar u a), (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j m)
    (m : IsLocalRing.ResidueField D.w) : ((jE D hR m : MarkedLineTower l (abar u a)) : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j m :=
  rfl

end ReductionCompatibility₂
end G
end PadicSections

namespace PadicSections
namespace G
namespace ReductionCompatibility₂

open SpecialisationDatum GenusZeroSpecialisation HR

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

def phR (D : Dat l a u) (hR : ∀ m, ∃ y : MarkedLineTower l (abar u a), (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j m)
    (gh : MarkedLineTower l a ≃+* MarkedLineTower l a) (hk : ∀ x, gh x ∈ D.w ↔ x ∈ D.w) : MarkedLineTower l (abar u a) ≃+* MarkedLineTower l (abar u a) :=
  (jE D hR).symm.trans ((IsLocalRing.ResidueField.mapEquiv (wMap D gh hk)).trans (jE D hR))

theorem phR_jE_residue (D : Dat l a u) (hR : ∀ m, ∃ y : MarkedLineTower l (abar u a), (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j m)
    (gh : MarkedLineTower l a ≃+* MarkedLineTower l a) (hk : ∀ x, gh x ∈ D.w ↔ x ∈ D.w) (x : MarkedLineTower l a) (hx : x ∈ D.w) (hx' : gh x ∈ D.w) :
    phR D hR gh hk (jE D hR (IsLocalRing.residue D.w ⟨x, hx⟩)) = jE D hR (IsLocalRing.residue D.w ⟨gh x, hx'⟩) := by
  simp only [phR, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  rfl

end ReductionCompatibility₂
end G
end PadicSections

namespace PadicSections
namespace G
namespace ReductionCompatibility₂

open SpecialisationDatum GenusZeroSpecialisation HR

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem resE_congr (D : Dat l a u) (hR : ∀ m, ∃ y : MarkedLineTower l (abar u a), (y : AlgebraicClosure (RatFunc (ClosureResidueField u))) = D.j m)
    {x x' : MarkedLineTower l a} (hx : x ∈ D.w) (hx' : x' ∈ D.w) (h : x = x') :
    jE D hR (IsLocalRing.residue D.w ⟨x, hx⟩) = jE D hR (IsLocalRing.residue D.w ⟨x', hx'⟩) := by
  subst h; rfl

theorem t_mem (D : Dat l a u) : tM l a ∈ D.w := by
  have h := (D.gauss Polynomial.X).2 (fun m => by
    rw [Polynomial.coeff_X]; split_ifs
    · exact u.one_mem
    · exact u.zero_mem)
  rw [RatFunc.algebraMap_X] at h
  have h2 : (RatFunc.X : RatFunc (HE.Cl K)) ∈ D.w.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) := by
    rw [D.wOver]; exact h
  exact h2

theorem c_mem (D : Dat l a u) (c : HE.Cl K) (hc : c ∈ u) : cM l a c ∈ D.w := by
  have h := (D.gauss (Polynomial.C c)).2 (fun m => by
    rw [Polynomial.coeff_C]; split_ifs
    · exact hc
    · exact u.zero_mem)
  rw [RatFunc.algebraMap_C] at h
  have h2 : algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c ∈ D.w.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) := by
    rw [D.wOver]; exact h
  exact h2

end ReductionCompatibility₂

open SpecialisationDatum GenusZeroSpecialisation HR ReductionCompatibility₂

theorem specialisationRespectsReduction_of (hK : StabiliserPreservesTowerPlace) (hR : ResidueRangeLeReducedTower) : SpecialisationRespectsReduction := by
  intro K _ p l n a u hl hn ha hu D e he
  have hk := hK K p l n a u hl hn ha hu D e he
  have hr := hR K p l n a u hl hn ha hu D
  refine ⟨phR D hr e.1.2 hk, ?_, ?_, ?_⟩
  · show phR D hr e.1.2 hk (tM l (abar u a)) = tM l (abar u a)
    have ht := t_mem D
    have hE : jE D hr (IsLocalRing.residue D.w ⟨_, ht⟩) = tM l (abar u a) :=
      Subtype.ext (by rw [coe_jE_eq_j, D.jT ht]; rfl)
    have hft : e.1.2 (tM l a) = tM l a := e.2.1
    rw [← hE, phR_jE_residue D hr _ hk _ ht (by rw [hft]; exact ht)]
    exact resE_congr D hr _ _ hft
  · intro c hc hgc
    have hE : ∀ (c : HE.Cl K) (hc : c ∈ u),
        jE D hr (IsLocalRing.residue D.w ⟨_, c_mem D c hc⟩) = cM l (abar u a) (res u c hc) :=
      fun c hc => Subtype.ext (by rw [coe_jE_eq_j, D.jC c hc]; rfl)
    have hfc : e.1.2 (cM l a c) = cM l a (towerPairProj l a e c) := e.2.2 c
    rw [← hE c hc, ← hE _ hgc, phR_jE_residue D hr _ hk _ _ (by rw [hfc]; exact c_mem D _ hgc)]
    exact resE_congr D hr _ _ hfc
  · intro f f' hc y
    obtain ⟨m, rfl⟩ := (jE D hr).surjective y
    obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective m
    have hsp : ∀ (σ : MarkedLineGaloisGroup l a) (x : MarkedLineTower l a) (hx : x ∈ D.w) (h' : σ x ∈ D.w),
        D.sp σ (jE D hr (IsLocalRing.residue D.w ⟨x, hx⟩)) = jE D hr (IsLocalRing.residue D.w ⟨σ x, h'⟩) :=
      fun σ x hx h' => Subtype.ext (by rw [coe_jE_eq_j]; exact D.comp σ x hx _ (coe_jE_eq_j D hr _))
    have h1 : e.1.2.symm x ∈ D.w := (hk _).1 (by simpa using hx)
    have h2 : f (e.1.2.symm x) ∈ D.w := (D.keep f _).2 h1
    have h3 : e.1.2 (f (e.1.2.symm x)) ∈ D.w := (hk _).2 h2
    have h4 : f' x ∈ D.w := (D.keep f' x).2 hx
    have hinv : (phR D hr e.1.2 hk).symm (jE D hr (IsLocalRing.residue D.w ⟨x, hx⟩)) =
        jE D hr (IsLocalRing.residue D.w ⟨e.1.2.symm x, h1⟩) := by
      rw [RingEquiv.symm_apply_eq, phR_jE_residue D hr _ hk _ h1 (by simpa using hx)]
      exact resE_congr D hr _ _ (by simp)
    rw [hinv, hsp f _ h1 h2, phR_jE_residue D hr _ hk _ h2 h3, hsp f' x hx h4]
    exact resE_congr D hr _ _ (hc x)

end G
end PadicSections
