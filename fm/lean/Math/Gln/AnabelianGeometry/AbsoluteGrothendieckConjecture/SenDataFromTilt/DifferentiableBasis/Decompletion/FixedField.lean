import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.RectangularMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.GramBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.TateSenDescent.BoundedMatrices

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.WeakDecompletion Filter
  Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem baseGaloisGroup_smul_inv (σ : baseGaloisGroup p) (x : ℂ_[p]) : σ • x⁻¹ = (σ • x)⁻¹ := smul_inv'' σ x

theorem baseGaloisGroup_smul_add (σ : baseGaloisGroup p) (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y :=
  smul_add σ x y

theorem baseGaloisGroup_smul_neg (σ : baseGaloisGroup p) (x : ℂ_[p]) : σ • (-x) = -(σ • x) := smul_neg σ x

theorem baseGaloisGroup_smul_one (σ : baseGaloisGroup p) : σ • (1 : ℂ_[p]) = 1 := smul_one σ

theorem baseGaloisGroup_smul_zero_padicComplex (σ : baseGaloisGroup p) : σ • (0 : ℂ_[p]) = 0 := smul_zero σ

theorem baseGaloisGroup_smul_smul (σ τ : baseGaloisGroup p) (x : ℂ_[p]) : σ • τ • x = (σ * τ) • x :=
  (mul_smul σ τ x).symm

theorem baseGaloisGroup_one_smul (x : ℂ_[p]) : (1 : baseGaloisGroup p) • x = x := one_smul _ x

theorem continuous_baseGaloisGroup_smul (σ : baseGaloisGroup p) : Continuous fun x : ℂ_[p] => σ • x :=
  AddMonoidHomClass.continuous_of_bound (DistribMulAction.toAddMonoidHom ℂ_[p] σ) 1
    (fun x => by rw [one_mul]; exact (norm_baseGaloisGroup_smul p σ x).le)

theorem HH0_conj (σ τ : baseGaloisGroup p) (hτ : τ ∈ cyclotomicCharKer p) : σ⁻¹ * τ * σ ∈ cyclotomicCharKer p := by
  have hτ' : inertiaCyclotomicChar p τ = 1 := hτ
  show inertiaCyclotomicChar p (σ⁻¹ * τ * σ) = 1
  rw [map_mul, map_mul, hτ', mul_one, map_inv, inv_mul_cancel]

theorem smul_mem_cyclotomicTowerClosure (σ : baseGaloisGroup p) {x : ℂ_[p]} (hx : x ∈ cyclotomicTowerClosure p) :
    σ • x ∈ cyclotomicTowerClosure p := by
  refine fix_intro p (fun τ hτ => ?_)
  have hc := HH0_conj σ τ hτ
  have h1 : (σ⁻¹ * τ * σ) • x = x := smul_eq_of_isFixedBySubgroup p hx hc
  calc τ • σ • x = σ • (σ⁻¹ * τ * σ) • x := by
        rw [baseGaloisGroup_smul_smul, baseGaloisGroup_smul_smul]; congr 1; group
    _ = σ • x := by rw [h1]

theorem mem_cyclotomicTowerClosure_of_levelClosure {l : ℕ} {x : ℂ_[p]} (hx : x ∈ cyclotomicLevelClosure p l) : x ∈ cyclotomicTowerClosure p := by
  refine fix_intro p (fun σ hσ => ?_)
  have h1 : cyclotomicCharValue p σ = 1 := by
    have : inertiaCyclotomicChar p σ = 1 := hσ
    simp [cyclotomicCharValue, this]
  exact hx σ (by rw [h1, sub_self, norm_zero]; positivity)

def cyclotomicFixedSubfield : Subfield ℂ_[p] where
  carrier := cyclotomicTowerClosure p
  mul_mem' := fun {x y} hx hy => fix_intro p (fun σ hσ => by
    rw [baseGaloisGroup_smul_mul, smul_eq_of_isFixedBySubgroup p hx hσ, smul_eq_of_isFixedBySubgroup p hy hσ])
  one_mem' := fix_intro p (fun σ _ => baseGaloisGroup_smul_one σ)
  add_mem' := fun {x y} hx hy => fix_intro p (fun σ hσ => by
    rw [baseGaloisGroup_smul_add, smul_eq_of_isFixedBySubgroup p hx hσ, smul_eq_of_isFixedBySubgroup p hy hσ])
  zero_mem' := fix_intro p (fun σ _ => baseGaloisGroup_smul_zero_padicComplex σ)
  neg_mem' := fun {x} hx => fix_intro p (fun σ hσ => by
    rw [baseGaloisGroup_smul_neg, smul_eq_of_isFixedBySubgroup p hx hσ])
  inv_mem' := fun x hx => fix_intro p (fun σ hσ => by
    rw [baseGaloisGroup_smul_inv, smul_eq_of_isFixedBySubgroup p hx hσ])

theorem cyclotomicFixedSubfield_closed : IsClosed ((cyclotomicFixedSubfield (p := p) : Subfield ℂ_[p]) : Set ℂ_[p]) := by
  have : ((cyclotomicFixedSubfield (p := p) : Subfield ℂ_[p]) : Set ℂ_[p]) =
      ⋂ σ ∈ cyclotomicCharKer p, {x : ℂ_[p] | σ • x = x} := by
    ext x
    simp only [Set.mem_iInter]
    constructor
    · intro hx σ hσ; exact smul_eq_of_isFixedBySubgroup p hx hσ
    · intro hx; exact fix_intro p hx
  rw [this]
  exact isClosed_biInter (fun σ _ => isClosed_eq (continuous_baseGaloisGroup_smul σ) continuous_id)

instance cyclotomicFixedSubfield_complete : CompleteSpace (cyclotomicFixedSubfield (p := p)) :=
  cyclotomicFixedSubfield_closed.completeSpace_coe

def galoisAutCyclotomicFixed (g0 : baseGaloisGroup p) : cyclotomicFixedSubfield (p := p) ≃+* cyclotomicFixedSubfield (p := p) where
  toFun x := ⟨g0 • (x : ℂ_[p]), smul_mem_cyclotomicTowerClosure g0 x.2⟩
  invFun x := ⟨g0⁻¹ • (x : ℂ_[p]), smul_mem_cyclotomicTowerClosure g0⁻¹ x.2⟩
  left_inv x := Subtype.ext (by
    show g0⁻¹ • g0 • (x : ℂ_[p]) = x
    rw [baseGaloisGroup_smul_smul, inv_mul_cancel, baseGaloisGroup_one_smul])
  right_inv x := Subtype.ext (by
    show g0 • g0⁻¹ • (x : ℂ_[p]) = x
    rw [baseGaloisGroup_smul_smul, mul_inv_cancel, baseGaloisGroup_one_smul])
  map_mul' x y := Subtype.ext (by
    show g0 • ((x : ℂ_[p]) * y) = g0 • (x : ℂ_[p]) * g0 • (y : ℂ_[p])
    exact baseGaloisGroup_smul_mul p g0 _ _)
  map_add' x y := Subtype.ext (by
    show g0 • ((x : ℂ_[p]) + y) = g0 • (x : ℂ_[p]) + g0 • (y : ℂ_[p])
    exact baseGaloisGroup_smul_add g0 _ _)

theorem galoisAutCyclotomicFixed_val (g0 : baseGaloisGroup p) (x : cyclotomicFixedSubfield (p := p)) :
    ((galoisAutCyclotomicFixed g0 x : cyclotomicFixedSubfield (p := p)) : ℂ_[p]) = g0 • (x : ℂ_[p]) := rfl

def cyclotomicLevelSubring (l : ℕ) : Subring (cyclotomicFixedSubfield (p := p)) where
  carrier := {x | (x : ℂ_[p]) ∈ cyclotomicLevelClosure p l}
  mul_mem' := fun {x y} hx hy σ hσ => by
    show σ • ((x : ℂ_[p]) * y) = (x : ℂ_[p]) * y
    rw [baseGaloisGroup_smul_mul, hx σ hσ, hy σ hσ]
  one_mem' := fun σ _ => baseGaloisGroup_smul_one σ
  add_mem' := fun {x y} hx hy σ hσ => by
    show σ • ((x : ℂ_[p]) + y) = (x : ℂ_[p]) + y
    rw [baseGaloisGroup_smul_add, hx σ hσ, hy σ hσ]
  zero_mem' := fun σ _ => baseGaloisGroup_smul_zero_padicComplex σ
  neg_mem' := fun {x} hx σ hσ => by
    show σ • (-(x : ℂ_[p])) = -(x : ℂ_[p])
    rw [baseGaloisGroup_smul_neg, hx σ hσ]

theorem cyclotomicLevelSubring_closed (l : ℕ) :
    IsClosed ((cyclotomicLevelSubring (p := p) l : Subring (cyclotomicFixedSubfield (p := p))) :
      Set (cyclotomicFixedSubfield (p := p))) := by
  have : ((cyclotomicLevelSubring (p := p) l : Subring (cyclotomicFixedSubfield (p := p))) : Set (cyclotomicFixedSubfield (p := p))) =
      ⋂ σ ∈ {σ : baseGaloisGroup p | ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ))},
        {x : cyclotomicFixedSubfield (p := p) | σ • (x : ℂ_[p]) = x} := by
    ext x
    simp only [Set.mem_iInter]
    rfl
  rw [this]
  exact isClosed_biInter (fun σ _ => isClosed_eq
    ((continuous_baseGaloisGroup_smul σ).comp continuous_subtype_val) continuous_subtype_val)

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
