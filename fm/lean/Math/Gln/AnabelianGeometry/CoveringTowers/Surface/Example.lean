import Gln.AnabelianGeometry.CoveringTowers.Surface.Outer

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix Tower.Profinite

variable {p g : ℕ} [Fact p.Prime]

namespace SurfaceGroup

def homologyMatrix (α : ContinuousAut (SurfaceGroup p g)) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p] :=
  .of fun i j => (abelianize p g (α (gen p g j))).toAdd i

theorem abelianize_aut_apply (α : ContinuousAut (SurfaceGroup p g)) (x : SurfaceGroup p g) :
    (abelianize p g (α x)).toAdd = homologyMatrix α *ᵥ (abelianize p g x).toAdd := by
  let f : SurfaceGroup p g →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]) :=
    ⟨.mk' (fun x => .ofAdd (homologyMatrix α *ᵥ (abelianize p g x).toAdd)) (by simp [mulVec_add]),
      continuous_ofAdd.comp
        (continuous_const.matrix_mulVec (continuous_toAdd.comp (map_continuous _)))⟩
  refine DFunLike.congr_fun (hom_ext (f := (abelianize p g).comp α.equiv) (f' := f) fun j => ?_) x
  change (homologyMatrix α).col j = homologyMatrix α *ᵥ (abelianize p g (gen p g j)).toAdd
  simp

theorem homologyMatrix_eq {α : ContinuousAut (SurfaceGroup p g)}
    {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p]}
    (h : ∀ x, (abelianize p g (α x)).toAdd = A *ᵥ (abelianize p g x).toAdd) : homologyMatrix α = A := by
  ext i j
  simp [homologyMatrix, h]

variable (p g) in
def homologyRepresentation :
    ContinuousAut (SurfaceGroup p g) →ₜ* Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p] where
  toFun := homologyMatrix
  map_one' := homologyMatrix_eq (by simp)
  map_mul' α β := homologyMatrix_eq fun x => by
    rw [ContinuousAut.mul_apply, abelianize_aut_apply, abelianize_aut_apply, mulVec_mulVec]
  continuous_toFun := continuous_matrix fun i _ => (continuous_apply i).comp <|
    continuous_toAdd.comp ((map_continuous (abelianize p g)).comp (ContinuousAut.continuous_eval _))

theorem exists_fullRepresentation (hg : 0 < g) :
    ∃ ρ : FullRepresentation p g (.of (ContinuousAut (SurfaceGroup p g))),
      ρ.hom = homologyRepresentation p g := by
  let r := homologyRepresentation p g
  let m (α) : ℤ_[p] := (r α * J (Fin g) ℤ_[p] * (r α)ᵀ) (.inr ⟨0, hg⟩) (.inl ⟨0, hg⟩)
  have unique {α} {c : ℤ_[p]} (h : r α * J (Fin g) ℤ_[p] * (r α)ᵀ = c • J (Fin g) ℤ_[p]) : m α = c := by
    simp only [m, h]
    simp [J]
  have hm (α) : r α * J (Fin g) ℤ_[p] * (r α)ᵀ = m α • J (Fin g) ℤ_[p] := by
    obtain ⟨c, hc⟩ := exists_multiplier (x := fun i => α (gen p g i)) (A := r α)
      (by simp [← map_surfaceRelator]) fun _ _ => rfl
    rw [unique hc, hc]
  have hmul (α β) : m (α * β) = m α * m β := unique <| calc
    _ = r α * (r β * J (Fin g) ℤ_[p] * (r β)ᵀ) * (r α)ᵀ := by simp [mul_assoc]
    _ = _ := by simp [hm, smul_smul, mul_comm]
  have hc : Continuous m :=
    (((map_continuous r).mul continuous_const).mul (map_continuous r).matrix_transpose).matrix_elem _ _
  refine ⟨⟨r, ⟨⟨⟨m, unique (α := 1) (by simp)⟩, hmul⟩, hc⟩, hm, fun A hA => ?_⟩, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_equiv_of_similitude (A := A) isUnit_one (by rwa [one_smul])
  exact ⟨ContinuousAut.of φ, homologyMatrix_eq hφ⟩

theorem exists_liesOver (hg : 2 ≤ g) : ∃ (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G)
    (Φ : Extension (SurfaceGroup p g) G), Φ.LiesOver ρ := by
  obtain ⟨ρ, hρ⟩ := exists_fullRepresentation (p := p) (g := g) (by omega)
  obtain ⟨Φ, i, hi⟩ :=
    (outerActionTheorem p g (.of (ContinuousAut (SurfaceGroup p g))) hg).1.exists_extension
      (quotientMap (ContinuousAut.inner _))
  refine ⟨_, ρ, Φ, (abelianize p g).comp i.symm, (abelianize_surjective p g).comp i.symm.surjective,
    fun e => (EquivLike.surjective i).forall.2 fun x => ?_⟩
  obtain ⟨α, hα, h⟩ := hi e
  obtain ⟨y, hy⟩ := ContinuousAut.mem_inner.1 (QuotientGroup.eq.1 hα.symm)
  have he : ρ.hom (Φ.proj e) = homologyMatrix (α * ContinuousAut.conj y) := by
    rw [hy, mul_inv_cancel_left, hρ]
    rfl
  rw [he, show MulAut.conjNormal e (i x) = i (α x) from Subtype.ext (h x).symm]
  simp [← abelianize_aut_apply]

end SurfaceGroup

theorem Extension.LiesOver.truncation {k : ℕ} {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
    {Φ : Extension (SurfaceGroup p g) G} {X : Level p g k G} (h : Φ.LiesOver ρ) (f : Φ.Surjection X)
    (hk : 1 ≤ k) : X.LiesOver ρ := by
  obtain ⟨a, ha, h⟩ := h
  let f₀ := f.kernelMap
  have hf : Function.Surjective f₀ := f.kernelMap_surjective
  have hker : f₀.toMonoidHom.ker ≤ a.toMonoidHom.ker := fun y hy => Layer.apply_eq_one a <|
    derived_antitone Φ.isClosed_kernel hk (f.ker_eq_derived_of_surface.le (congrArg Subtype.val hy))
  refine ⟨descend f₀ hf a hker, ha.forall.2 fun y => ⟨f₀ y, descend_apply ..⟩,
    f.surjective.forall.2 fun e => hf.forall.2 fun y => ?_⟩
  have he : MulAut.conjNormal (f.hom e) (f₀ y) = f₀ (MulAut.conjNormal e y) :=
    Subtype.ext (show f.hom e * f.hom y * (f.hom e)⁻¹ = f.hom (e * y * e⁻¹) by simp)
  rw [he, descend_apply, descend_apply, f.proj_hom, h]

theorem exampleTheorem : ExampleTheorem := fun p g _ hg => by
  obtain ⟨G, ρ, Φ, h⟩ := SurfaceGroup.exists_liesOver (p := p) hg
  refine ⟨G, ρ, ⟨Φ, h⟩, fun k hk => ?_⟩
  obtain ⟨Y, ⟨f⟩⟩ := Φ.exists_level (k + 1)
  obtain ⟨X, ⟨d⟩⟩ := Y.exists_truncation k.le_succ
  exact ⟨X, h.truncation (d.comp f) hk, ⟨Y, d⟩⟩

end MainClauses.AnabelianReciprocity.Tower
