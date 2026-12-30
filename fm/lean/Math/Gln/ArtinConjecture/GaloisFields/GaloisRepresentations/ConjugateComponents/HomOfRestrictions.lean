import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.AbelianCharacters
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_conj
open LocalCorrespondence (lf WD)

section gen
variable {x y y' : LocalCorrespondence.LF}

def WeilGroupImageSet (e : LocalCorrespondence.Ext x y) : Set x.W := {g | ∃ g', e.Im g' g}

def HomOn (S : Set x.W) {n m : ℕ} (V : WD x n) (U : WD x m) : Submodule ℂ (Matrix (Fin n) (Fin m) ℂ) where
  carrier := {M | ∀ g ∈ S, V.ρ g * M = M * U.ρ g}
  zero_mem' := by intro g _; simp
  add_mem' := by intro a b ha hb g hg; rw [Matrix.mul_add, Matrix.add_mul, ha g hg, hb g hg]
  smul_mem' := by intro c a ha g hg; rw [Matrix.mul_smul, Matrix.smul_mul, ha g hg]

theorem gl_cancel {n : ℕ} (X : GL (Fin n) ℂ) {k : ℕ} (A : Matrix (Fin n) (Fin k) ℂ) : X.val * (X.inv * A) = A := by
  rw [← Matrix.mul_assoc, X.val_inv, Matrix.one_mul]

theorem gl_cancel' {n : ℕ} (X : GL (Fin n) ℂ) {k : ℕ} (A : Matrix (Fin n) (Fin k) ℂ) : X.inv * (X.val * A) = A := by
  rw [← Matrix.mul_assoc, X.inv_val, Matrix.one_mul]

theorem hom_res (e : LocalCorrespondence.Ext x y) (hs : ∀ w', ∃ w, e.Im w' w) {n m : ℕ} {V : WD x n} {Z : WD x m} {T : WD y n}
    {Y : WD y m} (hT : WD.IsRes e V T) (hY : WD.IsRes e Z Y) : ArtinGalois.EL.hom T Y = Module.finrank ℂ (HomOn (WeilGroupImageSet e) V Z) := by
  obtain ⟨X, -, hX⟩ := hT
  obtain ⟨X₂, -, hX₂⟩ := hY
  have m1 : ∀ M : ArtinGalois.EL.Hom T Y, X.inv * M.1 * X₂.val ∈ HomOn (WeilGroupImageSet e) V Z := by
    rintro ⟨M, hM⟩ g ⟨g', hg⟩
    have hV : V.ρ g = X.inv * (T.ρ g' * X.val) := by rw [hX g' g hg, gl_cancel']
    have hZ : Z.ρ g = X₂.inv * (Y.ρ g' * X₂.val) := by rw [hX₂ g' g hg, gl_cancel']
    have hM' : T.ρ g' * M = M * Y.ρ g' := hM g'
    rw [hV, hZ]
    simp only [Matrix.mul_assoc, gl_cancel]
    rw [← Matrix.mul_assoc (T.ρ g') M, hM', Matrix.mul_assoc]
  have m2 : ∀ N : HomOn (WeilGroupImageSet e) V Z, X.val * N.1 * X₂.inv ∈ ArtinGalois.EL.Hom T Y := by
    rintro ⟨N, hN⟩ g'
    obtain ⟨g, hg⟩ := hs g'
    have hT' : T.ρ g' = X.val * (V.ρ g * X.inv) := by
      rw [← Matrix.mul_assoc, ← hX g' g hg, Matrix.mul_assoc, X.val_inv, Matrix.mul_one]
    have hY' : Y.ρ g' = X₂.val * (Z.ρ g * X₂.inv) := by
      rw [← Matrix.mul_assoc, ← hX₂ g' g hg, Matrix.mul_assoc, X₂.val_inv, Matrix.mul_one]
    have hN' : V.ρ g * N = N * Z.ρ g := hN g ⟨g', hg⟩
    show T.ρ g' * (X.val * N * X₂.inv) = (X.val * N * X₂.inv) * Y.ρ g'
    rw [hT', hY']
    simp only [Matrix.mul_assoc, gl_cancel']
    rw [← Matrix.mul_assoc (V.ρ g) N, hN', Matrix.mul_assoc]
  let E : ArtinGalois.EL.Hom T Y ≃ₗ[ℂ] HomOn (WeilGroupImageSet e) V Z :=
    { toFun := fun M => ⟨_, m1 M⟩
      invFun := fun N => ⟨_, m2 N⟩
      map_add' := fun a b => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c a => Subtype.ext (by simp [Matrix.mul_smul, Matrix.smul_mul])
      left_inv := fun M => Subtype.ext (by
        show X.val * (X.inv * M.1 * X₂.val) * X₂.inv = M.1
        simp only [Matrix.mul_assoc, gl_cancel, X₂.val_inv, Matrix.mul_one])
      right_inv := fun N => Subtype.ext (by
        show X.inv * (X.val * N.1 * X₂.inv) * X₂.val = N.1
        simp only [Matrix.mul_assoc, gl_cancel', X₂.inv_val, Matrix.mul_one]) }
  exact E.finrank_eq

theorem hs_sub (e : LocalCorrespondence.Ext x y) (e' : LocalCorrespondence.Ext x y') (hq : y.q = y'.q)
    (hK : ∀ z : y'.K, ∃ t : y.K, e.b (e'.b.symm (algebraMap y'.K y'.Kb z)) = algebraMap y.K y.Kb t) :
    WeilGroupImageSet e ⊆ WeilGroupImageSet e' := by
  rintro g ⟨g', hg⟩
  let γ : y.Kb ≃+* y'.Kb := e.b.symm.trans e'.b
  let c : (y.Kb ≃ₐ[y.K] y.Kb) →* (y'.Kb ≃ₐ[y'.K] y'.Kb) :=
    { toFun := fun σ => AlgEquiv.ofRingEquiv (f := γ.symm.trans (σ.toRingEquiv.trans γ)) fun a => by
        obtain ⟨t, ht⟩ := hK a
        show e'.b (e.b.symm (σ (e.b (e'.b.symm (algebraMap y'.K y'.Kb a))))) = _
        rw [ht, AlgEquiv.commutes, ← ht, RingEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
      map_one' := AlgEquiv.ext fun z => γ.apply_symm_apply z
      map_mul' := fun σ τ => AlgEquiv.ext fun z => by
        show γ (σ (τ (γ.symm z))) = γ (σ (γ.symm (γ (τ (γ.symm z)))))
        rw [RingEquiv.symm_apply_apply] }
  let P := c.prodMap (MonoidHom.id (Multiplicative ℤ))
  have hP : y.W ≤ Subgroup.comap P y'.W := by
    refine (Subgroup.closure_le _).2 ?_
    rintro ⟨σ, d⟩ ⟨h1, h2⟩
    refine Subgroup.subset_closure ⟨h1, fun ζ m hm hζ => ?_⟩
    show γ (σ (γ.symm ζ)) = ζ ^ y'.q
    have hz : (γ.symm ζ) ^ y.q ^ m = γ.symm ζ := by
      rw [← map_pow, hq, hζ]
    rw [h2 _ m hm hz, map_pow, RingEquiv.apply_symm_apply, hq]
  refine ⟨⟨P g'.1, hP g'.2⟩, fun z => ?_⟩
  show e'.b (g.1.1 z) = γ (g'.1.1 (γ.symm (e'.b z)))
  have : γ.symm (e'.b z) = e.b z := by
    show e.b (e'.b.symm (e'.b z)) = e.b z
    rw [RingEquiv.symm_apply_apply]
  rw [this, ← hg z]
  show e'.b (g.1.1 z) = e'.b (e.b.symm (e.b (g.1.1 z)))
  rw [RingEquiv.symm_apply_apply]

end gen

theorem range_sub {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Normal F K] (i : F →+* L)
    (σ σ' : K →+* L) (hσ : σ.comp (algebraMap F K) = i) (hσ' : σ'.comp (algebraMap F K) = i) (y : K) :
    ∃ z, σ z = σ' y := by
  let _ : Algebra F L := i.toAlgebra
  let _ : Algebra K L := σ.toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun a => by
    show i a = σ (algebraMap F K a)
    rw [← hσ]; rfl
  have hc : ∀ a : F, σ' (algebraMap F K a) = algebraMap F L a := fun a => by
    show σ' (algebraMap F K a) = i a
    rw [← hσ']; rfl
  let φ : K →ₐ[F] L := AlgHom.mk σ' hc
  exact ⟨φ.restrictNormal K y, φ.restrictNormal_commutes K y⟩

end ArtinGaloisProofs.e_conj
