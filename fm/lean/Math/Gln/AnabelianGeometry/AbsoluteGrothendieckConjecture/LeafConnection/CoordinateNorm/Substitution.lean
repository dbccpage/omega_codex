import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.CoordinatesAndLaws

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 MvPowerSeries
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

def nuZ (l : Fin (m + 1) → PowerSeries CC) : Fin (m + 1) → PS m CC := fun i => inV i (l i)

theorem coordSubst_eq_subst (l : Fin (m + 1) → PowerSeries CC) (f : PS m CC) : sb l f = subst (nuZ l) f := rfl

theorem coeff_inVariable₂ (i : Fin (m + 1)) (g : PowerSeries CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (inV i g : PS m CC) = if I = Finsupp.single i (I i) then PowerSeries.coeff (I i) g else 0 := by
  classical
  unfold inV
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)),
    finsum_eq_single _ (I i)]
  · rw [X_pow_eq, coeff_monomial]
    by_cases h : I = Finsupp.single i (I i)
    · rw [if_pos h, if_pos h, smul_eq_mul, mul_one]
    · rw [if_neg h, if_neg h, smul_zero]
  · intro k hk
    rw [X_pow_eq, coeff_monomial, if_neg, smul_zero]
    intro e
    apply hk
    rw [e]
    simp

theorem constantCoeff_inVariable (i : Fin (m + 1)) (g : PowerSeries CC) :
    constantCoeff (inV i g : PS m CC) = PowerSeries.constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_inVariable₂]
  simp

theorem coeff_single_one_inVariable (i j : Fin (m + 1)) (g : PowerSeries CC) :
    coeff (Finsupp.single j 1) (inV i g : PS m CC) = if i = j then PowerSeries.coeff 1 g else 0 := by
  classical
  rw [coeff_inVariable₂]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg]
    rw [Finsupp.single_apply, if_neg (Ne.symm h), Finsupp.single_zero]
    exact fun e => by simpa using congrArg (fun I => I j) e

variable {l : Fin (m + 1) → PowerSeries CC}

theorem nu_Z_cc (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (i : Fin (m + 1)) :
    constantCoeff (nuZ l i) = 0 := by
  rw [nuZ, constantCoeff_inVariable, h0]

theorem nu_hasSubst (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) : HasSubst (nuZ l) :=
  hasSubst_of_constantCoeff_zero (nu_Z_cc h0)

theorem nu_coord (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (h1 : ∀ i, PowerSeries.coeff 1 (l i) ≠ 0) :
    UltrametricPolydiscs.Coord (nuZ l) := by
  classical
  refine ⟨nu_Z_cc h0, ?_⟩
  have e : (Matrix.of fun i j : Fin (m + 1) => coeff (Finsupp.single j 1) (nuZ l i)) =
      Matrix.diagonal fun i => PowerSeries.coeff 1 (l i) := by
    ext i j
    simp only [Matrix.of_apply, nuZ, coeff_single_one_inVariable, Matrix.diagonal_apply]
  rw [e, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => h1 i

def nuH (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) : PS m CC →+* PS m CC :=
  (substAlgHom (nu_hasSubst h0)).toRingHom

theorem coordSubstHom_apply (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (f : PS m CC) : nuH h0 f = sb l f := by
  rw [nuH, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]
  rfl

theorem coordSubst_add (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (f g : PS m CC) :
    sb l (f + g) = sb l f + sb l g := by
  rw [← coordSubstHom_apply h0, map_add, coordSubstHom_apply, coordSubstHom_apply]
theorem coordSubst_mul (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (f g : PS m CC) :
    sb l (f * g) = sb l f * sb l g := by
  rw [← coordSubstHom_apply h0, map_mul, coordSubstHom_apply, coordSubstHom_apply]
theorem coordSubst_sub (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (f g : PS m CC) :
    sb l (f - g) = sb l f - sb l g := by
  rw [← coordSubstHom_apply h0, map_sub, coordSubstHom_apply, coordSubstHom_apply]
theorem coordSubst_one (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) : sb l (1 : PS m CC) = 1 := by
  rw [← coordSubstHom_apply h0, map_one]
theorem coordSubst_pow (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (f : PS m CC) (n : ℕ) :
    sb l (f ^ n) = sb l f ^ n := by
  rw [← coordSubstHom_apply h0, map_pow, coordSubstHom_apply]
theorem coordSubst_C (c : CC) : sb l (C c : PS m CC) = C c := by
  rw [coordSubst_eq_subst, subst_C]
theorem coordSubst_X (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (i : Fin (m + 1)) :
    sb l (X i : PS m CC) = inV i (l i) := by
  rw [coordSubst_eq_subst, subst_X (nu_hasSubst h0)]
  rfl

theorem coordSubst_injective (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (h1 : ∀ i, PowerSeries.coeff 1 (l i) ≠ 0)
    {f f' : PS m CC} (e : sb l f = sb l f') : f = f' :=
  UltrametricPolydiscs.Coord.inj (nu_coord h0 h1) e

def nuW (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (h1 : ∀ i, PowerSeries.coeff 1 (l i) ≠ 0) :
    Fin (m + 1) → PS m CC := Classical.choose (UltrametricPolydiscs.coord_inv (nu_coord h0 h1))

theorem inverseCoord_spec (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (h1 : ∀ i, PowerSeries.coeff 1 (l i) ≠ 0) :
    UltrametricPolydiscs.Coord (nuW h0 h1) ∧ (∀ i, subst (nuZ l) (nuW h0 h1 i) = X i) ∧
      ∀ i, subst (nuW h0 h1) (nuZ l i) = X i :=
  Classical.choose_spec (UltrametricPolydiscs.coord_inv (nu_coord h0 h1))

def substRingEquiv (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (h1 : ∀ i, PowerSeries.coeff 1 (l i) ≠ 0) :
    PS m CC ≃+* PS m CC where
  toFun := sb l
  invFun := subst (nuW h0 h1)
  left_inv f := by
    have hW := UltrametricPolydiscs.Coord.hasSubst (inverseCoord_spec h0 h1).1
    show subst (nuW h0 h1) (subst (nuZ l) f) = f
    rw [subst_comp_subst_apply (nu_hasSubst h0) hW]
    simp only [(inverseCoord_spec h0 h1).2.2]
    rw [subst_self]
    rfl
  right_inv f := by
    have hW := UltrametricPolydiscs.Coord.hasSubst (inverseCoord_spec h0 h1).1
    show subst (nuZ l) (subst (nuW h0 h1) f) = f
    rw [subst_comp_subst_apply hW (nu_hasSubst h0)]
    simp only [(inverseCoord_spec h0 h1).2.1]
    rw [subst_self]
    rfl
  map_mul' f g := coordSubst_mul h0 f g
  map_add' f g := coordSubst_add h0 f g

theorem substRingEquiv_apply (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (h1 : ∀ i, PowerSeries.coeff 1 (l i) ≠ 0)
    (f : PS m CC) : substRingEquiv h0 h1 f = sb l f := rfl

theorem coordSubst_surjective (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (h1 : ∀ i, PowerSeries.coeff 1 (l i) ≠ 0)
    (g : PS m CC) : ∃ f, sb l f = g :=
  ⟨(substRingEquiv h0 h1).symm g, (substRingEquiv h0 h1).apply_symm_apply g⟩

theorem coordSubst_inVariable (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (i : Fin (m + 1)) (g : PowerSeries CC) :
    sb l (inV i g) = inV i (PowerSeries.subst (l i) g) := by
  have hX : HasSubst (fun _ : Unit => (X i : PS m CC)) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp
  have hl : HasSubst (fun _ : Unit => l i) :=
    hasSubst_of_constantCoeff_zero fun _ => h0 i
  show subst (nuZ l) (subst (fun _ : Unit => (X i : PS m CC)) g) =
    subst (fun _ : Unit => (X i : PS m CC)) (subst (fun _ : Unit => l i) g)
  rw [subst_comp_subst_apply hX (nu_hasSubst h0), subst_comp_subst_apply hl hX]
  congr 1
  funext _
  rw [subst_X (nu_hasSubst h0)]
  rfl

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
