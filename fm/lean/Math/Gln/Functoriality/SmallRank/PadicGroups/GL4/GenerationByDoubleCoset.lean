import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianQuasiFiniteOfFiniteKernel
section
open Matrix
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace DoubleCosetGeneration
open MiddleDegreeVanishing.SG
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}

def diagonalUnitsGL4 (v : AutomorphyLiftingStatement.Pl E) : (Fin 4 → (DefiniteUnitaryGroup.Ew E v)ˣ) →* LocalGL4 v where
  toFun t := ⟨diagonal fun i => (t i).val, diagonal fun i => ((t i)⁻¹).val, by simp, by simp⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [diagonal_mul_diagonal])

theorem diagonalGL_val₄ (t : Fin 4 → (DefiniteUnitaryGroup.Ew E v)ˣ) : (diagonalUnitsGL4 v t).val = diagonal fun i => (t i).val := rfl
theorem diagonalGL_inv_val (t : Fin 4 → (DefiniteUnitaryGroup.Ew E v)ˣ) : ((diagonalUnitsGL4 v t)⁻¹).val = diagonal fun i => ((t i)⁻¹).val := rfl

theorem integralMatrix_diagonal₅ (d : Fin 4 → DefiniteUnitaryGroup.Ew E v) (h : ∀ i, Valued.v (d i) ≤ 1) : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (diagonal d) := fun i j => by
  by_cases e : i = j
  · subst e; simpa using h i
  · simp [diagonal_apply_ne _ e]

theorem integralMatrix_one_submatrix₂ (σ τ : Fin 4 → Fin 4) : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ ((1 : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E v)).submatrix σ τ) := fun i j => by
  by_cases e : σ i = τ j <;> simp [one_apply, e]

def permutationMatrixGL4 (v : AutomorphyLiftingStatement.Pl E) (σ : Equiv.Perm (Fin 4)) : LocalGL4 v :=
  ⟨(1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix σ (Equiv.refl _), (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix (Equiv.refl _) σ,
    by rw [submatrix_mul_equiv, mul_one, submatrix_one_equiv],
    by rw [submatrix_mul_equiv, mul_one, submatrix_one_equiv]⟩

theorem permMatrix_mem_integralGL₂ (σ : Equiv.Perm (Fin 4)) : permutationMatrixGL4 v σ ∈ UnitarySimilitudeShimura.IntegralGLSet v 4 := ⟨integralMatrix_one_submatrix₂ _ _, integralMatrix_one_submatrix₂ _ _⟩

theorem diagonalGL_mem_integralGL (t : Fin 4 → (DefiniteUnitaryGroup.Ew E v)ˣ) (h : ∀ i, Valued.v (t i).val = 1) : diagonalUnitsGL4 v t ∈ UnitarySimilitudeShimura.IntegralGLSet v 4 := by
  refine ⟨integralMatrix_diagonal₅ _ fun i => (h i).le, integralMatrix_diagonal₅ _ fun i => ?_⟩
  rw [Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]

theorem diagonal_mulSingle_mem_heckeCoset (i : Fin 4) (ϖ : (DefiniteUnitaryGroup.Ew E v)ˣ) (h : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) :
    diagonalUnitsGL4 v (Pi.mulSingle i ϖ) ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 1 := by
  refine ⟨permutationMatrixGL4 v (Equiv.swap 0 i), permMatrix_mem_integralGL₂ _, (permutationMatrixGL4 v (Equiv.swap 0 i))⁻¹, ⟨(permMatrix_mem_integralGL₂ _).2, ?_⟩, ϖ.val, h, ?_⟩
  · simpa using (permMatrix_mem_integralGL₂ (v := v) (Equiv.swap 0 i)).1
  · show diagonal _ = (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix (Equiv.swap 0 i) (Equiv.refl _) * _ *
      (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix (Equiv.refl _) (Equiv.swap 0 i)
    have e1 : ∀ D : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E v), (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix (Equiv.swap 0 i) (Equiv.refl _) * D *
        (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix (Equiv.refl _) (Equiv.swap 0 i) = D.submatrix (Equiv.swap 0 i) (Equiv.swap 0 i) := fun D => by
      have : D = D.submatrix (Equiv.refl _) (Equiv.refl _) := by simp
      rw [this, submatrix_mul_equiv, one_mul, submatrix_mul_equiv, mul_one]
      simp
    rw [e1, submatrix_diagonal_equiv]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · have : ¬ (Equiv.swap 0 i j).val < 1 := by
        intro hlt
        have h0 : Equiv.swap 0 i j = 0 := Fin.ext (by omega)
        exact hj (by simpa using (Equiv.swap_apply_eq_iff.1 h0))
      simp only [Function.comp_apply, if_neg this, Pi.mulSingle_eq_of_ne hj, Units.val_one]

theorem unit_dec (ϖ x : (DefiniteUnitaryGroup.Ew E v)ˣ) (h : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) :
    ∃ (n : ℤ) (u : (DefiniteUnitaryGroup.Ew E v)ˣ), Valued.v u.val = 1 ∧ x = ϖ ^ n * u := by
  have hx : Valued.v x.val ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
  refine ⟨-WithZero.log (Valued.v x.val), ϖ ^ (WithZero.log (Valued.v x.val)) * x, ?_, by simp [_root_.zpow_neg]⟩
  have : Valued.v ((ϖ ^ (WithZero.log (Valued.v x.val)) : (DefiniteUnitaryGroup.Ew E v)ˣ)).val = (WithZero.exp (WithZero.log (Valued.v x.val)))⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, h, ← WithZero.exp_zsmul]
    simp [WithZero.exp_neg]
  rw [Units.val_mul, map_mul, this, WithZero.exp_log hx, inv_mul_cancel₀ hx]

theorem diagonalGL_mem_of_tset_subset (H : Subgroup (LocalGL4 v)) (hK : ∀ g ∈ UnitarySimilitudeShimura.IntegralGLSet v 4, g ∈ H) (hT : ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 1, g ∈ H)
    (ϖ : (DefiniteUnitaryGroup.Ew E v)ˣ) (h : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) (t : Fin 4 → (DefiniteUnitaryGroup.Ew E v)ˣ) : diagonalUnitsGL4 v t ∈ H := by
  have hH : t ∈ H.comap (diagonalUnitsGL4 v) := by
    rw [← Finset.univ_prod_mulSingle t]
    refine Subgroup.prod_mem _ fun i _ => ?_
    obtain ⟨n, u, hu, e⟩ := unit_dec ϖ (t i) h
    rw [e, Pi.mulSingle_mul, Pi.mulSingle_zpow]
    have a1 : Pi.mulSingle i ϖ ∈ H.comap (diagonalUnitsGL4 v) := hT _ (diagonal_mulSingle_mem_heckeCoset i ϖ h)
    have a2 : Pi.mulSingle i u ∈ H.comap (diagonalUnitsGL4 v) := hK _ (diagonalGL_mem_integralGL _ fun j => ?_)
    · exact mul_mem (zpow_mem a1 n) a2
    by_cases hj : j = i
    · subst hj; simpa using hu
    · simp [Pi.mulSingle_eq_of_ne hj]
  exact hH

theorem transvection_mem_integralGL₂ (i j : Fin 4) (hij : i ≠ j) (g : LocalGL4 v) (hg : g.val = transvection i j 1)
    (hi : (g⁻¹).val = transvection i j (-1)) : g ∈ UnitarySimilitudeShimura.IntegralGLSet v 4 := by
  have hint : ∀ c : DefiniteUnitaryGroup.Ew E v, Valued.v c ≤ 1 → UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (transvection i j c) := fun c hc a b => by
    simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs <;> simp [hc]
  exact ⟨hg ▸ hint _ (by simp), hi ▸ hint _ (by simp)⟩

theorem tr_conj {F : Type} [Field F] (i j : Fin 4) (hij : i ≠ j) (c : F) (d : Fin 4 → F) (hi : d i = c) (hj : d j = 1)
    (a b : Fin 4) : d a * transvection i j 1 a b = transvection i j c a b * d b := by
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h
    simp [hij, hi, hj]
  · rw [if_neg h, if_neg h]
    by_cases e : a = b
    · subst e; simp [mul_comm]
    · simp [e]

theorem gen (H : Subgroup (LocalGL4 v)) (hK : ∀ g ∈ UnitarySimilitudeShimura.IntegralGLSet v 4, g ∈ H) (hT : ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 1, g ∈ H)
    (ϖ : (DefiniteUnitaryGroup.Ew E v)ˣ) (h : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) (g : LocalGL4 v) : g ∈ H := by
  have key : ∃ g' ∈ H, g'.val = g.val := by
    refine diagonal_transvection_induction_of_det_ne_zero (fun M => ∃ g' ∈ H, g'.val = M) g.val
      ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero (fun D hD => ?_) (fun t => ?_) ?_
    · have hne : ∀ i, D i ≠ 0 := fun i e => hD (by
        rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) e)
      exact ⟨_, diagonalGL_mem_of_tset_subset H hK hT ϖ h fun i => Units.mk0 _ (hne i), by simp [diagonalGL_val₄]⟩
    · by_cases hc : t.c = 0
      · exact ⟨1, one_mem _, by simp [TransvectionStruct.toMatrix, hc, transvection_zero]⟩
      · let d := diagonalUnitsGL4 v (Pi.mulSingle t.i (Units.mk0 _ hc))
        let e : LocalGL4 v := ⟨transvection t.i t.j 1, transvection t.i t.j (-1),
          by rw [transvection_mul_transvection_same _ _ t.hij]; simp,
          by rw [transvection_mul_transvection_same _ _ t.hij]; simp⟩
        have he : e ∈ H := hK _ (transvection_mem_integralGL₂ t.i t.j t.hij e rfl rfl)
        refine ⟨d * e * d⁻¹, mul_mem (mul_mem (diagonalGL_mem_of_tset_subset H hK hT ϖ h _) he) (inv_mem (diagonalGL_mem_of_tset_subset H hK hT ϖ h _)), ?_⟩
        have hde : d.val * e.val = t.toMatrix * d.val := by
          show diagonal _ * transvection _ _ _ = transvection _ _ _ * diagonal _
          refine Matrix.ext fun a b => ?_
          rw [diagonal_mul, mul_diagonal]
          have e1 : (Pi.mulSingle (M := fun _ => (DefiniteUnitaryGroup.Ew E v)ˣ) t.i (Units.mk0 t.c hc) t.i).val = t.c := by
            rw [Pi.mulSingle_eq_same]; rfl
          have e2 : (Pi.mulSingle (M := fun _ => (DefiniteUnitaryGroup.Ew E v)ˣ) t.i (Units.mk0 t.c hc) t.j).val = 1 := by
            rw [Pi.mulSingle_eq_of_ne t.hij.symm]; rfl
          exact tr_conj t.i t.j t.hij t.c (fun k => (Pi.mulSingle (M := fun _ => (DefiniteUnitaryGroup.Ew E v)ˣ) t.i (Units.mk0 t.c hc) k).val) e1 e2 a b
        rw [Units.val_mul, Units.val_mul, hde, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    · rintro A B - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a * b, mul_mem ha hb, rfl⟩
  obtain ⟨g', hg, e⟩ := key
  rwa [← Units.ext e]
theorem v_nat (n : ℕ) : Valued.v ((n : DefiniteUnitaryGroup.Ew E v)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))

theorem v_int (n : ℤ) : Valued.v ((n : DefiniteUnitaryGroup.Ew E v)) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using v_nat m
  · simpa using v_nat m

theorem v_cop {l m : ℕ} (hp : l.Prime) (hl : Valued.v ((l : DefiniteUnitaryGroup.Ew E v)) = WithZero.exp (-1 : ℤ)) (hm : ¬ l ∣ m) :
    Valued.v ((m : DefiniteUnitaryGroup.Ew E v)) = 1 := by
  have hc : IsCoprime (m : ℤ) (l : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm
  obtain ⟨a, b, e⟩ := hc
  have e' : ((a : DefiniteUnitaryGroup.Ew E v)) * m + b * l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → DefiniteUnitaryGroup.Ew E v) e
  have h1 : Valued.v ((b : DefiniteUnitaryGroup.Ew E v) * l) < 1 := by
    rw [map_mul, hl]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int b)) (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  refine le_antisymm (v_nat m) ?_
  by_contra hlt
  have h2 : Valued.v ((a : DefiniteUnitaryGroup.Ew E v) * m) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int a)) (not_le.1 hlt)
  have h3 := Valuation.map_add_lt _ h2 h1
  rw [e', map_one] at h3
  exact lt_irrefl _ h3

theorem int_of_nsmul {m : ℕ} (hm : Valued.v ((m : DefiniteUnitaryGroup.Ew E v)) = 1) {a : VLf v} (h : IsIntegralVector₄ (m • a)) : IsIntegralVector₄ a := fun i => by
  have := h i
  rwa [Pi.smul_apply, nsmul_eq_mul, map_mul, hm, one_mul] at this

theorem int_sub {a b : VLf v} (ha : IsIntegralVector₄ a) (hb : IsIntegralVector₄ b) : IsIntegralVector₄ (a - b) := fun i =>
  (Valuation.map_sub _ _ _).trans (max_le (ha i) (hb i))

theorem int_nsmul (n : ℕ) {a : VLf v} (ha : IsIntegralVector₄ a) : IsIntegralVector₄ (n • a) := fun i => by
  rw [Pi.smul_apply, nsmul_eq_mul, map_mul]
  exact mul_le_one' (v_nat n) (ha i)

theorem int_mv (l r : ℕ) (M : Matrix (Fin 4) (Fin 4) (DefiniteUnitaryGroup.Ew E v)) (hM : ∀ i j, Valued.v ((l : DefiniteUnitaryGroup.Ew E v) ^ r * M i j) ≤ 1)
    {a : VLf v} (ha : IsIntegralVector₄ a) : IsIntegralVector₄ ((l ^ r) • (M *ᵥ a)) := fun i => by
  rw [Pi.smul_apply, nsmul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [← mul_assoc, map_mul]
  push_cast
  exact mul_le_one' (hM i j) (ha j)

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents₂ D.O D.I} {w : D.I}

theorem lat_fix (lw : LocalDataAtPlace₂ D L w v) (δ : LocalGL4 v) (r : ℕ) (hB : IsBoundedDenominator₂ L.l r δ) (m : ℕ) (hm : ¬ L.l ∣ m) (y : D.V)
    (hy : m • y ∈ D.Λ) : L.l ^ r • (lw.inc δ)⁻¹ • y - L.l ^ r • y ∈ D.Λ := by
  obtain ⟨a, b, z, hz, rfl⟩ := lw.dec y
  have hmv := v_cop L.prime lw.deg.2 hm
  have e1 : m • (lw.ι₁ a + lw.ι₂ b + z) = lw.ι₁ (m • a) + lw.ι₂ (m • b) + m • z := by
    simp only [smul_add, map_nsmul]
  rw [e1] at hy
  obtain ⟨ha, hb, -⟩ := (lw.mem _ _ _ (nsmul_mem hz m)).1 hy
  have ha' := int_of_nsmul hmv ha
  have hb' := int_of_nsmul hmv hb
  have e2 : L.l ^ r • (lw.inc δ)⁻¹ • (lw.ι₁ a + lw.ι₂ b + z) - L.l ^ r • (lw.ι₁ a + lw.ι₂ b + z) =
      lw.ι₁ (L.l ^ r • (δ⁻¹.val *ᵥ a) - L.l ^ r • a) + lw.ι₂ (L.l ^ r • (δ.valᵀ *ᵥ b) - L.l ^ r • b) + 0 := by
    have e3 : (lw.inc δ)⁻¹ • (lw.ι₁ a + lw.ι₂ b + z) = lw.ι₁ (δ⁻¹.val *ᵥ a) + lw.ι₂ (δ.valᵀ *ᵥ b) + z := by
      rw [← map_inv, smul_add, smul_add, lw.inc₁, lw.inc₂, lw.inc₀ _ z hz, inv_inv]
    rw [e3]
    simp only [smul_add, map_sub, map_nsmul]
    abel
  rw [e2]
  refine (lw.mem _ _ 0 (zero_mem _)).2 ⟨int_sub (int_mv _ _ _ hB.2 ha') (int_nsmul _ ha'),
    int_sub (int_mv _ _ _ (fun i j => hB.1 j i) hb') (int_nsmul _ hb'), zero_mem _⟩

theorem map_specialisation_eq_pow_smul_of_not_dvd {A B : Type} [AddCommGroup A] [AddCommGroup B] (lw : LocalDataAtPlace₂ D L w v) (δ : LocalGL4 v) (r : ℕ) (hB : IsBoundedDenominator₂ L.l r δ)
    (sp : D.V →+ A) (sp' : D.V →+ B) (f : A →+ B) (H : ∀ y, f (sp (lw.inc δ • y)) = sp' (L.l ^ r • y))
    (hΛ : ∀ y ∈ D.Λ, sp' y = 0) (m : ℕ) (hm : ¬ L.l ∣ m) (y : D.V) (hy : m • y ∈ D.Λ) :
    f (sp y) = L.l ^ r • sp' y := by
  have h1 := H ((lw.inc δ)⁻¹ • y)
  rw [smul_inv_smul] at h1
  rw [h1, ← map_nsmul, ← sub_eq_zero, ← map_sub]
  exact hΛ _ (lat_fix lw δ r hB m hm y hy)
end DoubleCosetGeneration
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace IsogenyTorsionLift
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog isogOf_holds lieEx_holds)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas
section
variable {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω} {T : Type} [CommRing T] [Algebra T 𝒪] {g : ℕ}
  {X : AbS T g} {XΩ : AbS Ω g} {Xv : AbS (ResidueField 𝒪) g} {gA : XΩ.A ⟶ X.A} {gv : Xv.A ⟶ X.A}

variable (T 𝒪) in
theorem specMap_subtype_comp_algebraMap : spm 𝒪.subtype ≫ spm (algebraMap T 𝒪) =
    spm (algebraMap Ω Ω) ≫ spm (𝒪.subtype.comp (algebraMap T 𝒪)) := by
  rw [_root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
  simp [spm]

variable (T 𝒪) in
theorem specMap_residue_comp_algebraMap : spm (residue 𝒪) ≫ spm (algebraMap T 𝒪) =
    spm (algebraMap (ResidueField 𝒪) (ResidueField 𝒪)) ≫ spm ((residue 𝒪).comp (algebraMap T 𝒪)) := by
  rw [_root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
  simp [spm]

variable (T 𝒪) in
theorem specMap_algebraMap_residueField_eq : 𝟙 _ ≫ spm (algebraMap T (ResidueField 𝒪)) =
    spm (algebraMap (ResidueField 𝒪) (ResidueField 𝒪)) ≫ spm ((residue 𝒪).comp (algebraMap T 𝒪)) := by
  have e : spm (algebraMap (ResidueField 𝒪) (ResidueField 𝒪)) = 𝟙 _ := by simp [spm]
  rw [Category.id_comp, e, Category.id_comp]
  rfl

def IsGenericFibrePoint (gA : XΩ.A ⟶ X.A) (a : X.P 𝒪) (x : XΩ.P Ω) : Prop := IsRestrictionOfPoint gA (spm 𝒪.subtype) a x
def IsSpecialFibrePoint (gv : Xv.A ⟶ X.A) (a : X.P 𝒪) (x : Xv.P (ResidueField 𝒪)) : Prop := IsRestrictionOfPoint gv (spm (residue 𝒪)) a x
def ResF (gv : Xv.A ⟶ X.A) (a : X.P (ResidueField 𝒪)) (x : Xv.P (ResidueField 𝒪)) : Prop := IsRestrictionOfPoint gv (𝟙 _) a x

theorem gen_inj {a b : X.P 𝒪} (h : spm 𝒪.subtype ≫ a.1 = spm 𝒪.subtype ≫ b.1) : a = b := by
  haveI : IsDominant (spm 𝒪.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical 𝒪.subtype).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective]; exact bot_le)⟩
  haveI : IsProper X.f := X.bundle.proper
  exact Subtype.ext (ext_of_isDominant_of_isSeparated X.f (a.2.trans b.2.symm) (spm 𝒪.subtype) h)

theorem eq_of_isGenericFibrePoint_left {a b : X.P 𝒪} {x : XΩ.P Ω} (ha : IsGenericFibrePoint gA a x) (hb : IsGenericFibrePoint gA b x) : a = b :=
  gen_inj (ha.trans hb.symm)

theorem exists_isGenericFibrePoint (hb : IsBC (𝒪.subtype.comp (algebraMap T 𝒪)) X XΩ gA) (x : XΩ.P Ω) : ∃ a : X.P 𝒪, IsGenericFibrePoint gA a x := by
  haveI : IsProper X.f := X.bundle.proper
  obtain ⟨y, ⟨h1, h2⟩, -⟩ := _root_.UnitaryShimuraModels.ReductionValuativeLifting.existsUnique_valuative_lift 𝒪 X.f (x.1 ≫ gA) (spm (algebraMap T 𝒪)) (by
    rw [Category.assoc, hb.pb.w, ← Category.assoc, x.2]
    exact (specMap_subtype_comp_algebraMap 𝒪 T).symm)
  exact ⟨⟨y, h1⟩, h2⟩

theorem exists_isSpecialFibrePoint (hv : IsBC ((residue 𝒪).comp (algebraMap T 𝒪)) X Xv gv) (a : X.P 𝒪) :
    ∃ x : Xv.P (ResidueField 𝒪), IsSpecialFibrePoint gv a x := IsRestrictionOfPoint.ex hv (specMap_residue_comp_algebraMap 𝒪 T) a

theorem isSpecialFibrePoint_unique (hv : IsBC ((residue 𝒪).comp (algebraMap T 𝒪)) X Xv gv) {a : X.P 𝒪}
    {x y : Xv.P (ResidueField 𝒪)} (h1 : IsSpecialFibrePoint gv a x) (h2 : IsSpecialFibrePoint gv a y) : x = y :=
  _root_.UnitaryShimuraModels.UnitaryAlgebraSetting.pt_ext hv ((show _ = _ from h1).symm.trans h2)

theorem isGenericFibrePoint_unique (hb : IsBC (𝒪.subtype.comp (algebraMap T 𝒪)) X XΩ gA) {a : X.P 𝒪} {x y : XΩ.P Ω}
    (h1 : IsGenericFibrePoint gA a x) (h2 : IsGenericFibrePoint gA a y) : x = y :=
  _root_.UnitaryShimuraModels.UnitaryAlgebraSetting.pt_ext hb ((show _ = _ from h1).symm.trans h2)

theorem isSpecialFibrePoint_of_eq {a b : X.P 𝒪} {x : Xv.P (ResidueField 𝒪)} (e : a = b) (h : IsSpecialFibrePoint gv b x) : IsSpecialFibrePoint gv a x := e ▸ h

def specialisationOfPoints (hb : IsBC (𝒪.subtype.comp (algebraMap T 𝒪)) X XΩ gA)
    (hv : IsBC ((residue 𝒪).comp (algebraMap T 𝒪)) X Xv gv) : XΩ.P Ω →+ Xv.P (ResidueField 𝒪) :=
  AddMonoidHom.mk' (fun x => (exists_isSpecialFibrePoint hv (exists_isGenericFibrePoint hb x).choose).choose) fun x y => by
    have h1 := (exists_isGenericFibrePoint hb x).choose_spec
    have h2 := (exists_isGenericFibrePoint hb y).choose_spec
    have h3 := (exists_isGenericFibrePoint hb (x + y)).choose_spec
    have h4 : IsGenericFibrePoint gA _ (x + y) := IsRestrictionOfPoint.add hb (specMap_subtype_comp_algebraMap 𝒪 T) h1 h2
    have h5 := eq_of_isGenericFibrePoint_left h3 h4
    have h6 := (exists_isSpecialFibrePoint hv (exists_isGenericFibrePoint hb (x + y)).choose).choose_spec
    have h7 := (exists_isSpecialFibrePoint hv (exists_isGenericFibrePoint hb x).choose).choose_spec
    have h8 := (exists_isSpecialFibrePoint hv (exists_isGenericFibrePoint hb y).choose).choose_spec
    have h9 : IsSpecialFibrePoint gv _ _ := IsRestrictionOfPoint.add hv (specMap_residue_comp_algebraMap 𝒪 T) h7 h8
    exact isSpecialFibrePoint_unique hv h6 (isSpecialFibrePoint_of_eq h5 h9)

theorem specialisationOfPoints_spec (hb : IsBC (𝒪.subtype.comp (algebraMap T 𝒪)) X XΩ gA)
    (hv : IsBC ((residue 𝒪).comp (algebraMap T 𝒪)) X Xv gv) (x : XΩ.P Ω) :
    ∃ a, IsGenericFibrePoint gA a x ∧ IsSpecialFibrePoint gv a (specialisationOfPoints hb hv x) :=
  ⟨_, (exists_isGenericFibrePoint hb x).choose_spec, (exists_isSpecialFibrePoint hv (exists_isGenericFibrePoint hb x).choose).choose_spec⟩

theorem isSpecialFibrePoint_of_map_eq {a : X.P 𝒪} {x : Xv.P (ResidueField 𝒪)} {a₀ : X.P (ResidueField 𝒪)} (hk : ResF gv a₀ x)
    (hm : P.map X (IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)) a = a₀) : IsSpecialFibrePoint gv a x := by
  have h1 : spm (residue 𝒪) ≫ a.1 = a₀.1 := congrArg Subtype.val hm
  have h2 : 𝟙 _ ≫ a₀.1 = x.1 ≫ gv := hk
  rw [Category.id_comp] at h2
  exact h1.trans h2

theorem map_eq_zero_of_isSpecialFibrePoint_zero (hv : IsBC ((residue 𝒪).comp (algebraMap T 𝒪)) X Xv gv) {a : X.P 𝒪} (hk : IsSpecialFibrePoint gv a 0) :
    P.map X (IsScalarTower.toAlgHom T 𝒪 (ResidueField 𝒪)) a = 0 := by
  have h0 : ResF gv (0 : X.P (ResidueField 𝒪)) (0 : Xv.P (ResidueField 𝒪)) := IsRestrictionOfPoint.zero hv (specMap_algebraMap_residueField_eq 𝒪 T)
  have h1 : spm (residue 𝒪) ≫ a.1 = _ := hk
  have h2 : 𝟙 _ ≫ (0 : X.P (ResidueField 𝒪)).1 = _ := h0
  rw [Category.id_comp] at h2
  exact Subtype.ext (h1.trans h2.symm)

theorem toResK (hv : IsBC ((residue 𝒪).comp (algebraMap T 𝒪)) X Xv gv) (x : Xv.P (ResidueField 𝒪)) :
    ∃ a, ResF gv a x := by
  have h : (x.1 ≫ gv) ≫ X.f = spm (algebraMap T (ResidueField 𝒪)) := by
    rw [Category.assoc, hv.pb.w, ← Category.assoc, x.2]
    simpa using (specMap_algebraMap_residueField_eq 𝒪 T).symm
  exact ⟨⟨x.1 ≫ gv, h⟩, Category.id_comp _⟩

theorem rk_inj {a b : X.P (ResidueField 𝒪)} {x : Xv.P (ResidueField 𝒪)} (ha : ResF gv a x) (hb : ResF gv b x) :
    a = b := by
  have h : 𝟙 _ ≫ a.1 = 𝟙 _ ≫ b.1 := Eq.trans ha hb.symm
  exact Subtype.ext (by simpa using h)

theorem tors_lift [IsNoetherianRing T] [IsLocalRing T] [IsAlgClosed Ω]
    (hv : IsBC ((residue 𝒪).comp (algebraMap T 𝒪)) X Xv gv) (x : Xv.P (ResidueField 𝒪)) (n : ℕ) (hn : 0 < n)
    (hx : n • x = 0) : ∃ a : X.P 𝒪, n • a = 0 ∧ IsSpecialFibrePoint gv a x := by
  have hi : IsIsog (n • Hom.id X) :=
    (isogOf_holds T _ X X (n • Hom.id X) (Hom.id X) n hn (Hom.comp_nsmul_id _ n |>.trans (by rfl))).1
  obtain ⟨d, ho⟩ := ord_ker _ hi
  obtain ⟨a₀, hk⟩ := toResK hv x
  have h1 : Hom.app (n • Hom.id X) _ a₀ = 0 := by
    rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom, _root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id]
    have h2 : ResF gv (n • a₀) (n • x) := IsRestrictionOfPoint.nsmul hv (specMap_algebraMap_residueField_eq 𝒪 T) hk n
    rw [hx] at h2
    exact rk_inj h2 (IsRestrictionOfPoint.zero hv (specMap_algebraMap_residueField_eq 𝒪 T))
  obtain ⟨a, h2, h3⟩ := lift_ord X 𝒪 _ d ho a₀ h1
  refine ⟨a, ?_, isSpecialFibrePoint_of_map_eq hk h3⟩
  have := h2
  rwa [_root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom, _root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id] at this
end
end IsogenyTorsionLift
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace ExtremeTypeIsogenySplitting
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog isogOf_holds lieEx_holds)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas IsogenyTorsionLift
section alg
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W)

theorem ideal_eq_top_of_pow_mem_of_unit {I : Ideal O} {w : W} {b : O} {n : ℕ} (h1 : (L.l : O) ^ n ∈ I) (h2 : (1 - L.e w) ^ n ∈ I)
    (h3 : b ∈ I) (hb : L.IsUnitAtPlace₂ w b) : I = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  have p1 : (L.l : O) ∈ m := hm.isPrime.mem_of_pow_mem _ (hIm h1)
  have p2 : 1 - L.e w ∈ m := hm.isPrime.mem_of_pow_mem _ (hIm h2)
  obtain ⟨c, b', e⟩ := L.split w b
  have hl : ¬ (L.l : ℤ) ∣ c := fun ⟨d, hd⟩ => hb (d * L.e w + b') (by rw [e, hd]; push_cast; ring)
  obtain ⟨u, v, huv⟩ := ((Nat.prime_iff_prime_int.1 L.prime).irreducible.coprime_iff_not_dvd).2 hl
  have p3 : (c : O) * L.e w ∈ m := by
    have : (c : O) * L.e w = b * L.e w - (L.l : O) * b' := by rw [e]; ring
    rw [this]
    exact m.sub_mem (m.mul_mem_right _ (hIm h3)) (m.mul_mem_right _ p1)
  have p4 : (c : O) ∈ m := by
    have : (c : O) = (c : O) * L.e w + (c : O) * (1 - L.e w) := by ring
    rw [this]
    exact m.add_mem p3 (m.mul_mem_left _ p2)
  have p5 : (1 : O) ∈ m := by
    have : (1 : O) = (u : O) * (L.l : O) + (v : O) * (c : O) := by
      have := congrArg (Int.cast : ℤ → O) huv
      push_cast at this
      exact this.symm
    rw [this]
    exact m.add_mem (m.mul_mem_left _ p1) (m.mul_mem_left _ p4)
  exact hm.ne_top ((Ideal.eq_top_iff_one _).2 p5)

theorem two_top {I : Ideal O} {w w' : W} {n : ℕ} (hw : w ≠ w') (h1 : (L.l : O) ^ n ∈ I)
    (h2 : (1 - L.e w) ^ n ∈ I) (h3 : (1 - L.e w') ^ n ∈ I) : I = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  have p1 : (L.l : O) ∈ m := hm.isPrime.mem_of_pow_mem _ (hIm h1)
  have p2 : 1 - L.e w ∈ m := hm.isPrime.mem_of_pow_mem _ (hIm h2)
  have p3 : 1 - L.e w' ∈ m := hm.isPrime.mem_of_pow_mem _ (hIm h3)
  obtain ⟨c, e⟩ := L.e_orth w w' hw
  have p5 : (1 : O) ∈ m := by
    have : (1 : O) = (1 - L.e w) + L.e w * (1 - L.e w') + (L.l : O) * c := by rw [← e]; ring
    rw [this]
    exact m.add_mem (m.add_mem p2 (m.mul_mem_left _ p3)) (m.mul_mem_right _ p1)
  exact hm.ne_top ((Ideal.eq_top_iff_one _).2 p5)

variable {R : Type} [CommRing R] {g : ℕ} {Y : AbS R g} (i : O →+* End Y) {S : SmallScheme₄} {t : S ⟶ Sp R}

theorem act_add (a b : O) (x : Y.Pt t) : orderActionOnPoints i (a + b) x = orderActionOnPoints i a x + orderActionOnPoints i b x := by
  show Hom.app (End.h (i (a + b))) t x = _
  rw [map_add]
  exact Hom.add_app _ _ _ _

theorem act_mul (a b : O) (x : Y.Pt t) : orderActionOnPoints i (a * b) x = orderActionOnPoints i a (orderActionOnPoints i b x) := by
  show Hom.app (End.h (i (a * b))) t x = _
  rw [map_mul]
  exact Hom.comp_app _ _ _ _

theorem act_nat (n : ℕ) (x : Y.Pt t) : orderActionOnPoints i (n : O) x = n • x := by
  show Hom.app (End.h (i (n : O))) t x = _
  rw [map_natCast, ← nsmul_one]
  exact (_root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom n (Hom.id Y) t x).trans (by rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id])

theorem act_zero (x : Y.Pt t) : orderActionOnPoints i 0 x = 0 := by
  have := act_nat i 0 x
  simpa using this

theorem act_z (b : O) : orderActionOnPoints i b (0 : Y.Pt t) = 0 := map_zero (Hom.app (End.h (i b)) t)

theorem power_mem_aux {a : O} {b c : ℕ} {I : Ideal O} (h : a ^ b ∈ I) (hc : b ≤ c) : a ^ c ∈ I := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [pow_add]
  exact I.mul_mem_right _ h

def annPt (x : Y.Pt t) : Ideal O where
  carrier := {b | orderActionOnPoints i b x = 0}
  add_mem' := fun {a b} ha hb => by
    show orderActionOnPoints i (a + b) x = 0
    rw [act_add, show orderActionOnPoints i a x = 0 from ha, show orderActionOnPoints i b x = 0 from hb, add_zero]
  zero_mem' := act_zero i x
  smul_mem' := fun c b hb => by
    show orderActionOnPoints i (c * b) x = 0
    rw [act_mul, show orderActionOnPoints i b x = 0 from hb, act_z]

theorem ann_act (b : O) (x : Y.Pt t) : annPt i x ≤ annPt i (orderActionOnPoints i b x) := fun c hc => by
  show orderActionOnPoints i c (orderActionOnPoints i b x) = 0
  rw [← act_mul, mul_comm, act_mul, show orderActionOnPoints i c x = 0 from hc, act_z]

theorem eq_zero_of_ann (x : Y.Pt t) (h : annPt i x = ⊤) : x = 0 := by
  have h1 : orderActionOnPoints i 1 x = 0 := by
    have : (1 : O) ∈ annPt i x := h ▸ Submodule.mem_top
    exact this
  have := act_nat i 1 x
  rw [Nat.cast_one, one_smul] at this
  rwa [this] at h1

variable {g : ℕ} {X : AbelianSchemeWithAction₂ O R g} {w w' : W}

theorem exists_pow_mem_annPt_of_closedPair {x : X.X.Pt t} (h : L.IsPrimaryPoint₂ X w x) :
    ∃ n, (L.l : O) ^ n ∈ annPt X.i x ∧ (1 - L.e w) ^ n ∈ annPt X.i x := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, ?_, h2⟩
  show orderActionOnPoints X.i _ x = 0
  rw [← Nat.cast_pow, act_nat, h1]

theorem closedPair_of_pow_mem_annPt {x : X.X.Pt t} {n : ℕ} (h1 : (L.l : O) ^ n ∈ annPt X.i x) (h2 : (1 - L.e w) ^ n ∈ annPt X.i x) :
    L.IsPrimaryPoint₂ X w x := by
  refine ⟨n, ?_, h2⟩
  have : orderActionOnPoints X.i _ x = 0 := h1
  rwa [← Nat.cast_pow, act_nat] at this

theorem closedPair_sub {x y : X.X.Pt t} (hx : L.IsPrimaryPoint₂ X w x) (hy : L.IsPrimaryPoint₂ X w y) : L.IsPrimaryPoint₂ X w (x - y) := by
  obtain ⟨n, h1, h2⟩ := exists_pow_mem_annPt_of_closedPair L hx
  obtain ⟨n', h3, h4⟩ := exists_pow_mem_annPt_of_closedPair L hy
  have key : annPt X.i x ⊓ annPt X.i y ≤ annPt X.i (x - y) := fun c hc => by
    show Hom.app _ _ (x - y) = 0
    rw [map_sub]
    have e1 : orderActionOnPoints X.i c x = 0 := hc.1
    have e2 : orderActionOnPoints X.i c y = 0 := hc.2
    exact sub_eq_zero.2 (e1.trans e2.symm)
  exact closedPair_of_pow_mem_annPt L (n := max n n') (key ⟨power_mem_aux h1 (le_max_left _ _), power_mem_aux h3 (le_max_right _ _)⟩)
    (key ⟨power_mem_aux h2 (le_max_left _ _), power_mem_aux h4 (le_max_right _ _)⟩)

theorem split_zero {d f : X.X.Pt t} {b : O} (hd : L.IsPrimaryPoint₂ X w d) (hf : L.IsPrimaryPoint₂ X w' f) (hw : w ≠ w')
    (hb : orderActionOnPoints X.i b (d - f) = 0) (hu : L.IsUnitAtPlace₂ w b) : d = 0 := by
  obtain ⟨n, h1, h2⟩ := exists_pow_mem_annPt_of_closedPair L hd
  obtain ⟨n', h3, h4⟩ := exists_pow_mem_annPt_of_closedPair L hf
  have e : orderActionOnPoints X.i b d = orderActionOnPoints X.i b f := by
    have : Hom.app _ _ (d - f) = 0 := hb
    rw [map_sub] at this
    exact sub_eq_zero.1 this
  have h5 : annPt X.i (orderActionOnPoints X.i b d) = ⊤ := two_top L (n := max n n') hw
    (ann_act X.i b d (power_mem_aux h1 (le_max_left _ _))) (ann_act X.i b d (power_mem_aux h2 (le_max_left _ _)))
    (e ▸ ann_act X.i b f (power_mem_aux h4 (le_max_right _ _)))
  have h6 : b ∈ annPt X.i d := eq_zero_of_ann X.i _ h5
  exact eq_zero_of_ann X.i d (ideal_eq_top_of_pow_mem_of_unit L h1 h2 h6 hu)
end alg
end ExtremeTypeIsogenySplitting
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace SpecializationMapInjectivity
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog isogOf_holds lieEx_holds)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas IsogenyTorsionLift ExtremeTypeIsogenySplitting
open _root_.MiddleDegreeVanishing.SG (Dat InfiniteLevelPoint₃ PointIntegralModel LocalDataAtPlace₂)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω}
  {s : 𝓞 k →+* Ω} {T : Type} [CommRing T] [Algebra T 𝒪] {t : ℕ} {p : InfiniteLevelPoint₃ D s}
  (M : PointIntegralModel (algebraMap T 𝒪) t p)

theorem lift_y (y : D.V) : ∃ a, IsGenericFibrePoint M.gA a (p.μ.η y) ∧ IsSpecialFibrePoint M.gv a (M.sp y) := by
  obtain ⟨z, h1, h2, h3⟩ := M.specialisation_spec y
  exact ⟨⟨z, h1⟩, h2, h3⟩

theorem isGenericFibrePoint_zero : IsGenericFibrePoint M.gA (0 : M.u.X.P 𝒪) (0 : p.X.P Ω) := IsRestrictionOfPoint.zero M.bc (specMap_subtype_comp_algebraMap 𝒪 T)
theorem isSpecialFibrePoint_zero : IsSpecialFibrePoint M.gv (0 : M.u.X.P 𝒪) (0 : M.v.X.P (ResidueField 𝒪)) := IsRestrictionOfPoint.zero M.bcv.1 (specMap_residue_comp_algebraMap 𝒪 T)

theorem specialisation_smul₂ (b : D.O) (y : D.V) : M.sp (b • y) = orderActionOnPoints M.v.i b (M.sp y) := by
  obtain ⟨a, h1, h2⟩ := lift_y M y
  obtain ⟨a', h3, h4⟩ := lift_y M (b • y)
  have h5 : IsGenericFibrePoint M.gA (orderActionOnPoints M.u.i b a) (p.μ.η (b • y)) := by
    rw [p.μ.lin]
    exact IsRestrictionOfPoint.hom (M.lin b) h1
  exact isSpecialFibrePoint_unique M.bcv.1 h4 (isSpecialFibrePoint_of_eq (eq_of_isGenericFibrePoint_left h3 h5) (IsRestrictionOfPoint.hom (M.bcv.2.1 b) h2))

theorem specialisation_eq_zero_of_mem_lattice₂ (y : D.V) (hy : y ∈ D.Λ) : M.sp y = 0 := by
  obtain ⟨a, h1, h2⟩ := lift_y M y
  rw [(p.μ.ker y).2 hy] at h1
  exact isSpecialFibrePoint_unique M.bcv.1 h2 (isSpecialFibrePoint_of_eq (eq_of_isGenericFibrePoint_left h1 (isGenericFibrePoint_zero M)) (isSpecialFibrePoint_zero M))

theorem exists_specialisation_eq_of_torsion₂ [IsNoetherianRing T] [IsLocalRing T] [IsAlgClosed Ω] (n : ℕ) (x : M.v.X.P (ResidueField 𝒪))
    (hn : 0 < n) (hx : n • x = 0) : ∃ y, n • y ∈ D.Λ ∧ M.sp y = x := by
  obtain ⟨a, h1, h2⟩ := tors_lift M.bcv.1 x n hn hx
  obtain ⟨x', hx'⟩ := IsRestrictionOfPoint.ex (t' := spm (algebraMap Ω Ω)) M.bc (specMap_subtype_comp_algebraMap 𝒪 T) a
  have h3 : IsGenericFibrePoint M.gA (n • a) (n • x') := IsRestrictionOfPoint.nsmul M.bc (specMap_subtype_comp_algebraMap 𝒪 T) hx' n
  rw [h1] at h3
  have h4 : n • x' = 0 := isGenericFibrePoint_unique M.bc h3 (isGenericFibrePoint_zero M)
  obtain ⟨y, hy⟩ := p.μ.surj x' n hn h4
  obtain ⟨a', h5, h6⟩ := lift_y M y
  have h7 : a' = a := eq_of_isGenericFibrePoint_left h5 (by rw [hy]; exact hx')
  exact ⟨y, (p.μ.ker _).1 (by rw [map_nsmul, hy, h4]), isSpecialFibrePoint_unique M.bcv.1 h6 (isSpecialFibrePoint_of_eq h7 h2)⟩

theorem lie_isD_nsmul_id {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} (d : X.Lie) (n : ℕ) :
    Lie.IsDifferentialOf d d (n • Hom.id X) ((n : R) • LinearMap.id) := by
  intro T' _ _ I h a v
  rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom, _root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id, ← map_nsmul]
  congr 1
  rw [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul, TensorProduct.tmul_smul]

theorem mem_lattice_of_specialisation_eq_zero₂ [IsNoetherianRing T] [IsLocalRing T] [IsLocalHom (algebraMap T 𝒪)] (n : ℕ) (y : D.V)
    (hn : (n : ResidueField 𝒪) ≠ 0) (h1 : n • y ∈ D.Λ) (h0 : M.sp y = 0) : y ∈ D.Λ := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hu : IsUnit (n : T) := by
    have h2 : IsUnit (n : 𝒪) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      simpa using hn
    refine isUnit_of_map_unit (algebraMap T 𝒪) _ ?_
    simpa using h2
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds T _ M.u.X
  have hi : IsIsog (n • Hom.id M.u.X) :=
    (isogOf_holds T _ _ _ (n • Hom.id M.u.X) (Hom.id M.u.X) n hpos (Hom.comp_nsmul_id _ n |>.trans (by rfl))).1
  have hb : Function.Bijective ((n : T) • LinearMap.id : d.V →ₗ[T] d.V) := by
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    exact MulAction.bijective u
  obtain ⟨a, h2, h3⟩ := lift_y M y
  have h4 : Hom.app (n • Hom.id M.u.X) _ a = 0 := by
    rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom, _root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id]
    have h5 : IsGenericFibrePoint M.gA (n • a) (n • p.μ.η y) := IsRestrictionOfPoint.nsmul M.bc (specMap_subtype_comp_algebraMap 𝒪 T) h2 n
    rw [← map_nsmul, (p.μ.ker _).2 h1] at h5
    exact eq_of_isGenericFibrePoint_left h5 (isGenericFibrePoint_zero M)
  rw [h0] at h3
  have h5 := map_eq_zero_of_isSpecialFibrePoint_zero M.bcv.1 h3
  have h6 : a = 0 := ker_inj d d _ hi _ (lie_isD_nsmul_id d n) hb _ a h4 h5
  rw [h6] at h2
  exact (p.μ.ker y).1 (isGenericFibrePoint_unique M.bc h2 (isGenericFibrePoint_zero M))

variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem isPrimarySpecialisationMap_comp (L : SplitPlaceIdempotents₂ D.O D.I) {w w' : D.I} (hw : w ≠ w') (ιa ιb : VLf u →+ D.V) (Vo : Submodule ℚ D.V)
    (hd : ∀ y, ∃ a b, ∃ z ∈ Vo, y = ιa a + ιb b + z)
    (hm : ∀ a b, ∀ z ∈ Vo, ιa a + ιb b + z ∈ D.Λ ↔ IsIntegralVector₄ a ∧ IsIntegralVector₄ b ∧ z ∈ D.Λ)
    (pa : ∀ a, ∃ n : ℕ, L.l ^ n • ιa a ∈ D.Λ ∧ (1 - L.e w) ^ n • ιa a ∈ D.Λ)
    (pb : ∀ a, ∃ n : ℕ, L.l ^ n • ιb a ∈ D.Λ ∧ (1 - L.e w') ^ n • ιb a ∈ D.Λ)
    (off : ∀ z ∈ Vo, ∃ b : D.O, L.IsUnitAtPlace₂ w b ∧ b • z ∈ D.Λ) [IsNoetherianRing T] [IsLocalRing T] [IsAlgClosed Ω] :
    IsPrimarySpecialisationMap L w M.v.ob (M.sp.comp ιa) := by
  have hz : ∀ (ι : VLf u →+ D.V) (w₀ : D.I), (∀ a, ∃ n : ℕ, L.l ^ n • ι a ∈ D.Λ ∧ (1 - L.e w₀) ^ n • ι a ∈ D.Λ) →
      ∀ a, L.IsPrimaryPoint₂ M.v.ob w₀ (M.sp (ι a)) := fun ι w₀ h a => by
    obtain ⟨n, h1, h2⟩ := h a
    refine ⟨n, ?_, ?_⟩
    · rw [← map_nsmul]; exact specialisation_eq_zero_of_mem_lattice₂ M _ h1
    · rw [← specialisation_smul₂]; exact specialisation_eq_zero_of_mem_lattice₂ M _ h2
  have hi : ∀ y : VLf u, IsIntegralVector₄ y → ιa y ∈ D.Λ := fun y hy => by
    have h0 : IsIntegralVector₄ (0 : VLf u) := fun i => by simp
    have := (hm y 0 0 Vo.zero_mem).2 ⟨hy, h0, D.Λ.zero_mem⟩
    simpa using this
  refine ⟨fun y hy => specialisation_eq_zero_of_mem_lattice₂ M _ (hi y hy), hz ιa w pa, fun n x hx hn => ?_⟩
  obtain ⟨y₀, h1, h2⟩ := exists_specialisation_eq_of_torsion₂ M (L.l ^ n) x (pow_pos L.prime.pos n) hn
  obtain ⟨a, b, z, hzV, rfl⟩ := hd y₀
  have h3 : ιa (L.l ^ n • a) + ιb (L.l ^ n • b) + L.l ^ n • z ∈ D.Λ := by
    rw [map_nsmul, map_nsmul, ← smul_add, ← smul_add]
    exact h1
  have h4 := (hm _ _ _ (nsmul_mem hzV _)).1 h3
  refine ⟨a, h4.1, ?_⟩
  obtain ⟨c, hc, hcz⟩ := off z hzV
  have h6 := split_zero (X := M.v.ob) (d := x - M.sp (ιa a)) (f := M.sp (ιb b)) (b := c) L (closedPair_sub L hx (hz ιa w pa a))
    (hz ιb w' pb b) hw (by
      have e : x - M.sp (ιa a) - M.sp (ιb b) = M.sp z := by
        rw [← h2, map_add, map_add]; abel
      rw [e, ← specialisation_smul₂]
      exact specialisation_eq_zero_of_mem_lattice₂ M _ hcz) hc
  exact (sub_eq_zero.1 h6).symm
end SpecializationMapInjectivity
namespace SG
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas IsogenyTorsionLift SpecializationMapInjectivity

theorem specializationMapSurjective_holds₂ : SpecializationMapOntoTorsion := by
  intro k _ _ D Ω _ _ _ s 𝒪 T _ _ _ ρ _ t p
  letI : Algebra T 𝒪 := ρ.toAlgebra
  haveI : IsLocalHom (algebraMap T 𝒪) := ‹IsLocalHom ρ›
  refine ⟨fun x gA v gv hb hv => ?_, fun M => ?_⟩
  · have hb' : _root_.UnitaryShimuraModels.AbS.IsBC (𝒪.subtype.comp (algebraMap T 𝒪)) x.X p.X gA := hb
    have hv' : _root_.UnitaryShimuraModels.AbS.IsBC ((residue 𝒪).comp (algebraMap T 𝒪)) x.X v.X gv := hv.1
    refine ⟨(specialisationOfPoints hb' hv').comp p.μ.η, fun y => ?_, fun sp' h => ?_⟩
    · obtain ⟨a, h1, h2⟩ := specialisationOfPoints_spec hb' hv' (p.μ.η y)
      exact ⟨a.1, a.2, h1, h2⟩
    · refine AddMonoidHom.ext fun y => ?_
      obtain ⟨z, z1, z2, z3⟩ := h y
      obtain ⟨a, h1, h2⟩ := specialisationOfPoints_spec hb' hv' (p.μ.η y)
      have h3 : IsGenericFibrePoint gA (⟨z, z1⟩ : x.X.P 𝒪) (p.μ.η y) := z2
      have h4 : IsSpecialFibrePoint gv (⟨z, z1⟩ : x.X.P 𝒪) (sp' y) := z3
      exact isSpecialFibrePoint_unique hv' h4 (isSpecialFibrePoint_of_eq (eq_of_isGenericFibrePoint_left h3 h1) h2)
  · refine ⟨specialisation_smul₂ M, specialisation_eq_zero_of_mem_lattice₂ M, fun n x hn hx => exists_specialisation_eq_of_torsion₂ M n x hn hx, fun n y hn h1 h0 => mem_lattice_of_specialisation_eq_zero₂ M n y hn h1 h0,
      fun L j E _ _ u lw => ⟨?_, ?_⟩⟩
    · exact isPrimarySpecialisationMap_comp M L (L.c_ne j).symm lw.ι₁ lw.ι₂ lw.Vo lw.dec lw.mem lw.pr₁ lw.pr₂
        fun z hz => (lw.off z hz).imp fun b hb => ⟨hb.1, hb.2.2⟩
    · refine isPrimarySpecialisationMap_comp M L (L.c_ne j) lw.ι₂ lw.ι₁ lw.Vo (fun y => ?_) (fun a b z hz => ?_) lw.pr₂ lw.pr₁
        fun z hz => (lw.off z hz).imp fun b hb => ⟨hb.2.1, hb.2.2⟩
      · obtain ⟨a, b, z, hz, e⟩ := lw.dec y
        exact ⟨b, a, z, hz, by rw [e, add_comm (lw.ι₁ a)]⟩
      · rw [add_comm (lw.ι₂ a), lw.mem b a z hz]
        tauto
end SG
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing GoodReductionJacobian
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace AbelianSchemeIsogenyKernel
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog isogOf_holds)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas
variable {T : Type} [CommRing T] {g g' : ℕ}

theorem proper_hom {X : AbS T g} {Y : AbS T g'} (φ : Hom X Y) : IsProper (Hom.m φ) := by
  have := X.bundle.proper
  have := Y.bundle.proper
  have : IsProper (Hom.m φ ≫ Y.f) := by rw [Hom.over]; infer_instance
  exact IsProper.of_comp (Hom.m φ) Y.f

theorem locallyQuasiFinite_of_ker_torsion [IsNoetherianRing T] [IsLocalRing T] {X Y : AbS T g} (φ : Hom X Y) (N : ℕ) (hN : 0 < N)
    (hk : ∀ (T' : Type) [CommRing T'] [Algebra T T'] (x : X.P T'), Hom.app φ _ x = 0 → N • x = 0) :
    LocallyQuasiFinite (Hom.m φ) := by
  have := X.bundle.smooth
  have hi : IsIsog (N • Hom.id X) :=
    (isogOf_holds T _ X X (N • Hom.id X) (Hom.id X) N hN (Hom.comp_nsmul_id _ N |>.trans (by rfl))).1
  obtain ⟨d, 𝒯, _, _, x₀, hfin, hfree, -, hrep⟩ := ord_ker _ hi
  refine X.L.locallyQuasiFinite_of_finite_setOf_schemeHomOverComp_eq_one Y.L φ.1 (fun t x y => φ.2 t x y)
    fun Ω _ _ t => ?_
  obtain ⟨a, rfl⟩ := _root_.UnitaryShimuraModels.Hf.exists_ringHom_spm_eq t
  letI : Algebra T Ω := a.toAlgebra
  refine (Set.finite_range fun h : 𝒯 →ₐ[T] Ω => P.map X h x₀).subset fun x hx => ?_
  have h0 : Hom.app φ (spm (algebraMap T Ω)) x = 0 := Subtype.ext (congrArg Subtype.val hx)
  have h1 := hk Ω x h0
  obtain ⟨h, e⟩ := ((hrep Ω x).1).1 (by
    show Hom.app (N • Hom.id X) _ x = 0
    rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom, _root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id]
    exact h1)
  exact ⟨h, e⟩

theorem isog_ker [IsNoetherianRing T] [IsLocalRing T] {X Y : AbS T g} (φ : Hom X Y) (N : ℕ) (hN : 0 < N)
    (hk : ∀ (T' : Type) [CommRing T'] [Algebra T T'] (x : X.P T'), Hom.app φ _ x = 0 → N • x = 0) : IsIsog φ := by
  haveI := locallyQuasiFinite_of_ker_torsion φ N hN hk
  haveI := proper_hom φ
  haveI : IsFinite (Hom.m φ) := IsFinite.of_isProper_of_locallyQuasiFinite _
  obtain ⟨h1, h2⟩ := _root_.UnitaryShimuraModels.UnitaryAlgebraSetting.isogenyFiniteHomSurjectiveFlat_holds T g X Y φ inferInstance
  exact ⟨inferInstance, h2, h1⟩

section
variable {Ω : Type} [CommRing Ω] [Algebra T Ω] {X : AbS T g} {X' : AbS Ω g} {Z : AbS T g'} {Z' : AbS Ω g'}
  {gX : X'.A ⟶ X.A} {gZ : Z'.A ⟶ Z.A}

theorem specMap_algebraMap_tower (A : Type) [CommRing A] [Algebra T A] [Algebra Ω A] [IsScalarTower T Ω A] :
    𝟙 _ ≫ spm (algebraMap T A) = spm (algebraMap Ω A) ≫ spm (algebraMap T Ω) := by
  rw [Category.id_comp, ← _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, ← IsScalarTower.algebraMap_eq T Ω A]

theorem include_inj (𝒯 : Type) [CommRing 𝒯] [Algebra T 𝒯] [Module.Free T 𝒯]
    (hσ : Function.Injective (algebraMap T Ω)) :
    Function.Injective (Algebra.TensorProduct.includeRight : 𝒯 →ₐ[T] Ω ⊗[T] 𝒯) := by
  have h1 : Function.Injective (LinearMap.rTensor 𝒯 (Algebra.linearMap T Ω)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hσ
  intro a b e
  apply (TensorProduct.lid T 𝒯).symm.injective
  apply h1
  simpa using e

theorem ker_le (hX : IsBC (algebraMap T Ω) X X' gX) (hZ : IsBC (algebraMap T Ω) Z Z' gZ)
    {S : ∀ (B : Type) [CommRing B] [Algebra T B], X.P B → Prop} {n : ℕ} (ho : Ord X S n) {h : Hom X Z}
    {h' : Hom X' Z'} (eh : Hom.m h' ≫ gZ = gX ≫ Hom.m h) (hσ : Function.Injective (algebraMap T Ω))
    (H : ∀ (A : Type) [CommRing A] [Algebra T A] [Algebra Ω A] [IsScalarTower T Ω A] (x : X.P A) (x' : X'.P A),
      IsRestrictionOfPoint gX (𝟙 _) x x' → S A x → Hom.app h' _ x' = 0)
    (B : Type) [CommRing B] [Algebra T B] (x : X.P B) (hx : S B x) : Hom.app h _ x = 0 := by
  obtain ⟨𝒯, _, _, x₀, hfin, hfree, -, hrep⟩ := ho
  obtain ⟨f, rfl⟩ := ((hrep B x).1).1 hx
  suffices e : Hom.app h _ x₀ = 0 from (Hom.app_res h _ _ x₀).trans (by rw [e, map_zero])
  let j : 𝒯 →ₐ[T] Ω ⊗[T] 𝒯 := Algebra.TensorProduct.includeRight
  have hxA : S (Ω ⊗[T] 𝒯) (P.map X j x₀) := ((hrep _ _).1).2 ⟨j, rfl⟩
  obtain ⟨x', hx'⟩ := IsRestrictionOfPoint.ex (t' := spm (algebraMap Ω (Ω ⊗[T] 𝒯))) hX (specMap_algebraMap_tower _) (P.map X j x₀)
  have h1 := H _ _ x' hx' hxA
  have h2 : IsRestrictionOfPoint gZ (𝟙 _) (Hom.app h _ (P.map X j x₀)) (Hom.app h' _ x') := IsRestrictionOfPoint.hom eh hx'
  rw [h1] at h2
  have h3 : IsRestrictionOfPoint gZ (𝟙 _) (0 : Z.P (Ω ⊗[T] 𝒯)) (0 : Z'.P (Ω ⊗[T] 𝒯)) := IsRestrictionOfPoint.zero hZ (specMap_algebraMap_tower _)
  have h4 : Hom.app h _ (P.map X j x₀) = 0 := Subtype.ext (by
    have e1 := h2.trans h3.symm
    simpa using e1)
  have h5 : P.map Z j (Hom.app h _ x₀) = 0 := (Hom.app_res h _ _ x₀).symm.trans h4
  exact _root_.UnitaryShimuraModels.IntegralPointsContraction.map_inj j (include_inj 𝒯 hσ) (h5.trans (map_zero _).symm)
end
end AbelianSchemeIsogenyKernel
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing GoodReductionJacobian
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace IsogenyAtPlaceDescent
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog IsOrderLinearHom HasQuasiInverse factor_holds)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas _root_.UnitaryShimuraModels.Cl AbelianSchemeIsogenyKernel
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {T : Type} [CommRing T] {Ω : Type} [Field Ω] [Algebra T Ω] {g : ℕ}

theorem isLinearWithQuasiInverse_mul₂ {R : Type} [CommRing R] (X : AbelianSchemeWithAction₂ O R g) (r : ℕ) : IsLinearWithQuasiInverse (X := X) (Y := X) (L.mul X r) :=
  ⟨fun b => by rw [Hom.comp_nsmul_id, Hom.nsmul_id_comp],
    Hom.id X.X, L.l ^ r, pow_pos L.prime.pos r, by rw [Hom.comp_nsmul_id]⟩

section
variable {X : AbelianSchemeWithAction₂ O T g} {X' : AbelianSchemeWithAction₂ O Ω g} {a : X'.X.A ⟶ X.X.A}

theorem eq_zero_of_rl_of_eq_zero (hX : IsBC (algebraMap T Ω) X.X X'.X a) (A : Type) [CommRing A] [Algebra T A] [Algebra Ω A]
    [IsScalarTower T Ω A] {x : X.X.P A} {x' : X'.X.P A} (h : IsRestrictionOfPoint a (𝟙 _) x x') (h0 : x = 0) : x' = 0 := by
  subst h0
  exact IsRestrictionOfPoint.uniq hX h (IsRestrictionOfPoint.zero hX (specMap_algebraMap_tower A))

theorem closedPair_baseChange_of_rl (hX : IsActionBaseChange₂ (algebraMap T Ω) X X' a) {w : W} (A : Type) [CommRing A] [Algebra T A] [Algebra Ω A]
    [IsScalarTower T Ω A] {x : X.X.P A} {x' : X'.X.P A} (h : IsRestrictionOfPoint a (𝟙 _) x x') (hp : L.IsPrimaryPoint₂ X w x) : L.IsPrimaryPoint₂ X' w x' := by
  obtain ⟨n, h1, h2⟩ := hp
  exact ⟨n, eq_zero_of_rl_of_eq_zero hX.bc A (IsRestrictionOfPoint.nsmul hX.bc (specMap_algebraMap_tower A) h _) h1, eq_zero_of_rl_of_eq_zero hX.bc A (IsRestrictionOfPoint.hom (hX.lin _) h) h2⟩
end

variable {X Y₁ Y₂ : AbelianSchemeWithAction₂ O T g} {X' Y₁' Y₂' : AbelianSchemeWithAction₂ O Ω g} {a : X'.X.A ⟶ X.X.A} {b₁ : Y₁'.X.A ⟶ Y₁.X.A}
  {b₂ : Y₂'.X.A ⟶ Y₂.X.A}

theorem divides_of_baseChange [IsNoetherianRing T] [IsLocalRing T] (K : LocalIsogenyCalculus₂) (hX : IsActionBaseChange₂ (algebraMap T Ω) X X' a)
    (h₁ : IsActionBaseChange₂ (algebraMap T Ω) Y₁ Y₁' b₁) (h₂ : IsActionBaseChange₂ (algebraMap T Ω) Y₂ Y₂' b₂)
    (hσ : Function.Injective (algebraMap T Ω)) {w : W} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    {f₁' : Hom X'.X Y₁'.X} {f₂' : Hom X'.X Y₂'.X} (e₁ : Hom.m f₁' ≫ b₁ = a ≫ Hom.m f₁)
    (e₂ : Hom.m f₂' ≫ b₂ = a ≫ Hom.m f₂) (q₁ : IsLinearWithQuasiInverse f₁) (l₂ : IsOrderLinearHom X.i Y₂.i f₂) (hd : L.DividesAtPlace₂ w f₁' f₂') :
    L.DividesAtPlace₂ w f₁ f₂ := by
  have hB := (K.bc O W L g T Ω (algebraMap T Ω)).2 X Y₁ Y₂ X' Y₁' Y₂' a b₁ b₂ hX h₁ h₂
  have hB₂ := (K.bc O W L g T Ω (algebraMap T Ω)).2 X Y₂ Y₁ X' Y₂' Y₁' a b₂ b₁ hX h₂ h₁
  have q₁' : IsLinearWithQuasiInverse f₁' := (hB.2.2 f₁ f₁' e₁).2.1 q₁
  have l₂' : IsOrderLinearHom X'.i Y₂'.i f₂' := (hB₂.2.2 f₂ f₂' e₂).1 l₂
  have c1 := (K.dv O W L g T).2.2.2.2.2 w X Y₁ Y₂ f₁ f₂ q₁ l₂
  have c2 := (K.dv O W L g Ω).2.2.2.2.2 w X' Y₁' Y₂' f₁' f₂' q₁' l₂'
  obtain ⟨d, hg⟩ := (K.dg O W L g T w X Y₁ X f₁ q₁).1
  refine c1.1.2 fun B _ _ x hx => ⟨?_, hx.2⟩
  refine ker_le hX.bc h₂.bc hg e₂ hσ (fun A _ _ _ _ x x' hr hS => ?_) B x hx
  have h3 : Hom.app f₁' _ x' = 0 := eq_zero_of_rl_of_eq_zero (X := ⟨Y₁.X, Y₁.i⟩) (X' := ⟨Y₁'.X, Y₁'.i⟩) h₁.bc A (IsRestrictionOfPoint.hom e₁ hr) hS.1
  exact ((c2.1.1 hd) A x' ⟨h3, closedPair_baseChange_of_rl L hX A hr hS.2⟩).1

variable {X Y : AbelianSchemeWithAction₂ O T g} {X' Y' : AbelianSchemeWithAction₂ O Ω g} {a : X'.X.A ⟶ X.X.A} {b : Y'.X.A ⟶ Y.X.A}

theorem isogenyAt_of_baseChange_of_multiplier₂ [IsNoetherianRing T] [IsLocalRing T] (K : LocalIsogenyCalculus₂) (hX : IsActionBaseChange₂ (algebraMap T Ω) X X' a)
    (hY : IsActionBaseChange₂ (algebraMap T Ω) Y Y' b) (hσ : Function.Injective (algebraMap T Ω)) {w : W} {r t : ℕ} (ht : 0 < t)
    {c : Pic X.X.A} {d : Pic Y.X.A} {c' : Pic X'.X.A} {d' : Pic Y'.X.A} (hP : IsPol X c t) {f : Hom X.X Y.X}
    {f' : Hom X'.X Y'.X} (e : Hom.m f' ≫ b = a ≫ Hom.m f) (hf : L.AtW w r c' d' f')
    (hM : Mult c d f (L.l ^ (2 * r))) : L.AtW w r c d f := by
  have hl : IsOrderLinearHom X.i Y.i f := fun β => _root_.UnitaryShimuraModels.IntegralPointsContraction.desc_eq hX.bc (Or.inr hσ) (by
    simp only [Hom.comp_m]
    rw [← reassoc_of% (hX.lin β), ← e, ← reassoc_of% e, ← hY.lin, reassoc_of% _root_.UnitaryShimuraModels.Lvc.isOrderLinearHom_iff.1 hf.lin β])
  have hpos : 0 < L.l ^ (2 * r) := pow_pos L.prime.pos _
  have hk : ∀ (T' : Type) [CommRing T'] [Algebra T T'] (x : X.X.P T'), Hom.app f _ x = 0 →
      (t * L.l ^ (2 * r)) • x = 0 := fun T' _ _ x hx => by
    rw [mul_smul]
    refine hP.ker T' _ fun T'' ψ y => ?_
    rw [map_nsmul, bil_nsmul_left, ← hM, Hom.app_res, hx, map_zero, bil_zero_left]
  have hi : IsIsog f := isog_ker f _ (Nat.mul_pos ht hpos) hk
  obtain ⟨d₀, ho⟩ := ord_ker f hi
  obtain ⟨f'', hq⟩ := hf.qi
  have hqi : ∃ f₀ : Hom Y.X X.X, Hom.comp f₀ f = L.mul X (2 * r) := by
    obtain ⟨χ, hχ, -⟩ := factor_holds T g g g X.X Y.X X.X f (L.mul X (2 * r)) hi fun B _ _ x hx =>
      ker_le hX.bc hX.bc ho (_root_.UnitaryShimuraModels.IntegralPointsContraction.baseChange_nsmul_id_comm hX.bc _) hσ (fun A _ _ _ _ x x' hr hS => by
        have h3 : Hom.app f' _ x' = 0 := eq_zero_of_rl_of_eq_zero (X := Y) (X' := Y') hY.bc A (IsRestrictionOfPoint.hom e hr) hS
        have h4 := Hom.comp_app f'' f' _ x'
        rw [hq, h3, map_zero] at h4
        exact h4) B x hx
    exact ⟨χ, hχ⟩
  have hQ : IsLinearWithQuasiInverse f := ⟨hl, by obtain ⟨f₀, h0⟩ := hqi; exact ⟨f₀, _, hpos, h0⟩⟩
  refine ⟨hl, hqi, hM, fun u h1 h2 => ⟨?_, ?_⟩⟩
  · exact divides_of_baseChange L K hX hY hX hσ e (_root_.UnitaryShimuraModels.IntegralPointsContraction.baseChange_nsmul_id_comm hX.bc _) hQ (isLinearWithQuasiInverse_mul₂ L X r).1 (hf.off u h1 h2).1
  · exact divides_of_baseChange L K hX hX hY hσ (_root_.UnitaryShimuraModels.IntegralPointsContraction.baseChange_nsmul_id_comm hX.bc _) e (isLinearWithQuasiInverse_mul₂ L X r) hl (hf.off u h1 h2).2

theorem isogenyAt_congr_of_sub_mem_loc {R : Type} [CommRing R] {X Y : AbelianSchemeWithAction₂ O R g} {w : W} {r : ℕ} {c c₂ : Pic X.X.A} {d d₂ : Pic Y.X.A}
    {f : Hom X.X Y.X} (h : L.AtW w r c d f) (hc : c - c₂ ∈ Loc X.X.f) (hd : d - d₂ ∈ Loc Y.X.f) :
    L.AtW w r c₂ d₂ f := by
  refine ⟨h.lin, h.qi, fun S s x y => ?_, h.off⟩
  have h1 := bil_of_mem_loc hc x y
  have h2 := bil_of_mem_loc hd (Hom.app f s x) (Hom.app f s y)
  rw [bil_sub, sub_eq_zero] at h1 h2
  rw [← h2, ← h1]
  exact h.mult S s x y
end IsogenyAtPlaceDescent
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField GoodReductionJacobian
open scoped TensorProduct Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace MultiplierDescentReduction
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.IntegralPointsContraction IsogenyTorsionLift SpecializationMapInjectivity AbelianSchemeIsogenyKernel IsogenyAtPlaceDescent
open _root_.MiddleDegreeVanishing.SG (Dat InfiniteLevelPoint₃ PointIntegralModel LocalDataAtPlace₂)
section
variable {T Ω : Type} [CommRing T] [CommRing Ω] {σ : T →+* Ω} {g : ℕ} {X Y : AbS T g} {X' Y' : AbS Ω g}
  {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A}

theorem mumford_pullback_eq_of_multiplier₂ {φ' : Hom X' Y'} {c₀ : Pic X'.A} {d₀ : Pic Y'.A} {m : ℕ} (hM : Mult c₀ d₀ φ' m) :
    mum (pbc (Hom.m φ') d₀) = mum (m • c₀) := by
  rw [mum, mum, bil_picPullback_eq_bil_app, hM, bil_nsmul]

theorem mult_desc (hX : IsBC σ X X' a) (hY : IsBC σ Y Y' b) {φ : Hom X Y} {φ' : Hom X' Y'}
    (e : Hom.m φ' ≫ b = a ≫ Hom.m φ) {c : Pic X.A} {d : Pic Y.A} {c₀ : Pic X'.A} {d₀ : Pic Y'.A} {t m : ℕ}
    (hc : pbc a c - t • c₀ ∈ Loc X'.f) (hd : pbc b d - t • d₀ ∈ Loc Y'.f) (hσ : Function.Injective σ)
    (hM : Mult c₀ d₀ φ' m) : Mult c d φ m := by
  have h1 := mumford_pullback_eq_of_multiplier₂ hM
  have h2 : mum (pbc a (pbc (Hom.m φ) d)) = mum (pbc a (m • c)) := by
    have h3 := mum_pbc_nsmul_pbc_hom hY.pb.w e hd 1
    have h4 := mum_pbc_nsmul hc m
    rw [one_smul, one_smul] at h3
    rw [h3, h4, map_nsmul, mumford_nsmul, h1, ← mumford_nsmul, smul_comm]
  have h3 := mum_eq_of_mum_pbc_eq_of_injective hX hσ h2
  intro S s x y
  rw [← bil_picPullback_eq_bil_app, ← picPullback_pair_mum_eq_bil, h3, picPullback_pair_mum_eq_bil, bil_nsmul]
end
theorem isLinearWithQuasiInverse_of_isogenyAt {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W) {R : Type} [CommRing R]
    {g : ℕ} {X Y : AbelianSchemeWithAction₂ O R g} {w : W} {r : ℕ} {c : Pic X.X.A} {d : Pic Y.X.A} {f : Hom X.X Y.X}
    (h : L.AtW w r c d f) : IsLinearWithQuasiInverse f :=
  ⟨h.lin, by obtain ⟨f₀, h0⟩ := h.qi; exact ⟨f₀, L.l ^ (2 * r), pow_pos L.prime.pos _, h0⟩⟩

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) {T Ω κ : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Field Ω] [Algebra T Ω] [Field κ]
  {τ : T →+* κ} {g : ℕ} {X Y : AbelianSchemeWithAction₂ O T g} {X' Y' : AbelianSchemeWithAction₂ O Ω g} {Xv Yv : AbelianSchemeWithAction₂ O κ g} {a : X'.X.A ⟶ X.X.A}
  {b : Y'.X.A ⟶ Y.X.A} {av : Xv.X.A ⟶ X.X.A} {bv : Yv.X.A ⟶ Y.X.A} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
  {fv : Hom Xv.X Yv.X}

theorem divides_mul_specialFibre (K : LocalIsogenyCalculus₂) (hX : IsActionBaseChange₂ (algebraMap T Ω) X X' a) (hY : IsActionBaseChange₂ (algebraMap T Ω) Y Y' b)
    (hXv : IsActionBaseChange₂ τ X Xv av) (hYv : IsActionBaseChange₂ τ Y Yv bv) (hσ : Function.Injective (algebraMap T Ω))
    (e1 : Hom.m f' ≫ b = a ≫ Hom.m f) (e2 : Hom.m fv ≫ bv = av ≫ Hom.m f) (hQ : IsLinearWithQuasiInverse f) {w : W} {r : ℕ}
    (h : L.DividesAtPlace₂ w f' (L.mul X' r)) : L.DividesAtPlace₂ w fv (L.mul Xv r) :=
  ((((K.bc O W L g T κ τ).2 X Y X Xv Yv Xv av bv av hXv hYv hXv).2.2 f fv e2).2.2.2.2.2 w (L.mul X r) (L.mul Xv r)
    (baseChange_nsmul_id_comm hXv.bc _)).1 (divides_of_baseChange L K hX hY hX hσ e1 (baseChange_nsmul_id_comm hX.bc _) hQ (isLinearWithQuasiInverse_mul₂ L _ r).1 h)

theorem degree_specialFibre (K : LocalIsogenyCalculus₂) (hX : IsActionBaseChange₂ (algebraMap T Ω) X X' a) (hY : IsActionBaseChange₂ (algebraMap T Ω) Y Y' b)
    (hXv : IsActionBaseChange₂ τ X Xv av) (hYv : IsActionBaseChange₂ τ Y Yv bv) (e1 : Hom.m f' ≫ b = a ≫ Hom.m f)
    (e2 : Hom.m fv ≫ bv = av ≫ Hom.m f) (hQ : IsLinearWithQuasiInverse f) (hQ' : IsLinearWithQuasiInverse f') {w : W} {d : ℕ} (h : L.HasDegreeAtPlace w f' d) :
    L.HasDegreeAtPlace w fv d := by
  obtain ⟨d₀, hd⟩ := (K.dg O W L g T w X Y X f hQ).1
  have h1 := (((K.bc O W L g T Ω (algebraMap T Ω)).2 X Y X X' Y' X' a b a hX hY hX).2.2 f f' e1).2.2.2.1 w d₀
    inferInstance hd
  have h2 := (K.dg O W L g Ω w X' Y' X' f' hQ').2.1 d₀ d h1 h
  rw [h2] at hd
  exact (((K.bc O W L g T κ τ).2 X Y X Xv Yv Xv av bv av hXv hYv hXv).2.2 f fv e2).2.2.2.1 w d inferInstance hd

theorem isogenyAt_specialFibre (K : LocalIsogenyCalculus₂) (hX : IsActionBaseChange₂ τ X Xv av) (hY : IsActionBaseChange₂ τ Y Yv bv) (e : Hom.m fv ≫ bv = av ≫ Hom.m f) {w : W}
    {r : ℕ} {c : Pic X.X.A} {d : Pic Y.X.A} {c' : Pic Xv.X.A} {d' : Pic Yv.X.A} (h : L.AtW w r c d f)
    (hc : pbc av c - c' ∈ Loc Xv.X.f) (hd : pbc bv d - d' ∈ Loc Yv.X.f) : L.AtW w r c' d' fv :=
  isogenyAt_congr_of_sub_mem_loc L ((((K.bc O W L g T κ τ).2 X Y X Xv Yv Xv av bv av hX hY hX).2.2 f fv e).2.2.2.2.1 w r _ _ h) hc hd
end

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω}
  {s : 𝓞 k →+* Ω} {T : Type} [CommRing T] {t : ℕ} {p p' : InfiniteLevelPoint₃ D s}

theorem loc_gen {ρ : T →+* 𝒪} (M : PointIntegralModel ρ t p) : pbc M.gA (cl M.u.L M.u.inv) - t • cl p.L p.inv ∈ Loc p.X.f := by
  rw [← cl_tensorPower p.inv _ (invertible_tensorPower p.inv _)]
  exact (lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ M.u.inv _).1 M.pol

theorem loc_red {ρ : T →+* 𝒪} (M : PointIntegralModel ρ t p) : pbc M.gv (cl M.u.L M.u.inv) - cl M.v.L M.v.inv ∈ Loc M.v.X.f :=
  (lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ M.u.inv M.v.inv).1 M.bcv.2.2

theorem hom_app_specialisation [Algebra T 𝒪] (M : PointIntegralModel (algebraMap T 𝒪) t p) (M' : PointIntegralModel (algebraMap T 𝒪) t p') {φ : Hom p.X p'.X}
    {φT : Hom M.u.X M'.u.X} {φv : Hom M.v.X M'.v.X} (e1 : Hom.m φ ≫ M'.gA = M.gA ≫ Hom.m φT)
    (e2 : Hom.m φv ≫ M'.gv = M.gv ≫ Hom.m φT) {y y' : D.V} (h : Hom.app φ _ (p.μ.η y) = p'.μ.η y') :
    Hom.app φv _ (M.sp y) = M'.sp y' := by
  obtain ⟨a, h1, h2⟩ := lift_y M y
  obtain ⟨a', h3, h4⟩ := lift_y M' y'
  have h5 : IsGenericFibrePoint M'.gA (Hom.app φT _ a) (Hom.app φ _ (p.μ.η y)) := IsRestrictionOfPoint.hom e1 h1
  rw [h] at h5
  have h6 : IsSpecialFibrePoint M'.gv (Hom.app φT _ a) (Hom.app φv _ (M.sp y)) := IsRestrictionOfPoint.hom e2 h2
  exact isSpecialFibrePoint_unique M'.bcv.1 h6 (isSpecialFibrePoint_of_eq (eq_of_isGenericFibrePoint_left h5 h3) h4)
end
end MultiplierDescentReduction
namespace SG
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.IntegralPointsContraction AbelianSchemeIsogenyKernel IsogenyAtPlaceDescent MultiplierDescentReduction

theorem isogT_of_localIsogenyCalculus (K : LocalIsogenyCalculus₂) (po : PolOf) (io : IsogenyOfLocalElementCharZero) : IsogenyReductionSameRing := by
  intro k _ _ D L j E _ _ u lw Ω _ _ _ s 𝒪 T _ _ _ ρ _ t p p' M M' δ r φ φT φv hinj hl ht hrel hbnd hφ e1 e2
  letI a1 : Algebra T Ω := (𝒪.subtype.comp ρ).toAlgebra
  have hσ : Function.Injective (algebraMap T Ω) := Subtype.val_injective.comp hinj
  have hX : IsActionBaseChange₂ (algebraMap T Ω) M.u.ob p.toPObj.ob M.gA := ⟨M.bc, M.lin⟩
  have hY : IsActionBaseChange₂ (algebraMap T Ω) M'.u.ob p'.toPObj.ob M'.gA := ⟨M'.bc, M'.lin⟩
  have hXv : IsActionBaseChange₂ ((residue 𝒪).comp ρ) M.u.ob M.v.ob M.gv := ⟨M.bcv.1, M.bcv.2.1⟩
  have hYv : IsActionBaseChange₂ ((residue 𝒪).comp ρ) M'.u.ob M'.v.ob M'.gv := ⟨M'.bcv.1, M'.bcv.2.1⟩
  have hR := (io k D L j E u lw Ω s p p' δ r hrel hbnd).2 φ hφ
  have hM : Mult M.u.cl M'.u.cl φT (L.l ^ (2 * r)) :=
    mult_desc M.bc M'.bc e1 (loc_gen M) (loc_gen M') hσ hR.atPlace₃.mult
  have hA := isogenyAt_of_baseChange_of_multiplier₂ L K hX hY hσ ht ((po k D t T).1 M.u) e1 hR.atPlace₃ hM
  have hQ : IsLinearWithQuasiInverse (X := M.u.ob) (Y := M'.u.ob) φT := isLinearWithQuasiInverse_of_isogenyAt L hA
  have hQ' : IsLinearWithQuasiInverse (X := p.toPObj.ob) (Y := p'.toPObj.ob) φ := isLinearWithQuasiInverse_of_isogenyAt L hR.atPlace₃
  have hsp : ∀ y, Hom.app φv _ (M.sp (lw.inc δ • y)) = M'.sp (L.l ^ r • y) := fun y => by
    letI a2 : Algebra T 𝒪 := ρ.toAlgebra
    exact hom_app_specialisation (𝒪 := 𝒪) M M' e1 e2 (hφ y)
  refine ⟨hsp, hA, ⟨isogenyAt_specialFibre L K hXv hYv e2 hA (loc_red M) (loc_red M'), fun y => ?_, fun y => ?_,
    fun h => divides_mul_specialFibre L K hX hY hXv hYv hσ e1 e2 hQ (hR.dv h), fun h => divides_mul_specialFibre L K hX hY hXv hYv hσ e1 e2 hQ (hR.divisorCondition h),
    fun a h => ⟨degree_specialFibre L K hX hY hXv hYv e1 e2 hQ hQ' (hR.dg a h).1, degree_specialFibre L K hX hY hXv hYv e1 e2 hQ hQ' (hR.dg a h).2⟩⟩⟩
  · show Hom.app φv _ (M.sp (lw.ι₁ (δ.val.mulVec y))) = L.l ^ r • M'.sp (lw.ι₁ y)
    rw [← lw.inc₁, hsp, map_nsmul]
  · show Hom.app φv _ (M.sp (lw.ι₂ ((δ⁻¹.val)ᵀ.mulVec y))) = L.l ^ r • M'.sp (lw.ι₂ y)
    rw [← lw.inc₂, hsp, map_nsmul]
end SG
end MiddleDegreeVanishing
end
end
