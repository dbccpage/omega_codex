import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.Algebra
import Gln.ArtinConjecture.AllFields.PadicFamilies.Soluble.Obstruction.AuxiliaryPrimes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.UltrapowerPolydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CompleteLocalBaseSubring
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing

theorem isCompleteNoetherianLocal_zmod (p : ℕ) [Fact p.Prime] : IsCNL (ZMod p) := by
  have e : maximalIdeal (ZMod p) = ⊥ := isField_iff_maximalIdeal_eq.1 (Field.toIsField _)
  exact { isAdicComplete := e ▸ IsAdicComplete.bot _ }

theorem map_pow_le {R₀ B : Type} [CommRing R₀] [IsLocalRing R₀] [CommRing B] [IsLocalRing B] (φ : R₀ →+* B) [IsLocalHom φ]
    (a : ℕ) {x : R₀} (hx : x ∈ maximalIdeal R₀ ^ a) : φ x ∈ maximalIdeal B ^ a := by
  have le : (maximalIdeal R₀).map φ ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.2 fun y hy => map_nonunit φ y hy
  have := Ideal.mem_map_of_mem φ hx
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono le a this

theorem mem_range_of_approx {R₀ B : Type} [CommRing R₀] [IsCNL R₀] [Finite (ResidueField R₀)] [CommRing B] [IsLocalRing B]
    [IsHausdorff (maximalIdeal B) B] (φ : R₀ →+* B) [IsLocalHom φ] {c : B}
    (h : ∀ k : ℕ, ∃ r, c - φ r ∈ maximalIdeal B ^ k) : c ∈ φ.range := by
  choose r hr using h
  obtain ⟨b, hb⟩ := ArtinAllFields.SL.SolubleObstruction.exists_ultrafilter_limit₂ (hyperfilter ℕ) r
  refine ⟨b, (sub_eq_zero.1 (eq_zero_of_mem_pow (maximalIdeal B) fun a => ?_)).symm⟩
  have ev : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), a ≤ k :=
    Filter.Eventually.filter_mono hyperfilter_le_cofinite (Filter.eventually_cofinite.2 (by simpa [not_le] using Set.finite_lt_nat a))
  obtain ⟨k, hk, ak⟩ := ((hb a).and ev).exists
  have e : c - φ b = (c - φ (r k)) + φ (r k - b) := by rw [map_sub]; ring
  rw [e]
  exact add_mem (Ideal.pow_le_pow_right ak (hr k)) (map_pow_le φ a hk)

theorem exists_sub {p : ℕ} [Fact p.Prime] {B : Type} [CommRing B] [IsCNL B] [CharP B p] {σ : Type} [Finite σ]
    (b : σ → B) (hb : ∀ i, b i ∈ maximalIdeal B) :
    ∃ (R₀ : Type) (_ : CommRing R₀) (_ : IsCNL R₀) (_ : Algebra ℤ_[p] R₀) (_ : Finite (ResidueField R₀)) (φ : R₀ →+* B),
      Function.Injective φ ∧ IsLocalHom φ ∧ (∀ i, b i ∈ φ.range) ∧
      ∀ c, (∀ k : ℕ, ∃ r, c - φ r ∈ maximalIdeal B ^ k) → c ∈ φ.range := by
  let _ : Algebra (ZMod p) B := ZMod.algebra B p
  have := isCompleteNoetherianLocal_zmod p
  have m0 : maximalIdeal (ZMod p) = ⊥ := isField_iff_maximalIdeal_eq.1 (Field.toIsField _)
  have : IsLocalHom (algebraMap (ZMod p) B) := ⟨fun a u => by
    by_cases h : a = 0
    · subst h; rw [map_zero] at u; exact absurd u not_isUnit_zero
    · exact IsUnit.mk0 a h⟩
  obtain ⟨f, hf⟩ := AnalyticLocalRing.ex (O := ZMod p) b hb
  have : IsCNL (Ser (ZMod p) σ) := by
    obtain ⟨e, -⟩ := Ser.exists_equiv (O := ZMod p) (σ := σ)
    exact isCNL_of_surjective_of_nontrivial e.symm.toRingHom e.symm.surjective
  have fm : ∀ r ∈ maximalIdeal (Ser (ZMod p) σ), f r ∈ maximalIdeal B := by
    intro r hr
    have c0 : Ser.const (ZMod p) r = 0 := by
      have := Ser.mem_max_iff.1 hr
      rwa [m0, Ideal.mem_bot] at this
    have h1 := Ser.sub_const_mem r
    rw [c0, map_zero, sub_zero] at h1
    have le : Ideal.span (Set.range (Ser.X (ZMod p) (σ := σ))) ≤ (maximalIdeal B).comap f :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by
        show f (Ser.X (ZMod p) i) ∈ maximalIdeal B
        rw [hf i]; exact hb i)
    exact le h1
  let g : Ser (ZMod p) σ →+* B := f
  have gm : ∀ r ∈ maximalIdeal (Ser (ZMod p) σ), g r ∈ maximalIdeal B := fm
  have : IsLocalHom g := ⟨fun r u => by
    by_contra h
    exact gm r h u⟩
  have : Nontrivial (Ser (ZMod p) σ ⧸ RingHom.ker g) := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top g)
  have cR : IsCNL (Ser (ZMod p) σ ⧸ RingHom.ker g) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let φ : Ser (ZMod p) σ ⧸ RingHom.ker g →+* B := RingHom.kerLift g
  have φl : IsLocalHom φ := ⟨fun x u => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [show φ (Ideal.Quotient.mk _ r) = g r from RingHom.kerLift_mk g r] at u
    exact (isUnit_of_map_unit g r u).map _⟩
  have fin : Finite (ResidueField (Ser (ZMod p) σ ⧸ RingHom.ker g)) := by
    refine Finite.of_surjective ((residue _).comp (algebraMap (ZMod p) (Ser (ZMod p) σ ⧸ RingHom.ker g))) fun x => ?_
    obtain ⟨y, rfl⟩ := residue_surjective x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ser.const (ZMod p) r, ?_⟩
    have hr : algebraMap (ZMod p) (Ser (ZMod p) σ) (Ser.const (ZMod p) r) - r ∈ maximalIdeal (Ser (ZMod p) σ) := by
      rw [Ser.mem_max_iff, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      exact zero_mem _
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk (RingHom.ker g)) Ideal.Quotient.mk_surjective
    have := map_nonunit (Ideal.Quotient.mk (RingHom.ker g)) _ hr
    rw [map_sub, Ideal.Quotient.mk_algebraMap] at this
    exact Ideal.Quotient.eq.2 this
  refine ⟨_, _, cR, ((algebraMap (ZMod p) _).comp PadicInt.toZMod).toAlgebra, fin, φ, RingHom.kerLift_injective g, φl, fun i => ⟨Ideal.Quotient.mk _ (Ser.X (ZMod p) i), ?_⟩,
    fun c h => @mem_range_of_approx _ _ _ cR fin _ _ _ φ φl c h⟩
  show g (Ser.X (ZMod p) i) = b i
  exact hf i


section Lgs
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R']

def dg (i : Fin (n + 1)) : MatrixVectorAlgebra n R →ₐ[R] R where
  toFun a := a.y i i
  map_one' := by simp
  map_mul' a b := by simp [triangularAlgebraMul_zero_apply_diag]
  map_zero' := rfl
  map_add' a b := rfl
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

theorem isNilpotent_of_diag_eq_zero (a : MatrixVectorAlgebra n R) (h : ∀ i, a.y i i = 0) : IsNilpotent a := by
  obtain ⟨k, hk⟩ := ArtinAllFields.EisensteinLadder.Lo.isNilpotent_ot_of_diag (t := (0 : Fin n → R)) (fun _ => IsNilpotent.zero) (y := a.y)
    (fun i => by rw [h i]; exact IsNilpotent.zero)
  have hy : (a ^ k).y = 0 := by
    have : MatrixVectorAlgebra.toTriangularAlgebra (a ^ k) = 0 := by rw [map_pow, MatrixVectorAlgebra.toOt_eq_of, hk]
    rw [MatrixVectorAlgebra.toOt_eq_of] at this
    exact (Ot.of 0).map_eq_zero_iff.1 this
  refine ⟨k * 2, ?_⟩
  rw [pow_mul, sq]
  ext1
  · ext i l; simp [hy, orderMul_apply]
  · simp [hy]

theorem map_mul_ringHom_coeff (f : R →+* R') (a b : MatrixVectorAlgebra n R) : (a * b).map f = a.map f * b.map f := by
  ext1
  · ext i l; simp [orderMul_apply, cst_zero, map_sum, apply_ite f]
  · simp

theorem map_one_ringHom_coeff (f : R →+* R') : (1 : MatrixVectorAlgebra n R).map f = 1 := by
  ext1
  · ext i l; simp [Matrix.one_apply, apply_ite f]
  · simp

theorem eq_of_map_eq_of_injective_coeff {f : R →+* R'} (hf : Function.Injective f) {a b : MatrixVectorAlgebra n R} (h : a.map f = b.map f) : a = b := by
  ext1
  · ext i l; exact hf (by simpa using congrArg (fun c : MatrixVectorAlgebra n R' => c.y i l) h)
  · rename_i j; exact hf (by simpa using congrArg (fun c : MatrixVectorAlgebra n R' => c.u j) h)

theorem mul_mem_smul_top (I : Ideal R) (a : MatrixVectorAlgebra n R) {x : MatrixVectorAlgebra n R} (hx : x ∈ I • (⊤ : Submodule R (MatrixVectorAlgebra n R))) :
    a * x ∈ I • (⊤ : Submodule R (MatrixVectorAlgebra n R)) := by
  refine Submodule.smul_induction_on hx (fun r hr y _ => ?_) (fun y z hy hz => ?_)
  · rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr trivial
  · rw [mul_add]; exact add_mem hy hz
end Lgs

section Cont
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

theorem exists_open {R₀ : Type} [CommRing R₀] [IsLocalRing R₀] (X : F.G →* MatrixVectorAlgebra n R₀) (hX : IsCont R₀ X) (k : ℕ) :
    ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : F.G, (u : 𝔾 p) ∈ U →
      X (g * u) - X g ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) := by
  obtain ⟨N, -, -, hN⟩ := hX
  have h1 := hN k 1
  rw [ringJacobson_eq_maximalIdeal, nhds_subtype, Filter.eventually_comap] at h1
  obtain ⟨V, hV, Vo, V1⟩ := mem_nhds_iff.1 h1
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one Vo (by simpa using V1)
  refine ⟨H, fun g u hu => ?_⟩
  have hu' : X u - X 1 ∈ (maximalIdeal R₀ ^ k) • N := hV (hH hu) u rfl
  rw [map_one] at hu'
  rw [map_mul, show X g * X u - X g = X g * (X u - 1) by rw [mul_sub, mul_one]]
  exact mul_mem_smul_top _ _ (Submodule.smul_mono le_rfl le_top hu')

theorem isCont_of_diag_sub_one_mem {S : F.Lev} {R₀ : Type} [CommRing R₀] [IsCNL R₀] (hp : (p : R₀) ∈ maximalIdeal R₀) (X : F.G →* MatrixVectorAlgebra n R₀)
    (hX : ∀ g : F.G, ↑g ∈ EisensteinLadder.pKer S → X g = 1) (hd : ∀ g i, (X g).y i i - 1 ∈ maximalIdeal R₀) : IsCont R₀ X :=
  EisensteinLadder.isCont_of_fg (S := S) hp X hX (IsNoetherian.noetherian _) (fun i : Fin (n + 1) => dg i) (fun b hb => isNilpotent_of_diag_eq_zero b hb)
    (fun i g => ⟨_, hd g i, by show (X g).y i i = _; simp⟩)

theorem mem_of_cont {G : Type} [TopologicalSpace G] {B : Type} [CommRing B] [IsLocalRing B] (Rg : Subring B)
    (hR : ∀ c, (∀ k : ℕ, ∃ r ∈ Rg, c - r ∈ maximalIdeal B ^ k) → c ∈ Rg)
    (f : G → B) (hf : IsCont B f) {s : Set G} (hs : ∀ g ∈ s, f g ∈ Rg) {g : G} (hg : g ∈ closure s) : f g ∈ Rg := by
  obtain ⟨N, -, -, hN⟩ := hf
  refine hR _ fun k => ?_
  obtain ⟨g', d, m⟩ := ((hN k g).and_frequently (mem_closure_iff_frequently.1 hg)).exists
  refine ⟨f g', hs g' m, ?_⟩
  rw [ringJacobson_eq_maximalIdeal] at d
  have : f g' - f g ∈ maximalIdeal B ^ k := by
    have := Submodule.smul_mono (le_refl (maximalIdeal B ^ k)) (le_top : N ≤ ⊤) d
    rwa [smul_eq_mul, Ideal.mul_top] at this
  rw [← neg_sub]; exact neg_mem this
end Cont

section Det
variable {m : ℕ}

theorem exists_det {R₀ B ι : Type} [CommRing R₀] [CommRing B] [IsDomain B] (φ : R₀ →+* B)
    (v : ι → Mat m R₀) (u : B) (hu : u ≠ 0)
    (hs : ∀ Y : Mat m B, u • Y ∈ Submodule.span B (Set.range fun i => (v i).map φ)) :
    ∃ l₀ : R₀, φ l₀ ≠ 0 ∧ ∀ Y : Mat m R₀, l₀ • Y ∈ Submodule.span R₀ (Set.range v) := by
  classical
  let j : B →+* FractionRing B := algebraMap B (FractionRing B)
  have jinj : Function.Injective j := IsFractionRing.injective B (FractionRing B)
  let w : ι → (Fin (m + 1) × Fin (m + 1)) → FractionRing B := fun i c => j (φ (v i c.1 c.2))
  let L : Mat m B →ₗ[B] ((Fin (m + 1) × Fin (m + 1)) → FractionRing B) :=
    { toFun := fun Y c => j (Y c.1 c.2)
      map_add' := fun Y Z => by ext c; simp
      map_smul' := fun r Y => by ext c; simp [Algebra.smul_def, j] }
  have hsingle : ∀ c : Fin (m + 1) × Fin (m + 1), Pi.single c 1 ∈ Submodule.span (FractionRing B) (Set.range w) := by
    intro c
    have h1 := hs (Matrix.single c.1 c.2 1)
    have h2 : L (u • Matrix.single c.1 c.2 1) ∈ (Submodule.span (FractionRing B) (Set.range w)).restrictScalars B := by
      have := Submodule.mem_map_of_mem (f := L) h1
      rw [Submodule.map_span] at this
      refine Submodule.span_le.2 ?_ this
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨i, by ext c; simp [L, w]⟩
    have h3 : L (u • Matrix.single c.1 c.2 1) = j u • Pi.single c 1 := by
      ext c'
      rcases c with ⟨a, b⟩; rcases c' with ⟨a', b'⟩
      by_cases e : a = a' ∧ b = b'
      · obtain ⟨rfl, rfl⟩ := e; simp [L]
      · have : (a, b) ≠ (a', b') := fun h => e (Prod.ext_iff.1 h)
        simp [L, Matrix.single_apply, this.symm]
        rw [if_neg e, map_zero]
    rw [h3] at h2
    have hju : j u ≠ 0 := fun h => hu (jinj (by simpa using h))
    simpa [smul_smul, hju] using Submodule.smul_mem _ (j u)⁻¹ h2
  have top : Submodule.span (FractionRing B) (Set.range w) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (FractionRing B) (Fin (m + 1) × Fin (m + 1))).span_eq, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    rw [Pi.basisFun_apply]; exact hsingle c
  obtain ⟨t, ht, hspan, hli⟩ := exists_linearIndependent (FractionRing B) (Set.range w)
  rw [top] at hspan
  let bt := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan])
  let e := (Pi.basisFun (FractionRing B) (Fin (m + 1) × Fin (m + 1))).indexEquiv bt
  have : ∀ c, ∃ i, w i = (e c : (Fin (m + 1) × Fin (m + 1)) → FractionRing B) := fun c => ht (e c).2
  choose g hg using this
  let M : Matrix (Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) R₀ := fun a c => v (g a) c.1 c.2
  have hrow : (j.comp φ).mapMatrix M = fun a => (e a : (Fin (m + 1) × Fin (m + 1)) → FractionRing B) := by
    ext a c; rw [← hg a]; rfl
  have unit : IsUnit ((j.comp φ).mapMatrix M) := by
    refine Matrix.linearIndependent_rows_iff_isUnit.1 ?_
    rw [hrow]
    exact hli.comp e e.injective
  refine ⟨M.det, fun h0 => ?_, fun Y => ?_⟩
  · have := (Matrix.isUnit_iff_isUnit_det _).1 unit
    rw [← RingHom.map_det, RingHom.comp_apply, h0, map_zero] at this
    exact not_isUnit_zero this
  · let y : (Fin (m + 1) × Fin (m + 1)) → R₀ := fun c => Y c.1 c.2
    let co := Matrix.vecMul y M.adjugate
    have key : Matrix.vecMul co M = M.det • y := by
      rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
    have hY : M.det • Y = ∑ a, co a • v (g a) := by
      ext r c
      have := congrFun key (r, c)
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, M, y] at this
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
      rw [← this]
    rw [hY]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
end Det

section Sol
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R : Type} [CommRing R]

def solutionToMatrixAlgebra (P : RankInduction₂.Sol F n R) (g : F.G) : MatrixVectorAlgebra n R := MatrixVectorAlgebra.mk (P.x g).y fun j => (P.x g).e j * tail j (P.x g⁻¹).y

theorem isCont_lgOf_y {P : RankInduction₂.Sol F n R} (h : RankInduction₂.IsHom P.t P.x) (i l : Fin (n + 1)) : IsCont R fun g => (solutionToMatrixAlgebra P g).y i l :=
  ((h.cont (.y i l)).add (IsCont.const ((1 : Mat n R) i l))).congr fun g => by simp [solutionToMatrixAlgebra, ElementCoordinate.val]

theorem isCont_lgOf_u {P : RankInduction₂.Sol F n R} (h : RankInduction₂.IsHom P.t P.x) (j : Fin n) : IsCont R fun g => (solutionToMatrixAlgebra P g).u j :=
  ((h.cont (.e j)).mul (IsCont.prod (Finset.univ.filter fun i : Fin (n + 1) => j.1 + 1 < i.1)
    fun i _ => (isCont_lgOf_y h i i).comp continuous_inv)).congr fun g => by simp [solutionToMatrixAlgebra, ElementCoordinate.val, tail]

section
variable {P : RankInduction₂.Sol F n R} (h : RankInduction₂.IsHom P.t P.x) (t : P.t = 0)
include h t
theorem tail_inv_mul_tail (j : Fin n) (g : F.G) : tail j (P.x g⁻¹).y * tail j (P.x g).y = 1 := by
  rw [← tail_mul, ← groupMul_y_eq_algebraMul, ← t, ← h.mul]; simp [h.one]
theorem toEl_lgOf_eq (g : F.G) : toEl (solutionToMatrixAlgebra P g) = P.x g := by ext <;> simp [solutionToMatrixAlgebra, mul_assoc, tail_inv_mul_tail h t]
theorem lgOf_map_mul (g g' : F.G) : solutionToMatrixAlgebra P (g * g') = solutionToMatrixAlgebra P g * solutionToMatrixAlgebra P g' := .symm <|
  eq_of_toEl_eq_of_isUnit_tail (fun j => .of_mul_eq_one_right _ (tail_inv_mul_tail h t j _)) (by simp only [toEl_mul_eq_gmul, toEl_lgOf_eq h t, h.mul, t])
theorem lgOf_map_one : solutionToMatrixAlgebra P 1 = 1 := by
  refine (eq_of_toEl_eq_of_isUnit_tail (fun j => by simp [tail]) ?_)
  rw [toEl_lgOf_eq h t, toEl_one_eq_one, h.one]
end
end Sol

end ArtinAllFieldsProofs.CompleteLocalBaseSubring
