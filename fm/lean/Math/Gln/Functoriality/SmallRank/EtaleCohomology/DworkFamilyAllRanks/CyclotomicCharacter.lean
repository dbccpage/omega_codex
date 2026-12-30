import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SpecialisationWithLattices
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FrobeniusTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.PoincareDuality
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.Specialisation
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice CohomologyLatticePullback SymmetrisedLatticeStabiliser MatrixContinuityTrace
section cyc
variable (l : ℕ) [Fact l.Prime]
def zO : ℤ_[l] →+* Ol l where
  toFun x := ⟨algebraMap ℚ_[l] (Ql l) (x : ℚ_[l]), (mem_integers_iff_norm_le_one₁₆ l _).2 (by
    rw [show ‖algebraMap ℚ_[l] (Ql l) (x : ℚ_[l])‖ = ‖(x : ℚ_[l])‖ from PadicAlgCl.norm_extends l _]
    exact x.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
theorem coe_padicIntToIntegers₃ (x : ℤ_[l]) : ((zO l x : Ol l) : Ql l) = algebraMap ℚ_[l] (Ql l) (x : ℚ_[l]) := rfl

theorem res_z (c : ℤ_[l]) : IsLocalRing.residue (Ol l) (zO l c) =
    (((PadicInt.toZModPow 1 c : ZMod (l ^ 1)).val : ℕ) : kl l) := by
  have hn : NeZero (l ^ 1) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have h : c - (((PadicInt.toZModPow 1 c : ZMod (l ^ 1)).val : ℕ) : ℤ_[l]) ∈ RingHom.ker (PadicInt.toZModPow (p := l) 1) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨y, hy⟩ := h
  have e : c = (((PadicInt.toZModPow 1 c : ZMod (l ^ 1)).val : ℕ) : ℤ_[l]) + (l : ℤ_[l]) ^ 1 * y := by
    rw [← hy]; ring
  have hl : (l : kl l) = 0 := by
    have := res_l l
    rwa [map_natCast] at this
  conv_lhs => rw [e]
  rw [map_add, map_add, map_natCast, map_natCast, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, hl]
  simp

theorem cast_mod (x : ℕ) : (x : kl l) = ((x % l : ℕ) : kl l) := by
  have hl : (l : kl l) = 0 := by
    have := res_l l
    rwa [map_natCast] at this
  conv_lhs => rw [← Nat.div_add_mod x l]
  rw [Nat.cast_add, Nat.cast_mul, hl, zero_mul, zero_add]

theorem prim_ex (m : ℕ) [NeZero m] : ∃ ζ : Qb, IsPrimitiveRoot ζ m :=
  HasEnoughRootsOfUnity.exists_primitiveRoot Qb m

def cy (σ : G) : (kl l)ˣ :=
  Units.map ((IsLocalRing.residue (Ol l)).comp (zO l)).toMonoidHom (cyclotomicCharacter Qb l σ.toRingEquiv)

theorem residualCyclotomic_mul (σ σ' : G) : cy l (σ * σ') = cy l σ * cy l σ' := by
  have : (σ * σ').toRingEquiv = σ.toRingEquiv * σ'.toRingEquiv := rfl
  simp only [cy, this, map_mul]

theorem residualCyclotomic_val {σ : G} {b : ZMod l} (h : DworkFamily.ActsOnRootsOfUnityByPow l σ b) : ((cy l σ : (kl l)ˣ) : kl l) = ((b.val : ℕ) : kl l) := by
  have hn : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := prim_ex l
  have e1 : ζ ^ l = 1 := hζ.pow_eq_one
  have e2 := cyclotomicCharacter.spec l σ.toRingEquiv ζ (n := 1) (by rwa [pow_one])
  have e3 := h ζ e1
  change ((IsLocalRing.residue (Ol l)) (zO l _) : kl l) = _
  rw [res_z]
  have e4 : σ.toRingEquiv ζ = σ ζ := rfl
  rw [e4, e3] at e2
  have hn1 : NeZero (l ^ 1) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have e5 : b.val = (PadicInt.toZModPow 1 ((cyclotomicCharacter Qb l σ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ZMod (l ^ 1)).val :=
    hζ.pow_inj (ZMod.val_lt b) (by simpa using ZMod.val_lt (PadicInt.toZModPow 1 ((cyclotomicCharacter Qb l σ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ZMod (l ^ 1))) e2
  rw [← e5]
end cyc

theorem root_K {m : ℕ} (hm : 0 < m) {y : DworkFamily.Kb} (hy : y ^ m = 1) : ∃ ζ : Qb, ζ ^ m = 1 ∧ DworkFamily.kc ζ = y := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := prim_ex m
  have h2 : IsPrimitiveRoot (kcH ζ) m := hζ.map_of_injective constantHom_injective
  obtain ⟨i, -, rfl⟩ := h2.eq_pow_of_pow_eq_one hy
  exact ⟨ζ ^ i, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], by rw [← constantHom_apply, map_pow]⟩

variable {M : ℕ} (hM : 1 ≤ M)

structure GenericAutomorphismData₂ (g : DworkFamily.GK) (σ : G) (a : ZMod (M + 1)) (z : Qb) : Prop where
  ov : DworkFamily.Over g σ
  om : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ a
  zz : z ^ (M + 1) = 1
  gt : g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt

theorem GenericAutomorphismData₂.d {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : GenericAutomorphismData₂ (M := M) g σ a z) :
    MonodromyElementData (M := M) 2 a.val g σ a z :=
  ⟨h.ov, ⟨1, by norm_num, by simp⟩, h.om, h.zz, h.gt⟩
theorem MonodromyElementData.e {n u : ℕ} {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : MonodromyElementData (M := M) n u g σ a z) :
    GenericAutomorphismData₂ (M := M) g σ a z := ⟨h.ov, h.om, h.zz, h.gt⟩

theorem GenericAutomorphismData₂.mul {g g' : DworkFamily.GK} {σ σ' : G} {a a' : ZMod (M + 1)} {z z' : Qb} (h : GenericAutomorphismData₂ (M := M) g σ a z)
    (h' : GenericAutomorphismData₂ (M := M) g' σ' a' z') : GenericAutomorphismData₂ (M := M) (g * g') (σ * σ') (a * a') (z * σ z') := by
  refine ⟨fun x => ?_, fun ζ hζ => ?_, ?_, ?_⟩
  · change g (g' _) = _
    rw [h'.ov, h.ov]; rfl
  · change σ (σ' ζ) = _
    rw [h'.om ζ hζ, map_pow, h.om ζ hζ, ← pow_mul]
    refine pow_congr hζ ?_
    simp
  · rw [mul_pow, h.zz, one_mul, ← map_pow, h'.zz, map_one]
  · change g (g' DworkFamily.tt) = _
    rw [h'.gt, map_mul, h.gt, h.ov z', ← constantHom_apply, ← constantHom_apply, ← constantHom_apply, map_mul]
    ring

theorem GenericAutomorphismData₂.inv {g : DworkFamily.GK} {σ : G} {a a' : ZMod (M + 1)} {z : Qb} (h : GenericAutomorphismData₂ (M := M) g σ a z) (ha : a * a' = 1) :
    GenericAutomorphismData₂ (M := M) g⁻¹ σ⁻¹ a' (σ⁻¹ z⁻¹) := by
  have hov : DworkFamily.Over g⁻¹ σ⁻¹ := fun x => by
    apply g.injective
    change g (g.symm _) = _
    rw [RingEquiv.apply_symm_apply, h.ov]
    congr 1
    exact ((σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply x).symm
  refine ⟨hov, fun ζ hζ => ?_, ?_, ?_⟩
  · apply σ.injective
    change σ (σ⁻¹ ζ) = σ _
    have s1 : σ (σ⁻¹ ζ) = ζ := (σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply ζ
    rw [s1, map_pow, h.om ζ hζ, ← pow_mul]
    have e : ζ = ζ ^ 1 := (pow_one ζ).symm
    conv_lhs => rw [e]
    refine pow_congr hζ ?_
    simpa using ha.symm
  · rw [← map_pow, inv_pow, h.zz, inv_one, map_one]
  · apply g.injective
    change g (g.symm _) = g (DworkFamily.kc _ * DworkFamily.tt)
    rw [RingEquiv.apply_symm_apply, map_mul, h.gt]
    have s2 : g (DworkFamily.kc (σ⁻¹ z⁻¹)) = DworkFamily.kc z⁻¹ := by
      rw [h.ov]
      congr 1
      exact (σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply _
    rw [s2, ← mul_assoc, ← constantHom_apply, ← constantHom_apply, ← map_mul, inv_mul_cancel₀ (z_ne h.zz), map_one, one_mul]

theorem genericAut_isIso {g : DworkFamily.GK} {σ : G} {a a' : ZMod (M + 1)} {z : Qb} (h : GenericAutomorphismData₂ (M := M) g σ a z) (ha : a * a' = 1) :
    aG hM g ≫ aG hM g⁻¹ = 𝟙 _ ∧ aG hM g⁻¹ ≫ aG hM g = 𝟙 _ := by
  have h' := h.inv ha
  rw [← genericAut_mul hM h.d h'.d, ← genericAut_mul hM h'.d h.d, mul_inv_cancel, inv_mul_cancel]
  exact ⟨genericAut_one hM, genericAut_one hM⟩
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice CohomologyLatticePullback SymmetrisedLatticeStabiliser
section lin
variable (l : ℕ) [Fact l.Prime] {H : Type} [AddCommGroup H] [Module ℚ_[l] H]

theorem bilinForm_baseChange_tmul₂ (b : LinearMap.BilinForm ℚ_[l] H) (a a' : Ql l) (x y : H) :
    LinearMap.BilinForm.baseChange (Ql l) b (a ⊗ₜ x) (a' ⊗ₜ y) = algebraMap ℚ_[l] (Ql l) (b x y) * (a * a') := by
  rw [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]

theorem bilinForm_baseChange_nondegenerate [FiniteDimensional ℚ_[l] H] (b : LinearMap.BilinForm ℚ_[l] H) (hb : ∀ x, (∀ y, b x y = 0) → x = 0)
    (v : Ql l ⊗[ℚ_[l]] H) (h : ∀ y, LinearMap.BilinForm.baseChange (Ql l) b v y = 0) : v = 0 := by
  let e := Module.finBasis ℚ_[l] H
  have inj : Function.Injective b :=
    (injective_iff_map_eq_zero _).2 fun x hx => hb x fun y => by simp [hx]
  let Φ := LinearMap.linearEquivOfInjective b inj Subspace.dual_finrank_eq.symm
  let x := e.dualBasis.map Φ.symm
  have hx : ∀ i y, b (x i) y = e.repr y i := fun i y => by
    have h1 : Φ (x i) = e.dualBasis i := by simp [x]
    have h2 : b (x i) = e.dualBasis i := h1
    rw [h2, Module.Basis.dualBasis_apply]
  let X := Algebra.TensorProduct.basis (Ql l) x
  refine X.ext_elem fun i => ?_
  have h1 := h ((1 : Ql l) ⊗ₜ e i)
  rw [← X.sum_repr v, map_sum, LinearMap.sum_apply] at h1
  have h2 : ∀ k, LinearMap.BilinForm.baseChange (Ql l) b (X.repr v k • X k) ((1 : Ql l) ⊗ₜ e i) =
      if k = i then X.repr v k else 0 := fun k => by
    rw [map_smul, LinearMap.smul_apply, Algebra.TensorProduct.basis_apply, bilinForm_baseChange_tmul₂, hx, smul_eq_mul]
    by_cases c : k = i
    · simp [c]
    · simp [c, Finsupp.single_apply, Ne.symm c, Module.Basis.repr_self]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  simpa using h1

theorem bilinForm_baseChange_scaled_invariant (b : LinearMap.BilinForm ℚ_[l] H) (T : H →ₗ[ℚ_[l]] H) (c : ℚ_[l]) (h : ∀ x y, c * b (T x) (T y) = b x y)
    (x y : Ql l ⊗[ℚ_[l]] H) : algebraMap ℚ_[l] (Ql l) c * LinearMap.BilinForm.baseChange (Ql l) b
      (T.baseChange (Ql l) x) (T.baseChange (Ql l) y) = LinearMap.BilinForm.baseChange (Ql l) b x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, mul_add, hx, hx']
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | tmul a' y =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, bilinForm_baseChange_tmul₂, bilinForm_baseChange_tmul₂, ← h x y, map_mul]
      ring
end lin

variable {M : ℕ} (hM : 1 ≤ M) (l : ℕ) [Fact l.Prime]
instance : CharZero DworkFamily.Kb := charZero_of_injective_ringHom constantHom_injective

theorem spK : UnitarySimilitudeShimura.SP (M - 1) (iK hM ≫ ProjSpace.π DworkFamily.Kb M) := by
  have ht : DworkFamily.tt ^ (M + 1) - 1 ≠ 0 := fun e => by
    have e' : algebraMap (Polynomial Qb) DworkFamily.Kb (Polynomial.X ^ (M + 1) - 1) = 0 := by
      rw [map_sub, map_pow, map_one]; exact e
    have := PlaceValuationTraitAnyRank.alg_inj (K := Qb) (e'.trans (map_zero _).symm)
    exact Polynomial.X_pow_sub_C_ne_zero (Nat.succ_pos M) (1 : Qb) (by simpa using this)
  have h1 := ((dworkFormJacobianCriterion_holds₂ DworkFamily.Kb M hM).1 1 DworkFamily.tt).2 (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M))) isUnit_one
    (Ne.isUnit ht)
  obtain ⟨a, b⟩ := hypersurfaceSmoothProjective_holds₂ DworkFamily.Kb M (M + 1) _ _ (iK hM) hM (Nat.succ_pos _) ((dworkFormJacobianCriterion_holds₂ DworkFamily.Kb M hM).1 1 DworkFamily.tt).1 (hK hM) h1
  exact ⟨a, b⟩

abbrev cZ (σ : G) : ℤ_[l] := ((cyclotomicCharacter Qb l σ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])

theorem isIso_specMap_functionFieldAut₂ (g : DworkFamily.GK) : IsIso (UnitarySimilitudeShimura.spectrumMap₂ (g.toRingHom)) := by
  have e1 : CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom g.symm.toRingHom = 𝟙 _ := by
    ext x; simp
  have e2 : CommRingCat.ofHom g.symm.toRingHom ≫ CommRingCat.ofHom g.toRingHom = 𝟙 _ := by
    ext x; simp
  have : IsIso (CommRingCat.ofHom g.toRingHom) := ⟨_, e1, e2⟩
  infer_instance

theorem pairing_pullback_cyclotomic_scaling : ∃ B : LinearMap.BilinForm (Ql l) (V l (xK hM) (M - 1)), (∀ x, (∀ y, B x y = 0) → x = 0) ∧
    ∀ (g : DworkFamily.GK) (σ : G) (γ : xK hM ⟶ xK hM), DworkFamily.Over g σ → IsIso γ →
      γ ≫ iK hM ≫ ProjSpace.π DworkFamily.Kb M = iK hM ≫ ProjSpace.π DworkFamily.Kb M ≫ UnitarySimilitudeShimura.spectrumMap₂ g.toRingHom → ∀ x y,
      algebraMap ℚ_[l] (Ql l) ((cZ l σ : ℚ_[l]) ^ (M - 1)) * B (pb l γ (M - 1) x) (pb l γ (M - 1) y) = B x y := by
  obtain ⟨b, h1, h2⟩ := poincare_duality_galois_twist_allRanks l DworkFamily.Kb (M - 1) (iK hM ≫ ProjSpace.π DworkFamily.Kb M) (spK hM) (allFin_K hM l)
    (i := M - 1) (j := M - 1) (by omega)
  refine ⟨LinearMap.BilinForm.baseChange (Ql l) b, bilinForm_baseChange_nondegenerate l b h1, fun g σ γ ho hi hc x y => ?_⟩
  refine bilinForm_baseChange_scaled_invariant l b ((W l).pull γ (M - 1)) _ (fun x y => ?_) x y
  have := isIso_specMap_functionFieldAut₂ g
  refine h2 g γ (cZ l σ) (IsPullback.of_horiz_isIso ⟨hc⟩) (fun n ζ hζ => ?_) x y
  obtain ⟨ζ₀, e1, rfl⟩ := root_K (pow_pos (Fact.out : l.Prime).pos n) hζ
  rw [ho ζ₀, ← constantHom_apply, ← constantHom_apply, ← map_pow]
  exact congrArg kcH (cyclotomicCharacter.spec l σ.toRingEquiv ζ₀ e1)
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice CohomologyLatticePullback SymmetrisedLatticeStabiliser
variable {M : ℕ} (hM : 1 ≤ M) {n u l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l}

theorem over_unique {g : DworkFamily.GK} {σ σ' : G} (h : DworkFamily.Over g σ) (h' : DworkFamily.Over g σ') : σ = σ' :=
  AlgEquiv.ext fun x => constantHom_injective ((h x).symm.trans (h' x))

open Classical in
def lam (l : ℕ) [Fact l.Prime] (d : ℕ) (g : DworkFamily.GK) : (kl l)ˣ :=
  if h : ∃ σ, DworkFamily.Over g σ then (cy l h.choose)⁻¹ ^ d else 1
theorem lam_eq (d : ℕ) {g : DworkFamily.GK} {σ : G} (h : DworkFamily.Over g σ) : lam l d g = (cy l σ)⁻¹ ^ d := by
  have hx : ∃ σ, DworkFamily.Over g σ := ⟨σ, h⟩
  unfold lam
  rw [dif_pos hx, over_unique hx.choose_spec h]

theorem g0_data {g : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) : ∃ σ a z, MonodromyElementData (M := M) n u g σ a z := by
  obtain ⟨σ, a, z, ho, ia, om, hz, ht⟩ := hg
  exact ⟨σ, a, z, ho, ia, om, hz, ht⟩

theorem MonodromyElementData.in0 {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : MonodromyElementData (M := M) n u g σ a z) :
    DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g := ⟨σ, a, z, h.ov, h.ia, h.om, h.zz, h.gt⟩

variable (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j)
include hp hl h0

theorem integralMonodromy_one₂ : integralMonodromy₂ hM l j n u 1 = 1 := by
  obtain ⟨b, hb⟩ := bsK hM hp hl h0
  unfold integralMonodromy₂
  rw [mat_eq hM hp hl h0 hb, genericAut_one, cohomologyPullback_id₂]
  exact (latticeMatrixMultiplicativity_holds₂ l b b).2.1

theorem residualMonodromy_inv₂ {g : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) (hg' : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g⁻¹) :
    residualMonodromy₂ hM l j n u g⁻¹ = (residualMonodromy₂ hM l j n u g)⁻¹ := by
  have e := mul_O hM hp hl h0 hg hg'
  rw [mul_inv_cancel, integralMonodromy_one₂ hM hp hl h0] at e
  refine eq_inv_of_mul_eq_one_right ?_
  change DworkFamily.rd _ * DworkFamily.rd _ = 1
  rw [DworkFamily.rd, DworkFamily.rd, ← map_mul, ← e, map_one]

theorem trace_residualMonodromy_pow_eq₂ {g : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) (f : ℕ) (hf : l ^ f ≡ 1 [MOD M + 1]) :
    (residualMonodromy₂ hM l j n u g).val.trace ^ (l ^ f) = (residualMonodromy₂ hM l j n u g).val.trace := by
  obtain ⟨σ, a, z, D⟩ := g0_data hg
  obtain ⟨a', e, D'⟩ := g0_inv hp D
  obtain ⟨i1, i2⟩ := genericAut_inv hM hp D D'
  obtain ⟨b, hb⟩ := bsK hM hp hl h0
  have h7 := reducedTraceCyclotomic_of_lattice_facts eigenProjectorBasicFacts_holds₂ symmetrisedLatticeFree_holds₂ (symmetrisedLatticeAutTrace_of_free₂ eigenProjectorBasicFacts_holds₂ symmetrisedLatticeFree_holds₂) latticeMatrixMultiplicativity_holds₂ l
    (fun ξ => (W l).pull ((aK hM).h ξ) (M - 1)) (fun b => (W l).pull ((aK hM).p b) (M - 1)) j a a'
    ((W l).pull (aG hM g) (M - 1)) ((W l).pull (aG hM g⁻¹) (M - 1)) b f (symmetrySystem_genericFibre₂ hM l hp hl (M - 1)) D.ia e
    (genericAut_normalises hM l D (M - 1)) (genericAut_normalises hM l D' (M - 1))
    (by
      have := (W_pull_comp (l := l) (aG hM g) (aG hM g⁻¹) (M - 1)).symm
      rw [i1, W_pull_id] at this
      exact this)
    (by
      have := (W_pull_comp (l := l) (aG hM g⁻¹) (aG hM g) (M - 1)).symm
      rw [i2, W_pull_id] at this
      exact this)
    (fun v hv => pullback_mem_lattice₂ l _ _ v hv) (fun v hv => pullback_mem_lattice₂ l _ _ v hv) hf
  have e1 : (residualMonodromy₂ hM l j n u g).val = (mxB l b (pb l (aG hM g) (M - 1))).val.map (IsLocalRing.residue (Ol l)) := by
    unfold residualMonodromy₂ integralMonodromy₂
    rw [mat_eq hM hp hl h0 hb]
    rfl
  rw [e1]
  exact h7

theorem trace_residualMonodromy_conj_polarised (h : DworkFamily.GK) (σ : G) (a : ZMod (M + 1)) (ho : DworkFamily.Over h σ) (ia : DworkFamily.MemPowersMod (M + 1) n u a)
    (om : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ (-a)) (hh : h DworkFamily.tt ^ (M + 1) = DworkFamily.tt ^ (M + 1)) :
    ∃ lam : DworkFamily.GK → (kl l)ˣ,
      (∀ g g', DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g' → lam (g * g') = lam g * lam g') ∧
      (∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → lam (h * g * h⁻¹) = lam g) ∧
      (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) g (σ' : G) (b : ZMod l), (t0 = 0 ∨ t0 ^ (M + 1) ≠ 1) → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g →
        MoretBaillyTheory.DecOn p g Set.univ σ' → DworkFamily.ActsOnRootsOfUnityByPow l σ' b → (lam g : kl l) * ((b.val : ℕ) : kl l) ^ (M + 1 - 2) = 1) ∧
      ∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → (residualMonodromy₂ hM l j n u (h * g * h⁻¹)).val.trace =
        (lam g : kl l) * (residualMonodromy₂ hM l j n u g)⁻¹.val.trace := by
  obtain ⟨i, hi, hai⟩ := id ia
  have haa : a * (u : ZMod (M + 1)) ^ (n - i) = 1 := by
    rw [hai, ← pow_add, Nat.add_sub_cancel' hi.le, ← hp.ord, pow_orderOf_eq_one]
  set a' := (u : ZMod (M + 1)) ^ (n - i)
  obtain ⟨y, hy⟩ : ∃ y : DworkFamily.Kb, h DworkFamily.tt = y * DworkFamily.tt := ⟨h DworkFamily.tt / DworkFamily.tt, (div_mul_cancel₀ _ tt_ne).symm⟩
  have hy1 : y ^ (M + 1) = 1 := by
    rw [hy, mul_pow] at hh
    exact mul_right_cancel₀ (pow_ne_zero _ tt_ne) (hh.trans (one_mul _).symm)
  obtain ⟨zh, hzh, rfl⟩ := root_K (Nat.succ_pos M) hy1
  have HE : GenericAutomorphismData₂ (M := M) h σ (-a) zh := ⟨ho, om, hzh, hy⟩
  have hn1 : (-a) * (-a') = 1 := by rw [neg_mul_neg, haa]
  have HEi := HE.inv hn1
  obtain ⟨g1, g2⟩ := genericAut_isIso hM HE hn1
  obtain ⟨B, hB, hBi⟩ := pairing_pullback_cyclotomic_scaling hM l
  have hsp : UnitarySimilitudeShimura.spectrumMap₂ ((1 : DworkFamily.GK).toRingHom) = 𝟙 _ := specMap_ringHom_id₄
  have hB1 : ∀ (γ : xK hM ⟶ xK hM), IsIso γ → γ ≫ iK hM ≫ ProjSpace.π DworkFamily.Kb M = iK hM ≫ ProjSpace.π DworkFamily.Kb M →
      ∀ x y, B (pb l γ (M - 1) x) (pb l γ (M - 1) y) = B x y := fun γ hi hc x y => by
    have := hBi 1 1 γ (fun _ => rfl) hi (by rw [hc, hsp]; simp) x y
    have c1 : cZ l 1 = 1 := by simp [cZ, show (1 : G).toRingEquiv = 1 from rfl]
    rw [c1] at this
    simpa using this
  have hBD : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ x y, B (pb l ((aK hM).h ξ) (M - 1) x) (pb l ((aK hM).h ξ) (M - 1) y) = B x y :=
    fun ξ hξ x y => by
      have s := isSub_dwork_diagonalAction (hK hM) kcH ξ hξ
      exact hB1 _ s.1 s.2.1 x y
  have hBP : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ x y, B (pb l ((aK hM).p b) (M - 1) x) (pb l ((aK hM).p b) (M - 1) y) = B x y :=
    fun b _ x y => by
      have s := isSub_dwork_permAction (hK hM) kcH b
      exact hB1 _ s.1 s.2.1 x y
  have cy1 : cy l 1 = 1 := by simp [cy, show (1 : G).toRingEquiv = 1 from rfl]
  refine ⟨lam l (M - 1), fun g g' hg hg' => ?_, fun g hg => ?_, fun t0 p g σ' b _ hg hd hb => ?_, fun g hg => ?_⟩
  · obtain ⟨s, a₁, z, D⟩ := g0_data hg
    obtain ⟨s', a₂, z', D'⟩ := g0_data hg'
    rw [lam_eq _ (D.e.mul D'.e).ov, lam_eq _ D.ov, lam_eq _ D'.ov, residualCyclotomic_mul, mul_inv, mul_pow]
  · obtain ⟨s, t, z, D⟩ := g0_data hg
    have GG := (HE.mul D.e).mul HEi
    rw [lam_eq _ GG.ov, lam_eq _ D.ov, residualCyclotomic_mul, residualCyclotomic_mul]
    have e : cy l σ * cy l s * cy l σ⁻¹ = cy l s := by
      rw [mul_comm (cy l σ), mul_assoc, ← residualCyclotomic_mul, mul_inv_cancel, cy1, mul_one]
    rw [e]
  · have ov : DworkFamily.Over g σ' := fun x => hd.2 x (Set.mem_univ x)
    rw [lam_eq _ ov, show M + 1 - 2 = M - 1 by omega, ← residualCyclotomic_val l hb, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
  · obtain ⟨s, t, z, D⟩ := g0_data hg
    obtain ⟨t', ett, D'⟩ := g0_inv hp D
    obtain ⟨i1, i2⟩ := genericAut_inv hM hp D D'
    have GG := (HE.mul D.e).mul HEi
    have et : -a * t * -a' = t := by
      have : -a * t * -a' = t * (a * a') := by ring
      rw [this, haa, mul_one]
    rw [et] at GG
    have DD : MonodromyElementData (M := M) n u (h * g * h⁻¹) _ t _ := ⟨GG.ov, D.ia, GG.om, GG.zz, GG.gt⟩
    have aGc : aG hM (h * g * h⁻¹) = aG hM h ≫ aG hM g ≫ aG hM h⁻¹ := by
      rw [genericAut_mul hM (HE.mul D.e).d HEi.d, genericAut_mul hM HE.d D, Category.assoc]
    have pbc : pb l (aG hM (h * g * h⁻¹)) (M - 1) =
        pb l (aG hM h) (M - 1) ∘ₗ pb l (aG hM g) (M - 1) ∘ₗ pb l (aG hM h⁻¹) (M - 1) := by
      rw [aGc, cohomologyPullback_comp₂, cohomologyPullback_comp₂]
    have hBG := hBi g s (aG hM g) D.ov ⟨aG hM g⁻¹, i1, i2⟩ (genericAut_actsByPermSubstitution_of_data hM D).1
    have L6 := symmetrisedLatticePolarisation_of_basicFacts eigenProjectorBasicFacts_holds₂ l j B a t t' (pb l (aG hM h) (M - 1)) (pb l (aG hM h⁻¹) (M - 1)) (pb l (aG hM g) (M - 1))
      (pb l (aG hM g⁻¹) (M - 1)) _ (symmetrySystem_genericFibre₂ hM l hp hl (M - 1)) hB hBD hBP ia D.ia ett
      ⟨fun b _ => by rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂, genericAut_comm_permAction hM HE.d], fun ξ hξ => by rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂, genericAut_comm_diagonalAction hM HE.d hξ]⟩
      (by rw [← cohomologyPullback_comp₂, g1]; exact cohomologyPullback_id₂ l _ _) (by rw [← cohomologyPullback_comp₂, g2]; exact cohomologyPullback_id₂ l _ _)
      (genericAut_normalises hM l D (M - 1)) (by rw [← cohomologyPullback_comp₂, i1]; exact cohomologyPullback_id₂ l _ _) (by rw [← cohomologyPullback_comp₂, i2]; exact cohomologyPullback_id₂ l _ _) hBG
    obtain ⟨-, a1, e1, -, t1⟩ := lin3G hM l j hp hl DD (M - 1)
    obtain ⟨-, a2, e2, -, t2⟩ := lin3G hM l j hp hl D' (M - 1)
    obtain rfl : a1 = t' := left_inv_eq_right_inv ((mul_comm _ _).trans e1) ett
    obtain rfl : t = a2 := left_inv_eq_right_inv ett e2
    obtain ⟨b, hb⟩ := bsK hM hp hl h0
    have T1 := t1 b
    have T2 := t2 b
    rw [pbc] at T1
    rw [← T1, ← T2] at L6
    rw [← pbc] at L6
    set A := (integralMonodromy₂ hM l j n u (h * g * h⁻¹)).val with hA
    set C := (integralMonodromy₂ hM l j n u g⁻¹).val with hC
    have eA : (mxB l b (pb l (aG hM (h * g * h⁻¹)) (M - 1))).val = A := by
      rw [hA]; unfold integralMonodromy₂; rw [mat_eq hM hp hl h0 hb]
    have eC : (mxB l b (pb l (aG hM g⁻¹) (M - 1))).val = C := by
      rw [hC]; unfold integralMonodromy₂; rw [mat_eq hM hp hl h0 hb]
    have L7 : algebraMap ℚ_[l] (Ql l) ((cZ l s : ℚ_[l]) ^ (M - 1)) * (A.map (algebraMap (Ol l) (Ql l))).trace =
        (C.map (algebraMap (Ol l) (Ql l))).trace := by
      rw [← eA, ← eC]
      exact L6
    have tA : (A.map (algebraMap (Ol l) (Ql l))).trace = ((A.trace : Ol l) : Ql l) :=
      (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)).toAddMonoidHom A).symm
    have tC : (C.map (algebraMap (Ol l) (Ql l))).trace = ((C.trace : Ol l) : Ql l) :=
      (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)).toAddMonoidHom C).symm
    rw [tA, tC] at L7
    have E : zO l (cZ l s) ^ (M - 1) * A.trace = C.trace := Subtype.ext (by
      rw [← L7]
      simp [coe_padicIntToIntegers₃])
    have R := congrArg (IsLocalRing.residue (Ol l)) E
    rw [map_mul, map_pow] at R
    have rA : (residualMonodromy₂ hM l j n u (h * g * h⁻¹)).val.trace = IsLocalRing.residue (Ol l) A.trace :=
      (AddMonoidHom.map_trace (IsLocalRing.residue (Ol l)).toAddMonoidHom A).symm
    have rC : (residualMonodromy₂ hM l j n u g⁻¹).val.trace = IsLocalRing.residue (Ol l) C.trace :=
      (AddMonoidHom.map_trace (IsLocalRing.residue (Ol l)).toAddMonoidHom C).symm
    have hu : (((cy l s)⁻¹ ^ (M - 1) : (kl l)ˣ) : kl l) * ((cy l s : (kl l)ˣ) : kl l) ^ (M - 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
    have hc : ((cy l s : (kl l)ˣ) : kl l) = IsLocalRing.residue (Ol l) (zO l (cZ l s)) := rfl
    rw [lam_eq _ D.ov, ← residualMonodromy_inv₂ hM hp hl h0 hg (MonodromyElementData.in0 D'), rC, ← R, ← hc, ← mul_assoc, hu, one_mul, rA]
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
