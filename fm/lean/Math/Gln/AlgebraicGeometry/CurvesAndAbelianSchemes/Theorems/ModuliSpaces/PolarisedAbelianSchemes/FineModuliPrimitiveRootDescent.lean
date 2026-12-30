import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Cyclotomic.OneSubRootPowUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Cyclotomic.FiniteEtaleAdjoinRoot
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.AdaptedFrame
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.ExistsPullbackUniverse
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.FaithfullyFlatDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.FaithfullyFlatMorphismDescent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackComposition
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackRespectsIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackIdentity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackCancel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.GaloisDescentQuotient
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.EtaleLocalPropertyIsoInvariant
section
namespace FermatProofs.S_AdjoinRoot_exists_monoidHom_algEquiv_bijective_tensorProduct_cyclotomic_of_isUnit

set_option autoImplicit false

open Polynomial TensorProduct

universe u

namespace CycSplit29

abbrev S0 (m : ℕ) : Type := AdjoinRoot (cyclotomic m ℤ)

theorem isDomain_S0 (m : ℕ) (hm : 0 < m) : IsDomain (S0 m) :=
  AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hm).prime

theorem natCast_ne_zero_S0 (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : n ≠ 0) : ((n : ℕ) : S0 m) ≠ 0 := by
  intro h
  have h' : AdjoinRoot.mk (cyclotomic m ℤ) (C (n : ℤ)) = 0 := by
    rw [← map_natCast (AdjoinRoot.of (cyclotomic m ℤ)) n] at h
    rw [← h, AdjoinRoot.mk_C]
  rw [AdjoinRoot.mk_eq_zero] at h'
  have hdeg := Polynomial.natDegree_le_of_dvd h' (by simp [hn])
  rw [natDegree_C, natDegree_cyclotomic] at hdeg
  exact absurd hdeg (not_le.mpr (Nat.totient_pos.mpr hm))

theorem isPrimitiveRoot_S0 (m : ℕ) (hm : 0 < m) : IsPrimitiveRoot (AdjoinRoot.root (cyclotomic m ℤ)) m := by
  haveI := isDomain_S0 m hm
  haveI : NeZero ((m : ℕ) : S0 m) := ⟨natCast_ne_zero_S0 m hm m hm.ne'⟩
  refine (isRoot_cyclotomic_iff (R := S0 m)).mp ?_
  have := AdjoinRoot.isRoot_root (cyclotomic m ℤ)
  rwa [map_cyclotomic] at this

theorem cyclotomic_eq_prod_S0 (m : ℕ) [NeZero m] :
    cyclotomic m (S0 m) = ∏ a : (ZMod m)ˣ, (X - C (AdjoinRoot.root (cyclotomic m ℤ) ^ (a : ZMod m).val)) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  haveI := isDomain_S0 m hm
  have hζ := isPrimitiveRoot_S0 m hm
  set ζ := AdjoinRoot.root (cyclotomic m ℤ) with hζdef
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ]

  have himage : primitiveRoots m (S0 m) =
      Finset.image (fun a : (ZMod m)ˣ => ζ ^ (a : ZMod m).val) Finset.univ := by
    ext μ
    rw [mem_primitiveRoots hm, Finset.mem_image]
    constructor
    · intro hμ
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
      have hcop : i.Coprime m := (hζ.pow_iff_coprime hm i).mp hμ
      refine ⟨ZMod.unitOfCoprime i hcop, Finset.mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
    · rintro ⟨a, -, rfl⟩
      exact hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime a)
  have hinj : Set.InjOn (fun a : (ZMod m)ˣ => ζ ^ (a : ZMod m).val) (Finset.univ : Finset (ZMod m)ˣ) := by
    intro a _ b _ hab
    have := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hab
    exact Units.ext (ZMod.val_injective m this)
  rw [himage, Finset.prod_image hinj]

variable {𝒪 : Type u} [CommRing 𝒪]

local notation "𝒪'" => AdjoinRoot (cyclotomic _ 𝒪)

noncomputable def φ (m : ℕ) : S0 m →+* AdjoinRoot (cyclotomic m 𝒪) :=
  AdjoinRoot.lift (Int.castRingHom _) (AdjoinRoot.root (cyclotomic m 𝒪)) (by
    rw [eval₂_eq_eval_map, map_cyclotomic, ← map_cyclotomic m (algebraMap 𝒪 (AdjoinRoot (cyclotomic m 𝒪))), eval_map,
      ← aeval_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])

theorem φ_root (m : ℕ) : φ (𝒪 := 𝒪) m (AdjoinRoot.root (cyclotomic m ℤ)) = AdjoinRoot.root (cyclotomic m 𝒪) :=
  AdjoinRoot.lift_root _

theorem root_pow_eq_one (m : ℕ) : AdjoinRoot.root (cyclotomic m 𝒪) ^ m = 1 := by
  have h : AdjoinRoot.mk (cyclotomic m 𝒪) (X ^ m - 1) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one m 𝒪)
  rwa [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h

theorem cyclotomic_eq_prod (m : ℕ) [NeZero m] :
    cyclotomic m (AdjoinRoot (cyclotomic m 𝒪)) =
      ∏ a : (ZMod m)ˣ, (X - C (AdjoinRoot.root (cyclotomic m 𝒪) ^ (a : ZMod m).val)) := by
  have h := congrArg (Polynomial.map (φ (𝒪 := 𝒪) m)) (cyclotomic_eq_prod_S0 m)
  rw [map_cyclotomic, Polynomial.map_prod] at h
  rw [h]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_pow, φ_root]

theorem aeval_root_pow (m : ℕ) [NeZero m] (a : (ZMod m)ˣ) :
    aeval (AdjoinRoot.root (cyclotomic m 𝒪) ^ (a : ZMod m).val) (cyclotomic m 𝒪) = 0 := by
  classical
  rw [aeval_def, ← eval_map, map_cyclotomic, cyclotomic_eq_prod (𝒪 := 𝒪) m, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [eval_sub, eval_X, eval_C, sub_self])

end CycSplit29

namespace CycSplit29

variable {𝒪 : Type u} [CommRing 𝒪]

theorem root_pow_mod (m n : ℕ) :
    AdjoinRoot.root (cyclotomic m 𝒪) ^ (n % m) = AdjoinRoot.root (cyclotomic m 𝒪) ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, root_pow_eq_one, one_pow, mul_one]

noncomputable def σ (m : ℕ) [NeZero m] (a : (ZMod m)ˣ) :
    AdjoinRoot (cyclotomic m 𝒪) →ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪) :=
  AdjoinRoot.liftAlgHom (cyclotomic m 𝒪) (Algebra.ofId 𝒪 _) (AdjoinRoot.root (cyclotomic m 𝒪) ^ (a : ZMod m).val) (by
    have := aeval_root_pow (𝒪 := 𝒪) m a
    rwa [aeval_def, ← eval_map, eval_map] at this)

theorem σ_root (m : ℕ) [NeZero m] (a : (ZMod m)ˣ) :
    σ (𝒪 := 𝒪) m a (AdjoinRoot.root (cyclotomic m 𝒪)) = AdjoinRoot.root (cyclotomic m 𝒪) ^ (a : ZMod m).val :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem σ_mul (m : ℕ) [NeZero m] (a b : (ZMod m)ˣ) :
    σ (𝒪 := 𝒪) m (a * b) = (σ m a).comp (σ m b) := by
  apply AdjoinRoot.algHom_ext
  rw [σ_root, AlgHom.comp_apply, σ_root, map_pow, σ_root, ← pow_mul, Units.val_mul, ZMod.val_mul,
    root_pow_mod]

theorem σ_one (m : ℕ) [NeZero m] : σ (𝒪 := 𝒪) m 1 = AlgHom.id 𝒪 _ := by
  apply AdjoinRoot.algHom_ext
  rw [σ_root, AlgHom.id_apply, Units.val_one, ZMod.val_one_eq_one_mod, root_pow_mod, pow_one]

noncomputable def τ (m : ℕ) [NeZero m] (a : (ZMod m)ˣ) :
    AdjoinRoot (cyclotomic m 𝒪) ≃ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪) :=
  AlgEquiv.ofAlgHom (σ m a) (σ m a⁻¹) (by rw [← σ_mul, mul_inv_cancel, σ_one]) (by rw [← σ_mul, inv_mul_cancel, σ_one])

theorem τ_apply (m : ℕ) [NeZero m] (a : (ZMod m)ˣ) (y : AdjoinRoot (cyclotomic m 𝒪)) : τ m a y = σ m a y := rfl

noncomputable def τHom (m : ℕ) [NeZero m] :
    (ZMod m)ˣ →* (AdjoinRoot (cyclotomic m 𝒪) ≃ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)) where
  toFun := τ m
  map_one' := by
    apply AlgEquiv.ext; intro y
    rw [τ_apply, σ_one]; rfl
  map_mul' a b := by
    apply AlgEquiv.ext; intro y
    show τ m (a * b) y = τ m a (τ m b y)
    rw [τ_apply, τ_apply, τ_apply, σ_mul]; rfl

theorem τHom_apply (m : ℕ) [NeZero m] (a : (ZMod m)ˣ) (y : AdjoinRoot (cyclotomic m 𝒪)) :
    τHom (𝒪 := 𝒪) m a y = σ m a y := rfl

theorem isUnit_root_pow_sub (m : ℕ) [NeZero m] (hm : IsUnit ((m : ℕ) : 𝒪)) (a b : (ZMod m)ˣ) (hab : a ≠ b) :
    IsUnit (AdjoinRoot.root (cyclotomic m 𝒪) ^ (b : ZMod m).val - AdjoinRoot.root (cyclotomic m 𝒪) ^ (a : ZMod m).val) := by
  set x := AdjoinRoot.root (cyclotomic m 𝒪) with hx
  have hxu : IsUnit x := IsUnit.of_pow_eq_one (root_pow_eq_one m) (NeZero.ne m)
  have hne : (a : ZMod m).val ≠ (b : ZMod m).val := fun h =>
    hab (Units.ext (ZMod.val_injective m h))
  have hlt_a := ZMod.val_lt (a : ZMod m)
  have hlt_b := ZMod.val_lt (b : ZMod m)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  ·
    have hnd : ¬ m ∣ ((b : ZMod m).val - (a : ZMod m).val) := fun hd =>
      absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    have hu := AdjoinRoot.isUnit_one_sub_root_pow_of_isUnit_of_not_dvd 𝒪 m hm _ hnd
    have : x ^ (b : ZMod m).val - x ^ (a : ZMod m).val = -(x ^ (a : ZMod m).val * (1 - x ^ ((b : ZMod m).val - (a : ZMod m).val))) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h.le]; ring
    rw [this]
    exact ((hxu.pow _).mul hu).neg
  · have hnd : ¬ m ∣ ((a : ZMod m).val - (b : ZMod m).val) := fun hd =>
      absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    have hu := AdjoinRoot.isUnit_one_sub_root_pow_of_isUnit_of_not_dvd 𝒪 m hm _ hnd
    have : x ^ (b : ZMod m).val - x ^ (a : ZMod m).val = x ^ (b : ZMod m).val * (1 - x ^ ((a : ZMod m).val - (b : ZMod m).val)) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [this]
    exact (hxu.pow _).mul hu

noncomputable def Ψ (m : ℕ) [NeZero m] :
    AdjoinRoot (cyclotomic m 𝒪) ⊗[𝒪] AdjoinRoot (cyclotomic m 𝒪) →ₗ[AdjoinRoot (cyclotomic m 𝒪)]
      ((ZMod m)ˣ → AdjoinRoot (cyclotomic m 𝒪)) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun t => fun a => s * σ m a t
          map_add' := fun t t' => by ext a; simp [mul_add]
          map_smul' := fun c t => by
            funext a
            show s * σ m a (c • t) = (c • fun a => s * σ m a t) a
            rw [Pi.smul_apply, map_smul, Algebra.smul_def, Algebra.smul_def, mul_left_comm] }
      map_add' := fun s s' => by ext t a; simp [add_mul]
      map_smul' := fun c s => by ext t a; simp [mul_assoc] }

theorem Ψ_tmul (m : ℕ) [NeZero m] (s t : AdjoinRoot (cyclotomic m 𝒪)) (a : (ZMod m)ˣ) :
    Ψ (𝒪 := 𝒪) m (s ⊗ₜ t) a = s * σ m a t := rfl

theorem Ψ_eq (m : ℕ) [NeZero m] (z : AdjoinRoot (cyclotomic m 𝒪) ⊗[𝒪] AdjoinRoot (cyclotomic m 𝒪)) (a : (ZMod m)ˣ) :
    Ψ (𝒪 := 𝒪) m z a =
      Algebra.TensorProduct.lmul' (S := AdjoinRoot (cyclotomic m 𝒪)) 𝒪
        (Algebra.TensorProduct.map (AlgHom.id 𝒪 _) ((τHom (𝒪 := 𝒪) m a : _ ≃ₐ[𝒪] _) : _ →ₐ[𝒪] _) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s t =>
    rw [Ψ_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul, AlgHom.id_apply]
    rfl
  | add z w hz hw => rw [map_add, Pi.add_apply, hz, hw, map_add, map_add]

theorem Ψ_bijective (m : ℕ) [NeZero m] (hm : IsUnit ((m : ℕ) : 𝒪)) : Function.Bijective (Ψ (𝒪 := 𝒪) m) := by
  classical
  set 𝒪' := AdjoinRoot (cyclotomic m 𝒪) with h𝒪'
  rcases subsingleton_or_nontrivial 𝒪 with h𝒪 | h𝒪
  · haveI : Subsingleton 𝒪' := (algebraMap 𝒪 𝒪').codomain_trivial
    haveI : Subsingleton (𝒪' ⊗[𝒪] 𝒪') := by
      refine ⟨fun z w => ?_⟩
      rw [← one_smul 𝒪' z, ← one_smul 𝒪' w, Subsingleton.elim (1 : 𝒪') 0, zero_smul, zero_smul]
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  haveI : Nontrivial 𝒪' := by
    have hmon := cyclotomic.monic m 𝒪
    let B := AdjoinRoot.powerBasis' (R := 𝒪) hmon
    have hpos : 0 < B.dim := by
      rw [AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic]; exact Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    exact nontrivial_of_ne (B.basis ⟨0, hpos⟩) 0 (B.basis.ne_zero _)

  have hmon := cyclotomic.monic m 𝒪
  let B := AdjoinRoot.powerBasis' (R := 𝒪) hmon
  have hdim : B.dim = Fintype.card (ZMod m)ˣ := by
    rw [AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic, ZMod.card_units_eq_totient]
  let e : (ZMod m)ˣ ≃ Fin B.dim := (Fintype.equivFin _).trans (finCongr hdim.symm)
  let bS : Module.Basis (Fin B.dim) 𝒪' (𝒪' ⊗[𝒪] 𝒪') := Algebra.TensorProduct.basis 𝒪' B.basis
  let bT : Module.Basis (Fin B.dim) 𝒪' ((ZMod m)ˣ → 𝒪') := (Pi.basisFun 𝒪' (ZMod m)ˣ).reindex e
  let v : Fin B.dim → 𝒪' := fun i => AdjoinRoot.root (cyclotomic m 𝒪) ^ ((e.symm i : (ZMod m)ˣ) : ZMod m).val
  have hmat : LinearMap.toMatrix bS bT (Ψ m) = Matrix.vandermonde v := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.vandermonde_apply]
    have hbS : bS j = (1 : 𝒪') ⊗ₜ (AdjoinRoot.root (cyclotomic m 𝒪) ^ (j : ℕ)) := by
      rw [show bS j = Algebra.TensorProduct.basis 𝒪' B.basis j from rfl, Algebra.TensorProduct.basis_apply,
        B.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
    rw [hbS]
    rw [show bT = (Pi.basisFun 𝒪' (ZMod m)ˣ).reindex e from rfl, CompatibilityTheory.Module.Basis.repr_reindex, Finsupp.mapDomain_equiv_apply,
      Pi.basisFun_repr, Ψ_tmul, one_mul, map_pow, σ_root, ← pow_mul, mul_comm, pow_mul]
  have hdet : IsUnit (LinearMap.toMatrix bS bT (Ψ m)).det := by
    rw [hmat, Matrix.det_vandermonde]
    refine IsUnit.prod_iff.mpr fun i _ => IsUnit.prod_iff.mpr fun j hj => ?_
    have hij : e.symm i ≠ e.symm j := fun h => by
      have := e.symm.injective h
      rw [Finset.mem_Ioi] at hj
      exact absurd hj (this ▸ lt_irrefl _)
    exact isUnit_root_pow_sub m hm (e.symm i) (e.symm j) hij
  exact (LinearEquiv.ofIsUnitDet hdet).bijective

end CycSplit29

open CycSplit29 in
theorem solution
    (𝒪 : Type u) [CommRing 𝒪] (m : ℕ) (hm : IsUnit ((m : ℕ) : 𝒪)) :
    ∃ τ : (ZMod m)ˣ →* (AdjoinRoot (cyclotomic m 𝒪) ≃ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)),
      (∀ a : (ZMod m)ˣ, τ a (AdjoinRoot.root (cyclotomic m 𝒪)) = AdjoinRoot.root (cyclotomic m 𝒪) ^ (a : ZMod m).val) ∧
      Function.Bijective fun x : AdjoinRoot (cyclotomic m 𝒪) ⊗[𝒪] AdjoinRoot (cyclotomic m 𝒪) => fun σ : (ZMod m)ˣ =>
        Algebra.TensorProduct.lmul' (S := AdjoinRoot (cyclotomic m 𝒪)) 𝒪
          (Algebra.TensorProduct.map (AlgHom.id 𝒪 (AdjoinRoot (cyclotomic m 𝒪)))
            ((τ σ : AdjoinRoot (cyclotomic m 𝒪) ≃ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)) :
              AdjoinRoot (cyclotomic m 𝒪) →ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)) x) := by
  classical
  by_cases hm0 : m = 0
  ·
    subst hm0
    haveI : Subsingleton 𝒪 := by
      rw [Nat.cast_zero] at hm
      exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hm)
    haveI : Subsingleton (AdjoinRoot (cyclotomic 0 𝒪)) := (algebraMap 𝒪 (AdjoinRoot (cyclotomic 0 𝒪))).codomain_trivial
    haveI : Subsingleton (AdjoinRoot (cyclotomic 0 𝒪) ⊗[𝒪] AdjoinRoot (cyclotomic 0 𝒪)) := by
      refine ⟨fun z w => ?_⟩
      rw [← one_smul (AdjoinRoot (cyclotomic 0 𝒪)) z, ← one_smul (AdjoinRoot (cyclotomic 0 𝒪)) w,
        Subsingleton.elim (1 : AdjoinRoot (cyclotomic 0 𝒪)) 0, zero_smul, zero_smul]
    exact ⟨1, fun a => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  haveI : NeZero m := ⟨hm0⟩
  refine ⟨τHom m, fun a => by rw [τHom_apply, σ_root], ?_⟩
  have hfun : (fun x : AdjoinRoot (cyclotomic m 𝒪) ⊗[𝒪] AdjoinRoot (cyclotomic m 𝒪) => fun σ : (ZMod m)ˣ =>
        Algebra.TensorProduct.lmul' (S := AdjoinRoot (cyclotomic m 𝒪)) 𝒪
          (Algebra.TensorProduct.map (AlgHom.id 𝒪 (AdjoinRoot (cyclotomic m 𝒪)))
            ((τHom (𝒪 := 𝒪) m σ : AdjoinRoot (cyclotomic m 𝒪) ≃ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)) :
              AdjoinRoot (cyclotomic m 𝒪) →ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)) x)) = ⇑(Ψ (𝒪 := 𝒪) m) := by
    funext z a
    exact (Ψ_eq m z a).symm
  rw [hfun]
  exact Ψ_bijective m hm
end S_AdjoinRoot_exists_monoidHom_algEquiv_bijective_tensorProduct_cyclotomic_of_isUnit
end FermatProofs
end
section

set_option autoImplicit false

open Polynomial TensorProduct

universe u

theorem AdjoinRoot.exists_monoidHom_algEquiv_bijective_tensorProduct_cyclotomic_of_isUnit
    (𝒪 : Type u) [CommRing 𝒪] (m : ℕ) (hm : IsUnit ((m : ℕ) : 𝒪)) :
    ∃ τ : (ZMod m)ˣ →* (AdjoinRoot (cyclotomic m 𝒪) ≃ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)),
      (∀ a : (ZMod m)ˣ, τ a (AdjoinRoot.root (cyclotomic m 𝒪)) = AdjoinRoot.root (cyclotomic m 𝒪) ^ (a : ZMod m).val) ∧
      Function.Bijective fun x : AdjoinRoot (cyclotomic m 𝒪) ⊗[𝒪] AdjoinRoot (cyclotomic m 𝒪) => fun σ : (ZMod m)ˣ =>
        Algebra.TensorProduct.lmul' (S := AdjoinRoot (cyclotomic m 𝒪)) 𝒪
          (Algebra.TensorProduct.map (AlgHom.id 𝒪 (AdjoinRoot (cyclotomic m 𝒪)))
            ((τ σ : AdjoinRoot (cyclotomic m 𝒪) ≃ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)) :
              AdjoinRoot (cyclotomic m 𝒪) →ₐ[𝒪] AdjoinRoot (cyclotomic m 𝒪)) x) := by p2m_exact_reverting @_root_.FermatProofs.S_AdjoinRoot_exists_monoidHom_algEquiv_bijective_tensorProduct_cyclotomic_of_isUnit.solution
end
section
namespace FermatProofs.S_Algebra_exists_span_eq_top_forall_exists_algebraMap_comp_eq_comp_of_bijective_tensorProduct

set_option autoImplicit false

open scoped TensorProduct

universe u

open TensorProduct in
set_option maxHeartbeats 3200000 in
theorem solution
    (𝒪 : Type u) [CommRing 𝒪] (𝒪' : Type u) [CommRing 𝒪'] [Algebra 𝒪 𝒪']
    (G : Type) [Group G] [Finite G] (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪'))
    (hgal : Function.Bijective fun x : 𝒪' ⊗[𝒪] 𝒪' => fun σ : G =>
      Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
        (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x))
    (S : Type u) [CommRing S] (s₁ s₂ : 𝒪' →+* S)
    (hs : s₁.comp (algebraMap 𝒪 𝒪') = s₂.comp (algebraMap 𝒪 𝒪')) :
    ∃ (k : ℕ) (r : Fin k → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ i : Fin k, ∃ σ : G,
      (algebraMap S (Localization.Away (r i))).comp s₂ =
        (algebraMap S (Localization.Away (r i))).comp (s₁.comp ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G

  letI algOS : Algebra 𝒪 S := (s₁.comp (algebraMap 𝒪 𝒪')).toAlgebra
  have halgS : ∀ r : 𝒪, algebraMap 𝒪 S r = s₁ (algebraMap 𝒪 𝒪' r) := fun _ => rfl
  let s₁' : 𝒪' →ₐ[𝒪] S := { s₁ with commutes' := fun r => (halgS r).symm }
  have hc₂ : ∀ r : 𝒪, s₂ (algebraMap 𝒪 𝒪' r) = algebraMap 𝒪 S r := fun r => by
    rw [halgS]; exact (RingHom.congr_fun hs r).symm
  let s₂' : 𝒪' →ₐ[𝒪] S := { s₂ with commutes' := hc₂ }

  let Φa : 𝒪' ⊗[𝒪] 𝒪' →ₐ[𝒪] (G → 𝒪') :=
    Pi.algHom 𝒪 _ (fun σ => (Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪).comp
      (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪')))
  have hΦa : ∀ (x : 𝒪' ⊗[𝒪] 𝒪') (σ : G), Φa x σ =
      Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪 (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x) :=
    fun _ _ => rfl
  have hbij : Function.Bijective Φa := hgal
  let Φe : 𝒪' ⊗[𝒪] 𝒪' ≃ₐ[𝒪] (G → 𝒪') := AlgEquiv.ofBijective Φa hbij
  have hΦe_tmul : ∀ (a b : 𝒪') (σ : G), Φe (a ⊗ₜ b) σ = a * τ σ b := by
    intro a b σ
    show Φa (a ⊗ₜ b) σ = _
    rw [hΦa, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
    rfl

  let Θ : 𝒪' ⊗[𝒪] 𝒪' →ₐ[𝒪] S := Algebra.TensorProduct.productMap s₁' s₂'
  have hΘ : ∀ a b : 𝒪', Θ (a ⊗ₜ b) = s₁ a * s₂ b := fun a b => Algebra.TensorProduct.productMap_apply_tmul _ _ a b
  let χ : (G → 𝒪') →ₐ[𝒪] S := Θ.comp (Φe.symm : (G → 𝒪') →ₐ[𝒪] 𝒪' ⊗[𝒪] 𝒪')
  have hχΦ : ∀ z, χ (Φe z) = Θ z := fun z => by
    show Θ (Φe.symm (Φe z)) = Θ z
    rw [AlgEquiv.symm_apply_apply]

  let e : G → S := fun σ => χ (Pi.single σ 1)
  have he_mul : ∀ σ σ' : G, σ ≠ σ' → e σ * e σ' = 0 := by
    intro σ σ' hne
    show χ (Pi.single σ 1) * χ (Pi.single σ' 1) = 0
    rw [← map_mul]
    have : (Pi.single σ (1 : 𝒪') : G → 𝒪') * Pi.single σ' 1 = 0 := by
      funext ρ
      rcases eq_or_ne ρ σ with h | h
      · subst h; simp [hne]
      · simp [Pi.single_eq_of_ne h]
    rw [this, map_zero]
  have he_idem : ∀ σ : G, e σ * e σ = e σ := by
    intro σ
    show χ (Pi.single σ 1) * χ (Pi.single σ 1) = χ (Pi.single σ 1)
    rw [← map_mul]
    congr 1
    funext ρ
    rcases eq_or_ne ρ σ with h | h
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have valuation_sum_eq_of_distinct_valuations : ∑ σ : G, e σ = 1 := by
    show ∑ σ : G, χ (Pi.single σ 1) = 1
    have h := Finset.univ_sum_single (1 : G → 𝒪')
    simp only [Pi.one_apply] at h
    rw [← map_sum, h, map_one]

  have hconst : ∀ c : 𝒪', Φe (c ⊗ₜ 1) = fun _ => c := by
    intro c; funext σ; rw [hΦe_tmul, map_one, mul_one]
  have hχ_single : ∀ (σ : G) (c : 𝒪'), χ (Pi.single σ c) = s₁ c * e σ := by
    intro σ c
    have : (Pi.single σ c : G → 𝒪') = Φe (c ⊗ₜ 1) * Pi.single σ 1 := by
      rw [hconst]; funext ρ
      rcases eq_or_ne ρ σ with h | h
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    show χ (Pi.single σ c) = s₁ c * χ (Pi.single σ 1)
    rw [this, map_mul, hχΦ, hΘ, map_one, mul_one]
  have hkey : ∀ y : 𝒪', s₂ y = ∑ σ : G, s₁ (τ σ y) * e σ := by
    intro y
    have h1 : s₂ y = Θ (1 ⊗ₜ y) := by rw [hΘ, map_one, one_mul]
    have h2 : Φe ((1 : 𝒪') ⊗ₜ y) = ∑ σ : G, (Pi.single σ (τ σ y) : G → 𝒪') := by
      rw [Finset.univ_sum_single (fun σ => τ σ y)]
      funext σ; rw [hΦe_tmul, one_mul]
    rw [h1, ← hχΦ, h2, map_sum]
    exact Finset.sum_congr rfl fun σ _ => hχ_single σ _

  refine ⟨Fintype.card G, fun i => e ((Fintype.equivFin G).symm i), ?_, ?_⟩
  · rw [Ideal.eq_top_iff_one, ← valuation_sum_eq_of_distinct_valuations]
    refine Ideal.sum_mem _ fun σ _ => Ideal.subset_span ⟨Fintype.equivFin G σ, ?_⟩
    show e ((Fintype.equivFin G).symm (Fintype.equivFin G σ)) = e σ
    rw [Equiv.symm_apply_apply]
  · intro i
    refine ⟨(Fintype.equivFin G).symm i, ?_⟩
    set σ := (Fintype.equivFin G).symm i
    set L := Localization.Away (e σ)
    have hu : IsUnit (algebraMap S L (e σ)) := IsLocalization.Away.algebraMap_isUnit (e σ)
    have h1 : algebraMap S L (e σ) = 1 := by
      obtain ⟨u, hu'⟩ := hu
      have hid : algebraMap S L (e σ) * algebraMap S L (e σ) = algebraMap S L (e σ) := by rw [← map_mul, he_idem]
      rw [← hu'] at hid ⊢
      have := congrArg (fun z => (↑u⁻¹ : L) * z) hid
      simpa [← mul_assoc] using this
    have h0 : ∀ σ' : G, σ' ≠ σ → algebraMap S L (e σ') = 0 := by
      intro σ' hne
      have := congrArg (algebraMap S L) (he_mul σ' σ hne)
      rwa [map_mul, h1, mul_one, map_zero] at this
    apply RingHom.ext
    intro y
    show algebraMap S L (s₂ y) = algebraMap S L (s₁ ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') y))
    rw [hkey, map_sum, Finset.sum_eq_single σ]
    · rw [map_mul, h1, mul_one]
    · intro σ' _ hne; rw [map_mul, h0 σ' hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ σ) h
end S_Algebra_exists_span_eq_top_forall_exists_algebraMap_comp_eq_comp_of_bijective_tensorProduct
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u

theorem Algebra.exists_span_eq_top_forall_exists_algebraMap_comp_eq_comp_of_bijective_tensorProduct
    (𝒪 : Type u) [CommRing 𝒪] (𝒪' : Type u) [CommRing 𝒪'] [Algebra 𝒪 𝒪']
    (G : Type) [Group G] [Finite G] (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪'))
    (hgal : Function.Bijective fun x : 𝒪' ⊗[𝒪] 𝒪' => fun σ : G =>
      Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
        (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x))
    (S : Type u) [CommRing S] (s₁ s₂ : 𝒪' →+* S)
    (hs : s₁.comp (algebraMap 𝒪 𝒪') = s₂.comp (algebraMap 𝒪 𝒪')) :
    ∃ (k : ℕ) (r : Fin k → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ i : Fin k, ∃ σ : G,
      (algebraMap S (Localization.Away (r i))).comp s₂ =
        (algebraMap S (Localization.Away (r i))).comp (s₁.comp ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_exists_span_eq_top_forall_exists_algebraMap_comp_eq_comp_of_bijective_tensorProduct.solution
end
section
namespace FermatProofs.S_Algebra_exists_cyclotomic_galois_cover_of_isUnit

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

p2m_open "Polynomial AlgebraicGeometry.Polynomial"

theorem solution
    (𝒪 : Type) [CommRing 𝒪] (m : ℕ) (hm : 0 < m) (hmu : IsUnit ((m : ℕ) : 𝒪)) :
    ∃ (𝒪' : Type) (_ : CommRing 𝒪') (_ : Algebra 𝒪 𝒪'),
      Module.Finite 𝒪 𝒪' ∧ Module.Free 𝒪 𝒪' ∧ Module.FaithfullyFlat 𝒪 𝒪' ∧
      (∃ ζ : 𝒪', ζ ^ m = 1 ∧ ∀ j : ℕ, 0 < j → j < m → IsUnit (1 - ζ ^ j)) ∧
      (∀ (S : Type) [CommRing S] [Algebra 𝒪 S], Module.FaithfullyFlat S (S ⊗[𝒪] 𝒪') ∧ Algebra.Etale S (S ⊗[𝒪] 𝒪')) ∧
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪')),
        (Function.Bijective fun x : 𝒪' ⊗[𝒪] 𝒪' => fun σ : G =>
          Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
            (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x)) ∧
        (∀ (S : Type) [CommRing S] (s₁ s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
          s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) = s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) →
          ∃ (k : ℕ) (r : Fin k → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ i : Fin k, ∃ σ : G,
            Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s₂ =
              Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s₁ ≫
                Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪'))) := by
  classical
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨hfin, hfree, hff, het, -⟩ := AdjoinRoot.finite_free_faithfullyFlat_etale_cyclotomic_of_isUnit 𝒪 m hmu
  obtain ⟨τ, hτ, hbij⟩ := AdjoinRoot.exists_monoidHom_algEquiv_bijective_tensorProduct_cyclotomic_of_isUnit 𝒪 m hmu
  haveI := hff
  haveI := het
  haveI := hfree
  have hroot : AdjoinRoot.root (cyclotomic m 𝒪) ^ m = 1 := by
    have h : AdjoinRoot.mk (cyclotomic m 𝒪) (X ^ m - 1) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one m 𝒪)
    rwa [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h
  refine ⟨AdjoinRoot (cyclotomic m 𝒪), inferInstance, inferInstance, hfin, hfree, hff,
    ⟨AdjoinRoot.root (cyclotomic m 𝒪), hroot, fun j hj0 hjm =>
      AdjoinRoot.isUnit_one_sub_root_pow_of_isUnit_of_not_dvd 𝒪 m hmu j
        (fun h => absurd (Nat.le_of_dvd hj0 h) (not_le.mpr hjm))⟩,
    fun S _ _ => ⟨inferInstance, inferInstance⟩,
    (ZMod m)ˣ, inferInstance, inferInstance, τ, hbij, ?_⟩
  intro S _ s₁ s₂ hs

  set p₁ := Spec.preimage s₁ with hp₁
  set p₂ := Spec.preimage s₂ with hp₂
  have hs₁ : Spec.map p₁ = s₁ := Spec.map_preimage s₁
  have hs₂ : Spec.map p₂ = s₂ := Spec.map_preimage s₂
  have hagree : p₁.hom.comp (algebraMap 𝒪 (AdjoinRoot (cyclotomic m 𝒪))) =
      p₂.hom.comp (algebraMap 𝒪 (AdjoinRoot (cyclotomic m 𝒪))) := by
    rw [← hs₁, ← hs₂, ← Spec.map_comp, ← Spec.map_comp] at hs
    have := Spec.map_injective hs
    have := congrArg CommRingCat.Hom.hom this
    simpa [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using this
  obtain ⟨k, r, hr, hloc⟩ :=
    Algebra.exists_span_eq_top_forall_exists_algebraMap_comp_eq_comp_of_bijective_tensorProduct
      𝒪 (AdjoinRoot (cyclotomic m 𝒪)) (ZMod m)ˣ τ hbij S p₁.hom p₂.hom hagree
  refine ⟨k, r, hr, fun i => ?_⟩
  obtain ⟨σ, hσ⟩ := hloc i
  refine ⟨σ, ?_⟩
  rw [← hs₁, ← hs₂, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_assoc]
  exact hσ
end S_Algebra_exists_cyclotomic_galois_cover_of_isUnit
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

theorem Algebra.exists_cyclotomic_galois_cover_of_isUnit
    (𝒪 : Type) [CommRing 𝒪] (m : ℕ) (hm : 0 < m) (hmu : IsUnit ((m : ℕ) : 𝒪)) :
    ∃ (𝒪' : Type) (_ : CommRing 𝒪') (_ : Algebra 𝒪 𝒪'),
      Module.Finite 𝒪 𝒪' ∧ Module.Free 𝒪 𝒪' ∧ Module.FaithfullyFlat 𝒪 𝒪' ∧
      (∃ ζ : 𝒪', ζ ^ m = 1 ∧ ∀ j : ℕ, 0 < j → j < m → IsUnit (1 - ζ ^ j)) ∧
      (∀ (S : Type) [CommRing S] [Algebra 𝒪 S], Module.FaithfullyFlat S (S ⊗[𝒪] 𝒪') ∧ Algebra.Etale S (S ⊗[𝒪] 𝒪')) ∧
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪')),
        (Function.Bijective fun x : 𝒪' ⊗[𝒪] 𝒪' => fun σ : G =>
          Algebra.TensorProduct.lmul' (S := 𝒪') 𝒪
            (Algebra.TensorProduct.map (AlgHom.id 𝒪 𝒪') ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →ₐ[𝒪] 𝒪') x)) ∧
        (∀ (S : Type) [CommRing S] (s₁ s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
          s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) = s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) →
          ∃ (k : ℕ) (r : Fin k → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ i : Fin k, ∃ σ : G,
            Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s₂ =
              Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s₁ ≫
                Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪'))) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_exists_cyclotomic_galois_cover_of_isUnit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_existsUnique_hom_spec_comp_eq_of_natural

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

open CategoryTheory.Limits in
theorem solution
    {R : Type u} [CommRing R] {Z Y : Scheme.{u}}
    (fZ : Z ⟶ Spec (CommRingCat.of R)) (fY : Y ⟶ Spec (CommRingCat.of R))

    (η : ∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z),
      z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C)) → (Spec (CommRingCat.of C) ⟶ Y))

    (hη_over : ∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z)
      (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))),
      η C z hz ≫ fY = Spec.map (CommRingCat.ofHom (algebraMap R C)))

    (hη_nat : ∀ (C C' : Type u) [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (φ : C →ₐ[R] C')
      (z : Spec (CommRingCat.of C) ⟶ Z) (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C)))
      (hz' : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ z) ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C'))),
      η C' (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ z) hz' = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ η C z hz) :
    ∃ u : Z ⟶ Y, u ≫ fY = fZ ∧
      (∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z)
        (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))), z ≫ u = η C z hz) ∧
      ∀ v : Z ⟶ Y,
        (∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z)
          (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))), z ≫ v = η C z hz) → v = u := by
  classical

  have ηcongr : ∀ (C : Type u) [CommRing C] [Algebra R C] (z₁ z₂ : Spec (CommRingCat.of C) ⟶ Z)
      (h₁ : z₁ ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C)))
      (h₂ : z₂ ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))), z₁ = z₂ → η C z₁ h₁ = η C z₂ h₂ := by
    intro C _ _ z₁ z₂ h₁ h₂ e; subst e; rfl

  have nat' : ∀ (C C' : Type u) [CommRing C] [CommRing C'] [Algebra R C] [Algebra R C'] (ψ : C →+* C')
      (hψ : ψ.comp (algebraMap R C) = algebraMap R C')
      (z : Spec (CommRingCat.of C) ⟶ Z) (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C)))
      (hz' : (Spec.map (CommRingCat.ofHom ψ) ≫ z) ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C'))),
      η C' (Spec.map (CommRingCat.ofHom ψ) ≫ z) hz' = Spec.map (CommRingCat.ofHom ψ) ≫ η C z hz := by
    intro C C' _ _ _ _ ψ hψ z hz hz'
    exact hη_nat C C' ⟨ψ, fun r => DFunLike.congr_fun hψ r⟩ z hz hz'

  have compat : ∀ (C C' : Type u) [CommRing C] [CommRing C'] [Algebra R C] [Algebra R C'] (ψ : C →+* C'),
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)) =
        Spec.map (CommRingCat.ofHom (algebraMap R C')) →
      ψ.comp (algebraMap R C) = algebraMap R C' := by
    intro C C' _ _ _ _ ψ h
    rw [← Spec.map_comp, Spec.map_inj] at h
    ext r
    have h' := congrArg (fun χ => CommRingCat.Hom.hom χ r) h
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using h'

  have mkAlg : ∀ (S : CommRingCat.{u}) (w : Spec S ⟶ Z),
      ∃ inst : Algebra R S, w ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap (R := R) (A := S))) := by
    intro S w
    refine ⟨(Spec.preimage (w ≫ fZ)).hom.toAlgebra, ?_⟩
    change w ≫ fZ = Spec.map (CommRingCat.ofHom (Spec.preimage (w ≫ fZ)).hom)
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]

  have over_comp : ∀ (C C' : Type u) [CommRing C] [CommRing C'] [Algebra R C] [Algebra R C'] (ψ : C →+* C')
      (hψ : ψ.comp (algebraMap R C) = algebraMap R C')
      (z : Spec (CommRingCat.of C) ⟶ Z) (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))),
      (Spec.map (CommRingCat.ofHom ψ) ≫ z) ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C')) := by
    intro C C' _ _ _ _ ψ hψ z hz
    rw [Category.assoc, hz, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]

  let 𝒰 := Z.affineOpenCover
  let inst : ∀ i, Algebra R (𝒰.X i) := fun i => (mkAlg (𝒰.X i) (𝒰.f i)).choose
  have hzI : ∀ i, 𝒰.f i ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap (R := R) (A := 𝒰.X i))) :=
    fun i => (mkAlg (𝒰.X i) (𝒰.f i)).choose_spec
  let g : ∀ i, Spec (𝒰.X i) ⟶ Y := fun i => η (𝒰.X i) (𝒰.f i) (hzI i)

  have key : ∀ (i : 𝒰.I₀) (D : Type u) [CommRing D] [Algebra R D] (w : Spec (CommRingCat.of D) ⟶ Spec (𝒰.X i))
      (hw : (w ≫ 𝒰.f i) ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R D))),
      w ≫ g i = η D (w ≫ 𝒰.f i) hw := by
    intro i D _ _ w hw
    let ψ : 𝒰.X i ⟶ CommRingCat.of D := Spec.preimage w
    have hψw : Spec.map ψ = w := Spec.map_preimage w
    have hψ : ψ.hom.comp (algebraMap R (𝒰.X i)) = algebraMap R D := by
      apply compat
      rw [← hzI i, CommRingCat.ofHom_hom, hψw, ← Category.assoc, hw]
    have hw' : (Spec.map (CommRingCat.ofHom ψ.hom) ≫ 𝒰.f i) ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R D)) := by
      rw [CommRingCat.ofHom_hom, hψw]; exact hw
    have hnat := nat' (𝒰.X i) D ψ.hom hψ (𝒰.f i) (hzI i) hw'
    have e : Spec.map (CommRingCat.ofHom ψ.hom) = w := by rw [CommRingCat.ofHom_hom, hψw]
    calc w ≫ g i = Spec.map (CommRingCat.ofHom ψ.hom) ≫ g i := by rw [e]
      _ = η D (Spec.map (CommRingCat.ofHom ψ.hom) ≫ 𝒰.f i) hw' := hnat.symm
      _ = η D (w ≫ 𝒰.f i) hw := ηcongr D _ _ hw' hw (by rw [e])

  have hcompat : ∀ i j : 𝒰.I₀,
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    intro i j
    let 𝒱 := (pullback (𝒰.f i) (𝒰.f j)).affineOpenCover
    refine 𝒱.openCover.hom_ext _ _ fun k => ?_
    change 𝒱.f k ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = 𝒱.f k ≫ pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j
    obtain ⟨instk, hk⟩ := mkAlg (𝒱.X k) ((𝒱.f k ≫ pullback.fst (𝒰.f i) (𝒰.f j)) ≫ 𝒰.f i)
    letI := instk
    have hk' : ((𝒱.f k ≫ pullback.snd (𝒰.f i) (𝒰.f j)) ≫ 𝒰.f j) ≫ fZ =
        Spec.map (CommRingCat.ofHom (algebraMap R (𝒱.X k))) := by
      rw [← hk]; simp only [Category.assoc, pullback.condition_assoc]
    rw [← Category.assoc, ← Category.assoc, @key i (𝒱.X k) _ instk _ hk, @key j (𝒱.X k) _ instk _ hk']
    apply @ηcongr (𝒱.X k) _ instk
    rw [Category.assoc, Category.assoc, pullback.condition]
  let u : Z ⟶ Y := 𝒰.openCover.glueMorphisms g hcompat
  have hu : ∀ i, 𝒰.f i ≫ u = g i := fun i => 𝒰.openCover.ι_glueMorphisms g hcompat i

  have hpt : ∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z)
      (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))), z ≫ u = η C z hz := by
    intro C _ _ z hz

    have loc : ∀ p : PrimeSpectrum C, ∃ (c : C) (i : 𝒰.I₀), c ∉ p.asIdeal ∧
        ∀ q : PrimeSpectrum C, c ∉ q.asIdeal → z.base q ∈ Set.range (𝒰.f i).base := by
      intro p
      obtain ⟨i, y, hy⟩ := 𝒰.openCover.exists_eq (z.base p)
      have hO : IsOpen (z.base ⁻¹' Set.range (𝒰.f i).base) :=
        (𝒰.f i).isOpenEmbedding.isOpen_range.preimage z.continuous
      have hpO : p ∈ z.base ⁻¹' Set.range (𝒰.f i).base := ⟨y, hy⟩
      obtain ⟨_, ⟨c, rfl⟩, hpc, hcO⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpO hO
      exact ⟨c, i, hpc, fun q hq => hcO hq⟩
    choose c idx hc hrange using loc
    have hspan : Ideal.span (Set.range c) = ⊤ := by
      by_contra h
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
      exact hc ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨⟨m, hm.isPrime⟩, rfl⟩))
    let 𝒲 := Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of C) c hspan
    refine 𝒲.openCover.hom_ext _ _ fun p => ?_
    change Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away (c p)))) ≫ z ≫ u =
      Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away (c p)))) ≫ η C z hz
    let A : Type u := Localization.Away (c p)
    let zp : Spec (CommRingCat.of A) ⟶ Z := Spec.map (CommRingCat.ofHom (algebraMap C A)) ≫ z
    have hzp_range : Set.range zp.base ⊆ Set.range (𝒰.f (idx p)).base := by
      rintro _ ⟨r, rfl⟩
      change z.base ((Spec.map (CommRingCat.ofHom (algebraMap C A))).base r) ∈ _
      apply hrange p
      change algebraMap C A (c p) ∉ r.asIdeal
      exact fun hmem => r.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
        (IsLocalization.Away.algebraMap_isUnit (c p)))
    let w : Spec (CommRingCat.of A) ⟶ Spec (𝒰.X (idx p)) := IsOpenImmersion.lift (𝒰.f (idx p)) zp hzp_range
    have hw : w ≫ 𝒰.f (idx p) = zp := IsOpenImmersion.lift_fac _ _ _
    have halg : (algebraMap C A).comp (algebraMap R C) = algebraMap R A :=
      (IsScalarTower.algebraMap_eq R C A).symm
    have hzp : zp ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R A)) := over_comp C A _ halg z hz
    have hwz : (w ≫ 𝒰.f (idx p)) ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by rw [hw]; exact hzp
    calc Spec.map (CommRingCat.ofHom (algebraMap C A)) ≫ z ≫ u
        = w ≫ 𝒰.f (idx p) ≫ u := by rw [← Category.assoc]; change zp ≫ u = _; rw [← hw, Category.assoc]
      _ = w ≫ g (idx p) := by rw [hu]
      _ = η A (w ≫ 𝒰.f (idx p)) hwz := key (idx p) A w hwz
      _ = η A zp hzp := ηcongr A _ _ hwz hzp hw
      _ = Spec.map (CommRingCat.ofHom (algebraMap C A)) ≫ η C z hz := nat' C A (algebraMap C A) halg z hz hzp

  refine ⟨u, ?_, hpt, ?_⟩
  · refine 𝒰.openCover.hom_ext _ _ fun i => ?_
    change 𝒰.f i ≫ u ≫ fY = 𝒰.f i ≫ fZ
    rw [← Category.assoc, hu i, hzI i]
    exact @hη_over (𝒰.X i) _ (inst i) (𝒰.f i) (hzI i)
  · intro v hv
    refine 𝒰.openCover.hom_ext _ _ fun i => ?_
    change 𝒰.f i ≫ v = 𝒰.f i ≫ u
    rw [@hv (𝒰.X i) _ (inst i) (𝒰.f i) (hzI i), hu i]
end S_AlgebraicGeometry_Scheme_existsUnique_hom_spec_comp_eq_of_natural
end FermatProofs
end
section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.existsUnique_hom_spec_comp_eq_of_natural
    {R : Type u} [CommRing R] {Z Y : Scheme.{u}}
    (fZ : Z ⟶ Spec (CommRingCat.of R)) (fY : Y ⟶ Spec (CommRingCat.of R))

    (η : ∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z),
      z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C)) → (Spec (CommRingCat.of C) ⟶ Y))

    (hη_over : ∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z)
      (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))),
      η C z hz ≫ fY = Spec.map (CommRingCat.ofHom (algebraMap R C)))

    (hη_nat : ∀ (C C' : Type u) [CommRing C] [Algebra R C] [CommRing C'] [Algebra R C'] (φ : C →ₐ[R] C')
      (z : Spec (CommRingCat.of C) ⟶ Z) (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C)))
      (hz' : (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ z) ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C'))),
      η C' (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ z) hz' = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ η C z hz) :
    ∃ u : Z ⟶ Y, u ≫ fY = fZ ∧
      (∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z)
        (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))), z ≫ u = η C z hz) ∧
      ∀ v : Z ⟶ Y,
        (∀ (C : Type u) [CommRing C] [Algebra R C] (z : Spec (CommRingCat.of C) ⟶ Z)
          (hz : z ≫ fZ = Spec.map (CommRingCat.ofHom (algebraMap R C))), z ≫ v = η C z hz) → v = u := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_existsUnique_hom_spec_comp_eq_of_natural.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_aut_comp_pt_eq_and_comp_eq_of_isFineModuli_of_galois_of_isPullback
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

namespace D2GaloisActionAux

variable {g d n : ℕ} {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
  {B : Type} [CommRing B] {M' : Scheme.{0}} {πM' : M' ⟶ Spec (CommRingCat.of B)}
  {pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM'}

theorem pt_congr {S : Type} [CommRing S] {s₀ s₁ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)} (e : s₀ = s₁)
    (X : PolarisedAbelianScheme.Satisfying g d n Q S) : (pt' S s₀ X).1 = (pt' S s₁ X).1 := by
  subst e; rfl

theorem exists_isPullback
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : PolarisedAbelianScheme.Satisfying g d n Q S) :
    ∃ X' : PolarisedAbelianScheme.Satisfying g d n Q S', PolarisedAbelianScheme.Satisfying.IsPullback φ X X' := by
  obtain ⟨u', hu'⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback_univ φ X.val
  exact ⟨⟨u', property_baseChange φ X.val u' hu' X.prop⟩, hu'⟩

theorem pt_eq_of_pt_eq (hM' : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M' πM' pt')
    {S : Type} [CommRing S] {s₀ s₁ s₂ s₃ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)}
    (X₀ X₁ : PolarisedAbelianScheme.Satisfying g d n Q S) (e : s₀ = s₁)
    (h : (pt' S s₀ X₀).1 = (pt' S s₁ X₁).1) (e' : s₂ = s₃) :
    (pt' S s₂ X₀).1 = (pt' S s₃ X₁).1 := by
  subst e e'
  have hiso : PolarisedAbelianScheme.Satisfying.Iso X₀ X₁ := hM'.pt_injective S s₀ X₀ X₁ (Subtype.ext h)
  rw [hM'.pt_iso S s₂ X₀ X₁ hiso]

theorem comp_pt_eq (hM' : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M' πM' pt')
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (s s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
    (s' s₂' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B))
    (hs' : Spec.map (CommRingCat.ofHom φ) ≫ s = s') (hs₂' : Spec.map (CommRingCat.ofHom φ) ≫ s₂ = s₂')
    (X : PolarisedAbelianScheme.Satisfying g d n Q S) (X' : PolarisedAbelianScheme.Satisfying g d n Q S')
    (h : (pt' S' s' X').1 = Spec.map (CommRingCat.ofHom φ) ≫ (pt' S s X).1) :
    (pt' S' s₂' X').1 = Spec.map (CommRingCat.ofHom φ) ≫ (pt' S s₂ X).1 := by
  obtain ⟨X'', hX''⟩ := exists_isPullback property_baseChange φ X
  have h1 := hM'.pt_pullback S S' φ s s' hs' X X'' hX''
  have hiso : PolarisedAbelianScheme.Satisfying.Iso X' X'' :=
    hM'.pt_injective S' s' X' X'' (Subtype.ext (h.trans h1.symm))
  rw [hM'.pt_iso S' s₂' X' X'' hiso]
  exact hM'.pt_pullback S S' φ s₂ s₂' hs₂' X X'' hX''

theorem exists_twist (hM' : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M' πM' pt')
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (t : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B)) :
    ∃ u : M' ⟶ M', u ≫ πM' = πM' ≫ t ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (X : PolarisedAbelianScheme.Satisfying g d n Q S), (pt' S s X).1 ≫ u = (pt' S (s ≫ t) X).1) ∧
      ∀ v : M' ⟶ M',
        (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X : PolarisedAbelianScheme.Satisfying g d n Q S), (pt' S s X).1 ≫ v = (pt' S (s ≫ t) X).1) → v = u := by
  classical
  have hrep0 : ∀ (C : Type) [CommRing C] (z : Spec (CommRingCat.of C) ⟶ M'),
      ∃ X : PolarisedAbelianScheme.Satisfying g d n Q C, (pt' C (z ≫ πM') X).1 = z := by
    intro C _ z
    obtain ⟨X, hX⟩ := hM'.pt_surjective C (z ≫ πM') ⟨z, rfl⟩
    exact ⟨X, by rw [hX]⟩
  choose rep hrep using hrep0
  obtain ⟨u, hu_over, fixerSolution_pt, hu_uniq⟩ :=
    AlgebraicGeometry.Scheme.existsUnique_hom_spec_comp_eq_of_natural (R := B) (πM' ≫ t) πM'
      (fun C _ _ z _ => (pt' C ((z ≫ πM') ≫ t) (rep C z)).1)
      (fun C _ _ z hz => by
        rw [(pt' C ((z ≫ πM') ≫ t) (rep C z)).2, Category.assoc]
        exact hz)
      (fun C C' _ _ _ _ φ z hz hz' =>
        comp_pt_eq hM' property_baseChange φ.toRingHom (z ≫ πM') ((z ≫ πM') ≫ t)
          ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ z) ≫ πM')
          (((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ z) ≫ πM') ≫ t)
          (by simp only [Category.assoc]) (by simp only [Category.assoc])
          (rep C z) (rep C' (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ z))
          (by rw [hrep, hrep]))
  refine ⟨u, hu_over, ?_, ?_⟩
  · intro S _ s X
    letI : Algebra B S := (Spec.preimage (s ≫ t)).hom.toAlgebra
    have halg : Spec.map (CommRingCat.ofHom (algebraMap B S)) = s ≫ t := by
      show Spec.map (CommRingCat.ofHom (Spec.preimage (s ≫ t)).hom) = s ≫ t
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    have hz : (pt' S s X).1 ≫ (πM' ≫ t) = Spec.map (CommRingCat.ofHom (algebraMap B S)) := by
      rw [halg, ← Category.assoc, (pt' S s X).2]
    rw [fixerSolution_pt S (pt' S s X).1 hz]
    exact pt_eq_of_pt_eq hM' (rep S (pt' S s X).1) X (pt' S s X).2 (hrep S (pt' S s X).1) (by rw [(pt' S s X).2])
  · intro v hv
    refine hu_uniq v ?_
    intro C _ _ z hz
    have := hv C (z ≫ πM') (rep C z)
    rw [hrep C z] at this
    exact this

end D2GaloisActionAux

open D2GaloisActionAux in

theorem solution
    (g d n : ℕ) (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (𝒪 : Type) [CommRing 𝒪] (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪']
    (G : Type) [Group G] [Finite G] (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪'))

    (hgal : ∀ (S : Type) [CommRing S] (s₁ s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
      s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) = s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) →
      ∃ (k : ℕ) (r : Fin k → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ i : Fin k, ∃ σ : G,
        Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s₂ =
          Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s₁ ≫
            Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')))
    (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of 𝒪'))
    (pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM')
    (hM' : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M' πM' pt') :
    ∃ ρ : G → (M' ≅ M'),
      (ρ 1).hom = 𝟙 M' ∧ (∀ σ σ' : G, (ρ (σ * σ')).hom = (ρ σ).hom ≫ (ρ σ').hom) ∧
      (∀ σ : G, (ρ σ).hom ≫ πM' = πM' ≫ Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪'))) ∧
      (∀ (σ : G) (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪'))
        (X : PolarisedAbelianScheme.Satisfying g d n Q S),
        (pt' S s X).1 ≫ (ρ σ).hom = (pt' S (s ≫ Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪'))) X).1) ∧
      (∀ (M : Scheme.{0}) (q : M' ⟶ M), (∀ σ : G, (ρ σ).hom ≫ q = q) →
        ∀ (S : Type) [CommRing S] (s₁ s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
          s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) = s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) →
          ∀ X : PolarisedAbelianScheme.Satisfying g d n Q S, (pt' S s₁ X).1 ≫ q = (pt' S s₂ X).1 ≫ q) := by
  classical

  have key := fun σ : G =>
    D2GaloisActionAux.exists_twist hM' property_baseChange (Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')))
  choose ρh hρπ hρpt hρuniq using key

  have ht1 : Spec.map (CommRingCat.ofHom ((τ 1 : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')) = 𝟙 _ := by
    have : ((τ 1 : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪') = RingHom.id 𝒪' := by
      rw [map_one]; exact RingHom.ext fun _ => rfl
    rw [this, CommRingCat.ofHom_id, Spec.map_id]
  have htmul : ∀ σ σ' : G, Spec.map (CommRingCat.ofHom ((τ (σ * σ') : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')) =
      Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')) ≫
        Spec.map (CommRingCat.ofHom ((τ σ' : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')) := by
    intro σ σ'
    have : ((τ (σ * σ') : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪') =
        ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪').comp ((τ σ' : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪') := by
      rw [map_mul]; exact RingHom.ext fun _ => rfl
    rw [this, CommRingCat.ofHom_comp, Spec.map_comp]
  have hone : ρh 1 = 𝟙 M' := by
    symm
    refine hρuniq 1 (𝟙 M') fun S _ s X => ?_
    rw [Category.comp_id]
    exact D2GaloisActionAux.pt_congr (by rw [ht1, Category.comp_id]) X
  have hmul : ∀ σ σ' : G, ρh (σ * σ') = ρh σ ≫ ρh σ' := by
    intro σ σ'
    symm
    refine hρuniq (σ * σ') (ρh σ ≫ ρh σ') fun S _ s X => ?_
    rw [← Category.assoc, hρpt σ S s X, hρpt σ' S _ X]
    exact D2GaloisActionAux.pt_congr (by rw [htmul, Category.assoc]) X
  let ρ : G → (M' ≅ M') := fun σ =>
    { hom := ρh σ
      inv := ρh σ⁻¹
      hom_inv_id := by rw [← hmul, mul_inv_cancel, hone]
      inv_hom_id := by rw [← hmul, inv_mul_cancel, hone] }
  refine ⟨ρ, hone, hmul, hρπ, fun σ S _ s X => hρpt σ S s X, ?_⟩
  intro M q hq S _ s₁ s₂ h12 X
  obtain ⟨k, r, hr, hloc⟩ := hgal S s₁ s₂ h12
  refine Scheme.Cover.hom_ext
    (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of S) r hr).openCover _ _ fun i => ?_
  obtain ⟨σ, hσ⟩ := hloc i
  obtain ⟨Xi, hXi⟩ := D2GaloisActionAux.exists_isPullback property_baseChange (algebraMap S (Localization.Away (r i))) X
  have hpb := fun s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪') =>
    hM'.pt_pullback S (Localization.Away (r i)) (algebraMap S (Localization.Away (r i))) s _ rfl X Xi hXi
  change Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ (pt' S s₁ X).1 ≫ q =
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ (pt' S s₂ X).1 ≫ q
  calc Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ (pt' S s₁ X).1 ≫ q
      = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ (pt' S s₁ X).1 ≫ (ρ σ).hom ≫ q := by
        rw [hq σ]
    _ = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫
          (pt' S (s₁ ≫ Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪'))) X).1 ≫ q := by
        rw [← Category.assoc (pt' S s₁ X).1, hρpt σ S s₁ X]
    _ = (pt' (Localization.Away (r i)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫
          s₁ ≫ Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪'))) Xi).1 ≫ q := by
        rw [← Category.assoc, ← hpb]
    _ = (pt' (Localization.Away (r i)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫
          s₂) Xi).1 ≫ q := by
        rw [D2GaloisActionAux.pt_congr hσ.symm Xi]
    _ = Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ (pt' S s₂ X).1 ≫ q := by
        rw [hpb, Category.assoc]
end S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_aut_comp_pt_eq_and_comp_eq_of_isFineModuli_of_galois_of_isPullback
end FermatProofs
end
section
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_aut_comp_pt_eq_and_comp_eq_of_isFineModuli_of_galois_of_isPullback
    (g d n : ℕ) (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (𝒪 : Type) [CommRing 𝒪] (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪']
    (G : Type) [Group G] [Finite G] (τ : G →* (𝒪' ≃ₐ[𝒪] 𝒪'))

    (hgal : ∀ (S : Type) [CommRing S] (s₁ s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
      s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) = s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) →
      ∃ (k : ℕ) (r : Fin k → S), Ideal.span (Set.range r) = ⊤ ∧ ∀ i : Fin k, ∃ σ : G,
        Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s₂ =
          Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (r i)))) ≫ s₁ ≫
            Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪')))
    (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of 𝒪'))
    (pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM')
    (hM' : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M' πM' pt') :
    ∃ ρ : G → (M' ≅ M'),
      (ρ 1).hom = 𝟙 M' ∧ (∀ σ σ' : G, (ρ (σ * σ')).hom = (ρ σ).hom ≫ (ρ σ').hom) ∧
      (∀ σ : G, (ρ σ).hom ≫ πM' = πM' ≫ Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪'))) ∧
      (∀ (σ : G) (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪'))
        (X : PolarisedAbelianScheme.Satisfying g d n Q S),
        (pt' S s X).1 ≫ (ρ σ).hom = (pt' S (s ≫ Spec.map (CommRingCat.ofHom ((τ σ : 𝒪' ≃ₐ[𝒪] 𝒪') : 𝒪' →+* 𝒪'))) X).1) ∧
      (∀ (M : Scheme.{0}) (q : M' ⟶ M), (∀ σ : G, (ρ σ).hom ≫ q = q) →
        ∀ (S : Type) [CommRing S] (s₁ s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
          s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) = s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) →
          ∀ X : PolarisedAbelianScheme.Satisfying g d n Q S, (pt' S s₁ X).1 ≫ q = (pt' S s₂ X).1 ≫ q) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_aut_comp_pt_eq_and_comp_eq_of_isFineModuli_of_galois_of_isPullback.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isPullback_refl_comp_cancel_iso_symm_trans

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

noncomputable section

namespace PolarisedPullbackCalculus

variable {g d n : ℕ}

theorem specMap_id (S : Type u) [CommRing S] :
    Spec.map (CommRingCat.ofHom (RingHom.id S)) = 𝟙 (Spec (CommRingCat.of S)) := by
  rw [CommRingCat.ofHom_id]; exact Spec.map_id _

theorem mul_val_congr {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {T : Scheme.{u}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)} (ht : t₁ = t₂) (P₁ Q₁ : SchemeHomOver t₁ f)
    (P₂ Q₂ : SchemeHomOver t₂ f) (hP : P₁.1 = P₂.1) (hQ : Q₁.1 = Q₂.1) :
    (L.mul t₁ P₁ Q₁).1 = (L.mul t₂ P₂ Q₂).1 := by
  subst ht
  cases Subtype.ext hP
  cases Subtype.ext hQ
  rfl

theorem isPullback_refl (S : Type u) [CommRing S] (u : PolarisedAbelianScheme g d n S) :
    PolarisedAbelianScheme.IsPullback (RingHom.id S) u u := by
  have hsq : IsPullback (𝟙 u.A) u.f u.f (Spec.map (CommRingCat.ofHom (RingHom.id S))) := by
    rw [specMap_id]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  refine ⟨𝟙 _, hsq, ?_, ?_, ?_⟩
  · intro T t P Q
    rw [Category.comp_id]
    apply mul_val_congr u.L
    · rw [specMap_id, Category.comp_id]
    · simp
    · simp
  · intro i
    rw [specMap_id, Category.comp_id, Category.id_comp]
  · exact ⟨(Scheme.Modules.pullbackId u.A).app u.pol⟩

theorem specMap_comp {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'') :
    Spec.map (CommRingCat.ofHom (ψ.comp φ)) = Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

noncomputable def polComp {A A' A'' : Scheme.{u}} (g : A' ⟶ A) (g' : A'' ⟶ A') (M : A.Modules) (M' : A'.Modules) (M'' : A''.Modules)
    (e : (Scheme.Modules.pullback g).obj M ≅ M') (e' : (Scheme.Modules.pullback g').obj M' ≅ M'') :
    (Scheme.Modules.pullback (g' ≫ g)).obj M ≅ M'' :=
  ((Scheme.Modules.pullbackComp g' g).app M).symm ≪≫ (Scheme.Modules.pullback g').mapIso e ≪≫ e'

theorem isPullback_comp {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S')
    (ψ : S' →+* S'') (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
    (u'' : PolarisedAbelianScheme g d n S'')
    (h : PolarisedAbelianScheme.IsPullback φ u u') (h' : PolarisedAbelianScheme.IsPullback ψ u' u'') :
    PolarisedAbelianScheme.IsPullback (ψ.comp φ) u u'' := by
  obtain ⟨g₁, hg, hmul, hP, ⟨epol⟩⟩ := h
  obtain ⟨g', hg', hmul', hP', ⟨epol'⟩⟩ := h'
  have hsq : IsPullback (g' ≫ g₁) u''.f u.f (Spec.map (CommRingCat.ofHom (ψ.comp φ))) := by
    rw [specMap_comp]
    exact hg'.paste_horiz hg
  refine ⟨g' ≫ g₁, hsq, ?_, ?_, ⟨polComp g₁ g' _ _ _ epol epol'⟩⟩
  · intro T t P Q
    rw [← Category.assoc, hmul' t P Q, hmul]
    apply mul_val_congr u.L
    · rw [specMap_comp, Category.assoc]
    · simp
    · simp
  · intro i
    rw [← Category.assoc, hP', Category.assoc, hP, ← Category.assoc, ← specMap_comp]

theorem isPullback_cancel {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S')
    (ψ : S' →+* S'') (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
    (u'' : PolarisedAbelianScheme g d n S'')
    (h : PolarisedAbelianScheme.IsPullback φ u u')
    (h'' : PolarisedAbelianScheme.IsPullback (ψ.comp φ) u u'') :
    PolarisedAbelianScheme.IsPullback ψ u' u'' := by
  obtain ⟨g₁, hg, hmul, hP, ⟨epol⟩⟩ := h
  obtain ⟨g₂, hg₂, hmul₂, hP₂, ⟨epol₂⟩⟩ := h''
  have hcond : g₂ ≫ u.f = (u''.f ≫ Spec.map (CommRingCat.ofHom ψ)) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [hg₂.w, specMap_comp, Category.assoc]
  let G : u''.A ⟶ u'.A := hg.lift g₂ (u''.f ≫ Spec.map (CommRingCat.ofHom ψ)) hcond
  have hGg : G ≫ g₁ = g₂ := hg.lift_fst _ _ _
  have hGf : G ≫ u'.f = u''.f ≫ Spec.map (CommRingCat.ofHom ψ) := hg.lift_snd _ _ _
  have hGpb : IsPullback G u''.f u'.f (Spec.map (CommRingCat.ofHom ψ)) := by
    refine IsPullback.of_right ?_ hGf hg
    rw [hGg, ← specMap_comp]
    exact hg₂
  have hFiltration_mul_mem : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of S'')) (P₀ Q₀ : SchemeHomOver t' u''.f),
      (u''.L.mul t' P₀ Q₀).1 ≫ G =
        (u'.L.mul (t' ≫ Spec.map (CommRingCat.ofHom ψ))
          ⟨P₀.1 ≫ G, by rw [Category.assoc, hGpb.w, ← Category.assoc, P₀.2]⟩
          ⟨Q₀.1 ≫ G, by rw [Category.assoc, hGpb.w, ← Category.assoc, Q₀.2]⟩).1 := by
    intro T t' P₀ Q₀
    apply hg.hom_ext
    · rw [Category.assoc, hGg, hmul₂ t' P₀ Q₀, hmul]
      apply mul_val_congr u.L
      · rw [Category.assoc, specMap_comp]
      · simp only [Category.assoc, hGg]
      · simp only [Category.assoc, hGg]
    · rw [(u'.L.mul _ _ _).2, Category.assoc ((u''.L.mul t' P₀ Q₀).1) G u'.f, hGf, ← Category.assoc,
        (u''.L.mul t' P₀ Q₀).2]
  have epolG : (Scheme.Modules.pullback G).obj u'.pol ≅ u''.pol :=
    (Scheme.Modules.pullback G).mapIso epol.symm ≪≫ ((Scheme.Modules.pullbackComp G g₁).app u.pol) ≪≫
      (Scheme.Modules.pullbackCongr hGg).app u.pol ≪≫ epol₂
  refine ⟨G, hGpb, hFiltration_mul_mem, ?_, ⟨epolG⟩⟩
  intro i
  apply hg.hom_ext
  · rw [Category.assoc, hGg, hP₂, Category.assoc, hP, ← Category.assoc, ← specMap_comp]
  · rw [Category.assoc, hGf, ← Category.assoc, (u''.P i).2, Category.assoc, (u'.P i).2, Category.id_comp,
      Category.comp_id]

noncomputable def restrictPolIso {S : Type u} [CommRing S] {A A' : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    {f' : A' ⟶ Spec (CommRingCat.of S)} (k : A' ⟶ A) (hk : k ≫ f = f') (U : (Spec (CommRingCat.of S)).Opens)
    (M M' : A.Modules)
    (e : (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M') :
    (Scheme.Modules.pullback (f' ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback k).obj M) ≅
      (Scheme.Modules.pullback (f' ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback k).obj M') := by
  have hle : f' ⁻¹ᵁ U ≤ k ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, hk]
  let r := k.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ U) hle
  have hr : r ≫ (f ⁻¹ᵁ U).ι = (f' ⁻¹ᵁ U).ι ≫ k := Scheme.Hom.resLE_comp_ι _ _
  refine ((Scheme.Modules.pullbackComp (f' ⁻¹ᵁ U).ι k).app M) ≪≫
    (Scheme.Modules.pullbackCongr hr.symm).app M ≪≫ ((Scheme.Modules.pullbackComp r (f ⁻¹ᵁ U).ι).app M).symm ≪≫
    (Scheme.Modules.pullback r).mapIso e ≪≫ ((Scheme.Modules.pullbackComp r (f ⁻¹ᵁ U).ι).app M') ≪≫
    (Scheme.Modules.pullbackCongr hr).app M' ≪≫ ((Scheme.Modules.pullbackComp (f' ⁻¹ᵁ U).ι k).app M').symm

noncomputable def shrinkPolIso {S : Type u} [CommRing S] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    {U U' : (Spec (CommRingCat.of S)).Opens} (hU : U' ≤ U) (M M' : A.Modules)
    (e : (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M') :
    (Scheme.Modules.pullback (f ⁻¹ᵁ U').ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U').ι).obj M' := by
  have hle : f ⁻¹ᵁ U' ≤ f ⁻¹ᵁ U := f.preimage_mono hU
  have hι : A.homOfLE hle ≫ (f ⁻¹ᵁ U).ι = (f ⁻¹ᵁ U').ι := Scheme.homOfLE_ι _ _
  refine (Scheme.Modules.pullbackCongr hι.symm).app M ≪≫ ((Scheme.Modules.pullbackComp _ _).app M).symm ≪≫
    (Scheme.Modules.pullback (A.homOfLE hle)).mapIso e ≪≫ ((Scheme.Modules.pullbackComp _ _).app M') ≪≫
    (Scheme.Modules.pullbackCongr hι).app M'

theorem isPullback_id_of_isPullback_of_isPullback {S S' : Type u} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (u'₁ u'₂ : PolarisedAbelianScheme g d n S')
    (h₁ : PolarisedAbelianScheme.IsPullback φ u u'₁) (h₂ : PolarisedAbelianScheme.IsPullback φ u u'₂) :
    PolarisedAbelianScheme.IsPullback (RingHom.id S') u'₁ u'₂ :=
  isPullback_cancel φ (RingHom.id S') u u'₁ u'₂ h₁ (by simpa using h₂)

theorem iso_of_isPullback_id {S : Type u} [CommRing S] (u u' : PolarisedAbelianScheme g d n S)
    (h : PolarisedAbelianScheme.IsPullback (RingHom.id S) u u') : PolarisedAbelianScheme.Iso u u' := by
  obtain ⟨gA, hg, hmul, hP, ⟨epol⟩⟩ := h
  rw [specMap_id] at hg hP
  haveI : IsIso gA := IsPullback.isIso_fst_of_isIso hg
  have hw : gA ≫ u.f = u'.f := by simpa using hg.w
  let e : u.A ≅ u'.A := (asIso gA).symm
  have he : e.hom ≫ u'.f = u.f := by
    simp only [e, Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, hw]
  have hmul' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t u'.f),
      (u'.L.mul t x y).1 ≫ gA = (u.L.mul t ⟨x.1 ≫ gA, by rw [Category.assoc, hw]; exact x.2⟩
        ⟨y.1 ≫ gA, by rw [Category.assoc, hw]; exact y.2⟩).1 := by
    intro T t x y
    rw [hmul t x y]
    apply mul_val_congr u.L
    · rw [specMap_id, Category.comp_id]
    · rfl
    · rfl
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro T t x y
    have hx : (x.1 ≫ e.hom) ≫ gA = x.1 := by simp [e]
    have hy : (y.1 ≫ e.hom) ≫ gA = y.1 := by simp [e]
    have key := hmul' t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩ ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩
    have key' : (u'.L.mul t ⟨x.1 ≫ e.hom, by rw [Category.assoc, he]; exact x.2⟩
        ⟨y.1 ≫ e.hom, by rw [Category.assoc, he]; exact y.2⟩).1 ≫ gA = (u.L.mul t x y).1 := by
      rw [key]
      apply mul_val_congr u.L rfl
      · exact hx
      · exact hy
    rw [← key']
    simp [e]
  · intro i
    have hPi := hP i
    rw [Category.id_comp] at hPi
    rw [← hPi]
    simp [e]
  · intro p
    refine ⟨⊤, trivial, ⟨?_⟩⟩
    have eglob : (Scheme.Modules.pullback e.hom).obj u'.pol ≅ u.pol :=
      (Scheme.Modules.pullback e.hom).mapIso epol.symm ≪≫ (Scheme.Modules.pullbackComp e.hom gA).app u.pol ≪≫
        (Scheme.Modules.pullbackCongr (by simp [e] : e.hom ≫ gA = 𝟙 _)).app u.pol ≪≫
        (Scheme.Modules.pullbackId u.A).app u.pol
    exact (Scheme.Modules.pullback (u.f ⁻¹ᵁ ⊤).ι).mapIso eglob

theorem iso_refl {S : Type u} [CommRing S] (u : PolarisedAbelianScheme g d n S) : PolarisedAbelianScheme.Iso u u :=
  iso_of_isPullback_id u u (isPullback_refl S u)

theorem iso_symm {S : Type u} [CommRing S] (u u' : PolarisedAbelianScheme g d n S) (h : PolarisedAbelianScheme.Iso u u') :
    PolarisedAbelianScheme.Iso u' u := by
  obtain ⟨e, he, hmul, hP, polarization_condition⟩ := h
  have he' : e.inv ≫ u.f = u'.f := by rw [Iso.inv_comp_eq, he]
  refine ⟨e.symm, he', ?_, ?_, ?_⟩
  · intro T t x y
    have key := hmul t ⟨x.1 ≫ e.symm.hom, by rw [Category.assoc]; erw [he']; exact x.2⟩
      ⟨y.1 ≫ e.symm.hom, by rw [Category.assoc]; erw [he']; exact y.2⟩
    have key' : (u.L.mul t ⟨x.1 ≫ e.symm.hom, by rw [Category.assoc]; erw [he']; exact x.2⟩
        ⟨y.1 ≫ e.symm.hom, by rw [Category.assoc]; erw [he']; exact y.2⟩).1 ≫ e.hom = (u'.L.mul t x y).1 := by
      rw [key]
      apply mul_val_congr u'.L rfl <;> simp
    calc (u'.L.mul t x y).1 ≫ e.symm.hom
        = ((u.L.mul t ⟨x.1 ≫ e.symm.hom, by rw [Category.assoc]; erw [he']; exact x.2⟩
            ⟨y.1 ≫ e.symm.hom, by rw [Category.assoc]; erw [he']; exact y.2⟩).1 ≫ e.hom) ≫ e.symm.hom := by rw [key']
      _ = _ := by simp
  · intro i
    rw [Iso.symm_hom, ← hP i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro p
    obtain ⟨U, hpU, ⟨eU⟩⟩ := polarization_condition p
    refine ⟨U, hpU, ⟨?_⟩⟩

    have r := restrictPolIso e.inv he' U _ _ eU
    refine ?_ ≪≫ r.symm ≪≫ ?_
    ·
      exact Iso.refl _
    · refine ((Scheme.Modules.pullback (u'.f ⁻¹ᵁ U).ι).mapIso ?_)
      exact ((Scheme.Modules.pullbackComp e.inv e.hom).app u'.pol) ≪≫
        (Scheme.Modules.pullbackCongr e.inv_hom_id).app u'.pol ≪≫ (Scheme.Modules.pullbackId u'.A).app u'.pol

theorem iso_trans {S : Type u} [CommRing S] (u u' u'' : PolarisedAbelianScheme g d n S)
    (h : PolarisedAbelianScheme.Iso u u') (h' : PolarisedAbelianScheme.Iso u' u'') : PolarisedAbelianScheme.Iso u u'' := by
  obtain ⟨e, he, hmul, hP, polarization_condition⟩ := h
  obtain ⟨e', he', hmul', hP', hpol'⟩ := h'
  have hee' : (e ≪≫ e').hom ≫ u''.f = u.f := by rw [Iso.trans_hom, Category.assoc, he', he]
  refine ⟨e ≪≫ e', hee', ?_, ?_, ?_⟩
  · intro T t x y
    calc (u.L.mul t x y).1 ≫ (e ≪≫ e').hom = ((u.L.mul t x y).1 ≫ e.hom) ≫ e'.hom := by simp
      _ = _ := by
        rw [hmul t x y, hmul']
        apply mul_val_congr u''.L rfl <;> simp
  · intro i
    rw [Iso.trans_hom, ← Category.assoc, hP i, hP' i]
  · intro p
    obtain ⟨U, hpU, ⟨eU⟩⟩ := polarization_condition p
    obtain ⟨U', hpU', ⟨eU'⟩⟩ := hpol' p
    refine ⟨U ⊓ U', ⟨hpU, hpU'⟩, ⟨?_⟩⟩
    have a := shrinkPolIso (f := u.f) (inf_le_left : U ⊓ U' ≤ U) _ _ eU
    have b := shrinkPolIso (f := u'.f) (inf_le_right : U ⊓ U' ≤ U') _ _ eU'
    have b' := restrictPolIso e.hom he (U ⊓ U') _ _ b
    refine ?_ ≪≫ b' ≪≫ a
    refine (Scheme.Modules.pullback (u.f ⁻¹ᵁ (U ⊓ U')).ι).mapIso ?_
    exact ((Scheme.Modules.pullbackComp e.hom e'.hom).app u''.pol).symm

end PolarisedPullbackCalculus

end

open PolarisedPullbackCalculus in
theorem solution (g d n : ℕ) :
    (∀ (S : Type u) [CommRing S] (u : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.IsPullback (RingHom.id S) u u) ∧
    (∀ (S S' S'' : Type u) [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
        (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
        (u'' : PolarisedAbelianScheme g d n S''),
        PolarisedAbelianScheme.IsPullback φ u u' → PolarisedAbelianScheme.IsPullback ψ u' u'' →
          PolarisedAbelianScheme.IsPullback (ψ.comp φ) u u'') ∧
    (∀ (S S' S'' : Type u) [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
        (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
        (u'' : PolarisedAbelianScheme g d n S''),
        PolarisedAbelianScheme.IsPullback φ u u' → PolarisedAbelianScheme.IsPullback (ψ.comp φ) u u'' →
          PolarisedAbelianScheme.IsPullback ψ u' u'') ∧
    (∀ (S S' : Type u) [CommRing S] [CommRing S'] (φ : S →+* S')
        (u : PolarisedAbelianScheme g d n S) (u'₁ u'₂ : PolarisedAbelianScheme g d n S'),
        PolarisedAbelianScheme.IsPullback φ u u'₁ → PolarisedAbelianScheme.IsPullback φ u u'₂ →
          PolarisedAbelianScheme.IsPullback (RingHom.id S') u'₁ u'₂) ∧
    (∀ (S : Type u) [CommRing S] (u u' : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.IsPullback (RingHom.id S) u u' → PolarisedAbelianScheme.Iso u u') ∧
    (∀ (S : Type u) [CommRing S] (u : PolarisedAbelianScheme g d n S), PolarisedAbelianScheme.Iso u u) ∧
    (∀ (S : Type u) [CommRing S] (u u' : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.Iso u u' → PolarisedAbelianScheme.Iso u' u) ∧
    (∀ (S : Type u) [CommRing S] (u u' u'' : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.Iso u u' → PolarisedAbelianScheme.Iso u' u'' → PolarisedAbelianScheme.Iso u u'') :=
  ⟨fun S _ u => isPullback_refl S u,
   fun _ _ _ _ _ _ φ ψ u u' u'' h h' => isPullback_comp φ ψ u u' u'' h h',
   fun _ _ _ _ _ _ φ ψ u u' u'' h h'' => isPullback_cancel φ ψ u u' u'' h h'',
   fun _ _ _ _ φ u u'₁ u'₂ h₁ h₂ => isPullback_id_of_isPullback_of_isPullback φ u u'₁ u'₂ h₁ h₂,
   fun _ _ u u' h => iso_of_isPullback_id u u' h,
   fun _ _ u => iso_refl u,
   fun _ _ u u' h => iso_symm u u' h,
   fun _ _ u u' u'' h h' => iso_trans u u' u'' h h'⟩
end S_AlgebraicGeometry_PolarisedAbelianScheme_isPullback_refl_comp_cancel_iso_symm_trans
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme

universe u

theorem AlgebraicGeometry.PolarisedAbelianScheme.isPullback_refl_comp_cancel_iso_symm_trans (g d n : ℕ) :
    (∀ (S : Type u) [CommRing S] (u : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.IsPullback (RingHom.id S) u u) ∧
    (∀ (S S' S'' : Type u) [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
        (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
        (u'' : PolarisedAbelianScheme g d n S''),
        PolarisedAbelianScheme.IsPullback φ u u' → PolarisedAbelianScheme.IsPullback ψ u' u'' →
          PolarisedAbelianScheme.IsPullback (ψ.comp φ) u u'') ∧
    (∀ (S S' S'' : Type u) [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (ψ : S' →+* S'')
        (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
        (u'' : PolarisedAbelianScheme g d n S''),
        PolarisedAbelianScheme.IsPullback φ u u' → PolarisedAbelianScheme.IsPullback (ψ.comp φ) u u'' →
          PolarisedAbelianScheme.IsPullback ψ u' u'') ∧
    (∀ (S S' : Type u) [CommRing S] [CommRing S'] (φ : S →+* S')
        (u : PolarisedAbelianScheme g d n S) (u'₁ u'₂ : PolarisedAbelianScheme g d n S'),
        PolarisedAbelianScheme.IsPullback φ u u'₁ → PolarisedAbelianScheme.IsPullback φ u u'₂ →
          PolarisedAbelianScheme.IsPullback (RingHom.id S') u'₁ u'₂) ∧
    (∀ (S : Type u) [CommRing S] (u u' : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.IsPullback (RingHom.id S) u u' → PolarisedAbelianScheme.Iso u u') ∧
    (∀ (S : Type u) [CommRing S] (u : PolarisedAbelianScheme g d n S), PolarisedAbelianScheme.Iso u u) ∧
    (∀ (S : Type u) [CommRing S] (u u' : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.Iso u u' → PolarisedAbelianScheme.Iso u' u) ∧
    (∀ (S : Type u) [CommRing S] (u u' u'' : PolarisedAbelianScheme g d n S),
        PolarisedAbelianScheme.Iso u u' → PolarisedAbelianScheme.Iso u' u'' → PolarisedAbelianScheme.Iso u u'') := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_isPullback_refl_comp_cancel_iso_symm_trans.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_of_isFineModuli_of_isPullback_of_faithfullyFlat_of_iso
attribute [-instance] GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
attribute [-instance] AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap
attribute [-instance] AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup int_three_isPrime int_bot_isPrime AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg
attribute [-instance] AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero
attribute [-simp] GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply
attribute [-simp] AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv
attribute [-simp] AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd
attribute [-simp] FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply
attribute [-simp] AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq
attribute [-simp] AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply CerednikDrinfeld.QM.FakeEllipticCurve.FullLevel.mk.sizeOf_spec CerednikDrinfeld.QM.FakeEllipticCurve.FullLevel.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.ExtraLevel.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.ExtraLevel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec
attribute [-simp] ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe Algebra.DescentCofaces.i₁_apply Algebra.DescentCofaces.i₂_apply Algebra.DescentCofaces.c₁₂_tmul Algebra.DescentCofaces.c₂₃_tmul
attribute [-simp] Algebra.DescentCofaces.c₁₃_tmul AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

namespace D3Aux

theorem iso_refl {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S) :
    PolarisedAbelianScheme.Iso u u := by
  refine ⟨Iso.refl u.A, Category.id_comp _, ?_, ?_, ?_⟩
  · intro T t x y
    simp only [Iso.refl_hom, Category.comp_id, Subtype.coe_eta]
  · intro i; rw [Iso.refl_hom, Category.comp_id]
  · intro s
    refine ⟨⊤, trivial, ⟨(Scheme.Modules.pullback (u.f ⁻¹ᵁ ⊤).ι).mapIso ?_⟩⟩
    rw [Iso.refl_hom]
    exact (Scheme.Modules.pullbackId u.A).app u.pol

theorem exists_isPullback {g d n : ℕ} {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (X : PolarisedAbelianScheme.Satisfying g d n Q S) :
    ∃ X' : PolarisedAbelianScheme.Satisfying g d n Q S', PolarisedAbelianScheme.IsPullback φ X.val X'.val := by
  obtain ⟨u', h⟩ := PolarisedAbelianScheme.exists_isPullback_univ φ X.val
  exact ⟨⟨u', property_baseChange φ X.val u' h X.prop⟩, h⟩

theorem iso_of_isPullback_of_isPullback {g d n : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
    (u : PolarisedAbelianScheme g d n S) (v₁ v₂ : PolarisedAbelianScheme g d n S')
    (h₁ : PolarisedAbelianScheme.IsPullback φ u v₁) (h₂ : PolarisedAbelianScheme.IsPullback φ u v₂) :
    PolarisedAbelianScheme.Iso v₁ v₂ :=
  PolarisedAbelianScheme.iso_of_isPullback_of_isPullback_of_iso φ h₁ h₂ (iso_refl u)

theorem key_eq {g d n : ℕ} {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (𝒪 : Type) [CommRing 𝒪] (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪']
    (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of 𝒪'))
    (pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM')
    (hM' : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M' πM' pt')
    (M : Scheme.{0}) (q : M' ⟶ M)
    (hind : ∀ (S : Type) [CommRing S] (s₁ s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪'))
      (_ : s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) = s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')))
      (X : PolarisedAbelianScheme.Satisfying g d n Q S), (pt' S s₁ X).1 ≫ q = (pt' S s₂ X).1 ≫ q)
    {S S' S'' : Type} [CommRing S] [CommRing S'] [CommRing S''] (φ : S →+* S') (iL iR : S' →+* S'')
    (hLR : iL.comp φ = iR.comp φ)
    (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of 𝒪'))
    (hs : (Spec.map (CommRingCat.ofHom iL) ≫ s') ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) =
      (Spec.map (CommRingCat.ofHom iR) ≫ s') ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')))
    (X : PolarisedAbelianScheme.Satisfying g d n Q S)
    (X' : PolarisedAbelianScheme.Satisfying g d n Q S')
    (hX' : PolarisedAbelianScheme.IsPullback φ X.val X'.val) :
    Spec.map (CommRingCat.ofHom iL) ≫ (pt' S' s' X').1 ≫ q = Spec.map (CommRingCat.ofHom iR) ≫ (pt' S' s' X').1 ≫ q := by
  obtain ⟨X₁, hX₁⟩ := exists_isPullback property_baseChange iL X'
  obtain ⟨X₂, hX₂⟩ := exists_isPullback property_baseChange iR X'
  have e1 := hM'.pt_pullback S' S'' iL s' (Spec.map (CommRingCat.ofHom iL) ≫ s') rfl X' X₁ hX₁
  have e2 := hM'.pt_pullback S' S'' iR s' (Spec.map (CommRingCat.ofHom iR) ≫ s') rfl X' X₂ hX₂
  have h1 : PolarisedAbelianScheme.IsPullback (iL.comp φ) X.val X₁.val :=
    PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ hX' hX₁
  have h2 : PolarisedAbelianScheme.IsPullback (iL.comp φ) X.val X₂.val :=
    (PolarisedAbelianScheme.IsPullback.congr_and_id).1 _ _ _ _ hLR.symm
      (PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ hX' hX₂)
  have hiso : PolarisedAbelianScheme.Iso X₁.val X₂.val := iso_of_isPullback_of_isPullback _ _ _ _ h1 h2
  have e3 : pt' S'' (Spec.map (CommRingCat.ofHom iL) ≫ s') X₁ = pt' S'' (Spec.map (CommRingCat.ofHom iL) ≫ s') X₂ :=
    hM'.pt_iso S'' _ X₁ X₂ hiso
  have e4 := hind S'' _ _ hs X₂
  rw [← Category.assoc, ← e1, ← Category.assoc (Spec.map (CommRingCat.ofHom iR)), ← e2, congrArg Subtype.val e3, e4]

structure Ctx (g d n : ℕ) (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (𝒪 : Type) [CommRing 𝒪] (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪']
    (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of 𝒪'))
    (pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM')
    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : M' ⟶ M) : Prop where
  property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u'
  hQiso : ∀ {S : Type} [CommRing S] (u u' : PolarisedAbelianScheme g d n S),
      PolarisedAbelianScheme.Iso u u' → Q S u → Q S u'
  hM' : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M' πM' pt'
  hq : CategoryTheory.IsPullback q πM' πM (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')))
  hind : ∀ (S : Type) [CommRing S] (s₁ s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪'))
      (_ : s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) = s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')))
      (X : PolarisedAbelianScheme.Satisfying g d n Q S), (pt' S s₁ X).1 ≫ q = (pt' S s₂ X).1 ≫ q

section
variable {g d n : ℕ} {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
  {𝒪 : Type} [CommRing 𝒪] {𝒪' : Type} [CommRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.FaithfullyFlat 𝒪 𝒪']
  {M' : Scheme.{0}} {πM' : M' ⟶ Spec (CommRingCat.of 𝒪')}
  {pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM'}
  {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)} {q : M' ⟶ M}

@[reducible] noncomputable def sR (𝒪 : Type) [CommRing 𝒪] (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪'] (S : Type) [CommRing S] [Algebra 𝒪 S] :
    Spec (CommRingCat.of (S ⊗[𝒪] 𝒪')) ⟶ Spec (CommRingCat.of 𝒪') :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : 𝒪' →ₐ[𝒪] S ⊗[𝒪] 𝒪').toRingHom)

@[reducible] noncomputable def pL (𝒪 : Type) [CommRing 𝒪] (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪'] (S : Type) [CommRing S] [Algebra 𝒪 S] :
    Spec (CommRingCat.of (S ⊗[𝒪] 𝒪')) ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (algebraMap S (S ⊗[𝒪] 𝒪')))

omit [Module.FaithfullyFlat 𝒪 𝒪'] in
theorem sR_comp (S : Type) [CommRing S] [Algebra 𝒪 S] :
    sR 𝒪 𝒪' S ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) =
      pL 𝒪 𝒪' S ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 S)) := by
  simp only [sR, pL, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := 𝒪) (A := S) (B := 𝒪')).symm

theorem existsUnique_point (H : Ctx g d n Q 𝒪 𝒪' M' πM' pt' M πM q)
    (S : Type) [CommRing S] [Algebra 𝒪 S]
    (X : PolarisedAbelianScheme.Satisfying g d n Q S) (X' : PolarisedAbelianScheme.Satisfying g d n Q (S ⊗[𝒪] 𝒪'))
    (hX' : PolarisedAbelianScheme.IsPullback (algebraMap S (S ⊗[𝒪] 𝒪')) X.val X'.val) :
    ∃! φ : Spec (CommRingCat.of S) ⟶ M, pL 𝒪 𝒪' S ≫ φ = (pt' (S ⊗[𝒪] 𝒪') (sR 𝒪 𝒪' S) X').1 ≫ q := by
  have hLR : (Algebra.TensorProduct.includeLeftRingHom : S ⊗[𝒪] 𝒪' →+* (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).comp
        (algebraMap S (S ⊗[𝒪] 𝒪')) =
      (Algebra.TensorProduct.includeRight :
        S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom.comp (algebraMap S (S ⊗[𝒪] 𝒪')) :=
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  have hcov : Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
        Algebra.TensorProduct.includeLeftRingHom) ≫ pL 𝒪 𝒪' S =
      Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
        (Algebra.TensorProduct.includeRight : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom) ≫
        pL 𝒪 𝒪' S := by
    simp only [pL, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hLR]
  refine AlgebraicGeometry.existsUnique_comp_eq_of_isPullback_of_faithfullyFlat (S := S) (S' := S ⊗[𝒪] 𝒪')
    (𝟙 _) (𝟙 _) (pL 𝒪 𝒪' S) (IsPullback.of_vert_isIso ⟨by simp⟩) (𝟙 _) _ _
    (IsPullback.of_vert_isIso ⟨by simp⟩) (IsPullback.of_vert_isIso ⟨by simp⟩) hcov _ ?_
  refine key_eq H.property_baseChange 𝒪 𝒪' M' πM' pt' H.hM' M q H.hind (algebraMap S (S ⊗[𝒪] 𝒪')) _ _ hLR (sR 𝒪 𝒪' S) ?_ X X' hX'
  rw [Category.assoc, Category.assoc, sR_comp, ← Category.assoc, ← Category.assoc, hcov]

end

section
variable {g d n : ℕ} {Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop}
  {𝒪 : Type} [CommRing 𝒪] {𝒪' : Type} [CommRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.FaithfullyFlat 𝒪 𝒪']
  {M' : Scheme.{0}} {πM' : M' ⟶ Spec (CommRingCat.of 𝒪')}
  {pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM'}
  {M : Scheme.{0}} {πM : M ⟶ Spec (CommRingCat.of 𝒪)} {q : M' ⟶ M}

omit [Module.FaithfullyFlat 𝒪 𝒪'] in

theorem pt'_comp_q_comp (H : Ctx g d n Q 𝒪 𝒪' M' πM' pt' M πM q) (S : Type) [CommRing S] [Algebra 𝒪 S]
    (X' : PolarisedAbelianScheme.Satisfying g d n Q (S ⊗[𝒪] 𝒪')) :
    (pt' (S ⊗[𝒪] 𝒪') (sR 𝒪 𝒪' S) X').1 ≫ q ≫ πM = pL 𝒪 𝒪' S ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 S)) := by
  rw [H.hq.w, ← Category.assoc, (pt' (S ⊗[𝒪] 𝒪') (sR 𝒪 𝒪' S) X').2, sR_comp]

theorem cancel_baseChangeProjection (S : Type) [CommRing S] [Algebra 𝒪 S] {Y : Scheme.{0}} (φ₁ φ₂ : Spec (CommRingCat.of S) ⟶ Y)
    (h : pL 𝒪 𝒪' S ≫ φ₁ = pL 𝒪 𝒪' S ≫ φ₂) : φ₁ = φ₂ := by
  have hLR : (Algebra.TensorProduct.includeLeftRingHom : S ⊗[𝒪] 𝒪' →+* (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).comp
        (algebraMap S (S ⊗[𝒪] 𝒪')) =
      (Algebra.TensorProduct.includeRight :
        S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom.comp (algebraMap S (S ⊗[𝒪] 𝒪')) :=
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  have hcov : Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
        Algebra.TensorProduct.includeLeftRingHom) ≫ pL 𝒪 𝒪' S =
      Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
        (Algebra.TensorProduct.includeRight : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom) ≫
        pL 𝒪 𝒪' S := by
    simp only [pL, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hLR]
  have hu := AlgebraicGeometry.existsUnique_comp_eq_of_isPullback_of_faithfullyFlat (S := S) (S' := S ⊗[𝒪] 𝒪')
    (𝟙 _) (𝟙 _) (pL 𝒪 𝒪' S) (IsPullback.of_vert_isIso ⟨by simp⟩) (𝟙 _) _ _
    (IsPullback.of_vert_isIso ⟨by simp⟩) (IsPullback.of_vert_isIso ⟨by simp⟩) hcov (pL 𝒪 𝒪' S ≫ φ₂)
    (by rw [← Category.assoc, hcov, Category.assoc])
  exact hu.unique h rfl

theorem exists_pt (H : Ctx g d n Q 𝒪 𝒪' M' πM' pt' M πM q)
    (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪))
    (X : PolarisedAbelianScheme.Satisfying g d n Q S) :
    letI : Algebra 𝒪 S := (Spec.preimage s).hom.toAlgebra
    ∃ φ : Spec (CommRingCat.of S) ⟶ M, φ ≫ πM = s ∧
      ∀ (X' : PolarisedAbelianScheme.Satisfying g d n Q (S ⊗[𝒪] 𝒪')),
        PolarisedAbelianScheme.IsPullback (algebraMap S (S ⊗[𝒪] 𝒪')) X.val X'.val →
        pL 𝒪 𝒪' S ≫ φ = (pt' (S ⊗[𝒪] 𝒪') (sR 𝒪 𝒪' S) X').1 ≫ q := by
  letI : Algebra 𝒪 S := (Spec.preimage s).hom.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap 𝒪 S)) = s := by
    change Spec.map (CommRingCat.ofHom (Spec.preimage s).hom) = s
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  obtain ⟨X', hX'⟩ := exists_isPullback H.property_baseChange (algebraMap S (S ⊗[𝒪] 𝒪')) X
  obtain ⟨φ, hφ, -⟩ := existsUnique_point H S X X' hX'
  refine ⟨φ, ?_, fun X'' hX'' => ?_⟩
  · apply cancel_baseChangeProjection (𝒪 := 𝒪) (𝒪' := 𝒪') S
    rw [← Category.assoc, hφ, Category.assoc, pt'_comp_q_comp H, hs]
  · rw [hφ]
    have hiso : PolarisedAbelianScheme.Iso X'.val X''.val := iso_of_isPullback_of_isPullback _ _ _ _ hX' hX''
    rw [H.hM'.pt_iso _ _ X' X'' hiso]

end

section
variable {g d n : ℕ}

theorem descent_datum {S : Type} [CommRing S] (S' : Type) [CommRing S'] [Algebra S S']
    (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S')
    (hu' : PolarisedAbelianScheme.IsPullback (algebraMap S S') u u')
    (v₁ v₂ : PolarisedAbelianScheme g d n (S' ⊗[S] S'))
    (h₁ : PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₁)
    (h₂ : PolarisedAbelianScheme.IsPullback
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom u' v₂) :
    PolarisedAbelianScheme.Iso v₁ v₂ := by
  have hLR : (Algebra.TensorProduct.includeLeft : S' →ₐ[S] S' ⊗[S] S').toRingHom.comp (algebraMap S S') =
      (Algebra.TensorProduct.includeRight : S' →ₐ[S] S' ⊗[S] S').toRingHom.comp (algebraMap S S') := by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, AlgHom.comp_algebraMap]
  have k₁ := PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ hu' h₁
  have k₂ := (PolarisedAbelianScheme.IsPullback.congr_and_id).1 _ _ _ _ hLR.symm
    (PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ hu' h₂)
  exact iso_of_isPullback_of_isPullback _ _ _ _ k₁ k₂

end

end D3Aux

open D3Aux

theorem solution
    (g d n : ℕ) (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQiso : ∀ {S : Type} [CommRing S] (u u' : PolarisedAbelianScheme g d n S),
      PolarisedAbelianScheme.Iso u u' → Q S u → Q S u')
    (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.FaithfullyFlat 𝒪 𝒪']
    (hQdesc : ∀ (S : Type) [CommRing S] [Algebra 𝒪 S]
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n (S ⊗[𝒪] 𝒪')),
      PolarisedAbelianScheme.IsPullback (algebraMap S (S ⊗[𝒪] 𝒪')) u u' → Q (S ⊗[𝒪] 𝒪') u' → Q S u)

    (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of 𝒪'))
    (pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM')
    (hM' : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M' πM' pt')

    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : M' ⟶ M)
    (hq : CategoryTheory.IsPullback q πM' πM (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪'))))

    (hind : ∀ (S : Type) [CommRing S] (s₁ s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪'))
      (_ : s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) = s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')))
      (X : PolarisedAbelianScheme.Satisfying g d n Q S), (pt' S s₁ X).1 ≫ q = (pt' S s₂ X).1 ≫ q) :
    ∃ pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM,
      PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt  := by
  classical
  have H : D3Aux.Ctx g d n Q 𝒪 𝒪' M' πM' pt' M πM q := ⟨property_baseChange, hQiso, hM', hq, hind⟩
  choose ptf hover hchar using fun (S : Type) (i : CommRing S) => @D3Aux.exists_pt g d n Q 𝒪 _ 𝒪' _ _ _ M' πM' pt' M πM q H S i
  refine ⟨fun S _ s X => ⟨ptf S _ s X, hover S _ s X⟩, ?_, ?_, ?_, ?_⟩
  ·
    intro S _ s X Y hXY
    letI : Algebra 𝒪 S := (Spec.preimage s).hom.toAlgebra
    apply Subtype.ext
    apply D3Aux.cancel_baseChangeProjection (𝒪 := 𝒪) (𝒪' := 𝒪') S
    obtain ⟨X', hX'⟩ := D3Aux.exists_isPullback property_baseChange (algebraMap S (S ⊗[𝒪] 𝒪')) X
    obtain ⟨Y', hY'⟩ := D3Aux.exists_isPullback property_baseChange (algebraMap S (S ⊗[𝒪] 𝒪')) Y
    have hiso : PolarisedAbelianScheme.Iso X'.val Y'.val :=
      PolarisedAbelianScheme.iso_of_isPullback_of_isPullback_of_iso _ hX' hY' hXY
    change D3Aux.pL 𝒪 𝒪' S ≫ ptf S _ s X = D3Aux.pL 𝒪 𝒪' S ≫ ptf S _ s Y
    rw [hchar S _ s X X' hX', hchar S _ s Y Y' hY', hM'.pt_iso _ _ X' Y' hiso]
  ·
    intro S T _ _ φ s t hst X Y hXY
    letI aS : Algebra 𝒪 S := (Spec.preimage s).hom.toAlgebra
    letI aT : Algebra 𝒪 T := (Spec.preimage t).hom.toAlgebra
    have hφ : φ.comp (algebraMap 𝒪 S) = algebraMap 𝒪 T := by
      have h1 : Spec.map (CommRingCat.ofHom (φ.comp (algebraMap 𝒪 S))) =
          Spec.map (CommRingCat.ofHom (algebraMap 𝒪 T)) := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp]
        change Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (Spec.preimage s).hom) =
          Spec.map (CommRingCat.ofHom (Spec.preimage t).hom)
        rw [CommRingCat.ofHom_hom, CommRingCat.ofHom_hom, Spec.map_preimage, Spec.map_preimage, hst]
      have h2 := congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
      rwa [CommRingCat.hom_ofHom, CommRingCat.hom_ofHom] at h2
    let φₐ : S →ₐ[𝒪] T :=
      { φ with commutes' := fun r => by rw [← hφ, RingHom.comp_apply]; rfl }
    let ψ : S ⊗[𝒪] 𝒪' →ₐ[𝒪] T ⊗[𝒪] 𝒪' := Algebra.TensorProduct.map φₐ (AlgHom.id 𝒪 𝒪')
    have hψL : ψ.toRingHom.comp (algebraMap S (S ⊗[𝒪] 𝒪')) = (algebraMap T (T ⊗[𝒪] 𝒪')).comp φ := by
      ext a
      show ψ (a ⊗ₜ[𝒪] (1 : 𝒪')) = φ a ⊗ₜ[𝒪] (1 : 𝒪')
      rw [Algebra.TensorProduct.map_tmul]
      rfl
    have hψR : ψ.toRingHom.comp (Algebra.TensorProduct.includeRight : 𝒪' →ₐ[𝒪] S ⊗[𝒪] 𝒪').toRingHom =
        (Algebra.TensorProduct.includeRight : 𝒪' →ₐ[𝒪] T ⊗[𝒪] 𝒪').toRingHom := by
      ext o
      show ψ ((1 : S) ⊗ₜ[𝒪] o) = (1 : T) ⊗ₜ[𝒪] o
      rw [Algebra.TensorProduct.map_tmul, map_one]
      rfl
    have hpL : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ D3Aux.pL 𝒪 𝒪' S =
        D3Aux.pL 𝒪 𝒪' T ≫ Spec.map (CommRingCat.ofHom φ) := by
      simp only [D3Aux.pL, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψL]
    have hsR : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ D3Aux.sR 𝒪 𝒪' S = D3Aux.sR 𝒪 𝒪' T := by
      simp only [D3Aux.sR, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψR]
    obtain ⟨X', hX'⟩ := D3Aux.exists_isPullback property_baseChange (algebraMap S (S ⊗[𝒪] 𝒪')) X
    obtain ⟨Y', hY'⟩ := D3Aux.exists_isPullback property_baseChange ψ.toRingHom X'
    have k : PolarisedAbelianScheme.IsPullback ((algebraMap T (T ⊗[𝒪] 𝒪')).comp φ) X.val Y'.val :=
      (PolarisedAbelianScheme.IsPullback.congr_and_id).1 _ _ _ _ hψL
        (PolarisedAbelianScheme.IsPullback.trans _ _ _ _ _ hX' hY')
    have hYY' : PolarisedAbelianScheme.IsPullback (algebraMap T (T ⊗[𝒪] 𝒪')) Y.val Y'.val :=
      PolarisedAbelianScheme.IsPullback.of_isPullback_comp φ (algebraMap T (T ⊗[𝒪] 𝒪')) X.val Y.val Y'.val k hXY
    apply D3Aux.cancel_baseChangeProjection (𝒪 := 𝒪) (𝒪' := 𝒪') T
    change D3Aux.pL 𝒪 𝒪' T ≫ ptf T _ t Y = D3Aux.pL 𝒪 𝒪' T ≫ Spec.map (CommRingCat.ofHom φ) ≫ ptf S _ s X
    rw [hchar T _ t Y Y' hYY', ← Category.assoc, ← hpL, Category.assoc, hchar S _ s X X' hX']
    have e1 := hM'.pt_pullback _ _ ψ.toRingHom (D3Aux.sR 𝒪 𝒪' S) _ rfl X' Y' hY'
    rw [← Category.assoc (Spec.map (CommRingCat.ofHom ψ.toRingHom)), ← e1]
    exact hind _ _ _ (by rw [hsR]) Y'
  ·
    intro S _ s x
    letI : Algebra 𝒪 S := (Spec.preimage s).hom.toAlgebra
    have hs : Spec.map (CommRingCat.ofHom (algebraMap 𝒪 S)) = s := by
      change Spec.map (CommRingCat.ofHom (Spec.preimage s).hom) = s
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    have hn'S : IsUnit ((n : ℕ) : S) := by simpa only [map_natCast] using hn'.map (algebraMap 𝒪 S)
    have SpecRestrictionIso := PolarisedAbelianScheme.isPullback_refl_comp_cancel_iso_symm_trans g d n

    have hcomm : (D3Aux.pL 𝒪 𝒪' S ≫ x.1) ≫ πM =
        D3Aux.sR 𝒪 𝒪' S ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) := by
      rw [Category.assoc, x.2, ← hs, D3Aux.sR_comp]
    have hm'q := hq.lift_fst _ _ hcomm
    have hm'π := hq.lift_snd _ _ hcomm
    obtain ⟨Xp, hXp⟩ := hM'.pt_surjective (S ⊗[𝒪] 𝒪') (D3Aux.sR 𝒪 𝒪' S) ⟨hq.lift _ _ hcomm, hm'π⟩
    have hXp1 : (pt' (S ⊗[𝒪] 𝒪') (D3Aux.sR 𝒪 𝒪' S) Xp).1 = hq.lift _ _ hcomm := congrArg Subtype.val hXp

    have hLR : (Algebra.TensorProduct.includeLeft : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom.comp
          (algebraMap S (S ⊗[𝒪] 𝒪')) =
        (Algebra.TensorProduct.includeRight : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom.comp
          (algebraMap S (S ⊗[𝒪] 𝒪')) := by
      rw [AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, AlgHom.comp_algebraMap]
    have hcov : Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
          (Algebra.TensorProduct.includeLeft : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom) ≫
          D3Aux.pL 𝒪 𝒪' S =
        Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
          (Algebra.TensorProduct.includeRight : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom) ≫
          D3Aux.pL 𝒪 𝒪' S := by
      simp only [D3Aux.pL, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hLR]

    have hdesc : ∀ (v₁ v₂ : PolarisedAbelianScheme g d n ((S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))),
        PolarisedAbelianScheme.IsPullback
          (Algebra.TensorProduct.includeLeft : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom Xp.val v₁ →
        PolarisedAbelianScheme.IsPullback
          (Algebra.TensorProduct.includeRight : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom Xp.val v₂ →
        PolarisedAbelianScheme.Iso v₁ v₂ := by
      intro v₁ v₂ h₁ h₂
      let V₁ : PolarisedAbelianScheme.Satisfying g d n Q _ := ⟨v₁, property_baseChange _ _ _ h₁ Xp.prop⟩
      let V₂ : PolarisedAbelianScheme.Satisfying g d n Q _ := ⟨v₂, property_baseChange _ _ _ h₂ Xp.prop⟩
      have e1 := hM'.pt_pullback _ _ _ (D3Aux.sR 𝒪 𝒪' S) _ rfl Xp V₁ h₁
      have e2 := hM'.pt_pullback _ _ _ (D3Aux.sR 𝒪 𝒪' S) _ rfl Xp V₂ h₂
      have hs12 : (Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
            (Algebra.TensorProduct.includeLeft : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom) ≫
              D3Aux.sR 𝒪 𝒪' S) ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) =
          (Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
            (Algebra.TensorProduct.includeRight : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom) ≫
              D3Aux.sR 𝒪 𝒪' S) ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) := by
        rw [Category.assoc, Category.assoc, D3Aux.sR_comp, ← Category.assoc, ← Category.assoc, hcov]
      have e3 := hind _ _ _ hs12 V₂
      have e4 : (pt' _ (Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
            (Algebra.TensorProduct.includeLeft : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom) ≫ D3Aux.sR 𝒪 𝒪' S) V₁).1 ≫ q =
          (pt' _ (Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
            (Algebra.TensorProduct.includeLeft : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom) ≫ D3Aux.sR 𝒪 𝒪' S) V₂).1 ≫ q := by
        rw [e3, e1, e2, Category.assoc, Category.assoc, hXp1, hm'q, ← Category.assoc, ← Category.assoc, hcov]
      have e5 : (pt' _ (Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
            (Algebra.TensorProduct.includeLeft : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom) ≫ D3Aux.sR 𝒪 𝒪' S) V₁).1 = (pt' _ (Spec.map (CommRingCat.ofHom (R := S ⊗[𝒪] 𝒪') (S := (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪'))
            (Algebra.TensorProduct.includeLeft : S ⊗[𝒪] 𝒪' →ₐ[S] (S ⊗[𝒪] 𝒪') ⊗[S] (S ⊗[𝒪] 𝒪')).toRingHom) ≫ D3Aux.sR 𝒪 𝒪' S) V₂).1 :=
        hq.hom_ext e4 (by rw [(pt' _ _ V₁).2, (pt' _ _ V₂).2])
      exact hM'.pt_injective _ _ V₁ V₂ (Subtype.ext e5)
    obtain ⟨⟨u, hu⟩, -⟩ :=
      PolarisedAbelianScheme.exists_descent_and_iso_of_faithfullyFlat_of_three_le hn hn'S (S ⊗[𝒪] 𝒪') Xp.val hdesc
    obtain ⟨v, hv⟩ := PolarisedAbelianScheme.exists_isPullback_univ (algebraMap S (S ⊗[𝒪] 𝒪')) u
    have hvX : PolarisedAbelianScheme.Iso v Xp.val := hu v hv
    have hQv : Q _ v := hQiso Xp.val v (SpecRestrictionIso.2.2.2.2.2.2.1 _ _ _ hvX) Xp.prop
    have hQu : Q S u := hQdesc S u v hv hQv
    refine ⟨⟨u, hQu⟩, Subtype.ext ?_⟩
    apply D3Aux.cancel_baseChangeProjection (𝒪 := 𝒪) (𝒪' := 𝒪') S
    change D3Aux.pL 𝒪 𝒪' S ≫ ptf S _ s ⟨u, hQu⟩ = D3Aux.pL 𝒪 𝒪' S ≫ x.1
    rw [hchar S _ s ⟨u, hQu⟩ ⟨v, hQv⟩ hv, hM'.pt_iso _ _ ⟨v, hQv⟩ Xp hvX, hXp1, hm'q]
  ·
    intro S _ s X Y heq
    letI : Algebra 𝒪 S := (Spec.preimage s).hom.toAlgebra
    have hn'S : IsUnit ((n : ℕ) : S) := by simpa only [map_natCast] using hn'.map (algebraMap 𝒪 S)
    obtain ⟨X', hX'⟩ := D3Aux.exists_isPullback property_baseChange (algebraMap S (S ⊗[𝒪] 𝒪')) X
    obtain ⟨Y', hY'⟩ := D3Aux.exists_isPullback property_baseChange (algebraMap S (S ⊗[𝒪] 𝒪')) Y
    have e : (pt' (S ⊗[𝒪] 𝒪') (D3Aux.sR 𝒪 𝒪' S) X').1 ≫ q = (pt' (S ⊗[𝒪] 𝒪') (D3Aux.sR 𝒪 𝒪' S) Y').1 ≫ q := by
      rw [← hchar S _ s X X' hX', ← hchar S _ s Y Y' hY']
      exact congrArg (fun x : SchemeHomOver s πM => D3Aux.pL 𝒪 𝒪' S ≫ x.1) heq
    have e' : (pt' (S ⊗[𝒪] 𝒪') (D3Aux.sR 𝒪 𝒪' S) X').1 = (pt' (S ⊗[𝒪] 𝒪') (D3Aux.sR 𝒪 𝒪' S) Y').1 :=
      hq.hom_ext e (by rw [(pt' _ _ X').2, (pt' _ _ Y').2])
    have hisoXY' : PolarisedAbelianScheme.Iso X'.val Y'.val := hM'.pt_injective _ _ X' Y' (Subtype.ext e')
    exact (PolarisedAbelianScheme.exists_descent_and_iso_of_faithfullyFlat_of_three_le hn hn'S (S ⊗[𝒪] 𝒪')
      X'.val (D3Aux.descent_datum _ X.val X'.val hX')).2 X.val Y.val X'.val Y'.val hX' hY' hisoXY'
end S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_of_isFineModuli_of_isPullback_of_faithfullyFlat_of_iso
end FermatProofs
end
section
attribute [-instance] GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap
attribute [-instance] AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued
attribute [-instance] AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap
attribute [-instance] AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup int_three_isPrime int_bot_isPrime AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg
attribute [-instance] AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero
attribute [-simp] GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply
attribute [-simp] AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring
attribute [-simp] AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv
attribute [-simp] AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd
attribute [-simp] FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply
attribute [-simp] AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq
attribute [-simp] AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply CerednikDrinfeld.QM.FakeEllipticCurve.FullLevel.mk.sizeOf_spec CerednikDrinfeld.QM.FakeEllipticCurve.FullLevel.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.ExtraLevel.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.ExtraLevel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec
attribute [-simp] ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe Algebra.DescentCofaces.i₁_apply Algebra.DescentCofaces.i₂_apply Algebra.DescentCofaces.c₁₂_tmul Algebra.DescentCofaces.c₂₃_tmul
attribute [-simp] Algebra.DescentCofaces.c₁₃_tmul AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation open AlgebraicGeometry hiding existsUnique_comp_eq_of_isPullback_of_faithfullyFlat
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_of_isFineModuli_of_isPullback_of_faithfullyFlat_of_iso
    (g d n : ℕ) (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQiso : ∀ {S : Type} [CommRing S] (u u' : PolarisedAbelianScheme g d n S),
      PolarisedAbelianScheme.Iso u u' → Q S u → Q S u')
    (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (𝒪' : Type) [CommRing 𝒪'] [Algebra 𝒪 𝒪'] [Module.FaithfullyFlat 𝒪 𝒪']
    (hQdesc : ∀ (S : Type) [CommRing S] [Algebra 𝒪 S]
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n (S ⊗[𝒪] 𝒪')),
      PolarisedAbelianScheme.IsPullback (algebraMap S (S ⊗[𝒪] 𝒪')) u u' → Q (S ⊗[𝒪] 𝒪') u' → Q S u)

    (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of 𝒪'))
    (pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪')),
      PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM')
    (hM' : PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M' πM' pt')

    (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪)) (q : M' ⟶ M)
    (hq : CategoryTheory.IsPullback q πM' πM (Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪'))))

    (hind : ∀ (S : Type) [CommRing S] (s₁ s₂ : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪'))
      (_ : s₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')) = s₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap 𝒪 𝒪')))
      (X : PolarisedAbelianScheme.Satisfying g d n Q S), (pt' S s₁ X).1 ≫ q = (pt' S s₂ X).1 ≫ q) :
    ∃ pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM,
      PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_of_isFineModuli_of_isPullback_of_faithfullyFlat_of_iso.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_of_forall_exists_isFineModuli_of_primitiveRoot
attribute [-instance] AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap
attribute [-instance] AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType
attribute [-instance] AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap
attribute [-instance] AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup int_three_isPrime int_bot_isPrime AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj
attribute [-instance] AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq
attribute [-simp] AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom
attribute [-simp] AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq
attribute [-simp] AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply
attribute [-simp] AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X
attribute [-simp] ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc
attribute [-simp] AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply CerednikDrinfeld.QM.FakeEllipticCurve.FullLevel.mk.sizeOf_spec CerednikDrinfeld.QM.FakeEllipticCurve.FullLevel.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.ExtraLevel.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.ExtraLevel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec
attribute [-simp] ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe Algebra.DescentCofaces.i₁_apply Algebra.DescentCofaces.i₂_apply Algebra.DescentCofaces.c₁₂_tmul Algebra.DescentCofaces.c₂₃_tmul
attribute [-simp] Algebra.DescentCofaces.c₁₃_tmul AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    (g d n : ℕ) (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ {S : Type} [CommRing S] (S' : Type) [CommRing S'] [Algebra S S']
      [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (m : ℕ) (hm : 0 < m) (hmu : IsUnit ((m : ℕ) : 𝒪))
    (hloc : ∀ (B : Type) [CommRing B] [Algebra 𝒪 B] (ζ : B),
      ζ ^ m = 1 → (∀ j : ℕ, 0 < j → j < m → IsUnit (1 - ζ ^ j)) →
      ∃ (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of B))
        (pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
          PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM'),
        PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M' πM' pt' ∧
        IsSeparated πM' ∧ QuasiCompact πM' ∧ LocallyOfFinitePresentation πM' ∧
        (∀ F : Finset M', ∃ U : M'.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
        (∃ (qpn : ℕ) (qpι : M' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) B)),
          IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpn = πM')) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM),
      PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt ∧
      IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
        (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
        (∃ (qpn : ℕ) (qpι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪)),
          IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪 qpn = πM)  := by
  classical
  have hQiso : ∀ {S : Type} [CommRing S] (u u' : PolarisedAbelianScheme g d n S),
      PolarisedAbelianScheme.Iso u u' → Q S u → Q S u' :=
    fun u u' h hq => AlgebraicGeometry.PolarisedAbelianScheme.of_iso_of_forall_isPullback_of_forall_faithfullyFlat_etale Q property_baseChange
      (fun S' _ _ _ _ u u' h' hq' => hQdesc S' u u' h' hq') u u' h hq
  obtain ⟨𝒪', _, _, hfin, hfree, hff, ⟨ζ, hζ, hζu⟩, hbc, G, _, _, τ, hgalB, hgalL⟩ :=
    Algebra.exists_cyclotomic_galois_cover_of_isUnit 𝒪 m hm hmu
  haveI := hfin; haveI := hfree; haveI := hff
  obtain ⟨M', πM', pt', hM', hsep, hqc, hfp, hAF, hQP⟩ := hloc 𝒪' ζ hζ hζu
  obtain ⟨ρ, hρ1, hρmul, hρπ, -, hind⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_aut_comp_pt_eq_and_comp_eq_of_isFineModuli_of_galois_of_isPullback
      g d n Q property_baseChange 𝒪 𝒪' G τ hgalL M' πM' pt' hM'
  obtain ⟨M, πM, q, hqρ, hcart, hsepM, hqcM, hfpM, hAFM, hQPM⟩ :=
    AlgebraicGeometry.Scheme.exists_quotient_isPullback_of_galois_of_finite_action
      𝒪 𝒪' G τ hgalB M' πM' hsep hqc hfp hAF hQP ρ hρ1 hρmul hρπ
  have hQdesc' : ∀ (S : Type) [CommRing S] [Algebra 𝒪 S]
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n (S ⊗[𝒪] 𝒪')),
      PolarisedAbelianScheme.IsPullback (algebraMap S (S ⊗[𝒪] 𝒪')) u u' → Q (S ⊗[𝒪] 𝒪') u' → Q S u := by
    intro S _ _ u u' h hq'
    obtain ⟨hffS, hetS⟩ := hbc S
    haveI := hffS; haveI := hetS
    exact hQdesc (S ⊗[𝒪] 𝒪') u u' h hq'
  obtain ⟨pt, hpt⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_of_isFineModuli_of_isPullback_of_faithfullyFlat_of_iso
      g d n Q property_baseChange hQiso hn 𝒪 hn' 𝒪' hQdesc' M' πM' pt' hM' M πM q hcart (hind M q hqρ)
  exact ⟨M, πM, pt, hpt, hsepM, hqcM, hfpM, hAFM, hQPM⟩
end S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_of_forall_exists_isFineModuli_of_primitiveRoot
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies GoodReductionJacobian.RelativeGroupLaw.isIso_endKerStr_schemeHomOverId AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap
attribute [-instance] AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType
attribute [-instance] AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite
attribute [-instance] AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap
attribute [-instance] AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup int_three_isPrime int_bot_isPrime AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj
attribute [-instance] AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_symm_restrict NeronModelInfra.schemeHomOverComp_id_left NeronModelInfra.schemeHomOverComp_id_right NeronModelInfra.schemeHomOverId_coe NeronModelInfra.NeronModelPropertyBundle.endExtensionEquiv_apply NeronModelInfra.NeronModelPropertyBundle.restrict_endExtensionEquiv_symm NeronModelInfra.schemeHomOverComp_coe NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq
attribute [-simp] AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ NeronModelInfra.schemeHomOverNpow_succ NeronModelInfra.schemeHomOverNpow_zero GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom
attribute [-simp] AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq
attribute [-simp] AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply
attribute [-simp] AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X
attribute [-simp] ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc
attribute [-simp] AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd
attribute [-simp] AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply CerednikDrinfeld.QM.FakeEllipticCurve.FullLevel.mk.sizeOf_spec CerednikDrinfeld.QM.FakeEllipticCurve.FullLevel.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.ExtraLevel.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.ExtraLevel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec
attribute [-simp] ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe Algebra.DescentCofaces.i₁_apply Algebra.DescentCofaces.i₂_apply Algebra.DescentCofaces.c₁₂_tmul Algebra.DescentCofaces.c₂₃_tmul
attribute [-simp] Algebra.DescentCofaces.c₁₃_tmul AlgebraicGeometry.Scheme.Hom.kaehlerPresheaf_obj

set_option autoImplicit false

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.PolarisedAbelianScheme.Satisfying.exists_isFineModuli_of_forall_exists_isFineModuli_of_primitiveRoot
    (g d n : ℕ) (Q : ∀ (S : Type) [CommRing S], PolarisedAbelianScheme g d n S → Prop)
    (property_baseChange : ∀ {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S')
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback φ u u' → Q S u → Q S' u')
    (hQdesc : ∀ {S : Type} [CommRing S] (S' : Type) [CommRing S'] [Algebra S S']
      [Module.FaithfullyFlat S S'] [Algebra.Etale S S']
      (u : PolarisedAbelianScheme g d n S) (u' : PolarisedAbelianScheme g d n S'),
      PolarisedAbelianScheme.IsPullback (algebraMap S S') u u' → Q S' u' → Q S u)
    (hn : 3 ≤ n) (𝒪 : Type) [CommRing 𝒪] (hn' : IsUnit ((n : ℕ) : 𝒪))
    (m : ℕ) (hm : 0 < m) (hmu : IsUnit ((m : ℕ) : 𝒪))
    (hloc : ∀ (B : Type) [CommRing B] [Algebra 𝒪 B] (ζ : B),
      ζ ^ m = 1 → (∀ j : ℕ, 0 < j → j < m → IsUnit (1 - ζ ^ j)) →
      ∃ (M' : Scheme.{0}) (πM' : M' ⟶ Spec (CommRingCat.of B))
        (pt' : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
          PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM'),
        PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M' πM' pt' ∧
        IsSeparated πM' ∧ QuasiCompact πM' ∧ LocallyOfFinitePresentation πM' ∧
        (∀ F : Finset M', ∃ U : M'.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
        (∃ (qpn : ℕ) (qpι : M' ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) B)),
          IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpn = πM')) :
    ∃ (M : Scheme.{0}) (πM : M ⟶ Spec (CommRingCat.of 𝒪))
      (pt : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of 𝒪)),
        PolarisedAbelianScheme.Satisfying g d n Q S → SchemeHomOver s πM),
      PolarisedAbelianScheme.Satisfying.IsFineModuli g d n Q M πM pt ∧
      IsSeparated πM ∧ QuasiCompact πM ∧ LocallyOfFinitePresentation πM ∧
        (∀ F : Finset M, ∃ U : M.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) ∧
        (∃ (qpn : ℕ) (qpι : M ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpn + 1)) 𝒪)),
          IsImmersion qpι ∧ qpι ≫ ProjSpace.π 𝒪 qpn = πM) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_Satisfying_exists_isFineModuli_of_forall_exists_isFineModuli_of_primitiveRoot.solution
end
