import Mathlib
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F13_zero
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem deg_mul (g h : x.W) : deg (g * h) = deg g + deg h := rfl
theorem deg_one' : deg (1 : x.W) = 0 := rfl
theorem deg_inv (g : x.W) : deg g⁻¹ = -deg g := rfl
theorem deg_zpow (g : x.W) (m : ℤ) : deg (g ^ m) = m * deg g := by
  simp [deg, SubgroupClass.coe_zpow, Prod.pow_snd]

theorem rho_one {V : LocalCorrespondence.WD x n} (h : V.Unr) {g : x.W} (hg : deg g = 0) : V.ρ g = 1 := by
  have : LinearMap.ker (V.ρ g - 1).mulVecLin = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← h.2]
    exact iInf₂_le g hg
  rw [LinearMap.ker_eq_top] at this
  exact sub_eq_zero.1 (Matrix.toLin'.injective (by simpa [Matrix.toLin'_apply'] using this))

theorem unr_of {V : LocalCorrespondence.WD x n} (hN : V.N = 0) (h : ∀ g, deg g = 0 → V.ρ g = 1) : V.Unr := by
  refine ⟨hN, eq_top_iff.2 ?_⟩
  refine le_iInf₂ fun g hg => ?_
  rw [h g hg]; simp

def cval (U : LocalCorrespondence.WD x 1) : x.W →* ℂ where
  toFun g := U.ρ g 0 0
  map_one' := by simp
  map_mul' g h := by simp [map_mul, Matrix.mul_apply]

theorem cval_ne_zero (U : LocalCorrespondence.WD x 1) (g : x.W) : cval U g ≠ 0 := fun h => by
  have := (cval U).map_mul g g⁻¹
  rw [mul_inv_cancel, map_one, h, zero_mul] at this
  exact one_ne_zero this

theorem cval_eq_of_deg_eq {U : LocalCorrespondence.WD x 1} (h : U.Unr) {g k : x.W} (e : deg g = deg k) : cval U g = cval U k := by
  have h1 : cval U (g * k⁻¹) = 1 := by
    show U.ρ _ 0 0 = 1
    rw [rho_one h (by rw [deg_mul, deg_inv, e, add_neg_cancel])]; simp
  calc cval U g = cval U (g * k⁻¹ * k) := by rw [inv_mul_cancel_right]
    _ = cval U k := by rw [map_mul, h1, one_mul]

theorem sum_mat {U : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum U 0 V) :
    ∃ J : Matrix (Fin n) (Fin n) ℂ, IsUnit J ∧
      V.N * J = J * Matrix.diagonal (fun i => (U i).N 0 0) ∧
      ∀ g, V.ρ g * J = J * Matrix.diagonal (fun i => cval (U i) g) := by
  obtain ⟨-, j, hspan, hj⟩ := h
  let J : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a i => j i a 0
  have hr : LinearMap.range J.mulVecLin = ⊤ := by
    refine eq_top_iff.2 (hspan ▸ iSup_le fun i => ?_)
    rintro _ ⟨v, rfl⟩
    refine ⟨Pi.single i (v 0), ?_⟩
    ext a
    simp [J, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hu : IsUnit J := Matrix.mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 hr)
  refine ⟨J, hu, ?_, fun g => ?_⟩
  · ext a i
    rw [Matrix.mul_diagonal]
    have := congrFun (congrFun (hj i).1 a) 0
    simpa [J, Matrix.mul_apply] using this
  · ext a i
    rw [Matrix.mul_diagonal]
    have := congrFun (congrFun ((hj i).2 g) a) 0
    simpa [J, Matrix.mul_apply, nrm, cval] using this

theorem sum_of_mat {U : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n} (J : Matrix (Fin n) (Fin n) ℂ) (hu : IsUnit J)
    (hN : V.N * J = J * Matrix.diagonal (fun i => (U i).N 0 0))
    (hρ : ∀ g, V.ρ g * J = J * Matrix.diagonal (fun i => cval (U i) g)) : LocalCorrespondence.WD.IsSum U 0 V := by
  refine ⟨by simp, fun i => Matrix.of fun a _ => J a i, ?_, fun i => ⟨?_, fun g => ?_⟩⟩
  · refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨u, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu v
    have e : J *ᵥ u = ∑ i, (Matrix.of fun a (_ : Fin 1) => J a i).mulVecLin (fun _ => u i) := by
      ext a; simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
  · ext a b
    obtain rfl : b = 0 := Subsingleton.elim _ _
    have := congrFun (congrFun hN a) i
    rw [Matrix.mul_diagonal] at this
    simpa [Matrix.mul_apply] using this
  · ext a b
    obtain rfl : b = 0 := Subsingleton.elim _ _
    have := congrFun (congrFun (hρ g) a) i
    rw [Matrix.mul_diagonal] at this
    simpa [Matrix.mul_apply, nrm, cval] using this

theorem sum_unr {U : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n} (hV : V.Unr) (h : LocalCorrespondence.WD.IsSum U 0 V) (i : Fin n) :
    (U i).Unr := by
  obtain ⟨J, hu, hN, hρ⟩ := sum_mat h
  refine unr_of ?_ fun g hg => ?_
  · rw [hV.1, zero_mul] at hN
    have := congrFun (congrFun (hu.mul_right_eq_zero.1 hN.symm) i) i
    rw [Matrix.diagonal_apply_eq] at this
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    exact this
  · have e := hρ g
    rw [rho_one hV hg, one_mul] at e
    have := congrFun (congrFun (hu.mul_eq_left.1 e.symm) i) i
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at this
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    exact this.trans (Matrix.one_apply_eq _).symm

theorem sum_roots {U : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum U 0 V) (g : x.W) :
    (V.ρ g).charpoly.roots = (Finset.univ : Finset (Fin n)).val.map (fun i => cval (U i) g) := by
  obtain ⟨J, hu, -, hρ⟩ := sum_mat h
  obtain ⟨J, rfl⟩ := hu
  have e : V.ρ g = J.val * Matrix.diagonal (fun i => cval (U i) g) * J⁻¹.val := by
    rw [← hρ g, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.2 fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

theorem sum_perm {U : Fin n → LocalCorrespondence.WD x 1} {V : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum U 0 V) (e : Fin n ≃ Fin n) :
    LocalCorrespondence.WD.IsSum (fun i => U (e i)) 0 V := by
  obtain ⟨h1, j, hs, hj⟩ := h
  refine ⟨by simp, fun i => j (e i), ?_, fun i => hj (e i)⟩
  rw [← hs]
  exact e.iSup_comp (g := fun i => LinearMap.range (j i).mulVecLin)

theorem exists_perm {c d : Fin n → ℂ}
    (h : (Finset.univ : Finset (Fin n)).val.map c = (Finset.univ : Finset (Fin n)).val.map d) :
    ∃ e : Fin n ≃ Fin n, ∀ i, c (e i) = d i := by
  have hc : ∀ z, Nonempty ({i // d i = z} ≃ {i // c i = z}) := fun z => by
    have e := congrArg (Multiset.count z) h
    rw [Multiset.count_map, Multiset.count_map] at e
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, eq_comm] using e.symm
  exact ⟨Equiv.ofFiberEquiv fun z => (hc z).some, fun i => Equiv.ofFiberEquiv_map _ i⟩

def inverseCharacter₅ (U : LocalCorrespondence.WD x 1) : LocalCorrespondence.WD x 1 where
  ρ := { toFun := fun g => Matrix.scalar (Fin 1) (cval U g)⁻¹
         map_one' := by simp
         map_mul' := fun g h => by rw [map_mul, mul_inv, map_mul] }
  N := 0
  smooth := by
    convert U.smooth using 1
    ext g
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have h0 : (cval U g)⁻¹ = 1 := by simpa using congrFun (congrFun h 0) 0
      ext a b
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      exact (inv_eq_one.1 h0).trans (Matrix.one_apply_eq _).symm
    · intro h
      show Matrix.scalar (Fin 1) (cval U g)⁻¹ = 1
      rw [show cval U g = U.ρ g 0 0 from rfl, h]; simp
  nil := IsNilpotent.zero
  rel := fun g => by simp
  ss := fun g => by
    rw [Module.End.isSemisimple_iff]
    intro p hp
    obtain ⟨q, hq⟩ := p.exists_isCompl
    refine ⟨q, fun v hv => ?_, hq⟩
    show Matrix.scalar (Fin 1) (cval U g)⁻¹ *ᵥ v ∈ q
    rw [show Matrix.scalar (Fin 1) (cval U g)⁻¹ *ᵥ v = (cval U g)⁻¹ • v by
      ext a; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]]
    exact q.smul_mem _ hv

theorem cval_inverseCharacter (U : LocalCorrespondence.WD x 1) (g : x.W) : cval (inverseCharacter₅ U) g = (cval U g)⁻¹ := by
  show Matrix.scalar (Fin 1) (cval U g)⁻¹ 0 0 = _
  simp

theorem sum_dual {U : Fin n → LocalCorrespondence.WD x 1} {V V' : LocalCorrespondence.WD x n} (hN : V.N = 0) (h : LocalCorrespondence.WD.IsSum U 0 V)
    (hd : LocalCorrespondence.WD.IsDual V V') : LocalCorrespondence.WD.IsSum (fun i => inverseCharacter₅ (U i)) 0 V' := by
  obtain ⟨J, hu, -, hρ⟩ := sum_mat h
  obtain ⟨B, hB, hB'⟩ := hd
  have hu' : IsUnit (Jᵀ * B.val) := ((Matrix.isUnit_transpose J).2 hu).mul B.isUnit
  obtain ⟨K, hK⟩ := hu'
  have hN' : V'.N = 0 := by
    rw [hN, Matrix.transpose_zero, zero_mul, eq_comm, neg_eq_zero] at hB
    exact B.isUnit.mul_right_eq_zero.1 hB
  refine sum_of_mat K⁻¹.val K⁻¹.isUnit (by rw [hN']; simp [inverseCharacter₅]) fun g => ?_
  have e1 : Matrix.diagonal (fun i => cval (U i) g) * (K.val * V'.ρ g) = K.val := by
    have ht := congrArg Matrix.transpose (hρ g)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose] at ht
    rw [hK, ← mul_assoc, ← mul_assoc, ← ht, mul_assoc, mul_assoc, ← mul_assoc ((V.ρ g)ᵀ), hB']
  have e2 : K.val * V'.ρ g = Matrix.diagonal (fun i => (cval (U i) g)⁻¹) * K.val := by
    conv_rhs => rw [← e1]
    rw [← mul_assoc, Matrix.diagonal_mul_diagonal]
    simp [inv_mul_cancel₀ (cval_ne_zero _ g), Matrix.diagonal_one]
  simp only [cval_inverseCharacter]
  calc V'.ρ g * K⁻¹.val = K⁻¹.val * (K.val * V'.ρ g) * K⁻¹.val := by rw [Units.inv_mul_cancel_left]
    _ = _ := by rw [e2, mul_assoc, mul_assoc, Units.mul_inv, mul_one]

theorem dual_unr {V V' : LocalCorrespondence.WD x n} (hV : V.Unr)
    (hd : LocalCorrespondence.WD.IsDual V V') : V'.Unr := by
  obtain ⟨B, hB, hB'⟩ := hd
  refine unr_of ?_ fun g hg => ?_
  · rw [hV.1, Matrix.transpose_zero, zero_mul, eq_comm, neg_eq_zero] at hB
    exact B.isUnit.mul_right_eq_zero.1 hB
  · have e := hB' g
    rw [rho_one hV hg, Matrix.transpose_one, one_mul] at e
    exact B.isUnit.mul_eq_left.1 e

theorem isSemisimple_transpose₂ (M : Matrix (Fin n) (Fin n) ℂ) (h : Module.End.IsSemisimple M.mulVecLin) :
    Module.End.IsSemisimple Mᵀ.mulVecLin := by
  have e : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (p : Polynomial ℂ),
      Polynomial.aeval A.mulVecLin p = Matrix.toLinAlgEquiv' (Polynomial.aeval A p) := fun A p =>
    Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom A p
  have et : ∀ p : Polynomial ℂ, Polynomial.aeval Mᵀ p = (Polynomial.aeval M p)ᵀ := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.transpose_add]
    | monomial k a => simp [Polynomial.aeval_monomial, Matrix.transpose_pow, Algebra.algebraMap_eq_smul_one]
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := minpoly ℂ M.mulVecLin) h.minpoly_squarefree ?_
  have h0 : Polynomial.aeval M (minpoly ℂ M.mulVecLin) = 0 :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).injective (by rw [← e, minpoly.aeval, map_zero])
  rw [e, et, h0, Matrix.transpose_zero, map_zero]

theorem ex_dual {V : LocalCorrespondence.WD x n} (hN : V.N = 0) : ∃ V' : LocalCorrespondence.WD x n, LocalCorrespondence.WD.IsDual V V' := by
  refine ⟨{ ρ := { toFun := fun g => (V.ρ g⁻¹)ᵀ
                   map_one' := by simp
                   map_mul' := fun g h => by rw [_root_.mul_inv_rev, map_mul, Matrix.transpose_mul] }
            N := 0
            smooth := ?_
            nil := IsNilpotent.zero
            rel := fun g => by simp
            ss := fun g => isSemisimple_transpose₂ _ (V.ss g⁻¹) }, 1, by simp [hN], fun g => ?_⟩
  · convert V.smooth using 1
    ext g
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Set.mem_ofPred_eq, Matrix.transpose_eq_one]
    constructor
    · intro h
      have := map_mul V.ρ g g⁻¹
      rw [mul_inv_cancel, map_one, h, mul_one] at this
      exact this.symm
    · intro h
      have := map_mul V.ρ g g⁻¹
      rw [mul_inv_cancel, map_one, h, one_mul] at this
      exact this.symm
  · show (V.ρ g)ᵀ * (1 : Matrix (Fin n) (Fin n) ℂ) * (V.ρ g⁻¹)ᵀ = 1
    rw [mul_one, ← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.transpose_one]

end ArtinGaloisProofs.F13_zero
