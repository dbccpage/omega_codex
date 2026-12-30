import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.TorsionLimits
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks

open scoped Matrix TensorProduct
open Polynomial PadicHodge

namespace ArtinAllFieldsProofs.AdjointTwistPeriodVanishing₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem semi {R : Type} [CommRing R] {n : ℕ} {K : Type} [CommRing K] [Algebra K R]
    {A B Z : Matrix (Fin n) (Fin n) R} (h : A * Z = Z * B) (Q : K[X]) : aeval A Q * Z = Z * aeval B Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, add_mul, mul_add, hP, hQ]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial]
    have hk : SemiconjBy Z B A := h.symm
    have := hk.pow_right k
    rw [mul_assoc, ← this.eq, ← mul_assoc, ← mul_assoc, Algebra.commutes]

theorem sylvester {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (α : Fin n → K) (hA : A.charpoly = ∏ i, (X - C (α i))) (c : K) (hc : c ≠ 0) (hne : ∀ a b, α a ≠ c * α b)
    (Z : Matrix (Fin n) (Fin n) R) (h : A.map (algebraMap K R) * Z = Z * (c • A.map (algebraMap K R))) : Z = 0 := by
  set A' := A.map (algebraMap K R) with hA'
  have hmap : (Algebra.ofId K R).mapMatrix A = A' := rfl
  have h0 : aeval A' A.charpoly = 0 := by
    rw [← hmap, aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  set Q' : K[X] := A.charpoly.comp (C c⁻¹ * X) with hQ'
  have h1 : aeval (c • A') Q' = 0 := by
    rw [hQ', aeval_comp, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_smul, inv_mul_cancel₀ hc, one_smul, h0]
  have cop : IsCoprime A.charpoly Q' := by
    rw [hQ', hA, prod_comp]
    refine IsCoprime.prod_left fun a _ => IsCoprime.prod_right fun b _ => ?_
    have e : (X - C (α b)).comp (C c⁻¹ * X) = C c⁻¹ * (X - C (c * α b)) := by
      rw [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [e, isCoprime_mul_unit_left_right (isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero hc)))]
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (hne a b)))
  obtain ⟨u, v, huv⟩ := cop
  have e : aeval (c • A') A.charpoly * aeval (c • A') u = 1 := by
    have := congrArg (aeval (c • A')) huv
    rw [map_add, map_mul, map_mul, h1, mul_zero, add_zero, map_one] at this
    rw [← map_mul, mul_comm, map_mul, this]
  have s := semi h A.charpoly
  rw [h0, zero_mul] at s
  calc Z = Z * (aeval (c • A') A.charpoly * aeval (c • A') u) := by rw [e, mul_one]
    _ = 0 := by rw [← mul_assoc, ← s, zero_mul]

theorem no_inv (hX : EichlerShimuraIwahori.FixPhi p) {n : ℕ} {H : Subgroup (Γ p)} {f : ℕ} {V : LRep p n} {A : Matrix (Fin n) (Fin n) (Qp p)}
    (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hFm : EichlerShimuraIwahori.HasFrobeniusMatrix H V f A) (α : Fin n → Qp p)
    (hA : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (α i))) (hne : ∀ a b, α a ≠ (p : Qp p) ^ f * α b)
    (Y : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p))
    (hσ : ∀ g ∈ H, (V g).val.map (algebraMap (Qp p) _) * Y.map (coeffTensorMap (Qp p) (σB g)) *
      ((V g)⁻¹).val.map (algebraMap (Qp p) _) = Y)
    (hφ : Y.map (coeffTensorMap (Qp p) (φB (p := p))) = (p : EichlerShimuraIwahori.BQ p) • Y) : Y = 0 := by
  obtain ⟨W, hWσ, hWφ⟩ := hFm
  set Wi := W⁻¹.val with hWi
  have w1 : W.val * Wi = 1 := W.mul_inv
  have w2 : Wi * W.val = 1 := W.inv_mul
  set Z := Wi * Y * W.val with hZ
  have hZσ : ∀ g ∈ H, Z.map (coeffTensorMap (Qp p) (σB g)) = Z := fun g hg => by
    set σ := (coeffTensorMap (Qp p) (σB (p := p) g)).mapMatrix (m := Fin n) with hσdef
    set R := (V g).val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) with hRdef
    set R' := ((V g)⁻¹).val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) with hR'def
    have r1 : R * R' = 1 := by
      rw [hRdef, hR'def, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have r2 : R' * R = 1 := mul_eq_one_comm.1 r1
    have a1 : R * σ W.val = W.val := hWσ g hg
    have a2 : σ W.val = R' * W.val := by
      conv_rhs => rw [← a1]
      rw [← mul_assoc, r2, one_mul]
    have a3 : σ Wi = Wi * R := by
      have e : σ W.val * σ Wi = 1 := by rw [← map_mul, w1, map_one]
      rw [a2] at e
      calc σ Wi = (Wi * R) * (R' * W.val) * σ Wi := by
            rw [show (Wi * R) * (R' * W.val) = Wi * (R * R') * W.val by simp only [mul_assoc], r1, mul_one, w2, one_mul]
        _ = Wi * R := by rw [mul_assoc, e, mul_one]
    change σ Z = Z
    rw [hZ, map_mul, map_mul, a2, a3]
    calc Wi * R * σ Y * (R' * W.val) = Wi * (R * σ Y * R') * W.val := by simp only [mul_assoc]
      _ = Wi * Y * W.val := by rw [show R * σ Y * R' = Y from hσ g hg]
  set F := (coeffTensorMap (Qp p) (φB (p := p)) ^ f) with hF
  have hFc : ∀ x, F x = (coeffTensorMap (Qp p) (φB (p := p)))^[f] x := fun x => by rw [hF, AlgHom.coe_pow]
  have fZ : F.mapMatrix Z = Z := Matrix.ext fun i j => (hFc _).trans
    ((hX H f hH hR).1 _ fun g hg => congrFun (congrFun (hZσ g hg) i) j)
  have fY : F.mapMatrix Y = (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((p : Qp p) ^ f)) • Y := Matrix.ext fun i j => by
    rw [map_pow, map_natCast]
    exact (hFc _).trans (PeriodModule.FrobeniusMatrixComparison.iter_u _ (congrFun (congrFun hφ i) j) f)
  have fW : F.mapMatrix W.val = W.val * A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) := by
    rw [← hWφ]; exact Matrix.ext fun i j => hFc _
  have eWZ : W.val * Z = Y * W.val := by rw [hZ, ← mul_assoc, ← mul_assoc, w1, one_mul]
  clear_value Z
  have e := congrArg F.mapMatrix eWZ
  rw [map_mul, map_mul, fW, fZ, fY, smul_mul_assoc, ← mul_assoc Y, ← eWZ, algebraMap_smul] at e
  have e2 : A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * Z = Z * ((p : Qp p) ^ f • A.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p))) := by
    have := congrArg (Wi * ·) e
    simpa only [← mul_assoc, w2, one_mul, mul_smul_comm, smul_mul_assoc] using this
  have z0 := sylvester A α hA _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) hne Z e2
  rw [z0, mul_zero] at eWZ
  calc Y = Y * W.val * Wi := by rw [mul_assoc, w1, mul_one]
    _ = 0 := by rw [← eWZ, zero_mul]

theorem no_per (hX : EichlerShimuraIwahori.FixPhi p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {H : Subgroup (Γ p)} {f : ℕ}
    {V : LRep p n} {A : Matrix (Fin n) (Fin n) (Qp p)} (ρ : Γ p → GL (Fin n) (OE E))
    (hρ : ∀ g ∈ H, (ρ g).val.map Subtype.val = (V g).val)
    (hH : IsOpen (H : Set (Γ p))) (hR : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hFm : EichlerShimuraIwahori.HasFrobeniusMatrix H V f A) (α : Fin n → Qp p)
    (hA : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (α i))) (hne : ∀ a b, α a ≠ (p : Qp p) ^ f * α b) (g' : ℕ) :
    ¬ PeriodModule.HasPer H (PeriodModule.cyclotomicTwist₂ 1 (PeriodModule.adR ρ)) (AlgHom.id ℤ_[p] (OE E)) g' 0 := by
  rintro ⟨x, ⟨hxφ, hxg, -⟩, hx0⟩
  obtain ⟨G, a1, a2, a3, a4, a5⟩ := PeriodModule.IntegralDualBasis.ex_G (p := p) E
  set u := G (tB p (OE E)) with hu
  set v := ((a2.unit⁻¹ : (EichlerShimuraIwahori.BQ p)ˣ) : EichlerShimuraIwahori.BQ p) with hv
  have uv : u * v = 1 := a2.mul_val_inv
  have φu : coeffTensorMap (Qp p) (φB (p := p)) u = p * u := by
    change algClosureTensorMap φB _ = _
    rw [hu, ← a4, t_phi, map_mul, map_natCast]
  have φv : coeffTensorMap (Qp p) (φB (p := p)) v * p = v := by
    have := congrArg (coeffTensorMap (Qp p) (φB (p := p))) uv
    rw [map_mul, map_one, φu] at this
    calc _ = coeffTensorMap (Qp p) (φB (p := p)) v * p * (u * v) := by rw [uv, mul_one]
      _ = (p * u * coeffTensorMap (Qp p) (φB (p := p)) v) * v := by ring
      _ = v := by rw [this, one_mul]
  let Y : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p) := Matrix.of fun a b => G (x (a, b))
  let T : EichlerShimuraIwahori.BQ p := u * v ^ g'
  have hφY : (T • Y).map (coeffTensorMap (Qp p) (φB (p := p))) = (p : EichlerShimuraIwahori.BQ p) • (T • Y) := Matrix.ext fun a b => by
    have e : coeffTensorMap (Qp p) (φB (p := p)) (G (x (a, b))) = (p : EichlerShimuraIwahori.BQ p) ^ g' * G (x (a, b)) := by
      change algClosureTensorMap φB _ = _
      rw [← a4]
      change G (BreuilKisin.fB _ (x (a, b))) = _
      rw [hxφ, map_mul, map_pow, map_natCast]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Y, T, Matrix.of_apply, map_mul, map_pow, φu, e]
    conv_rhs => rw [← φv, mul_pow]
    ring
  have hσY : ∀ g ∈ H, (V g).val.map (algebraMap (Qp p) _) * (T • Y).map (coeffTensorMap (Qp p) (σB g)) *
      ((V g)⁻¹).val.map (algebraMap (Qp p) _) = T • Y := fun g hg => by
    set κ := G (W.zB p (OE E) (chi g)) with hκ
    have σu : coeffTensorMap (Qp p) (σB g) u = κ * u := by
      change algClosureTensorMap (σB g) _ = _
      rw [hu, ← a3, W.σ_t, map_mul]
    have σv : coeffTensorMap (Qp p) (σB g) v * κ = v := by
      have := congrArg (coeffTensorMap (Qp p) (σB g)) uv
      rw [map_mul, map_one, σu] at this
      calc _ = coeffTensorMap (Qp p) (σB g) v * κ * (u * v) := by rw [uv, mul_one]
        _ = (κ * u * coeffTensorMap (Qp p) (σB g) v) * v := by ring
        _ = v := by rw [this, one_mul]
    have ga : ∀ a : OE E, G (BreuilKisin.aB (OE E) a) = algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (a : Qp p) := a1
    have gκ : algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) ((algebraMap ℤ_[p] (OE E) ((PeriodModule.chU g ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p])) : Qp p) = κ := by
      rw [← ga, hκ, zpow_one]
      exact congrArg (fun z => G (rB p (OE E) z)) (aR_alg _)
    have hinv : ((ρ g)⁻¹).val.map Subtype.val = ((V g)⁻¹).val := by
      refine (left_inv_eq_right_inv (a := (V g).val) (V g).inv_mul ?_).symm
      rw [← hρ g hg]
      have := congrArg ((OE E).val.toRingHom.mapMatrix) (ρ g).mul_inv
      rw [map_mul, map_one] at this
      exact this
    set R := (V g).val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) with hRdef
    set R' := ((V g)⁻¹).val.map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) with hR'def
    have key : κ • (R * Y.map (coeffTensorMap (Qp p) (σB g)) * R') = κ ^ g' • Y := Matrix.ext fun a b => by
      have e := congrArg G (congrFun (hxg g hg) (a, b))
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow] at e
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, Y, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Eq.trans ?_ e
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ga]
      simp only [PeriodModule.cyclotomicTwist₂, PeriodModule.adR, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, map_mul, map_mul, gκ, hRdef, hR'def, ← hρ g hg, ← hinv]
      simp only [Matrix.map_apply]
      rw [show G (BreuilKisin.gB (OE E) g (x (i, j))) = coeffTensorMap (Qp p) (σB g) (G (x (i, j))) from a3 g _]
      ring
    have eT : (T • Y).map (coeffTensorMap (Qp p) (σB g)) =
        (u * coeffTensorMap (Qp p) (σB g) v ^ g') • (κ • Y.map (coeffTensorMap (Qp p) (σB g))) := Matrix.ext fun a b => by
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, T, map_mul, map_pow, σu]
      ring
    rw [eT, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, key, smul_smul, mul_assoc, ← mul_pow, σv]
  have h0 := no_inv hX hH hR hFm α hA hne _ hσY hφY
  refine hx0 (funext fun ab => a5 ?_)
  rw [Pi.zero_apply, map_zero]
  have hT : IsUnit T := a2.mul ((a2.unit⁻¹).isUnit.pow g')
  have e : T * G (x ab) = 0 := congrFun (congrFun h0 ab.1) ab.2
  exact hT.mul_left_eq_zero.1 (by rw [mul_comm]; exact e) 

end
end ArtinAllFieldsProofs.AdjointTwistPeriodVanishing₂
