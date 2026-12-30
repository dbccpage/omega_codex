import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LetterPolynomialDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices
open CategoryTheory

section Gen
variable {F : Type} [Field F]

theorem comm_apply {Y Y' : ArtinAllFields.OperatorCalculus.Cx F} (A : Y ⟶ Y') (a b : ℤ) (v : Y.X a) :
    (Y'.d a b).hom ((A.f a).hom v) = (A.f b).hom ((Y.d a b).hom v) := by
  have h := congrArg (fun f => f.hom v) (A.comm a b)
  exact h

theorem d_apply_d_apply (Y : ArtinAllFields.OperatorCalculus.Cx F) (a b c : ℤ) (v : Y.X a) : (Y.d b c).hom ((Y.d a b).hom v) = 0 := by
  have h := congrArg (fun f => f.hom v) (Y.d_comp_d a b c)
  exact h

structure Split (Y : ArtinAllFields.OperatorCalculus.Cx F) (i : ℤ) (m : ℕ) where
  z : Fin m → Y.X i
  π : Fin m → (Y.X i →ₗ[F] F)
  σ : Y.X i →ₗ[F] Y.X (i - 1)
  τ : Y.X (i + 1) →ₗ[F] Y.X i
  hz : ∀ j, (Y.d i (i + 1)).hom (z j) = 0
  hπd : ∀ j, (π j) ∘ₗ (Y.d (i - 1) i).hom = 0
  hπz : ∀ j l, π j (z l) = if j = l then 1 else 0
  hid : LinearMap.id = ∑ j, (π j).smulRight (z j) + (Y.d (i - 1) i).hom ∘ₗ σ + τ ∘ₗ (Y.d i (i + 1)).hom

namespace Split
variable {Y : ArtinAllFields.OperatorCalculus.Cx F} {i : ℤ} {m : ℕ} (S : Split Y i m)

theorem eq_sum_add_boundary_add_homotopy (v : Y.X i) :
    v = ∑ j, S.π j v • S.z j + (Y.d (i - 1) i).hom (S.σ v) + S.τ ((Y.d i (i + 1)).hom v) := by
  have h := congrArg (fun f => f v) S.hid
  simpa [LinearMap.sum_apply] using h

theorem hπd_apply (j : Fin m) (y : Y.X (i - 1)) : S.π j ((Y.d (i - 1) i).hom y) = 0 := by
  have h := congrArg (fun f => f y) (S.hπd j)
  simpa using h

theorem cyc_apply (v : Y.X i) (hv : (Y.d i (i + 1)).hom v = 0) :
    v = ∑ j, S.π j v • S.z j + (Y.d (i - 1) i).hom (S.σ v) := by
  have h := S.eq_sum_add_boundary_add_homotopy v
  rw [hv, map_zero, add_zero] at h
  exact h

def mat (A : End Y) : Matrix (Fin m) (Fin m) F := fun j l => S.π j ((A.f i).hom (S.z l))

theorem mat_apply_cycle (A : End Y) (v : Y.X i) (hv : (Y.d i (i + 1)).hom v = 0) (j : Fin m) :
    S.π j ((A.f i).hom v) = ∑ l, S.mat A j l * S.π l v := by
  conv_lhs => rw [S.cyc_apply v hv]
  rw [map_add, map_sum, map_add, map_sum]
  have h1 : S.π j ((A.f i).hom ((Y.d (i - 1) i).hom (S.σ v))) = 0 := by
    rw [← comm_apply, S.hπd_apply]
  rw [h1, add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem mat_mul (A B : End Y) : S.mat (A * B) = S.mat A * S.mat B := by
  ext j l
  rw [Matrix.mul_apply]
  have hB : (Y.d i (i + 1)).hom ((B.f i).hom (S.z l)) = 0 := by
    rw [comm_apply, S.hz, map_zero]
  exact S.mat_apply_cycle A _ hB j

theorem mat_one : S.mat 1 = 1 := by
  ext j l
  simp only [mat, Matrix.one_apply]
  exact S.hπz j l

theorem mat_pow (A : End Y) (n : ℕ) : S.mat (A ^ n) = S.mat A ^ n := by
  induction n with
  | zero => simpa using S.mat_one
  | succ n ih => rw [pow_succ, pow_succ, S.mat_mul, ih]

theorem mat_add (A B : End Y) : S.mat (A + B) = S.mat A + S.mat B := by
  ext j l
  simp only [mat, Matrix.add_apply]
  rw [← map_add]
  rfl

theorem mat_smul (c : F) (A : End Y) : S.mat (c • A) = c • S.mat A := by
  ext j l
  simp only [mat, Matrix.smul_apply]
  show S.π j (c • (A.f i).hom (S.z l)) = _
  rw [map_smul]

theorem mat_zero : S.mat 0 = 0 := by
  ext j l
  simp only [mat, Matrix.zero_apply]
  exact map_zero _

theorem nil_iff (A : End Y) :
    (∃ n : ℕ, ∀ v, (Y.d i (i + 1)).hom v = 0 → ((A ^ n : End Y).f i).hom v ∈ LinearMap.range (Y.d (i - 1) i).hom) ↔
      IsNilpotent (S.mat A) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← S.mat_pow]
    ext j l
    obtain ⟨y, hy⟩ := hn (S.z l) (S.hz l)
    simp only [mat, Matrix.zero_apply]
    rw [← hy, S.hπd_apply]
  · rintro ⟨n, hn⟩
    refine ⟨n, fun v hv => ?_⟩
    set B : End Y := A ^ n
    have hB : S.mat B = 0 := by rw [S.mat_pow, hn]
    have hBv : (Y.d i (i + 1)).hom ((B.f i).hom v) = 0 := by rw [comm_apply, hv, map_zero]
    have hc : ∀ j, S.π j ((B.f i).hom v) = 0 := by
      intro j
      rw [S.mat_apply_cycle B v hv j, hB]
      simp
    refine ⟨S.σ ((B.f i).hom v), ?_⟩
    have h := S.cyc_apply _ hBv
    simp only [hc, zero_smul, Finset.sum_const_zero, zero_add] at h
    exact h.symm

end Split
end Gen

section Iso
variable {F : Type} [Field F]

theorem iso_inv_hom_apply {Y Y' : ArtinAllFields.OperatorCalculus.Cx F} (e : Y ≅ Y') (a : ℤ) (v : Y.X a) :
    (e.inv.f a).hom ((e.hom.f a).hom v) = v := by
  have h : ((e.hom ≫ e.inv).f a).hom v = ((𝟙 Y : Y ⟶ Y).f a).hom v := by rw [e.hom_inv_id]
  exact h

theorem iso_hom_inv_apply {Y Y' : ArtinAllFields.OperatorCalculus.Cx F} (e : Y ≅ Y') (a : ℤ) (v : Y'.X a) :
    (e.hom.f a).hom ((e.inv.f a).hom v) = v := by
  have h : ((e.inv ≫ e.hom).f a).hom v = ((𝟙 Y' : Y' ⟶ Y').f a).hom v := by rw [e.inv_hom_id]
  exact h

theorem comp_apply_f {Y Y' Y'' : ArtinAllFields.OperatorCalculus.Cx F} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (a : ℤ) (v : Y.X a) :
    ((f ≫ g).f a).hom v = (g.f a).hom ((f.f a).hom v) := rfl

namespace Split

def trans {Y Y' : ArtinAllFields.OperatorCalculus.Cx F} (e : Y ≅ Y') {i : ℤ} {m : ℕ} (S : Split Y i m) : Split Y' i m where
  z j := (e.hom.f i).hom (S.z j)
  π j := S.π j ∘ₗ (e.inv.f i).hom
  σ := (e.hom.f (i - 1)).hom ∘ₗ S.σ ∘ₗ (e.inv.f i).hom
  τ := (e.hom.f i).hom ∘ₗ S.τ ∘ₗ (e.inv.f (i + 1)).hom
  hz j := by rw [comm_apply, S.hz, map_zero]
  hπd j := by
    ext y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [← comm_apply, S.hπd_apply]
  hπz j l := by
    simp only [LinearMap.comp_apply]
    rw [iso_inv_hom_apply, S.hπz]
  hid := by
    ext v
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply]
    conv_lhs => rw [← iso_hom_inv_apply e i v, S.eq_sum_add_boundary_add_homotopy ((e.inv.f i).hom v)]
    rw [map_add, map_add, map_sum, comm_apply e.hom (i - 1) i, ← comm_apply e.inv]
    simp only [map_smul]

theorem mat_trans {Y Y' : ArtinAllFields.OperatorCalculus.Cx F} (e : Y ≅ Y') {i : ℤ} {m : ℕ} (S : Split Y i m) (A : End Y) (A' : End Y')
    (h : e.hom ≫ A' = A ≫ e.hom) : (S.trans e).mat A' = S.mat A := by
  ext j l
  have h1 : ((e.hom ≫ A').f i).hom (S.z l) = ((A ≫ e.hom).f i).hom (S.z l) := by rw [h]
  simp only [comp_apply_f] at h1
  show S.π j ((e.inv.f i).hom ((A'.f i).hom ((e.hom.f i).hom (S.z l)))) = S.π j ((A.f i).hom (S.z l))
  rw [h1, iso_inv_hom_apply]

end Split
end Iso

section BasePlain
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem smul_one_tmul {M : Type} [AddCommGroup M] [Module K M] (c : K) (a : L) (z : M) :
    (c • a) • ((1 : L) ⊗ₜ[K] z) = a ⊗ₜ[K] (c • z) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]

theorem baseChange_comp_eq_zero {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)
    (g : N →ₗ[K] K) (h : g ∘ₗ f = 0) (y : TensorProduct K L M) :
    TensorProduct.AlgebraTensorModule.rid K L L (g.baseChange L (f.baseChange L y)) = 0 := by
  rw [← LinearMap.comp_apply (g.baseChange L), ← LinearMap.baseChange_comp, h, LinearMap.baseChange_zero,
    LinearMap.zero_apply, map_zero]

end BasePlain

section Base
variable {K L : Type} [Field K] [Field L] (ψ : K →+* L)

namespace Split
variable {Y : ArtinAllFields.OperatorCalculus.Cx K} {i : ℤ} {m : ℕ}

theorem baseChange_homotopy_identity_apply (S : Split Y i m) (a : L) (v : Y.X i) :
    letI := ψ.toAlgebra
    (a ⊗ₜ[K] v : TensorProduct K L (Y.X i)) =
      ∑ j, (TensorProduct.AlgebraTensorModule.rid K L L ((S.π j).baseChange L (a ⊗ₜ[K] v))) • ((1 : L) ⊗ₜ[K] S.z j) +
        (Y.d (i - 1) i).hom.baseChange L (S.σ.baseChange L (a ⊗ₜ[K] v)) +
        S.τ.baseChange L ((Y.d i (i + 1)).hom.baseChange L (a ⊗ₜ[K] v)) := by
  letI := ψ.toAlgebra
  conv_lhs => rw [S.eq_sum_add_boundary_add_homotopy v]
  simp only [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_sum, smul_one_tmul]

theorem baseChange_homotopy_identity (S : Split Y i m) :
    letI := ψ.toAlgebra
    (LinearMap.id : TensorProduct K L (Y.X i) →ₗ[L] TensorProduct K L (Y.X i)) =
      ∑ j, ((TensorProduct.AlgebraTensorModule.rid K L L).toLinearMap ∘ₗ (S.π j).baseChange L).smulRight
          ((1 : L) ⊗ₜ[K] S.z j) +
        (Y.d (i - 1) i).hom.baseChange L ∘ₗ S.σ.baseChange L + S.τ.baseChange L ∘ₗ (Y.d i (i + 1)).hom.baseChange L := by
  letI := ψ.toAlgebra
  refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
  simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.smulRight_apply, LinearEquiv.coe_coe]
  exact S.baseChange_homotopy_identity_apply ψ a v

def base (S : Split Y i m) : Split ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj Y) i m :=
  letI := ψ.toAlgebra
  { z := fun j => ((1 : L) ⊗ₜ[K] S.z j : TensorProduct K L (Y.X i))
    π := fun j => (TensorProduct.AlgebraTensorModule.rid K L L).toLinearMap ∘ₗ (S.π j).baseChange L
    σ := S.σ.baseChange L
    τ := S.τ.baseChange L
    hz := fun j => by
      show (Y.d i (i + 1)).hom.baseChange L ((1 : L) ⊗ₜ[K] S.z j) = 0
      rw [LinearMap.baseChange_tmul, S.hz, TensorProduct.tmul_zero]
    hπd := fun j => LinearMap.ext fun y => baseChange_comp_eq_zero (Y.d (i - 1) i).hom (S.π j) (S.hπd j) y
    hπz := fun j l => by
      show TensorProduct.AlgebraTensorModule.rid K L L ((S.π j).baseChange L ((1 : L) ⊗ₜ[K] S.z l)) = _
      rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, S.hπz]
      split_ifs <;> simp
    hid := S.baseChange_homotopy_identity ψ }

theorem mat_base (S : Split Y i m) (A : End Y) :
    (S.base ψ).mat ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map A) = (S.mat A).map ψ := by
  letI := ψ.toAlgebra
  ext j l
  show TensorProduct.AlgebraTensorModule.rid K L L ((S.π j).baseChange L ((A.f i).hom.baseChange L ((1 : L) ⊗ₜ[K] S.z l))) = _
  rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def,
    mul_one, RingHom.algebraMap_toAlgebra]
  rfl

end Split
end Base

section Kill
variable {F : Type} [Field F]

def Kill {P P0 : ArtinAllFields.OperatorCalculus.Cx F} (r : P ⟶ P0) (E : End P) : Prop :=
  ∀ (k : ℤ) (v : P.X k), (r.f k).hom v = 0 → (P.d k (k + 1)).hom v = 0 →
    ∃ y, (r.f (k - 1)).hom y = 0 ∧ (P.d (k - 1) k).hom y = (E.f k).hom v

theorem kill_zero {P P0 : ArtinAllFields.OperatorCalculus.Cx F} (r : P ⟶ P0) : Kill r 0 :=
  fun _ _ _ _ => ⟨0, map_zero _, by rw [map_zero]; rfl⟩

theorem kill_add {P P0 : ArtinAllFields.OperatorCalculus.Cx F} (r : P ⟶ P0) (E1 E2 : End P) (h1 : Kill r E1) (h2 : Kill r E2) :
    Kill r (E1 + E2) := fun k v hr hd => by
  obtain ⟨y1, hy1, hy1'⟩ := h1 k v hr hd
  obtain ⟨y2, hy2, hy2'⟩ := h2 k v hr hd
  exact ⟨y1 + y2, by rw [map_add, hy1, hy2, add_zero], by rw [map_add, hy1', hy2']; rfl⟩

theorem kill_smul {P P0 : ArtinAllFields.OperatorCalculus.Cx F} (r : P ⟶ P0) (c : F) (E : End P) (h : Kill r E) : Kill r (c • E) :=
  fun k v hr hd => by
  obtain ⟨y, hy, hy'⟩ := h k v hr hd
  exact ⟨c • y, by rw [map_smul, hy, smul_zero], by rw [map_smul, hy']; rfl⟩

theorem kill_trans {P P0 P' P0' : ArtinAllFields.OperatorCalculus.Cx F} (eP : P ≅ P') (e0 : P0 ≅ P0') (r : P ⟶ P0) (r' : P' ⟶ P0')
    (hr : eP.hom ≫ r' = r ≫ e0.hom) (E : End P) (E' : End P') (hE : eP.hom ≫ E' = E ≫ eP.hom) (h : Kill r E) :
    Kill r' E' := by
  intro k v hrv hdv
  have hv : (eP.hom.f k).hom ((eP.inv.f k).hom v) = v := iso_hom_inv_apply eP k v
  have hr0 : (r.f k).hom ((eP.inv.f k).hom v) = 0 := by
    have h1 : ((eP.hom ≫ r').f k).hom ((eP.inv.f k).hom v) = ((r ≫ e0.hom).f k).hom ((eP.inv.f k).hom v) := by rw [hr]
    simp only [comp_apply_f, hv, hrv] at h1
    have h2 := congrArg (e0.inv.f k).hom h1
    rw [iso_inv_hom_apply, map_zero] at h2
    exact h2.symm
  have hd0 : (P.d k (k + 1)).hom ((eP.inv.f k).hom v) = 0 := by rw [comm_apply, hdv, map_zero]
  obtain ⟨y, hy, hy'⟩ := h k _ hr0 hd0
  refine ⟨(eP.hom.f (k - 1)).hom y, ?_, ?_⟩
  · have h1 : ((eP.hom ≫ r').f (k - 1)).hom y = ((r ≫ e0.hom).f (k - 1)).hom y := by rw [hr]
    simp only [comp_apply_f] at h1
    rw [h1, hy, map_zero]
  · have h1 : ((eP.hom ≫ E').f k).hom ((eP.inv.f k).hom v) = ((E ≫ eP.hom).f k).hom ((eP.inv.f k).hom v) := by rw [hE]
    simp only [comp_apply_f, hv] at h1
    rw [comm_apply, hy', h1]

theorem kill_trans_iff {P P0 P' P0' : ArtinAllFields.OperatorCalculus.Cx F} (eP : P ≅ P') (e0 : P0 ≅ P0') (r : P ⟶ P0) (r' : P' ⟶ P0')
    (hr : eP.hom ≫ r' = r ≫ e0.hom) (E : End P) (E' : End P') (hE : eP.hom ≫ E' = E ≫ eP.hom) :
    Kill r E ↔ Kill r' E' := by
  refine ⟨kill_trans eP e0 r r' hr E E' hE, kill_trans eP.symm e0.symm r' r ?_ E' E ?_⟩
  · simp only [Iso.symm_hom]
    rw [Iso.inv_comp_eq, ← Category.assoc, hr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [Iso.symm_hom]
    rw [Iso.inv_comp_eq, ← Category.assoc, hE, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem comm_mul {Y Y' : ArtinAllFields.OperatorCalculus.Cx F} (h : Y ⟶ Y') (A1 A2 : End Y) (B1 B2 : End Y') (h1 : h ≫ B1 = A1 ≫ h)
    (h2 : h ≫ B2 = A2 ≫ h) : h ≫ (B1 * B2) = (A1 * A2) ≫ h := by
  rw [End.mul_def, End.mul_def, ← Category.assoc, h2, Category.assoc, h1, Category.assoc]

end Kill

section KillBase
variable {K L : Type} [Field K] [Field L] (ψ : K →+* L)

theorem kill_base {P P0 : ArtinAllFields.OperatorCalculus.Cx K} (r : P ⟶ P0) (E : End P) (h : Kill r E)
    (decomp : ∀ k : ℤ, ∃ (p : P.X k →ₗ[K] P.X k) (α : P0.X k →ₗ[K] P.X k) (β : P.X (k + 1) →ₗ[K] P.X k),
      (r.f k).hom ∘ₗ p = 0 ∧ (P.d k (k + 1)).hom ∘ₗ p = 0 ∧
        LinearMap.id = p + α ∘ₗ (r.f k).hom + β ∘ₗ (P.d k (k + 1)).hom) :
    Kill ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map r) ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map E) := by
  letI := ψ.toAlgebra
  intro k v hrv hdv
  change TensorProduct K L (P.X k) at v
  obtain ⟨p, α, β, hrp, hdp, hid⟩ := decomp k
  change (r.f k).hom.baseChange L v = 0 at hrv
  change (P.d k (k + 1)).hom.baseChange L v = 0 at hdv
  have key : ∀ x : TensorProduct K L (P.X k), ∃ y : TensorProduct K L (P.X (k - 1)),
      (r.f (k - 1)).hom.baseChange L y = 0 ∧
        (P.d (k - 1) k).hom.baseChange L y = (E.f k).hom.baseChange L (p.baseChange L x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _, by simp⟩
    | tmul a m =>
      have hr1 : (r.f k).hom (p m) = 0 := by
        have h0 := congrArg (fun f => f m) hrp
        simpa using h0
      have hd1 : (P.d k (k + 1)).hom (p m) = 0 := by
        have h0 := congrArg (fun f => f m) hdp
        simpa using h0
      obtain ⟨y, hy, hy'⟩ := h k (p m) hr1 hd1
      refine ⟨a ⊗ₜ y, ?_, ?_⟩
      · rw [LinearMap.baseChange_tmul, hy, TensorProduct.tmul_zero]
      · rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hy']
    | add x1 x2 h1 h2 =>
      obtain ⟨y1, hy1, hy1'⟩ := h1
      obtain ⟨y2, hy2, hy2'⟩ := h2
      exact ⟨y1 + y2, by rw [map_add, hy1, hy2, add_zero], by rw [map_add, map_add, map_add, hy1', hy2']⟩
  have hpv : p.baseChange L v = v := by
    have h0 := congrArg (fun f => f v) (congrArg (LinearMap.baseChange L) hid)
    simp only [LinearMap.baseChange_id, LinearMap.baseChange_add, LinearMap.baseChange_comp] at h0
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hrv, hdv, map_zero, map_zero,
      add_zero, add_zero, LinearMap.id_apply] at h0
    exact h0.symm
  obtain ⟨y, hy, hy'⟩ := key v
  rw [hpv] at hy'
  exact ⟨y, hy, hy'⟩

end KillBase

section Evl
open ArtinAllFields.EF.BlockStep₂

theorem operatorCombination_add {F : Type} [Field F] {O : Type*} {P : ArtinAllFields.OperatorCalculus.Cx F} (A : O → End P) (e e' : O →₀ F) :
    evalLetters (𝔄 := End P) (id : F → F) A (e + e') = evalLetters (id : F → F) A e + evalLetters (id : F → F) A e' := by
  unfold evalLetters
  simp only [id]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem operatorCombination_smul {F : Type} [Field F] {O : Type*} {P : ArtinAllFields.OperatorCalculus.Cx F} (A : O → End P) (c : F) (e : O →₀ F) :
    evalLetters (𝔄 := End P) (id : F → F) A (c • e) = c • evalLetters (id : F → F) A e := by
  unfold evalLetters
  simp only [id]
  rw [Finsupp.sum_smul_index' (h := fun ν c => c • A ν) (fun _ => zero_smul _ _), Finsupp.smul_sum]
  simp [mul_smul]

theorem evalLinear_zero {F : Type} [Field F] {O : Type*} {P : ArtinAllFields.OperatorCalculus.Cx F} (A : O → End P) :
    evalLetters (𝔄 := End P) (id : F → F) A (0 : O →₀ F) = 0 := by
  unfold evalLetters
  simp

theorem operatorCombination_f_apply {F : Type} [Field F] {O : Type*} {P : ArtinAllFields.OperatorCalculus.Cx F} (A : O → End P) (e : O →₀ F) (k : ℤ) (v : P.X k) :
    ((evalLetters (𝔄 := End P) (id : F → F) A e).f k).hom v = e.sum fun T c => c • ((A T).f k).hom v := by
  let ev : End P →+ P.X k := { toFun := fun E => (E.f k).hom v, map_zero' := rfl, map_add' := fun _ _ => rfl }
  show ev (e.sum fun T c => id c • A T) = _
  rw [map_finsuppSum]
  rfl

theorem comp_operatorCombination_comm {F : Type} [Field F] {O : Type*} {P P' : ArtinAllFields.OperatorCalculus.Cx F} (h : P ⟶ P') (A : O → End P) (A' : O → End P')
    (hA : ∀ T, h ≫ A' T = A T ≫ h) (e : O →₀ F) :
    h ≫ evalLetters (𝔄 := End P') (id : F → F) A' e = evalLetters (𝔄 := End P) (id : F → F) A e ≫ h := by
  unfold evalLetters Finsupp.sum
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Linear.comp_smul, Linear.smul_comp, hA]

theorem coeffComplexFunctor_map_smul {A A' : Type} [CommRing A] [CommRing A'] {φ : A →+* A'} (C : ArtinAllFields.OperatorCalculus.Coeff φ) {Y Y' : ArtinAllFields.OperatorCalculus.Cx A}
    (a : A) (f : Y ⟶ Y') : C.cx.map (a • f) = φ a • C.cx.map f := by
  ext i : 1
  exact C.smul a (f.f i)

theorem baseChange_map_operatorCombination {K L : Type} [Field K] [Field L] (ψ : K →+* L) {O : Type*} {P : ArtinAllFields.OperatorCalculus.Cx K} (A : O → End P) (e0 : O →₀ K) :
    (ArtinAllFields.OperatorCalculus.tens ψ).cx.map (evalLetters (𝔄 := End P) (id : K → K) A e0) =
      evalLetters (𝔄 := End ((ArtinAllFields.OperatorCalculus.tens ψ).cx.obj P)) (id : L → L) (fun T => (ArtinAllFields.OperatorCalculus.tens ψ).cx.map (A T))
        (e0.mapRange ψ ψ.map_zero) := by
  unfold evalLetters
  simp only [id]
  rw [Finsupp.sum_mapRange_index (h := fun ν c => c • (ArtinAllFields.OperatorCalculus.tens ψ).cx.map (A ν)) (fun _ => zero_smul _ _)]
  unfold Finsupp.sum
  rw [Functor.map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact coeffComplexFunctor_map_smul _ _ _

end Evl

end ArtinAllFieldsProofs.ComplexesToMatrices
