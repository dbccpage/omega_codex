import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.HeckeOperators
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem genEigenvector_iff_exists_pow {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (c : ℂ) (v : V) :
    GEv T c v ↔ ∃ m : ℕ, ((T - c • 1) ^ m) v = 0 := by
  refine exists_congr fun m => ?_
  rw [Module.End.coe_pow]
  rfl

theorem genEigenvector_transfer {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (Q : V →ₗ[ℂ] W)
    (M : Submodule ℂ V) (hi : ∀ v ∈ M, Q v = 0 → v = 0) {f : V → V} {g : W → W}
    (hM : ∀ v ∈ M, f v ∈ M) (hQ : ∀ v ∈ M, Q (f v) = g (Q v)) (c : ℂ) {v : V} (hv : v ∈ M) :
    GEv f c v ↔ GEv g c (Q v) := by
  refine exists_congr fun m => ?_
  have key : ∀ k : ℕ, (fun u => f u - c • u)^[k] v ∈ M ∧
      Q ((fun u => f u - c • u)^[k] v) = (fun u => g u - c • u)^[k] (Q v) := by
    intro k
    induction k with
    | zero => exact ⟨hv, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨M.sub_mem (hM _ ih.1) (M.smul_mem c ih.1), by rw [map_sub, map_smul, hQ _ ih.1, ih.2]⟩
  rw [← (key m).2]
  exact ⟨fun h => by rw [h, map_zero], hi _ (key m).1⟩

theorem genEigenvector_smul {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) {r : ℂ} (hr : r ≠ 0) (c : ℂ) (v : V) :
    GEv (r • T : Module.End ℂ V) (r * c) v ↔ GEv T c v := by
  rw [genEigenvector_iff_exists_pow, genEigenvector_iff_exists_pow]
  refine exists_congr fun m => ?_
  rw [mul_smul, ← smul_sub, smul_pow, LinearMap.smul_apply, smul_eq_zero_iff_right (pow_ne_zero m hr)]

theorem nil_add {V : Type} [AddCommGroup V] [Module ℂ V] {X Y : Module.End ℂ V} (h : Commute X Y) {v : V} {m k : ℕ}
    (hX : (X ^ m) v = 0) (hY : (Y ^ k) v = 0) : ((X + Y) ^ (m + k)) v = 0 := by
  rw [h.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Nat.cast_comm, Module.End.mul_apply]
  suffices (X ^ j * Y ^ (m + k - j)) v = 0 by rw [this, map_zero]
  rcases Nat.lt_or_ge j m with hj | hj
  · rw [show m + k - j = (m - j) + k by omega, pow_add, ← mul_assoc, Module.End.mul_apply, hY, map_zero]
  · rw [(h.pow_pow j (m + k - j)).eq, show X ^ j = X ^ (j - m) * X ^ m by rw [← pow_add]; congr 1; omega,
      Module.End.mul_apply, Module.End.mul_apply, hX, map_zero, map_zero]

theorem genEigenvector_mul {V : Type} [AddCommGroup V] [Module ℂ V] {A B : Module.End ℂ V} (h : Commute A B) {a b : ℂ} {v : V}
    (hA : GEv A a v) : (GEv B b v → GEv (A * B : Module.End ℂ V) (a * b) v) ∧
      (a ≠ 0 → GEv (A * B : Module.End ℂ V) (a * b) v → GEv B b v) := by
  rw [genEigenvector_iff_exists_pow] at hA
  rw [genEigenvector_iff_exists_pow, genEigenvector_iff_exists_pow]
  obtain ⟨m, hm⟩ := hA
  have hAa : Commute A (A - a • 1) := (Commute.refl A).sub_right ((Commute.one_right A).smul_right a)
  have hBb : Commute A (B - b • 1) := h.sub_right ((Commute.one_right A).smul_right b)
  have hab : Commute (B - b • 1) (A - a • 1) :=
    hBb.symm.sub_right ((Commute.one_right _).smul_right a)
  have hY : ((b • (A - a • 1)) ^ m) v = 0 := by rw [smul_pow, LinearMap.smul_apply, hm, smul_zero]
  have e : A * B - (a * b) • 1 = A * (B - b • 1) + b • (A - a • 1) := by
    rw [mul_sub, smul_sub, mul_smul_comm, mul_one, smul_smul, mul_comm b a]; abel
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + m, ?_⟩
    rw [e]
    refine nil_add ((hAa.mul_left hab).smul_right b) ?_ hY
    rw [hBb.mul_pow, Module.End.mul_apply, hk, map_zero]
  · rintro ha ⟨k, hk⟩
    refine ⟨k + m, ?_⟩
    have hX : ((A * (B - b • 1)) ^ (k + m)) v = 0 := by
      have := nil_add (X := A * B - (a * b) • 1) (Y := -(b • (A - a • 1))) (v := v) (m := k) (k := m) ?_ hk ?_
      · rwa [e, add_neg_cancel_right] at this
      · refine Commute.neg_right ?_
        rw [e]
        exact ((hAa.mul_left hab).smul_right b).add_left (Commute.refl _)
      · rw [neg_pow, Module.End.mul_apply, hY, map_zero]
    rw [hBb.mul_pow, Module.End.mul_apply] at hX
    set w := ((B - b • 1) ^ (k + m)) v
    have h1 : ((A - a • 1) ^ m) w = 0 := by
      rw [← Module.End.mul_apply, ← (hab.pow_pow (k + m) m).eq, Module.End.mul_apply, hm, map_zero]
    have h2 : ((-A) ^ (k + m)) w = 0 := by rw [neg_pow, Module.End.mul_apply, hX, map_zero]
    have := nil_add hAa.symm.neg_right h1 h2
    rw [← sub_eq_add_neg, sub_sub_cancel_left, neg_pow, smul_pow, one_pow] at this
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_zero] at this
    rcases this with h3 | h3
    · exact absurd (eq_zero_of_pow_eq_zero h3) ha
    · rcases neg_one_pow_eq_or (Module.End ℂ V) (m + (k + m)) with e' | e' <;> rw [e'] at h3 <;> simpa using h3

def piJ (σ : LocalCorrespondence.Irr x n) (i : ℕ) (g : GL (Fin n) x.K) : Module.End ℂ (Jac σ i) :=
  if h : IsLev i g then (JacquetKernel σ i).mapQ (JacquetKernel σ i) (σ.π g) (jacquetKernel_le_comap_levi σ h) else 0

theorem jacquetAction_mk {σ : LocalCorrespondence.Irr x n} {i : ℕ} {g : GL (Fin n) x.K} (h : IsLev i g) (v : σ.V) :
    piJ σ i g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (σ.π g v) := by
  rw [piJ, dif_pos h, Submodule.mapQ_apply]

def LeviHeckeOnJacquet (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) (p : Fin n → Prop) :
    Module.End ℂ (Jac σ i) :=
  ∑ h ∈ (orb_finite (i := i) hu p).toFinset, (χ (secondBlockDet i (Quotient.out h)))⁻¹ • piJ σ i (Quotient.out h)

theorem out_lev {i : ℕ} {ϖ : x.Kˣ} {p : Fin n → Prop} {h : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i}
    (hh : h ∈ Orb i ϖ p) : IsLev i (Quotient.out h) := by
  obtain ⟨k, hk, k', hk', e⟩ := orb_out hh
  rw [e]; exact (TwoBlockLeviSubgroup i).mul_mem ((TwoBlockLeviSubgroup i).mul_mem (mem_integralLevi_iff.1 hk).1 (isLev_dg i ϖ p)) (mem_integralLevi_iff.1 hk').1

theorem hk_eq {σ : LocalCorrespondence.Irr x n} {i : ℕ} {χ : x.K →*₀ ℂ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) (p : Fin n → Prop)
    (a : σ.V) : hk σ i χ (dg ϖ p) a = LeviHeckeOnJacquet σ i χ hu p (Submodule.Quotient.mk a) := by
  unfold hk
  rw [finsum_mem_eq_finite_toFinset_sum _ (orb_finite hu p), LeviHeckeOnJacquet, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [LinearMap.smul_apply, jacquetAction_mk (out_lev ((orb_finite hu p).mem_toFinset.1 hh))]

theorem heckeOnJacquet_eq_leviHeckeOnJacquet {σ : LocalCorrespondence.Irr x n} {i : ℕ} {χ : x.K →*₀ ℂ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) (p : Fin n → Prop)
    (y : Jac σ i) : hkQ σ i χ (dg ϖ p) y = LeviHeckeOnJacquet σ i χ hu p y := by
  unfold hkQ
  rw [hk_eq hu]; congr 1; exact Quotient.out_eq y

theorem orb_pos {i : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {p : Fin n → Prop} (hp : IsBlockPositivePredicate i p)
    {h : GL (Fin n) x.K ⧸ IntegralLeviSubgroup (x := x) (n := n) i} (hh : h ∈ Orb i ϖ p) :
    Pos i ϖ (Quotient.out h) ∧ idx i (Quotient.out h) = idx i (dg ϖ p) ∧
      Finite (↥(NO (x := x) (n := n) i) ⧸ Sub i (Quotient.out h)) := by
  obtain ⟨k, hk, k', hk', e⟩ := orb_out hh
  refine ⟨e ▸ positive_integralLevi_mul hk hk' (positive_uniformizerDiagonal hu hp), e ▸ unipotentIndex_integralLevi_mul hk hk', fin_of_idx ?_⟩
  rw [e, unipotentIndex_integralLevi_mul hk hk']; exact unipotentIndex_uniformizerDiagonal_ne_zero hu hp

def LeviHeckeOnRepresentation (σ : LocalCorrespondence.Irr x n) (i : ℕ) (χ : x.K →*₀ ℂ) {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) (p : Fin n → Prop) :
    Module.End ℂ σ.V :=
  ∑ h ∈ (orb_finite (i := i) hu p).toFinset, (χ (secondBlockDet i (Quotient.out h)))⁻¹ • starL σ i (Quotient.out h)

theorem heckeOperator_eq_leviHeckeOnRepresentation {σ : LocalCorrespondence.Irr x n} {i : ℕ} {χ : x.K →*₀ ℂ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {p : Fin n → Prop}
    (hp : IsBlockPositivePredicate i p) (v : σ.V) : hkJ σ i χ (dg ϖ p) v = LeviHeckeOnRepresentation σ i χ hu p v := by
  unfold hkJ
  rw [finsum_mem_eq_finite_toFinset_sum _ (orb_finite hu p), LeviHeckeOnRepresentation, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [LinearMap.smul_apply, starL_eq (orb_pos hu hp ((orb_finite hu p).mem_toFinset.1 hh)).2.2]

abbrev pz (i : ℕ) : Fin n → Prop := fun a => a.val < i

theorem isBlockPositivePredicate_central (i : ℕ) : IsBlockPositivePredicate (n := n) i (pz i) := fun _ _ ha _ _ => ha

theorem z_comm {i : ℕ} {ϖ : x.Kˣ} {g : GL (Fin n) x.K} (hg : IsLev i g) : dg ϖ (pz i) * g = g * dg ϖ (pz i) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Units.val_mul, Units.val_mul, uniformizerDiagonal_val₂, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hab : a.val < i ↔ b.val < i
  · rw [mul_comm, show dv ϖ (pz i) b = dv ϖ (pz i) a by by_cases hb : b.val < i <;> simp [dv, pz, hab, hb]]
  · rw [hg a b (by tauto)]; simp

theorem secondBlockDet_centralDiagonal {i : ℕ} (ϖ : x.Kˣ) : secondBlockDet i (dg (n := n) ϖ (pz i)) = 1 := by
  rw [← secondBlockDet_one (x := x) (n := n) (i := i)]; simp only [secondBlockDet]; congr 1
  refine Matrix.ext fun a b => ?_
  simp [uniformizerDiagonal_val₂, dv, not_lt.2 a.2, Matrix.diagonal_apply, Matrix.one_apply]
