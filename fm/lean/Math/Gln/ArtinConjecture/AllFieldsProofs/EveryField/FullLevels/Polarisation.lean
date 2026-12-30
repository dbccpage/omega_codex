import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EventuallyFullOrder
open ArtinSoluble ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ}

namespace Polar

open IsLocalRing

variable {R : Type} [CommRing R] {𝒜 : Subalgebra R (Mat n R)}

theorem mem_of_smul {I : Ideal R} {e : Mat n R} (h : e ∈ I • 𝒜.toSubmodule) : e ∈ 𝒜 := Submodule.smul_le_right h

theorem smul_mul_mem {I I' : Ideal R} {a b : Mat n R} (ha : a ∈ I • 𝒜.toSubmodule) (hb : b ∈ I' • 𝒜.toSubmodule) :
    a * b ∈ (I * I') • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on ha (fun r hr u hu => ?_) (fun u v hu hv => by rw [add_mul]; exact add_mem hu hv)
  refine Submodule.smul_induction_on hb (fun s hs w hw => ?_) (fun u' v hu hv => by rw [mul_add]; exact add_mem hu hv)
  rw [smul_mul_smul_comm]
  exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) (show u * w ∈ 𝒜 from mul_mem hu hw)

theorem mul_smul_mem {I : Ideal R} {a b : Mat n R} (ha : a ∈ 𝒜) (hb : b ∈ I • 𝒜.toSubmodule) :
    a * b ∈ I • 𝒜.toSubmodule := by
  simpa using smul_mul_mem (I := ⊤) (by simpa using ha) hb

theorem smul_mem_mul {I : Ideal R} {a b : Mat n R} (ha : a ∈ I • 𝒜.toSubmodule) (hb : b ∈ 𝒜) :
    a * b ∈ I • 𝒜.toSubmodule := by
  simpa using smul_mul_mem (I' := ⊤) ha (by simpa using hb)

theorem linear_mem {I : Ideal R} (L : Mat n R →ₗ[R] Mat n R) (hL : ∀ a ∈ 𝒜, L a ∈ 𝒜) {e : Mat n R}
    (h : e ∈ I • 𝒜.toSubmodule) : L e ∈ I • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on h (fun r hr a ha => ?_) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
  rw [map_smul]
  exact Submodule.smul_mem_smul hr (hL a ha)

theorem transpose_mem (htr : ∀ a ∈ 𝒜, a.transpose ∈ 𝒜) {I : Ideal R} {e : Mat n R}
    (h : e ∈ I • 𝒜.toSubmodule) : e.transpose ∈ I • 𝒜.toSubmodule :=
  linear_mem (Matrix.transposeLinearEquiv _ _ R R).toLinearMap htr h

theorem inv_mem_adjoin {a : Mat n R} (ha : IsUnit a) : a⁻¹ ∈ Algebra.adjoin R {a} := by
  have hd : IsUnit a.det := (Matrix.isUnit_iff_isUnit_det a).1 ha
  have h0 : IsUnit (a.charpoly.coeff 0) := by
    rw [Matrix.det_eq_sign_charpoly_coeff] at hd
    exact (IsUnit.mul_iff.1 hd).2
  obtain ⟨u, hu⟩ := h0
  have h := Matrix.aeval_self_charpoly a
  conv_lhs at h => rw [← Polynomial.X_mul_divX_add a.charpoly]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, ← hu] at h
  have hr : a * (-(↑u⁻¹ : R) • Polynomial.aeval a a.charpoly.divX) = 1 := by
    rw [mul_smul_comm, eq_neg_of_add_eq_zero_left h, Algebra.algebraMap_eq_smul_one, smul_neg, neg_smul,
      neg_neg, smul_smul, Units.inv_mul, one_smul]
  rw [Matrix.inv_eq_right_inv hr]
  exact Subalgebra.smul_mem _ (Polynomial.aeval_mem_adjoin_singleton R a) _

theorem inv_mem_subalgebra_of_isUnit {a : Mat n R} (ha : IsUnit a) (hA : a ∈ 𝒜) : a⁻¹ ∈ 𝒜 :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 hA) (inv_mem_adjoin ha)

theorem adjoin_congr {I : Ideal R} {u v P : Mat n R} (hu : u ∈ 𝒜) (hv : v ∈ 𝒜) (hd : u - v ∈ I • 𝒜.toSubmodule)
    (hP : P ∈ Algebra.adjoin R {u}) : ∃ Q ∈ Algebra.adjoin R {v}, P - Q ∈ I • 𝒜.toSubmodule := by
  induction hP using Algebra.adjoin_induction with
  | mem a ha => obtain rfl : a = u := ha; exact ⟨v, Algebra.self_mem_adjoin_singleton R v, hd⟩
  | algebraMap r => exact ⟨algebraMap R _ r, Subalgebra.algebraMap_mem _ r, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨Q, hQ, h⟩ := ha; obtain ⟨Q', hQ', h'⟩ := hb
    exact ⟨Q + Q', add_mem hQ hQ', by simpa [add_sub_add_comm] using add_mem h h'⟩
  | mul a b _ hb' ha hb =>
    obtain ⟨Q, hQ, h⟩ := ha; obtain ⟨Q', hQ', h'⟩ := hb
    refine ⟨Q * Q', mul_mem hQ hQ', ?_⟩
    have e : a * b - Q * Q' = (a - Q) * b + Q * (b - Q') := by noncomm_ring
    rw [e]
    exact add_mem (smul_mem_mul h (Algebra.adjoin_le (Set.singleton_subset_iff.2 hu) hb'))
      (mul_smul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 hv) hQ) h')

theorem transpose_adjoin {u P : Mat n R} (hP : P ∈ Algebra.adjoin R {u}) :
    P.transpose ∈ Algebra.adjoin R {u.transpose} := by
  induction hP using Algebra.adjoin_induction with
  | mem a ha => obtain rfl : a = u := ha; exact Algebra.self_mem_adjoin_singleton R _
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one]
    exact Subalgebra.smul_mem _ (one_mem _) r
  | add a b _ _ ha hb => rw [Matrix.transpose_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [Matrix.transpose_mul]; exact mul_mem hb ha

theorem chart_congr {K I : Ideal R} {u v e : Mat n R} (hu : u ∈ 𝒜) (hv : v ∈ 𝒜) (hd : u - v ∈ I • 𝒜.toSubmodule)
    (he : e ∈ K • (Algebra.adjoin R {u}).toSubmodule) :
    ∃ e' ∈ K • (Algebra.adjoin R {v}).toSubmodule, e - e' ∈ (K * I) • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on he (fun r hr P hP => ?_) ?_
  · obtain ⟨Q, hQ, h⟩ := adjoin_congr hu hv hd hP
    refine ⟨r • Q, Submodule.smul_mem_smul hr hQ, ?_⟩
    rw [← smul_sub, Submodule.mul_smul]
    exact Submodule.smul_mem_smul hr h
  · rintro a b ⟨a', ha, ha'⟩ ⟨b', hb, hb'⟩
    exact ⟨a' + b', add_mem ha hb, by simpa [add_sub_add_comm] using add_mem ha' hb'⟩

variable [IsLocalRing R]

theorem res1_iff {y : Mat n R} : IsResiduallyTrivial y ↔ y.map (residue R) = 1 := by
  rw [← (residue R).mapMatrix_apply, ← sub_eq_zero, ← map_one (residue R).mapMatrix, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i k => (mem_maximalIdeal _).symm.trans (residue_eq_zero_iff _).symm

theorem res_mul {a b : Mat n R} (ha : IsResiduallyTrivial a) (hb : IsResiduallyTrivial b) : IsResiduallyTrivial (a * b) := by
  rw [res1_iff] at *; rw [Matrix.map_mul, ha, hb, one_mul]

theorem res_transpose {a : Mat n R} (ha : IsResiduallyTrivial a) : IsResiduallyTrivial a.transpose := by
  rw [res1_iff] at *; rw [Matrix.transpose_map, ha, Matrix.transpose_one]

theorem res_unit {a : Mat n R} (ha : IsResiduallyTrivial a) : IsUnit a := by
  rw [res1_iff] at ha
  refine (Matrix.isUnit_iff_isUnit_det a).2 (isUnit_of_map_unit (residue R) _ ?_)
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ha, Matrix.det_one]
  exact isUnit_one

theorem res_det {a : Mat n R} (ha : IsResiduallyTrivial a) : IsUnit a.det := (Matrix.isUnit_iff_isUnit_det a).1 (res_unit ha)

theorem res_inv_mul {a : Mat n R} (ha : IsResiduallyTrivial a) : a⁻¹ * a = 1 := Matrix.nonsing_inv_mul _ (res_det ha)
theorem res_mul_inv {a : Mat n R} (ha : IsResiduallyTrivial a) : a * a⁻¹ = 1 := Matrix.mul_nonsing_inv _ (res_det ha)

theorem res_add {I : Ideal R} (hI : I ≤ maximalIdeal R) {e : Mat n R} (he : e ∈ I • 𝒜.toSubmodule) :
    IsResiduallyTrivial (1 + e) := fun i k => by
  rw [add_sub_cancel_left]
  refine (mem_maximalIdeal _).1 (Submodule.smul_induction_on (p := fun e => e i k ∈ maximalIdeal R) he
    (fun r hr a _ => Ideal.mul_mem_right _ _ (hI hr)) fun a b ha hb => add_mem ha hb)

theorem add_inv {I : Ideal R} (hI : I ≤ maximalIdeal R) {e : Mat n R} (he : e ∈ I • 𝒜.toSubmodule) :
    (1 + e)⁻¹ ∈ 𝒜 ∧ (1 + e)⁻¹ - 1 ∈ I • 𝒜.toSubmodule := by
  have hu := res_add hI he
  have h : (1 + e)⁻¹ ∈ 𝒜 := inv_mem_subalgebra_of_isUnit (res_unit hu) (add_mem (one_mem _) (mem_of_smul he))
  refine ⟨h, ?_⟩
  have : (1 + e)⁻¹ - 1 = -((1 + e)⁻¹ * e) := by
    have := res_inv_mul hu
    rw [mul_add, mul_one] at this
    rw [eq_neg_iff_add_eq_zero]
    linear_combination (norm := abel) this
  rw [this]
  exact neg_mem (mul_smul_mem h he)

theorem cong_of_sub {I : Ideal R} {u v : Mat n R} (hv : IsResiduallyTrivial v) (hvA : v ∈ 𝒜) (h : u - v ∈ I • 𝒜.toSubmodule)
    (M : Mat n R) : Cong (I • 𝒜.toSubmodule) (u * M) (v * M) := by
  refine ⟨(u - v) * v⁻¹, smul_mem_mul h (inv_mem_subalgebra_of_isUnit (res_unit hv) hvA), ?_⟩
  have : (1 + (u - v) * v⁻¹) * v = u := by
    rw [add_mul, one_mul, mul_assoc, res_inv_mul hv, mul_one, add_sub_cancel]
  rw [← mul_assoc, this]

theorem mul_sub_mem {𝔟 : Ideal R} {P β : Mat n R} (hP : P - 1 ∈ maximalIdeal R • 𝒜.toSubmodule)
    (hβ : β ∈ 𝔟 • 𝒜.toSubmodule) :
    P * β - β ∈ (maximalIdeal R * 𝔟) • 𝒜.toSubmodule ∧ β * P - β ∈ (maximalIdeal R * 𝔟) • 𝒜.toSubmodule := by
  constructor
  · simpa [sub_mul] using smul_mul_mem hP hβ
  · simpa [mul_sub, mul_comm 𝔟] using smul_mul_mem hβ hP

end Polar
open Polar

theorem Polar.tau_mem {g : 𝔾 p} (hg : g ∈ D.k) : complexConjugation p * g * complexConjugation p ∈ D.k := by
  have := D.galois_k.conj_mem _ D.c_mem g hg
  rwa [inv_eq_of_mul_eq_one_left complexConjugation_sq₂] at this

omit [Fact p.Prime] in
theorem Polar.tau_tau (g : 𝔾 p) : complexConjugation p * (complexConjugation p * g * complexConjugation p) * complexConjugation p = g := by
  calc _ = complexConjugation p * complexConjugation p * g * (complexConjugation p * complexConjugation p) := by group
    _ = g := by rw [complexConjugation_sq₂, one_mul, mul_one]

omit [Fact p.Prime] in
theorem Polar.tau_mul (g h : 𝔾 p) :
    complexConjugation p * (g * h) * complexConjugation p = complexConjugation p * g * complexConjugation p * (complexConjugation p * h * complexConjugation p) := by
  calc _ = complexConjugation p * g * (complexConjugation p * complexConjugation p) * h * complexConjugation p := by rw [complexConjugation_sq₂]; group
    _ = _ := by group

omit [Fact p.Prime] in
theorem Polar.tau_D {w : Place p} {g : 𝔾 p} (hg : g ∈ w.D) : complexConjugation p * g * complexConjugation p ∈ (complexConjugation p • w).D := by
  have := (Place.conj_mem_D_smul (g := complexConjugation p)).2 hg
  rwa [inv_eq_of_mul_eq_one_left complexConjugation_sq₂] at this

omit [Fact p.Prime] in
theorem Polar.tau_I {w : Place p} {g : 𝔾 p} (hg : g ∈ w.I) : complexConjugation p * g * complexConjugation p ∈ (complexConjugation p • w).I := by
  have := (Place.conj_mem_I_smul (g := complexConjugation p)).2 hg
  rwa [inv_eq_of_mul_eq_one_left complexConjugation_sq₂] at this

theorem Polar.two_unit {R : Type} [CommRing R] [IsLocalRing R] (D : Setting p) (hp : ¬ IsUnit (p : R)) :
    IsUnit (2 : R) := by
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by have := D.B.seven_le; omega)
  have h : IsUnit ((2 : R) * (-(k : R))) := by
    have := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (p : R) hp
    convert this using 1
    rw [hk]; push_cast; ring
  exact (IsUnit.mul_iff.1 h).1

variable {R : Type} [CommRing R]

def Polar.defect (x : 𝔾 p → Mat n R) (g : 𝔾 p) : Mat n R :=
  x g * (x (complexConjugation p * g * complexConjugation p)).transpose - 1

def Polar.mid (h : R) (x : 𝔾 p → Mat n R) (g : 𝔾 p) : Mat n R :=
  (1 - h • Polar.defect x g) * x g

variable {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R}

open IsLocalRing

variable [IsLocalRing R]

structure Polar.Hyp (D : Setting p) (𝒜 : Subalgebra R (Mat n R)) (𝔟 : Ideal R) (c x : 𝔾 p → Mat n R) : Prop where
  b_le : 𝔟 ≤ maximalIdeal R
  tr : ∀ a ∈ 𝒜, a.transpose ∈ 𝒜
  norm : ∀ g ∈ D.k, ∀ a ∈ 𝒜, c g * a * c g⁻¹ ∈ 𝒜
  cmul : ∀ g ∈ D.k, ∀ h ∈ D.k, c (g * h) = c g * c h
  residuallyOne : ∀ g ∈ D.k, IsResiduallyTrivial (c g)
  polarised₂ : ∀ g ∈ D.k, c (complexConjugation p * g * complexConjugation p) * (c g).transpose = 1
  res : ∀ g ∈ D.k, IsResiduallyTrivial (x g)
  mem : ∀ g ∈ D.k, x g * c g⁻¹ ∈ 𝒜
  mul : ∀ g ∈ D.k, ∀ h ∈ D.k, Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x (g * h)) (x g * x h)
  pol : ∀ g ∈ D.k, Cong (𝔟 • 𝒜.toSubmodule) (x (complexConjugation p * g * complexConjugation p) * (x g).transpose) 1

namespace Polar.Hyp

variable {c x : 𝔾 p → Mat n R} (H : Polar.Hyp D 𝒜 𝔟 c x)
include H


omit H [Fact p.Prime] in
theorem J_le {a : Mat n R} (h : a ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule)) : a ∈ (𝔟 • 𝒜.toSubmodule) := Submodule.smul_mono_left (Ideal.mul_le_right (I := maximalIdeal R) (J := 𝔟)) h

theorem B_le {a : Mat n R} (h : a ∈ (𝔟 • 𝒜.toSubmodule)) : a ∈ maximalIdeal R • 𝒜.toSubmodule := Submodule.smul_mono_left H.b_le h

theorem sq {a b : Mat n R} (ha : a ∈ (𝔟 • 𝒜.toSubmodule)) (hb : b ∈ (𝔟 • 𝒜.toSubmodule)) : a * b ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := smul_mul_mem (H.B_le ha) hb

theorem c_inv {g : 𝔾 p} (hg : g ∈ D.k) : c g * c g⁻¹ = 1 ∧ c g⁻¹ * c g = 1 := by
  have h1 : c 1 = 1 := by
    have h := H.cmul 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at h
    exact (res_unit (H.residuallyOne 1 (one_mem _))).mul_left_cancel (h.symm.trans (mul_one _).symm)
  rw [← H.cmul g hg g⁻¹ (inv_mem hg), ← H.cmul g⁻¹ (inv_mem hg) g hg, mul_inv_cancel, inv_mul_cancel]
  exact ⟨h1, h1⟩

theorem c_conj {I : Ideal R} {g : 𝔾 p} (hg : g ∈ D.k) {e : Mat n R} (he : e ∈ I • 𝒜.toSubmodule) :
    c g * e * c g⁻¹ ∈ I • 𝒜.toSubmodule :=
  linear_mem ((LinearMap.mulRight R (c g⁻¹)).comp (LinearMap.mulLeft R (c g))) (H.norm g hg) he

theorem x_eq {g : 𝔾 p} (hg : g ∈ D.k) : x g * c g⁻¹ * c g = x g := by
  rw [mul_assoc, (H.c_inv hg).2, mul_one]

theorem a_unit {g : 𝔾 p} (hg : g ∈ D.k) : IsUnit (x g * c g⁻¹) :=
  (res_unit (H.res g hg)).mul (res_unit (H.residuallyOne _ (inv_mem hg)))

theorem x_conj_eq {g : 𝔾 p} (hg : g ∈ D.k) (e : Mat n R) :
    x g * e * (x g)⁻¹ = x g * c g⁻¹ * (c g * e * c g⁻¹) * (x g * c g⁻¹)⁻¹ := by
  conv_lhs => rw [← H.x_eq hg]
  rw [Matrix.mul_inv_rev (x g * c g⁻¹) (c g), Matrix.inv_eq_right_inv (H.c_inv hg).1]
  noncomm_ring

theorem x_conj {I : Ideal R} {g : 𝔾 p} (hg : g ∈ D.k) {e : Mat n R} (he : e ∈ I • 𝒜.toSubmodule) :
    x g * e * (x g)⁻¹ ∈ I • 𝒜.toSubmodule := by
  rw [H.x_conj_eq hg]
  exact smul_mem_mul (mul_smul_mem (H.mem g hg) (H.c_conj hg he)) (inv_mem_subalgebra_of_isUnit (H.a_unit hg) (H.mem g hg))

theorem defect_mem {g : 𝔾 p} (hg : g ∈ D.k) : defect x g ∈ (𝔟 • 𝒜.toSubmodule) := by
  obtain ⟨e, he, h⟩ := H.pol g hg
  have h' := congr_arg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, mul_one, Matrix.transpose_add, Matrix.transpose_one] at h'
  rw [defect, h', add_sub_cancel_left]
  exact transpose_mem H.tr he

theorem defect_mul {g h : 𝔾 p} (hg : g ∈ D.k) (hh : h ∈ D.k) :
    defect x (g * h) - (defect x g + x g * defect x h * (x g)⁻¹) ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := by
  obtain ⟨a, ha, h1⟩ := H.mul g hg h hh
  obtain ⟨b, hb, h2⟩ := H.mul _ (tau_mem hg) _ (tau_mem hh)
  have hf := H.defect_mem hg
  have hK := H.x_conj hg (H.defect_mem hh)
  have e2 : x g * x h * ((x (complexConjugation p * h * complexConjugation p)).transpose * (x (complexConjugation p * g * complexConjugation p)).transpose) =
      (1 + x g * defect x h * (x g)⁻¹) * (1 + defect x g) := by
    have i : x g * defect x h * (x g)⁻¹ * x g = x g * defect x h := by
      rw [mul_assoc, res_inv_mul (H.res g hg), mul_one]
    calc _ = x g * (1 + defect x h) * (x (complexConjugation p * g * complexConjugation p)).transpose := by
          rw [defect, add_sub_cancel]; noncomm_ring
      _ = (x g + x g * defect x h * (x g)⁻¹ * x g) * (x (complexConjugation p * g * complexConjugation p)).transpose := by
          rw [i]; noncomm_ring
      _ = (1 + x g * defect x h * (x g)⁻¹) * (x g * (x (complexConjugation p * g * complexConjugation p)).transpose) := by noncomm_ring
      _ = _ := by rw [show 1 + defect x g = x g * (x (complexConjugation p * g * complexConjugation p)).transpose by rw [defect, add_sub_cancel]]
  have e1 : defect x (g * h) + 1 =
      (1 + a) * ((1 + x g * defect x h * (x g)⁻¹) * (1 + defect x g)) * (1 + b.transpose) := by
    rw [← e2, defect, sub_add_cancel, h1, tau_mul, h2, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_add, Matrix.transpose_one]
    noncomm_ring
  generalize x g * defect x h * (x g)⁻¹ = K at hK e1 ⊢
  generalize defect x g = F at hf e1 ⊢
  rw [eq_sub_of_add_eq e1]
  have e : (1 + a) * ((1 + K) * (1 + F)) * (1 + b.transpose) - 1 - (F + K) =
      a * ((1 + K) * (1 + F)) * (1 + b.transpose) + (1 + K) * (1 + F) * b.transpose + K * F := by noncomm_ring
  have hM : (1 + K) * (1 + F) ∈ 𝒜 :=
    mul_mem (add_mem (one_mem _) (mem_of_smul hK)) (add_mem (one_mem _) (mem_of_smul hf))
  have hb' := transpose_mem H.tr hb
  rw [e]
  exact add_mem (add_mem (smul_mem_mul (smul_mem_mul ha hM) (add_mem (one_mem _) (mem_of_smul hb')))
    (mul_smul_mem hM hb')) (H.sq hK hf)

theorem d_mem (h : R) {g : 𝔾 p} (hg : g ∈ D.k) : -(h • defect x g) ∈ (𝔟 • 𝒜.toSubmodule) :=
  neg_mem (Submodule.smul_mem _ h (H.defect_mem hg))

theorem factor_res (h : R) {g : 𝔾 p} (hg : g ∈ D.k) : IsResiduallyTrivial (1 - h • defect x g) := by
  rw [sub_eq_add_neg]; exact res_add H.b_le (H.d_mem h hg)

theorem factor_mem (h : R) {g : 𝔾 p} (hg : g ∈ D.k) : 1 - h • defect x g ∈ 𝒜 :=
  sub_mem (one_mem _) (Subalgebra.smul_mem _ (mem_of_smul (H.defect_mem hg)) h)

theorem mid_cong (h : R) {g : 𝔾 p} (hg : g ∈ D.k) : Cong (𝔟 • 𝒜.toSubmodule) (mid h x g) (x g) :=
  ⟨_, H.d_mem h hg, by rw [mid, sub_eq_add_neg]⟩

theorem mid_mul (r : R) {g h : 𝔾 p} (hg : g ∈ D.k) (hh : h ∈ D.k) :
    Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (mid r x (g * h)) (mid r x g * mid r x h) := by
  obtain ⟨a, ha, h1⟩ := H.mul g hg h hh
  have hF := H.defect_mul hg hh
  have hf := H.defect_mem hg
  have hK := H.x_conj hg (H.defect_mem hh)
  have e2 : mid r x g * mid r x h =
      (1 - r • defect x g) * (1 - r • (x g * defect x h * (x g)⁻¹)) * (x g * x h) := by
    have i : x g * defect x h * (x g)⁻¹ * x g = x g * defect x h := by
      rw [mul_assoc, res_inv_mul (H.res g hg), mul_one]
    simp only [mid, mul_assoc] at i ⊢
    congr 1
    simp only [sub_mul, one_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [← mul_assoc _ (x g) (x h)] at *
    simp only [← mul_assoc] at i ⊢
    rw [i]
  rw [e2, mid, h1, ← mul_assoc (1 - r • defect x (g * h))]
  refine cong_of_sub (res_mul (H.factor_res r hg) ?_) (mul_mem (H.factor_mem r hg) ?_) ?_ _
  · rw [sub_eq_add_neg]; exact res_add H.b_le (neg_mem (Submodule.smul_mem _ r hK))
  · exact sub_mem (one_mem _) (Subalgebra.smul_mem _ (mem_of_smul hK) r)
  · have hgh := H.factor_mem r (mul_mem hg hh)
    generalize x g * defect x h * (x g)⁻¹ = K at hK hF ⊢
    generalize defect x g = F at hf hF ⊢
    generalize defect x (g * h) = G at hgh hF ⊢
    have e : (1 - r • G) * (1 + a) - (1 - r • F) * (1 - r • K) =
        -(r • (G - (F + K))) + (1 - r • G) * a - r • F * (r • K) := by
      simp only [smul_sub, smul_add, mul_add, sub_mul, mul_sub, one_mul, mul_one]; abel
    rw [e]
    exact sub_mem (add_mem (neg_mem (Submodule.smul_mem _ r hF)) (mul_smul_mem hgh ha))
      (H.sq (Submodule.smul_mem _ r hf) (Submodule.smul_mem _ r hK))

omit H in omit [IsLocalRing R] [Fact p.Prime] in
theorem defect_tau (g : 𝔾 p) : defect x (complexConjugation p * g * complexConjugation p) = (defect x g).transpose := by
  rw [defect, defect, tau_tau, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one]

theorem mid_pol {r : R} (hr : 2 * r = 1) {g : 𝔾 p} (hg : g ∈ D.k) :
    Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (mid r x (complexConjugation p * g * complexConjugation p) * (mid r x g).transpose) 1 := by
  have hF := transpose_mem H.tr (H.defect_mem hg)
  have e : x (complexConjugation p * g * complexConjugation p) * (x g).transpose = 1 + (defect x g).transpose := by
    rw [defect, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one,
      add_sub_cancel]
  have e' : mid r x (complexConjugation p * g * complexConjugation p) * (mid r x g).transpose =
      (1 - r • (defect x g).transpose) * (1 + (defect x g).transpose) * (1 - r • (defect x g).transpose) := by
    rw [← e, mid, mid, defect_tau, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul]
    noncomm_ring
  rw [e']
  generalize (defect x g).transpose = F at hF ⊢
  refine ⟨(1 - r • F) * (1 + F) * (1 - r • F) - 1, ?_, by rw [mul_one, add_sub_cancel]⟩
  have h0 : F - r • F - r • F = 0 := by
    rw [sub_sub, ← add_smul, ← two_mul, hr, one_smul, sub_self]
  have hE : r • F ∈ (𝔟 • 𝒜.toSubmodule) := Submodule.smul_mem _ r hF
  have : (1 - r • F) * (1 + F) * (1 - r • F) - 1 =
      (F - r • F - r • F) - r • F * F - F * (r • F) + r • F * (r • F) + r • F * F * (r • F) := by
    simp only [mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, mul_assoc]; abel
  rw [this, h0]
  exact add_mem (add_mem (sub_mem (sub_mem (zero_mem _) (H.sq hE hF)) (H.sq hF hE)) (H.sq hE hE))
    (smul_mem_mul (H.sq hE hF) (mem_of_smul hE))

theorem mid_res (r : R) {g : 𝔾 p} (hg : g ∈ D.k) : IsResiduallyTrivial (mid r x g) := res_mul (H.factor_res r hg) (H.res g hg)

omit H in omit [IsLocalRing R] in
theorem mid_cont (r : R) (hc : IsCont R fun g : D.k.toSubgroup => x g) :
    IsCont R fun g : D.k.toSubgroup => mid r x g := by
  have h' : IsCont R fun g : D.k.toSubgroup => (x (complexConjugation p * g * complexConjugation p)).transpose :=
    (hc.comp (f := fun g : D.k.toSubgroup => ⟨complexConjugation p * g * complexConjugation p, tau_mem g.2⟩)
      (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)).map
      (Matrix.transposeLinearEquiv _ _ R R).toLinearMap
  exact ((IsCont.const _).sub (((hc.mul h').sub (IsCont.const _)).const_smul r)).mul hc

theorem mid_unr (r : R) {g : 𝔾 p} (h1 : Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x g) 1)
    (h2 : Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x (complexConjugation p * g * complexConjugation p)) 1) : Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (mid r x g) 1 := by
  obtain ⟨a, ha, ea⟩ := h1
  obtain ⟨b, hb, eb⟩ := h2
  rw [mul_one] at ea eb
  have hf : defect x g ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := by
    rw [defect, ea, eb, Matrix.transpose_add, Matrix.transpose_one]
    have e : (1 + a) * (1 + b.transpose) - 1 = a + b.transpose + a * b.transpose := by noncomm_ring
    rw [e]
    exact add_mem (add_mem ha (transpose_mem H.tr hb)) (smul_mem_mul ha (mem_of_smul (transpose_mem H.tr hb)))
  refine ⟨a - r • defect x g * (1 + a), sub_mem ha (smul_mem_mul (Submodule.smul_mem _ r hf)
    (add_mem (one_mem _) (mem_of_smul ha))), ?_⟩
  rw [mid, ea, mul_one]; noncomm_ring

theorem mid_chart (r : R) {K : Ideal R} (hK : K ≤ maximalIdeal R) {t f : 𝔾 p} (htk : t ∈ D.k) (hfk : f ∈ D.k)
    (hfA : x f ∈ 𝒜) (hfA' : x (complexConjugation p * f * complexConjugation p) ∈ 𝒜)
    (h1 : ∃ e ∈ K • (Algebra.adjoin R {x f}).toSubmodule, Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x t) (1 + e))
    (h2 : ∃ e ∈ K • (Algebra.adjoin R {x (complexConjugation p * f * complexConjugation p)}).toSubmodule,
      Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x (complexConjugation p * t * complexConjugation p)) (1 + e)) :
    ∃ e ∈ K • (Algebra.adjoin R {mid r x f}).toSubmodule, Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (mid r x t) (1 + e) := by
  obtain ⟨e, he, a, ha, ea⟩ := h1
  obtain ⟨e', he', b, hb, eb⟩ := h2
  set v := mid r x f with hv
  set W := Algebra.adjoin R {v} with hW
  have hvA : v ∈ 𝒜 := mul_mem (H.factor_mem r hfk) hfA
  have hvu : IsUnit v := res_unit (H.mid_res r hfk)
  have hWA : W ≤ 𝒜 := Algebra.adjoin_le (Set.singleton_subset_iff.2 hvA)
  have hKJ : K * 𝔟 ≤ maximalIdeal R * 𝔟 := Ideal.mul_mono_left hK
  have hd1 : x f - v ∈ (𝔟 • 𝒜.toSubmodule) := by
    have : x f - v = r • defect x f * x f := by rw [hv, mid]; noncomm_ring
    rw [this]; exact smul_mem_mul (Submodule.smul_mem _ r (H.defect_mem hfk)) hfA
  obtain ⟨e₁, he₁, hde₁⟩ := chart_congr hfA hvA hd1 he
  have hd2 : (x (complexConjugation p * f * complexConjugation p)).transpose - v⁻¹ ∈ (𝔟 • 𝒜.toSubmodule) := by
    have e3 : v * (x (complexConjugation p * f * complexConjugation p)).transpose - 1 =
        defect x f - r • defect x f * (1 + defect x f) := by
      rw [hv, mid, mul_assoc, show x f * (x (complexConjugation p * f * complexConjugation p)).transpose = 1 + defect x f by
        rw [defect, add_sub_cancel]]
      noncomm_ring
    have e4 : v⁻¹ * (v * (x (complexConjugation p * f * complexConjugation p)).transpose - 1) =
        (x (complexConjugation p * f * complexConjugation p)).transpose - v⁻¹ := by
      rw [mul_sub, ← mul_assoc, res_inv_mul (H.mid_res r hfk), one_mul, mul_one]
    rw [← e4, e3]
    have hf := H.defect_mem hfk
    exact mul_smul_mem (inv_mem_subalgebra_of_isUnit hvu hvA)
      (sub_mem hf (smul_mem_mul (Submodule.smul_mem _ r hf) (add_mem (one_mem _) (mem_of_smul hf))))
  have he'' : e'.transpose ∈ K • (Algebra.adjoin R {(x (complexConjugation p * f * complexConjugation p)).transpose}).toSubmodule := by
    refine Submodule.smul_induction_on he' (fun s hs P hP => ?_)
      (fun a b ha hb => by rw [Matrix.transpose_add]; exact add_mem ha hb)
    rw [Matrix.transpose_smul]
    exact Submodule.smul_mem_smul hs (transpose_adjoin hP)
  obtain ⟨e₂, he₂, hde₂⟩ := chart_congr (H.tr _ hfA') (inv_mem_subalgebra_of_isUnit hvu hvA) hd2 he''
  have hle : Algebra.adjoin R {v⁻¹} ≤ W := Algebra.adjoin_le (Set.singleton_subset_iff.2 (inv_mem_adjoin hvu))
  replace he₂ : e₂ ∈ K • W.toSubmodule := Submodule.smul_mono le_rfl (by exact hle) he₂
  replace hde₁ : e - e₁ ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := Submodule.smul_mono_left hKJ hde₁
  replace hde₂ : e'.transpose - e₂ ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := Submodule.smul_mono_left hKJ hde₂
  have hb' := transpose_mem H.tr hb
  have hA1 : 1 + e₁ ∈ 𝒜 := add_mem (one_mem _) (hWA (mem_of_smul he₁))
  have hA2 : 1 + e₂ ∈ 𝒜 := add_mem (one_mem _) (hWA (mem_of_smul he₂))
  have hx1 : x t - (1 + e₁) ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := by
    have hA : 1 + e ∈ 𝒜 := add_mem (one_mem _)
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hfA) (mem_of_smul he))
    rw [ea, show (1 + a) * (1 + e) - (1 + e₁) = a * (1 + e) + (e - e₁) by noncomm_ring]
    exact add_mem (smul_mem_mul ha hA) hde₁
  have hx2 : (x (complexConjugation p * t * complexConjugation p)).transpose - (1 + e₂) ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := by
    have hA : 1 + e'.transpose ∈ 𝒜 := add_mem (one_mem _)
      (H.tr _ (Algebra.adjoin_le (Set.singleton_subset_iff.2 hfA') (mem_of_smul he')))
    rw [eb, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
      show (1 + e'.transpose) * (1 + b.transpose) - (1 + e₂) =
        (1 + e'.transpose) * b.transpose + (e'.transpose - e₂) by noncomm_ring]
    exact add_mem (mul_smul_mem hA hb') hde₂
  have hxt : x t ∈ 𝒜 := by simpa using add_mem (mem_of_smul hx1) hA1
  have hdef : defect x t - ((1 + e₁) * (1 + e₂) - 1) ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := by
    have e5 : defect x t - ((1 + e₁) * (1 + e₂) - 1) =
        (x t - (1 + e₁)) * (1 + e₂) + x t * ((x (complexConjugation p * t * complexConjugation p)).transpose - (1 + e₂)) := by
      rw [defect]; noncomm_ring
    rw [e5]; exact add_mem (smul_mem_mul hx1 hA2) (mul_smul_mem hxt hx2)
  have hG : (1 + e₁) * (1 + e₂) - 1 ∈ K • W.toSubmodule := by
    rw [show (1 + e₁) * (1 + e₂) - 1 = e₁ + e₂ + e₁ * e₂ by noncomm_ring]
    exact add_mem (add_mem he₁ he₂) (mul_smul_mem (mem_of_smul he₁) he₂)
  generalize (1 + e₁) * (1 + e₂) - 1 = G at hdef hG
  refine ⟨e₁ - r • G * (1 + e₁), sub_mem he₁
    (smul_mem_mul (Submodule.smul_mem _ r hG) (add_mem (one_mem _) (mem_of_smul he₁))), ?_⟩
  have hP : e₁ - r • G * (1 + e₁) ∈ K • 𝒜.toSubmodule :=
    Submodule.smul_mono le_rfl (by exact hWA) (sub_mem he₁
      (smul_mem_mul (Submodule.smul_mem _ r hG) (add_mem (one_mem _) (mem_of_smul he₁))))
  rw [← mul_one (mid r x t), ← mul_one (1 + (e₁ - r • G * (1 + e₁)))]
  refine cong_of_sub (res_add hK hP) (add_mem (one_mem _) (mem_of_smul hP)) ?_ 1
  have e6 : mid r x t - (1 + (e₁ - r • G * (1 + e₁))) =
      (1 - r • defect x t) * (x t - (1 + e₁)) - r • (defect x t - G) * (1 + e₁) := by
    rw [mid, smul_sub]; noncomm_ring
  rw [e6]
  exact sub_mem (mul_smul_mem (H.factor_mem r htk) hx1) (smul_mem_mul (Submodule.smul_mem _ r hdef) hA1)

end Polar.Hyp
namespace Polar.Hyp

variable {c x : 𝔾 p → Mat n R} (H : Polar.Hyp D 𝒜 𝔟 c x)
include H


theorem c_transpose {g : 𝔾 p} (hg : g ∈ D.k) : (c (complexConjugation p * g * complexConjugation p)).transpose = c g⁻¹ := by
  have h := congr_arg Matrix.transpose (H.polarised₂ g hg)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  exact (res_unit (H.residuallyOne g hg)).mul_left_cancel (h.trans (H.c_inv hg).1.symm)

theorem mid_frame (r : R) {g : 𝔾 p} (hg : g ∈ D.k) {e e' : Mat n R} (he : e ∈ maximalIdeal R • 𝒜.toSubmodule)
    (he' : e' ∈ maximalIdeal R • 𝒜.toSubmodule) (hγ : (1 + e').transpose * (1 + e) - 1 ∈ (𝔟 • 𝒜.toSubmodule))
    (h1 : Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x g * (1 + e)) ((1 + e) * c g))
    (h2 : Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x (complexConjugation p * g * complexConjugation p) * (1 + e')) ((1 + e') * c (complexConjugation p * g * complexConjugation p))) :
    Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (mid r x g * ((1 - r • ((1 + e').transpose * (1 + e) - 1)) * (1 + e)))
      ((1 - r • ((1 + e').transpose * (1 + e) - 1)) * (1 + e) * c g) := by
  obtain ⟨a, ha, ea⟩ := h1
  obtain ⟨b, hb, eb⟩ := h2
  obtain ⟨hc1, hc2⟩ := H.c_inv hg
  have hb' := transpose_mem H.tr hb
  have hf := H.defect_mem hg
  have hEr : IsResiduallyTrivial (1 + e) := res_add le_rfl he
  have hE : 1 + e ∈ 𝒜 := add_mem (one_mem _) (mem_of_smul he)
  have hTr : IsResiduallyTrivial (1 + e').transpose := res_transpose (res_add le_rfl he')
  have hT : (1 + e').transpose ∈ 𝒜 := H.tr _ (add_mem (one_mem _) (mem_of_smul he'))
  have hT1 : (1 + e').transpose - 1 ∈ maximalIdeal R • 𝒜.toSubmodule := by
    rw [Matrix.transpose_add, Matrix.transpose_one, add_sub_cancel_left]; exact transpose_mem H.tr he'
  have hG : (1 + e').transpose * (1 + e) = 1 + ((1 + e').transpose * (1 + e) - 1) := (add_sub_cancel _ _).symm
  have eT : (1 + e').transpose * (x (complexConjugation p * g * complexConjugation p)).transpose =
      c g⁻¹ * (1 + e').transpose * (1 + b.transpose) := by
    rw [← H.c_transpose hg, ← Matrix.transpose_mul, eb, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_add 1 b, Matrix.transpose_one]
  generalize hTdef : (1 + e').transpose = T at hγ hTr hT hT1 hG eT ⊢
  generalize hEdef : 1 + e = E at ea hEr hE hγ hG ⊢
  have hE1 : E - 1 ∈ maximalIdeal R • 𝒜.toSubmodule := by rw [← hEdef, add_sub_cancel_left]; exact he
  generalize T * E - 1 = γ at hγ hG ⊢
  obtain ⟨hGi, hGi1⟩ := add_inv (H.b_le) hγ
  set Gi := (1 + γ)⁻¹ with hGidef
  have hGir : Gi * (1 + γ) = 1 := res_inv_mul (res_add H.b_le hγ)
  have e7 : E * (Gi * T) = 1 := by
    apply mul_eq_one_comm.1
    rw [mul_assoc, hG, hGir]
  have hκ := H.c_conj hg hγ
  have hκi := H.c_conj hg hGi1
  have hdef : defect x g - (γ - c g * γ * c g⁻¹) ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := by
    have e8 : defect x g + 1 = (1 + a) * (E * (c g * Gi * c g⁻¹) * T) * (1 + b.transpose) := by
      rw [defect, sub_add_cancel]
      calc _ = x g * (E * (Gi * T)) * (x (complexConjugation p * g * complexConjugation p)).transpose := by rw [e7, mul_one]
        _ = x g * E * Gi * (T * (x (complexConjugation p * g * complexConjugation p)).transpose) := by noncomm_ring
        _ = (1 + a) * (E * c g) * Gi * (c g⁻¹ * T * (1 + b.transpose)) := by rw [ea, eT]
        _ = _ := by noncomm_ring
    have e9 : c g * Gi * c g⁻¹ = 1 + c g * (Gi - 1) * c g⁻¹ := by
      rw [mul_sub, sub_mul, mul_one, hc1, add_sub_cancel]
    have hGi2 : Gi - 1 + γ ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := by
      have : Gi - 1 + γ = -((Gi - 1) * γ) := by
        have := hGir
        rw [mul_add, mul_one] at this
        rw [sub_mul, one_mul, ← sub_eq_zero]
        linear_combination (norm := abel) this
      rw [this]; exact neg_mem (H.sq hGi1 hγ)
    have hET : E * T - 1 - γ ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := by
      have e10 : E * T * E = E * (1 + γ) := by rw [mul_assoc, hG]
      have e11 : (E * T - 1 - γ) * E = (E * γ - γ) - (γ * E - γ) := by
        rw [sub_mul, sub_mul, e10]; noncomm_ring
      have hm : (E * T - 1 - γ) * E ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := by
        rw [e11]; exact sub_mem (mul_sub_mem hE1 hγ).1 (mul_sub_mem hE1 hγ).2
      have := smul_mem_mul hm (inv_mem_subalgebra_of_isUnit (res_unit hEr) hE)
      rwa [mul_assoc, res_mul_inv hEr, mul_one] at this
    have hEK : E * (c g * (Gi - 1) * c g⁻¹) * T + c g * γ * c g⁻¹ ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := by
      have e12 : E * (c g * (Gi - 1) * c g⁻¹) * T + c g * γ * c g⁻¹ =
          (E * (c g * (Gi - 1) * c g⁻¹) - c g * (Gi - 1) * c g⁻¹) * T +
          (c g * (Gi - 1) * c g⁻¹ * T - c g * (Gi - 1) * c g⁻¹) + c g * (Gi - 1 + γ) * c g⁻¹ := by noncomm_ring
      rw [e12]
      exact add_mem (add_mem (smul_mem_mul (mul_sub_mem hE1 hκi).1 hT) (mul_sub_mem hT1 hκi).2)
        (H.c_conj hg hGi2)
    have hM : E * (c g * Gi * c g⁻¹) * T ∈ 𝒜 := mul_mem (mul_mem hE (H.norm g hg _ hGi)) hT
    have e13 : defect x g - (γ - c g * γ * c g⁻¹) =
        a * (E * (c g * Gi * c g⁻¹) * T) * (1 + b.transpose) + E * (c g * Gi * c g⁻¹) * T * b.transpose +
          (E * T - 1 - γ) + (E * (c g * (Gi - 1) * c g⁻¹) * T + c g * γ * c g⁻¹) := by
      rw [eq_sub_of_add_eq e8, e9]; noncomm_ring
    rw [e13]
    exact add_mem (add_mem (add_mem (smul_mem_mul (smul_mem_mul ha hM) (add_mem (one_mem _) (mem_of_smul hb')))
      (mul_smul_mem hM hb')) hET) hEK
  have hA1 : x g * c g⁻¹ - 1 ∈ maximalIdeal R • 𝒜.toSubmodule := by
    have hEi := add_inv le_rfl he
    rw [hEdef] at hEi
    have h' : x g * c g⁻¹ = (1 + a) * E * (c g * E⁻¹ * c g⁻¹) := by
      calc _ = x g * (E * E⁻¹) * c g⁻¹ := by rw [res_mul_inv hEr, mul_one]
        _ = x g * E * E⁻¹ * c g⁻¹ := by noncomm_ring
        _ = _ := by rw [ea]; noncomm_ring
    have e14 : c g * E⁻¹ * c g⁻¹ = 1 + c g * (E⁻¹ - 1) * c g⁻¹ := by
      rw [mul_sub, sub_mul, mul_one, hc1, add_sub_cancel]
    have e15 : x g * c g⁻¹ - 1 = a * (E * (c g * E⁻¹ * c g⁻¹)) + (E - 1) * (c g * E⁻¹ * c g⁻¹) +
        c g * (E⁻¹ - 1) * c g⁻¹ := by
      rw [h', e14]; noncomm_ring
    rw [e15]
    exact add_mem (add_mem (smul_mem_mul (H.B_le (J_le ha)) (mul_mem hE (H.norm g hg _ hEi.1)))
      (smul_mem_mul hE1 (H.norm g hg _ hEi.1))) (H.c_conj hg hEi.2)
  have hK : x g * γ * (x g)⁻¹ - c g * γ * c g⁻¹ ∈ ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) := by
    rw [H.x_conj_eq hg]
    have hA := H.mem g hg
    have hAu := H.a_unit hg
    have hAi : (x g * c g⁻¹) * (x g * c g⁻¹)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hAu)
    generalize x g * c g⁻¹ = A at hA hAu hAi hA1 ⊢
    generalize c g * γ * c g⁻¹ = κ at hκ ⊢
    have e16 : A * κ * A⁻¹ - κ = ((A * κ - κ) - (κ * A - κ)) * A⁻¹ := by
      rw [sub_sub_sub_cancel_right, sub_mul, mul_assoc κ A, hAi, mul_one]
    rw [e16]
    exact smul_mem_mul (sub_mem (mul_sub_mem hA1 hκ).1 (mul_sub_mem hA1 hκ).2) (inv_mem_subalgebra_of_isUnit hAu hA)
  have hKγ := H.x_conj hg hγ
  have hxy : x g * γ * (x g)⁻¹ * x g = x g * γ := by rw [mul_assoc, res_inv_mul (H.res g hg), mul_one]
  have e17 : mid r x g * ((1 - r • γ) * E) =
      (1 - r • defect x g) * (1 - r • (x g * γ * (x g)⁻¹)) * (1 + a) * (E * c g) := by
    rw [mul_assoc _ (1 + a), ← ea, mid]
    calc _ = (1 - r • defect x g) * ((x g - r • (x g * γ)) * E) := by noncomm_ring
      _ = (1 - r • defect x g) * ((x g - r • (x g * γ * (x g)⁻¹ * x g)) * E) := by rw [hxy]
      _ = _ := by noncomm_ring
  have hv : 1 - r • γ ∈ 𝒜 := sub_mem (one_mem _) (Subalgebra.smul_mem _ (mem_of_smul hγ) r)
  have hvr : IsResiduallyTrivial (1 - r • γ) := by rw [sub_eq_add_neg]; exact res_add H.b_le (neg_mem (Submodule.smul_mem _ r hγ))
  rw [e17, mul_assoc (1 - r • γ)]
  refine cong_of_sub hvr hv ?_ _
  have hfac := mul_mem (H.factor_mem r hg) (sub_mem (one_mem 𝒜) (Subalgebra.smul_mem _ (mem_of_smul hKγ) r))
  generalize x g * γ * (x g)⁻¹ = K at hK hKγ hfac ⊢
  generalize c g * γ * c g⁻¹ = κ at hK hdef ⊢
  generalize defect x g = F at hdef hf hfac ⊢
  have e18 : (1 - r • F) * (1 - r • K) * (1 + a) - (1 - r • γ) =
      -(r • (F - (γ - κ))) - r • (K - κ) + r • F * (r • K) + (1 - r • F) * (1 - r • K) * a := by
    simp only [smul_sub, mul_add, sub_mul, mul_sub, one_mul, mul_one]; abel
  rw [e18]
  exact add_mem (add_mem (sub_mem (neg_mem (Submodule.smul_mem _ r hdef)) (Submodule.smul_mem _ r hK))
    (H.sq (Submodule.smul_mem _ r hf) (Submodule.smul_mem _ r hKγ))) (mul_smul_mem hfac ha)

theorem dual_frame {y : 𝔾 p → Mat n R} {g : 𝔾 p} (hg : g ∈ D.k) {E : Mat n R} (hE : IsResiduallyTrivial E)
    (polarization_condition : Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (y (complexConjugation p * g * complexConjugation p) * (y g).transpose) 1)
    (h : Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (y g * E) (E * c g)) :
    Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (y (complexConjugation p * g * complexConjugation p) * (E.transpose)⁻¹) ((E.transpose)⁻¹ * c (complexConjugation p * g * complexConjugation p)) := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := polarization_condition
  rw [mul_one] at eb
  have ha' := transpose_mem H.tr ha
  have hEt := res_transpose hE
  have hJm : maximalIdeal R * 𝔟 ≤ maximalIdeal R := Ideal.mul_le_left
  obtain ⟨hu, hu1⟩ := add_inv hJm ha'
  have e1 : E.transpose * (y g).transpose = (c g).transpose * E.transpose * (1 + a.transpose) := by
    rw [← Matrix.transpose_mul, ea, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_add,
      Matrix.transpose_one]
  set Y := y (complexConjugation p * g * complexConjugation p)
  set N := (E.transpose)⁻¹ with hN
  have e2 : Y * N * ((c g).transpose * E.transpose * (1 + a.transpose)) = 1 + b := by
    rw [← e1, ← eb]
    calc _ = Y * (N * E.transpose) * (y g).transpose := by noncomm_ring
      _ = _ := by rw [hN, res_inv_mul hEt, mul_one]
  refine ⟨(1 + b) * (1 + a.transpose)⁻¹ - 1, ?_, ?_⟩
  · rw [show (1 + b) * (1 + a.transpose)⁻¹ - 1 = b * (1 + a.transpose)⁻¹ + ((1 + a.transpose)⁻¹ - 1) by noncomm_ring]
    exact add_mem (smul_mem_mul hb hu) hu1
  · have k1 : ∀ M : Mat n R, (1 + a.transpose) * ((1 + a.transpose)⁻¹ * M) = M := fun M => by
      rw [← mul_assoc, res_mul_inv (res_add hJm ha'), one_mul]
    have k2 : ∀ M : Mat n R, E.transpose * (N * M) = M := fun M => by
      rw [← mul_assoc, hN, res_mul_inv hEt, one_mul]
    have k3 : (c g).transpose * c (complexConjugation p * g * complexConjugation p) = 1 := mul_eq_one_comm.1 (H.polarised₂ g hg)
    rw [add_sub_cancel, ← e2]
    generalize c (complexConjugation p * g * complexConjugation p) = C at k3 ⊢
    simp only [mul_assoc, k1, k2, k3, mul_one]

end Polar.Hyp

theorem exists_polar {Z : Set (Place p)} (hZ : ArtinSoluble.IsLevel D.K.G Z) (hZF : IsStable D.F Z)
    (hZA : ∀ w ∈ Z, w ∈ pPlaces p ∨ (w.IsMoving ∧ w.D ≤ D.Γ))
    {R : Type} [CommRing R] [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (hp : ¬ IsUnit (p : R))
    (𝒜 : Subalgebra R (Mat n R)) (𝔟 : Ideal R) (𝔠 : Place p → Ideal R) (c x : 𝔾 p → Mat n R)
    {σ : Type} [Finite σ] {v : σ → Place p} (hv : IsReps D.F (pPlaces p) v) (e : σ → Mat n R)
    (h𝔠 : ∀ w, 𝔟 ≤ 𝔠 w ∧ 𝔠 w ≠ ⊤ ∧ ∀ g ∈ D.F, 𝔠 (g • w) = 𝔠 w)
    (hgen : ∃ s : Finset (Mat n R), s.card ≤ 2 * (n + 1) ^ 2 ∧ Submodule.span R (s : Set (Mat n R)) = 𝒜.toSubmodule)
    (htr : ∀ a ∈ 𝒜, a.transpose ∈ 𝒜) (hnorm : ∀ g ∈ D.k, ∀ a ∈ 𝒜, c g * a * c g⁻¹ ∈ 𝒜) (hc : IsPar D Z 𝔠 ⊥ c)
    (he : ∀ i, e i ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule)
    (f : σ → Mat n R) (hx : IsOrdSol2 D Z 𝒜 (IsLocalRing.maximalIdeal R) 𝔠 ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule)
      (𝔟 • 𝒜.toSubmodule) c x v e f) (hf : ∀ i, (1 + f i).transpose * (1 + e i) - 1 ∈ 𝔟 • 𝒜.toSubmodule)
    (hf𝔪 : ∀ i, f i ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule) :
    ∃ (x₂ : 𝔾 p → Mat n R) (e₂ : σ → Mat n R),
      IsOrdSol D Z 𝒜 (IsLocalRing.maximalIdeal R) 𝔠 ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule)
        ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) c x₂ v e₂ ∧
      (∀ g ∈ D.k, Cong (𝔟 • 𝒜.toSubmodule) (x₂ g) (x g)) ∧ ∀ i, e₂ i - e i ∈ 𝔟 • 𝒜.toSubmodule := by
  have hcm := D.c_mem
  have hb : 𝔟 ≤ maximalIdeal R := (h𝔠 (D.B.place 1)).1.trans (IsLocalRing.le_maximalIdeal (h𝔠 _).2.1)
  have bot : ∀ {a b : Mat n R}, Cong (⊥ : Submodule R (Mat n R)) a b → a = b := by
    rintro a b ⟨z, hz, h⟩
    rw [(Submodule.mem_bot R).1 hz, add_zero, one_mul] at h
    exact h
  have H : Polar.Hyp D 𝒜 𝔟 c x :=
    ⟨hb, htr, hnorm, fun g hg h hh => bot (hc.mul g hg h hh), hc.res, fun g hg => bot (hc.pol g hg), hx.res, hx.mem,
      hx.mul, hx.pol⟩
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.1 (two_unit D hp)
  have hΓk : D.Γ ≤ D.k.toSubgroup := D.Γ_le_L.trans D.L_le_k
  let γ : σ → Mat n R := fun i => (1 + f i).transpose * (1 + e i) - 1
  let e₂ : σ → Mat n R := fun i => e i - r • γ i * (1 + e i)
  have hE₂ : ∀ i, 1 + e₂ i = (1 - r • γ i) * (1 + e i) := fun i => by simp only [e₂]; noncomm_ring
  have he₂ : ∀ i, e₂ i - e i ∈ 𝔟 • 𝒜.toSubmodule := fun i => by
    simp only [e₂, sub_sub_cancel_left]
    exact neg_mem (smul_mem_mul (Submodule.smul_mem _ r (hf i)) (add_mem (one_mem _) (mem_of_smul (he i))))
  have hframe : ∀ i, ∀ g ∈ (v i).D, g ∈ D.k →
      Cong ((maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (mid r x g * (1 + e₂ i)) ((1 + e₂ i) * c g) := fun i g hg hk => by
    rw [hE₂]
    exact H.mid_frame r hk (he i) (hf𝔪 i) (hf i) (hx.frame i g hg hk) (hx.frame' i _ (tau_D hg) (tau_mem hk))
  refine ⟨mid r x, e₂, ⟨Polar.Hyp.mid_cont r hx.cont, fun g hg => H.mid_res r hg, fun g hg h hh => H.mid_mul r hg hh,
    fun g hg => H.mid_pol hr hg, ?_, ?_, ?_, ?_, ?_, hframe, ?_⟩, fun g hg => H.mid_cong r hg, he₂⟩
  · intro w hw g hg hk
    refine H.mid_unr r (hx.unr w hw g hg hk) (hx.unr (complexConjugation p • w) (fun h => hw ?_) _ (tau_I hg) (tau_mem hk))
    have := hZF _ hcm _ h
    rwa [smul_smul, complexConjugation_sq₂, one_smul] at this
  · intro q hq hov
    have hkk : ∀ y : 𝔾 p, complexConjugation p * y * (complexConjugation p)⁻¹ ∈ D.k.toSubgroup ↔ y ∈ D.k.toSubgroup := fun y => by
      rw [inv_eq_of_mul_eq_one_left complexConjugation_sq₂]
      exact ⟨fun h => tau_tau y ▸ tau_mem h, tau_mem⟩
    have hov' := hov.conj hkk
    have hq' : (complexConjugation p • q).w ∈ Z := by rw [Marked.smul_w]; exact hZF _ hcm _ hq
    have hφ : ∀ q : Marked p, q.w ∈ Z → q.IsOver D.k → x q.φ ∈ 𝒜 := fun q hq hov => by
      rcases hZA _ hq with h | ⟨-, h⟩
      · exact (hov.moving ⟨p, h⟩).elim
      · exact hx.memΓ _ (h hov.isFrob.mem_D)
    have h2 := hx.chart _ hq' hov'
    have hA2 := hφ _ hq' hov'
    simp only [Marked.smul_w, Marked.smul_τ, Marked.smul_φ, inv_eq_of_mul_eq_one_left complexConjugation_sq₂,
      (h𝔠 q.w).2.2 _ hcm] at h2 hA2
    exact H.mid_chart r (IsLocalRing.le_maximalIdeal (h𝔠 _).2.1) (hov.isTau.1.2) hov.isFrob.mem
      (hφ q hq hov) hA2 (hx.chart q hq hov) h2
  · intro g hg
    rw [mid, mul_assoc]
    exact mul_mem (H.factor_mem r hg) (hx.mem g hg)
  · exact fun g hg => mul_mem (H.factor_mem r (hΓk hg)) (hx.memΓ g hg)
  · have hmem : ∀ g ∈ D.Γ, mid r x g ∈ 𝒜 := fun g hg => mul_mem (H.factor_mem r (hΓk hg)) (hx.memΓ g hg)
    refine le_antisymm (sup_le (Submodule.span_le.2 (Set.image_subset_iff.2 hmem)) Submodule.smul_le_right) ?_
    refine le_of_eq_of_le hx.span.symm (sup_le (Submodule.span_le.2 (Set.image_subset_iff.2 fun g hg => ?_)) le_sup_right)
    show x g ∈ Submodule.span R (mid r x '' D.Γ) ⊔ maximalIdeal R • 𝒜.toSubmodule
    have hd : x g - mid r x g ∈ maximalIdeal R • 𝒜.toSubmodule := by
      have : x g - mid r x g = r • defect x g * x g := by rw [mid]; noncomm_ring
      rw [this]
      exact smul_mem_mul (Submodule.smul_mem _ r (H.B_le (H.defect_mem (hΓk hg)))) (hx.memΓ g hg)
    rw [← add_sub_cancel (mid r x g) (x g)]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨g, hg, rfl⟩) hd
  · intro i g hg hk
    have hk' := tau_mem hk
    have hg' : complexConjugation p * g * complexConjugation p ∈ (v i).D := by
      have := tau_D hg
      rwa [smul_smul, complexConjugation_sq₂, one_smul] at this
    have hE2r : IsResiduallyTrivial (1 + e₂ i) := by
      refine res_add le_rfl (𝒜 := 𝒜) ?_
      simpa using add_mem (H.B_le (he₂ i)) (he i)
    have := H.dual_frame hk' hE2r (H.mid_pol hr hk') (hframe i _ hg' hk')
    rwa [tau_tau] at this

end ArtinAllFieldsProofs.EventuallyFullOrder
