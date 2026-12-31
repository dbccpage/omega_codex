import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

section Ent
variable {R : Type} [CommRing R] {n : ℕ}

def Ent (I : Ideal R) (y : Mat n R) : Prop := ∀ i j, y i j ∈ I

theorem Ent.mul_right {I : Ideal R} {a : Mat n R} (h : Ent I a) (b : Mat n R) : Ent I (a * b) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => I.mul_mem_right _ (h i k)

theorem Ent.mul_left {I : Ideal R} {a : Mat n R} (h : Ent I a) (b : Mat n R) : Ent I (b * a) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => I.mul_mem_left _ (h k j)

theorem Ent.mul {I J : Ideal R} {a b : Mat n R} (ha : Ent I a) (hb : Ent J b) : Ent (I * J) (a * b) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => Ideal.mul_mem_mul (ha i k) (hb k j)

theorem Ent.sub {I : Ideal R} {a b : Mat n R} (ha : Ent I a) (hb : Ent I b) : Ent I (a - b) := fun i j => by
  rw [Matrix.sub_apply]; exact sub_mem (ha i j) (hb i j)

theorem Ent.add {I : Ideal R} {a b : Mat n R} (ha : Ent I a) (hb : Ent I b) : Ent I (a + b) := fun i j => by
  rw [Matrix.add_apply]; exact add_mem (ha i j) (hb i j)

theorem Ent.mono {I J : Ideal R} (h : I ≤ J) {a : Mat n R} (ha : Ent I a) : Ent J a := fun i j => h (ha i j)

theorem ent_of_mem_smul {I : Ideal R} {N : Submodule R (Mat n R)} {a : Mat n R} (ha : a ∈ I • N) : Ent I a := by
  refine Submodule.smul_induction_on ha (fun r hr m _ => fun i j => ?_) (fun x y hx hy => hx.add hy)
  rw [Matrix.smul_apply, smul_eq_mul]; exact I.mul_mem_right _ hr

theorem Ent.mem_smul_top {I : Ideal R} {a : Mat n R} (ha : Ent I a) : a ∈ I • (⊤ : Submodule R (Mat n R)) := by
  classical
  rw [Matrix.matrix_eq_sum_single a]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have e : Matrix.single i j (a i j) = a i j • Matrix.single i j (1 : R) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]; exact Submodule.smul_mem_smul (ha i j) Submodule.mem_top

theorem artinRees_mem_smul_of_entries_mem_pow [IsNoetherianRing R] (𝒜 : Subalgebra R (Mat n R)) (I : Ideal R) :
    ∃ N : ℕ, ∀ z ∈ 𝒜, Ent (I ^ N) z → z ∈ I • 𝒜.toSubmodule := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I 𝒜.toSubmodule
  refine ⟨k + 1, fun z hz he => ?_⟩
  have h1 : z ∈ I ^ (k + 1) • (⊤ : Submodule R (Mat n R)) ⊓ 𝒜.toSubmodule := ⟨he.mem_smul_top, hz⟩
  rw [hk (k + 1) (Nat.le_succ k), Nat.add_sub_cancel_left, pow_one] at h1
  exact Submodule.smul_mono le_rfl inf_le_right h1

end Ent

section Tr
variable {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ} {𝒜 : Subalgebra R (Mat n R)}

variable (𝒜) in
def Tr (u : Mat n R) : Prop := ∀ a ∈ 𝒜, u * a * u⁻¹ - a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule

theorem tr_one_add {f : Mat n R} (hf : f ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule) : Tr 𝒜 (1 + f) := by
  intro a ha
  have hd : IsUnit (1 + f).det := det_unit (res1_one_add le_rfl hf)
  have hA : 1 + f ∈ 𝒜 := add_mem (one_mem 𝒜) (mem_A_of_smul hf)
  have hi : (1 + f)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 hA hd
  have hinv : (1 + f) * (1 + f)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  have key : (1 + f) * a * (1 + f)⁻¹ - a = (f * a - a * f) * (1 + f)⁻¹ := by
    have h1 : (f * a - a * f) * (1 + f)⁻¹ = ((1 + f) * a - a * (1 + f)) * (1 + f)⁻¹ := by
      congr 1; noncomm_ring
    rw [h1, sub_mul, mul_assoc a, hinv, mul_one]
  rw [key]
  exact mul_mem_smul_left (sub_mem (mul_mem_smul_left hf ha) (mul_mem_smul_right ha hf)) hi

theorem tr_mul {u v : Mat n R} (hu : Nrm 𝒜 u) (htu : Tr 𝒜 u) (htv : Tr 𝒜 v) : Tr 𝒜 (u * v) := by
  intro a ha
  have e : u * v * a * (u * v)⁻¹ - a = u * (v * a * v⁻¹ - a) * u⁻¹ + (u * a * u⁻¹ - a) := by
    rw [Matrix.mul_inv_rev]; noncomm_ring
  rw [e]
  exact add_mem (conj_mem_smul hu (htv a ha)) (htu a ha)

theorem conj_sub_of_eq {u v f : Mat n R} (hv : Nrm 𝒜 v) (hf : f ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule)
    (e : u = (1 + f) * v) :
    ∀ a ∈ 𝒜, u * a * u⁻¹ - v * a * v⁻¹ ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
  intro a ha
  have h := tr_one_add hf (v * a * v⁻¹) (hv.2 a ha)
  have e2 : u * a * u⁻¹ = (1 + f) * (v * a * v⁻¹) * (1 + f)⁻¹ := by
    rw [e, Matrix.mul_inv_rev]; simp only [mul_assoc]
  rw [e2]; exact h

omit [IsLocalRing R] in
theorem nrm_one : Nrm 𝒜 (1 : Mat n R) :=
  ⟨by rw [Matrix.det_one]; exact isUnit_one, fun a ha => by rw [inv_one, mul_one, one_mul]; exact ha⟩

omit [IsLocalRing R] in
theorem Nrm.pow {u : Mat n R} (hu : Nrm 𝒜 u) (k : ℕ) : Nrm 𝒜 (u ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact nrm_one
  | succ k ih => rw [pow_succ]; exact ih.mul hu

theorem exists_tr_of_ent [IsNoetherianRing R] (𝒜 : Subalgebra R (Mat n R)) :
    ∃ N : ℕ, ∀ u : Mat n R, Nrm 𝒜 u → Ent (IsLocalRing.maximalIdeal R ^ N) (u - 1) → Tr 𝒜 u := by
  obtain ⟨N, hN⟩ := artinRees_mem_smul_of_entries_mem_pow 𝒜 (IsLocalRing.maximalIdeal R)
  refine ⟨N, fun u hu he a ha => hN _ (sub_mem (hu.2 a ha) ha) ?_⟩
  have hinv : u * u⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu.1
  have e : u * a * u⁻¹ - a = ((u - 1) * a - a * (u - 1)) * u⁻¹ := by
    have h1 : ((u - 1) * a - a * (u - 1)) * u⁻¹ = (u * a - a * u) * u⁻¹ := by congr 1; noncomm_ring
    rw [h1, sub_mul, mul_assoc a, hinv, mul_one]
  rw [e]
  exact ((he.mul_right a).sub (he.mul_left a)).mul_right _

theorem ent_iff_map {z : Mat n R} :
    Ent (IsLocalRing.maximalIdeal R) z ↔ (IsLocalRing.residue R).mapMatrix z = 0 := by
  constructor
  · intro h; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply]
    exact (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at this
    exact (IsLocalRing.residue_eq_zero_iff _).1 this

theorem ent_geom {p : ℕ} {y : Mat n R} (hy : Ent (IsLocalRing.maximalIdeal R) y)
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) :
    Ent (IsLocalRing.maximalIdeal R) (∑ i ∈ Finset.range p, (1 + y) ^ i) := by
  rw [ent_iff_map] at hy ⊢
  have hp' : (p : IsLocalRing.ResidueField R) = 0 := by
    rw [← map_natCast (IsLocalRing.residue R)]; exact (IsLocalRing.residue_eq_zero_iff _).2 hp
  rw [map_sum]
  simp only [map_pow, map_add, map_one, hy, add_zero, one_pow, Finset.sum_const, Finset.card_range]
  ext i j
  rw [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_mul, hp', zero_mul]

theorem ent_pow_p {p : ℕ} (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) {k : ℕ} {y : Mat n R}
    (hy : Ent (IsLocalRing.maximalIdeal R ^ (k + 1)) y) :
    Ent (IsLocalRing.maximalIdeal R ^ (k + 1 + 1)) ((1 + y) ^ p - 1) := by
  have hy1 : Ent (IsLocalRing.maximalIdeal R) y := hy.mono (Ideal.pow_le_self (Nat.succ_ne_zero k))
  have e := geom_sum_mul (1 + y) p
  rw [add_sub_cancel_left] at e
  rw [← e, pow_succ']
  exact (ent_geom hy1 hp).mul hy

theorem ent_pow_pt {p : ℕ} (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) {y : Mat n R}
    (hy : Ent (IsLocalRing.maximalIdeal R) y) (t : ℕ) :
    Ent (IsLocalRing.maximalIdeal R ^ (t + 1)) ((1 + y) ^ p ^ t - 1) := by
  induction t with
  | zero => simp only [pow_zero, pow_one, zero_add, add_sub_cancel_left]; exact hy
  | succ t ih =>
    have e : (1 + y) ^ p ^ (t + 1) = (1 + ((1 + y) ^ p ^ t - 1)) ^ p := by
      rw [add_sub_cancel, pow_succ, pow_mul]
    rw [e]; exact ent_pow_p hp ih

end Tr

end ArtinAllFieldsProofs.OrderLiftingStep
