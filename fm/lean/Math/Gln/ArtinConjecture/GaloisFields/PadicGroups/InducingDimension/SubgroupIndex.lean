import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.IndependentPowers
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducingDimensionUpperBound
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1a
variable {x : LocalCorrespondence.LF} {n : ℕ} {p : O x} (hp : Valued.v (p : x.K) = WithZero.exp (-1)) (B : Matrix (Fin n) (Fin n) (O x))

def tP (P : (O x)[X]) : GL (Fin n) (O x) := u1 hp (aeval B P)

theorem tP_val_eq_one_add_smul_aeval (P : (O x)[X]) : (tP hp B P).val = 1 + p • aeval B P := rfl

theorem tP_mul_tP_eq (P Q : (O x)[X]) : tP hp B P * tP hp B Q = tP hp B (P + Q + C p * P * Q) := by
  refine Units.ext ?_
  rw [Units.val_mul, tP_val_eq_one_add_smul_aeval, tP_val_eq_one_add_smul_aeval, tP_val_eq_one_add_smul_aeval]
  simp only [map_add, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  abel

theorem tP_mul_comm (P Q : (O x)[X]) : tP hp B P * tP hp B Q = tP hp B Q * tP hp B P := by
  rw [tP_mul_tP_eq, tP_mul_tP_eq]
  congr 1
  ring

theorem aeval_mul_comm_self (P : (O x)[X]) : aeval B P * B = B * aeval B P := by
  have := congrArg (aeval B) (mul_comm P X)
  simpa only [map_mul, aeval_X] using this

theorem tP_val_commute_matrix (P : (O x)[X]) : (tP hp B P).val * B = B * (tP hp B P).val := by
  rw [tP_val_eq_one_add_smul_aeval, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, aeval_mul_comm_self]

theorem tP_zero_eq_one : tP hp B 0 = 1 := Units.ext (by rw [tP_val_eq_one_add_smul_aeval]; simp)

theorem fin_GL (R : Type) [CommRing R] [Finite R] : Finite (GL (Fin n) R) :=
  Finite.of_injective (fun g : GL (Fin n) R => (g.val : Fin n → Fin n → R)) (fun _ _ e => Units.ext e)

include hp in
theorem fin_quot (j : ℕ) : Finite (O x ⧸ UniformiserPowerIdeal p j) :=
  Nat.finite_of_card_ne_zero (by rw [card_quot hp]; exact pow_ne_zero _ q_ne)

theorem exists_reduction_polynomialUnit_eq_pow (c : ℕ) (P : (O x)[X]) (k : ℕ) : ∃ Q, red p c (tP hp B Q) = (red p c (tP hp B P)) ^ k := by
  induction k with
  | zero => exact ⟨0, by rw [tP_zero_eq_one, map_one, pow_zero]⟩
  | succ k ih =>
    obtain ⟨Q, hQ⟩ := ih
    exact ⟨Q + P + C p * Q * P, by rw [← tP_mul_tP_eq, map_mul, hQ, pow_succ]⟩

def PolynomialUnitsImage (c : ℕ) : Subgroup (GL (Fin n) (O x ⧸ UniformiserPowerIdeal p c)) where
  carrier := {g | ∃ P, red p c (tP hp B P) = g}
  one_mem' := ⟨0, by rw [tP_zero_eq_one, map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨P + Q + C p * P * Q, by rw [← tP_mul_tP_eq, map_mul]⟩
  inv_mem' := by
    rintro _ ⟨P, rfl⟩
    have := fin_quot hp c
    have := fin_GL (n := n) (O x ⧸ UniformiserPowerIdeal p c)
    set g := red p c (tP hp B P)
    obtain ⟨Q, hQ⟩ := exists_reduction_polynomialUnit_eq_pow hp B c P (orderOf g - 1)
    refine ⟨Q, ?_⟩
    rw [hQ]
    symm
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]

def ReductionPreimageSubgroup (c : ℕ) : Subgroup (GL (Fin n) (O x)) := (PolynomialUnitsImage hp B c).comap (red p c)

theorem exists_eq_mul_of_mem_reductionPreimageSubgroup {c : ℕ} {g : GL (Fin n) (O x)} (hg : g ∈ ReductionPreimageSubgroup hp B c) : ∃ (P : (O x)[X]) (k : GL (Fin n) (O x)),
    (∃ Y : Matrix (Fin n) (Fin n) (O x), k.val = 1 + p ^ c • Y) ∧ g = tP hp B P * k := by
  obtain ⟨P, hP⟩ := hg
  refine ⟨P, (tP hp B P)⁻¹ * g, (mem_ker_iff p).1 ?_, by group⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, hP, inv_mul_cancel]

include hp in
theorem ind_div (hind : LinearIndependent (IsLocalRing.ResidueField (O x))
    (fun i : Fin n => (B.map (IsLocalRing.residue (O x))) ^ (i : ℕ))) :
    ∀ (j : ℕ) (d : Fin n → O x), (∀ a b, p ^ j ∣ (∑ i, d i • B ^ (i : ℕ)) a b) → ∀ i, p ^ j ∣ d i := by
  intro j
  induction j with
  | zero => intro d _ i; simp
  | succ j ih =>
    intro d hd i
    have h0 : ∀ i, IsLocalRing.residue (O x) (d i) = 0 := by
      have hs : ∑ i, IsLocalRing.residue (O x) (d i) • (B.map (IsLocalRing.residue (O x))) ^ (i : ℕ) = 0 := by
        ext a b
        have := (res_eq_zero_iff hp).2 (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero j)) (hd a b))
        rw [Matrix.zero_apply, ← this]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Matrix.map_pow]; rfl
      exact Fintype.linearIndependent_iff.1 hind _ hs
    choose e he using fun i => (res_eq_zero_iff hp).1 (h0 i)
    have hde : ∑ i, d i • B ^ (i : ℕ) = p • ∑ i, e i • B ^ (i : ℕ) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he i, smul_smul]
    have := ih e (fun a b => by
      have h := hd a b
      rw [hde, Matrix.smul_apply, smul_eq_mul, pow_succ'] at h
      exact (mul_dvd_mul_iff_left (p_ne hp)).1 h) i
    rw [he i, pow_succ']
    exact mul_dvd_mul_left p this

include hp in
theorem pow_le_card_reducedPolynomialUnits (hind : LinearIndependent (IsLocalRing.ResidueField (O x))
    (fun i : Fin n => (B.map (IsLocalRing.residue (O x))) ^ (i : ℕ))) (c : ℕ) (hc : 1 ≤ c) :
    x.q ^ ((c - 1) * n) ≤ Nat.card (PolynomialUnitsImage hp B c) := by
  have := fin_quot hp c
  have := fin_GL (n := n) (O x ⧸ UniformiserPowerIdeal p c)
  have := fin_quot hp (c - 1)
  let s := Function.surjInv (Ideal.Quotient.mk_surjective (I := UniformiserPowerIdeal p (c - 1)))
  have hs : ∀ a, Ideal.Quotient.mk _ (s a) = a := Function.surjInv_eq _
  let P : (Fin n → O x ⧸ UniformiserPowerIdeal p (c - 1)) → (O x)[X] := fun a => ∑ i, C (s (a i)) * X ^ (i : ℕ)
  have hP : ∀ a, aeval B (P a) = ∑ i, s (a i) • B ^ (i : ℕ) := fun a => by
    simp only [P, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
  let F : (Fin n → O x ⧸ UniformiserPowerIdeal p (c - 1)) → PolynomialUnitsImage hp B c := fun a => ⟨red p c (tP hp B (P a)), P a, rfl⟩
  have hF : Function.Injective F := by
    intro a a' e
    have e' : red p c (tP hp B (P a)) = red p c (tP hp B (P a')) := congrArg Subtype.val e
    rw [red_eq_iff] at e'
    funext i
    rw [← hs (a i), ← hs (a' i), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ind_div hp B hind (c - 1) (fun i => s (a i) - s (a' i)) (fun u v => ?_) i
    have h := e' u v
    rw [tP_val_eq_one_add_smul_aeval, tP_val_eq_one_add_smul_aeval, hP, hP] at h
    have hA : (∑ i, s (a i) • B ^ (i : ℕ)) - ∑ i, s (a' i) • B ^ (i : ℕ) =
        ∑ i, (s (a i) - s (a' i)) • B ^ (i : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      simp only [sub_smul]
    have key : ∀ A A' : Matrix (Fin n) (Fin n) (O x), (1 + p • A) u v - (1 + p • A') u v = p * (A - A') u v := by
      intro A A'
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [key, hA, ← Nat.sub_add_cancel hc, pow_succ'] at h
    exact (mul_dvd_mul_iff_left (p_ne hp)).1 h
  have h1 := Nat.card_le_card_of_injective F hF
  rw [Nat.card_fun, Nat.card_fin, card_quot hp, ← pow_mul] at h1
  exact h1

include hp in
theorem index_reductionPreimageSubgroup_mul_card_le (c : ℕ) : (ReductionPreimageSubgroup hp B c).index * Nat.card (PolynomialUnitsImage hp B c) ≤ x.q ^ (c * (n * n)) := by
  have := fin_quot hp c
  have := fin_GL (n := n) (O x ⧸ UniformiserPowerIdeal p c)
  have h1 : (ReductionPreimageSubgroup hp B c).index ≤ (PolynomialUnitsImage hp B c).index := by
    rw [ReductionPreimageSubgroup, Subgroup.index_comap, ← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top
      (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
  have h2 := (PolynomialUnitsImage hp B c).card_mul_index
  have h3 : Nat.card (GL (Fin n) (O x ⧸ UniformiserPowerIdeal p c)) ≤ x.q ^ (c * (n * n)) := by
    have : Nat.card (GL (Fin n) (O x ⧸ UniformiserPowerIdeal p c)) ≤ Nat.card (Fin n → Fin n → O x ⧸ UniformiserPowerIdeal p c) :=
      Nat.card_le_card_of_injective
      (fun g : GL (Fin n) (O x ⧸ UniformiserPowerIdeal p c) => (g.val : Fin n → Fin n → O x ⧸ UniformiserPowerIdeal p c)) (fun _ _ e => Units.ext e)
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, card_quot hp, ← pow_mul, ← pow_mul] at this
    calc _ ≤ _ := this
      _ = _ := by ring_nf
  calc (ReductionPreimageSubgroup hp B c).index * Nat.card (PolynomialUnitsImage hp B c) ≤ (PolynomialUnitsImage hp B c).index * Nat.card (PolynomialUnitsImage hp B c) :=
        Nat.mul_le_mul_right _ h1
    _ = Nat.card (GL (Fin n) (O x ⧸ UniformiserPowerIdeal p c)) := by rw [mul_comm]; exact h2
    _ ≤ _ := h3

include hp in
theorem Nc_index_ne_zero (c : ℕ) : (ReductionPreimageSubgroup hp B c).index ≠ 0 := by
  have := fin_quot hp c
  have := fin_GL (n := n) (O x ⧸ UniformiserPowerIdeal p c)
  have hle : (red p c).ker ≤ ReductionPreimageSubgroup hp B c := fun g hg => by
    show red p c g ∈ PolynomialUnitsImage hp B c
    rw [MonoidHom.mem_ker.1 hg]
    exact (PolynomialUnitsImage hp B c).one_mem
  have hk : (red (n := n) p c).ker.index ≠ 0 := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  exact fun h0 => hk (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hle))

end ArtinGaloisProofs.InducingDimensionUpperBound
