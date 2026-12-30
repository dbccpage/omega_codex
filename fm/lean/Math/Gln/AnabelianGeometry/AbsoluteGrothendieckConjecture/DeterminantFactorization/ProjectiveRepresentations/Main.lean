import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.ProjectiveRepresentations.CyclicOrDihedral
namespace AbsoluteGrothendieck.DeterminantFactorization.ProjectiveRepresentations
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem four_le_prime_sq : 4 ≤ p ^ 2 := by
  have := (Fact.out : p.Prime).two_le
  nlinarith

theorem two_lt_card_of_cyclic_cosets {P : Type} [Group P] (t : P →* Multiplicative (ZMod (p ^ 2) × ZMod (p ^ 2)))
    (ht : Function.Surjective t) {ι : Type} [Finite ι] (s : P) (u : ι → P)
    (h : ∀ g, ∃ (n : ℤ) (i : ι), g = s ^ n * u i) : 2 < Nat.card ι := by
  have h4 := four_le_prime_sq (p := p)
  haveI : NeZero (p ^ 2) := ⟨by omega⟩
  have hs : Function.Surjective fun q : ZMod (p ^ 2) × ι =>
      q.1 • Multiplicative.toAdd (t s) + Multiplicative.toAdd (t (u q.2)) := fun a => by
    obtain ⟨g, hg⟩ := ht (Multiplicative.ofAdd a)
    obtain ⟨n, i, rfl⟩ := h g
    refine ⟨((n : ZMod (p ^ 2)), i), ?_⟩
    have := congrArg Multiplicative.toAdd hg
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, toAdd_ofAdd] at this
    simp only [Int.cast_smul_eq_zsmul]
    exact this
  have := Nat.card_le_card_of_surjective _ hs
  simp only [Nat.card_prod, Nat.card_zmod] at this
  have := Nat.le_of_mul_le_mul_left this (by omega)
  omega

theorem two_lt_card_of_squares_mem {P : Type} [Group P] [Finite P] (t : P →* Multiplicative (ZMod (p ^ 2) × ZMod (p ^ 2)))
    (ht : Function.Surjective t) (K : Subgroup P) (h : ∀ g, ∃ u : P, u ^ 2 ∈ K ∧ (u * g) ^ 2 ∈ K) :
    2 < Nat.card K := by
  have h4 := four_le_prime_sq (p := p)
  have h2 : (2 : ZMod (p ^ 2)) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff 2 (p ^ 2)).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by omega) this
    omega
  have ex : ∀ a, ∃ v : K, Multiplicative.toAdd (t v) = a + a := fun a => by
    obtain ⟨g, hg⟩ := ht (Multiplicative.ofAdd a)
    obtain ⟨u, h1, h2⟩ := h g
    refine ⟨⟨(u ^ 2)⁻¹ * (u * g) ^ 2, K.mul_mem (K.inv_mem h1) h2⟩, ?_⟩
    simp only [map_mul, map_inv, sq, hg, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    abel
  obtain ⟨v0, e0⟩ := ex 0
  obtain ⟨v1, e1⟩ := ex (1, 0)
  obtain ⟨v2, e2⟩ := ex (0, 1)
  haveI := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff]
  refine ⟨v0, v1, v2, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact h2 (by have := congrArg Prod.fst (e0.symm.trans e1); simp at this; linear_combination -this)
  · exact h2 (by have := congrArg Prod.snd (e0.symm.trans e2); simp at this; linear_combination -this)
  · exact h2 (by have := congrArg Prod.fst (e1.symm.trans e2); simp at this; linear_combination this)

theorem noCyclicIndexTwoNoPGL2Map_holds : NoCyclicIndexTwoNoSmallKernelPGL2Map p := by
  intro P _ _ hP t ht
  refine ⟨fun S hS => ?_, fun k _ _ _ f => ?_⟩
  · obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := S)
    refine two_lt_card_of_cyclic_cosets t ht (s : P) (fun q : P ⧸ S => q.out⁻¹) fun g => ?_
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul S g⁻¹
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hs v)
    refine ⟨n, (g⁻¹ : P), ?_⟩
    have e : (s : P) ^ n = v := by rw [← hn]; simp
    rw [e, hv]
    group
  · have fin : ∀ L : P → Matrix (Fin 2) (Fin 2) k, (∀ g, (L g).det ≠ 0) →
        (∀ g h, ∃ c : k, c ≠ 0 ∧ L (g * h) = c • (L g * L h)) → (∀ g, (∃ c : k, L g = c • 1) → g ∈ f.ker) →
        (∀ g, (L g 0 1 = 0 ∧ L g 1 0 = 0) ∨ (L g 0 0 = 0 ∧ L g 1 1 = 0)) → 2 < Nat.card f.ker := fun L h1 h2 h3 h4 => by
      rcases projectiveRep_cyclic_or_dihedral f.ker L h1 h2 h3 h4 with ⟨s, hs⟩ | h
      · refine two_lt_card_of_cyclic_cosets t ht s (fun u : f.ker => (u : P)) fun g => ?_
        obtain ⟨n, u, hu, e⟩ := hs g
        exact ⟨n, ⟨u, hu⟩, e⟩
      · exact two_lt_card_of_squares_mem t ht _ h
    by_cases hf : ∀ g, f g = 1
    · exact two_lt_card_of_cyclic_cosets t ht 1 (fun u : f.ker => (u : P)) fun g => ⟨0, ⟨g, hf g⟩, by simp⟩
    choose G hG using fun g => ProjGenLinGroup.mk_surjective (f g)
    have eqv : ∀ A B : GL (Fin 2) k, ProjGenLinGroup.mk A = ProjGenLinGroup.mk B →
        ∃ c : k, c ≠ 0 ∧ (B : Matrix (Fin 2) (Fin 2) k) = c • (A : Matrix (Fin 2) (Fin 2) k) := fun A B h => by
      obtain ⟨u, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 h
      refine ⟨u, u.ne_zero, ?_⟩
      ext i j
      simp [mul_comm]
    have sc : ∀ A : GL (Fin 2) k, (∃ c : k, (A : Matrix (Fin 2) (Fin 2) k) = c • 1) → ProjGenLinGroup.mk A = 1 :=
      fun A ⟨c, hc⟩ => ProjGenLinGroup.mk_eq_one.2 (GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2
        ⟨c, by rw [hc, scalar_apply, smul_one_eq_diagonal]⟩)
    haveI : Nontrivial f.range := by
      obtain ⟨g, hg⟩ := not_forall.1 hf
      exact ⟨⟨⟨f g, g, rfl⟩, 1, fun h => hg (congrArg Subtype.val h)⟩⟩
    haveI : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
    haveI := (hP.of_surjective _ f.rangeRestrict_surjective).center_nontrivial
    obtain ⟨⟨⟨_, z, rfl⟩, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center f.range)
    have hz1' : f z ≠ 1 := fun h => hz1 (Subtype.ext (Subtype.ext h))
    have hc : ∀ g, f g * f z = f z * f g := fun g =>
      congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨f g, g, rfl⟩)
    obtain ⟨T, a, b, hT, hab, hZ⟩ := exists_diagonalization_of_pow_scalar (G z : Matrix (Fin 2) (Fin 2) k) (GeneralLinearGroup.det_ne_zero _)
      (fun h => hz1' (hG z ▸ sc _ h)) (Nat.card P - 1) (by
        obtain ⟨c, -, hc⟩ := eqv 1 (G z ^ (Nat.card P - 1 + 1)) (by
          rw [map_pow, hG, ← map_pow, Nat.sub_add_cancel Nat.card_pos, pow_card_eq_one', map_one, map_one])
        exact ⟨c, by simpa using hc⟩)
    have i1 : T⁻¹ * T = 1 := nonsing_inv_mul T (Ne.isUnit hT)
    have i2 : T * T⁻¹ = 1 := mul_nonsing_inv T (Ne.isUnit hT)
    have mm : ∀ A B : Matrix (Fin 2) (Fin 2) k, T⁻¹ * A * T * (T⁻¹ * B * T) = T⁻¹ * (A * B) * T := fun A B => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T, i2, Matrix.one_mul]
    have dd : ∀ g, (T⁻¹ * (G g : Matrix (Fin 2) (Fin 2) k) * T).det ≠ 0 := fun g => by
      rw [det_mul, det_mul]
      refine mul_ne_zero (mul_ne_zero (fun h => ?_) (GeneralLinearGroup.det_ne_zero _)) hT
      have := congrArg det i1
      rw [det_mul, h, zero_mul, det_one] at this
      exact zero_ne_one this
    have hD : T⁻¹ * (G z : Matrix (Fin 2) (Fin 2) k) * T = !![a, 0; 0, b] := by
      rw [Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, i1, Matrix.one_mul]
    have hab0 : a ≠ 0 ∧ b ≠ 0 := by
      have := dd z
      rw [hD, det_fin_two_of, mul_zero, sub_zero] at this
      exact mul_ne_zero_iff.1 this
    refine fin (fun g => T⁻¹ * (G g : Matrix (Fin 2) (Fin 2) k) * T) dd (fun g h => ?_) (fun g ⟨c, hc⟩ => ?_)
      fun g => ?_
    · obtain ⟨c, c0, hc⟩ := eqv (G g * G h) (G (g * h)) (by rw [map_mul, hG, hG, hG, map_mul])
      exact ⟨c, c0, by rw [mm, hc, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul]⟩
    · refine (hG g).symm.trans (sc _ ⟨c, ?_⟩)
      have := congrArg (fun X => T * X * T⁻¹) hc
      simp only [Matrix.mul_assoc, i2, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul] at this
      rwa [← Matrix.mul_assoc, i2, Matrix.one_mul] at this
    · obtain ⟨c, -, hc⟩ := eqv (G z * G g) (G g * G z) (by rw [map_mul, map_mul, hG, hG, hc])
      refine diagonal_or_antidiagonal_of_mul_eq_smul _ hab0.1 hab0.2 hab (c := c) ?_
      rw [← hD, mm, mm, ← Units.val_mul, hc, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul]
end AbsoluteGrothendieck.DeterminantFactorization.ProjectiveRepresentations
