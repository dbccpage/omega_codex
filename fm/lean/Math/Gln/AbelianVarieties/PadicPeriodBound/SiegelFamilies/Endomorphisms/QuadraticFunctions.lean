import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FourTermRelation

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.B
variable {n : ℕ}

theorem lift_char (χ : (Fin n → ℝ) → AddCircle (4 : ℝ)) (c : Continuous χ) (h0 : χ 0 = 0) (h : ∀ x y, χ (x + y) = χ x + χ y) :
    ∃ L : (Fin n → ℝ) →L[ℝ] ℝ, ∀ x, (L x : AddCircle (4 : ℝ)) = χ x := by
  have cov := AddCircle.isCoveringMap_coe (4 : ℝ)
  obtain ⟨F, ⟨F0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨χ, c⟩ 0 0 (by simp [h0])
  have e : ∀ x, (F x : AddCircle (4 : ℝ)) = χ x := fun x => congrFun hF x
  have a : ∀ x y, F (x + y) = F x + F y := fun x y =>
    congrFun (cov.eq_of_comp_eq (g₁ := fun y => F (x + y)) (g₂ := fun y => F x + F y) (by fun_prop) (by fun_prop)
      (funext fun y => by simp [e, h]) 0 (by simp [F0])) y
  exact ⟨(AddMonoidHom.mk' F a).toRealLinearMap F.continuous, e⟩

theorem coe_eq {a b : ℝ} : (a : AddCircle (4 : ℝ)) = b ↔ ∃ k : ℤ, a - b = 4 * k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact exists_congr fun k => by rw [zsmul_eq_mul, mul_comm, eq_comm]

theorem lin_graph (G : (Fin n → ℝ) → (Fin n → ℝ) → Prop) (c : IsClosed {p : (Fin n → ℝ) × (Fin n → ℝ) | G p.1 p.2})
    (ex : ∀ x, ∃ y, G x y) (un : ∀ x y, G x y → ∀ y', G x y' ↔ ∃ m, y' - y = zr (4 • m))
    (ad : ∀ x y x' y', G x y → G x' y' → G (x + x') (y + y')) (z : ∀ l, G (zr (4 • l)) 0) :
    ∃ U : Mat ℤ n, ∀ x, G x (qr (zq U) *ᵥ x) := by
  have un' : ∀ x y, G x y → ∀ y', G x y' ↔ ∀ i, (y' i : AddCircle (4 : ℝ)) = y i := fun x y h y' => by
    simp only [un x y h, coe_eq, Classical.skolem, funext_iff, zr, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
    norm_num
  choose ψ hψ using ex
  haveI : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩
  have ct : ∀ i, Continuous fun x => (ψ x i : AddCircle (4 : ℝ)) := fun i => by
    refine continuous_iff_isClosed.2 fun C hC => ?_
    let K := Set.Icc (0 : Fin n → ℝ) fun _ => 4
    have := isClosedMap_fst_of_compactSpace (X := Fin n → ℝ) (Y := K) {p | G p.1 p.2 ∧ (p.2.1 i : AddCircle (4 : ℝ)) ∈ C}
      ((c.preimage (f := fun p : (Fin n → ℝ) × K => (p.1, p.2.1)) (by fun_prop)).inter
        (hC.preimage (f := fun p : (Fin n → ℝ) × K => (p.2.1 i : AddCircle (4 : ℝ))) ((AddCircle.continuous_mk' 4).comp
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))))
    convert this using 1
    ext x
    constructor
    · intro hx
      choose y hy ey using fun j => AddCircle.eq_coe_Ico (ψ x j : AddCircle (4 : ℝ))
      exact ⟨(x, ⟨y, fun j => (hy j).1, fun j => (hy j).2.le⟩), ⟨(un' _ _ (hψ x) y).2 ey, (ey i).symm ▸ hx⟩, rfl⟩
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      rwa [(un' _ _ (hψ _) _).1 h1 i] at h2
  have z0 : G 0 0 := by convert z 0; funext i; simp [zr]
  choose L hL using fun i => lift_char _ (ct i) ((un' _ _ z0 _).1 (hψ 0) i) fun x y =>
    (un' _ _ (ad _ _ _ _ (hψ x) (hψ y)) _).1 (hψ _) i
  have gl : ∀ x, G x fun i => L i x := fun x => (un' _ _ (hψ x) _).2 fun i => hL i x
  choose m hm using fun j => (un _ _ (z (Pi.single j 1)) _).1 (gl _)
  refine ⟨of fun i j => m j i, fun x => ?_⟩
  convert gl x using 1
  funext i
  have e : ∀ j, L i (Pi.single j 1) = m j i := fun j => by
    have a := congrFun (hm j) i
    have b : zr (4 • Pi.single j 1) = (4 : ℝ) • (Pi.single j 1 : Fin n → ℝ) := by
      funext k; by_cases h : k = j <;> simp [zr, h]
    rw [b] at a
    simpa [zr] using a
  conv_rhs => rw [pi_eq_sum_univ' x]
  simp [qr, zq, mulVec, dotProduct, e, mul_comm]

theorem quad_one (ρ : (Fin n → ℝ) → ℂ) (D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : Continuous ρ) (ne : ∀ x, ρ x ≠ 0) (h0 : ρ 0 = 1)
    (q : ∀ x y, ρ (x + y) * ρ (x - y) = ρ x ^ 2 * ρ y ^ 2) (al : ∀ x y, D x y = -D y x)
    (p : ∀ x l, ρ (x + zr (4 • l)) = ee (D x (zr (4 • l))) * ρ x) : (∀ x y, D x y = 0) ∧ ∀ x, ρ x = 1 := by
  have d : ∀ x, ρ (x + x) = ρ x ^ 4 := fun x => by
    have := q x x
    rw [sub_self, h0] at this
    linear_combination this
  have hf : ∀ y : Fin n → ℝ, ∃ w, y = w + w := fun y => ⟨(1 / 2 : ℝ) • y, by rw [← add_smul]; norm_num⟩
  have b : ∀ x y, ρ (y + x) = ee (D y x) * ρ y * ρ x := fun x => by
    refine dyadic (P := {x | ∀ y, ρ (y + x) = ee (D y x) * ρ y * ρ x}) ?_ (fun l y => ?_) (fun x hx y => ?_) x
    · rw [Set.setOf_forall]
      exact isClosed_iInter fun y => isClosed_eq (by fun_prop)
        (((continuous_exp_two_pi_I.comp (D y).continuous_of_finiteDimensional).mul continuous_const).mul c)
    · have := p 0 l
      rw [zero_add, h0, map_zero, LinearMap.zero_apply, expTwoPiI_zero, mul_one] at this
      rw [p y l, this, mul_one]
    · obtain ⟨w, rfl⟩ := hf y
      have a1 := q (w + x) x
      have a2 := q (w + x) w
      rw [add_sub_cancel_right, add_assoc, hx w, d, map_add] at a1
      rw [add_sub_cancel_left, add_right_comm] at a2
      rw [d, map_add, LinearMap.add_apply]
      apply mul_right_cancel₀ (pow_ne_zero 3 (ne x))
      linear_combination ρ x ^ 2 * a2 - ρ w ^ 2 * a1
  have e : ∀ x y, ee (D x y) = 1 := fun x y => by
    obtain ⟨w, rfl⟩ := hf y
    have a := b x w
    rw [add_comm, b w x, mul_right_comm] at a
    have a' := mul_right_cancel₀ (ne w) (mul_right_cancel₀ (ne x) a)
    rw [map_add, expTwoPiI_add₂]
    nth_rewrite 1 [a']
    rw [← expTwoPiI_add₂, al w x, neg_add_cancel, expTwoPiI_zero]
  refine ⟨fun x y => by_contra fun h => ?_, fun x => ?_⟩
  · obtain ⟨k, hk⟩ := exists_int_of_exp_two_pi_I_eq_one (e x ((2 * D x y)⁻¹ • y))
    rw [map_smul, smul_eq_mul] at hk
    have : (1 : ℝ) = 2 * k := by rw [← hk]; field_simp
    have : (1 : ℤ) = 2 * k := by exact_mod_cast this
    omega
  · obtain ⟨w, rfl⟩ := hf x
    have a := b w w
    rw [e, d] at a
    have : ρ w ^ 2 = 1 := mul_right_cancel₀ (pow_ne_zero 2 (ne w)) (by linear_combination a)
    rw [d]; linear_combination (ρ w ^ 2 + 1) * this

end MumfordTateTateForms.LG.LevelRing.B
