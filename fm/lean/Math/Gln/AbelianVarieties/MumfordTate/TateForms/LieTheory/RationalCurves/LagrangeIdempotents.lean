import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.RationalCurves.TorusWeightParts

open Matrix Polynomial

namespace MumfordTateTateForms

variable {n : ℕ}

theorem exists_nat_eq_mul_rat_add {κ : Type} [Fintype κ] [DecidableEq κ] (a : κ → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ N : ℕ, ∃ K : κ → ℕ, ∀ k, (K k : ℚ) = D * a k + N := by
  set D : ℕ := ∏ k, (a k).den with hDdef
  have hD : 0 < D := Finset.prod_pos fun k _ => (a k).den_pos
  have hz : ∀ k, ∃ z : ℤ, (D : ℚ) * a k = z := by
    intro k
    refine ⟨(∏ l ∈ Finset.univ.erase k, ((a l).den : ℤ)) * (a k).num, ?_⟩
    have h0 : ((a k).den : ℚ) ≠ 0 := by exact_mod_cast (a k).den_nz
    have hden : ((a k).den : ℚ) * a k = (a k).num := by
      calc ((a k).den : ℚ) * a k = (a k).den * ((a k).num / (a k).den) := by rw [Rat.num_div_den]
        _ = (a k).num := by field_simp
    rw [hDdef, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    push_cast
    rw [← hden]
    ring
  choose z hz using hz
  obtain ⟨Nz, hNz⟩ : ∃ Nz : ℕ, ∀ k, (z k).natAbs ≤ Nz :=
    ⟨∑ k, (z k).natAbs, fun k => Finset.single_le_sum (f := fun l => (z l).natAbs)
      (fun l _ => Nat.zero_le _) (Finset.mem_univ k)⟩
  refine ⟨D, hD, Nz, fun k => (z k + (Nz : ℤ)).toNat, fun k => ?_⟩
  have hle : 0 ≤ z k + (Nz : ℤ) := by
    have h2 : -z k ≤ ((z k).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      exact neg_le_abs (z k)
    have h3 : ((z k).natAbs : ℤ) ≤ (Nz : ℤ) := by exact_mod_cast hNz k
    linarith
  have h4 : (((z k + (Nz : ℤ)).toNat : ℤ) : ℚ) = ((z k + (Nz : ℤ) : ℤ) : ℚ) := by
    rw [Int.toNat_of_nonneg hle]
  rw [hz k]
  push_cast at h4
  exact_mod_cast h4

variable {L : Type} [Field L] [Algebra ℚ L] [DecidableEq L] (S : Finset L)

noncomputable def lagrangeIdempotent (Z : Matrix (Fin n) (Fin n) L) (a : S) : Matrix (Fin n) (Fin n) L :=
  aeval Z (Lagrange.basis S id (a : L))

theorem sum_lagrangeIdempotent (Z : Matrix (Fin n) (Fin n) L) (hZ : aeval Z (∏ r ∈ S, (X - C r)) = 0) :
    ∑ a : S, lagrangeIdempotent S Z a = 1 := by
  rcases S.eq_empty_or_nonempty with hS0 | hS0
  · have h1 : (1 : Matrix (Fin n) (Fin n) L) = 0 := by simpa [hS0] using hZ
    have : Subsingleton (Matrix (Fin n) (Fin n) L) := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  · unfold lagrangeIdempotent
    rw [← map_sum (aeval Z), Finset.sum_coe_sort S (fun r => Lagrange.basis S id r),
      Lagrange.sum_basis (Set.injOn_id _) hS0, map_one]

theorem lagrangeIdempotent_mul (Z : Matrix (Fin n) (Fin n) L) (hZ : aeval Z (∏ r ∈ S, (X - C r)) = 0)
    (a : S) : lagrangeIdempotent S Z a * Z = (a : L) • lagrangeIdempotent S Z a := by
  have hdvd : (∏ r ∈ S, (X - C r)) ∣ Lagrange.basis S id (a : L) * (X - C (a : L)) := by
    refine Finset.prod_dvd_of_coprime
      ((pairwise_coprime_X_sub_C (s := fun r : L => r) Function.injective_id).set_pairwise _)
      fun r hr => ?_
    rw [Polynomial.dvd_iff_isRoot, IsRoot, eval_mul, eval_sub, eval_X, eval_C]
    by_cases hra : r = a
    · rw [hra, sub_self, mul_zero]
    · have h0 := Lagrange.eval_basis_of_ne (s := S) (v := id) (i := (a : L)) (j := r)
        (fun h => hra h.symm) hr
      simp only [id] at h0
      rw [h0, zero_mul]
  obtain ⟨g, hg⟩ := hdvd
  have h0 : aeval Z (Lagrange.basis S id (a : L) * (X - C (a : L))) = 0 := by
    rw [hg, map_mul, hZ, zero_mul]
  rw [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, mul_sub,
    mul_smul_comm, mul_one, sub_eq_zero] at h0
  exact h0

theorem sum_smul_lagrangeIdempotent (Z : Matrix (Fin n) (Fin n) L)
    (hZ : aeval Z (∏ r ∈ S, (X - C r)) = 0) : ∑ a : S, (a : L) • lagrangeIdempotent S Z a = Z := by
  calc ∑ a : S, (a : L) • lagrangeIdempotent S Z a = ∑ a : S, lagrangeIdempotent S Z a * Z :=
        Finset.sum_congr rfl fun a _ => (lagrangeIdempotent_mul S Z hZ a).symm
    _ = Z := by rw [← Finset.sum_mul, sum_lagrangeIdempotent S Z hZ, one_mul]

section Galois

variable (hS : ∀ σ : L ≃ₐ[ℚ] L, ∀ s ∈ S, σ s ∈ S)

def nodeGaloisAction (σ : L ≃ₐ[ℚ] L) (a : S) : S := ⟨σ a, hS σ a a.2⟩

theorem nodeGaloisAction_bijective (σ : L ≃ₐ[ℚ] L) : Function.Bijective (nodeGaloisAction S hS σ) :=
  Finite.injective_iff_bijective.mp fun a b h =>
    Subtype.ext (σ.injective (congrArg Subtype.val h))

include hS in
theorem image_nodes_algEquiv_eq (σ : L ≃ₐ[ℚ] L) : S.image σ = S := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hS σ y hy
  · rw [Finset.card_image_of_injective _ σ.injective]

theorem lagrangeIdempotent_map (Y : Matrix (Fin n) (Fin n) ℚ) (σ : L ≃ₐ[ℚ] L) (a : S) :
    (lagrangeIdempotent S (Y.map (algebraMap ℚ L)) a).map σ =
      lagrangeIdempotent S (Y.map (algebraMap ℚ L)) (nodeGaloisAction S hS σ a) := by
  have hb : (Lagrange.basis S id (a : L)).map (σ : L →+* L) = Lagrange.basis S id (σ a) := by
    have himg : (S.erase (a : L)).image σ = S.erase (σ a) := by
      rw [Finset.image_erase σ.injective, image_nodes_algEquiv_eq S hS σ]
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, map_inv₀, map_sub, id]
    rw [← himg, Finset.prod_image (fun x _ y _ h => σ.injective h)]
    rfl
  unfold lagrangeIdempotent nodeGaloisAction
  simp only
  rw [← hb, aeval_def, aeval_def, eval₂_map]
  have hZ : ((σ : L →+* L).mapMatrix : Matrix (Fin n) (Fin n) L →+* _) (Y.map (algebraMap ℚ L)) =
      Y.map (algebraMap ℚ L) := by
    ext i j
    simp
  have hc : ((σ : L →+* L).mapMatrix : Matrix (Fin n) (Fin n) L →+* _).comp
      (algebraMap L (Matrix (Fin n) (Fin n) L)) =
      (algebraMap L (Matrix (Fin n) (Fin n) L)).comp (σ : L →+* L) := by
    ext x i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  have := Polynomial.hom_eval₂ (Lagrange.basis S id (a : L))
    (algebraMap L (Matrix (Fin n) (Fin n) L)) ((σ : L →+* L).mapMatrix) (Y.map (algebraMap ℚ L))
  rw [hZ, hc] at this
  rw [← this]
  rfl

noncomputable def nodeSpanCoordinates : (S → ℚ) →ₗ[ℚ] L where
  toFun m := ∑ a, algebraMap ℚ L (m a) * (a : L)
  map_add' u v := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
      Finset.mul_sum, mul_assoc]

theorem nodeSpanCoordinates_single (a : S) : nodeSpanCoordinates S (Pi.single a 1) = a := by
  change ∑ x : S, algebraMap ℚ L ((Pi.single a (1 : ℚ) : S → ℚ) x) * (x : L) = a
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same, map_one, one_mul]

theorem exists_section_nodeSpanCoordinates : ∃ ψ : L →ₗ[ℚ] (S → ℚ),
    ∀ m, nodeSpanCoordinates S (ψ (nodeSpanCoordinates S m)) = nodeSpanCoordinates S m := by
  obtain ⟨g, hg⟩ := (nodeSpanCoordinates S).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend g
  refine ⟨ψ, fun m => ?_⟩
  have h1 : ψ (nodeSpanCoordinates S m) = g ⟨nodeSpanCoordinates S m, LinearMap.mem_range_self _ m⟩ :=
    LinearMap.congr_fun hψ ⟨nodeSpanCoordinates S m, LinearMap.mem_range_self _ m⟩
  have h2 := LinearMap.congr_fun hg ⟨nodeSpanCoordinates S m, LinearMap.mem_range_self _ m⟩
  rw [h1]
  exact congrArg Subtype.val h2

noncomputable def nodeSpanSection : L →ₗ[ℚ] (S → ℚ) := Classical.choose (exists_section_nodeSpanCoordinates S)

theorem nodeSpanSection_spec (m : S → ℚ) :
    nodeSpanCoordinates S (nodeSpanSection S (nodeSpanCoordinates S m)) = nodeSpanCoordinates S m :=
  Classical.choose_spec (exists_section_nodeSpanCoordinates S) m

variable [FiniteDimensional ℚ L]

noncomputable def nodeSectionGaloisAverage (v : L) (r : S) : ℚ :=
  ∑ σ : L ≃ₐ[ℚ] L, nodeSpanSection S (σ v) (nodeGaloisAction S hS σ r)

theorem nodeSectionGaloisAverage_sum {J : Type} [Fintype J] (x : J → L) (r : S) :
    ∑ j, nodeSectionGaloisAverage S hS (x j) r = nodeSectionGaloisAverage S hS (∑ j, x j) r := by
  unfold nodeSectionGaloisAverage
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_sum σ, map_sum (nodeSpanSection S), Finset.sum_apply]

theorem nodeSectionGaloisAverage_zero (r : S) : nodeSectionGaloisAverage S hS 0 r = 0 := by
  simp [nodeSectionGaloisAverage]

theorem nodeSectionGaloisAverage_invariant (τ : L ≃ₐ[ℚ] L) (v : L) (r : S) :
    nodeSectionGaloisAverage S hS (τ v) (nodeGaloisAction S hS τ r) = nodeSectionGaloisAverage S hS v r := by
  unfold nodeSectionGaloisAverage
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => rfl)

theorem sum_nodeSectionGaloisAverage_mul (a : S) :
    ∑ r : S, algebraMap ℚ L (nodeSectionGaloisAverage S hS a r) * (r : L) =
      algebraMap ℚ L (Fintype.card (L ≃ₐ[ℚ] L) : ℚ) * (a : L) := by
  unfold nodeSectionGaloisAverage
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ σ : L ≃ₐ[ℚ] L,
      ∑ r : S, algebraMap ℚ L (nodeSpanSection S (σ a) (nodeGaloisAction S hS σ r)) * (r : L) = a := by
    intro σ
    apply σ.injective
    rw [map_sum]
    simp_rw [map_mul, AlgEquiv.commutes]
    change ∑ r : S, (fun t : S => algebraMap ℚ L (nodeSpanSection S (σ a) t) * (t : L))
      (nodeGaloisAction S hS σ r) = σ a
    rw [(nodeGaloisAction_bijective S hS σ).sum_comp
      (fun t : S => algebraMap ℚ L (nodeSpanSection S (σ a) t) * (t : L))]
    change nodeSpanCoordinates S (nodeSpanSection S (σ a)) = σ a
    have hs : σ (a : L) = nodeSpanCoordinates S (Pi.single (nodeGaloisAction S hS σ a) 1) :=
      (nodeSpanCoordinates_single S (nodeGaloisAction S hS σ a)).symm
    rw [hs, nodeSpanSection_spec]
  rw [Finset.sum_congr rfl fun σ _ => key σ]
  simp

end Galois

end MumfordTateTateForms
