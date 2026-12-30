import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.EisensteinLadder.PowerSumMasses.ResiduallyTrivialModel
open ArtinSoluble IsLocalRing
variable {A B R G : Type} [CommRing A] [CA.IsCNL A] [CommRing B] [CommRing R] [Group G] [TopologicalSpace G] {n : ℕ}

theorem local_of_nil [Nontrivial B] [Algebra A B] [Module.Finite A B] (h : ∀ b : B, ∃ a, IsNilpotent (b - algebraMap A B a)) :
    ∃ _ : CA.IsCNL B, IsLocalHom (algebraMap A B) := by
  have key (M : Ideal B) [M.IsMaximal] (a : A) : algebraMap A B a ∈ M ↔ a ∈ maximalIdeal A :=
    SetLike.ext_iff.1 (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) M)) a
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  have : IsLocalRing B := .of_unique_max_ideal ⟨M, hM, fun M' _ => Ideal.ext fun b => by
    obtain ⟨a, z⟩ := h b
    rw [← sub_add_cancel b (algebraMap A B a), M'.add_mem_iff_right (nilradical_le_prime M' z), M.add_mem_iff_right (nilradical_le_prime M z), key M, key M']⟩
  exact ⟨CA.isCNL_of_finite_of_isLocalRing (algebraMap A B) (RingHom.finite_algebraMap.2 ‹_›), ⟨fun a => not_imp_not.1 (key (maximalIdeal B) a).2⟩⟩

theorem nil_of_mem [IsLocalRing R] [IsArtinianRing R] {r : R} (h : r ∈ maximalIdeal R) : IsNilpotent r :=
  ((isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›).imp fun k e => Ideal.mem_bot.1 (e.le (Ideal.pow_mem_pow h k))

theorem dvd_of_roots [IsArtinianRing R] {W W' : Polynomial R} (mo : W.Monic)
    (h : ∀ (R' : Type) [CommRing R'] [IsLocalRing R'] [IsArtinianRing R'] (g : R →+* R') u, W.eval₂ g u = 0 → W'.eval₂ g u = 0) : W ∣ W' := by
  have := mo.finite_adjoinRoot
  have : IsArtinianRing (AdjoinRoot W) := .of_finite R _
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, Polynomial.aeval_def]
  refine eq_zero_of_localization _ fun J _ => ?_
  rw [Polynomial.hom_eval₂]
  exact h _ _ _ (by rw [← Polynomial.hom_eval₂, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root, map_zero])

variable [Algebra A R] {ρ : MatRep G (Fin (n + 1)) R}

theorem exists_span (c : ρ.Cont A) : ∃ s : Finset R, ∀ N : Submodule A R, (s : Set R) ⊆ N ↔ ∀ i k g, ρ g i k ∈ N :=
  (Submodule.fg_iSup _ fun i => Submodule.fg_iSup _ fun k => (c i k).fg_span).imp fun s e N => by
    rw [← Submodule.span_le, e]; simp only [iSup_le_iff, Submodule.span_le, Set.range_subset_iff, SetLike.mem_coe]

variable [IsLocalRing R]

theorem exists_scale (c : ρ.Cont A) (frac : ∀ b : R, ∃ c, IsUnit (algebraMap A R c) ∧ ∃ a, algebraMap A R c * b = algebraMap A R a)
    (pos : 0 < n → ∃ c ∈ maximalIdeal A, IsUnit (algebraMap A R c)) (low : ∀ g i k, k < i → ρ g i k ∈ maximalIdeal R)
    (diag : ∀ g i, ∃ a ∈ maximalIdeal A, ρ g i i - 1 - algebraMap A R a ∈ maximalIdeal R) :
    ∃ (σ : MatRep G (Fin (n + 1)) R) (D : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ), σ.Cont A ∧ (∀ g, σ g = D.1 * ρ g * D⁻¹.1) ∧
      ∀ g i k, ∃ a ∈ maximalIdeal A, (σ g - 1) i k - algebraMap A R a ∈ maximalIdeal R := by
  obtain ⟨s, hs⟩ := exists_span c
  choose d unit a ha using frac
  obtain ⟨e, em, eu⟩ : ∃ e, (0 < n → e ∈ maximalIdeal A) ∧ IsUnit (algebraMap A R e) :=
    if h : 0 < n then (pos h).imp fun _ k => ⟨fun _ => k.1, k.2⟩ else ⟨1, h.elim, by simp⟩
  have den : ∀ i k g, ∃ a, algebraMap A R a = (∏ b ∈ s, d b) • ρ g i k :=
    (hs ((LinearMap.range (Algebra.linearMap A R)).comap (LinearMap.lsmul A R (∏ b ∈ s, d b)))).1 fun b m => by
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem d m
      refine ⟨t * a b, show algebraMap A R _ = (∏ b ∈ s, d b) • b from ?_⟩
      rw [ht, Algebra.smul_def, map_mul, map_mul, ← ha]; ring
  obtain ⟨u, hu⟩ : IsUnit (algebraMap A R (e * ∏ b ∈ s, d b)) := by rw [map_mul, map_prod]; exact eu.mul (IsUnit.prod_iff.2 fun b _ => unit b)
  obtain ⟨u, rfl⟩ := inv_surjective u
  generalize ∏ b ∈ s, d b = t at den hu
  have inv (k : ℕ) : u.1 ^ k * u⁻¹.1 ^ k = 1 := by rw [← mul_pow]; simp
  let D : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ := ⟨.diagonal (u.1 ^ ·.1), .diagonal (u⁻¹.1 ^ ·.1), by simp [← mul_pow], by simp [← mul_pow]⟩
  let σ : MatRep G (Fin (n + 1)) R := ⟨⟨fun g => D.1 * ρ g * D⁻¹.1, by simp⟩, by simp [-Matrix.coe_units_inv, mul_assoc]⟩
  have val g i k : σ g i k = u.1 ^ i.1 * ρ g i k * u⁻¹.1 ^ k.1 := by simp [σ, D]
  refine ⟨σ, D, fun i k => (((IsCont.const _).mul (c i k)).mul (.const _)).congr fun g => (val g i k).symm, fun _ => rfl, fun g i k => ?_⟩
  rw [Matrix.sub_apply, val]
  rcases lt_trichotomy i k with l | rfl | l
  · obtain ⟨a, ha⟩ := den i k g
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt l
    refine ⟨e * ((e * t) ^ m * a), Ideal.mul_mem_right _ _ (em (by omega)), ?_⟩
    convert (maximalIdeal R).zero_mem using 1
    rw [Matrix.one_apply_ne l.ne, map_mul, map_mul, map_pow, ← hu, ha, Algebra.smul_def, hm]
    rw [map_mul] at hu
    linear_combination (ρ g i k * u⁻¹.1 ^ (m + 1)) * inv i + (ρ g i k * u⁻¹.1 ^ m) * hu
  · rw [mul_right_comm, inv, one_mul, Matrix.one_apply_eq]; exact diag g i
  · refine ⟨0, zero_mem _, ?_⟩
    rw [Matrix.one_apply_ne l.ne', map_zero, sub_zero, sub_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (low g i k l))

theorem exists_model [IsArtinianRing R] (c : ρ.Cont A) (h : ∀ g i k, ∃ a ∈ maximalIdeal A, (ρ g - 1) i k - algebraMap A R a ∈ maximalIdeal R) :
    ∃ (B : Type) (_ : CommRing B) (_ : CA.IsCNL B) (_ : Algebra A B) (ι : B →ₐ[A] R) (σ : MatRep G (Fin (n + 1)) B), Module.Finite A B ∧
      IsLocalHom (algebraMap A B) ∧ Function.Injective ι ∧ σ.Cont B ∧ (∀ g, (σ g).map ι = ρ g) ∧ ∀ g i k, (σ g - 1) i k ∈ maximalIdeal B := by
  obtain ⟨s, hs⟩ := exists_span c
  let C : Subalgebra A R := .comap (Ideal.Quotient.mkₐ A (maximalIdeal R)) ⊥
  have mem r : r ∈ C ↔ ∃ a, r - algebraMap A R a ∈ maximalIdeal R :=
    (Subalgebra.mem_comap _ _ _).trans (Algebra.mem_bot.trans (exists_congr fun a => eq_comm.trans Ideal.Quotient.eq))
  have sC : (s : Set R) ⊆ C := (hs (Subalgebra.toSubmodule C)).2 fun i k g => by
    have o : (1 : Matrix _ _ R) i k ∈ C := by rw [Matrix.one_apply]; split_ifs; exacts [C.one_mem, C.zero_mem]
    simpa using C.add_mem ((mem _).2 ((h g i k).imp fun _ => And.right)) o
  obtain ⟨B, fin, le, ent⟩ : ∃ B : Subalgebra A R, Module.Finite A B ∧ B ≤ C ∧ ∀ i k g, ρ g i k ∈ B := by
    refine ⟨Algebra.adjoin A s, Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet fun r m => ?_, Algebra.adjoin_le sC,
      (hs (Subalgebra.toSubmodule (Algebra.adjoin A s))).1 Algebra.subset_adjoin⟩
    obtain ⟨a, z⟩ := (mem r).1 (sC m)
    obtain ⟨k, z⟩ := nil_of_mem z
    simpa using (show IsIntegral A (r - algebraMap A R a) from ⟨_, Polynomial.monic_X_pow k, by simpa using z⟩).add (isIntegral_algebraMap (x := a))
  have nil (b : B) (m : b.1 ∈ maximalIdeal R) : IsNilpotent b := (nil_of_mem m).imp fun _ e => Subtype.ext e
  obtain ⟨cnl, loc⟩ := local_of_nil (A := A) (B := B) fun b => ((mem b).1 (le b.2)).imp fun a m => nil _ m
  have inj : Function.Injective (B.val.mapMatrix (m := Fin (n + 1))) := Matrix.map_injective Subtype.val_injective
  let σ : MatRep G (Fin (n + 1)) B := ⟨⟨fun g => .of fun i k => ⟨_, ent i k g⟩, inj (by rw [map_one B.val.mapMatrix]; exact ρ.map_one)⟩,
    fun g k => inj (by rw [map_mul B.val.mapMatrix]; exact ρ.map_mul g k)⟩
  have cont : σ.Cont A := fun i k => .of_injective B.val.toLinearMap Subtype.val_injective (c i k)
  refine ⟨B, _, cnl, _, B.val, σ, fin, loc, Subtype.val_injective, cont.extend B, fun _ => rfl, fun g i k => ?_⟩
  obtain ⟨a, m, z⟩ := h g i k
  have e : B.val.mapMatrix (σ g - 1) = ρ g - 1 := by rw [map_sub, map_one]; rfl
  rw [← e] at z
  exact (Submodule.sub_mem_iff_left _ (map_nonunit (algebraMap A B) a m)).1 (nilradical_le_prime _ (nil _ z))

end ArtinAllFields.EisensteinLadder.PowerSumMasses.ResiduallyTrivialModel
