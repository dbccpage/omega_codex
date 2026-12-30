import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.ReductionEquivariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InverseLimitCochains

theorem gen_ker {R O : Type} [CommRing O] [CommRing R] [Algebra O R] (I : Ideal R) (p k : ℕ) (x : R ⧸ I)
    (h : I ≤ I ⊔ Ideal.span {(p : R) ^ k}) :
    (Ideal.Quotient.factorₐ O h).toLinearMap x = 0 ↔ x ∈ Set.range ((p : O) ^ k • (LinearMap.id : (R ⧸ I) →ₗ[O] R ⧸ I)) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  show Ideal.Quotient.mk (I ⊔ Ideal.span {(p : R) ^ k}) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hv
    refine ⟨Ideal.Quotient.mk I t, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, map_pow, map_natCast, map_add,
      Ideal.Quotient.eq_zero_iff_mem.2 hu, zero_add, map_mul, map_pow, map_natCast, mul_comm]
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.smul_apply, LinearMap.id_apply, Algebra.smul_def, map_pow, map_natCast,
      ← map_natCast (Ideal.Quotient.mk I), ← map_pow, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hy
    have e : x = (p : R) ^ k * y - ((p : R) ^ k * y - x) := by ring
    rw [e]
    exact sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))) (Ideal.mem_sup_left hy)

theorem gen_lim {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] [Module.Free O M] [Module.Finite O M]
    (p : ℕ) [IsAdicComplete (Ideal.span {(p : O)}) O] :
    (∀ x : M, (∀ k : ℕ, ∃ y, x = (p : O) ^ k • y) → x = 0) ∧
    ∀ f : ℕ → M, (∀ k : ℕ, ∃ y, f (k + 1) - f k = (p : O) ^ k • y) →
      ∃ L : M, ∀ k : ℕ, ∃ y, L - f k = (p : O) ^ k • y := by
  let b := Module.Free.chooseBasis O M
  have hI : ∀ k : ℕ, ((Ideal.span {(p : O)}) ^ k • ⊤ : Submodule O O) = Ideal.span {(p : O) ^ k} := fun k => by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  constructor
  · intro x hx
    refine b.ext_elem fun i => ?_
    rw [map_zero, Finsupp.zero_apply]
    refine IsHausdorff.haus (I := Ideal.span {(p : O)}) inferInstance _ fun k => ?_
    obtain ⟨y, rfl⟩ := hx k
    rw [SModEq.zero, hI, Ideal.mem_span_singleton, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro f hf
    have hL : ∀ i, ∃ L : O, ∀ k : ℕ, (p : O) ^ k ∣ b.repr (f k) i - L := fun i => by
      obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {(p : O)}) inferInstance (f := fun k => b.repr (f k) i) (by
        intro a d had
        rw [SModEq.sub_mem, hI, Ideal.mem_span_singleton]
        induction d, had using Nat.le_induction with
        | base => simp
        | succ d hd ih =>
          obtain ⟨y, hy⟩ := hf d
          have e : b.repr (f a) i - b.repr (f (d + 1)) i =
              (b.repr (f a) i - b.repr (f d) i) - (p : O) ^ d * b.repr y i := by
            rw [← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, ← hy, map_sub, Finsupp.sub_apply]
            ring
          rw [e]
          exact dvd_sub ih (Dvd.dvd.mul_right (pow_dvd_pow _ hd) _))
      refine ⟨L, fun k => ?_⟩
      have e := hL k
      rw [SModEq.sub_mem, hI, Ideal.mem_span_singleton] at e
      exact e
    choose L hL using hL
    refine ⟨b.equivFun.symm L, fun k => ?_⟩
    choose y hy using fun i => hL i k
    refine ⟨b.equivFun.symm fun i => - y i, b.equivFun.injective (funext fun i => ?_)⟩
    rw [map_sub, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Module.Basis.equivFun_apply, mul_neg, ← hy i]
    ring

variable {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc : ℕ)

theorem freeM : Module.Free c.O (MM D c W0 n (aFree D c n j)) ∧ Module.Finite c.O (MM D c W0 n (aFree D c n j)) := by
  have h1 := (quotientRing_free_and_finite D c n j).1
  have h2 := (quotientRing_free_and_finite D c n j).2
  have h3 := (freeV D c W0).1
  have h4 := (freeV D c W0).2
  exact ⟨inferInstance, inferInstance⟩

theorem qM_eq_zero_iff_exists_pow_smul (k : ℕ) (x : MM D c W0 n (aFree D c n j)) :
    coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) x = 0 ↔ ∃ y, x = (B.p : c.O) ^ k • y := by
  have hex : Function.Exact ((B.p : c.O) ^ k • (LinearMap.id : AA D c n j →ₗ[c.O] AA D c n j))
      (Ideal.Quotient.factorₐ c.O (freeIdeal_le_indexedIdeal D c n j k)).toLinearMap :=
    fun x => gen_ker (aFree D c n j) B.p k x (freeIdeal_le_indexedIdeal D c n j k)
  have h := rTensor_exact (DescendedBasicLattice c W0) hex (Ideal.Quotient.factor_surjective (freeIdeal_le_indexedIdeal D c n j k)) x
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at h
  exact h.trans ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

theorem existsUnique_lim (a : ∀ k, MM D c W0 n (aK D c n j k))
    (ha : ∀ k, a k = coefficientModuleReduction W0 (aK_succ_le_aK D c n j k) (a (k + 1))) :
    ∃! m, ∀ k, a k = coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) m := by
  obtain ⟨-, -, hpc⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  have := hpc.out
  have h1 := (freeM D c W0 n j).1
  have h2 := (freeM D c W0 n j).2
  obtain ⟨hsep, hlim⟩ := gen_lim (O := c.O) (M := MM D c W0 n (aFree D c n j)) B.p
  choose f hf using fun k => moduleReduction_surjective D c W0 n (freeIdeal_le_indexedIdeal D c n j k) (a k)
  obtain ⟨L, hL⟩ := hlim f fun k => (qM_eq_zero_iff_exists_pow_smul D c W0 n j k _).1 (by
    rw [map_sub, hf, ← moduleReduction_trans D c W0 n (freeIdeal_le_indexedIdeal D c n j (k + 1)) (aK_succ_le_aK D c n j k), hf, ← ha, sub_self])
  have hL' : ∀ k, a k = coefficientModuleReduction W0 (freeIdeal_le_indexedIdeal D c n j k) L := fun k => by
    rw [← hf k]
    have e := (qM_eq_zero_iff_exists_pow_smul D c W0 n j k _).2 (hL k)
    rw [map_sub, sub_eq_zero] at e
    exact e.symm
  refine ⟨L, hL', fun m hm => sub_eq_zero.1 (hsep _ fun k => (qM_eq_zero_iff_exists_pow_smul D c W0 n j k _).1 ?_)⟩
  rw [map_sub, ← hm k, ← hL' k, sub_self]

end ArtinGaloisProofs.InverseLimitCochains
