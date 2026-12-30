import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ForMathlib.Compatibility.MemLp
open scoped TensorProduct
namespace ArtinAllFields.EF.MC.CoreGluing.MemberSystems
open ArtinSoluble ArtinSoluble.CA IsLocalRing Polynomial
open Algebra.TensorProduct (includeRight)
variable {Z A O R : Type} [CommRing Z] [CommRing A] [CommRing O] [CommRing R] [Algebra Z A] [Algebra Z O] [Algebra O R]

theorem adjoin_right {s : Set A} (h : Algebra.adjoin Z s = ⊤) : Algebra.adjoin O ((includeRight : A →ₐ[Z] O ⊗[Z] A) '' s) = ⊤ :=
  Algebra.TensorProduct.adjoin_one_tmul_image_eq_top s h

theorem inf_le [Module.Flat Z O] (𝔞 𝔟 : Ideal A) :
    𝔞.map (includeRight : A →ₐ[Z] O ⊗[Z] A) ⊓ 𝔟.map (includeRight : A →ₐ[Z] O ⊗[Z] A) ≤ (𝔞 ⊓ 𝔟).map (includeRight : A →ₐ[Z] O ⊗[Z] A) := by
  rintro x ⟨a, b⟩
  obtain ⟨y, rfl⟩ := (Ideal.map_includeRight_eq 𝔞).le a
  have z := (Module.Flat.lTensor_exact O (LinearMap.exact_subtype_mkQ (𝔟.restrictScalars Z)) _).2 ((Ideal.map_includeRight_eq 𝔟).le b)
  rw [← LinearMap.lTensor_comp_apply] at z
  obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact O (LinearMap.exact_subtype_ker_map _) _).1 z
  clear a b z
  induction y with
  | zero => simp
  | add _ _ a b => simp only [map_add]; exact add_mem a b
  | tmul c y => exact (Ideal.map_includeRight_eq (𝔞 ⊓ 𝔟)).ge ⟨c ⊗ₜ ⟨y.1.1, y.1.2, (Submodule.Quotient.mk_eq_zero (𝔟.restrictScalars Z)).1 y.2⟩, rfl⟩

theorem isLocal [IsLocalRing Z] [IsLocalRing A] [IsLocalRing O] [Module.Finite Z A] [Nontrivial (O ⊗[Z] A)]
    (l : maximalIdeal Z ≤ (maximalIdeal O).comap (algebraMap Z O)) (res : ∀ r : A, ∃ a : ℤ, r - a ∈ maximalIdeal A) : IsLocalRing (O ⊗[Z] A) := by
  have o (M : Ideal (O ⊗[Z] A)) [M.IsMaximal] := eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := O) M)
  have a (M : Ideal (O ⊗[Z] A)) [M.IsMaximal] : M.comap (includeRight : A →ₐ[Z] O ⊗[Z] A) = maximalIdeal A :=
    eq_maximalIdeal (isMaximal_of_map_le (f := algebraMap Z A) Algebra.IsIntegral.isIntegral (Ideal.map_le_iff_le_comap.2 fun c m => by
      simp only [Ideal.mem_comap, AlgHom.commutes]; exact (o M).ge (l m)))
  have k (x : O ⊗[Z] A) : ∃ c : O, ∀ (M : Ideal (O ⊗[Z] A)) [M.IsMaximal], x - algebraMap O _ c ∈ M := by
    induction x with
    | zero => exact ⟨0, by simp⟩
    | add _ _ a b =>
      obtain ⟨⟨c, a⟩, d, b⟩ := And.intro a b
      exact ⟨c + d, fun M _ => by rw [map_add, add_sub_add_comm]; exact add_mem (a M) (b M)⟩
    | tmul c r =>
      obtain ⟨n, m⟩ := res r
      refine ⟨c * n, fun M _ => ?_⟩
      convert M.mul_mem_left (algebraMap O _ c) ((a M).ge m) using 1
      rw [map_sub, map_mul, map_intCast, map_intCast, mul_sub]; simp
  refine .of_unique_max_ideal (existsUnique_of_exists_of_unique (Ideal.exists_maximal _) fun M N m n => m.eq_of_le n.ne_top fun x h => ?_)
  obtain ⟨c, k⟩ := k x
  exact (N.sub_mem_iff_left ((o N).ge ((o M).le (x := c) ((M.sub_mem_iff_right h).1 (k M))))).1 (k N)

section
variable [IsDomain O] [Module.IsTorsionFree O R] {r : R}

theorem eigen {a t : R} (s : Finset O) (n : r * t ≠ 0) (z : t * ∏ α ∈ s, (a - algebraMap O R α) = 0) : ∃ (u : R) (α : O), r * u ≠ 0 ∧ a * u = α • u := by
  classical
  induction s using Finset.strongInduction generalizing t with | _ s ih
  by_cases! h : ∃ α ∈ s, r * (t * (a - algebraMap O R α)) ≠ 0
  · obtain ⟨α, m, h⟩ := h
    exact ih _ (s.erase_ssubset m) h (by rwa [← s.mul_prod_erase _ m, ← mul_assoc] at z)
  obtain rfl | ⟨α, m⟩ := s.eq_empty_or_nonempty
  · simp_all
  obtain rfl : s = {α} := Finset.eq_singleton_iff_unique_mem.2 ⟨m, fun β k => smul_left_injective O n (by
    simp only [Algebra.smul_def]; linear_combination h α m - h β k)⟩
  rw [Finset.prod_singleton] at z
  exact ⟨t, α, n, by rw [Algebra.smul_def]; linear_combination z⟩

theorem exists_member {Q : O[X]} (ne : Q ≠ 0) (sp : Q.Splits) (nd : Q.roots.Nodup) {s : Set R} (fin : s.Finite) (z : ∀ a ∈ s, aeval a Q = 0) (n : r ≠ 0) :
    Algebra.adjoin O s = ⊤ → ∃ μ : R →ₐ[O] O, μ r ≠ 0 := by
  obtain ⟨t, n, h⟩ : ∃ t, r * t ≠ 0 ∧ ∀ a ∈ s, ∃ α : O, a * t = α • t := by
    induction s, fin using Set.Finite.induction_on with
    | empty => exact ⟨1, by simpa⟩
    | @insert a s _ _ ih =>
      obtain ⟨t, n, h⟩ := ih fun a m => z a (.inr m)
      have z := z a (.inl rfl)
      rw [sp.eq_prod_roots] at z
      obtain ⟨u, α, n, e⟩ := eigen (a := a) (r := r * t) (t := algebraMap O R Q.leadingCoeff) ⟨_, nd⟩
        (by rw [mul_comm, ← Algebra.smul_def]; exact smul_ne_zero (leadingCoeff_ne_zero.2 ne) n) (by simpa [map_multiset_prod] using z)
      exact ⟨t * u, by rwa [← mul_assoc], Set.forall_mem_insert.2 ⟨⟨α, by rw [mul_left_comm, e, mul_smul_comm]⟩,
        fun b m => (h b m).imp fun β e => by rw [← mul_assoc, e, smul_mul_assoc]⟩⟩
  intro gen
  have h (a) : ∃ α : O, α • t = a * t := by
    refine Algebra.adjoin_induction (fun a m => (h a m).imp fun _ => Eq.symm) (fun c => ⟨c, Algebra.smul_def ..⟩) ?_ ?_ (gen.ge (x := a) trivial) <;>
      rintro a b - - ⟨α, h⟩ ⟨β, k⟩
    exacts [⟨α + β, by rw [add_smul, h, k, add_mul]⟩, ⟨β * α, by rw [mul_smul, h, ← mul_smul_comm, k, mul_assoc]⟩]
  choose μ h using h
  have e {a α} (k : α • t = a * t) : μ a = α := smul_left_injective O (right_ne_zero_of_mul n) ((h a).trans k.symm)
  exact ⟨⟨.mk' ⟨⟨μ, e (by simp)⟩, fun a b => e (by rw [mul_smul, h, ← mul_smul_comm, h]; ring)⟩ fun a b => e (by simp [add_smul, h, add_mul]),
    fun c => e (Algebra.smul_def ..)⟩, fun (k : μ r = 0) => n (by rw [← h, k, zero_smul])⟩
end

theorem exists_poly (Z A K : Type) [CommRing Z] [IsDomain Z] [IsIntegrallyClosed Z] [Field K] [CharZero K] [Algebra Z K] [IsFractionRing Z K] [CommRing A] [Algebra Z A]
    [Module.Finite Z A] [IsReduced A] : ∃ Q : Z[X], Q.Monic ∧ ∀ (O : Type) [CommRing O] [IsDomain O] [Algebra Z O] [Module.Free Z A], Function.Injective (algebraMap Z O) →
      (Q.map (algebraMap Z O)).Splits → ∀ r : O ⊗[Z] A, r ≠ 0 → ∃ μ : O ⊗[Z] A →ₐ[O] O, μ r ≠ 0 := by
  obtain ⟨s, gen⟩ := Algebra.FiniteType.out (R := Z) (A := A)
  have m := monic_prod_of_monic s _ fun a _ => minpoly.monic (Algebra.IsIntegral.isIntegral (R := Z) a)
  obtain ⟨q, n, sq, d, pw⟩ := exists_squarefree_dvd_pow_of_ne_zero (m.map (algebraMap Z K)).ne_zero
  obtain ⟨Q, e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K m d
  have as : Associated (Q.map (algebraMap Z K)) q := ⟨((leadingCoeff_ne_zero.2 sq.ne_zero).isUnit.map C).unit, e⟩
  have m : Q.Monic := monic_of_injective (IsFractionRing.injective Z K) (by simpa [sq.ne_zero, Monic] using congrArg leadingCoeff e)
  rw [← as.pow_pow.dvd_iff_dvd_right, ← Polynomial.map_pow, map_dvd_map _ (IsFractionRing.injective Z K) ‹_›] at pw
  refine ⟨Q, m, fun O _ _ _ _ inj sp r ne => exists_member (m.map _).ne_zero sp ?_ (s.finite_toSet.image _) ?_ ne (adjoin_right gen)⟩
  · have i := IsFractionRing.injective O (FractionRing O)
    refine .of_map (algebraMap O (FractionRing O)) (Multiset.nodup_of_le (map_roots_le_of_injective _ i) (nodup_roots ?_))
    convert (as.symm.separable (PerfectField.separable_iff_squarefree.2 sq)).map
      (f := IsFractionRing.lift (g := (algebraMap O (FractionRing O)).comp (algebraMap Z O)) (i.comp inj)) using 1
    ext; simp
  · rintro _ ⟨a, m, rfl⟩
    have : aeval a Q = 0 := IsNilpotent.eq_zero ⟨n, (map_pow ..).symm.trans
      (aeval_eq_zero_of_dvd_aeval_eq_zero ((Finset.dvd_prod_of_mem _ m).trans pw) (minpoly.aeval Z a))⟩
    rw [aeval_map_algebraMap, aeval_algHom_apply, this, map_zero]

end ArtinAllFields.EF.MC.CoreGluing.MemberSystems
