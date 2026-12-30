import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Minors
import Gln.ForMathlib.Compatibility.MemLp
namespace ArtinSoluble.G.Can.MinorSpecialisation
open Charts
variable {ι Γ R K K' : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] [Group Γ] [CommRing R]

theorem map_pminor [CommRing K] (f : R →+* K) (M : Matrix ι ι R) (J) : pminor (M.map f) J = f (pminor M J) := (f.map_det _).symm

structure Sol (m : Finset (ι × Γ) → R) (s : ι → ι → R) (M : Matrix (ι × Γ) (ι × Γ) R) : Prop where
  inv : ∀ a b h g g', M (a, h * g) (b, h * g') = M (a, g) (b, g')
  minor : ∀ J, pminor M J = m J
  alt : ∀ a b, ∑ g, M (b, 1) (a, g) = -∑ g, M (a, 1) (b, g)
  sq : ∀ a b, (∑ g, M (a, 1) (b, g)) ^ 2 = s a b

variable {m : Finset (ι × Γ) → R} {s : ι → ι → R} {n : ι}
theorem Sol.map [CommRing K] {M} (h : Sol m s M) (f : R →+* K) : Sol (fun J => f (m J)) (fun a b => f (s a b)) (M.map f) :=
  ⟨by simp [h.inv], fun J => by rw [map_pminor, h.minor], fun a b => by simpa using congrArg f (h.alt a b),
    fun a b => by simpa using congrArg f (h.sq a b)⟩

variable [Field K] [Field K']
theorem Sol.integral [Algebra R K] {M} (h : Sol (fun J => algebraMap R K (m J)) (fun a b => algebraMap R K (s a b)) M)
    (u : ∀ a ≠ n, IsUnit (s a n)) (z w) : IsIntegral R (M z w) := by
  wlog c : IsAlgClosed K generalizing K
  · exact (CompatibilityTheory.isIntegral_algebraMap_iff (RingHom.injective _)).1 (this (K := AlgebraicClosure K) (h.map (algebraMap K _)) inferInstance)
  by_contra k
  obtain ⟨V, hV, k⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure R K).toSubring) k
  let f : R →+* V := (algebraMap R K).codRestrict V fun _ => hV isIntegral_algebraMap
  let g : Matrix ι ι V := fun a b => ⟨∑ g, M (a, 1) (b, g), hV (IsIntegral.of_pow (R := R) two_pos (by rw [h.sq]; exact isIntegral_algebraMap))⟩
  have hu (a) (ha : a ≠ n) : IsUnit (g a n) := (isUnit_pow_iff two_ne_zero).1 <| by
    rw [show g a n ^ 2 = f (s a n) from Subtype.ext (h.sq a n)]; exact (u a ha).map f
  suffices e : M z w ∈ (algebraMap V K).range by obtain ⟨v, e⟩ := e; exact k (e ▸ v.2)
  refine integral_of_pushes (g := g) Prod.fst_surjective (fun J => ⟨f (m J), (h.minor J).symm⟩) ?_ ?_ ?_ z w
  · rintro ⟨a, x⟩ ⟨_, y⟩ ⟨⟩
    exact ⟨(Equiv.refl _).prodCongr (.mulLeft (y * x⁻¹)), by simp, rfl, Matrix.ext fun _ _ => h.inv ..⟩
  · rintro ⟨a, x⟩ b
    change _ = ∑ g, M (a, 1) (b, g)
    rw [Finset.sum_filter, Fintype.sum_prod_type_right, ← Equiv.sum_comp (.mulLeft x)]
    exact Finset.sum_congr rfl fun y _ => by simpa using h.inv a b x 1 y
  · rintro X ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hn : n ∈ X
    · refine ⟨n, hn, b, hb, (IsUnit.map (IsLocalRing.residue V) ?_).ne_zero⟩
      rw [show g n b = -g b n from Subtype.ext (h.alt b n)]; exact (hu b fun e => hb (e ▸ hn)).neg
    · exact ⟨a, ha, n, hn, ((hu a fun e => hn (e ▸ ha)).map (IsLocalRing.residue V)).ne_zero⟩

theorem Sol.eventually [IsAlgClosed K] {α : Type} {l : Ultrafilter α} {m : Finset (ι × Γ) → K} {s} {M : α → Matrix _ _ K}
    (h : ∀ᶠ i in l, Sol m s (M i)) (u : ∀ a ≠ n, IsUnit (s a n)) (z w) : ∃ c, ∀ᶠ i in l, M i z w = c := by
  obtain ⟨F, _, f, hf⟩ : ∃ (F : Type) (_ : Field F) (f : (α → K) →+* F), ∀ a b, f a = f b ↔ ∀ᶠ i in l, a i = b i :=
    ⟨Filter.Germ l.toFilter K, inferInstance, Filter.Germ.coeRingHom _, fun _ _ => Filter.Germ.coe_eq⟩
  let _ := (f.comp (Pi.constRingHom α K)).toAlgebra
  let N : Matrix _ _ (α → K) := .of fun z w i => M i z w
  have : Sol (fun J => algebraMap K F (m J)) (fun a b => algebraMap K F (s a b)) (N.map f) := by
    refine ⟨fun _ _ _ _ _ => ?_, fun J => ?_, fun a b => ?_, fun a b => ?_⟩ <;>
      simp only [map_pminor, Matrix.map_apply, ← map_sum, ← map_neg, ← map_pow] <;> refine (hf _ _).2 (h.mono fun i h => ?_)
    · exact h.inv ..
    · exact (map_pminor (Pi.evalRingHom (fun _ => K) i) N J).symm.trans (h.minor J)
    · simpa [N] using h.alt a b
    · simpa [N] using h.sq a b
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one K _ (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible (this.integral u z w)))
  exact ⟨c, (hf _ _).1 e.symm⟩

theorem pminor_pair [CharZero K] {g : Matrix ι ι K} (h : ∀ a b, g b a = -g a b) (a b) : pminor g {a, b} = g a b ^ 2 := by
  have d (a) : g a a = 0 := CharZero.eq_neg_self_iff.1 (h a a)
  obtain rfl | k := eq_or_ne a b
  · rw [d, zero_pow two_ne_zero]
    exact Matrix.det_eq_zero_of_row_eq_zero ⟨a, by simp⟩ fun ⟨j, hj⟩ => by obtain rfl : j = a := (by simpa using hj); exact d _
  let e : Fin 2 ≃ ({a, b} : Finset ι) := .ofBijective ![⟨a, by simp⟩, ⟨b, by simp⟩] (by
    simp [Function.Bijective, Function.Injective, Function.Surjective, k, k.symm])
  rw [pminor, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  change g a a * g b b - g a b * g b a = _
  simp [d, h a b, pow_two]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem exists_closure [IsDomain R] [IsIntegrallyClosed R] [Algebra R K] [FaithfulSMul R K] [IsAlgClosed K] [IsAlgClosed K']
    [CharZero K] [CharZero K'] (f : R →+* K') : ∃ (C : Type) (_ : CommRing C) (c : R →+* C) (i : C →+* K) (r : C →+* K'),
    Function.Injective i ∧ (∀ a, i (c a) = algebraMap R K a) ∧ (∀ a, r (c a) = f a) ∧ (∀ x : K, IsIntegral R x → x ∈ i.range) ∧
    (∀ x a d, d ≠ 0 → c d * x = c a → x ∈ c.range) ∧ ∀ n ≠ 0, ∃ σ : rootsOfUnity n K' →* Cˣ, ∀ z, r (σ z) = z.1 := by
  obtain ⟨C, _, _, _, _, i, hi, hC⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra R C) (_ : Algebra.IsIntegral R C)
      (i : C →ₐ[R] K), Function.Injective i ∧ ∀ x : K, IsIntegral R x → ∃ y, i y = x :=
    ⟨integralClosure R K, inferInstance, inferInstance, inferInstance, inferInstance, Subalgebra.val _, Subtype.val_injective, fun x h => ⟨⟨x, h⟩, rfl⟩⟩
  have := RingHom.ker_isPrime f
  obtain ⟨P, _, hP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := C) (RingHom.ker f) fun a h => by
    obtain rfl : a = 0 := by simpa using congrArg i (RingHom.mem_ker.1 h)
    simp
  obtain ⟨r, hr⟩ : ∃ r : C →+* K', ∀ a, r (algebraMap R C a) = f a := by
    have : P.LiesOver (RingHom.ker f) := ⟨hP.symm⟩
    let _ := f.kerLift.toAlgebra
    have : FaithfulSMul (R ⧸ RingHom.ker f) K' := (faithfulSMul_iff_algebraMap_injective _ _).2 f.kerLift_injective
    have : Algebra.IsIntegral (R ⧸ RingHom.ker f) (C ⧸ P) := .tower_top R
    have : Module.IsTorsionFree (R ⧸ RingHom.ker f) (C ⧸ P) := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
    have : Module.IsTorsionFree (R ⧸ RingHom.ker f) K' := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
    have : Algebra.IsAlgebraic (R ⧸ RingHom.ker f) (C ⧸ P) := Algebra.IsIntegral.isAlgebraic
    let r : C ⧸ P →ₐ[R ⧸ RingHom.ker f] K' := IsAlgClosed.lift
    exact ⟨r.toRingHom.comp (Ideal.Quotient.mk P), fun a => r.commutes (Ideal.Quotient.mk _ a)⟩
  refine ⟨C, _, algebraMap R C, i, r, hi, i.commutes, hr, hC, fun x a d hd e => ?_, fun n hn => ?_⟩
  · let j : FractionRing R →ₐ[R] K := IsFractionRing.liftAlgHom (g := Algebra.ofId R K) (FaithfulSMul.algebraMap_injective R K)
    have k : j (algebraMap R _ a / algebraMap R _ d) = i x := by
      rw [map_div₀, j.commutes, j.commutes, ← i.commutes a, ← e]; simp [hd]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff j j.injective).1
      (k ▸ (Algebra.IsIntegral.isIntegral (R := R) x).map i))
    exact ⟨y, hi (by rw [← k, ← hy]; simp)⟩
  · have : NeZero n := ⟨hn⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
    obtain ⟨z, rfl⟩ := hC z (hz.isIntegral (NeZero.pos n)).tower_top
    replace hz := hz.of_map_of_injective hi
    have hz' : IsPrimitiveRoot (r z) n := Polynomial.isRoot_cyclotomic_iff.1 (by
      simpa using (hz.isRoot_cyclotomic (NeZero.pos n)).map (f := r))
    have s : Function.Surjective (restrictRootsOfUnity r n) := fun y => by
      obtain ⟨k, -, e⟩ := hz'.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).1 y.2)
      exact ⟨hz.toRootsOfUnity ^ k, by ext; simpa using e⟩
    let E := MulEquiv.ofBijective _ (s.bijective_of_nat_card_le (by rw [hz.card_rootsOfUnity, hz'.card_rootsOfUnity]))
    exact ⟨(Subgroup.subtype _).comp E.symm.toMonoidHom, fun y => congrArg (·.1.1) (E.apply_symm_apply y)⟩
end ArtinSoluble.G.Can.MinorSpecialisation
