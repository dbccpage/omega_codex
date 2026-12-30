import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.UniversalProperty
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.AbsolutelyIrreducible
namespace ArtinSoluble.L.Fix.FixedPrimeCongruence
open Polynomial IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {T W A : Type} [CommRing T] [CommRing W] [CommRing A]

theorem sub_one_mem {P : Ideal A} [pr : P.IsPrime] (h : (p : A) ∈ P) {x : A} {n : ℕ} (hx : x ^ p ^ n - 1 ∈ P) : x - 1 ∈ P := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.1 (x - 1) 1 n
  refine pr.mem_of_pow_mem (p ^ n) ?_
  convert sub_mem hx (P.mul_mem_right ((x - 1) * r) h) using 1
  rw [sub_add_cancel] at e; rw [e]; ring

theorem exists_ring [CA.IsCNL W] [PComplete p W] (reg : (p : W) ∈ nonZeroDivisors W) {n : ℕ} [Nontrivial A] (y : W →+* A)
    (h0 : (p : A) ^ n = 0) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : CA.IsCNL Λ) (_ : PComplete p Λ) (j : W →+* Λ) (_ : IsLocalHom j)
      (η : Multiplicative (ZMod (p ^ n)) →* Λˣ) (x : Λ) (e : Λ →+* A), (p : Λ) ∈ nonZeroDivisors Λ ∧ x ∈ nonZeroDivisors Λ ∧
      (∀ k : ℕ, (η (.ofAdd k) : Λ) = (1 + x) ^ k) ∧ e x = 0 ∧ e.comp j = y := by
  have n0 : n ≠ 0 := by rintro rfl; simp at h0
  have pm := PComplete.mem_maximalIdeal p W
  obtain ⟨F, hF⟩ : ∃ F : W[X], F = ∑ i ∈ Finset.range (p ^ n), X ^ i := ⟨_, rfl⟩
  have mon : F.Monic := hF ▸ monic_geom_sum_X (NeZero.ne _)
  have F1 : F.eval 1 = p ^ n := by simp [hF]
  have := mon.finite_adjoinRoot
  have := mon.free_adjoinRoot
  let e : AdjoinRoot F →+* A := AdjoinRoot.lift y 1 (by simp [F1, h0])
  have := e.domain_nontrivial
  have hu : AdjoinRoot.root F ^ p ^ n = 1 := by
    have := congrArg (AdjoinRoot.mk F) (geom_sum_mul (X : W[X]) (p ^ n)).symm
    rw [← hF] at this; simpa [sub_eq_zero] using this
  have dv (q : W[X]) : AdjoinRoot.root F - 1 ∣ AdjoinRoot.mk F q - algebraMap W _ (q.eval 1) := by
    simpa using _root_.map_dvd (AdjoinRoot.mk F) (X_sub_C_dvd_sub_C_eval (p := q) (a := 1))
  have key (M : Ideal (AdjoinRoot F)) [M.IsMaximal] (q) : AdjoinRoot.mk F q ∈ M ↔ q.eval 1 ∈ maximalIdeal W := by
    have c := eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := W) M)
    have := M.mem_of_dvd (dv q) (sub_one_mem (p := p) (n := n) (by simpa using c.ge pm) (by simp [hu]))
    rw [← c, Ideal.mem_comap, ← M.add_mem_iff_right (b := algebraMap W _ _) this, sub_add_cancel]
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (AdjoinRoot F)
  have : IsLocalRing (AdjoinRoot F) := .of_unique_max_ideal ⟨M, hM, fun N _ => Ideal.ext <|
    AdjoinRoot.mk_surjective.forall.2 fun q => by rw [key, key]⟩
  have := CA.isCNL_of_finite_of_isLocalRing (algebraMap W (AdjoinRoot F)) (RingHom.finite_algebraMap.2 ‹_›)
  have loc (a) (h : a ∈ maximalIdeal W) : algebraMap W _ a ∈ maximalIdeal (AdjoinRoot F) := (key _ (C a)).2 (by rwa [eval_C])
  have reg : (p : AdjoinRoot F) ∈ nonZeroDivisors _ := mem_nonZeroDivisors_iff_left.2 fun y hy =>
    (Module.Flat.isSMulRegular_of_nonZeroDivisors reg).right_eq_zero_of_smul (by rwa [Algebra.smul_def, map_natCast])
  refine ⟨AdjoinRoot F, _, this, .of_mem (maximalIdeal _) (by simpa only [map_natCast] using loc _ pm), algebraMap _ _,
    ⟨fun a => not_imp_not.1 (loc a)⟩, (AddChar.zmodChar _ hu).toMonoidHom.toHomUnits, AdjoinRoot.root F - 1, e, reg, ?_,
    fun k => by simp [AddChar.zmodChar_apply'], by simp [e], by simp [e]⟩
  obtain ⟨c, h⟩ : AdjoinRoot.root F - 1 ∣ p ^ n := by simpa [F1] using dv F
  exact (mul_mem_nonZeroDivisors.1 (h ▸ pow_mem reg n)).1

variable (W) in
open TensorProduct in
theorem exists_over [Algebra T W] [Module.FaithfullyFlat T W] [IsLocalRing A] (y : T →+* A) :
    ∃ (𝒪 : Type) (_ : CommRing 𝒪) (_ : IsLocalRing 𝒪) (i : A →+* 𝒪) (_ : IsLocalHom i) (j : W →+* 𝒪),
      Function.Injective i ∧ j.comp (algebraMap T W) = i.comp y := by
  let _ := y.toAlgebra
  obtain ⟨N, _, ⟨e⟩⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := A ⊗[T] W) (maximalIdeal A)
  have loc : IsLocalHom (algebraMap A (Localization.AtPrime N)) := ⟨fun a h => of_not_not fun k =>
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime N) N (algebraMap A _ a)).1 h (e.le k)⟩
  have : Module.FaithfullyFlat A (Localization.AtPrime N) := .of_flat_of_isLocalHom
  exact ⟨Localization.AtPrime N, inferInstance, inferInstance, _, loc, (algebraMap (A ⊗[T] W) _).comp Algebra.TensorProduct.includeRight.toRingHom,
    FaithfulSMul.algebraMap_injective _ _, RingHom.ext fun a =>
      congrArg (algebraMap (A ⊗[T] W) (Localization.AtPrime N)) (Algebra.TensorProduct.includeRight.commutes a)⟩

theorem separable_iff [IsLocalRing A] {𝔓 : Ideal T} [𝔓.IsPrime] {y : T →+* A} (hy : ∀ a, IsUnit (y a) ↔ a ∉ 𝔓) {P : T[X]} :
    ((P.map y).map (residue A)).Separable ↔ (P.map (algebraMap T 𝔓.ResidueField)).Separable := by
  rw [← separable_map (Ideal.ResidueField.lift 𝔓 ((residue A).comp y) (fun a h => by simp [hy, h])
    fun a h => ((hy a).2 h).map (residue A)), map_map, map_map]
  congr!; ext; exact (Ideal.ResidueField.lift_algebraMap 𝔓 ((residue A).comp y) _ (fun a h => ((hy a).2 h).map (residue A)) _).symm

theorem separable_prod {ι : Type} [Fintype ι] {β : ι → A} (u : ∀ i, IsUnit (β i)) (d : ∀ i j, i ≠ j → IsUnit (β i - β j)) :
    (∏ i, (1 - C (β i) * X)).Separable := by
  refine Polynomial.separable_prod (fun i j h => ?_) fun i => ?_
  · obtain ⟨c, e⟩ := ((d i j h).map C).exists_left_inv
    exact ⟨-c * C (β j), c * C (β i), by rw [C_sub] at e; linear_combination e⟩
  · obtain ⟨c, e⟩ := ((u i).map C).exists_left_inv
    exact ⟨0, -c, by simpa⟩

theorem irreducibleAt {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] [IsLocalRing A] {𝔓 : Ideal T} {y : T →+* A}
    (hy : ∀ a, IsUnit (y a) ↔ a ∉ 𝔓) {ρ : Det G ι T} {r} (h : Det.of r = ρ.map y) (s : Submodule.span A (Set.range r) = ⊤) :
    ρ.IrreducibleAt ⊤ 𝔓 := by
  have spans (U : Submodule (ResidueField A) (Matrix ι ι (ResidueField A))) (h : ∀ g, (r g).map (residue A) ∈ U) : U = ⊤ :=
    eq_top_iff.2 fun M _ => by
      obtain ⟨M, rfl⟩ := residue_surjective.comp_left.comp_left M
      exact (Submodule.span_le (p := (U.restrictScalars A).comap (Algebra.linearMap A _).mapMatrix)).2
        (Set.range_subset_iff.2 h) (s.ge (Submodule.mem_top (x := Matrix.of M)))
  rw [show 𝔓 = RingHom.ker ((residue A).comp y) by ext; simp [hy]]
  exact Det.irreducibleAt_of_span (r := (residue A).mapMatrix.toMonoidHom.comp r) (by rw [← Det.map_map, ← h, Det.map_of])
    (spans _ fun g => Submodule.subset_span ⟨g, trivial, rfl⟩)

theorem dvd_sub [IsLocalRing A] {ι : Type} [Fintype ι] {α β : ι → A} {l : ι} (u : IsUnit (β l)) (d : ∀ i ≠ l, IsUnit (α i - α l))
    (cg : ¬ IsUnit (α l - β l)) {c : A}
    (h : ∀ (𝒪 : Type) [CommRing 𝒪] [IsLocalRing 𝒪] (y : A →+* 𝒪) [IsLocalHom y] (t), y c = 0 →
      (∏ i, (1 - C (β i) * X)).eval₂ y t = 0 → (∏ i, (1 - C (α i) * X)).eval₂ y t = 0) : c ∣ α l - β l := by
  classical
  by_cases hc : IsUnit c
  · exact hc.dvd
  have : Nontrivial (A ⧸ Ideal.span {c}) := Ideal.Quotient.nontrivial_iff.2 (by simpa)
  have s := Ideal.Quotient.mk_surjective (I := .span {c})
  have := IsLocalRing.of_surjective' _ s
  have := IsLocalHom.of_surjective _ s
  obtain ⟨t, e⟩ := u.exists_right_inv
  have := h _ (Ideal.Quotient.mk (.span {c})) (Ideal.Quotient.mk _ t) (by simp)
    (by rw [eval₂_hom, eval_prod, Finset.prod_eq_zero (Finset.mem_univ l) (by simp [e]), map_zero])
  have k (i) : (1 - C (α i) * X).eval t = (α i - β l) * -t := by simp; linear_combination -e
  have ut := (IsUnit.of_mul_eq_one_right _ e).neg
  rw [eval₂_hom, Ideal.Quotient.eq_zero_iff_dvd, eval_prod, Fintype.prod_eq_mul_prod_compl l, IsUnit.dvd_mul_right] at this
  · rwa [k, ut.dvd_mul_right] at this
  refine IsUnit.prod_iff.2 fun i hi => k i ▸ .mul (of_not_not fun n => ?_) ut
  exact (maximalIdeal A).sub_mem n cg (by simpa using d i (by simpa using hi))

end ArtinSoluble.L.Fix.FixedPrimeCongruence
