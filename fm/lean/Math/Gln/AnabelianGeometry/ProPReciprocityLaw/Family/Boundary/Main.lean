import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Boundary.Halving
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Boundary.Twist
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Boundary.Valuation
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Relations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Boundary
open MvPolynomial IsLocalRing

variable {g p : ℕ} {K : Type} [Field K] {O : ValuationSubring K} {θ : Level g 16 → O}
  {c χ : Fin g → ZMod 2}

theorem exists_isLift [IsAlgClosed K] (h2 : IsUnit (2 : O)) (hθ : IsNull θ) :
    ∃ u, IsNull u ∧ IsLift θ u := by
  obtain ⟨u, hu, h⟩ := nullsLift g 16 K _ (by norm_num) (by norm_num)
    (h2.map (algebraMap O K)).ne_zero (hθ.map (algebraMap O K))
  choose v hv using fun s => IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_of_productSum
    (θ := algebraMap O K ∘ θ) (by norm_num) h2 (fun _ => isIntegral_algebraMap) h s)
  obtain rfl : algebraMap O K ∘ v = u := _root_.funext hv
  exact ⟨v, hu.of_map Subtype.val_injective, IsLift.of_map h Subtype.val_injective⟩

section
variable [Fact p.Prime] [Algebra (ZMod p) (ResidueField O)]

theorem isUnit_two (hp : p ≠ 2) (A : Type) [CommRing A] [Algebra (ZMod p) A] : IsUnit (2 : A) := by
  simpa only [map_ofNat] using
    (Ring.two_ne_zero (R := ZMod p) (by rwa [ZMod.ringChar_zmod_n])).isUnit.map (algebraMap _ A)

variable (p) in
def IsGeneric (θ : Level g 16 → O) : Prop :=
  IsNull θ ∧ ∃ I : Fin (siegelDim g + 1) → Level g 16,
    AlgebraicIndependent (ZMod p) ((residue O ∘ θ) ∘ I)

theorem IsGeneric.exists_residue_ne_zero (h : IsGeneric p θ) : ∃ a, (residue O ∘ θ) a ≠ 0 :=
  let ⟨I, hI⟩ := h.2
  ⟨I 0, hI.ne_zero 0⟩

theorem IsGeneric.of_isIntegral (h : IsGeneric p θ) {v : Level g 16 → O} (hv : IsNull v)
    (H : ∀ S : Subalgebra (ZMod p) (ResidueField O), (∀ a, IsIntegral S ((residue O ∘ v) a)) →
      ∀ a, IsIntegral S ((residue O ∘ θ) a)) : IsGeneric p v :=
  let ⟨I, hI⟩ := h.2
  ⟨hv, exists_algebraicIndependent hI fun i => H _ (fun a => isIntegral_algebraMap
    (R := Algebra.adjoin (ZMod p) (Set.range (residue O ∘ v)))
    (x := ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩)) (I i)⟩

theorem finite_valuation_coordinates (hN : NullDimension) (hp : (p : O) ≠ 0) (g : ℕ) :
    ∃ V : Set O.ValueGroup, V.Finite ∧
      ∀ θ : Level g 16 → O, IsGeneric p θ → ∀ a, O.valuation (θ a) ∈ V := by
  have (a : Level g 16) (I : Fin (siegelDim g + 1) → Level g 16) :
      ∃ V : Set O.ValueGroup, V.Finite ∧ ∀ θ : Level g 16 → O, IsNull θ →
        AlgebraicIndependent (ZMod p) ((residue O ∘ θ) ∘ I) → O.valuation (θ a) ∈ V := by
    obtain ⟨f, hf0, hf⟩ := hN g ℂ (Fin.cons a I)
    obtain ⟨P, hP, hP0⟩ := exists_primitive_relation (n := 16) (by norm_num) (Fin.cons a I) hf0
      (fun Ω c hΩ => hf _ ((isNull_thetaSeries hΩ).smul c)) ℤ
    obtain ⟨V, hV, h⟩ := finite_valuation_roots hp (P := finSuccEquiv ℤ _ P)
      (EmbeddingLike.map_ne_zero_iff.2 (ne_zero_of_map hP0))
    refine ⟨V, hV, fun θ hθ hI => h (θ ∘ I) _ hI (.trans ?_ (isNull_iff.1 hθ _ hP))⟩
    refine RingHom.congr_fun (g := ((aeval θ).comp (rename (Fin.cons a I))).toRingHom)
      (f := (Polynomial.eval₂RingHom (aeval (θ ∘ I)).toRingHom (θ a)).comp
        (finSuccEquiv ℤ _).toRingHom) (ringHom_ext' (Subsingleton.elim _ _) fun i => ?_) P
    cases i using Fin.cases <;> simp [finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  choose V hV h using this
  exact ⟨⋃ a, ⋃ I, V a I, Set.finite_iUnion fun a => Set.finite_iUnion (hV a),
    fun θ ⟨hθ, I, hI⟩ a => Set.mem_iUnion₂.2 ⟨a, I, h a I θ hθ hI⟩⟩

variable (p O c) in
def vanishingCoordinates : Set O :=
  {x | ∃ θ : Level g 16 → O, IsGeneric p θ ∧ (∀ a, parity a = c → residue O (θ a) = 0) ∧
    ∃ a, parity a = c ∧ θ a = x}

variable [IsAlgClosed K]

theorem IsGeneric.classPart_zero_mem (h : IsGeneric p θ) (hp : p ≠ 2)
    (h0 : ∀ a, residue O (classPart θ c 0 a) = 0) (a) : classPart θ c 0 a ∈
      Ideal.span (vanishingCoordinates p O c) * Ideal.span (vanishingCoordinates p O c) := by
  have h2 := (isUnit_two hp (ResidueField O)).ne_zero
  obtain ⟨u, hu, hlift⟩ := exists_isLift ((residue_ne_zero_iff_isUnit 2).1 h2) h.1
  have hres := hlift.map (residue O)
  have hgen : IsGeneric p (half u) := h.of_isIntegral (isNull_half hu) fun S hS =>
    hres.isIntegral (isUnit_two hp S) (map_half (residue O) u ▸ hS)
  have hmem (s) : classPart u c 0 s ∈ Ideal.span (vanishingCoordinates p O c) := by
    rw [classPart_zero_eq_half]
    split_ifs with hs
    · refine Ideal.subset_span ⟨_, hgen, reduce_surjective.forall.2 fun t ht => ?_, _, hs, rfl⟩
      have := hres.classPart_eq_zero (c := c) (χ := 0) h2 (by simpa only [classPart_map]) t
      rwa [classPart_map, classPart_zero_eq_half, ite_eq_left ht] at this
    · exact zero_mem _
  obtain ⟨b, hb⟩ := hres.exists_classPart_zero h2 h.exists_residue_ne_zero.choose_spec
  rw [classPart_map, residue_ne_zero_iff_isUnit] at hb
  rw [← Ideal.mul_unit_mem_iff_mem _ hb, ← Submodule.mem_toAddSubgroup]
  refine hlift.mul_mem _ (fun s t => ?_) a b
  rw [add_zero, add_zero]
  exact Ideal.mul_mem_mul (hmem s) (hmem t)

theorem IsGeneric.classPart_mem (h : IsGeneric p θ) (hp : p ≠ 2) (hc : c ≠ 0)
    (h0 : ∀ a, residue O (classPart θ c χ a) = 0) (a) : classPart θ c χ a ∈
      Ideal.span (vanishingCoordinates p O c) * Ideal.span (vanishingCoordinates p O c) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 16) (by norm_num)
  obtain ⟨ζ, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (x := ζ)).1
    (.of_pow (n := 16) (by norm_num) (hζ ▸ isIntegral_one.neg))
  obtain ⟨ε, hε, hnull, hpart⟩ := exists_twist hc χ 0 (ζ := ζ) (Subtype.ext hζ) h.1
  have hgen : IsGeneric p (ε * θ) := h.of_isIntegral hnull fun S hS a =>
    .of_pow (n := 32) (by norm_num) <| by
      simpa only [Function.comp_apply, ← map_pow, Pi.mul_apply, mul_pow, hε, one_mul] using
        (hS a).pow 32
  rw [← Ideal.unit_mul_mem_iff_mem _ (IsUnit.of_pow_eq_one (hε a) (by norm_num)), ← hpart]
  exact hgen.classPart_zero_mem hp (fun a => by rw [hpart, map_mul, h0, mul_zero]) a

theorem IsGeneric.isNondegenerate (h : IsGeneric p θ) (hN : NullDimension) (hp : p ≠ 2)
    (hp0 : (p : O) ≠ 0) (H : ∀ c ≠ 0, ∀ χ, ∃ a, classPart θ c χ a ≠ 0) :
    IsNondegenerate (residue O ∘ θ) := by
  have h2 := (isUnit_two hp (ResidueField O)).ne_zero
  have hunit : IsUnit (2 : O) := (residue_ne_zero_iff_isUnit 2).1 h2
  obtain ⟨u, -, hlift⟩ := exists_isLift hunit h.1
  refine (hlift.map _).isNondegenerate h2 h.exists_residue_ne_zero.choose_spec fun c hc χ => ?_
  obtain ⟨V, hfin, hV⟩ := finite_valuation_coordinates hN hp0 g
  have hbot : Ideal.span (vanishingCoordinates p O c) = ⊥ := by
    refine span_eq_bot_of_finite (hfin.subset (Set.image_subset_iff.2 ?_)) ?_ ?_ <;>
      rintro _ ⟨v, hv, h0, a, ha, rfl⟩
    · exact hV v hv a
    · exact h0 a ha
    rw [← Ideal.unit_mul_mem_iff_mem _ (hunit.pow g), ← sum_classPart, ha]
    refine Ideal.sum_mem _ fun ψ _ => hv.classPart_mem hp hc (fun b => ?_) a
    rw [← classPart_map, classPart_apply, ite_eq_right_iff]
    exact fun hb => Finset.sum_eq_zero fun η _ =>
      mul_eq_zero_of_right _ (h0 _ ((parity_add_shift η (by norm_num) b).trans hb))
  obtain ⟨a, ha⟩ := H c hc χ
  by_contra! h0
  simp only [classPart_map] at h0
  exact ha (by simpa [hbot] using h.classPart_mem hp hc h0 a)

end

theorem exists_classPart_notMem_prime (hN : NullDimension) [Fact p.Prime] (hp : p ≠ 2)
    {P : Ideal (MvPolynomial (Level g 16) ℤ)} [P.IsPrime] (hle : nullIdeal g 16 ≤ P) (hpP : ↑p ∈ P)
    {I : Fin (siegelDim g + 1) → Level g 16}
    (hI : ∀ f, rename I f ∈ P → map (Int.castRingHom (ZMod p)) f = 0) (c χ : Fin g → ZMod 2) :
    ∃ a, classPart X c χ a ∉ P := by
  have := isPrime_nullIdeal g
  obtain ⟨K, _, _, O, φ, hker, hres⟩ := exists_valuationSubring hle
  have : CharP (ResidueField O) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa only [map_natCast] using (hres _).2 hpP)
  let := ZMod.algebra (ResidueField O) p
  have hφ (f) : φ f = aeval (φ ∘ X) f := by rw [← map_aeval_int, aeval_X_left_apply]
  have hgen : IsGeneric p (φ ∘ X) := by
    refine ⟨isNull_iff.2 fun f hf => hφ f ▸ (hker f).2 hf, I, algebraicIndependent_iff.2 ?_⟩
    intro f hf
    obtain ⟨f, rfl⟩ := map_surjective (Int.castRingHom (ZMod p)) (ZMod.ringHom_surjective _) f
    apply hI
    rw [← hres, hφ, map_aeval_int, ← hf, aeval_map_int]
    exact aeval_rename _ _ _
  have := isNondegenerate_iff.1 (hgen.isNondegenerate hN hp
    (by rw [← map_natCast φ, Ne, hker]; exact natCast_notMem_nullIdeal (NeZero.ne p))
    fun c hc χ => by simpa only [classPart_map, Ne, hker] using exists_classPart_notMem hc χ) c χ
  simpa only [classPart_map, Ne, hres] using this

theorem exists_relation (hN : NullDimension) [Fact p.Prime] (hp : p ≠ 2)
    (I : Fin (siegelDim g + 1) → Level g 16) (c χ : Fin g → ZMod 2) :
    ∃ f, map (Int.castRingHom (ZMod p)) f ≠ 0 ∧
      rename I f ∈ nullIdeal g 16 ⊔ Ideal.span (insert ↑p (Set.range (classPart X c χ))) := by
  by_contra! H
  obtain ⟨P, hP, hle, hdisj⟩ := Ideal.exists_le_prime_disjoint
    (nullIdeal g 16 ⊔ Ideal.span (insert ↑p (Set.range (classPart X c χ))))
    (((nonZeroDivisors _).comap (map (Int.castRingHom (ZMod p)))).map (rename (R := ℤ) I))
    (Set.disjoint_right.2 fun _ ⟨f, hf, h⟩ => h ▸ H f (nonZeroDivisors.ne_zero hf))
  rw [sup_le_iff, Ideal.span_le, Set.insert_subset_iff] at hle
  obtain ⟨a, ha⟩ := exists_classPart_notMem_prime hN hp hle.1 hle.2.1 (I := I) (fun f hf =>
    by_contra fun h => Set.disjoint_left.1 hdisj hf ⟨f, mem_nonZeroDivisors_of_ne_zero h, rfl⟩) c χ
  exact ha (hle.2.2 ⟨a, rfl⟩)

theorem _root_.MainClauses.AnabelianReciprocity.ProP.Family.boundaryDimension (hN : NullDimension) : BoundaryDimension := by
  intro g p k _ _ hprime hp I
  have := Fact.mk hprime
  let := ZMod.algebra k p
  choose f hf0 hf using exists_relation hN hp I
  refine ⟨map (algebraMap (ZMod p) k) (∏ c, ∏ χ, map (Int.castRingHom _) (f c χ)), ?_, ?_⟩
  · rw [map_ne_zero_iff _ (map_injective _ (algebraMap (ZMod p) k).injective)]
    exact Finset.prod_ne_zero_iff.2 fun c _ => Finset.prod_ne_zero_iff.2 fun χ _ => hf0 c χ
  rintro θ ⟨hθ, hdeg⟩
  simp only [isNondegenerate_iff, not_forall, not_exists, not_not] at hdeg
  obtain ⟨c, χ, h0⟩ := hdeg
  rw [eval_map, ← aeval_def]
  simp only [map_prod, aeval_map_int]
  refine Finset.prod_eq_zero (Finset.mem_univ c) (Finset.prod_eq_zero (Finset.mem_univ χ) ?_)
  rw [← aeval_rename]
  refine sup_le (c := RingHom.ker (aeval (R := ℤ) θ).toRingHom) (isNull_iff.1 hθ)
    (Ideal.span_le.2 ?_) (hf c χ)
  rintro _ (rfl | ⟨a, rfl⟩)
  · simp
  · rw [SetLike.mem_coe, RingHom.mem_ker, ← classPart_map]
    simpa [Function.comp_def] using h0 a

end MainClauses.AnabelianReciprocity.ProP.Family.Boundary
