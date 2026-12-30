import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Polynomial Classical
open scoped IntermediateField nonZeroDivisors

theorem exists_extension_of_isIntegral_of_injective {A B k : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Field k] [IsAlgClosed k] (g : A →+* B) (hg : g.IsIntegral)
    (hi : Function.Injective g) (φ : A →+* k) (h : Function.Injective φ) : ∃ ψ : B →+* k, ∀ a, ψ (g a) = φ a := by
  let := g.toAlgebra
  let := φ.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hg⟩
  have : FaithfulSMul A k := (faithfulSMul_iff_algebraMap_injective _ _).2 h
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  let l : B →ₐ[A] k := IsAlgClosed.lift
  exact ⟨l.toRingHom, l.commutes⟩

theorem exists_extension_of_isIntegral_of_ker_le {A B k : Type} [CommRing A] [CommRing B] [Field k] [IsAlgClosed k] (g : A →+* B) (hg : g.IsIntegral)
    (φ : A →+* k) (h : RingHom.ker g ≤ RingHom.ker φ) : ∃ ψ : B →+* k, ∀ a, ψ (g a) = φ a := by
  let := g.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hg⟩
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal B) h
  let φ' : A ⧸ Q.comap (algebraMap A B) →+* k := Ideal.Quotient.lift _ φ (fun a ha => by rwa [hc] at ha)
  have hi : Function.Injective φ' := RingHom.lift_injective_of_ker_le_ideal _ _ hc.ge
  obtain ⟨l, hl⟩ := exists_extension_of_isIntegral_of_injective (algebraMap (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q)) (algebraMap_isIntegral_iff.2 inferInstance)
    Ideal.algebraMap_quotient_injective φ' hi
  exact ⟨l.comp (Ideal.Quotient.mk Q), fun a => hl (Ideal.Quotient.mk _ a)⟩

variable {R B : Type} [CommRing R] [IsDomain R] [CharZero R] [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Algebra.IsIntegral R B]

theorem exists_primitive_element_up_to_denominator₂ {I : Type} [Fintype I] (w : I → B) : ∃ (γ : B) (δ : R) (c : I → R[X]), δ ≠ 0 ∧ ∀ s, δ • w s = aeval γ (c s) := by
  let K := FractionRing R
  let L := FractionRing B
  let : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  let F := IntermediateField.adjoin K (Set.range fun s => algebraMap B L (w s))
  have hint : ∀ b : B, IsIntegral K (algebraMap B L b) := fun b => ((Algebra.IsIntegral.isIntegral (R := R) b).algebraMap).tower_top
  have : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨s, rfl⟩; exact hint _)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K F
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective B (α : L)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨γ, d, hd, hγ⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul R a hb0
  have hbL : algebraMap B L b ≠ 0 := by simpa using hb0
  have hdK : algebraMap R K d ≠ 0 := by simpa using hd
  have hα' : (α : L) = (algebraMap R K d)⁻¹ • algebraMap B L γ := by
    rw [eq_inv_smul_iff₀ hdK, ← hab, algebraMap_smul, ← smul_div_assoc, div_eq_iff hbL, ← map_mul, mul_comm, ← hγ,
      Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  have h1 : ∀ s, ∃ (δ : R) (c : R[X]), δ ≠ 0 ∧ δ • w s = aeval γ c := by
    intro s
    have hm : (⟨algebraMap B L (w s), IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩⟩ : F) ∈ (K⟮α⟯).toSubalgebra := by
      rw [hα]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at hm
    obtain ⟨p, hp⟩ := hm
    have hp' : aeval (α : L) p = algebraMap B L (w s) := by
      have := congrArg F.val hp
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algHom_apply] at this
      exact this
    let q := p.comp (C (algebraMap R K d)⁻¹ * X)
    have hq : aeval (algebraMap B L γ) q = algebraMap B L (w s) := by
      rw [← hp', hα', aeval_comp]; simp [Algebra.smul_def]
    obtain ⟨e, he, hn⟩ := IsLocalization.integerNormalization_spec R⁰ q
    refine ⟨e, IsLocalization.integerNormalization R⁰ q, nonZeroDivisors.ne_zero he, IsFractionRing.injective B L ?_⟩
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap K, hn, ← algebraMap_smul K e q, map_smul (aeval _), hq, algebraMap_smul,
      Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  choose δ c h0 hc using h1
  refine ⟨γ, ∏ s, δ s, fun s => (∏ u ∈ Finset.univ.erase s, δ u) • c s, Finset.prod_ne_zero_iff.2 fun s _ => h0 s, fun s => ?_⟩
  rw [map_smul, ← hc, smul_smul, Finset.prod_erase_mul _ _ (Finset.mem_univ s)]

omit [IsDomain B] in
theorem exists_ne_zero_separable_map_of_irreducible [IsIntegrallyClosed R] {f : R[X]} (hm : f.Monic) (hf : Irreducible f) : ∃ δ : R, δ ≠ 0 ∧
    ∀ {k : Type} [Field k] (φ : R →+* k), φ δ ≠ 0 → (f.map φ).Separable := by
  let K := FractionRing R
  obtain ⟨A, A', h⟩ : (f.map (algebraMap R K)).Separable := (hm.irreducible_iff_irreducible_map_fraction_map.1 hf).separable
  obtain ⟨e, he, hn⟩ := IsLocalization.integerNormalization_spec R⁰ A
  obtain ⟨e', he', hn'⟩ := IsLocalization.integerNormalization_spec R⁰ A'
  generalize IsLocalization.integerNormalization R⁰ A = a at hn
  generalize IsLocalization.integerNormalization R⁰ A' = a' at hn'
  have key : C e' * a * f + C e * a' * derivative f = C (e * e') := by
    apply map_injective (algebraMap R K) (IsFractionRing.injective R K)
    rw [← algebraMap_smul K, smul_eq_C_mul] at hn hn'
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hn, hn', map_mul, ← derivative_map]
    linear_combination (C (algebraMap R K e) * C (algebraMap R K e')) * h
  refine ⟨e * e', mul_ne_zero (nonZeroDivisors.ne_zero he) (nonZeroDivisors.ne_zero he'), fun φ hφ => ?_⟩
  refine ⟨C (φ (e * e'))⁻¹ * (C e' * a).map φ, C (φ (e * e'))⁻¹ * (C e * a').map φ, ?_⟩
  rw [derivative_map, mul_assoc, mul_assoc, ← mul_add, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, key, map_C, ← C_mul,
    inv_mul_cancel₀ hφ, C_1]

theorem span_points_above_general_point [IsIntegrallyClosed R] {I n : Type} [Fintype I] [Fintype n] (w : I → n → B) : ∃ (D : R) (r : ℕ) (v : I × Fin r → n → R), D ≠ 0 ∧
    ∀ {k : Type} [Field k] [IsAlgClosed k] (φ : R →+* k), φ D ≠ 0 →
      ⨆ ψ ∈ {ψ : B →+* k | ∀ a, ψ (algebraMap R B a) = φ a}, Submodule.span k (Set.range fun b j => ψ (w b j)) =
        Submodule.span k (Set.range fun b j => φ (v b j)) := by
  obtain ⟨γ, δ, c0, hδ, hc0⟩ := exists_primitive_element_up_to_denominator₂ (R := R) (fun s : I × n => w s.1 s.2)
  have hi : IsIntegral R γ := Algebra.IsIntegral.isIntegral γ
  have hm := minpoly.monic hi
  obtain ⟨δ', hδ', hs⟩ := exists_ne_zero_separable_map_of_irreducible hm (minpoly.irreducible hi)
  set f := minpoly R γ with hf
  let c : I → n → R[X] := fun b j => c0 (b, j) %ₘ f
  have hc : ∀ b j, δ • w b j = aeval γ (c b j) := fun b j => by
    rw [hc0 (b, j)]; exact (aeval_modByMonic_eq_self_of_root (minpoly.aeval R γ)).symm
  have hd : ∀ b j, (c b j).degree < f.natDegree := fun b j => by
    rw [← degree_eq_natDegree hm.ne_zero]; exact degree_modByMonic_lt _ hm
  refine ⟨δ * δ', f.natDegree, fun s j => (c s.1 j).coeff s.2, mul_ne_zero hδ hδ', fun {k} _ _ φ hφ => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hφ
  have ev : ∀ ψ : B →+* k, (∀ a, ψ (algebraMap R B a) = φ a) → ∀ b j, φ δ * ψ (w b j) = ((c b j).map φ).eval (ψ γ) := by
    intro ψ hψ b j
    have : ψ.comp (algebraMap R B) = φ := RingHom.ext hψ
    rw [← hψ, ← map_mul, ← Algebra.smul_def, hc, aeval_def, hom_eval₂, this, eval_map]
  have hd' : ∀ b j, ((c b j).map φ).degree < f.natDegree := fun b j => degree_map_le.trans_lt (hd b j)
  apply le_antisymm
  · refine iSup₂_le fun ψ hψ => Submodule.span_le.2 ?_
    rintro _ ⟨b, rfl⟩
    have : (fun j => ψ (w b j)) = ∑ l : Fin f.natDegree, ((φ δ)⁻¹ * ψ γ ^ (l : ℕ)) • fun j => φ ((c b j).coeff l) := by
      funext j
      have h1 := ev ψ hψ b j
      rw [eval_eq_sum_degreeLTEquiv (mem_degreeLT.2 (hd' b j))] at h1
      rw [← eq_inv_mul_iff_mul_eq₀ hφ.1] at h1
      rw [h1, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [degreeLTEquiv]; ring
    simp only [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, l), rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, l⟩, rfl⟩
    let S := (f.map φ).roots.toFinset
    have hS : S.card = f.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots (hs φ hφ.2)), ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hm.natDegree_map]
    have : (fun j => φ ((c b j).coeff l)) = ∑ z ∈ S, (Lagrange.basis S id z).coeff l • fun j => ((c b j).map φ).eval z := by
      funext j
      have h1 := Lagrange.eq_interpolate (s := S) (v := id) (f := (c b j).map φ) (Set.injOn_id _) (by rw [hS]; exact hd' b j)
      rw [← coeff_map, h1, Lagrange.interpolate_apply, finsetSum_coeff, Finset.sum_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp [mul_comm]
    simp only [this]
    refine Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ ?_
    have hz' : f.eval₂ φ z = 0 := by
      rw [← eval_map]; exact isRoot_of_mem_roots (Multiset.mem_toFinset.1 hz)
    obtain ⟨ψ, hψ⟩ := exists_extension_of_isIntegral_of_ker_le (aeval (R := R) γ).toRingHom (by
        apply RingHom.IsIntegral.tower_top C
        have : (aeval (R := R) γ).toRingHom.comp C = algebraMap R B := by ext; simp
        rw [this]; exact algebraMap_isIntegral_iff.2 inferInstance) (eval₂RingHom φ z) (by
        intro p hp
        obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hi (show aeval γ p = 0 from hp)
        simp [RingHom.mem_ker, eval₂_mul, ← hf, hz'])
    have h1 : ∀ a, ψ (algebraMap R B a) = φ a := fun a => by simpa using hψ (C a)
    have h2 : ψ γ = z := by simpa using hψ X
    have h3 : (fun j => ((c b j).map φ).eval z) = φ δ • fun j => ψ (w b j) := by
      funext j; rw [← h2, ← ev ψ h1]; rfl
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem h1 (Submodule.subset_span ⟨b, rfl⟩)))
end ProPGrothendieck.SurfaceActionLimitTower.M
