import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Normalization.FiniteNormalization
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
section
noncomputable section
namespace UniformisedCompactification.ChartZariskiMainTheorem

theorem mul_zero_of_min {B : Type} [CommRing B] [IsReduced B] {p : Ideal B} (hp : p ∈ minimalPrimes B) {g : B}
    (hg : g ∈ p) : ∃ s, s ∉ p ∧ s * g = 0 := by
  have hpp : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  have h1 := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Localization.AtPrime p) p ⊥ hp
  have h2 : algebraMap B (Localization.AtPrime p) g ∈ (Ideal.map (algebraMap B (Localization.AtPrime p)) (⊥ : Ideal B)).radical := by
    rw [h1]
    exact Ideal.mem_map_of_mem _ hg
  obtain ⟨k, hk⟩ := h2
  rw [Ideal.map_bot, Ideal.mem_bot, ← map_pow] at hk
  obtain ⟨⟨m, hm⟩, h3⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ _).1 hk
  refine ⟨m, hm, ?_⟩
  have : (m * g) ^ (k + 1) = 0 := by
    have e : (m * g) ^ (k + 1) = (m * g ^ k) * (m ^ k * g) := by ring
    rw [e]
    simp only at h3
    rw [h3, zero_mul]
  exact eq_zero_of_pow_eq_zero this

theorem exists_not_mem {B : Type} [CommRing B] [IsReduced B] {p : Ideal B} (hp : p ∈ minimalPrimes B) (S : Set B)
    (hS : S.Finite) (inj : ∀ y, (∀ g ∈ S, g * y = 0) → y = 0) : ∃ g ∈ S, g ∉ p := by
  have hpp : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  classical
  by_contra hc
  push Not at hc
  have h1 : ∀ g : S, ∃ s, s ∉ p ∧ s * g.1 = 0 := fun g => mul_zero_of_min hp (hc g.1 g.2)
  choose s hs hz using h1
  have := hS.fintype
  have ht : ∏ g : S, s g ∉ p := fun h => by
    obtain ⟨g, -, hg⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hpp)).1 h
    exact hs g hg
  apply ht
  have : ∏ g : S, s g = 0 := inj _ fun g hg => by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ (⟨g, hg⟩ : S))]
    have := hz ⟨g, hg⟩
    simp only at this
    linear_combination (∏ x ∈ Finset.univ.erase (⟨g, hg⟩ : S), s x) * this
  rw [this]
  exact p.zero_mem

theorem dim_of_local {B L : Type} [CommRing B] [Algebra ℂ B] (p : Ideal B) [p.IsPrime] (hp : p ∈ minimalPrimes B)
    [CommRing L] [IsReduced L] [Algebra ℂ L] [Algebra B L] [IsScalarTower ℂ B L] [IsLocalization.AtPrime L p]
    {n : ℕ} (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] L) (hφ : φ.toRingHom.Flat) :
    (n : Cardinal) ≤ Algebra.trdeg ℂ (B ⧸ p) := by
  have hl := IsLocalization.AtPrime.isLocalRing L p
  have h1 := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := L) p ⊥ hp
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal p L, Ideal.map_bot] at h1
  have hb : (⊥ : Ideal L).radical = ⊥ := nilradical_eq_zero L
  rw [hb] at h1
  have hf : IsField L := IsLocalRing.isField_iff_maximalIdeal_eq.2 h1.symm
  have : IsDomain L := hf.isDomain
  have hk : ∀ x, algebraMap B L x = 0 ↔ x ∈ p := fun x => by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff L p x, ← h1, Ideal.mem_bot]
  let ι : B ⧸ p →+* L := Ideal.Quotient.lift p (algebraMap B L) (fun a ha => (hk a).2 ha)
  let _ : Algebra (B ⧸ p) L := ι.toAlgebra
  have hι : ∀ x, algebraMap (B ⧸ p) L (Ideal.Quotient.mk p x) = algebraMap B L x := fun _ => rfl
  have : IsScalarTower ℂ (B ⧸ p) L := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ B (B ⧸ p), IsScalarTower.algebraMap_apply ℂ B L]
    rfl
  have hinj : Function.Injective (algebraMap (B ⧸ p) L) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hk x).1 ha)
  have : FaithfulSMul (B ⧸ p) L := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.IsAlgebraic (B ⧸ p) L := ⟨fun l => by
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj p.primeCompl l
    have hs : algebraMap B L s ≠ 0 := fun h0 => s.2 ((hk _).1 h0)
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hs)
      (hι s.1 ▸ isAlgebraic_algebraMap _) ?_
    rw [mul_comm, h]
    exact hι a ▸ isAlgebraic_algebraMap _⟩
  have ht := _root_.trdeg_add_eq ℂ (B ⧸ p) (A := L)
  rw [_root_.trdeg_eq_zero (R := B ⧸ p) (A := L), add_zero] at ht
  rw [ht]
  have hφi : Function.Injective φ := by
    let _ : Algebra (MvPolynomial (Fin n) ℂ) L := φ.toRingHom.toAlgebra
    have : Module.Flat (MvPolynomial (Fin n) ℂ) L := hφ
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have h2 : IsSMulRegular L a := IsSMulRegular.of_ne_zero hne
    have h3 : (1 : L) = 0 := h2 (by
      change a • (1 : L) = a • (0 : L)
      rw [smul_zero, Algebra.smul_def, mul_one]
      exact ha)
    exact one_ne_zero h3
  have := _root_.trdeg_le_of_injective φ hφi
  rw [MvPolynomial.trdeg_of_isDomain] at this
  simpa using this
theorem away_sub {Γ S B : Type} [CommRing Γ] [CommRing S] [CommRing B] [Algebra Γ S] (v : B →+* Γ)
    (hv : Function.Injective v) (g : B) [IsLocalization.Away (v g) S]
    (hl : ∀ y : Γ, ∃ (N : ℕ) (b : B), v g ^ N * y = v b) :
    @IsLocalization.Away B _ g S _ ((algebraMap Γ S).comp v).toAlgebra := by
  let _ : Algebra B S := ((algebraMap Γ S).comp v).toAlgebra
  have hm : ∀ x : B, algebraMap B S x = algebraMap Γ S (v x) := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    simp only [hm, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) (v g)).pow k
  · intro z
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (v g)) z
    obtain ⟨N, b, hb⟩ := hl a
    refine ⟨⟨b, ⟨g ^ (n + N), n + N, rfl⟩⟩, ?_⟩
    simp only [hm, map_pow, ← hb, map_mul, pow_add] at h ⊢
    rw [← h]
    ring
  · intro x y h
    obtain ⟨⟨_, k, rfl⟩, hc⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (v g)) (S := S) h
    refine ⟨⟨g ^ k, k, rfl⟩, hv ?_⟩
    simp only [map_mul, map_pow]
    exact hc
end UniformisedCompactification.ChartZariskiMainTheorem
end
end
section
noncomputable section
namespace UniformisedCompactification.ChartZariskiMainTheorem

theorem fin_closure (A' T : Type) [CommRing A'] [IsDomain A'] [Algebra ℂ A'] [Algebra.FiniteType ℂ A']
    [CommRing T] [IsDomain T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] [Algebra A' T] [IsScalarTower ℂ A' T]
    [FaithfulSMul A' T] [Algebra.IsAlgebraic A' T] :
    Module.Finite A' (integralClosure A' (FractionRing T)) := by
  let K := FractionRing T
  let F := FractionRing A'
  have hinj : Function.Injective (algebraMap A' K) := by
    rw [IsScalarTower.algebraMap_eq A' T K]
    exact (IsFractionRing.injective T K).comp (FaithfulSMul.algebraMap_injective A' T)
  have : FaithfulSMul A' K := (faithfulSMul_iff_algebraMap_injective A' K).2 hinj
  let _ : Algebra F K := FractionRing.liftAlgebra A' K
  have : IsScalarTower ℂ F K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ A' F, ← IsScalarTower.algebraMap_apply A' F K,
      IsScalarTower.algebraMap_apply ℂ A' K]
  have hT : ∀ t : T, IsAlgebraic F (algebraMap T K t) := fun t =>
    (IsFractionRing.isAlgebraic_iff A' F K).1 ((Algebra.IsAlgebraic.isAlgebraic (R := A') t).algebraMap (A := K))
  have : Algebra.IsAlgebraic F K := ⟨fun x => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := T) x
    exact (hT a).mul (hT b).inv⟩
  have : Algebra.EssFiniteType T K := .of_isLocalization K (nonZeroDivisors T)
  have : Algebra.EssFiniteType ℂ K := .comp ℂ T K
  have : Algebra.EssFiniteType F K := .of_comp ℂ F K
  have : Module.Finite F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact IsIntegralClosure.finite_of_finiteType ℂ A' F K (integralClosure A' K)
theorem quot_abs {A A' C B : Type} [CommRing A] [IsNoetherianRing A] [CommRing A'] (cA : A →+* A')
    (hs : Function.Surjective cA) [AddCommGroup C] [Module A' C] [Module.Finite A' C] [AddCommGroup B] [Module A B]
    (L : B →+ C) (hL : ∀ (a : A) (b : B), L (a • b) = cA a • L b) :
    ∃ I : Submodule A B, Module.Finite A (B ⧸ I) ∧ ∀ b ∈ I, L b = 0 := by
  let _ : Algebra A A' := cA.toAlgebra
  let _ : Module A C := Module.compHom C cA
  have : IsScalarTower A A' C := ⟨fun a b c => by
    change (cA a * b) • c = cA a • (b • c)
    rw [mul_smul]⟩
  have : Module.Finite A A' := Module.Finite.of_surjective (Algebra.linearMap A A') hs
  have : Module.Finite A C := Module.Finite.trans A' C
  let L' : B →ₗ[A] C := { L with map_smul' := hL }
  exact ⟨LinearMap.ker L', Module.Finite.equiv L'.quotKerEquivRange.symm, fun b hb => LinearMap.mem_ker.1 hb⟩

theorem quot_fin₀ {Γ T A' : Type} [CommRing Γ] [Algebra ℂ Γ] [CommRing T] [IsDomain T] [Algebra ℂ T]
    [Algebra.FiniteType ℂ T] (A : Subalgebra ℂ Γ) [IsNoetherianRing A] [CommRing A'] [IsDomain A'] [Algebra ℂ A']
    [Algebra.FiniteType ℂ A'] [Algebra A' T] [IsScalarTower ℂ A' T] [FaithfulSMul A' T] [Algebra.IsAlgebraic A' T]
    (cA : A →+* A') (hs : Function.Surjective cA) (ρ : Γ →+* T) (hc : ∀ a : A, algebraMap A' T (cA a) = ρ a)
    (hi : ∀ b : Γ, IsIntegral A b → IsIntegral A' (ρ b)) :
    ∃ I : Submodule A (integralClosure A Γ), Module.Finite A (integralClosure A Γ ⧸ I) ∧
      ∀ b ∈ I, ρ b.1 = 0 := by
  have hC := fin_closure A' T
  let L : integralClosure A Γ →+ integralClosure A' (FractionRing T) :=
    { toFun := fun b => ⟨algebraMap T (FractionRing T) (ρ b.1), (hi b.1 b.2).algebraMap⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  obtain ⟨I, h1, h2⟩ := quot_abs cA hs L (fun a b => Subtype.ext (by
    change algebraMap T (FractionRing T) (ρ (a • b.1)) =
      cA a • algebraMap T (FractionRing T) (ρ b.1)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, IsScalarTower.algebraMap_apply A' T (FractionRing T), hc]
    rfl))
  refine ⟨I, h1, fun b hb => ?_⟩
  have h3 : algebraMap T (FractionRing T) (ρ b.1) = 0 := congrArg Subtype.val (h2 b hb)
  exact IsFractionRing.injective T (FractionRing T) (h3.trans (map_zero _).symm)

theorem quot_fin {Γ T : Type} [CommRing Γ] [Algebra ℂ Γ] [CommRing T] [IsDomain T] [Algebra ℂ T]
    [Algebra.FiniteType ℂ T] (A : Subalgebra ℂ Γ) [Algebra.FiniteType ℂ A] (ρ : Γ →ₐ[ℂ] T)
    (g : Γ) (hgi : IsIntegral A g) (hg : ρ g ≠ 0)
    (hl : ∀ t : T, ∃ (N : ℕ) (b : Γ), IsIntegral A b ∧ ρ g ^ N * t = ρ b) :
    ∃ I : Submodule A (integralClosure A Γ), Module.Finite A (integralClosure A Γ ⧸ I) ∧
      ∀ b ∈ I, ρ b.1 = 0 := by
  let c : A →ₐ[ℂ] T := ρ.comp A.val
  let cA : A →ₐ[ℂ] c.range := c.rangeRestrict
  have hs : Function.Surjective cA := c.rangeRestrict_surjective
  have : Algebra.FiniteType ℂ c.range := .of_surjective cA hs
  have hi : ∀ b : Γ, IsIntegral A b → IsIntegral c.range (ρ b) := fun b hb =>
    hb.map_of_comp_eq cA.toRingHom ρ.toRingHom rfl
  have hnz : ρ g ∈ nonZeroDivisors T := mem_nonZeroDivisors_of_ne_zero hg
  have : Algebra.IsAlgebraic c.range T := ⟨fun t => by
    obtain ⟨N, b, hb, e⟩ := hl t
    have h1 : ρ g ^ N ∈ nonZeroDivisors T := pow_mem hnz N
    refine IsAlgebraic.of_mul h1 ((hi g hgi).isAlgebraic.pow N) ?_
    rw [e]
    exact (hi b hb).isAlgebraic⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  exact quot_fin₀ A cA.toRingHom hs ρ.toRingHom (fun _ => rfl) hi
theorem comp_fin {Γ : Type} [CommRing Γ] [Algebra ℂ Γ] (A : Subalgebra ℂ Γ) [Algebra.FiniteType ℂ A] (g : Γ)
    (hg : IsIntegral A g) (hl : ∀ y, ∃ N : ℕ, IsIntegral A (g ^ N * y))
    [Algebra.FiniteType ℂ (Localization.Away g)] (Q : Ideal (Localization.Away g)) [Q.IsPrime] :
    ∃ I : Submodule A (integralClosure A Γ), Module.Finite A (integralClosure A Γ ⧸ I) ∧
      ∀ b ∈ I, algebraMap Γ (Localization.Away g) b.1 ∈ Q := by
  let ρ : Γ →ₐ[ℂ] Localization.Away g ⧸ Q :=
    (Ideal.Quotient.mkₐ ℂ Q).comp (IsScalarTower.toAlgHom ℂ Γ (Localization.Away g))
  have hρ : ∀ x, ρ x = Ideal.Quotient.mk Q (algebraMap Γ _ x) := fun _ => rfl
  have : Algebra.FiniteType ℂ (Localization.Away g ⧸ Q) :=
    .of_surjective (Ideal.Quotient.mkₐ ℂ Q) (Ideal.Quotient.mkₐ_surjective ℂ Q)
  have hu : IsUnit (ρ g) := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map
    (Ideal.Quotient.mk Q)
  obtain ⟨I, h1, h2⟩ := quot_fin A ρ g hg hu.ne_zero (fun t => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) s
    obtain ⟨N, hN⟩ := hl a
    refine ⟨n + N, g ^ N * a, hN, ?_⟩
    have h3 := congrArg (Ideal.Quotient.mk Q) h
    simp only [map_mul, map_pow] at h3 ⊢
    simp only [hρ] at *
    simp only [map_pow, pow_add] at *
    rw [← h3]
    ring)
  exact ⟨I, h1, fun b hb => Ideal.Quotient.eq_zero_iff_mem.1 (h2 b hb)⟩

theorem fin_of_family {R B ι : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup B] [Module R B] [Finite ι]
    (I : ι → Submodule R B) (h1 : ∀ i, Module.Finite R (B ⧸ I i)) (h0 : ∀ b, (∀ i, b ∈ I i) → b = 0) :
    Module.Finite R B := by
  have : IsNoetherian R (∀ i, B ⧸ I i) := isNoetherian_of_isNoetherianRing_of_finite _ _
  refine Module.Finite.of_injective (LinearMap.pi fun i => (I i).mkQ) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro b hb
  refine h0 b fun i => ?_
  have := congrFun hb i
  simpa using this

theorem fin_main {Γ : Type} [CommRing Γ] [Algebra ℂ Γ] [IsReduced Γ] (A : Subalgebra ℂ Γ) [Algebra.FiniteType ℂ A]
    (G : Finset Γ) (hmem : ∀ g ∈ G, IsIntegral A g) (hloc : ∀ g ∈ G, ∀ y, ∃ N : ℕ, IsIntegral A (g ^ N * y))
    (inj : ∀ y, (∀ g ∈ G, g * y = 0) → y = 0)
    (hft : ∀ g ∈ G, Algebra.FiniteType ℂ (Localization.Away g)) : Module.Finite A (integralClosure A Γ) := by
  have hN : ∀ g : G, IsNoetherianRing (Localization.Away g.1) := fun g =>
    have := hft g.1 g.2
    Algebra.FiniteType.isNoetherianRing ℂ _
  have hfin : ∀ g : G, Finite (minimalPrimes (Localization.Away g.1)) := fun g =>
    have := hN g
    (minimalPrimes.finite_of_isNoetherianRing _).to_subtype
  have hex : ∀ i : (g : G) × minimalPrimes (Localization.Away g.1),
      ∃ I : Submodule A (integralClosure A Γ), Module.Finite A (integralClosure A Γ ⧸ I) ∧
        ∀ b ∈ I, algebraMap Γ (Localization.Away i.1.1) b.1 ∈ i.2.1 := fun i =>
    have := hft i.1.1 i.1.2
    have := Ideal.IsMinimalPrime.isPrime i.2.2
    comp_fin A i.1.1 (hmem _ i.1.2) (hloc _ i.1.2) i.2.1
  choose I h1 h2 using hex
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Finite ((g : G) × minimalPrimes (Localization.Away g.1)) := Finite.instSigma
  refine fin_of_family I h1 fun b hI => ?_
  refine Subtype.ext (inj _ fun g hg => ?_)
  have hm : algebraMap Γ (Localization.Away g) b.1 ∈ nilradical (Localization.Away g) := by
    rw [nilradical, ← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.2 fun {Q} hQ => h2 ⟨⟨g, hg⟩, ⟨Q, hQ⟩⟩ b (hI _)
  obtain ⟨k, hk⟩ := hm
  rw [← map_pow] at hk
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ _).1 hk
  have : (g * b.1) ^ (n + k + 1) = 0 := by
    have e : (g * b.1) ^ (n + k + 1) = (g ^ n * b.1 ^ k) * (g ^ (k + 1) * b.1 ^ (n + 1)) := by ring
    rw [e]
    simp only at hn
    rw [hn, zero_mul]
  exact eq_zero_of_pow_eq_zero this
end UniformisedCompactification.ChartZariskiMainTheorem
end
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace UniformisedCompactification.ChartZariskiMainTheorem

theorem exists_open_affine {X S : Scheme.{0}} (f : X ⟶ S) [IsAffine S] [LocallyQuasiFinite f]
    [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f] :
    ∃ (N : Scheme.{0}) (j : X ⟶ N), IsAffine N ∧ IsOpenImmersion j ∧ Function.Injective j.appTop ∧
      ∀ x : Γ(X, ⊤), x ∈ Set.range j.appTop ↔ (f.appTop).hom.IsIntegralElem x := by
  have hN : IsAffine f.normalization := isAffine_of_isAffineHom f.fromNormalization
  refine ⟨f.normalization, f.toNormalization, hN, inferInstance, ?_⟩
  have hU : IsAffineOpen (⊤ : S.Opens) := isAffineOpen_top S
  let _ := (f.app ⊤).hom.toAlgebra
  have key := f.normalizationObjIso_hom_val hU
  have h3 : f.toNormalization.appLE (f.fromNormalization ⁻¹ᵁ ⊤) (f ⁻¹ᵁ ⊤)
      (by simp) = f.toNormalization.appTop := by
    simp [Scheme.Hom.appLE]
    rfl
  rw [h3] at key
  have key2 : ∀ d : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ ⊤), f.toNormalization.appTop d =
      ((f.normalizationObjIso hU).hom d).1 := fun d => by
    have := congr($(key).hom d)
    exact this.symm
  constructor
  · intro a b h
    have h' := (key2 a).symm.trans (h.trans (key2 b))
    exact (ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).hom).1 (Subtype.ext h')
  · intro x
    constructor
    · rintro ⟨d, rfl⟩
      exact (key2 d).symm ▸ ((f.normalizationObjIso hU).hom d).2
    · intro hx
      obtain ⟨d, hd⟩ := (ConcreteCategory.bijective_of_isIso (f.normalizationObjIso hU).hom).2 ⟨x, hx⟩
      exact ⟨d, (key2 d).trans (congrArg Subtype.val hd)⟩

theorem fin_closed {Z : Type*} [TopologicalSpace Z] {S : Set Z} (hf : S.Finite) (h : S ⊆ closedPoints Z) :
    IsClosed S := by
  rw [← Set.biUnion_of_singleton S]
  exact hf.isClosed_biUnion fun x hx => h hx

theorem locallyQuasiFinite_of_finite_closedPoints {X S : Scheme.{0}} (p : X ⟶ S) [LocallyOfFiniteType p] [JacobsonSpace S]
    (h : ∀ s : S, (p ⁻¹' {s} ∩ closedPoints X).Finite) : LocallyQuasiFinite p := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  by_contra hne
  have hC : ((p.quasiFiniteLocus : Set X)ᶜ).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h0
    exact hne (SetLike.coe_injective (by simpa using h0))
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hC p.quasiFiniteLocus.2.isClosed_compl.isLocallyClosed
  apply hx
  have hps : p x ∈ closedPoints S := p.closePoints_subset_preimage_closedPoints hxc
  have hF : IsClosed (p ⁻¹' {p x}) := (show IsClosed {p x} from hps).preimage p.continuous
  have hFe : p ⁻¹' {p x} = p ⁻¹' {p x} ∩ closedPoints X := by
    have h1 := JacobsonSpace.closure_inter_closedPoints_eq_closure hF.isLocallyClosed
    rw [hF.closure_eq] at h1
    have h2 : IsClosed (p ⁻¹' {p x} ∩ closedPoints X) := fin_closed (h (p x)) Set.inter_subset_right
    rw [h2.closure_eq] at h1
    exact h1.symm
  change p.QuasiFiniteAt x
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber,
    ← (p.fiberHomeo (p x)).isOpen_image]
  simp only [Set.image_singleton, Scheme.Hom.asFiber, Homeomorph.apply_symm_apply]
  have hO : IsClosed (p ⁻¹' {p x} \ {x}) := fin_closed ((h (p x)).subset (fun z hz => hFe ▸ hz.1))
    (fun z hz => (hFe ▸ hz.1 : z ∈ p ⁻¹' {p x} ∩ closedPoints X).2)
  refine isOpen_induced_iff.2 ⟨_, hO.isOpen_compl, ?_⟩
  ext ⟨z, hz⟩
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro h1
    by_contra h2
    exact h1 ⟨hz, fun e => h2 (Subtype.ext e)⟩
  · intro e h1
    exact h1.2 (congrArg Subtype.val e)
theorem basic_of_open {X N : Scheme.{0}} (j : X ⟶ N) [IsOpenImmersion j] [IsAffine N] [CompactSpace X] :
    ∃ G : Finset Γ(N, ⊤), (∀ g ∈ G, N.basicOpen g ≤ j.opensRange) ∧ ⨆ g ∈ G, N.basicOpen g = j.opensRange := by
  have hc : IsCompact (j.opensRange : Set N) := by
    simpa [Scheme.Hom.coe_opensRange] using isCompact_range j.continuous
  obtain ⟨Us, ht, hfin, hU⟩ := (isBasis_basicOpen N).exists_finite_of_isCompact hc
  have : ∀ u : Us, ∃ g, N.basicOpen g = u := fun u => ht u.2
  choose φ hφ using this
  have := hfin.fintype
  classical
  refine ⟨Finset.univ.image φ, ?_, ?_⟩
  · intro g hg
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hg
    rw [hφ, hU]
    exact le_sSup u.2
  · rw [hU]
    apply le_antisymm
    · refine iSup₂_le fun g hg => ?_
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hg
      rw [hφ]
      exact le_sSup u.2
    · refine sSup_le fun u hu => ?_
      have := hφ ⟨u, hu⟩
      rw [show u = N.basicOpen (φ ⟨u, hu⟩) from this.symm]
      exact le_iSup₂_of_le (φ ⟨u, hu⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) le_rfl

theorem loc_of_open {X N : Scheme.{0}} (j : X ⟶ N) [IsOpenImmersion j] [IsAffine N] [CompactSpace X]
    (g : Γ(N, ⊤)) (hg : N.basicOpen g ≤ j.opensRange) (y : Γ(X, ⊤)) :
    ∃ (k : ℕ) (d : Γ(N, ⊤)), j.appTop g ^ k * y = j.appTop d := by
  have hi := Scheme.Hom.isIso_app j (N.basicOpen g) hg
  have hp : j ⁻¹ᵁ N.basicOpen g = X.basicOpen (j.appTop g) := Scheme.preimage_basicOpen j g
  have le : j ⁻¹ᵁ N.basicOpen g ≤ ⊤ := le_top
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso (j.app (N.basicOpen g))).2
    (X.presheaf.map (homOfLE le).op y)
  have := (isAffineOpen_top N).isLocalization_basicOpen g
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) w
  have nat : ∀ b : Γ(N, ⊤), j.app (N.basicOpen g) (algebraMap _ _ b) =
      X.presheaf.map (homOfLE le).op (j.appTop b) := fun b => by
    have := congr($(j.naturality (homOfLE (N.basicOpen_le g)).op).hom b)
    exact this
  have e1 : X.presheaf.map (homOfLE le).op (y * j.appTop g ^ n - j.appTop a) = 0 := by
    have h2 := congrArg (j.app (N.basicOpen g)) h
    simp only [map_mul, map_pow, nat, hw] at h2
    simp only [map_sub, map_mul, map_pow]
    rw [sub_eq_zero]
    exact h2
  have H : X.presheaf.map (homOfLE (X.basicOpen_le (j.appTop g))).op (y * j.appTop g ^ n - j.appTop a) = 0 := by
    have h3 : homOfLE (X.basicOpen_le (j.appTop g)) = homOfLE hp.ge ≫ homOfLE le := rfl
    rw [h3, op_comp, Functor.map_comp]
    change (X.presheaf.map (homOfLE hp.ge).op) (X.presheaf.map (homOfLE le).op _) = 0
    rw [e1, map_zero]
  obtain ⟨m, hm⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X (U := ⊤)
    isCompact_univ _ (j.appTop g) H
  refine ⟨m + n, g ^ m * a, ?_⟩
  rw [map_mul, map_pow, pow_add]
  linear_combination hm
end UniformisedCompactification.ChartZariskiMainTheorem
end
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness
noncomputable section
namespace UniformisedCompactification.ChartZariskiMainTheorem
variable {Y : SmallScheme₂} {f : Y ⟶ Sp ℂ}

theorem rho_finiteType [LocallyOfFiniteType f] {W : Y.Opens} (hW : IsAffineOpen W) : (rho f W).FiniteType := by
  have h1 := f.finiteType_appLE (isAffineOpen_top (Sp ℂ)) hW (le_top : W ≤ f ⁻¹ᵁ ⊤)
  exact h1.comp (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm.surjective)

theorem flat_stalk {n : ℕ} (hs : SmoothOfRelativeDimension n f) (x : Y) :
    ∃ (V : Y.Opens) (hx : x ∈ V) (φ : MvPolynomial (Fin n) ℂ →+* Y.presheaf.stalk x),
      φ.comp MvPolynomial.C = (Y.presheaf.germ V x hx).hom.comp (rho f V) ∧ φ.Flat := by
  obtain ⟨U, hU, V', hV', hx, e, hst⟩ := hs.exists_isStandardSmoothOfRelativeDimension x
  obtain rfl : U = ⊤ := by
    refine eq_top_iff.2 fun p _ => ?_
    have : p = f x := Subsingleton.elim _ _
    rw [this]
    exact e hx
  have h0 : (rho f V').IsStandardSmoothOfRelativeDimension n := by
    have := RingHom.IsStandardSmoothOfRelativeDimension.comp hst
      (RingHom.IsStandardSmoothOfRelativeDimension.equiv
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm)
    rw [add_zero] at this
    exact this
  obtain ⟨ψ, hψ, het⟩ := h0.exists_etale_mvPolynomial
  have hfl : ψ.Flat := (RingHom.Etale.iff_flat_and_formallyUnramified.1 het).1
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hx⟩ : V')
  have hl := hV'.isLocalization_stalk ⟨x, hx⟩
  have hg : (algebraMap Γ(Y, V') (Y.presheaf.stalk x)).Flat := by
    rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat _ (hV'.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  refine ⟨V', hx, (algebraMap Γ(Y, V') (Y.presheaf.stalk x)).comp ψ, ?_, hfl.comp hg⟩
  rw [RingHom.comp_assoc, hψ]
  rfl

theorem germ_rho {V W : Y.Opens} {x : Y} (hV : x ∈ V) (hW : x ∈ W) (c : ℂ) :
    Y.presheaf.germ V x hV (rho f V c) = Y.presheaf.germ W x hW (rho f W c) := by
  have h1 := Y.presheaf.germ_res_apply (homOfLE (inf_le_left : V ⊓ W ≤ V)) x ⟨hV, hW⟩ (rho f V c)
  have h2 := Y.presheaf.germ_res_apply (homOfLE (inf_le_right : V ⊓ W ≤ W)) x ⟨hV, hW⟩ (rho f W c)
  rw [← h1, ← h2, rho_res, rho_res]

theorem atPrime_congr {B L : Type} [CommRing B] [CommRing L] [Algebra B L] {q p : Ideal B} [q.IsPrime] [p.IsPrime]
    (e : q = p) (h : IsLocalization.AtPrime L q) : IsLocalization.AtPrime L p := by
  subst e
  exact h

theorem dim_chart {n : ℕ} (hs : SmoothOfRelativeDimension n f) [IsReduced Y] {W : Y.Opens} (hW : IsAffineOpen W)
    {B : Type} [CommRing B] [Algebra ℂ B] (i : B →+* Γ(Y, W)) (hi : ∀ c, i (algebraMap ℂ B c) = rho f W c) (g : B)
    (hl : @IsLocalization.Away B _ g Γ(Y, W) _ i.toAlgebra) (p : Ideal B) (hp : p ∈ minimalPrimes B) (hg : g ∉ p) :
    (n : Cardinal) ≤ Algebra.trdeg ℂ (B ⧸ p) := by
  let _ : Algebra B Γ(Y, W) := i.toAlgebra
  have hpp : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  have hd : Disjoint (Submonoid.powers g : Set B) (p : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ h
    exact hg (hpp.mem_of_pow_mem k h)
  have hP := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) Γ(Y, W) p hpp hd
  have hc := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) Γ(Y, W) hpp hd
  let y : PrimeSpectrum Γ(Y, W) := ⟨Ideal.map (algebraMap B Γ(Y, W)) p, hP⟩
  have hxW : hW.fromSpec y ∈ W := by
    have h0 : hW.fromSpec y ∈ Set.range hW.fromSpec := Set.mem_range_self y
    rw [hW.range_fromSpec] at h0
    exact h0
  let L := Y.presheaf.stalk (hW.fromSpec y)
  let _ : Algebra Γ(Y, W) L := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨_, hxW⟩
  have h1 : IsLocalization.AtPrime L y.asIdeal := hW.isLocalization_stalk' y hxW
  let _ : Algebra B L := ((algebraMap Γ(Y, W) L).comp i).toAlgebra
  have : IsScalarTower B Γ(Y, W) L := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra ℂ L := ((algebraMap Γ(Y, W) L).comp (rho f W)).toAlgebra
  have : IsScalarTower ℂ B L := .of_algebraMap_eq fun c => by
    change algebraMap Γ(Y, W) L (rho f W c) = algebraMap Γ(Y, W) L (i (algebraMap ℂ B c))
    rw [hi]
  have h2 : IsLocalization.AtPrime L p := atPrime_congr hc
    (IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers g) L y.asIdeal)
  obtain ⟨V, hx, φ, e1, e2⟩ := flat_stalk hs (hW.fromSpec y)
  let Φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] L :=
    { φ with
      commutes' := fun c => by
        have h3 : φ (MvPolynomial.C c) = Y.presheaf.germ V _ hx (rho f V c) := congr($(e1) c)
        exact h3.trans (germ_rho hx hxW c) }
  exact dim_of_local p hp Φ e2
end UniformisedCompactification.ChartZariskiMainTheorem
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
section rep
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a)

theorem BoundaryCharacterLemmas.phi_ne {i : ω.I} {j : u.J} {Z : Frame₃ F} (hZ : IsNeg Z) (h : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) :
    u.φ i j Z ≠ 0 :=
  u.φ_ne i j Z hZ (by rwa [Scheme.Hom.comp_preimage])

theorem BoundaryCharacterLemmas.rep_nz (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] [IsAffineHom a] {k : ℕ} {s : LocalSectionFamily₂ ω a}
    {φ : u.J → Frame₃ F → ℂ} (hs : ω.Sec a k s) (hφ : u.Rep k s φ) (j : u.J) {Z : Frame₃ F} (hZ : IsNeg Z) :
    ⊤ ≤ u.π j Z ⁻¹ᵁ ω.nz a s ↔ φ j Z ≠ 0 := by
  obtain ⟨⟨i, hi⟩, h2⟩ := (hS X Y ω a k s hs).2.2.1 (u.π j Z)
  rw [(h2 i hi).1, hφ i j Z hi hZ]
  have := BoundaryCharacterLemmas.phi_ne u hZ hi
  simp [this]

theorem rep_rat (hS : SectionsOfCocyclePowers) [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] [IsAffineHom a] {k e : ℕ} {s t : LocalSectionFamily₂ ω a}
    {φ τ : u.J → Frame₃ F → ℂ} {r : Γ(Y, ω.nz a s)} (hs : ω.Sec a k s) (hφ : u.Rep k s φ)
    (hτ : u.Rep (k * e) t τ) (hr : IsRat ω a s t e r) (j : u.J) {Z : Frame₃ F} (hZ : IsNeg Z) :
    (⊤ ≤ u.π j Z ⁻¹ᵁ ω.nz a s ↔ φ j Z ≠ 0) ∧
      ∀ h : ⊤ ≤ u.π j Z ⁻¹ᵁ ω.nz a s, evalAt _ _ h r * φ j Z ^ e = τ j Z := by
  refine ⟨BoundaryCharacterLemmas.rep_nz u hS hs hφ j hZ, fun h => ?_⟩
  obtain ⟨⟨i, hi⟩, h2⟩ := (hS X Y ω a k s hs).2.2.1 (u.π j Z)
  have h3 := (h2 i hi).2 t e r h hr
  rw [hφ i j Z hi hZ, hτ i j Z hi hZ] at h3
  have hne := pow_ne_zero (k * e) (BoundaryCharacterLemmas.phi_ne u hZ hi)
  apply mul_right_cancel₀ hne
  rw [h3, mul_pow, ← pow_mul]
  ring_nf

end rep
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.Cfx

theorem ev_congr {Y : SmallScheme₂} {T : Type} [CommRing T] {p p' : Sp T ⟶ Y} (e : p = p') {U : Y.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ U) (h' : ⊤ ≤ p' ⁻¹ᵁ U) (s : Γ(Y, U)) : evalAt p U h s = evalAt p' U h' s := by
  subst e; rfl

theorem ev_res {Y : SmallScheme₂} {T : Type} [CommRing T] (p : Sp T ⟶ Y) {U V : Y.Opens} (le : V ≤ U)
    (h : ⊤ ≤ p ⁻¹ᵁ V) (h' : ⊤ ≤ p ⁻¹ᵁ U) (s : Γ(Y, U)) : evalAt p V h (restrictSection₂ le s) = evalAt p U h' s := by
  have e := Scheme.Hom.map_appLE p h (homOfLE le).op
  simp only [evalAt, restrictSection₂]
  rw [← e]
  rfl

theorem evalAt_appLE {Y Z : SmallScheme₂} {T : Type} [CommRing T] (q : Y ⟶ Z) {V : Z.Opens} {W : Y.Opens} (le : W ≤ q ⁻¹ᵁ V)
    (p : Sp T ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ W) (h' : ⊤ ≤ (p ≫ q) ⁻¹ᵁ V) (s : Γ(Z, V)) :
    evalAt p W h (q.appLE V W le s) = evalAt (p ≫ q) V h' s := by
  have e : q.appLE V W le ≫ p.appLE W ⊤ h = (p ≫ q).appLE V ⊤ h' := Scheme.Hom.appLE_comp_appLE ..
  simp only [evalAt, ← e]
  simp

theorem ev_mul {Y : SmallScheme₂} {T : Type} [CommRing T] (p : Sp T ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ U) (a b : Γ(Y, U)) :
    evalAt p U h (a * b) = evalAt p U h a * evalAt p U h b := map_mul (pointEvalRingHom p U h) a b

theorem ev_pow {Y : SmallScheme₂} {T : Type} [CommRing T] (p : Sp T ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ U) (a : Γ(Y, U)) (n : ℕ) :
    evalAt p U h (a ^ n) = evalAt p U h a ^ n := map_pow (pointEvalRingHom p U h) a n

section rat
variable {X Z : SmallScheme₂} [IsQuasiCompactSeparated Z] [IsLocallyNoetherian Z] {ω : Coc X} {a : Z ⟶ X} [IsAffineHom a]

theorem rat_ex (hS : SectionsOfCocyclePowers) {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) {W : Z.Opens} (hW : ω.nz a s = W)
    (e : ℕ) (t : LocalSectionFamily₂ ω a) (ht : ω.Sec a (k * e) t) :
    ∃ r : Γ(Z, W), ∀ (p : Sp ℂ ⟶ Z) i (h : ⊤ ≤ p ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (h' : ⊤ ≤ p ⁻¹ᵁ W),
      evalAt p _ h (t i) = evalAt p W h' r * evalAt p _ h (s i) ^ e := by
  subst hW
  obtain ⟨r, hr⟩ := (hS X Z ω a k s hs).1 e t ht
  exact ⟨r, fun p i h h' => (((hS X Z ω a k s hs).2.2.1 p).2 i h).2 t e r h' hr⟩

theorem nz_iff (hS : SectionsOfCocyclePowers) {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) {W : Z.Opens} (hW : ω.nz a s = W)
    (p : Sp ℂ ⟶ Z) i (h : ⊤ ≤ p ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) : ⊤ ≤ p ⁻¹ᵁ W ↔ evalAt p _ h (s i) ≠ 0 := by
  subst hW
  exact (((hS X Z ω a k s hs).2.2.1 p).2 i h).1

theorem chart_ex (hS : SectionsOfCocyclePowers) {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) (p : Sp ℂ ⟶ Z) :
    ∃ i, ⊤ ≤ p ⁻¹ᵁ (a ⁻¹ᵁ ω.U i) := ((hS X Z ω a k s hs).2.2.1 p).1
end rat

section lim
variable {Y : SmallScheme₂} [IsQuasiCompactSeparated Y] (f : Y ⟶ Sp ℂ) [LocallyOfFiniteType f] (U : Y.Opens)

theorem ratio_bound (hP : CharactersAndPoints) {M : ℕ} (r : Fin M → Γ(Y, U))
    (hfin : (MvPolynomial.eval₂Hom (sectionsStructureHom f U) r).Finite) (b : Γ(Y, U)) (R : ℝ) :
    ∃ C : ℝ, ∀ (p : Sp ℂ ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ U), p ≫ f = 𝟙 _ → (∀ m, ‖evalAt p U h (r m)‖ ≤ R) →
      ‖evalAt p U h b‖ ≤ C := by
  let _ := (sectionsStructureHom f U).toAlgebra
  obtain ⟨C, hC⟩ := (tCpt (Fin M) Γ(Y, U) (MvPolynomial.aeval r) hfin).1 b R
  refine ⟨C, fun p h hp hr => ?_⟩
  exact hC { toRingHom := pointEvalRingHom p U h, commutes' := ((hP Y f U).1 p h hp).1 } fun i => by
    show ‖pointEvalRingHom p U h (MvPolynomial.aeval r (MvPolynomial.X i))‖ ≤ R
    rw [MvPolynomial.aeval_X]; exact hr i

theorem limit_char (hP : CharactersAndPoints) {M : ℕ} (r : Fin M → Γ(Y, U))
    (hfin : (MvPolynomial.eval₂Hom (sectionsStructureHom f U) r).Finite) (R : ℝ) (p : ℕ → (Sp ℂ ⟶ Y)) (h : ∀ n, ⊤ ≤ p n ⁻¹ᵁ U)
    (hov : ∀ n, p n ≫ f = 𝟙 _) (hr : ∀ n m, ‖evalAt (p n) U (h n) (r m)‖ ≤ R) :
    ∃ (χ : Γ(Y, U) →+* ℂ) (ψ : ℕ → ℕ), (∀ c, χ (sectionsStructureHom f U c) = c) ∧ StrictMono ψ ∧
      ∀ b, Tendsto (fun n => evalAt (p (ψ n)) U (h (ψ n)) b) atTop (𝓝 (χ b)) := by
  let _ := (sectionsStructureHom f U).toAlgebra
  obtain ⟨χ, ψ, h1, h2⟩ := (tCpt (Fin M) Γ(Y, U) (MvPolynomial.aeval r) hfin).2.1
    (fun n => { toRingHom := pointEvalRingHom (p n) U (h n), commutes' := ((hP Y f U).1 (p n) (h n) (hov n)).1 }) R
    fun n i => by
      show ‖pointEvalRingHom (p n) U (h n) (MvPolynomial.aeval r (MvPolynomial.X i))‖ ≤ R
      rw [MvPolynomial.aeval_X]; exact hr n i
  exact ⟨χ.toRingHom, ψ, fun c => χ.commutes c, h1, h2⟩

theorem limit_point (hP : CharactersAndPoints) (g : Γ(Y, U)) (isAffineOpen_coverInter : IsAffineOpen (Y.basicOpen g)) (χ : Γ(Y, U) →+* ℂ)
    (hχ : ∀ c, χ (sectionsStructureHom f U c) = c) (hg : χ g ≠ 0) (p : ℕ → (Sp ℂ ⟶ Y)) (h : ∀ n, ⊤ ≤ p n ⁻¹ᵁ U)
    (hov : ∀ n, p n ≫ f = 𝟙 _) (conv : ∀ b, Tendsto (fun n => evalAt (p n) U (h n) b) atTop (𝓝 (χ b))) :
    ∃ (y : Sp ℂ ⟶ Y) (hy : ⊤ ≤ y ⁻¹ᵁ Y.basicOpen g), y ≫ f = 𝟙 _ ∧ ∃ (N : ℕ) (h' : ∀ n, ⊤ ≤ p (n + N) ⁻¹ᵁ Y.basicOpen g),
      ∀ t, Tendsto (fun n => evalAt (p (n + N)) _ (h' n) t) atTop (𝓝 (evalAt y _ hy t)) := by
  let _ := (sectionsStructureHom f U).toAlgebra
  let χa : Γ(Y, U) →ₐ[ℂ] ℂ := { toRingHom := χ, commutes' := hχ }
  obtain ⟨y, hyU, hyo, hyv⟩ := (hP Y f U).2.1 ⊤ ⟨g, trivial⟩ (χa.comp (⊤ : Subalgebra ℂ Γ(Y, U)).val) isAffineOpen_coverInter
    (fun y => ⟨0, trivial⟩) hg
  have hv : ∀ b, evalAt y U hyU b = χ b := fun b => hyv ⟨b, trivial⟩
  have hy : ⊤ ≤ y ⁻¹ᵁ Y.basicOpen g := (((hP Y f U).1 y hyU hyo).2 g).2 (by rw [hv]; exact hg)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((conv g).eventually_ne hg)
  have hb : ∀ n, evalAt (p (n + N)) U (h _) g ≠ 0 := fun n => hN _ (Nat.le_add_left _ _)
  refine ⟨y, hy, hyo, N, fun n => (((hP Y f U).1 (p (n + N)) (h _) (hov _)).2 g).2 (hb n), fun t => ?_⟩
  obtain ⟨K, t', e⟩ := ((hP Y f U).2.2.1 g _ (Y.basicOpen_le g) rfl).2.1 t
  have key : ∀ (q : Sp ℂ ⟶ Y) (h₁ : ⊤ ≤ q ⁻¹ᵁ U) (h₂ : ⊤ ≤ q ⁻¹ᵁ Y.basicOpen g),
      evalAt q U h₁ t' = evalAt q U h₁ g ^ K * evalAt q _ h₂ t := fun q h₁ h₂ => by
    have := congrArg (evalAt q _ h₂) e
    rwa [ev_res q _ h₂ h₁, ev_mul, ev_pow, ev_res q _ h₂ h₁] at this
  have shift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  have c1 := (conv t').comp shift
  have c2 := ((conv g).comp shift).pow K
  have c3 := c1.div c2 (pow_ne_zero K hg)
  have e2 : χ t' / χ g ^ K = evalAt y _ hy t := by
    rw [← hv, ← hv, key y hyU hy, mul_div_cancel_left₀ _ (pow_ne_zero K (by rw [hv]; exact hg))]
  rw [e2] at c3
  refine c3.congr fun n => ?_
  show evalAt (p (n + N)) U (h _) t' / evalAt (p (n + N)) U (h _) g ^ K = _
  rw [key (p (n + N)) (h _) (((hP Y f U).1 (p (n + N)) (h _) (hov _)).2 g |>.2 (hb n)),
    mul_div_cancel_left₀ _ (pow_ne_zero K (hb n))]
end lim
end UniformisedCompactification.Cfx
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.Cfx

theorem top_le_preimage_inf_preimage {P Y Yc X Z : SmallScheme₂} (p : P ⟶ Y) (b : Y ⟶ Yc) (p₁ p₂ : Yc ⟶ X) (q₂ : Y ⟶ Z) (a : Z ⟶ X)
    (e : q₂ ≫ a = b ≫ p₂) {U V : X.Opens} (h₁ : ⊤ ≤ p ⁻¹ᵁ ((b ≫ p₁) ⁻¹ᵁ U)) (h₂ : ⊤ ≤ (p ≫ q₂) ⁻¹ᵁ (a ⁻¹ᵁ V)) :
    ⊤ ≤ (p ≫ b) ⁻¹ᵁ (p₁ ⁻¹ᵁ U ⊓ p₂ ⁻¹ᵁ V) := by
  have h₂' : ⊤ ≤ p ⁻¹ᵁ ((b ≫ p₂) ⁻¹ᵁ V) := by
    rw [← e]; simpa only [Scheme.Hom.comp_preimage] using h₂
  intro z hz
  exact ⟨h₁ hz, h₂' hz⟩

theorem pre_comp {P Y Z X : SmallScheme₂} (p : P ⟶ Y) (q : Y ⟶ Z) (a : Z ⟶ X) (a' : Y ⟶ X) (e : q ≫ a = a') {U : X.Opens}
    (h : ⊤ ≤ (p ≫ q) ⁻¹ᵁ (a ⁻¹ᵁ U)) : ⊤ ≤ p ⁻¹ᵁ (a' ⁻¹ᵁ U) := by
  subst e; simpa only [Scheme.Hom.comp_preimage] using h

theorem pre_comp' {P Y Z X : SmallScheme₂} (p : P ⟶ Y) (q : Y ⟶ Z) (a : Z ⟶ X) (a' : Y ⟶ X) (e : q ≫ a = a') {U : X.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ (a' ⁻¹ᵁ U)) : ⊤ ≤ (p ≫ q) ⁻¹ᵁ (a ⁻¹ᵁ U) := by
  subst e; simpa only [Scheme.Hom.comp_preimage] using h

theorem alg_val {κ zv φ τ Θ B A T S tt : ℂ} {k e : ℕ} (hA : A ≠ 0) (e1 : tt = zv * S ^ e) (e2 : tt = Θ ^ (k * e) * T)
    (e3 : T = τ * B ^ (k * e)) (e4 : S = φ * A ^ k) (e5 : A = κ * Θ * B) : κ ^ (k * e) * zv * φ ^ e = τ := by
  subst e3 e4 e5
  have hΘB : Θ * B ≠ 0 := fun h => hA (by rw [mul_assoc, h, mul_zero])
  apply mul_right_cancel₀ (pow_ne_zero (k * e) hΘB)
  have : zv * (φ * (κ * Θ * B) ^ k) ^ e = Θ ^ (k * e) * (τ * B ^ (k * e)) := e1.symm.trans e2
  linear_combination this

theorem alg_z {zv wv gv S Θ σ A₁ A₂ : ℂ} {k e : ℕ} (hS : S ≠ 0) (e1 : A₁ = zv * S ^ e) (e2 : A₁ = Θ ^ (k * e) * (gv * σ ^ e))
    (e3 : A₂ = wv * S ^ 1) (e4 : A₂ = Θ ^ (k * 1) * σ) : zv = wv ^ e * gv := by
  apply mul_right_cancel₀ (pow_ne_zero e hS)
  have h : wv * S = Θ ^ k * σ := by simpa using e3.symm.trans e4
  have h2 : (wv * S) ^ e = (Θ ^ k * σ) ^ e := by rw [h]
  have h3 : zv * S ^ e = Θ ^ (k * e) * (gv * σ ^ e) := e1.symm.trans e2
  linear_combination h3 - gv * h2

variable {F : Type} [Field F] [NumberField F] [IsCMField F] {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}

structure IsPullbackSection (y : AdaptedCorrespondenceData x c) (s' : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)) : Prop where
  sec : x.ω.Sec _ x.k s'
  nz : x.ω.nz _ s' = y.U₁
  val : ∀ (p : Sp ℂ ⟶ y.y.Y) i (h : ⊤ ≤ p ⁻¹ᵁ ((y.y.b ≫ c.p₁) ⁻¹ᵁ x.ω.U i))
    (h' : ⊤ ≤ (p ≫ y.y.q₁) ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i)), evalAt p _ h (s' i) = evalAt (p ≫ y.y.q₁) _ h' (x.s x.i i)

def TransT (y : AdaptedCorrespondenceData x c) (m : ℕ) (t : LocalSectionFamily₂ x.ω x.b) (tt : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)) : Prop :=
  ∀ (p : Sp ℂ ⟶ y.y.Y) i i' (h₁ : ⊤ ≤ p ⁻¹ᵁ ((y.y.b ≫ c.p₁) ⁻¹ᵁ x.ω.U i)) (h₂ : ⊤ ≤ (p ≫ y.y.q₂) ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i'))
    (h₃ : ⊤ ≤ (p ≫ y.y.b) ⁻¹ᵁ (c.p₁ ⁻¹ᵁ x.ω.U i ⊓ c.p₂ ⁻¹ᵁ x.ω.U i')),
    evalAt p _ h₁ (tt i) = evalAt _ _ h₃ (c.θ i i' : Γ(c.Y, _)) ^ m * evalAt _ _ h₂ (t i')

def IsSectionRatio₂ (y : AdaptedCorrespondenceData x c) (e : ℕ) (s' tt : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)) (z : Γ(y.y.Y, y.U₁)) : Prop :=
  ∀ (p : Sp ℂ ⟶ y.y.Y) i (h : ⊤ ≤ p ⁻¹ᵁ ((y.y.b ≫ c.p₁) ⁻¹ᵁ x.ω.U i)) (h' : ⊤ ≤ p ⁻¹ᵁ y.U₁),
    evalAt p _ h (tt i) = evalAt p y.U₁ h' z * evalAt p _ h (s' i) ^ e

section
variable (y : AdaptedCorrespondenceData x c) [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem charts (hS : SectionsOfCocyclePowers) (p : Sp ℂ ⟶ y.y.Y) : ∃ i₀ i₁, ⊤ ≤ (p ≫ y.y.q₁) ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i₀) ∧
    ⊤ ≤ (p ≫ y.y.q₂) ⁻¹ᵁ (x.b ⁻¹ᵁ x.ω.U i₁) := by
  obtain ⟨i₀, h₀⟩ := chart_ex hS (x.good.sec x.i) (p ≫ y.y.q₁)
  obtain ⟨i₁, h₁⟩ := chart_ex hS (x.good.sec x.i) (p ≫ y.y.q₂)
  exact ⟨i₀, i₁, h₀, h₁⟩

theorem isVal_of (hS : SectionsOfCocyclePowers) (hneg : ∀ Z, IsNeg Z → IsNeg (actF y.lev Z)) {e : ℕ} {τ : x.u.J → Frame₃ F → ℂ}
    {t : LocalSectionFamily₂ x.ω x.b} {s' tt : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)} {z : Γ(y.y.Y, y.U₁)} (hτ : x.u.Rep (x.k * e) t τ)
    (hs : IsPullbackSection y s') (htt : TransT y (x.k * e) t tt) (hz : IsSectionRatio₂ y e s' tt z) : y.IsVal e (τ (y.ι y.j')) z := by
  intro Z h hZ
  have e₁ : y.u'.π y.j' Z ≫ y.y.q₁ = x.u.π (y.ι y.j') Z := y.π₁ _ _ hZ
  have e₂ : y.u'.π y.j' Z ≫ y.y.q₂ = x.u.π (y.ι y.j') (actF y.lev Z) := y.π₂ Z hZ
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := charts y hS (y.u'.π y.j' Z)
  have h₁ := pre_comp _ _ _ _ y.y.q₁a hi₀
  have h₃ := top_le_preimage_inf_preimage (y.u'.π y.j' Z) y.y.b c.p₁ c.p₂ y.y.q₂ x.b y.y.q₂a h₁ hi₁
  have r₀ := x.fam.rep x.i i₀ (y.ι y.j') Z (e₁ ▸ hi₀) hZ
  have r₁ := hτ i₁ (y.ι y.j') (actF y.lev Z) (e₂ ▸ hi₁) (hneg Z hZ)
  have hA := BoundaryCharacterLemmas.phi_ne x.u hZ (e₁ ▸ hi₀)
  refine alg_val hA (hz _ i₀ h₁ h) (htt _ i₀ i₁ h₁ hi₁ h₃) ((ev_congr e₂ hi₁ _ _).trans r₁)
    ((hs.val _ i₀ h₁ hi₀).trans ((ev_congr e₁ hi₀ _ _).trans r₀)) (y.θeq i₀ i₁ Z h₃ hZ)

theorem isZ_of_isSectionRatio₂ (hS : SectionsOfCocyclePowers) (hP : CharactersAndPoints) [IsQuasiCompactSeparated y.y.Y] [IsLocallyNoetherian y.y.Y] [IsAffineHom (y.y.b ≫ c.p₁)]
    [LocallyOfFiniteType y.y.g] [IsReduced y.y.Y]
    {e : ℕ} {t : LocalSectionFamily₂ x.ω x.b} {s' tt tw : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)} {z w : Γ(y.y.Y, y.U₁)} {g : Γ(x.XC, x.U)}
    (hr : IsRat x.ω x.b (x.s x.i) t e g) (hs : IsPullbackSection y s') (htt : TransT y (x.k * e) t tt) (hz : IsSectionRatio₂ y e s' tt z)
    (htw : TransT y (x.k * 1) (x.s x.i) tw) (hw : IsSectionRatio₂ y 1 s' tw w) : y.IsPowMulPullback w e g z := by
  refine (hP _ y.y.g _).2.2.2.2.1 inferInstance _ _ fun p h hov => ?_
  have hu₁ : ⊤ ≤ p ⁻¹ᵁ y.U₁ := h.trans (Scheme.Hom.preimage_mono p inf_le_left)
  have hu₂ : ⊤ ≤ p ⁻¹ᵁ y.U₂ := h.trans (Scheme.Hom.preimage_mono p inf_le_right)
  have hu₂' : ⊤ ≤ (p ≫ y.y.q₂) ⁻¹ᵁ x.U := by simpa only [Scheme.Hom.comp_preimage] using hu₂
  rw [ev_res p _ h hu₁, ev_mul, ev_pow, ev_res p _ h hu₁, evalAt_appLE _ _ p h hu₂']
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := charts y hS p
  have h₁ := pre_comp _ _ _ _ y.y.q₁a hi₀
  have h₃ := top_le_preimage_inf_preimage p y.y.b c.p₁ c.p₂ y.y.q₂ x.b y.y.q₂a h₁ hi₁
  have hne := (nz_iff hS hs.sec hs.nz p i₀ h₁).1 hu₁
  have hrat := (((hS _ _ x.ω x.b x.k _ (x.good.sec x.i)).2.2.1 (p ≫ y.y.q₂)).2 i₁ hi₁).2 t e g hu₂' hr
  exact alg_z hne (hz p i₀ h₁ hu₁) ((htt p i₀ i₁ h₁ hi₁ h₃).trans (by rw [hrat]))
    (hw p i₀ h₁ hu₁) (htw p i₀ i₁ h₁ hi₁ h₃)
end
end UniformisedCompactification.Cfx
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.Cfx

theorem basicOpen_ratio_eq_inf₂ (hS : SectionsOfCocyclePowers) (hP : CharactersAndPoints) {X Y : SmallScheme₂} [IsQuasiCompactSeparated Y] [IsLocallyNoetherian Y] {ω : Coc X} {a : Y ⟶ X} [IsAffineHom a]
    (f : Y ⟶ Sp ℂ) [LocallyOfFiniteType f] {m₁ m₂ : ℕ} {sA sB : LocalSectionFamily₂ ω a} (hA : ω.Sec a m₁ sA) (hB : ω.Sec a m₂ sB)
    {WA WB : Y.Opens} (eA : ω.nz a sA = WA) (eB : ω.nz a sB = WB) {r : Γ(Y, WA)}
    (hr : ∀ (p : Sp ℂ ⟶ Y) i (h : ⊤ ≤ p ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (h' : ⊤ ≤ p ⁻¹ᵁ WA),
      evalAt p _ h (sB i) = evalAt p WA h' r * evalAt p _ h (sA i) ^ 1) : Y.basicOpen r = WA ⊓ WB := by
  have key : ∀ (p : Sp ℂ ⟶ Y) (h₁ : ⊤ ≤ p ⁻¹ᵁ WA), ⊤ ≤ p ⁻¹ᵁ WB ↔ evalAt p WA h₁ r ≠ 0 := fun p h₁ => by
    obtain ⟨i, hi⟩ := chart_ex hS hA p
    rw [nz_iff hS hB eB p i hi, hr p i hi h₁, pow_one]
    have := (nz_iff hS hA eA p i hi).1 h₁
    simp [this]
  apply le_antisymm
  · refine (hP Y f _).2.2.2.1 _ fun p hov hp => ?_
    have h₁ : ⊤ ≤ p ⁻¹ᵁ WA := hp.trans (Scheme.Hom.preimage_mono p (Y.basicOpen_le r))
    have h₂ := (key p h₁).2 ((((hP Y f WA).1 p h₁ hov).2 r).1 hp)
    intro z hz
    exact ⟨h₁ hz, h₂ hz⟩
  · refine (hP Y f _).2.2.2.1 _ fun p hov hp => ?_
    have h₁ : ⊤ ≤ p ⁻¹ᵁ WA := hp.trans (Scheme.Hom.preimage_mono p inf_le_left)
    have h₂ : ⊤ ≤ p ⁻¹ᵁ WB := hp.trans (Scheme.Hom.preimage_mono p inf_le_right)
    exact (((hP Y f WA).1 p h₁ hov).2 r).2 ((key p h₁).1 h₂)

theorem alg_inv {κ Θ Θ' B B' A A' E E' τ τ' : ℂ} {m : ℕ} (hA : A ≠ 0) (e1 : A = κ * Θ * B) (e2 : A' = κ * Θ' * B')
    (e3 : A' = A) (e4 : Θ' = Θ) (e5 : E = τ * B ^ m) (e6 : E' = τ' * B' ^ m) (e7 : E = E') : τ' = τ := by
  subst e4 e3 e5 e6
  have hB : B ≠ 0 := fun h => hA (by rw [e1, h, mul_zero])
  have hk : κ * Θ' ≠ 0 := fun h => hA (by rw [e1, h, zero_mul])
  have hBB : B' = B := mul_left_cancel₀ hk (e2.symm.trans e1)
  subst hBB
  exact (mul_right_cancel₀ (pow_ne_zero m hB) e7).symm

theorem alg_b {bv φ E A S Sv : ℂ} {k m : ℕ} (hA : A ≠ 0) (e1 : Sv = E * A ^ (k * m)) (e2 : Sv = bv * S ^ m)
    (e3 : S = φ * A ^ k) : bv * φ ^ m = E := by
  subst e3
  apply mul_right_cancel₀ (pow_ne_zero (k * m) hA)
  have := e2.symm.trans e1
  linear_combination this

variable {F : Type} [Field F] [NumberField F] [IsCMField F] {x : BaseVarietyData F} {l : ℕ} {c : Cor l x.f x.ω}
variable (y : AdaptedCorrespondenceData x c) [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b]

theorem tau_inv (hN : StandardSequenceProperties) (hS : SectionsOfCocyclePowers) (hneg : ∀ Z, IsNeg Z → IsNeg (actF y.lev Z)) {m : ℕ} {t : LocalSectionFamily₂ x.ω x.b}
    {τ : x.u.J → Frame₃ F → ℂ} (hτ : x.u.Rep m t τ) {γ : GL RankFourIndex F} (hγ : γ ∈ y.u'.Γ y.j') {Z : Frame₃ F} (hZ : IsNeg Z) :
    τ (y.ι y.j') (actF y.lev (actF γ.val Z)) = τ (y.ι y.j') (actF y.lev Z) := by
  have hZ' : IsNeg (actF γ.val Z) := (hN F).2.1 Z γ ((y.u'.ari y.j').uni γ hγ) hZ
  have eπ : y.u'.π y.j' Z = y.u'.π y.j' (actF γ.val Z) :=
    (y.u'.eq_iff _ _ _ _ hZ hZ').2 ⟨rfl, γ, hγ, fun _ => 1, by simp [detProd], by funext w; simp [changeFrame₃]⟩
  have e₂ := y.π₂ Z hZ
  have e₂' : y.u'.π y.j' Z ≫ y.y.q₂ = x.u.π (y.ι y.j') (actF y.lev (actF γ.val Z)) := by
    rw [eπ]; exact y.π₂ _ hZ'
  obtain ⟨i₀, i₁, hi₀, hi₁⟩ := charts y hS (y.u'.π y.j' Z)
  have h₁ := pre_comp _ _ _ _ y.y.q₁a hi₀
  have h₃ := top_le_preimage_inf_preimage (y.u'.π y.j' Z) y.y.b c.p₁ c.p₂ y.y.q₂ x.b y.y.q₂a h₁ hi₁
  have h₃' : ⊤ ≤ (y.u'.π y.j' (actF γ.val Z) ≫ y.y.b) ⁻¹ᵁ (c.p₁ ⁻¹ᵁ x.ω.U i₀ ⊓ c.p₂ ⁻¹ᵁ x.ω.U i₁) := eπ ▸ h₃
  have e₁ : y.u'.π y.j' Z ≫ y.y.q₁ = x.u.π (y.ι y.j') Z := y.π₁ _ _ hZ
  have hA := BoundaryCharacterLemmas.phi_ne x.u hZ (e₁ ▸ hi₀)
  exact alg_inv hA (y.θeq i₀ i₁ Z h₃ hZ) (y.θeq i₀ i₁ _ h₃' hZ') (x.u.φ_inv i₀ _ Z hZ γ (y.sub _ hγ))
    (ev_congr (by rw [eπ]) _ _ _) (hτ i₁ _ _ (e₂ ▸ hi₁) (hneg _ hZ)) (hτ i₁ _ _ (e₂' ▸ hi₁) (hneg _ hZ'))
    (ev_congr (e₂.symm.trans e₂') _ _ _)

open Classical in
theorem isB_of_isSectionRatio₂ (hS : SectionsOfCocyclePowers) {L : Matrix RankFourIndex (Fin 2) F} {m : ℕ} {s' S : LocalSectionFamily₂ x.ω (y.y.b ≫ c.p₁)} {β : Γ(y.y.Y, y.U₁)}
    (hs : IsPullbackSection y s')
    (hrep : y.u'.Rep (x.k * m) S fun j' Z => if j' = y.j' then poincareEisenstein (y.u'.Γ y.j') L (2 * (x.k * m)) Z else 0)
    (hβ : IsSectionRatio₂ y m s' S β) (hL : IsSemi L) (hr : planeRadical₂ L = cuspSubspace₂ y.g y.one) (hW : IsWt (2 * x.k * m)) : y.IsSeriesQuotientExtended L m β := by
  refine ⟨hL, hr, hW, fun j Z h hZ => ?_⟩
  rw [show 2 * x.k * m = 2 * (x.k * m) from mul_assoc ..]
  have e₁ := y.π₁ j Z hZ
  obtain ⟨i₀, i₁, hi₀, -⟩ := charts y hS (y.u'.π j Z)
  have h₁ := pre_comp _ _ _ _ y.y.q₁a hi₀
  have r₁ := hrep i₀ j Z h₁ hZ
  rw [y.φeq j Z hZ i₀] at r₁
  exact alg_b (BoundaryCharacterLemmas.phi_ne x.u hZ (e₁ ▸ hi₀)) r₁ (hβ _ i₀ h₁ h)
    ((hs.val _ i₀ h₁ hi₀).trans ((ev_congr e₁ hi₀ _ _).trans (x.fam.rep x.i i₀ _ Z (e₁ ▸ hi₀) hZ)))
end UniformisedCompactification.Cfx
namespace UniformisedCompactification
open Cfx
theorem tFun : StandardSequenceProperties → EisensteinSeriesAreSections → CharactersAndPoints → SectionsOfCocyclePowers → BaseVarietyProperties₂ → AdaptedFunctionsExist₂ := by
  intro hN hE hP hS hI F _ _ _ x l c y
  obtain ⟨⟨i1, i2, i3, i4, i5, i6, i7⟩, hY⟩ := hI F x
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, hneg⟩ := hY l c y
  have hsm : Smooth y.y.g := SmoothOfRelativeDimension.smooth (domainDim F) y.y.g
  have hlf : LocallyOfFiniteType y.y.g := inferInstance
  have hsec := x.good.sec x.i
  obtain ⟨s', hs'1, hs'2, hs'3⟩ := (hS _ _ x.ω x.b x.k _ hsec).2.2.2.1 y.y.Y y.y.q₁ _ y.y.q₁a
  have hs : IsPullbackSection y s' := ⟨hs'1, hs'2, fun p i h h' => hs'3 p i h h'⟩
  have tr : ∀ e t, x.ω.Sec x.b (x.k * e) t → ∃ tt z, TransT y (x.k * e) t tt ∧ IsSectionRatio₂ y e s' tt z ∧
      x.ω.Sec _ (x.k * e) tt ∧ x.ω.nz _ tt = y.y.q₂ ⁻¹ᵁ x.ω.nz x.b t := by
    intro e t ht
    obtain ⟨tt, h1, h2, h3⟩ := (hS _ _ x.ω x.b (x.k * e) t ht).2.2.2.2 l x.R x.f c (algebraMap x.R ℂ) x.fC y.y
    obtain ⟨z, hz⟩ := rat_ex hS hs.sec hs.nz e tt h1
    exact ⟨tt, z, h3, hz, h1, h2⟩
  have iota_sec1_eq_coord : x.ω.Sec x.b (x.k * 1) (x.s x.i) := by rwa [mul_one]
  have hrep1 : x.u.Rep (x.k * 1) (x.s x.i) (x.φ x.i) := by rw [mul_one]; exact x.fam.rep x.i
  obtain ⟨tw, w, htw, hw, hw1, hw2⟩ := tr 1 _ iota_sec1_eq_coord
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact basicOpen_ratio_eq_inf₂ hS hP y.y.g hs.sec hw1 hs.nz hw2 hw
  · exact isVal_of y hS hneg hrep1 hs htw hw
  · obtain ⟨w₂, hw₂⟩ := rat_ex hS hw1 hw2 1 s' (by rwa [mul_one, mul_one])
    exact ⟨w₂, by rw [basicOpen_ratio_eq_inf₂ hS hP y.y.g hw1 hs.sec hw2 hs.nz hw₂, inf_comm]⟩
  · intro e t g τ ht hr hτ
    obtain ⟨tt, z, h1, h2, -, -⟩ := tr e t ht
    exact ⟨z, isZ_of_isSectionRatio₂ y hS hP hr hs h1 h2 htw hw, isVal_of y hS hneg hτ hs h1 h2,
      fun γ hγ Z hZ => tau_inv y hN hS hneg hτ hγ hZ⟩
  · intro L m hL hr hW
    obtain ⟨S, hS1, hS2⟩ := hE F x.X y.y.Y y.y.g x.ω _ y.u' x.sieg y.j' L (x.k * m) hL (by rwa [← mul_assoc])
    obtain ⟨β, hβ⟩ := rat_ex hS hs.sec hs.nz m S hS1
    exact ⟨β, isB_of_isSectionRatio₂ y hS hs hS2 hβ hL hr hW⟩
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.Cfx

theorem sec_mul {X Y : SmallScheme₂} {ω : Coc X} {a : Y ⟶ X} {m n : ℕ} {u v : LocalSectionFamily₂ ω a} (hu : ω.Sec a m u) (hv : ω.Sec a n v) :
    ω.Sec a (m + n) (fun i => u i * v i) := by
  intro i j
  simp only [map_mul]
  rw [hu i j, hv i j, pow_add]
  ring

theorem rat_mul {X Y : SmallScheme₂} {ω : Coc X} {a : Y ⟶ X} {s t : LocalSectionFamily₂ ω a} {e : ℕ} {r : Γ(Y, ω.nz a s)}
    (hr : IsRat ω a s t e r) : IsRat ω a s (fun i => t i * s i) (e + 1) r := by
  intro i
  rw [pow_succ, ← mul_assoc, ← hr i]
  exact map_mul _ _ _

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem std_dom {ζ : ℕ → PlacewiseMatrixTwo F} {δ : BoundaryDatum F} (h : IsStandardSeq ζ δ) (m : ℕ) : InDom (ζ m) := by
  cases δ with
  | some z => exact IsKlingenStandardSeq.dom h m
  | none => exact IsSiegelStandardSeq.dom h m

theorem nolim_comp {Γ : Subgroup (GL RankFourIndex F)} {Z : ℕ → Frame₃ F} (h : NoLim Γ Z) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    NoLim Γ (fun n => Z (ρ n)) := fun Z₀ φ γ k hZ₀ hφ hγ hk => h Z₀ (ρ ∘ φ) γ k hZ₀ (hρ.comp hφ) hγ hk

variable {x : BaseVarietyData F} [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b] [LocallyOfFiniteType x.fC]

theorem rep_one (l : Fin x.M) : x.u.Rep (x.k * 1) (x.s l) (x.φ l) := by
  rw [mul_one]; exact x.fam.rep l

theorem ratio_eq (hS : SectionsOfCocyclePowers) (l m : Fin x.M) (j : x.u.J) {Z : Frame₃ F} (hZ : IsNeg Z)
    (h : ⊤ ≤ x.u.π j Z ⁻¹ᵁ x.ω.nz x.b (x.s l)) : evalAt _ _ h (x.r l m) * x.φ l j Z = x.φ m j Z := by
  simpa using (rep_rat x.u hS (x.good.sec l) (x.fam.rep l) (rep_one m) (x.good.rat l m) j hZ).2 h

theorem form_bound (hS : SectionsOfCocyclePowers) (hP : CharactersAndPoints) {e : ℕ} {t : LocalSectionFamily₂ x.ω x.b} {τ : x.u.J → Frame₃ F → ℂ}
    (ht : x.ω.Sec x.b (x.k * e) t) (hτ : x.u.Rep (x.k * e) t τ) :
    ∃ C : ℝ, ∀ j Z, IsNeg Z → ‖τ j Z‖ ≤ C * familySupNorm₂ (fun i => x.φ i j) Z ^ e := by
  have ex : ∀ l, ∃ (C : ℝ) (ρ : Γ(x.XC, x.ω.nz x.b (x.s l))), IsRat x.ω x.b (x.s l) t e ρ ∧
      ∀ (p : Sp ℂ ⟶ x.XC) (h : ⊤ ≤ p ⁻¹ᵁ x.ω.nz x.b (x.s l)), p ≫ x.fC = 𝟙 _ →
        (∀ m, ‖evalAt p _ h (x.r l m)‖ ≤ 1) → ‖evalAt p _ h ρ‖ ≤ C := fun l => by
    obtain ⟨ρ, hρ⟩ := (hS _ _ x.ω x.b x.k _ (x.good.sec l)).1 e t ht
    obtain ⟨C, hC⟩ := ratio_bound x.fC _ hP (x.r l) (x.good.fin l) ρ 1
    exact ⟨C, ρ, hρ, hC⟩
  choose C ρ hρ hC using ex
  refine ⟨∑ l, |C l|, fun j Z hZ => ?_⟩
  have : Nonempty (Fin x.M) := ⟨x.i⟩
  obtain ⟨l, hl⟩ := Finite.exists_max (fun l => ‖x.φ l j Z‖)
  obtain ⟨i₁, hi₁⟩ := (x.fam.fam j).int Z hZ
  have hne : x.φ l j Z ≠ 0 := by
    intro h0
    apply hi₁
    have := hl i₁
    simp only [h0, norm_zero] at this
    exact norm_le_zero_iff.1 this
  have hpt := (BoundaryCharacterLemmas.rep_nz x.u hS (x.good.sec l) (x.fam.rep l) j hZ).2 hne
  have hb : ‖evalAt _ _ hpt (ρ l)‖ ≤ C l := hC l _ hpt (x.u.ovr j Z hZ) fun m => by
    have e := ratio_eq hS l m j hZ hpt
    have hm := hl m
    simp only [← e, norm_mul] at hm
    exact le_of_mul_le_mul_right (by simpa using hm) (norm_pos_iff.2 hne)
  have ev := (rep_rat x.u hS (x.good.sec l) (x.fam.rep l) hτ (hρ l) j hZ).2 hpt
  rw [← ev, norm_mul, norm_pow]
  have hsup : ‖x.φ l j Z‖ ≤ familySupNorm₂ (fun i => x.φ i j) Z :=
    le_ciSup (f := fun i => ‖x.φ i j Z‖) (Set.finite_range _).bddAbove l
  have hCl : C l ≤ ∑ l, |C l| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun l => |C l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
  exact mul_le_mul (hb.trans hCl) (pow_le_pow_left₀ (norm_nonneg _) hsup e) (by positivity)
    ((norm_nonneg _).trans (hb.trans hCl))

theorem seq_zero [SmoothOfRelativeDimension (domainDim F) x.fC] (hT : UniformisationContinuousOpen) (hP : CharactersAndPoints) (hS : SectionsOfCocyclePowers) {j : x.u.J}
    {Zs : ℕ → Frame₃ F} (hZ : ∀ m, IsNeg (Zs m))
    (hNL : NoLim (x.u.Γ j) Zs) {g : Γ(x.XC, x.U)} (hg : g ∈ x.G x.i) {R : ℝ} (h : ∀ n, ⊤ ≤ x.u.π j (Zs n) ⁻¹ᵁ x.U)
    (hR : ∀ n l, ‖x.φ l j (Zs n) / x.φ x.i j (Zs n)‖ ≤ R) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun n => evalAt _ _ (h (ψ n)) g) atTop (𝓝 0) := by
  have hr : ∀ n l, ‖evalAt _ _ (h n) (x.r x.i l)‖ ≤ R := fun n l => by
    have e := ratio_eq hS x.i l j (hZ n) (h n)
    have hne := (BoundaryCharacterLemmas.rep_nz x.u hS (x.good.sec x.i) (x.fam.rep x.i) j (hZ n)).1 (h n)
    rw [eq_div_of_mul_eq hne e]
    exact hR n l
  obtain ⟨χ, ψ, hχ, hψ, conv⟩ := limit_char x.fC x.U hP (x.r x.i) (x.good.fin x.i) R (fun n => x.u.π j (Zs n)) h
    (fun n => x.u.ovr j _ (hZ n)) hr
  by_cases hg0 : χ g = 0
  · exact ⟨ψ, hψ, hg0 ▸ conv g⟩
  exfalso
  obtain ⟨y, hy, hyo, N, h', conv'⟩ := limit_point x.fC x.U hP g (x.good.aff x.i g hg) χ hχ hg0
    (fun n => x.u.π j (Zs (ψ n))) (fun n => h _) (fun n => x.u.ovr j _ (hZ _)) conv
  obtain ⟨j₀, Z₀, hZ₀, rfl⟩ := x.u.surj y hyo
  exact (hT F x.X x.XC x.fC x.ω x.b x.u).2 j j₀ (fun n => Zs (ψ (n + N))) Z₀ _ hy h' (x.good.aff x.i g hg)
    (fun _ => hZ _) hZ₀ conv' (nolim_comp hNL (ρ := fun n => ψ (n + N)) (hψ.comp (strictMono_id.add_const N)))

end UniformisedCompactification.Cfx
end
end
section
open CategoryTheory Limits AlgebraicGeometry NumberField Matrix Filter Topology
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.Cfx
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {x : BaseVarietyData F} [IsQuasiCompactSeparated x.XC] [IsLocallyNoetherian x.XC] [IsAffineHom x.b] [LocallyOfFiniteType x.fC]

theorem cusp_tau [SmoothOfRelativeDimension (domainDim F) x.fC] (hA : StandardSequenceProperties) (hT : UniformisationContinuousOpen) (hP : CharactersAndPoints) (hS : SectionsOfCocyclePowers)
    (j : x.u.J) {e₀ : ℕ} {τ₀ τ : Frame₃ F → ℂ} {g : Γ(x.XC, x.U)} (hg : g ∈ x.G x.i)
    (hbd : ∃ C : ℝ, ∀ Z, IsNeg Z → ‖τ₀ Z‖ ≤ C * familySupNorm₂ (fun i => x.φ i j) Z ^ e₀)
    (hprod : ∀ Z, IsNeg Z → τ Z = τ₀ Z * x.φ x.i j Z)
    (hval : ∀ Z (h : ⊤ ≤ x.u.π j Z ⁻¹ᵁ x.U), IsNeg Z → evalAt _ _ h g * x.φ x.i j Z ^ (e₀ + 1) = τ Z) : IsCusp τ := by
  intro g' hg' ζ δ hstd
  have hZ : ∀ m, IsNeg (actF g'.val (standardFrame₂ (ζ m))) := fun m => (hA F).1 (ζ m) (std_dom hstd m) g' hg'
  have hNL : NoLim (x.u.Γ j) (fun m => actF g'.val (standardFrame₂ (ζ m))) :=
    (hA F).2.2.2.2 _ (x.u.Λ j) x.u.n g' ζ δ (x.u.ari j) hg' hstd
  have lim : ∀ l, ∃ v, Tendsto (fun m => x.φ l j (actF g'.val (standardFrame₂ (ζ m)))) atTop (𝓝 v) := fun l => by
    obtain ⟨v, -, hv⟩ := (x.fam.fam j).bv l g' hg'
    exact ⟨_, hv ζ δ hstd⟩
  choose v hv using lim
  have : Nonempty (Fin x.M) := ⟨x.i⟩
  by_cases hi : v x.i = 0
  · obtain ⟨C, hC⟩ := hbd
    have hb : ∀ l, ∃ b : ℝ, ∀ m, ‖x.φ l j (actF g'.val (standardFrame₂ (ζ m)))‖ ≤ b := fun l => by
      obtain ⟨b, hb⟩ := (hv l).norm.bddAbove_range
      exact ⟨b, fun m => hb ⟨m, rfl⟩⟩
    choose b hb using hb
    have hsup : ∀ m, familySupNorm₂ (fun i => x.φ i j) (actF g'.val (standardFrame₂ (ζ m))) ≤ ∑ l, |b l| := fun m =>
      ciSup_le fun l => ((hb l m).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun l => |b l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    have hsup0 : ∀ m, 0 ≤ familySupNorm₂ (fun i => x.φ i j) (actF g'.val (standardFrame₂ (ζ m))) := fun m =>
      Real.iSup_nonneg fun _ => norm_nonneg _
    have hτ₀ : ∀ m, ‖τ₀ (actF g'.val (standardFrame₂ (ζ m)))‖ ≤ |C| * (∑ l, |b l|) ^ e₀ := fun m =>
      (hC _ (hZ m)).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (hsup0 m) (hsup m) e₀)
        (pow_nonneg (hsup0 m) _) (abs_nonneg _))
    refine squeeze_zero_norm (a := fun m => (|C| * (∑ l, |b l|) ^ e₀) * ‖x.φ x.i j (actF g'.val (standardFrame₂ (ζ m)))‖)
      (fun m => ?_) ?_
    · rw [hprod _ (hZ m), norm_mul]
      exact mul_le_mul_of_nonneg_right (hτ₀ m) (norm_nonneg _)
    · have := ((hv x.i).norm).const_mul (|C| * (∑ l, |b l|) ^ e₀)
      rw [hi] at this
      simpa using this
  · obtain ⟨N, hN⟩ := eventually_atTop.1 ((hv x.i).eventually_ne hi)
    have hb : ∀ l, ∃ b : ℝ, ∀ m, ‖x.φ l j (actF g'.val (standardFrame₂ (ζ m))) / x.φ x.i j (actF g'.val (standardFrame₂ (ζ m)))‖ ≤ b :=
      fun l => by
        obtain ⟨b, hb⟩ := ((hv l).div (hv x.i) hi).norm.bddAbove_range
        exact ⟨b, fun m => hb ⟨m, rfl⟩⟩
    choose b hb using hb
    have hR : ∀ m l, ‖x.φ l j (actF g'.val (standardFrame₂ (ζ m))) / x.φ x.i j (actF g'.val (standardFrame₂ (ζ m)))‖ ≤ ∑ l, |b l| :=
      fun m l => ((hb l m).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun l => |b l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨φ₁, hφ₁, hφ₂⟩ := strictMono_subseq_of_tendsto_atTop hns
    have hρ : StrictMono fun n => ns (φ₁ (n + N)) := hφ₂.comp (strictMono_id.add_const N)
    have hρN : ∀ n, N ≤ ns (φ₁ (n + N)) := fun n => (Nat.le_add_left N n).trans (hφ₂.le_apply)
    have hnz : ∀ n, ⊤ ≤ x.u.π j (actF g'.val (standardFrame₂ (ζ (ns (φ₁ (n + N)))))) ⁻¹ᵁ x.U := fun n =>
      (BoundaryCharacterLemmas.rep_nz x.u hS (x.good.sec x.i) (x.fam.rep x.i) j (hZ _)).2 (hN _ (hρN n))
    obtain ⟨ψ, hψ, hlim⟩ := seq_zero hT hP hS (Zs := fun n => actF g'.val (standardFrame₂ (ζ (ns (φ₁ (n + N))))))
      (fun n => hZ _) (nolim_comp hNL hρ) hg (R := ∑ l, |b l|) hnz (fun n l => hR _ l)
    refine ⟨fun n => φ₁ (ψ n + N), ?_⟩
    have t2 := hlim.mul (((hv x.i).comp (hρ.tendsto_atTop.comp hψ.tendsto_atTop)).pow (e₀ + 1))
    rw [zero_mul] at t2
    exact t2.congr fun n => hval _ _ (hZ _)
end UniformisedCompactification.Cfx
namespace UniformisedCompactification
open Cfx
theorem boundaryEquationsFromCuspForms_of_properties : StandardSequenceProperties → SectionsAreForms → UniformisationContinuousOpen → CharactersAndPoints → SectionsOfCocyclePowers → BaseVarietyProperties₂ → BoundaryEquationsFromCuspForms := by
  intro hA hF hT hP hS hI F _ _ _ x g hg
  obtain ⟨⟨i1, i2, i3, i4, i5, i6, i7⟩, -⟩ := hI F x
  have hsm : Smooth x.fC := SmoothOfRelativeDimension.smooth (domainDim F) x.fC
  have hlf : LocallyOfFiniteType x.fC := inferInstance
  have hsec := x.good.sec x.i
  obtain ⟨e₀, he⟩ := (hS _ _ x.ω x.b x.k _ hsec).2.1 g
  obtain ⟨t₀, ht₀, hr₀⟩ := he e₀ le_rfl
  have ht : x.ω.Sec x.b (x.k * (e₀ + 1)) (fun i => t₀ i * x.s x.i i) := by
    rw [mul_add, mul_one]; exact sec_mul ht₀ hsec
  obtain ⟨τ₀, hm₀, hp₀⟩ := hF F x.X x.XC x.fC x.ω x.b x.u _ t₀ ht₀
  obtain ⟨τ, hm, hp⟩ := hF F x.X x.XC x.fC x.ω x.b x.u _ _ ht
  have hr := rat_mul hr₀
  obtain ⟨C₀, hC₀⟩ := form_bound hS hP ht₀ hp₀
  obtain ⟨C, hC⟩ := form_bound hS hP ht hp
  refine ⟨e₀ + 1, _, τ, ht, hr, hp, fun j => ⟨?_, ?_, C, hC j⟩⟩
  · rw [mul_assoc]; exact hm j
  · refine cusp_tau hA hT hP hS j hg ⟨C₀, hC₀ j⟩ (fun Z hZ => ?_) fun Z h hZ =>
      (rep_rat x.u hS hsec (x.fam.rep x.i) hp hr j hZ).2 h
    obtain ⟨i, hi⟩ := chart_ex hS hsec (x.u.π j Z)
    have hne := BoundaryCharacterLemmas.phi_ne x.u hZ hi
    apply mul_right_cancel₀ (pow_ne_zero (x.k * (e₀ + 1)) hne)
    rw [← hp i j Z hi hZ]
    show evalAt _ _ hi (t₀ i * x.s x.i i) = _
    rw [ev_mul, hp₀ i j Z hi hZ, x.fam.rep x.i i j Z hi hZ]
    ring
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness
noncomputable section
namespace UniformisedCompactification.ChartZariskiMainTheorem
variable {Y : SmallScheme₂} {f : Y ⟶ Sp ℂ}

def polyHom (f : Y ⟶ Sp ℂ) (U : Y.Opens) {M : ℕ} (r : Fin M → Γ(Y, U)) : MvPolynomial (Fin M) ℂ →+* Γ(Y, U) :=
  MvPolynomial.eval₂Hom (sectionsStructureHom f U) r

def polyMap (f : Y ⟶ Sp ℂ) (U : Y.Opens) {M : ℕ} (r : Fin M → Γ(Y, U)) : U.toScheme ⟶ Sp (MvPolynomial (Fin M) ℂ) :=
  U.toSpecΓ ≫ specMapOfRingHom₂ (polyHom f U r)

theorem polyMap_appTop (U : Y.Opens) {M : ℕ} (r : Fin M → Γ(Y, U)) : (polyMap f U r).appTop =
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin M) ℂ))).hom ≫ CommRingCat.ofHom (polyHom f U r) ≫ U.topIso.inv := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (polyHom f U r))
  rw [polyMap, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop, ← Category.assoc]
  erw [h]
  exact Category.assoc _ _ _

theorem appTop_comp_inclusion_appTop (U : Y.Opens) : f.appTop ≫ U.ι.appTop = f.appLE ⊤ U le_top ≫ U.topIso.inv := by
  simp only [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv, Scheme.Hom.appLE]
  have hm : ∀ {A B C : Y.Opensᵒᵖ} (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C),
      Y.presheaf.map a ≫ Y.presheaf.map b = Y.presheaf.map c := fun a b c => by
    rw [← Functor.map_comp]
    congr 1
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun t => f.appTop ≫ t) (hm _ _ _).symm

theorem polyMap_comp_spm_C (U : Y.Opens) {M : ℕ} (r : Fin M → Γ(Y, U)) : polyMap f U r ≫ specMapOfRingHom₂ MvPolynomial.C = U.ι ≫ f := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, polyMap_appTop, appTop_comp_inclusion_appTop]
  have h : (specMapOfRingHom₂ (MvPolynomial.C : ℂ →+* MvPolynomial (Fin M) ℂ)).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin M) ℂ))).hom = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫ CommRingCat.ofHom MvPolynomial.C :=
    Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin M) ℂ))
  rw [reassoc_of% h, ← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv, Iso.inv_hom_id_assoc]
  have h3 : CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin M) ℂ) ≫ CommRingCat.ofHom (polyHom f U r) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U le_top := by
    ext c
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    exact MvPolynomial.eval₂_C _ _ _
  rw [reassoc_of% h3]
theorem polyMap_locallyOfFiniteType [LocallyOfFiniteType f] (U : Y.Opens) {M : ℕ} (r : Fin M → Γ(Y, U)) :
    LocallyOfFiniteType (polyMap f U r) := by
  have : LocallyOfFiniteType (polyMap f U r ≫ specMapOfRingHom₂ MvPolynomial.C) := by rw [polyMap_comp_spm_C]; infer_instance
  exact locallyOfFiniteType_of_comp (polyMap f U r) (specMapOfRingHom₂ MvPolynomial.C)

theorem compact_open [LocallyOfFiniteType f] [CompactSpace Y] (U : Y.Opens) : CompactSpace U.toScheme := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian Y := {}
  exact isCompact_iff_compactSpace.1 (NoetherianSpace.isCompact (U : Set Y))

theorem isSeparated_polyMap [IsQuasiCompactSeparated Y] (U : Y.Opens) {M : ℕ} (r : Fin M → Γ(Y, U)) : IsSeparated (polyMap f U r) := by
  have h1 : IsSeparated f := IsSeparated.of_comp f (Limits.terminal.from _)
  have : IsSeparated (polyMap f U r ≫ specMapOfRingHom₂ MvPolynomial.C) := by rw [polyMap_comp_spm_C]; infer_instance
  exact IsSeparated.of_comp (polyMap f U r) (specMapOfRingHom₂ MvPolynomial.C)

theorem comp_toSpecΓ (U : Y.Opens) (y : Sp ℂ ⟶ U.toScheme) (h : ⊤ ≤ (y ≫ U.ι) ⁻¹ᵁ U) :
    y ≫ U.toSpecΓ = specMapOfRingHom₂ (pointEvalRingHom (y ≫ U.ι) U h) := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop]
  have h1 : (specMapOfRingHom₂ (pointEvalRingHom (y ≫ U.ι) U h)).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of Γ(Y, U))).hom ≫ CommRingCat.ofHom (pointEvalRingHom (y ≫ U.ι) U h) :=
    Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (pointEvalRingHom (y ≫ U.ι) U h))
  rw [← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom, h1]
  have h5 : U.topIso.inv ≫ y.appTop = (y ≫ U.ι).appLE U ⊤ h := by
    rw [← Scheme.Hom.appLE_comp_appLE y U.ι U ⊤ ⊤ (by simp) (by simp)]
    congr 1
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  rw [Category.assoc, Category.assoc, reassoc_of% h5]
  rfl

theorem pt_of_closed [LocallyOfFiniteType f] (U : Y.Opens) {M : ℕ} (r : Fin M → Γ(Y, U)) (c : U.toScheme)
    (hc : c ∈ closedPoints U.toScheme) : ∃ (y : Sp ℂ ⟶ Y) (h : ⊤ ≤ y ⁻¹ᵁ U), y ≫ f = 𝟙 _ ∧
      y (IsLocalRing.closedPoint ℂ) = U.ι c ∧
      ((polyMap f U r c : PrimeSpectrum _)).asIdeal = RingHom.ker ((pointEvalRingHom y U h).comp (polyHom f U r)) := by
  let z := pointOfClosedPoint (U.ι ≫ f) c hc
  have hz : z ≫ U.ι ≫ f = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have hzc : z (IsLocalRing.closedPoint ℂ) = c := pointOfClosedPoint_apply _ _ _ _
  have h : ⊤ ≤ (z ≫ U.ι) ⁻¹ᵁ U := fun x _ => by
    exact (z x).2
  refine ⟨z ≫ U.ι, h, by simpa using hz, congrArg U.ι hzc, ?_⟩
  have h2 : z ≫ polyMap f U r = specMapOfRingHom₂ ((pointEvalRingHom (z ≫ U.ι) U h).comp (polyHom f U r)) := by
    rw [polyMap, ← Category.assoc, comp_toSpecΓ U z h, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp]
    rfl
  have h3 : polyMap f U r c = (z ≫ polyMap f U r) (IsLocalRing.closedPoint ℂ) :=
    (congrArg (polyMap f U r) hzc).symm
  rw [h3, h2]
  change Ideal.comap _ (IsLocalRing.maximalIdeal ℂ) = _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl
theorem phi_X (U : Y.Opens) {M : ℕ} (r : Fin M → Γ(Y, U)) (i : Fin M) : polyHom f U r (MvPolynomial.X i) = r i :=
  MvPolynomial.eval₂_X _ _ _

theorem phi_C (U : Y.Opens) {M : ℕ} (r : Fin M → Γ(Y, U)) (c : ℂ) : polyHom f U r (MvPolynomial.C c) = sectionsStructureHom f U c :=
  MvPolynomial.eval₂_C _ _ _

theorem evalH_sectionsStructureHom (U : Y.Opens) {y : Sp ℂ ⟶ Y} (hy : y ≫ f = 𝟙 _) (h : ⊤ ≤ y ⁻¹ᵁ U) (c : ℂ) :
    pointEvalRingHom y U h (sectionsStructureHom f U c) = c := by
  have h2 : evalAt y U h (rho f U c) = c :=
    (ev_of (f := f) (rho f U c) (y := ⟨y, hy⟩) h).symm.trans (ev_rho (f := f) c (y := ⟨y, hy⟩) h)
  exact h2

theorem finite_polyMap_preimage_inter_closedPoints [LocallyOfFiniteType f] (U : Y.Opens) {M : ℕ} (r : Fin M → Γ(Y, U))
    (hfin : ∀ t : Fin M → ℂ, {y : Sp ℂ ⟶ Y | y ≫ f = 𝟙 _ ∧
      ∃ h : ⊤ ≤ y ⁻¹ᵁ U, ∀ i, evalAt y U h (r i) = t i}.Finite) (s : Sp (MvPolynomial (Fin M) ℂ)) :
    (polyMap f U r ⁻¹' {s} ∩ closedPoints U.toScheme).Finite := by
  by_cases hE : (polyMap f U r ⁻¹' {s} ∩ closedPoints U.toScheme).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hE]
    exact Set.finite_empty
  obtain ⟨c₀, hc₀, hc₀c⟩ := hE
  obtain ⟨y₀, h₀, hy₀, -, hk₀⟩ := pt_of_closed (f := f) U r c₀ hc₀c
  refine Set.Finite.of_finite_image (f := U.ι) (((hfin fun i => evalAt y₀ U h₀ (r i)).image
    (fun y => y (IsLocalRing.closedPoint ℂ))).subset ?_) U.ι.injective.injOn
  rintro _ ⟨c, ⟨hc, hcc⟩, rfl⟩
  obtain ⟨y, h, hy, e, hk⟩ := pt_of_closed (f := f) U r c hcc
  refine ⟨y, ⟨hy, h, fun i => ?_⟩, e⟩
  have hI : RingHom.ker ((pointEvalRingHom y U h).comp (polyHom f U r)) = RingHom.ker ((pointEvalRingHom y₀ U h₀).comp (polyHom f U r)) := by
    rw [← hk, ← hk₀, show polyMap f U r c = s from hc, show polyMap f U r c₀ = s from hc₀]
  have m : MvPolynomial.X i - MvPolynomial.C (evalAt y₀ U h₀ (r i)) ∈
      RingHom.ker ((pointEvalRingHom y₀ U h₀).comp (polyHom f U r)) := by
    rw [RingHom.mem_ker, RingHom.comp_apply, map_sub, phi_X, phi_C, map_sub, evalH_sectionsStructureHom U hy₀, pointEvalRingHom_apply, sub_self]
  rw [← hI, RingHom.mem_ker, RingHom.comp_apply, map_sub, phi_X, phi_C, map_sub, evalH_sectionsStructureHom U hy, pointEvalRingHom_apply,
    sub_eq_zero] at m
  exact m

theorem int_transfer {R' R S S' : Type} [CommRing R'] [CommRing R] [CommRing S] [CommRing S'] (α : R' →+* R) (φ : R →+* S)
    (β : S ≃+* S') (x : S') (h : (β.toRingHom.comp (φ.comp α)).IsIntegralElem x) : φ.IsIntegralElem (β.symm x) := by
  obtain ⟨p, hp, e⟩ := h
  refine ⟨p.map α, hp.map α, ?_⟩
  rw [Polynomial.eval₂_map]
  have := Polynomial.hom_eval₂ p (β.toRingHom.comp (φ.comp α)) β.symm.toRingHom x
  rw [e, map_zero] at this
  have h2 : (β.symm.toRingHom.comp (β.toRingHom.comp (φ.comp α))) = φ.comp α :=
    RingHom.ext fun a => β.symm_apply_apply _
  rw [h2] at this
  exact this.symm
theorem stage_one [IsQuasiCompactSeparated Y] [LocallyOfFiniteType f] (U : Y.Opens) {M : ℕ} (r : Fin M → Γ(Y, U))
    (hfin : ∀ t : Fin M → ℂ, {y : Sp ℂ ⟶ Y | y ≫ f = 𝟙 _ ∧
      ∃ h : ⊤ ≤ y ⁻¹ᵁ U, ∀ i, evalAt y U h (r i) = t i}.Finite) :
    ∃ G : Finset Γ(Y, U), (∀ g ∈ G, (polyHom f U r).IsIntegralElem g) ∧
      (∀ g ∈ G, ∀ y : Γ(Y, U), ∃ (k : ℕ) (d : Γ(Y, U)), (polyHom f U r).IsIntegralElem d ∧ g ^ k * y = d) ∧
      (∀ g ∈ G, IsAffineOpen (Y.basicOpen g)) ∧ ⨆ g ∈ G, Y.basicOpen g = U := by
  have := polyMap_locallyOfFiniteType (f := f) U r
  have := isSeparated_polyMap (f := f) U r
  have := compact_open (f := f) U
  have : QuasiCompact U.toSpecΓ := by
    unfold Scheme.Opens.toSpecΓ
    infer_instance
  have : QuasiCompact (polyMap f U r) := by
    unfold polyMap
    infer_instance
  have : LocallyQuasiFinite (polyMap f U r) := locallyQuasiFinite_of_finite_closedPoints _ (finite_polyMap_preimage_inter_closedPoints U r hfin)
  obtain ⟨N, j, hN, hj, -, hr⟩ := exists_open_affine (polyMap f U r)
  obtain ⟨G₀, h1, h2⟩ := basic_of_open j
  let e : Γ(U.toScheme, ⊤) ≃+* Γ(Y, U) := U.topIso.commRingCatIsoToRingEquiv
  let E : Γ(N, ⊤) →+* Γ(Y, U) := e.toRingHom.comp j.appTop.hom
  have hint : ∀ d, (polyHom f U r).IsIntegralElem (E d) := fun d => by
    have h3 := (hr (j.appTop d)).1 ⟨d, rfl⟩
    rw [polyMap_appTop] at h3
    exact int_transfer (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin M) ℂ))).hom.hom (polyHom f U r) e.symm _ h3
  have hb : ∀ g : Γ(N, ⊤), U.ι ''ᵁ (j ⁻¹ᵁ N.basicOpen g) = Y.basicOpen (E g) := fun g => by
    have h3 := Scheme.Opens.ι_image_basicOpen_topIso_inv (U := U) (E g)
    have h4 : U.topIso.inv (E g) = j.appTop g := e.symm_apply_apply _
    rw [h4] at h3
    rw [← h3, Scheme.preimage_basicOpen j g]
    rfl
  classical
  refine ⟨G₀.image E, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hg
    exact hint d
  · intro g hg y
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨k, d', h3⟩ := loc_of_open j d (h1 d hd) (e.symm y)
    refine ⟨k, E d', hint d', ?_⟩
    have := congrArg e h3
    rw [map_mul, map_pow, e.apply_symm_apply] at this
    exact this
  · intro g hg
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hg
    rw [← hb]
    exact ((isAffineOpen_top N).basicOpen d |>.preimage_of_isOpenImmersion j (h1 d hd)).image_of_isOpenImmersion U.ι
  · apply le_antisymm
    · exact iSup₂_le fun g _ => Y.basicOpen_le g
    · intro x hx
      have h3 : j ⟨x, hx⟩ ∈ (⨆ g ∈ G₀, N.basicOpen g) := by
        rw [h2]
        exact ⟨_, rfl⟩
      simp only [Opens.mem_iSup] at h3
      obtain ⟨g, hg, h4⟩ := h3
      simp only [Opens.mem_iSup]
      refine ⟨E g, Finset.mem_image_of_mem E hg, ?_⟩
      rw [← hb]
      exact ⟨⟨x, hx⟩, h4, rfl⟩
end UniformisedCompactification.ChartZariskiMainTheorem
end
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open UnitaryShimuraModels (Coc evalAt Chart)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness
noncomputable section
namespace UniformisedCompactification.ChartZariskiMainTheorem
variable {Y : SmallScheme₂} {f : Y ⟶ Sp ℂ}

theorem int_adj {Γ : Type} [CommRing Γ] [Algebra ℂ Γ] {M : ℕ} (r : Fin M → Γ) (x : Γ)
    (h : (MvPolynomial.eval₂Hom (algebraMap ℂ Γ) r).IsIntegralElem x) :
    IsIntegral (Algebra.adjoin ℂ (Set.range r)) x := by
  obtain ⟨p, hp, e⟩ := h
  let c : MvPolynomial (Fin M) ℂ →+* Algebra.adjoin ℂ (Set.range r) :=
    ((MvPolynomial.aeval r).codRestrict _ (fun q => by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩)).toRingHom
  refine ⟨p.map c, hp.map c, ?_⟩
  rw [Polynomial.eval₂_map]
  have hc : (algebraMap (Algebra.adjoin ℂ (Set.range r)) Γ).comp c = MvPolynomial.eval₂Hom (algebraMap ℂ Γ) r :=
    RingHom.ext fun q => MvPolynomial.aeval_def r q
  rw [hc]
  exact e

theorem finiteType_localization_away [LocallyOfFiniteType f] {U : Y.Opens} (g : Γ(Y, U)) (hW : IsAffineOpen (Y.basicOpen g))
    [Algebra ℂ Γ(Y, U)] (hA : algebraMap ℂ Γ(Y, U) = rho f U) [IsLocalization.Away g Γ(Y, Y.basicOpen g)] :
    Algebra.FiniteType ℂ (Localization.Away g) := by
  let _ : Algebra ℂ Γ(Y, Y.basicOpen g) := (rho f (Y.basicOpen g)).toAlgebra
  have hS : Algebra.FiniteType ℂ Γ(Y, Y.basicOpen g) := rho_finiteType hW
  have : IsScalarTower ℂ Γ(Y, U) Γ(Y, Y.basicOpen g) := .of_algebraMap_eq fun c => by
    rw [hA]
    exact (rho_res (Y.basicOpen_le g) c).symm
  exact Algebra.FiniteType.equiv hS
    ((IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Γ(Y, Y.basicOpen g)).restrictScalars ℂ).symm
end UniformisedCompactification.ChartZariskiMainTheorem
namespace UniformisedCompactification
open ChartZariskiMainTheorem
theorem tQA : ZariskiMainTheoremChart := by
  intro Y _ f n hsm U M r hfin
  have hs : Smooth f := SmoothOfRelativeDimension.smooth n f
  have hlf : LocallyOfFiniteType f := inferInstance
  have hred : AlgebraicGeometry.IsReduced Y := isReduced_of_smooth hs
  let alg : Algebra ℂ Γ(Y, U) := (sectionsStructureHom f U).toAlgebra
  obtain ⟨G, hm, hl, ha, hc⟩ := stage_one U r hfin
  have hft : Algebra.FiniteType ℂ (Algebra.adjoin ℂ (Set.range r)) :=
    (Subalgebra.fg_iff_finiteType _).1 ⟨(Set.finite_range r).toFinset, by simp⟩
  have hint : ∀ x, (polyHom f U r).IsIntegralElem x → IsIntegral (Algebra.adjoin ℂ (Set.range r)) x :=
    fun x h => int_adj r x h
  have hmem : ∀ g ∈ G, IsIntegral (Algebra.adjoin ℂ (Set.range r)) g := fun g hg => hint g (hm g hg)
  have hloc : ∀ g ∈ G, ∀ y, ∃ N : ℕ, IsIntegral (Algebra.adjoin ℂ (Set.range r)) (g ^ N * y) := fun g hg y => by
    obtain ⟨k, d, hd, e⟩ := hl g hg y
    exact ⟨k, e ▸ hint d hd⟩
  have hinj : ∀ y : Γ(Y, U), (∀ g ∈ G, g * y = 0) → y = 0 := fun y hy => by
    refine ext_ev (f := f) fun z hz => ?_
    have h1 : z.1 (IsLocalRing.closedPoint ℂ) ∈ (⨆ g ∈ G, Y.basicOpen g) := hc.symm ▸ (in_iff z U).1 hz
    simp only [Opens.mem_iSup] at h1
    obtain ⟨g, hg, h2⟩ := h1
    have h3 := (in_basicOpen g hz).1 ((in_iff z _).2 h2)
    have h4 := ev_mul g y hz
    rw [hy g hg, ev_zero] at h4
    rw [ev_zero]
    exact (mul_eq_zero.1 h4.symm).resolve_left h3
  have hU : IsCompact (U : Set Y) := isCompact_iff_compactSpace.2 (compact_open (f := f) U)
  have hq : IsQuasiSeparated (U : Set Y) := IsQuasiSeparated.of_quasiSeparatedSpace _
  have hlz : ∀ g : Γ(Y, U), IsLocalization.Away g Γ(Y, Y.basicOpen g) := fun g =>
    isLocalization_basicOpen_of_qcqs hU hq g
  have hft' : ∀ g ∈ G, Algebra.FiniteType ℂ (Localization.Away g) := fun g hg =>
    have := hlz g
    finiteType_localization_away (f := f) g (ha g hg) rfl
  refine ⟨G, ⟨inferInstance, fin_main _ G hmem hloc hinj hft', hmem, hloc, hinj, ?_⟩, ha, hc⟩
  intro p hp
  have hB : _root_.IsReduced (integralClosureAdjoin r) := isReduced_of_injective (integralClosureAdjoin r).val Subtype.val_injective
  have hS : {b : integralClosureAdjoin r | b.1 ∈ G}.Finite := G.finite_toSet.preimage Subtype.val_injective.injOn
  obtain ⟨g, hgS, hgp⟩ := exists_not_mem hp {b : integralClosureAdjoin r | b.1 ∈ G} hS (fun y hy => Subtype.ext (hinj y.1 fun g hg =>
    congrArg Subtype.val (hy ⟨g, hmem g hg⟩ hg)))
  have : IsLocalization.Away ((integralClosureAdjoin r).val.toRingHom g) Γ(Y, Y.basicOpen g.1) := hlz g.1
  have hl' := away_sub (S := Γ(Y, Y.basicOpen g.1)) (integralClosureAdjoin r).val.toRingHom Subtype.val_injective g (fun y => by
    obtain ⟨N, hN⟩ := hloc g.1 hgS y
    exact ⟨N, ⟨_, hN⟩, rfl⟩)
  exact dim_chart (B := integralClosureAdjoin r) hsm (ha g.1 hgS)
    ((algebraMap Γ(Y, U) Γ(Y, Y.basicOpen g.1)).comp (integralClosureAdjoin r).val.toRingHom)
    (fun c => rho_res (Y.basicOpen_le g.1) c) g hl' p hp hgp
end UniformisedCompactification
end
end
