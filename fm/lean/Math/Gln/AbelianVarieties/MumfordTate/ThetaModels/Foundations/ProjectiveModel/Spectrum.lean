import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.TotallySplit
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ProjectiveModel.Basic

section

namespace Abc.ProjectiveModel

open MvPolynomial
variable {α β J κ : Type} [Finite J] [Finite κ] {ι : J → Type} [∀ j, Finite (ι j)]
section
variable {A B Ω σ M : Type}

noncomputable def mapCoefficients [CommRing A] [CommRing B] (l : A → B) (p : MvPolynomial σ A) :
    MvPolynomial σ B := ∑ m ∈ p.support, monomial m (l (p.coeff m))

theorem isWeightedHomogeneous_mapCoeff [CommRing A] [CommRing B] [AddCommMonoid M] (l : A →
    B) {p : MvPolynomial σ A}
    {w : σ → M} {d : M} (h : IsWeightedHomogeneous w p d) :
      IsWeightedHomogeneous w (mapCoefficients l p) d :=
  IsWeightedHomogeneous.sum _ _ _ fun _ hm =>
    isWeightedHomogeneous_monomial _ _ _ (h (mem_support_iff.1 hm))

theorem eval₂_mapCoeff [CommRing A] [CommRing B] [CommRing Ω] (l : A → B) (e : B →+* Ω) (x : σ → Ω)
    (p : MvPolynomial σ A) : eval₂ e x (mapCoefficients l p) =
      ∑ m ∈ p.support, e (l (p.coeff m)) * ∏ s ∈ m.support, x s ^ m s := by
  simp only [mapCoefficients, eval₂_sum, eval₂_monomial, Finsupp.prod]

theorem eval₂_smul_of_multihomogeneous [CommRing A] [Field Ω] (e : A →+* Ω) {J : Type} {ι : J →
    Type}
    {p : MvPolynomial (Σ j, ι j) A} {d : J →₀ ℕ}
    (h : IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) p d)
    {x x' : ∀ j, ι j → Ω} {c : J → Ω} (hc : ∀ j, x' j = c j • x j) :
    eval₂ e (fun s => x' s.1 s.2) p =
      (d.prod fun j n => c j ^ n) * eval₂ e (fun s => x s.1 s.2) p := by
  have key : ∀ m : (Σ j, ι j) →₀ ℕ, ((Finsupp.weight (fun s : Σ j, ι j => Finsupp.single s.1 1)
      m).prod fun j n => c j ^ n) = m.prod fun s n => c s.1 ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b]
    | single s n => simp [Finsupp.weight_single]
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← h (mem_support_iff.1 hm), key, mul_left_comm, Finsupp.prod, ← Finset.prod_mul_distrib]
  simp only [hc, Pi.smul_apply, smul_eq_mul, mul_pow]

theorem finsupp_prod_pow_ne_zero [Field Ω] {J : Type} (d : J →₀ ℕ) {c : J → Ω} (h : ∀ j, c j ≠ 0) :
    (d.prod fun j n => c j ^ n) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h j)

end

end Abc.ProjectiveModel

section
open Abc.Galois
namespace Abc.ProjectiveModel

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
section

theorem nonempty_gradedAlgebra_of_homogeneous_ker {K A ι : Type} [Field K] [CommRing A]
    [Algebra K A]
    {π : MvPolynomial ι K →ₐ[K] A} (hπ : Function.Surjective π)
    (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) :
    Nonempty (GradedAlgebra fun n => (homogeneousSubmodule ι K n).map π.toLinearMap) := by
  classical
  have h : DirectSum.IsInternal fun n => (homogeneousSubmodule ι K n).map π.toLinearMap := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => DFinsupp.ext fun m => Subtype.ext ?_,
      fun a => ?_⟩
    · choose p hp e using fun n => (z n).2
      by_contra c
      have h1 := hk (∑ n ∈ DFinsupp.support z, p n) m (by
        rw [map_sum, ← hz, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
        exact Finset.sum_congr rfl fun n _ => e n)
      simp only [map_sum, fun n => homogeneousComponent_of_mem (m := m) (hp n), apply_ite π,
        map_zero, Finset.sum_ite_eq] at h1
      rw [ite_eq_left (DFinsupp.mem_support_iff.2 fun k => c (congrArg _ k))] at h1
      exact c ((e m).symm.trans h1)
    · obtain ⟨p, rfl⟩ := hπ a
      refine ⟨∑ n ∈ Finset.range (p.totalDegree + 1), DirectSum.of _ n
        ⟨_, _, homogeneousComponent_mem n p, rfl⟩, ?_⟩
      rw [map_sum, ← congrArg π (sum_homogeneousComponent p), map_sum]
      exact Finset.sum_congr rfl fun n _ => DirectSum.coeAddMonoidHom_of _ _ _
  exact ⟨{ h.chooseDecomposition with
    one_mem := ⟨1, isHomogeneous_one ι K, map_one π⟩
    mul_mem := fun _ _ _ _ ⟨p, hp, e⟩ ⟨q, hq, e'⟩ =>
      ⟨p * q, IsHomogeneous.mul hp hq, e ▸ e' ▸ map_mul π p q⟩ }⟩

end

end Abc.ProjectiveModel

end

section
open Abc.Galois
namespace Abc.ProjectiveModel

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : AlgNumbers →+* ℂ}
    {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ →
    ℂ}
  {K F : AlgNumberField}
section
open Filter Topology

theorem weightedHomogeneous_eval_character_mul {A Ω σ M : Type} [CommRing A] [CommRing Ω]
    [AddCommMonoid M] (e : A →+* Ω)
    {w : σ → M} (φ : Multiplicative M →* Ω) (x : σ → Ω) {p : MvPolynomial σ A} {d : M}
    (h : IsWeightedHomogeneous w p d) :
    eval₂ e (fun s => φ (.ofAdd (w s)) * x s) p = φ (.ofAdd d) * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← h (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, ofAdd_sum, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ofAdd_nsmul, map_pow]
  ring

noncomputable def powerProduct {J Ω : Type} [CommRing Ω] (c : J → Ω) :
    Multiplicative (J →₀ ℕ) →* Ω where
  toFun d := d.toAdd.prod fun j n => c j ^ n
  map_one' := rfl
  map_mul' _ _ := Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem exists_factor_multihomogeneous_eval_mul {A Ω J : Type} {ι : J → Type} [CommRing A] [Field Ω]
    (e : A →+* Ω) {c : J → Ω}
    (hc : ∀ j, c j ≠ 0) (d : J →₀ ℕ) : ∃ t : Ω, t ≠ 0 ∧ ∀ (x : (Σ j, ι j) → Ω)
      (p : MvPolynomial (Σ j, ι j) A),
      IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) p d →
      eval₂ e (fun s => c s.1 * x s) p = t * eval₂ e x p :=
  ⟨powerProduct c (.ofAdd d), Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hc j),
    fun x p h => by
    rw [← weightedHomogeneous_eval_character_mul e (powerProduct c) x h]
    congr 1
    funext s
    exact congrArg (· * x s) ((Finsupp.prod_single_index (h := fun j n => c j ^ n)
      (pow_zero _)).trans (pow_one _)).symm⟩

theorem homogeneous_eval_smul_of_ringHom {A Ω σ : Type} [CommRing A] [CommRing Ω] (e : A →+* Ω)
    (c : Ω) (x : σ → Ω)
    {p : MvPolynomial σ A} {d : ℕ} (h : p.IsHomogeneous d) :
    eval₂ e (c • x) p = c ^ d * eval₂ e x p := by
  have := weightedHomogeneous_eval_character_mul e (powersHom Ω c) x h
  simp only [powersHom_apply, toAdd_ofAdd, Pi.one_apply, pow_one] at this
  exact this

theorem eval_ringHom_comp_eq_map_eval {A Ω σ : Type} [CommRing A] [CommRing Ω] (e : A →+* Ω)
    (x : σ → A)
    (p : MvPolynomial σ A) : eval₂ e (fun s => e (x s)) p = e (eval x p) :=
  (eval₂_comp_left e (RingHom.id _) x p).symm

theorem exists_coefficient_parts_of_field_extension {A Ω σ : Type} [Field A] [Field Ω]
    (e : A →+* Ω) :
    ∃ (B : Type) (l : B → Ω →+ A) (π : B → MvPolynomial σ Ω → MvPolynomial σ A),
      (∀ b a x, l b (e a * x) = a * l b x) ∧ (∀ b p m, (π b p).coeff m = l b (p.coeff m)) ∧
      (∀ b p w, eval w (π b p) = l b (eval (fun s => e (w s)) p)) ∧
      ∀ p x, (∀ b, eval₂ e x (π b p) = 0) → eval x p = 0 := by
  classical
  let _ := e.toAlgebra
  let B := Module.Basis.ofVectorSpace A Ω
  have l1 : ∀ b a x, B.coord b (e a * x) = a * B.coord b x := fun b a x => by
    rw [← smul_eq_mul a, ← map_smul, Algebra.smul_def]; rfl
  refine ⟨_, fun b => (B.coord b).toAddMonoidHom,
    fun b p => ∑ m ∈ p.support, monomial m (B.coord b (p.coeff m)), l1, fun b p m => ?_,
    fun b p w => ?_, fun p x h => ?_⟩
  · simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with c
    · rfl
    · rw [not_not.1 c, map_zero]
  · rw [map_sum, eval_eq, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [eval_monomial, ← map_pow, ← map_prod]
    rw [mul_comm (p.coeff m), LinearMap.toAddMonoidHom_coe, l1, mul_comm]
    rfl
  · let S := p.support.biUnion fun m => (B.repr (p.coeff m)).support
    have k : ∀ m ∈ p.support, p.coeff m = ∑ b ∈ S, e (B.coord b (p.coeff m)) * B b := fun m hm => by
      conv_lhs => rw [← B.linearCombination_repr (p.coeff m), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
          (fun m => (B.repr (p.coeff m)).support) hm) (fun i a => a • B i) fun _ _ => zero_smul _ _]
      exact Finset.sum_congr rfl fun b _ => Algebra.smul_def _ _
    rw [eval_eq, Finset.sum_congr rfl fun m hm => by rw [k m hm, Finset.sum_mul], Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := congrArg (· * B b) (h b)
    simp only [eval₂_sum, eval₂_monomial, zero_mul, Finset.sum_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun m _ => mul_right_comm _ _ _

theorem continuous_eval_of_continuous_coordinates {A σ X : Type} [CommRing A] [TopologicalSpace X]
    (e : A →+* ℂ) {g : X → σ → ℂ}
    (hg : ∀ s, Continuous fun x => g x s) (p : MvPolynomial σ A) :
    Continuous fun x => eval₂ e (g x) p := by
  simp only [eval₂_eq]
  fun_prop

end

end Abc.ProjectiveModel

end

end

section

open Abc.AbelianVariety
namespace Abc.ProjectiveModel

open CategoryTheory AlgebraicGeometry Limits MvPolynomial HomogeneousLocalization
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} (j : Spec (.of S) ⟶ Y)
  [IsOpenImmersion j]

noncomputable def affineSection : S →+* Γ(Y, j ''ᵁ ⊤) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ (j.appIso ⊤).inv).hom

theorem surjective_imageSections : Function.Surjective (affineSection j) :=
  (ConcreteCategory.bijective_of_isIso _).2

theorem specMap_comp_value_imageSections (φ : S →+* R) : ⊤ ≤ (specMorphism φ ≫ j) ⁻¹ᵁ (j ''ᵁ ⊤) ∧
    ∀ a, sectionValue (specMorphism φ ≫ j) (j ''ᵁ ⊤) (affineSection j a) = φ a := by
  have h : ⊤ ≤ j ⁻¹ᵁ (j ''ᵁ ⊤) := (j.preimage_image_eq ⊤).ge
  have h' : ⊤ ≤ (specMorphism φ ≫ j) ⁻¹ᵁ (j ''ᵁ ⊤) := fun x _ => h (Set.mem_univ (specMorphism φ x))
  refine ⟨h', fun a => ?_⟩
  rw [sectionValue, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (specMorphism φ) j _ ⊤ ⊤ h le_rfl]
  refine (congrArg (fun f => f.hom (j.appLE _ ⊤ h (affineSection j a)))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))).trans ?_
  rw [← Scheme.Hom.appIso_hom']
  simp [affineSection]

theorem exists_eq_specMap_comp {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ (j ''ᵁ ⊤)) :
    ∃ φ : S →+* R, P = specMorphism φ ≫ j := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift j P (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, -, e⟩ := h (Set.mem_univ x)
    exact ⟨y, e⟩))
  exact ⟨φ.hom, (IsOpenImmersion.lift_fac j P _).symm.trans (congrArg (· ≫ j) hφ.symm)⟩

private theorem basicOpen_imageSections (a : S) :
    Y.basicOpen (affineSection j a) = j ''ᵁ PrimeSpectrum.basicOpen a := by
  rw [← basicOpen_eq_of_affine (R := .of S), Scheme.image_basicOpen]
  rfl

theorem eval₂_smul_of_isHomogeneous_degree {ι : Type} {Q : MvPolynomial ι S} {l : ℕ}
    (h : Q.IsHomogeneous l) (e : S →+* R)
    (c : R) (v : ι → R) : eval₂ e (c • v) Q = c ^ l * eval₂ e v Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h.degree_eq_sum_deg_support hd]
  ring

end

private theorem geometricallyIntegral_comp_of_isOpenImmersion {F : Type} [Field F]
    {V Y : Scheme.{0}}
    (v : V ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsOpenImmersion v] [Nonempty V] [GeometricallyIntegral s] : GeometricallyIntegral (v ≫ s) := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : IsIntegral (pullback s y) :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral K y
  have : Surjective y := ⟨fun x => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Surjective a := MorphismProperty.of_isPullback h.flip ‹_›
  have : Nonempty Z := a.surjective.nonempty
  exact isIntegral_of_isOpenImmersion (h.isoPullback.hom ≫
    (pullbackRightPullbackFstIso s y v).inv ≫ pullback.snd v (pullback.fst s y))

variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A] (𝒜 : ℕ →
    Submodule K A) [GradedAlgebra 𝒜]

private theorem pow_mul_algebraMap_away_mk {f : A} (hf : f ∈ 𝒜 1) (n : ℕ) (a : A) (ha) :
    algebraMap A (Localization.Away f) f ^ n *
      algebraMap _ (Localization.Away f) (Away.mk 𝒜 hf n a ha) = algebraMap A _ a := by
  rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk', ← map_pow]
  exact IsLocalization.mk'_spec' _ a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)

noncomputable def awayConstant (f : A) : K →+* Away 𝒜 f :=
  (fromZeroRingHom 𝒜 _).comp (algebraMap K (𝒜 0))

private theorem algebraMap_comp_awayConstants (f : A) :
    (algebraMap _ (Localization.Away f)).comp (awayConstant 𝒜 f) =
    (algebraMap A _).comp (algebraMap K A) :=
  RingHom.ext fun _ => Localization.mk_one_eq_algebraMap _

noncomputable def projOver : Over (Spec (.of K)) :=
  Over.mk (Proj.toSpecZero 𝒜 ≫ specMorphism (algebraMap K (𝒜 0)))

section
variable {𝒜} {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m)

noncomputable def awayChart : Spec (.of (Away 𝒜 f)) ⟶ (projOver 𝒜).left := Proj.awayι 𝒜 f hf hm

instance : IsOpenImmersion (awayChart hf hm) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι 𝒜 f hf hm))

private theorem image_top_awayChart : awayChart hf hm ''ᵁ ⊤ = Proj.basicOpen 𝒜 f :=
  (Scheme.Hom.image_top_eq_opensRange _).trans (Proj.opensRange_awayι 𝒜 f hf hm)

private theorem awayChart_comp_hom :
    awayChart hf hm ≫ (projOver 𝒜).hom = specMorphism (awayConstant 𝒜 f) :=
  (Proj.awayι_toSpecZero_assoc 𝒜 f hf hm _).trans (Spec.map_comp _ _).symm

private theorem specMap_awayMap_comp_awayChart {R : Type} [CommRing R] {g x : A} {n : ℕ}
    (hg : g ∈ 𝒜 n)
    (hx : x = f * g)
    (h : x ∈ 𝒜 (m + n)) (h' : 0 < m + n) (φ : Away 𝒜 x →+* R) :
    specMorphism (φ.comp (awayMap 𝒜 hg hx)) ≫ awayChart hf hm = specMorphism φ ≫ awayChart h
      h' := by
  rw [specMorphism, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact congrArg _ (Proj.SpecMap_awayMap_awayι 𝒜 hf hm hg hx)

private theorem exists_ringHom_of_mem_awayChart {R : Type} [CommRing R] {e : K →+* R}
    {P : specOverBase e ⟶ projOver 𝒜}
    (h : ⊤ ≤ P.left ⁻¹ᵁ (awayChart hf hm ''ᵁ ⊤)) :
      ∃ φ : Away 𝒜 f →+* R, φ.comp (awayConstant 𝒜 f) = e ∧
      ∀ a, sectionValue P.left (awayChart hf hm ''ᵁ ⊤) (affineSection _ a) = φ a := by
  obtain ⟨φ, hφ⟩ := exists_eq_specMap_comp _ h
  refine ⟨φ, congrArg CommRingCat.Hom.hom (Spec.map_injective (Eq.trans ?_ (Over.w P))),
    fun a => hφ ▸ (specMap_comp_value_imageSections _ φ).2 a⟩
  refine Eq.trans ?_ (congrArg (· ≫ (projOver 𝒜).hom) hφ.symm)
  rw [Category.assoc, awayChart_comp_hom, ← Spec.map_comp]
  rfl

end

theorem geometricallyIntegral_proj [IsDomain A] [GeometricallyIntegral
    (specMorphism (algebraMap K A))] {f : A}
    (hf : f ∈ 𝒜 1) (f0 : f ≠ 0) : GeometricallyIntegral (projOver 𝒜).hom := by
  have inj : ∀ g : A, Function.Injective (algebraMap (Away 𝒜 g) (Localization.Away g)) :=
    fun g => val_injective _
  have : AlgebraicGeometry.IsReduced (projOver 𝒜).left := by
    have : ∀ i, IsReduced ((Proj.affineOpenCover 𝒜).openCover.X i) := fun i =>
      have := isReduced_of_injective _ (inj i.2.1)
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Away 𝒜 i.2.1))))
    exact IsReduced.of_openCover _ (Proj.affineOpenCover 𝒜).openCover
  have : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors f0)
  have : IsDominant (specMorphism (algebraMap (Away 𝒜 f) (Localization.Away f))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 (inj f)).trans_le bot_le)⟩
  have : IsDominant (awayChart hf one_pos) := by
    let η : ProjectiveSpectrum 𝒜 := ⟨⊥, Ideal.isPrime_bot, fun h => f0 (h (show f ∈
      HomogeneousIdeal.irrelevant 𝒜 from DirectSum.decompose_of_mem_ne 𝒜 hf one_ne_zero))⟩
    refine ⟨fun x => closure_mono (s := {η}) (Set.singleton_subset_iff.2 ?_)
      ((ProjectiveSpectrum.le_iff_mem_closure 𝒜 η x).1 (bot_le (a := x.asHomogeneousIdeal)))⟩
    exact (Proj.opensRange_awayι 𝒜 f hf one_pos).ge (show η ∈ Proj.basicOpen 𝒜 f from f0)
  let u := specMorphism (algebraMap (Away 𝒜 f) (Localization.Away f)) ≫ awayChart hf one_pos
  have : QuasiSeparatedSpace (projOver 𝒜).left := inferInstanceAs (QuasiSeparatedSpace (Proj 𝒜))
  have := IsSchemeTheoreticallyDominant.of_isDominant u
  have : GeometricallyIntegral (u ≫ (projOver 𝒜).hom) := by
    rw [Category.assoc, awayChart_comp_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      algebraMap_comp_awayConstants,
      CommRingCat.ofHom_comp, Spec.map_comp]
    exact geometricallyIntegral_comp_of_isOpenImmersion _ _
  exact geometricallyIntegral_of_isSchemeTheoreticallyDominant u _

variable {𝒜} {π : MvPolynomial ι K →ₐ[K] A}
  (h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι K, p.IsHomogeneous n ∧ π p = a)
include h

omit [GradedAlgebra 𝒜] in
theorem variable_mem_degree_one (i : ι) : π (X i) ∈ 𝒜 1 := (h _ _).2 ⟨_, isHomogeneous_X K i, rfl⟩

private theorem eval₂_ratios_eq_away_mk (j : ι) {p : MvPolynomial ι K} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (ha) :
    eval₂ (awayConstant 𝒜 _) (fun i => Away.isLocalizationElem (variable_mem_degree_one h j)
      (variable_mem_degree_one h i)) p =
      Away.mk 𝒜 (variable_mem_degree_one h j) n (π p) ha := by
  refine val_injective _ ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (π (X j)))
    (π (X j))).pow n |>.mul_left_cancel ?_)
  refine Eq.trans ?_ (pow_mul_algebraMap_away_mk 𝒜 (variable_mem_degree_one h j) n _ ha).symm
  rw [← HomogeneousLocalization.algebraMap_apply, eval₂_comp_left,
    ← eval₂_smul_of_isHomogeneous_degree hp, algebraMap_comp_awayConstants,
    show π p = eval₂ (algebraMap K A) (π ∘ X) p from AlgHom.congr_fun (aeval_unique π) p,
    eval₂_comp_left]
  congr 1
  funext i
  exact (pow_mul_algebraMap_away_mk 𝒜 (variable_mem_degree_one h j) 1 (π (X i) ^ 1) _).trans
    (congrArg _ (pow_one _)) |>
    (congrArg (· * _) (pow_one _).symm).trans

theorem isProper_proj_of_surjective [Finite ι] (hπ : Function.Surjective π) :
    IsProper (projOver 𝒜).hom := by
  have : Algebra.FiniteType K A := .of_surjective π hπ
  have : IsScalarTower K (𝒜 0) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) A := .of_restrictScalars_finiteType K _ _
  have : IsClosedImmersion (specMorphism (algebraMap K (𝒜 0))) :=
    IsClosedImmersion.spec_of_surjective _ fun a => by
      obtain ⟨p, hp, e⟩ := (h _ _).1 a.2
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      exact ⟨_, Subtype.ext ((π.commutes _).symm.trans ((congrArg π hp.symm).trans e))⟩
  have : IsProper (Proj.toSpecZero 𝒜) := inferInstance
  exact inferInstanceAs (IsProper (Proj.toSpecZero 𝒜 ≫ _))

noncomputable def projCoordinates (hπ : Function.Surjective π) :
    ProjectiveCharts (projOver 𝒜) ι where
  U j := awayChart (variable_mem_degree_one h j) one_pos ''ᵁ ⊤
  t j i := affineSection _ (Away.isLocalizationElem (variable_mem_degree_one h j)
    (variable_mem_degree_one h i))
  aff j := (isAffineOpen_top _).image_of_isOpenImmersion _
  cover := by
    simp only [image_top_awayChart]
    refine Proj.iSup_basicOpen_eq_top' 𝒜 _ (fun i => ⟨1, variable_mem_degree_one h i⟩)
      (eq_top_iff.2 fun a _ => ?_)
    obtain ⟨p, rfl⟩ := hπ a
    induction p using MvPolynomial.induction_on with
    | C a => exact (π.commutes a).symm ▸ Subalgebra.algebraMap_mem _ (algebraMap K (𝒜 0) a)
    | add p q hp hq => exact map_add π p q ▸ add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact map_mul π p _ ▸ mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)
  one j := by
    rw [← map_one (affineSection _)]
    exact congrArg _ (val_injective _ ((Localization.mk_self
      (⟨_, 1, rfl⟩ : Submonoid.powers (π (X j)))).trans val_one.symm))
  inf i j := by
    refine Eq.trans ?_ (basicOpen_imageSections _ _).symm
    rw [← Proj.awayι_preimage_basicOpen 𝒜 _ one_pos _ one_pos,
      image_top_awayChart (variable_mem_degree_one h i),
      Scheme.Hom.image_top_eq_opensRange]
    exact (Scheme.Hom.image_preimage_eq_opensRange_inf _ _).symm
  mul R _ P i j k hi hj := by
    have m := SetLike.mul_mem_graded (variable_mem_degree_one h j) (variable_mem_degree_one h i)
    obtain ⟨φ, rfl⟩ := exists_eq_specMap_comp (awayChart m two_pos) (P := P) (by
      rw [image_top_awayChart] at hi hj ⊢
      rw [Proj.basicOpen_mul]
      exact fun x hx => ⟨hj hx, hi hx⟩)
    have k₁ := (specMap_comp_value_imageSections (awayChart (variable_mem_degree_one h j) one_pos)
      (φ.comp (awayMap 𝒜 (variable_mem_degree_one h i) rfl))).2
    have k₂ := (specMap_comp_value_imageSections (awayChart (variable_mem_degree_one h i) one_pos)
      (φ.comp (awayMap 𝒜 (variable_mem_degree_one h j) (mul_comm _ _)))).2
    rw [specMap_awayMap_comp_awayChart _ _ _ _ m two_pos] at k₁ k₂
    refine (k₁ _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (k₁ _) (k₂ _)).symm)
    simp only [RingHom.comp_apply, ← map_mul φ, awayMap_mk]
    refine congrArg _ (val_injective _ ?_)
    simp only [val_mul, Away.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp; ring⟩
  gen j s := by
    obtain ⟨z, rfl⟩ := surjective_imageSections _ s
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (variable_mem_degree_one h j) z
    obtain ⟨p, hp, rfl⟩ := (h n a).1 (by simpa using ha)
    refine ⟨p, fun R _ e P hP => ?_⟩
    obtain ⟨φ, rfl, k⟩ := exists_ringHom_of_mem_awayChart _ _ hP
    refine (k _).trans ?_
    rw [← eval₂_ratios_eq_away_mk h j hp, eval₂_comp_left]
    exact congrArg (eval₂ _ · p) (funext fun i => (k _).symm)

theorem exists_proj_point_iff (hπ : Function.Surjective π)
    (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) {R : Type} [CommRing R] (e : K →+* R)
    {y : ι → R} (hy : ∃ j, IsUnit (y j)) :
      (∃ P : specOverBase e ⟶ projOver 𝒜, (projCoordinates h hπ).HoldsAt P.left y) ↔
      ∀ (p : MvPolynomial ι K) d, p.IsHomogeneous d → π p = 0 → eval₂ e y p = 0 := by
  constructor
  · rintro ⟨P, j, hP, -, e1⟩ p d hp h0
    obtain ⟨φ, rfl, k⟩ := exists_ringHom_of_mem_awayChart _ _ hP
    rw [show y = y j • φ ∘ fun i => Away.isLocalizationElem (variable_mem_degree_one h j)
      (variable_mem_degree_one h i) from
      funext fun i => (e1 i).trans (congrArg _ (k _)), eval₂_smul_of_isHomogeneous_degree hp,
        ← eval₂_comp_left,
      eval₂_ratios_eq_away_mk h j hp (h0 ▸ zero_mem _),
        show Away.mk _ _ _ _ _ = 0 from val_injective _ (by
        simp [h0, Localization.mk_zero]), map_zero, mul_zero]
  · intro H
    obtain ⟨j, hj⟩ := hy
    let ψ : A →+* R := π.toRingHom.liftOfSurjective hπ ⟨eval₂Hom e y, fun p hp => by
      rw [RingHom.mem_ker, ← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun n _ => H _ n (homogeneousComponent_isHomogeneous n p)
        (hk p n hp)⟩
    have hψ : ∀ p, ψ (π p) = eval₂ e y p := RingHom.liftOfSurjective_comp_apply _ _ _
    have u : IsUnit (ψ (π (X j))) := by rwa [hψ, eval₂_X]
    let l := IsLocalization.Away.lift (S := Localization.Away (π (X j))) _ u
    let φ := l.comp (algebraMap (Away 𝒜 (π (X j))) _)
    have k := specMap_comp_value_imageSections (awayChart (variable_mem_degree_one h j) one_pos) φ
    refine ⟨Over.homMk (specMorphism φ ≫ awayChart (variable_mem_degree_one h j) one_pos) ?_, j,
      k.1, hj,
      fun i => Eq.trans ?_ (congrArg _ (k.2 _).symm)⟩
    · refine (Category.assoc _ _ _).trans ?_
      rw [awayChart_comp_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc,
        algebraMap_comp_awayConstants,
        ← RingHom.comp_assoc, IsLocalization.Away.lift_comp]
      exact congrArg specMorphism (RingHom.ext fun a =>
        (congrArg ψ (π.commutes a).symm).trans ((hψ _).trans (eval₂_C _ _ _)))
    · have := congrArg l (pow_mul_algebraMap_away_mk 𝒜 (variable_mem_degree_one h j) 1 (π (X i) ^ 1)
        (by simpa using variable_mem_degree_one h i))
      simp only [map_mul, pow_one, l, IsLocalization.Away.lift_eq, hψ, eval₂_X] at this
      simpa [φ, l, Away.isLocalizationElem] using this.symm

end Abc.ProjectiveModel

end
