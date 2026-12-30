import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CharacterDensity
open C C.Mix IsLocalRing Iwasawa
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {W G H : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]

variable (p) in
structure Ext : Type 1 where
  R : Type
  [ring : CommRing R] [dom : IsDomain R] [zp : Algebra ℤ_[p] R] [alg : Algebra R (𝕌 p)] [cnl : CA.IsCNL R] [pc : PComplete p R] [coef : Mix.Coef p R]

attribute [instance] Ext.ring Ext.dom Ext.zp Ext.alg Ext.cnl Ext.pc Ext.coef

def Ext.set (E : Ext p) : Set (𝕌 p) := .range (algebraMap E.R _)

theorem ext_of {R : Type} [CommRing R] [IsDedekindDomain R] (f : W →+* R) (fin : f.Finite) (i : R →+* 𝕌 p) (inj : Function.Injective i)
    (e : ∀ a, i (f a) = algebraMap W _ a) : ∃ E : Ext p, ∀ x, i x ∈ E.set := by
  have := CA.isCNL_of_finite_of_isDomain f fin
  have le : ∀ a, ‖i a‖ ≤ 1 := fun a => (Valuation.integer.integers (NormedField.valuation (K := 𝕌 p))).mem_of_integral (x := i a) (by
    let _ := f.toAlgebra
    exact IsIntegral.map_of_comp_eq ((algebraMap W (𝕌 p)).codRestrict (NormedField.valuation (K := 𝕌 p)).integer Mix.Coef.le) i
      (RingHom.ext fun a => (e a).symm) (fin.to_isIntegral a))
  have lt : ∀ a, (p : R) ∣ a → ‖i a‖ < 1 := by
    rintro _ ⟨b, rfl⟩
    rw [map_mul, norm_mul, ← map_natCast f, e]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (Mix.Coef.lt _ (PComplete.mem_maximalIdeal p W)) (le b)
  have mem : (p : R) ∈ maximalIdeal R := fun u => by simpa using lt 1 u.dvd
  have := i.charZero
  have p0 : (p : R) ≠ 0 := NeZero.ne _
  have dvr : IsDiscreteValuationRing R := ((IsDiscreteValuationRing.TFAE R fun h => p0 (by rwa [isField_iff_maximalIdeal_eq.1 h] at mem)).out 1 3).2 ‹IsDedekindDomain R›
  have := PComplete.of_mem _ mem
  let _ := (f.comp (algebraMap ℤ_[p] W)).toAlgebra
  let _ := i.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective R (𝕌 p)).2 inj
  have : Mix.Coef p R := ⟨dvr, le, fun a (m : a ∈ maximalIdeal R) => by
    obtain ⟨π, irr⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible p0 irr
    rw [irr.maximalIdeal_eq, Ideal.mem_span_singleton] at m
    exact lt_of_pow_lt_pow_left₀ (a := ‖i a‖) n zero_le_one (by simpa using lt _ (h.dvd.trans (pow_dvd_pow_of_dvd m n))), fun a => (e _).trans (Mix.Coef.zp a)⟩
  exact ⟨⟨R⟩, fun x => ⟨x, rfl⟩⟩

theorem exists_ext {A : Type} [CommRing A] [IsDomain A] [Algebra W A] (fin : Module.Finite W A) (i : A →ₐ[W] 𝕌 p) (inj : Function.Injective i) :
    ∃ E : Ext p, ∀ x, i x ∈ E.set := by
  have := Mix.Coef.dvr p (W := W)
  have := (algebraMap W (𝕌 p)).charZero
  have := (faithfulSMul_iff_algebraMap_injective W A).2 fun a b e => FaithfulSMul.algebraMap_injective W (𝕌 p) (by rw [← i.commutes, e, i.commutes])
  let _ := FractionRing.liftAlgebra W (FractionRing A)
  have := integralClosure.isDedekindDomain W (FractionRing W) (FractionRing A)
  obtain ⟨j, hj⟩ : ∃ j : FractionRing A →ₐ[W] 𝕌 p, ∀ x, j (algebraMap A _ x) = i x := ⟨IsFractionRing.liftAlgHom inj, by simp⟩
  exact (ext_of (algebraMap W (integralClosure W (FractionRing A))) (RingHom.finite_algebraMap.2 (IsIntegralClosure.finite W (FractionRing W) (FractionRing A) _))
    (j.comp (Subalgebra.val _)).toRingHom (j.toRingHom.injective.comp Subtype.val_injective) j.commutes).imp fun E h x =>
    hj x ▸ h ⟨algebraMap A _ x, (IsIntegral.of_finite W x).algebraMap⟩

variable (W) in
theorem exists_values (χ : G →ₜ* (Qp p)ˣ) : ∃ A : Subalgebra W (𝕌 p), Module.Finite W A ∧ ∀ g, emb (χ g).1 ∈ A := by
  obtain ⟨s, fin, d⟩ : ∃ s : Set G, s.Finite ∧ Dense (Submonoid.closure s : Set G) := by
    obtain ⟨s, d⟩ := IsFiniteZpModule.fg (G := G)
    exact ⟨_, s.finite_toSet.union s.finite_toSet.inv, by rwa [← Subgroup.closure_toSubmonoid]⟩
  have int := fun g => PointsOnArcs.isIntegral_of_norm_le (Chars.norm_eq_one χ g).le
  have zp : ∀ a, algebraMap W (𝕌 p) (algebraMap ℤ_[p] W a) = emb (algebraMap _ (Qp p) a) := Mix.Coef.zp
  refine ⟨Algebra.adjoin W ((fun g => emb (χ g).1) '' s), Algebra.finite_adjoin_of_finite_of_isIntegral (fin.image _)
    (Set.forall_mem_image.2 fun g _ => (int g).map_of_comp_eq _ emb (RingHom.ext zp)), fun g => ?_⟩
  have : ContinuousSMul ℤ_[p] (Qp p) := continuousSMul_of_algebraMap _ _ ((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val)
  have c := (Submodule.isCompact_of_fg (fg_adjoin_of_finite (fin.image fun g => (χ g).1) (Set.forall_mem_image.2 fun g _ => int g))).isClosed
  have : (χ g).1 ∈ Algebra.adjoin ℤ_[p] ((fun g => (χ g).1) '' s) := closure_minimal
    ((Submonoid.closure_le (s := s) (S := (Algebra.adjoin ℤ_[p] ((fun g => (χ g).1) '' s)).toSubmonoid.comap ((Units.coeHom _).comp χ.toMonoidHom))).2
      fun g m => Algebra.subset_adjoin ⟨g, m, rfl⟩) (c.preimage (Units.continuous_val.comp χ.continuous)) (d g)
  generalize (χ g).1 = z at this
  induction this using Algebra.adjoin_induction with
  | mem _ m => obtain ⟨g, m, rfl⟩ := m; exact Algebra.subset_adjoin ⟨g, m, rfl⟩
  | algebraMap a => rw [← zp]; exact Subalgebra.algebraMap_mem _ _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b

variable (p W) in
def large : Filter (Ext p) where
  sets := {s | ∃ A : Subalgebra W (𝕌 p), Module.Finite W A ∧ ∀ E : Ext p, ↑A ⊆ E.set → E ∈ s}
  univ_sets := ⟨⊥, inferInstance, by simp⟩
  sets_of_superset := fun ⟨x, a, h⟩ k => ⟨x, a, fun E b => k (h E b)⟩
  inter_sets := fun ⟨x, _, h⟩ ⟨y, _, k⟩ => ⟨x ⊔ y, Subalgebra.finite_sup x y, fun E l =>
    ⟨h E fun _ m => l (Algebra.mem_sup_left m), k E fun _ m => l (Algebra.mem_sup_right m)⟩⟩

instance : (large p W).NeBot := Filter.forall_mem_nonempty_iff_neBot.1 fun _ ⟨A, fin, h⟩ =>
  (exists_ext fin A.val Subtype.val_injective).imp fun E k => h E fun x m => k ⟨x, m⟩

variable (W)
theorem large_mem {z : Qp p} (h : ‖z‖ ≤ 1) : ∀ᶠ E in large p W, emb z ∈ E.set :=
  ⟨_, Algebra.finite_adjoin_simple_of_isIntegral ((PointsOnArcs.isIntegral_of_norm_le h).map_of_comp_eq (algebraMap ℤ_[p] W) emb (RingHom.ext Mix.Coef.zp)),
    fun _ l => l (Algebra.subset_adjoin rfl)⟩

def atPt (χ : G →ₜ* (Qp p)ˣ) : Iwasawa W G →ₐ[W] 𝕌 p := (PointsOnArcs.exists_pt W χ (Chars.norm_sub_one_lt χ)).choose

theorem atPt_of (χ : G →ₜ* (Qp p)ˣ) (g) : atPt W χ (of W g) = emb (χ g).1 := (PointsOnArcs.exists_pt W χ (Chars.norm_sub_one_lt χ)).choose_spec.1 g

variable {W}
theorem eq_atPt (χ : G →ₜ* (Qp p)ˣ) (f : Iwasawa W G →ₐ[W] 𝕌 p) (h : ∀ g, f (of W g) = emb (χ g).1) : f = atPt W χ :=
  (PointsOnArcs.exists_pt W χ (Chars.norm_sub_one_lt χ)).choose_spec.2.2 f h

theorem large_twist (θ : H →ₜ* (Qp p)ˣ) (q : H →ₜ* G) (x) : ∀ᶠ E in large p W, ∃ y, ∀ χ, atPt E.R χ y = atPt W (θ * χ.comp q) x := by
  obtain ⟨A, fin, m⟩ := exists_values W θ
  refine ⟨A, fin, fun E l => ?_⟩
  choose i hi using fun a => l (A.algebraMap_mem a)
  choose t ht using fun g => l (m g)
  have inj := FaithfulSMul.algebraMap_injective E.R (𝕌 p)
  obtain ⟨i, hi⟩ : ∃ i : W →+* E.R, ∀ a, algebraMap _ (𝕌 p) (i a) = algebraMap _ _ a := by
    refine ⟨⟨⟨⟨i, ?_⟩, ?_⟩, ?_, ?_⟩, hi⟩ <;> intros <;> apply inj <;> simp only [hi, map_one, map_mul, map_add, map_zero]
  obtain ⟨t, ht⟩ : ∃ t : H →* E.R, ∀ g, algebraMap _ (𝕌 p) (t g) = emb (θ g).1 := by
    refine ⟨⟨⟨t, ?_⟩, ?_⟩, ht⟩ <;> intros <;> apply inj <;> simp [ht]
  obtain ⟨F, a, b⟩ := exists_ringHom ((algebraMap _ (Iwasawa E.R G)).comp i) (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
    ((algebraMap _ _).toMonoidHom.comp t * (of E.R).comp q.toMonoidHom) fun g (u : IsUnit _) => by
      obtain ⟨b, e⟩ := (show IsUnit (t g - 1) by simpa using u.map (aug E.R G)).exists_right_inv
      have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ((PointsOnArcs.emb_sub _).trans_lt (Chars.norm_sub_one_lt θ g)) (Mix.Coef.le (p := p) b)
      rw [← norm_mul, ← ht, ← (algebraMap E.R (𝕌 p)).map_one, ← map_sub, ← map_mul, e] at this
      simp at this
  exact ⟨F x, fun χ => DFunLike.congr_fun (eq_atPt _ ⟨(atPt E.R χ).toRingHom.comp F, by simp [a, hi]⟩ fun g => by simp [b, ht, atPt_of]) x⟩

theorem eq_zero (χ : G →ₜ* (Qp p)ˣ) {x} (h : ∀ ξ, IsOfFinOrder ξ → atPt W (χ * ξ) x = 0) : x = 0 := by
  let _ : NormedAlgebra (Qp p) (𝕌 p) := { toAlgebra := emb.toAlgebra, norm_smul_le := fun a x => ((norm_mul (emb a) x).trans (by rw [PointsOnArcs.norm_emb])).le }
  have k : IsPoint (algebraMap W (𝕌 p)) := isPoint_of_norm Mix.Coef.le Mix.Coef.lt
  refine k.eq_zero (FaithfulSMul.algebraMap_injective _ _) χ fun ξ f => ?_
  rw [← h ξ f, ← eq_atPt (χ * ξ) ⟨k.evHom (χ * ξ), fun a => L.ev_algebraMap _ a _⟩ fun g => L.ev_of _ g _]; rfl

end ArtinSoluble.L.CharacterCase.CharacterDensity
