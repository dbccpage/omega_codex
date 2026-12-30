import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkRegularDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkRegular
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExtensionOverDiscreteValuationRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.UniqueFactorization
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.IsDomain
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalMaps.KrullIndeterminacyCodimensionOne
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalMaps.DomainValuationRingStalk
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.SmoothPreconnected
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.DescendMorphism
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.SmoothnessSpreading
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace DerivedPatching.SmoothSchemeStalks

theorem reg_spec (R : Type) [CommRing R] [IsDomain R] (h : IsField R ∨ IsDiscreteValuationRing R)
    (A : Type) [CommRing A] [Algebra R A] [Algebra.Smooth R A] (q : Ideal A) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact (RingHom.smooth_algebraMap).mpr inferInstance
  let x : PrimeSpectrum A := ⟨q, inferInstance⟩
  have hreg : IsRegularLocalRing ((Spec (.of A)).presheaf.stalk x) := by
    rcases h with h | h
    · let := h.toField
      exact Smooth.isRegularLocalRing_stalk (k := R) (f := Spec.map (CommRingCat.ofHom (algebraMap R A))) x
    · exact Smooth.isRegularLocalRing_stalk_of_isDiscreteValuationRing R
        (Spec.map (CommRingCat.ofHom (algebraMap R A))) x
  let k : Algebra A ((Spec (.of A)).presheaf.stalk x) := StructureSheaf.stalkAlgebra A x
  have : IsLocalization.AtPrime ((Spec (.of A)).presheaf.stalk x) q := StructureSheaf.IsLocalization.to_stalk (CommRingCat.of A) x
  exact hreg.of_ringEquiv (IsLocalization.algEquiv q.primeCompl _ (Localization.AtPrime q)).toRingEquiv

theorem cast_loc {A T : Type} [CommRing A] [CommRing T] [Algebra A T] {p₁ p₂ : Ideal A} [p₁.IsPrime] [p₂.IsPrime]
    (h : p₁ = p₂) (H : IsLocalization.AtPrime T p₁) : IsLocalization.AtPrime T p₂ := by
  subst h; exact H

theorem reg_aux (R' A A' : Type) [CommRing R'] [IsDomain R'] [CommRing A] [CommRing A'] [Algebra R' A']
    [Algebra A A'] [Algebra.Smooth R' A'] (hl : IsField R' ∨ IsDiscreteValuationRing R') (M : Submonoid A)
    [IsLocalization M A'] (q : Ideal A) [q.IsPrime] (hdis : Disjoint (M : Set A) q) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let q' : Ideal A' := q.map (algebraMap A A')
  have hq' : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M A' q inferInstance hdis
  have hc : q'.comap (algebraMap A A') = q := IsLocalization.under_map_of_isPrime_disjoint M A' inferInstance hdis
  have hreg := reg_spec R' hl A' q'
  have h2 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime q') q'
  have h3 := cast_loc hc h2
  exact hreg.of_ringEquiv (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q') (Localization.AtPrime q)).toRingEquiv

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem reg_alg (R : Type) [CommRing R] [IsDedekindDomain R] (A : Type) [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] (q : Ideal A) [q.IsPrime] : IsRegularLocalRing (Localization.AtPrime q) := by
  set p := q.comap (algebraMap R A) with hp
  have hl : IsField (Localization.AtPrime p) ∨ IsDiscreteValuationRing (Localization.AtPrime p) := by
    by_cases h0 : p = ⊥
    · left
      refine (IsLocalRing.isField_iff_maximalIdeal_eq).2 ?_
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      refine (Ideal.map_eq_bot_iff_le_ker _).2 fun x hx => ?_
      have : x = 0 := by rw [h0] at hx; simpa using hx
      simp [this]
    · right
      exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h0 _
  refine reg_aux (Localization.AtPrime p) A (Localization.AtPrime p ⊗[R] A) hl
    (Algebra.algebraMapSubmonoid A p.primeCompl) q ?_
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ hq
  exact ha hq

theorem reg_stalk (R : Type) [CommRing R] [IsDedekindDomain R] {T : Scheme.{0}} (t : T ⟶ Spec (.of R))
    [Smooth t] (x : T) : IsRegularLocalRing (T.presheaf.stalk x) := by
  obtain ⟨U, hU, hx⟩ : ∃ U : T.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨U, hU, hx, -⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    obtain ⟨V, hV, rfl⟩ := hU
    exact ⟨V, hV, hx⟩
  let ψ := Spec.preimage (hU.fromSpec ≫ t)
  have hs : Smooth (Spec.map ψ) := by rw [Spec.map_preimage]; infer_instance
  have h1 : ψ.hom.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 hs
  let := ψ.hom.toAlgebra
  have : Algebra.Smooth R Γ(T, U) := RingHom.smooth_algebraMap.1 h1
  let x' : U := ⟨x, hx⟩
  have h2 := reg_alg R Γ(T, U) (hU.primeIdealOf x').asIdeal
  let := T.presheaf.algebra_section_stalk x'
  have h3 := hU.isLocalization_stalk x'
  exact h2.of_ringEquiv (IsLocalization.algEquiv (hU.primeIdealOf x').asIdeal.primeCompl _
    (T.presheaf.stalk (x' : T))).toRingEquiv

theorem ufd_stalk (R : Type) [CommRing R] [IsDedekindDomain R] {T : Scheme.{0}} (t : T ⟶ Spec (.of R))
    [Smooth t] (x : T) : IsDomain (T.presheaf.stalk x) ∧ UniqueFactorizationMonoid (T.presheaf.stalk x) := by
  have hr := reg_stalk R t
  have h1 := Scheme.isRegularRing_stalk_of_forall_isRegularLocalRing_stalk hr x
  have hd : IsDomain (T.presheaf.stalk x) := IsRegularLocalRing.isDomain _
  exact ⟨hd, IsRegularRing.uniqueFactorizationMonoid_of_isLocalRing _⟩

theorem isNoeth_stalk {T : Scheme.{0}} [IsLocallyNoetherian T] (x : T) : IsNoetherianRing (T.presheaf.stalk x) :=
  inferInstance

theorem val_of_dim (B : Type) [CommRing B] [IsDomain B] [IsLocalRing B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    (h : ringKrullDim B ≤ 1) : ValuationRing B := by
  by_cases hf : IsField B
  · let := hf.toField
    infer_instance
  · have h1 : Ring.KrullDimLE 1 B := (Ring.krullDimLE_iff).2 (by exact_mod_cast h)
    have : Ring.DimensionLEOne B := ⟨fun {p} h0 hp => Ring.krullDimLE_one_iff_of_isPrime_bot.1 h1 p h0 hp⟩
    have h2 : IsDedekindDomain B := (isDedekindDomain_iff B (FractionRing B)).2
      ⟨inferInstance, inferInstance, inferInstance, fun hx => IsIntegrallyClosed.isIntegral_iff.1 hx⟩
    have : IsDiscreteValuationRing B := ((IsDiscreteValuationRing.TFAE B hf).out 1 3).2 h2
    infer_instance

theorem exists_away_domain (A B : Type) [CommRing A] [IsNoetherianRing A] [CommRing B] [IsDomain B] [Algebra A B]
    (q : Ideal A) [q.IsPrime] [IsLocalization.AtPrime B q] :
    ∃ s : A, s ∉ q ∧ ∀ a, algebraMap A B a = 0 → s * a = 0 := by
  classical
  obtain ⟨F, hF⟩ := (isNoetherianRing_iff_ideal_fg A).1 inferInstance (RingHom.ker (algebraMap A B))
  have h : ∀ a ∈ F, ∃ s : A, s ∉ q ∧ s * a = 0 := fun a ha => by
    have h0 : a ∈ RingHom.ker (algebraMap A B) := hF ▸ Ideal.subset_span ha
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl B a).1 h0
    exact ⟨c, c.2, hc⟩
  choose! s hs hs0 using h
  refine ⟨∏ a ∈ F, s a, ?_, fun a ha => ?_⟩
  · exact fun hm => by
      obtain ⟨a, ha, h⟩ := (Ideal.IsPrime.prod_mem_iff (hp := inferInstance)).1 hm
      exact hs a ha h
  · have h0 : a ∈ Ideal.span (F : Set A) := hF ▸ ha
    refine Submodule.span_induction (p := fun a _ => (∏ a ∈ F, s a) * a = 0) ?_ (by simp) ?_ ?_ h0
    · intro b hb
      rw [← Finset.mul_prod_erase F s hb, mul_comm (s b), mul_assoc, hs0 b hb, mul_zero]
    · intro x y _ _ hx hy; rw [mul_add, hx, hy, add_zero]
    · intro r x _ hx; rw [smul_eq_mul, mul_left_comm, hx, mul_zero]

theorem domain_of_away (A N B : Type) [CommRing A] [CommRing N] [CommRing B] [IsDomain B] [Algebra A N] [Algebra A B]
    (s : A) [IsLocalization.Away s N] (g : N →+* B) (hg : ∀ a, g (algebraMap A N a) = algebraMap A B a)
    (hs : ∀ a, algebraMap A B a = 0 → s * a = 0) : IsDomain N := by
  refine Function.Injective.isDomain g ((injective_iff_map_eq_zero g).2 fun y hy => ?_)
  obtain ⟨⟨a, t⟩, h⟩ := IsLocalization.surj (Submonoid.powers s) y
  have h1 : algebraMap A B a = 0 := by simp only at h; rw [← hg, ← h, map_mul, hy, zero_mul]
  have h2 := congrArg (algebraMap A N) (hs a h1)
  rw [map_mul, ← h, map_zero, ← mul_assoc, mul_comm _ y, mul_assoc] at h2
  have h3 : IsUnit (algebraMap A N s * algebraMap A N t) :=
    (IsLocalization.Away.algebraMap_isUnit s).mul (IsLocalization.map_units N ⟨t.1, t.2⟩ )
  exact (h3.mul_left_eq_zero).1 h2

theorem exists_integral_open {T : Scheme.{0}} [IsLocallyNoetherian T] (z : T) [IsDomain (T.presheaf.stalk z)] :
    ∃ N : T.Opens, z ∈ N ∧ IsAffineOpen N ∧ IsIntegral N := by
  obtain ⟨U, hU, hx⟩ : ∃ U : T.Opens, IsAffineOpen U ∧ z ∈ U := by
    obtain ⟨U, hU, hx, -⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    obtain ⟨V, hV, rfl⟩ := hU
    exact ⟨V, hV, hx⟩
  have hn : IsNoetherianRing Γ(T, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let z' : U := ⟨z, hx⟩
  let := T.presheaf.algebra_section_stalk z'
  have h3 := hU.isLocalization_stalk z'
  have hd : IsDomain (T.presheaf.stalk (z' : T)) := inferInstanceAs (IsDomain (T.presheaf.stalk z))
  obtain ⟨s, hs, hs0⟩ := exists_away_domain Γ(T, U) (T.presheaf.stalk (z' : T)) (hU.primeIdealOf z').asIdeal
  have hz : z ∈ T.basicOpen s :=
    (T.mem_basicOpen s z hx).2 ((IsLocalization.AtPrime.isUnit_to_map_iff (T.presheaf.stalk (z' : T)) _ s).2 hs)
  refine ⟨T.basicOpen s, hz, hU.basicOpen s, ?_⟩
  have hl := hU.isLocalization_basicOpen s
  have hdom : IsDomain Γ(T, T.basicOpen s) := domain_of_away Γ(T, U) _ (T.presheaf.stalk (z' : T)) s
    (T.presheaf.germ _ z hz).hom (fun a => T.presheaf.germ_res_apply (homOfLE (T.basicOpen_le s)) z hz a) hs0
  have : IsAffine (T.basicOpen s).toScheme := hU.basicOpen s
  have : Nonempty (T.basicOpen s).toScheme := ⟨⟨z, hz⟩⟩
  have : IsDomain Γ((T.basicOpen s).toScheme, ⊤) := (Scheme.Opens.topIso _).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  exact isIntegral_of_isAffine_of_isDomain _

end DerivedPatching.SmoothSchemeStalks
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace DerivedPatching.SmoothSchemeStalks

theorem krull_prime (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (h : 2 ≤ ringKrullDim B) (b : B)
    (hb : b ∈ maximalIdeal B) : ∃ Q : Ideal B, Q.IsPrime ∧ b ∈ Q ∧ Q ≠ maximalIdeal B := by
  obtain ⟨Q, hQ, -⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {b}) (J := maximalIdeal B)
    ((Ideal.span_singleton_le_iff_mem _).2 hb)
  refine ⟨Q, hQ.1.1, hQ.1.2 (Ideal.mem_span_singleton_self b), fun he => ?_⟩
  have h1 : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hQ
  rw [he] at h1
  have h2 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B)
  have h3 : ((maximalIdeal B).height : WithBot ℕ∞) ≤ 1 := by exact_mod_cast h1
  rw [h2] at h3
  exact absurd (h.trans h3) (by norm_num)

section
variable {N : Scheme.{0}} 

theorem fs_ne {x : N} (Q : Ideal (N.presheaf.stalk x)) [hQ : Q.IsPrime] (hne : Q ≠ maximalIdeal _) :
    N.fromSpecStalk x ⟨Q, hQ⟩ ≠ x := by
  intro h
  have h2 : N.fromSpecStalk x ⟨Q, hQ⟩ = N.fromSpecStalk x (closedPoint _) := by rw [h, Scheme.fromSpecStalk_closedPoint]
  have h3 := (N.fromSpecStalk x).isEmbedding.injective h2
  exact hne (congrArg PrimeSpectrum.asIdeal h3)

theorem fs_spec {x : N} (p : PrimeSpectrum (N.presheaf.stalk x)) : N.fromSpecStalk x p ⤳ x := by
  have : N.fromSpecStalk x p ∈ Set.range (N.fromSpecStalk x) := ⟨p, rfl⟩
  rwa [Scheme.range_fromSpecStalk] at this

theorem fs_le {x : N} {p p' : PrimeSpectrum (N.presheaf.stalk x)} (h : p ≤ p') :
    N.fromSpecStalk x p ⤳ N.fromSpecStalk x p' :=
  ((PrimeSpectrum.le_iff_specializes p p').1 h).map (N.fromSpecStalk x).continuous

end

theorem exists_gen {N : Scheme.{0}} (x : N) [IsDomain (N.presheaf.stalk x)]
    [UniqueFactorizationMonoid (N.presheaf.stalk x)] (p : PrimeSpectrum (N.presheaf.stalk x)) 
    (hd : ringKrullDim (N.presheaf.stalk (N.fromSpecStalk x p)) ≤ 1) (hm : p.asIdeal ≤ maximalIdeal _) :
    ∃ f ∈ maximalIdeal (N.presheaf.stalk x), ∀ Q : PrimeSpectrum (N.presheaf.stalk x), f ∈ Q.asIdeal → p ≤ Q := by
  by_cases h0 : p.asIdeal = ⊥
  · exact ⟨0, zero_mem _, fun Q _ => by
      show p.asIdeal ≤ Q.asIdeal
      rw [h0]; exact bot_le⟩
  obtain ⟨f, hf, hpr⟩ := p.2.exists_mem_prime_of_ne_bot h0
  refine ⟨f, hm hf, fun Q hQ => ?_⟩
  have hsp : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).2 hpr
  have hle : p.asIdeal ≤ Ideal.span {f} := by
    by_contra hn
    have h1 : Ideal.span {f} < p.asIdeal :=
      lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).2 hf) fun he => hn he.ge
    let a : PrimeSpectrum (N.presheaf.stalk x) := ⟨⊥, Ideal.isPrime_bot⟩
    let b : PrimeSpectrum (N.presheaf.stalk x) := ⟨Ideal.span {f}, hsp⟩
    have hab : a < b := by
      refine lt_of_le_of_ne (show (⊥ : Ideal _) ≤ Ideal.span {f} from bot_le) fun he => hpr.ne_zero ?_
      have := congrArg PrimeSpectrum.asIdeal he
      exact (Ideal.span_singleton_eq_bot).1 this.symm
    have hbp : b < p := h1
    have inj := (N.fromSpecStalk x).isEmbedding.injective
    have lt : ∀ {u v : PrimeSpectrum (N.presheaf.stalk x)}, u < v → N.fromSpecStalk x v < N.fromSpecStalk x u :=
      fun {u v} h => lt_iff_le_not_ge.2 ⟨fs_le h.le, fun h2 => h.ne (inj ((fs_le h.le).antisymm h2).eq)⟩
    have lt1 := lt hab
    have lt2 := lt hbp
    have c1 := Order.coheight_add_one_le lt1
    have c2 := Order.coheight_add_one_le lt2
    have c3 : (2 : ℕ∞) ≤ Order.coheight (N.fromSpecStalk x p) := by
      calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
        _ ≤ Order.coheight (N.fromSpecStalk x b) + 1 := by gcongr; exact le_trans (by simp) c1
        _ ≤ _ := c2
    rw [ringKrullDim_stalk_eq_coheight] at hd
    have : ((2 : ℕ∞) : WithBot ℕ∞) ≤ 1 := (WithBot.coe_le_coe.2 c3).trans hd
    exact absurd this (by norm_num)
  exact show p.asIdeal ≤ Q.asIdeal from hle.trans ((Ideal.span_singleton_le_iff_mem _).2 hQ)

theorem weil_step (R : Type) [CommRing R] [IsDedekindDomain R] {N T₂ V : Scheme.{0}} [IsIntegral N] [IsLocallyNoetherian N]
    [IsLocallyNoetherian T₂] [IsAffine V] (tN : N ⟶ Spec (.of R)) [Smooth tN] (f : N.PartialMap V) (δ : T₂ ⟶ N) (x : T₂)
    (hd : 2 ≤ ringKrullDim (T₂.presheaf.stalk x)) (hy : ∀ y, y ⤳ x → y ≠ x → δ y ∈ f.domain) :
    δ x ∈ f.toRationalMap.domain := by
  by_contra hn
  have hu := ufd_stalk R tN
  have hnorm : ∀ z : N, IsIntegrallyClosed (N.presheaf.stalk z) := fun z => by
    have := (hu z).1
    have := (hu z).2
    infer_instance
  obtain ⟨z', hz', hsp, hdim⟩ := Scheme.RationalMap.exists_specializes_ringKrullDim_le_one_of_not_mem_domain hnorm
    f.toRationalMap (δ x) hn
  have := (hu (δ x)).1
  have := (hu (δ x)).2
  obtain ⟨p, rfl⟩ : z' ∈ Set.range (N.fromSpecStalk (δ x)) := by rw [Scheme.range_fromSpecStalk]; exact hsp
  obtain ⟨f₀, hf₀, hall⟩ := exists_gen (δ x) p hdim (IsLocalRing.le_maximalIdeal p.2.ne_top)
  let φ := (δ.stalkMap x).hom
  have hφ : φ f₀ ∈ maximalIdeal (T₂.presheaf.stalk x) := by
    have : IsLocalHom φ := inferInstanceAs (IsLocalHom (δ.stalkMap x).hom)
    exact (IsLocalRing.mem_maximalIdeal _).2 fun hu => ((IsLocalRing.mem_maximalIdeal _).1 hf₀) (isUnit_of_map_unit φ _ hu)
  obtain ⟨Q, hQ, hfQ, hne⟩ := krull_prime _ hd _ hφ
  let y := T₂.fromSpecStalk x ⟨Q, hQ⟩
  have hdy : δ y = N.fromSpecStalk (δ x) (Spec.map (δ.stalkMap x) ⟨Q, hQ⟩) := by
    have := Scheme.SpecMap_stalkMap_fromSpecStalk (f := δ) (x := x)
    exact (congr($this ⟨Q, hQ⟩)).symm
  have h1 : δ y ∈ f.domain := hy y (fs_spec _) (fs_ne Q hne)
  have h2 : δ y ∈ f.toRationalMap.domain := Scheme.RationalMap.mem_domain.2 ⟨f, h1, rfl⟩
  let Q' : PrimeSpectrum (N.presheaf.stalk (δ x)) := ⟨Q.comap φ, inferInstance⟩
  have h3 := hall Q' hfQ
  have h4 : N.fromSpecStalk (δ x) Q' ∈ f.toRationalMap.domain := hdy ▸ h2
  exact hz' ((fs_le h3).mem_open f.toRationalMap.domain.2 h4)

end DerivedPatching.SmoothSchemeStalks
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace DerivedPatching.SmoothSchemeStalks

structure DenseOpenMorphism {T Y S : Scheme.{0}} (t : T ⟶ S) (q : Y ⟶ S) where
  U : Scheme.{0}
  σ : U ⟶ T
  m : U ⟶ Y
  op : IsOpenImmersion σ
  dn : DenseRange σ
  ov : m ≫ q = σ ≫ t

variable {T Y S : Scheme.{0}} {t : T ⟶ S} {q : Y ⟶ S}

def DenseOpenMorphism.IsExt (D : DenseOpenMorphism t q) {N : Scheme.{0}} (ι : N ⟶ T) (n : N ⟶ Y) : Prop :=
  n ≫ q = ι ≫ t ∧ ∀ {W : Scheme.{0}} (a : W ⟶ N) (b : W ⟶ D.U), a ≫ ι = b ≫ D.σ → a ≫ n = b ≫ D.m

def DenseOpenMorphism.Ext (D : DenseOpenMorphism t q) (z : T) : Prop :=
  ∃ (N : Scheme.{0}) (ι : N ⟶ T) (_ : IsOpenImmersion ι) (n : N ⟶ Y), z ∈ Set.range ι ∧ D.IsExt ι n

theorem DenseOpenMorphism.isDominant_pullback_fst (D : DenseOpenMorphism t q) {M : Scheme.{0}} (j : M ⟶ T) [IsOpenImmersion j] : IsDominant (pullback.fst j D.σ) :=
  ⟨by
    have h : Set.range (pullback.fst j D.σ) = j ⁻¹' Set.range D.σ := Scheme.Pullback.range_fst j D.σ
    rw [DenseRange, h]
    exact D.dn.preimage j.isOpenEmbedding.isOpenMap⟩

theorem DenseOpenMorphism.agree (D : DenseOpenMorphism t q) [IsReduced T] [IsSeparated q] {N₁ N₂ : Scheme.{0}} {ι₁ : N₁ ⟶ T} {ι₂ : N₂ ⟶ T}
    [IsOpenImmersion ι₁] [IsOpenImmersion ι₂] {n₁ : N₁ ⟶ Y} {n₂ : N₂ ⟶ Y} (h₁ : D.IsExt ι₁ n₁) (h₂ : D.IsExt ι₂ n₂)
    {W : Scheme.{0}} (a : W ⟶ N₁) (b : W ⟶ N₂) (hab : a ≫ ι₁ = b ≫ ι₂) : a ≫ n₁ = b ≫ n₂ := by
  have key : pullback.fst ι₁ ι₂ ≫ n₁ = pullback.snd ι₁ ι₂ ≫ n₂ := by
    have : IsReduced (pullback ι₁ ι₂) := isReduced_of_isOpenImmersion (pullback.fst ι₁ ι₂ ≫ ι₁)
    have := D.isDominant_pullback_fst (pullback.fst ι₁ ι₂ ≫ ι₁)
    refine ext_of_isDominant_of_isSeparated q ?_ (pullback.fst (pullback.fst ι₁ ι₂ ≫ ι₁) D.σ) ?_
    · simp only [Category.assoc, h₁.1, h₂.1]
      rw [pullback.condition_assoc]
    · have c := pullback.condition (f := pullback.fst ι₁ ι₂ ≫ ι₁) (g := D.σ)
      rw [← Category.assoc, ← Category.assoc, h₁.2 _ (pullback.snd _ D.σ) (by simpa using c),
        h₂.2 _ (pullback.snd _ D.σ) (by simpa [pullback.condition] using c)]
  calc a ≫ n₁ = pullback.lift a b hab ≫ pullback.fst ι₁ ι₂ ≫ n₁ := by rw [pullback.lift_fst_assoc]
    _ = pullback.lift a b hab ≫ pullback.snd ι₁ ι₂ ≫ n₂ := by rw [key]
    _ = b ≫ n₂ := by rw [pullback.lift_snd_assoc]

def DenseOpenMorphism.E (D : DenseOpenMorphism t q) : T.Opens :=
  ⟨{z | D.Ext z}, isOpen_iff_forall_mem_open.2 fun z ⟨N, ι, hι, n, hz, hn⟩ =>
    ⟨Set.range ι, fun y hy => ⟨N, ι, hι, n, hy, hn⟩, ι.isOpenEmbedding.isOpen_range, hz⟩⟩

theorem DenseOpenMorphism.glue (D : DenseOpenMorphism t q) [IsReduced T] [IsSeparated q] : ∃ w : D.E.toScheme ⟶ Y, D.IsExt D.E.ι w := by
  classical
  have hz : ∀ z : D.E, D.Ext z.1 := fun z => z.2
  choose N ι hι n hzr hn using hz
  have hr : ∀ z, Set.range (ι z) ⊆ Set.range D.E.ι := fun z y ⟨u, hu⟩ => by
    rw [Scheme.Opens.range_ι]
    exact ⟨N z, ι z, hι z, n z, ⟨u, hu⟩, hn z⟩
  let f : ∀ z, N z ⟶ D.E.toScheme := fun z => IsOpenImmersion.lift D.E.ι (ι z) (hr z)
  have hf : ∀ z, f z ≫ D.E.ι = ι z := fun z => IsOpenImmersion.lift_fac _ _ _
  have hfo : ∀ z, IsOpenImmersion (f z) := fun z => by
    have : IsOpenImmersion (f z ≫ D.E.ι) := by rw [hf]; exact hι z
    exact IsOpenImmersion.of_comp (f z) D.E.ι
  let 𝒰 : D.E.toScheme.OpenCover := Scheme.Cover.mkOfCovers D.E N f (fun x => by
    let x' : D.E := x
    obtain ⟨u, hu⟩ := hzr x'
    refine ⟨x', u, D.E.ι.isOpenEmbedding.injective ?_⟩
    have h1 : (f x' ≫ D.E.ι) u = (x' : T) := by rw [hf x']; exact hu
    rw [Scheme.Hom.comp_apply] at h1
    exact h1) (fun z => hfo z)
  have hm : ∀ x y : D.E, pullback.fst (f x) (f y) ≫ n x = pullback.snd (f x) (f y) ≫ n y := fun x y => by
    have := hι x
    have := hι y
    exact D.agree (hn x) (hn y) _ _ (by rw [← hf x, ← hf y]; exact pullback.condition_assoc _)
  let w := 𝒰.glueMorphisms n hm
  have hw : ∀ x, f x ≫ w = n x := fun x => 𝒰.ι_glueMorphisms n hm x
  refine ⟨w, 𝒰.hom_ext _ _ fun (x : D.E) => ?_, fun {W} a b hab => ?_⟩
  · show f x ≫ w ≫ q = f x ≫ D.E.ι ≫ t
    have h1 := hw x
    have h2 := hf x
    rw [reassoc_of% h1, (hn x).1, reassoc_of% h2]
  · refine Scheme.Cover.hom_ext (𝒰.pullback₁ a) _ _ fun (x : D.E) => ?_
    show pullback.fst a (f x) ≫ a ≫ w = pullback.fst a (f x) ≫ b ≫ D.m
    have h1 := hw x
    have h2 := hf x
    rw [pullback.condition_assoc, h1, ← Category.assoc (pullback.fst a (f x)) b]
    refine (hn x).2 _ _ ?_
    rw [← h2, ← Category.assoc, ← pullback.condition, Category.assoc, hab, Category.assoc]

theorem ext_dense {P N Z Z₀ : Scheme.{0}} [IsReduced P] (c : P ⟶ N) [IsOpenImmersion c] (V : N.Opens)
    (hV : Dense (V : Set N)) {u v : P ⟶ Z} (s : Z ⟶ Z₀) [IsSeparated s] (hs : u ≫ s = v ≫ s)
    (h : ∀ {W : Scheme.{0}} (a : W ⟶ P) (b : W ⟶ V.toScheme), a ≫ c = b ≫ V.ι → a ≫ u = a ≫ v) : u = v := by
  have hd : IsDominant (pullback.fst c V.ι) := ⟨by
    have h1 : Set.range (pullback.fst c V.ι) = c ⁻¹' Set.range V.ι := Scheme.Pullback.range_fst c V.ι
    rw [DenseRange, h1, Scheme.Opens.range_ι]
    exact hV.preimage c.isOpenEmbedding.isOpenMap⟩
  exact ext_of_isDominant_of_isSeparated s hs (pullback.fst c V.ι) (h _ _ pullback.condition)

theorem DenseOpenMorphism.ext_of_pmap (D : DenseOpenMorphism t q) [IsReduced T] [IsSeparated q] [IsAffine S] {N Y' : Scheme.{0}} (ι₀ : N ⟶ T)
    [IsOpenImmersion ι₀] (j : Y' ⟶ Y) (f : N.PartialMap Y')
    (hov : f.hom ≫ j ≫ q = f.domain.ι ≫ ι₀ ≫ t)
    (hf : ∀ {W : Scheme.{0}} (a : W ⟶ f.domain.toScheme) (b : W ⟶ D.U), a ≫ f.domain.ι ≫ ι₀ = b ≫ D.σ →
      a ≫ f.hom ≫ j = b ≫ D.m) (z : N) (hz : z ∈ f.toRationalMap.domain) : D.Ext (ι₀ z) := by
  have : IsReduced N := isReduced_of_isOpenImmersion ι₀
  obtain ⟨g, hzg, hg⟩ := Scheme.RationalMap.mem_domain.1 hz
  obtain ⟨V, hV, hVg, hVf, he⟩ := Scheme.PartialMap.toRationalMap_eq_iff.1 hg
  have he' : N.homOfLE hVg ≫ g.hom = N.homOfLE hVf ≫ f.hom := by
    have h := he
    simp at h
    exact h
  have := D.op
  have hg' : ∀ {W : Scheme.{0}} (a : W ⟶ g.domain.toScheme) (b : W ⟶ V.toScheme), a ≫ g.domain.ι = b ≫ V.ι →
      a = b ≫ N.homOfLE hVg := fun a b h => by
    rw [← cancel_mono g.domain.ι, h]; simp
  have hred : IsReduced g.domain.toScheme := isReduced_of_isOpenImmersion g.domain.ι
  have hov' : g.hom ≫ j ≫ q = g.domain.ι ≫ ι₀ ≫ t := by
    refine ext_dense g.domain.ι V hV (terminal.from S) (terminal.hom_ext _ _) fun a b hab => ?_
    rw [hg' a b hab, Category.assoc, reassoc_of% he', hov, Category.assoc]
    simp
  refine ⟨g.domain.toScheme, g.domain.ι ≫ ι₀, inferInstance, g.hom ≫ j, ⟨⟨z, hzg⟩, rfl⟩, ?_, ?_⟩
  · simpa using hov'
  · have hred2 : IsReduced (pullback (g.domain.ι ≫ ι₀) D.σ) :=
      isReduced_of_isOpenImmersion (pullback.fst (g.domain.ι ≫ ι₀) D.σ)
    have key : pullback.fst (g.domain.ι ≫ ι₀) D.σ ≫ g.hom ≫ j = pullback.snd (g.domain.ι ≫ ι₀) D.σ ≫ D.m := by
      refine ext_dense (pullback.fst (g.domain.ι ≫ ι₀) D.σ ≫ g.domain.ι) V hV q ?_ fun a b hab => ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, hov', D.ov]
        simpa using pullback.condition (f := g.domain.ι ≫ ι₀) (g := D.σ) =≫ t
      · have h1 := hg' _ b (by rw [Category.assoc, hab])
        have h2 : (b ≫ N.homOfLE hVf) ≫ f.domain.ι ≫ ι₀ = (a ≫ pullback.snd _ _) ≫ D.σ := by
          have c := pullback.condition (f := g.domain.ι ≫ ι₀) (g := D.σ)
          have e1 := hab =≫ ι₀
          simp only [Category.assoc] at e1 c ⊢
          rw [← c, e1]
          simp
        have h4 := hf _ _ h2
        rw [reassoc_of% h1, reassoc_of% he']
        simpa using h4
    intro W a b hab
    calc a ≫ g.hom ≫ j = pullback.lift a b hab ≫ pullback.fst _ _ ≫ g.hom ≫ j := by rw [pullback.lift_fst_assoc]
      _ = pullback.lift a b hab ≫ pullback.snd _ _ ≫ D.m := by rw [key]
      _ = b ≫ D.m := by rw [pullback.lift_snd_assoc]

end DerivedPatching.SmoothSchemeStalks
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace DerivedPatching.SmoothSchemeStalks

def pm {N M Y' : Scheme.{0}} (j : M ⟶ N) [IsOpenImmersion j] (h : M ⟶ Y') (hd : DenseRange j) : N.PartialMap Y' :=
  ⟨j.opensRange, by rw [Scheme.Hom.coe_opensRange]; exact hd, j.isoOpensRange.inv ≫ h⟩

theorem pm_domain_iota {N M Y' : Scheme.{0}} (j : M ⟶ N) [IsOpenImmersion j] (h : M ⟶ Y') (hd : DenseRange j) :
    (pm j h hd).domain.ι = j.isoOpensRange.inv ≫ j := (j.isoOpensRange_inv_comp).symm

theorem mem_partialMap_domain {N M Y' : Scheme.{0}} (j : M ⟶ N) [IsOpenImmersion j] (h : M ⟶ Y') (hd : DenseRange j) (u : M) :
    j u ∈ (pm j h hd).domain := by
  show j u ∈ j.opensRange
  exact ⟨u, rfl⟩

variable {T Y S : Scheme.{0}} {t : T ⟶ S} {q : Y ⟶ S}

theorem DenseOpenMorphism.extends_of_mem_rationalMap_domain (D : DenseOpenMorphism t q) [IsReduced T] [IsSeparated q] [IsAffine S] {N M Y' : Scheme.{0}} (ι₀ : N ⟶ T)
    [IsOpenImmersion ι₀] (j : M ⟶ N) [IsOpenImmersion j] (h : M ⟶ Y') (jY : Y' ⟶ Y) (hd : DenseRange j)
    (hov : h ≫ jY ≫ q = j ≫ ι₀ ≫ t)
    (hf : ∀ {W : Scheme.{0}} (a : W ⟶ M) (b : W ⟶ D.U), a ≫ j ≫ ι₀ = b ≫ D.σ → a ≫ h ≫ jY = b ≫ D.m)
    (z : N) (hz : z ∈ (pm j h hd).toRationalMap.domain) : D.Ext (ι₀ z) := by
  refine D.ext_of_pmap ι₀ jY (pm j h hd) ?_ (fun {W} a b hab => ?_) z hz
  · rw [pm_domain_iota]
    simp only [pm, Category.assoc, hov]
  · have key : ∀ a' : W ⟶ j.opensRange.toScheme, a' ≫ j.opensRange.ι ≫ ι₀ = b ≫ D.σ →
        a' ≫ (j.isoOpensRange.inv ≫ h) ≫ jY = b ≫ D.m := fun a' hab' => by
      have h1 := hf (a' ≫ j.isoOpensRange.inv) b (by
        rw [Category.assoc, ← Category.assoc _ j, Scheme.Hom.isoOpensRange_inv_comp]; exact hab')
      rw [Category.assoc] at h1
      rw [Category.assoc]
      exact h1
    exact key a hab

theorem DenseOpenMorphism.ext_dim_le (D : DenseOpenMorphism t q) [IsReduced T] [IsSeparated q] [IsAffine S] [IsLocallyNoetherian T]
    [LocallyOfFiniteType q] (hval : ValuativeCriterion.Existence q) (R : Type) [CommRing R] [IsDedekindDomain R]
    (tR : T ⟶ Spec (.of R)) [Smooth tR] (z : T) (hz : ringKrullDim (T.presheaf.stalk z) ≤ 1) : D.Ext z := by
  have hu := ufd_stalk R tR
  have := (hu z).1
  obtain ⟨N₀, hz₀, hN₀, hint⟩ := exists_integral_open z
  have := D.op
  have hufd := ufd_stalk R (N₀.ι ≫ tR)
  let z₀ : N₀.toScheme := ⟨z, hz₀⟩
  have hne : Nonempty (pullback N₀.ι D.σ : Scheme.{0}) := by
    obtain ⟨u, hu₁, v, rfl⟩ := D.dn.inter_open_nonempty N₀ N₀.2 ⟨z, hz₀⟩
    obtain ⟨e, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := N₀.ι) (g := D.σ) ⟨_, hu₁⟩ v rfl
    exact ⟨e⟩
  have hdn : DenseRange (pullback.fst N₀.ι D.σ) :=
    (pullback.fst N₀.ι D.σ).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have hv : ValuationRing (N₀.toScheme.presheaf.stalk z₀) := by
    have := (hufd z₀).1
    have := (hufd z₀).2
    refine val_of_dim _ ?_
    rw [ringKrullDim_stalk_eq_coheight, ← coheight_eq_of_isOpenImmersion (x := z₀) N₀.ι, ← ringKrullDim_stalk_eq_coheight]
    exact hz
  have hmem := Scheme.PartialMap.mem_domain_toRationalMap_of_valuationRing_stalk (N₀.ι ≫ t) q hval
    (pm (pullback.fst N₀.ι D.σ) (pullback.snd N₀.ι D.σ ≫ D.m) hdn) (by
      rw [pm_domain_iota]; simp only [pm, Category.assoc, D.ov]; rw [pullback.condition_assoc]) z₀ hv
  exact D.extends_of_mem_rationalMap_domain N₀.ι _ _ (𝟙 Y) hdn (by simp [D.ov, pullback.condition_assoc]) (fun a b hab => by
    have e : a ≫ pullback.snd N₀.ι D.σ = b := by
      rw [← cancel_mono D.σ, Category.assoc, ← pullback.condition, hab]
    simp [reassoc_of% e]) z₀ hmem

theorem DenseOpenMorphism.ext_step (D : DenseOpenMorphism t q) [IsReduced T] [IsSeparated q] [IsAffine S] [IsLocallyNoetherian T] (R : Type)
    [CommRing R] [IsDedekindDomain R] (tR : T ⟶ Spec (.of R)) [Smooth tR] (w : D.E.toScheme ⟶ Y)
    (hw : D.IsExt D.E.ι w) {T₂ : Scheme.{0}} [IsLocallyNoetherian T₂] (δ : T₂ ⟶ T) (x : T₂)
    (hd : 2 ≤ ringKrullDim (T₂.presheaf.stalk x)) (V : Y.Opens) (hV : IsAffineOpen V)
    (hy : ∀ y, y ⤳ x → y ≠ x → ∃ h : δ y ∈ D.E, w ⟨δ y, h⟩ ∈ V) : D.Ext (δ x) := by
  have := (ufd_stalk R tR (δ x)).1
  obtain ⟨N₀, hz₀, hN₀, hint⟩ := exists_integral_open (δ x)
  have hA : IsAffine V.toScheme := hV
  let wM := pullback.snd N₀.ι D.E.ι ≫ w
  let M₁ := wM ⁻¹ᵁ V
  let j := M₁.ι ≫ pullback.fst N₀.ι D.E.ι
  have hpt : ∀ y, y ⤳ x → y ≠ x → ∃ h : δ y ∈ N₀, (⟨δ y, h⟩ : N₀.toScheme) ∈ Set.range j := fun y h1 h2 => by
    obtain ⟨hE, hVy⟩ := hy y h1 h2
    have hN : δ y ∈ N₀ := (h1.map δ.continuous).mem_open N₀.2 hz₀
    refine ⟨hN, ?_⟩
    obtain ⟨e, he1, he2⟩ := Scheme.Pullback.exists_preimage_pullback (f := N₀.ι) (g := D.E.ι)
      (⟨δ y, hN⟩ : N₀.toScheme) (⟨δ y, hE⟩ : D.E.toScheme) rfl
    have heM : e ∈ M₁ := by
      show wM e ∈ V
      rw [show wM e = w (pullback.snd N₀.ι D.E.ι e) from rfl, he2]
      exact hVy
    exact ⟨⟨e, heM⟩, he1⟩
  obtain ⟨y₀, hy₀, hy₀'⟩ : ∃ y, y ⤳ x ∧ y ≠ x := by
    obtain ⟨Q, hQ, -, hne⟩ := krull_prime _ hd 0 (zero_mem _)
    exact ⟨_, fs_spec _, fs_ne Q hne⟩
  have hne : (Set.range j).Nonempty := by
    obtain ⟨h, hr⟩ := hpt y₀ hy₀ hy₀'
    exact ⟨_, hr⟩
  have hdn : DenseRange j := j.isOpenEmbedding.isOpen_range.dense hne
  let h₁ : M₁.toScheme ⟶ V.toScheme := wM ∣_ V
  have hh₁ : h₁ ≫ V.ι = M₁.ι ≫ wM := morphismRestrict_ι wM V
  let x' : (δ ⁻¹ᵁ N₀).toScheme := ⟨x, hz₀⟩
  have hd' : 2 ≤ ringKrullDim ((δ ⁻¹ᵁ N₀).toScheme.presheaf.stalk x') := by
    rw [ringKrullDim_stalk_eq_coheight, ← coheight_eq_of_isOpenImmersion (x := x') (δ ⁻¹ᵁ N₀).ι,
      ← ringKrullDim_stalk_eq_coheight]
    exact hd
  have hstep := weil_step R (N₀.ι ≫ tR) (pm j h₁ hdn) (δ ∣_ N₀) x' hd' (fun y' h1 h2 => by
    have h3 : y'.1 ⤳ x := h1.map (δ ⁻¹ᵁ N₀).ι.continuous
    have h4 : y'.1 ≠ x := fun he => h2 (Subtype.ext he)
    obtain ⟨_, u, hu⟩ := hpt y'.1 h3 h4
    have e : (δ ∣_ N₀) y' = j u := by
      rw [hu]; exact Subtype.ext (by
        have := congr($(morphismRestrict_ι δ N₀) y')
        exact this)
    rw [e]
    exact mem_partialMap_domain j h₁ hdn u)
  have hfin := D.extends_of_mem_rationalMap_domain N₀.ι j h₁ V.ι hdn ?_ ?_ ((δ ∣_ N₀) x') hstep
  · have e : N₀.ι ((δ ∣_ N₀) x') = δ x := congr($(morphismRestrict_ι δ N₀) x')
    rwa [e] at hfin
  · rw [reassoc_of% hh₁]
    simp only [wM, j, Category.assoc, hw.1]
    rw [pullback.condition_assoc]
  · intro W a b hab
    rw [hh₁]
    simp only [wM]
    rw [← Category.assoc a, ← Category.assoc (a ≫ M₁.ι)]
    refine hw.2 _ _ ?_
    rw [← hab]
    simp only [j, Category.assoc, pullback.condition]

end DerivedPatching.SmoothSchemeStalks
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS
noncomputable section
namespace DerivedPatching.SmoothSchemeStalks

section pts
variable {C : Type} [CommRing C] {g : ℕ} (Y : AbS C g) {W W' : SmallScheme₄}

def mk (t : W ⟶ Sp C) (x : W ⟶ Y.A) (hx : x ≫ Y.f = t) : Y.Pt t := ⟨x, hx⟩

def ad (t : W ⟶ Sp C) (x y : W ⟶ Y.A) (hx : x ≫ Y.f = t) (hy : y ≫ Y.f = t) : W ⟶ Y.A :=
  (mk Y t x hx + mk Y t y hy).1
def sb (t : W ⟶ Sp C) (x y : W ⟶ Y.A) (hx : x ≫ Y.f = t) (hy : y ≫ Y.f = t) : W ⟶ Y.A :=
  (mk Y t x hx - mk Y t y hy).1
def zr (t : W ⟶ Sp C) : W ⟶ Y.A := (0 : Y.Pt t).1

theorem add_points_comp_structure (t : W ⟶ Sp C) (x y hx hy) : ad Y t x y hx hy ≫ Y.f = t := (mk Y t x hx + mk Y t y hy).2
theorem sb_comp_f (t : W ⟶ Sp C) (x y hx hy) : sb Y t x y hx hy ≫ Y.f = t := (mk Y t x hx - mk Y t y hy).2
theorem zr_comp_f (t : W ⟶ Sp C) : zr Y t ≫ Y.f = t := (0 : Y.Pt t).2

theorem comp_ad (ψ : W' ⟶ W) (t : W ⟶ Sp C) (x y hx hy) : ψ ≫ ad Y t x y hx hy =
    ad Y (ψ ≫ t) (ψ ≫ x) (ψ ≫ y) (by rw [Category.assoc, hx]) (by rw [Category.assoc, hy]) :=
  congrArg Subtype.val (map_add (Pt.res Y ψ rfl) (mk Y t x hx) (mk Y t y hy))
theorem comp_sub_points (ψ : W' ⟶ W) (t : W ⟶ Sp C) (x y hx hy) : ψ ≫ sb Y t x y hx hy =
    sb Y (ψ ≫ t) (ψ ≫ x) (ψ ≫ y) (by rw [Category.assoc, hx]) (by rw [Category.assoc, hy]) :=
  congrArg Subtype.val (map_sub (Pt.res Y ψ rfl) (mk Y t x hx) (mk Y t y hy))
theorem comp_zero_point (ψ : W' ⟶ W) (t : W ⟶ Sp C) : ψ ≫ zr Y t = zr Y (ψ ≫ t) :=
  congrArg Subtype.val (map_zero (Pt.res Y ψ rfl : Y.Pt t →+ Y.Pt (ψ ≫ t)))

theorem sub_points_congr {t t' : W ⟶ Sp C} {x x' y y' : W ⟶ Y.A} (hx hy hx' hy') (ht : t = t') (h₁ : x = x') (h₂ : y = y') :
    sb Y t x y hx hy = sb Y t' x' y' hx' hy' := by subst ht h₁ h₂; rfl
theorem ad_congr {t t' : W ⟶ Sp C} {x x' y y' : W ⟶ Y.A} (hx hy hx' hy') (ht : t = t') (h₁ : x = x') (h₂ : y = y') :
    ad Y t x y hx hy = ad Y t' x' y' hx' hy' := by subst ht h₁ h₂; rfl

theorem sub_points_self (t : W ⟶ Sp C) (x hx hx') : sb Y t x x hx hx' = zr Y t :=
  congrArg Subtype.val (sub_self (mk Y t x hx))
theorem sub_add_sub_points_cancel (t : W ⟶ Sp C) (a b c ha hb hb' hc hs hs') :
    ad Y t (sb Y t a b ha hb) (sb Y t b c hb' hc) hs hs' = sb Y t a c ha hc :=
  congrArg Subtype.val (sub_add_sub_cancel (mk Y t a ha) (mk Y t b hb) (mk Y t c hc))
theorem sb_zr_eq_self (t : W ⟶ Sp C) (a ha hz) : sb Y t a (zr Y t) ha hz = a :=
  congrArg Subtype.val (sub_zero (mk Y t a ha))
end pts

theorem red_of_smooth (R : Type) [CommRing R] [IsDedekindDomain R] {T : SmallScheme₄} (t : T ⟶ Sp R) [Smooth t] : IsReduced T := by
  have h : ∀ x : T, _root_.IsReduced (T.presheaf.stalk x) := fun x => by
    have := (ufd_stalk R t x).1
    infer_instance
  exact isReduced_of_isReduced_stalk T

theorem noeth_of_smooth {C : Type} [CommRing C] [IsNoetherianRing C] {T : SmallScheme₄} (t : T ⟶ Sp C) [Smooth t] :
    IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t

theorem ext_B {C : Type} [CommRing C] {Y B T : SmallScheme₄} [IsReduced T] (ιB : B ⟶ Sp C) (hd : DenseRange ιB) (t : T ⟶ Sp C) [Smooth t]
    (q : Y ⟶ Sp C) [IsSeparated q] (x y : T ⟶ Y) (hx : x ≫ q = t) (hy : y ≫ q = t)
    (h : ∀ {W : SmallScheme₄} (c : W ⟶ T) (r : W ⟶ B), c ≫ t = r ≫ ιB → c ≫ x = c ≫ y) : x = y := by
  have hdm : IsDominant (pullback.fst t ιB) := ⟨by
    have h1 : Set.range (pullback.fst t ιB) = t ⁻¹' Set.range ιB := Scheme.Pullback.range_fst t ιB
    rw [DenseRange, h1]
    exact hd.preimage t.isOpenMap⟩
  exact ext_of_isDominant_of_isSeparated q (by rw [hx, hy]) (pullback.fst t ιB) (h _ _ pullback.condition)

end DerivedPatching.SmoothSchemeStalks
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS
noncomputable section
namespace DerivedPatching.SmoothSchemeStalks

structure MorphismOverDenseBase {C : Type} [CommRing C] {g g' : ℕ} (X : AbS C g) (Y : AbS C g') where
  B : SmallScheme₄
  ιB : B ⟶ Sp C
  op : IsOpenImmersion ιB
  dn : DenseRange ιB
  u : pullback X.f ιB ⟶ Y.A
  ov : u ≫ Y.f = pullback.fst X.f ιB ≫ X.f

variable {C : Type} [CommRing C] {g g' : ℕ} {X : AbS C g} {Y : AbS C g'} (G : MorphismOverDenseBase X Y) {W W' : SmallScheme₄}

def MorphismOverDenseBase.U0 (b : W ⟶ X.A) (r : W ⟶ G.B) (hb : b ≫ X.f = r ≫ G.ιB) : W ⟶ Y.A := pullback.lift b r hb ≫ G.u

theorem MorphismOverDenseBase.U0_comp_structure (b : W ⟶ X.A) (r : W ⟶ G.B) (hb) : G.U0 b r hb ≫ Y.f = r ≫ G.ιB := by
  rw [MorphismOverDenseBase.U0, Category.assoc, G.ov, pullback.lift_fst_assoc, hb]

theorem MorphismOverDenseBase.comp_U0 (ψ : W' ⟶ W) (b : W ⟶ X.A) (r : W ⟶ G.B) (hb) :
    ψ ≫ G.U0 b r hb = G.U0 (ψ ≫ b) (ψ ≫ r) (by rw [Category.assoc, hb, Category.assoc]) := by
  rw [MorphismOverDenseBase.U0, MorphismOverDenseBase.U0, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]

theorem MorphismOverDenseBase.U0_congr {b b' : W ⟶ X.A} {r r' : W ⟶ G.B} (hb hb') (h : b = b') (h' : r = r') :
    G.U0 b r hb = G.U0 b' r' hb' := by subst h h'; rfl

def MorphismOverDenseBase.DenseOpenMorphismOn (hs : Smooth X.f) : DenseOpenMorphism X.f Y.f where
  U := pullback X.f G.ιB
  σ := pullback.fst X.f G.ιB
  m := G.u
  op := by have := G.op; infer_instance
  dn := by
    have h1 : Set.range (pullback.fst X.f G.ιB) = X.f ⁻¹' Set.range G.ιB := Scheme.Pullback.range_fst X.f G.ιB
    rw [DenseRange, h1]
    exact G.dn.preimage X.f.isOpenMap
  ov := G.ov

abbrev PP (X : AbS C g) : SmallScheme₄ := pullback X.f X.f
abbrev tP (X : AbS C g) : PP X ⟶ Sp C := pullback.fst X.f X.f ≫ X.f
abbrev p₁ (X : AbS C g) : PP X ⟶ X.A := pullback.fst X.f X.f
abbrev p₂ (X : AbS C g) : PP X ⟶ X.A := pullback.snd X.f X.f
abbrev dg (X : AbS C g) : X.A ⟶ PP X := pullback.lift (𝟙 _) (𝟙 _) rfl

theorem snd_proj_comp_structure (X : AbS C g) : p₂ X ≫ X.f = tP X := pullback.condition.symm

def MorphismOverDenseBase.DifferenceMorphism₂ (hs : Smooth X.f) : DenseOpenMorphism (tP X) Y.f where
  U := pullback (tP X) G.ιB
  σ := pullback.fst (tP X) G.ιB
  m := sb Y (pullback.snd (tP X) G.ιB ≫ G.ιB)
    (G.U0 (pullback.fst (tP X) G.ιB ≫ p₁ X) (pullback.snd _ _) (by simpa using pullback.condition (f := tP X) (g := G.ιB)))
    (G.U0 (pullback.fst (tP X) G.ιB ≫ p₂ X) (pullback.snd _ _) (by
      rw [Category.assoc, snd_proj_comp_structure]; exact pullback.condition)) (G.U0_comp_structure _ _ _) (G.U0_comp_structure _ _ _)
  op := by have := G.op; infer_instance
  dn := by
    have h1 : Set.range (pullback.fst (tP X) G.ιB) = (tP X) ⁻¹' Set.range G.ιB := Scheme.Pullback.range_fst _ G.ιB
    rw [DenseRange, h1]
    exact G.dn.preimage (tP X).isOpenMap
  ov := by
    rw [sb_comp_f]; exact pullback.condition.symm

theorem MorphismOverDenseBase.m_eval (hs : Smooth X.f) (l : W ⟶ pullback (tP X) G.ιB) (a₁ a₂ : W ⟶ X.A) (r : W ⟶ G.B) (h₁ h₂)
    (e₁ : l ≫ pullback.fst (tP X) G.ιB ≫ p₁ X = a₁) (e₂ : l ≫ pullback.fst (tP X) G.ιB ≫ p₂ X = a₂)
    (e₃ : l ≫ pullback.snd (tP X) G.ιB = r) :
    l ≫ (G.DifferenceMorphism₂ hs).m = sb Y (r ≫ G.ιB) (G.U0 a₁ r h₁) (G.U0 a₂ r h₂) (G.U0_comp_structure _ _ _) (G.U0_comp_structure _ _ _) := by
  show l ≫ sb Y _ _ _ _ _ = _
  rw [comp_sub_points]
  refine sub_points_congr Y _ _ _ _ ?_ ?_ ?_
  · rw [← Category.assoc, e₃]
  · rw [G.comp_U0]; exact G.U0_congr _ _ e₁ e₃
  · rw [G.comp_U0]; exact G.U0_congr _ _ e₂ e₃

theorem MorphismOverDenseBase.ext_eval (hs : Smooth X.f) {N : SmallScheme₄} (ι : N ⟶ PP X) (w : N ⟶ Y.A) (hw : (G.DifferenceMorphism₂ hs).IsExt ι w)
    (a : W ⟶ N) (a₁ a₂ : W ⟶ X.A) (r : W ⟶ G.B) (h₁ h₂) (e₁ : a ≫ ι ≫ p₁ X = a₁) (e₂ : a ≫ ι ≫ p₂ X = a₂) :
    a ≫ w = sb Y (r ≫ G.ιB) (G.U0 a₁ r h₁) (G.U0 a₂ r h₂) (G.U0_comp_structure _ _ _) (G.U0_comp_structure _ _ _) := by
  have hc : (a ≫ ι) ≫ tP X = r ≫ G.ιB := by rw [← h₁, ← e₁]; simp
  let l : W ⟶ pullback (tP X) G.ιB := pullback.lift (a ≫ ι) r hc
  have hl : l ≫ pullback.fst (tP X) G.ιB = a ≫ ι := pullback.lift_fst _ _ _
  rw [hw.2 a l hl.symm]
  exact G.m_eval hs l a₁ a₂ r h₁ h₂ (by rw [← Category.assoc, hl, Category.assoc, e₁])
    (by rw [← Category.assoc, hl, Category.assoc, e₂]) (pullback.lift_snd _ _ _)

theorem MorphismOverDenseBase.ext_diag (hs : Smooth X.f) (x : X.A) (hx : (G.DenseOpenMorphismOn hs).Ext x) : (G.DifferenceMorphism₂ hs).Ext (dg X x) := by
  obtain ⟨N, ι, hι, n, ⟨u, rfl⟩, hn⟩ := hx
  let tN := ι ≫ X.f
  let ι₂ : pullback tN tN ⟶ PP X :=
    pullback.map tN tN X.f X.f ι ι (𝟙 _) (by simp [tN]) (by simp [tN])
  have hι₂ : IsOpenImmersion ι₂ := by dsimp only [ι₂]; infer_instance
  have e₁ : ι₂ ≫ p₁ X = pullback.fst tN tN ≫ ι := pullback.lift_fst _ _ _
  have e₂ : ι₂ ≫ p₂ X = pullback.snd tN tN ≫ ι := pullback.lift_snd _ _ _
  have c : pullback.fst tN tN ≫ tN = pullback.snd tN tN ≫ tN := pullback.condition
  let t₂ := pullback.fst tN tN ≫ tN
  have ov₁ : (pullback.fst tN tN ≫ n) ≫ Y.f = t₂ := by rw [Category.assoc, hn.1]
  have ov₂ : (pullback.snd tN tN ≫ n) ≫ Y.f = t₂ := by rw [Category.assoc, hn.1]; exact c.symm
  let n₂ := sb Y t₂ (pullback.fst tN tN ≫ n) (pullback.snd tN tN ≫ n) ov₁ ov₂
  let dN : N ⟶ pullback tN tN := pullback.lift (𝟙 N) (𝟙 N) rfl
  refine ⟨pullback tN tN, ι₂, hι₂, n₂, ⟨dN u, ?_⟩, ?_, fun {W} a (b : W ⟶ pullback (tP X) G.ιB) hab => ?_⟩
  · have : dN ≫ ι₂ = ι ≫ dg X := by
      apply pullback.hom_ext
      · show (dN ≫ ι₂) ≫ p₁ X = (ι ≫ dg X) ≫ p₁ X
        rw [Category.assoc, e₁, pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst]; simp
      · show (dN ≫ ι₂) ≫ p₂ X = (ι ≫ dg X) ≫ p₂ X
        rw [Category.assoc, e₂, pullback.lift_snd_assoc, Category.assoc, pullback.lift_snd]; simp
    exact congr($this u)
  · rw [sb_comp_f]
    show t₂ = ι₂ ≫ p₁ X ≫ X.f
    rw [reassoc_of% e₁]
  · have hb : a ≫ ι₂ = b ≫ pullback.fst (tP X) G.ιB := hab
    have e₁' : b ≫ pullback.fst (tP X) G.ιB ≫ p₁ X = (a ≫ pullback.fst tN tN) ≫ ι := by
      rw [← Category.assoc, ← hb, Category.assoc, e₁, Category.assoc]
    have e₂' : b ≫ pullback.fst (tP X) G.ιB ≫ p₂ X = (a ≫ pullback.snd tN tN) ≫ ι := by
      rw [← Category.assoc, ← hb, Category.assoc, e₂, Category.assoc]
    have c₀ : (b ≫ pullback.fst (tP X) G.ιB) ≫ tP X = (b ≫ pullback.snd (tP X) G.ιB) ≫ G.ιB := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    have h₁ : ((a ≫ pullback.fst tN tN) ≫ ι) ≫ X.f = (b ≫ pullback.snd (tP X) G.ιB) ≫ G.ιB := by
      rw [← e₁', ← c₀]; simp
    have h₂ : ((a ≫ pullback.snd tN tN) ≫ ι) ≫ X.f = (b ≫ pullback.snd (tP X) G.ιB) ≫ G.ιB := by
      rw [← e₂', ← c₀, Category.assoc, Category.assoc, Category.assoc, snd_proj_comp_structure]
    have hm := G.m_eval hs b _ _ (b ≫ pullback.snd (tP X) G.ιB) h₁ h₂ e₁' e₂' rfl
    refine Eq.trans ?_ hm.symm
    rw [comp_sub_points]
    refine sub_points_congr Y _ _ _ _ ?_ ?_ ?_
    · rw [← h₁]; simp [t₂, tN]
    · rw [← Category.assoc]
      exact hn.2 (a ≫ pullback.fst tN tN) (pullback.lift _ _ h₁) (pullback.lift_fst _ _ _).symm
    · rw [← Category.assoc]
      exact hn.2 (a ≫ pullback.snd tN tN) (pullback.lift _ _ h₂) (pullback.lift_fst _ _ _).symm

end DerivedPatching.SmoothSchemeStalks
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS
noncomputable section
namespace DerivedPatching.SmoothSchemeStalks

variable {C : Type} [CommRing C] {g g' : ℕ} {X : AbS C g} {Y : AbS C g'} (G : MorphismOverDenseBase X Y) {W W' : SmallScheme₄}

theorem zr_eq_of_eq (Y : AbS C g') {t t' : W ⟶ Sp C} (h : t = t') : zr Y t = zr Y t' := by subst h; rfl

theorem MorphismOverDenseBase.diag_zero (R : Type) [CommRing R] [IsDedekindDomain R] (sC : R →+* C) (hsC : Smooth (spm sC))
    (hs : Smooth X.f) [IsSeparated Y.f] (w : (G.DifferenceMorphism₂ hs).E.toScheme ⟶ Y.A) (hw : (G.DifferenceMorphism₂ hs).IsExt (G.DifferenceMorphism₂ hs).E.ι w)
    (y : X.A) (h : dg X y ∈ (G.DifferenceMorphism₂ hs).E) : w ⟨dg X y, h⟩ = zr Y (𝟙 _) (X.f y) := by
  let E := (G.DifferenceMorphism₂ hs).E
  let ED := dg X ⁻¹ᵁ E
  let mor : ED.toScheme ⟶ E.toScheme := dg X ∣_ E
  have hmor : mor ≫ E.ι = ED.ι ≫ dg X := morphismRestrict_ι (dg X) E
  have hsm : Smooth (ED.ι ≫ X.f) := inferInstance
  have d₁ : dg X ≫ p₁ X = 𝟙 _ := pullback.lift_fst _ _ _
  have d₂ : dg X ≫ p₂ X = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsReduced ED.toScheme := red_of_smooth R (ED.ι ≫ X.f ≫ spm sC)
  have key : mor ≫ w = (ED.ι ≫ X.f) ≫ zr Y (𝟙 _) := by
    refine ext_B G.ιB G.dn (ED.ι ≫ X.f) Y.f _ _ ?_ ?_ fun {W} c r hc => ?_
    · rw [Category.assoc, hw.1, reassoc_of% hmor]
      show ED.ι ≫ dg X ≫ p₁ X ≫ X.f = _
      rw [reassoc_of% d₁]
    · rw [Category.assoc, zr_comp_f, Category.comp_id]
    · have e : (c ≫ mor) ≫ E.ι ≫ p₁ X = c ≫ ED.ι := by
        rw [Category.assoc, reassoc_of% hmor, d₁, Category.comp_id]
      have e' : (c ≫ mor) ≫ E.ι ≫ p₂ X = c ≫ ED.ι := by
        rw [Category.assoc, reassoc_of% hmor, d₂, Category.comp_id]
      have h₁ : (c ≫ ED.ι) ≫ X.f = r ≫ G.ιB := by rw [Category.assoc]; exact hc
      have hm := G.ext_eval hs E.ι w hw (c ≫ mor) _ _ r h₁ h₁ e e'
      rw [Category.assoc] at hm
      rw [hm, sub_points_self, comp_zero_point, comp_zero_point]
      refine zr_eq_of_eq Y ?_
      rw [Category.comp_id]
      exact hc.symm
  let y' : ED.toScheme := ⟨y, h⟩
  have h2 : w (mor y') = zr Y (𝟙 _) (X.f y) := congr($key y')
  have e : mor y' = ⟨dg X y, h⟩ := Subtype.ext congr($hmor y')
  rw [e] at h2
  exact h2

theorem coheight_lt {Z : SmallScheme₄} (x y : Z) (hf : Order.coheight x ≠ ⊤) (h : y ⤳ x) (hne : y ≠ x) :
    Order.coheight y < Order.coheight x := by
  have hlt : x < y := lt_iff_le_not_ge.2 ⟨h, fun h2 => hne (Specializes.antisymm h2 h).eq.symm⟩
  have c := Order.coheight_add_one_le hlt
  have hy : Order.coheight y ≠ ⊤ := fun he => hf (by rw [he] at c; simpa using c)
  exact lt_of_lt_of_le (ENat.lt_add_one_iff hy |>.2 le_rfl) c

theorem coheight_ne_top {Z : SmallScheme₄} [IsLocallyNoetherian Z] (x : Z) : Order.coheight x ≠ ⊤ := by
  have h := ringKrullDim_stalk_eq_coheight x
  intro he
  rw [he] at h
  exact ringKrullDim_ne_top h

theorem val_exist {A B : SmallScheme₄} (f : A ⟶ B) [IsProper f] : ValuativeCriterion.Existence f := by
  have h : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  exact h.1

theorem MorphismOverDenseBase.diag_mem [IsNoetherianRing C] (R : Type) [CommRing R] [IsDedekindDomain R] (sC : R →+* C) (hsC : Smooth (spm sC))
    (hs : Smooth X.f) [IsProper Y.f] (w : (G.DifferenceMorphism₂ hs).E.toScheme ⟶ Y.A) (hw : (G.DifferenceMorphism₂ hs).IsExt (G.DifferenceMorphism₂ hs).E.ι w)
    (x : X.A) : dg X x ∈ (G.DifferenceMorphism₂ hs).E := by
  have hlX : IsLocallyNoetherian X.A := noeth_of_smooth X.f
  have hlP : IsLocallyNoetherian (PP X) := noeth_of_smooth (tP X)
  have hrX : IsReduced X.A := red_of_smooth R (X.f ≫ spm sC)
  have hrP : IsReduced (PP X) := red_of_smooth R (tP X ≫ spm sC)
  induction hc : Order.coheight x using WellFoundedLT.induction generalizing x with
  | ind c ih =>
    have hgen : ∀ y, y ⤳ x → y ≠ x → dg X y ∈ (G.DifferenceMorphism₂ hs).E := fun y h1 h2 =>
      ih _ (hc ▸ coheight_lt x y (coheight_ne_top x) h1 h2) y rfl
    by_cases hd : ringKrullDim (X.A.presheaf.stalk x) ≤ 1
    · have h1 := (G.DenseOpenMorphismOn hs).ext_dim_le (val_exist Y.f) R (X.f ≫ spm sC) x hd
      exact G.ext_diag hs x h1
    · have hd2 : 2 ≤ ringKrullDim (X.A.presheaf.stalk x) := by
        rw [ringKrullDim_stalk_eq_coheight] at hd ⊢
        have h3 : (1 : ℕ∞) < Order.coheight x := by
          by_contra h4
          exact hd (by exact_mod_cast not_lt.1 h4)
        have h4 : (2 : ℕ∞) ≤ Order.coheight x := by
          have := Order.add_one_le_of_lt h3
          simpa [one_add_one_eq_two] using this
        exact WithBot.coe_le_coe.2 h4
      let e₀ := zr Y (𝟙 _)
      obtain ⟨V, hV, hxV⟩ : ∃ V : Y.A.Opens, IsAffineOpen V ∧ e₀ (X.f x) ∈ V := by
        obtain ⟨U, hU, hx, -⟩ := Y.A.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (e₀ (X.f x))) isOpen_univ
        obtain ⟨V, hV, rfl⟩ := hU
        exact ⟨V, hV, hx⟩
      refine (G.DifferenceMorphism₂ hs).ext_step R (tP X ≫ spm sC) w hw (dg X) x hd2 V hV fun y h1 h2 => ⟨hgen y h1 h2, ?_⟩
      rw [G.diag_zero R sC hsC hs w hw y (hgen y h1 h2)]
      exact ((h1.map X.f.continuous).map e₀.continuous).mem_open V.2 hxV

end DerivedPatching.SmoothSchemeStalks
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS
noncomputable section
namespace DerivedPatching.SmoothSchemeStalks

variable {C : Type} [CommRing C] {g : ℕ}

theorem irreducibleSpace_abelianVariety {κ : Type} [Field κ] (A : AbS κ g) : IrreducibleSpace A.A := by
  have := A.bundle.smooth
  let c : Sp κ := IsLocalRing.closedPoint κ
  have hc := A.bundle.connectedFibres c
  have hall : A.f ⁻¹' {c} = Set.univ := by
    ext a
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [hall] at hc
  have hcs : ConnectedSpace A.A := connectedSpace_iff_univ.2 hc
  have : IsIntegral A.A := isIntegral_of_smooth_of_preconnectedSpace A.f
  infer_instance

theorem fib_meet (hBC : AbelianSchemeBaseChangeExists) (X : AbS C g) (E : (PP X).Opens) (Wd : X.A.Opens) (hE : ∀ x, dg X x ∈ E)
    (hW : ∀ c, zr X (𝟙 _) c ∈ Wd) (x : X.A) : ∃ z : PP X, z ∈ E ∧ p₂ X z ∈ Wd ∧ p₁ X z = x := by
  let κ := X.A.residueField x
  let ξ : Sp κ ⟶ X.A := X.A.fromSpecResidueField x
  let φ : C →+* κ := (Spec.preimage (ξ ≫ X.f)).hom
  have hφ : spm φ = ξ ≫ X.f := Spec.map_preimage _
  obtain ⟨Xk, gA, hk⟩ := hBC C κ φ g X
  have hirr := irreducibleSpace_abelianVariety Xk
  have pb := hk.pb
  let β : Xk.A ⟶ PP X := pullback.lift (Xk.f ≫ ξ) gA (by
    rw [Category.assoc, ← hφ, pb.w])
  let s₁ : Sp κ ⟶ Xk.A := pb.lift ξ (𝟙 _) (by rw [Category.id_comp, hφ])
  let s₀ : Sp κ ⟶ Xk.A := pb.lift (spm φ ≫ zr X (𝟙 _)) (𝟙 _) (by
    rw [Category.assoc, zr_comp_f, Category.comp_id, Category.id_comp])
  have a₁ : s₁ ≫ gA = ξ := pb.lift_fst _ _ _
  have a₂ : s₁ ≫ Xk.f = 𝟙 _ := pb.lift_snd _ _ _
  have a₀ : s₀ ≫ gA = spm φ ≫ zr X (𝟙 _) := pb.lift_fst _ _ _
  have β₁ : β ≫ p₁ X = Xk.f ≫ ξ := pullback.lift_fst _ _ _
  have β₂ : β ≫ p₂ X = gA := pullback.lift_snd _ _ _
  have d₁ : dg X ≫ p₁ X = 𝟙 _ := pullback.lift_fst _ _ _
  have d₂ : dg X ≫ p₂ X = 𝟙 _ := pullback.lift_snd _ _ _
  have h₁ : s₁ ≫ β = ξ ≫ dg X := by
    apply pullback.hom_ext
    · show (s₁ ≫ β) ≫ p₁ X = (ξ ≫ dg X) ≫ p₁ X
      rw [Category.assoc, Category.assoc, β₁, d₁, reassoc_of% a₂, Category.comp_id]
    · show (s₁ ≫ β) ≫ p₂ X = (ξ ≫ dg X) ≫ p₂ X
      rw [Category.assoc, Category.assoc, β₂, d₂, a₁, Category.comp_id]
  let k : Sp κ := IsLocalRing.closedPoint κ
  obtain ⟨f, hf₁, hf₂⟩ := nonempty_preirreducible_inter (X := Xk.A) (s := β ⁻¹' E) (t := gA ⁻¹' Wd)
    (E.2.preimage β.continuous) (Wd.2.preimage gA.continuous)
    ⟨s₁ k, by
      have : β (s₁ k) = dg X (ξ k) := congr($h₁ k)
      show β (s₁ k) ∈ E
      rw [this]; exact hE _⟩
    ⟨s₀ k, by
      have : gA (s₀ k) = zr X (𝟙 _) (spm φ k) := congr($a₀ k)
      show gA (s₀ k) ∈ Wd
      rw [this]; exact hW _⟩
  refine ⟨β f, hf₁, ?_, ?_⟩
  · have : p₂ X (β f) = gA f := congr($β₂ f)
    rw [this]; exact hf₂
  · have e : p₁ X (β f) = ξ (Xk.f f) := congr($β₁ f)
    rw [e]
    exact X.A.fromSpecResidueField_apply x _

variable {g' : ℕ} {X : AbS C g} {Y : AbS C g'} (G : MorphismOverDenseBase X Y) {W W' : SmallScheme₄}

abbrev firstFactorInclusion (X : AbS C g) : X.A ⟶ PP X := pullback.lift (𝟙 _) (X.f ≫ zr X (𝟙 _)) (by
  rw [Category.assoc, zr_comp_f, Category.comp_id, Category.id_comp])

theorem MorphismOverDenseBase.extend [IsNoetherianRing C] (hBC : AbelianSchemeBaseChangeExists) (R : Type) [CommRing R] [IsDedekindDomain R] (sC : R →+* C)
    (hsC : Smooth (spm sC)) (hs : Smooth X.f) [IsProper Y.f] :
    ∃ n : X.A ⟶ Y.A, n ≫ Y.f = X.f ∧ ∀ {W : SmallScheme₄} (b : W ⟶ X.A) (r : W ⟶ G.B) (hb : b ≫ X.f = r ≫ G.ιB),
      b ≫ n = sb Y (r ≫ G.ιB) (G.U0 b r hb) (G.U0 (zr X (r ≫ G.ιB)) r (zr_comp_f X _)) (G.U0_comp_structure _ _ _) (G.U0_comp_structure _ _ _) := by
  have hrP : IsReduced (PP X) := red_of_smooth R (tP X ≫ spm sC)
  obtain ⟨w, hw⟩ := (G.DifferenceMorphism₂ hs).glue
  have hdiag := G.diag_mem R sC hsC hs w hw
  let E := (G.DifferenceMorphism₂ hs).E
  let jE := firstFactorInclusion X ∣_ E
  let Wd := firstFactorInclusion X ⁻¹ᵁ E
  have hjE : jE ≫ E.ι = Wd.ι ≫ firstFactorInclusion X := morphismRestrict_ι (firstFactorInclusion X) E
  let v : Wd.toScheme ⟶ Y.A := jE ≫ w
  let GG : (PP X).Opens := E ⊓ (p₂ X ⁻¹ᵁ Wd)
  let cE : GG.toScheme ⟶ E.toScheme := (PP X).homOfLE inf_le_left
  let cW : GG.toScheme ⟶ Wd.toScheme := (PP X).homOfLE inf_le_right ≫ (p₂ X ∣_ Wd)
  have hcE : cE ≫ E.ι = GG.ι := by simp [cE]
  have hcW : cW ≫ Wd.ι = GG.ι ≫ p₂ X := by
    simp only [cW, Category.assoc, morphismRestrict_ι]
    rw [← Category.assoc, Scheme.homOfLE_ι]
  let π := GG.ι ≫ p₁ X
  have j₁ : firstFactorInclusion X ≫ p₁ X = 𝟙 _ := pullback.lift_fst _ _ _
  have j₂ : firstFactorInclusion X ≫ p₂ X = X.f ≫ zr X (𝟙 _) := pullback.lift_snd _ _ _
  have ovE : (cE ≫ w) ≫ Y.f = π ≫ X.f := by
    rw [Category.assoc, hw.1, reassoc_of% hcE, Category.assoc]
  have ovV : v ≫ Y.f = Wd.ι ≫ X.f := by
    show (jE ≫ w) ≫ Y.f = _
    rw [Category.assoc, hw.1, reassoc_of% hjE]
    show Wd.ι ≫ firstFactorInclusion X ≫ p₁ X ≫ X.f = _
    rw [reassoc_of% j₁]
  have ovW : (cW ≫ v) ≫ Y.f = π ≫ X.f := by
    rw [Category.assoc, ovV, reassoc_of% hcW, snd_proj_comp_structure, Category.assoc]
  let h := ad Y (π ≫ X.f) (cE ≫ w) (cW ≫ v) ovE ovW
  have hH : ∀ {W : SmallScheme₄} (c : W ⟶ GG.toScheme) (r : W ⟶ G.B) (h₀ : (c ≫ π) ≫ X.f = r ≫ G.ιB), c ≫ h =
      sb Y (r ≫ G.ιB) (G.U0 (c ≫ π) r h₀) (G.U0 (zr X (r ≫ G.ιB)) r (zr_comp_f X _)) (G.U0_comp_structure _ _ _) (G.U0_comp_structure _ _ _) := by
    intro W c r h₀
    have h₂ : (c ≫ GG.ι ≫ p₂ X) ≫ X.f = r ≫ G.ιB := by
      rw [← h₀, Category.assoc, Category.assoc, snd_proj_comp_structure]
      show c ≫ GG.ι ≫ p₁ X ≫ X.f = (c ≫ GG.ι ≫ p₁ X) ≫ X.f
      simp only [Category.assoc]
    have S₁ := G.ext_eval hs E.ι w hw (c ≫ cE) (c ≫ π) (c ≫ GG.ι ≫ p₂ X) r h₀ h₂
      (by rw [Category.assoc, reassoc_of% hcE]) (by rw [Category.assoc, reassoc_of% hcE])
    have S₂ := G.ext_eval hs E.ι w hw (c ≫ cW ≫ jE) (c ≫ GG.ι ≫ p₂ X) (zr X (r ≫ G.ιB)) r h₂ (zr_comp_f X _)
      (by rw [Category.assoc, Category.assoc, reassoc_of% hjE, j₁, Category.comp_id, hcW])
      (by
        rw [Category.assoc, Category.assoc, reassoc_of% hjE, j₂, reassoc_of% hcW, ← Category.assoc c,
          ← Category.assoc (c ≫ GG.ι), ← Category.assoc ((c ≫ GG.ι) ≫ p₂ X), comp_zero_point]
        refine zr_eq_of_eq X ?_
        rw [Category.comp_id, ← h₂]
        simp)
    rw [comp_ad]
    refine (ad_congr Y _ _ (sb_comp_f _ _ _ _ _ _) (sb_comp_f _ _ _ _ _ _) ?_ ?_ ?_).trans
      (sub_add_sub_points_cancel Y _ _ (G.U0 (c ≫ GG.ι ≫ p₂ X) r h₂) _ _ (G.U0_comp_structure _ _ _) (G.U0_comp_structure _ _ _) _ _ _)
    · rw [← Category.assoc, h₀]
    · rw [← Category.assoc]; exact S₁
    · have : c ≫ cW ≫ v = (c ≫ cW ≫ jE) ≫ w := by simp [v]
      rw [this]; exact S₂
  have hWd : ∀ c, zr X (𝟙 _) c ∈ Wd := fun c => by
    have e₀ : zr X (𝟙 _) ≫ firstFactorInclusion X = zr X (𝟙 _) ≫ dg X := by
      apply pullback.hom_ext
      · show (zr X (𝟙 _) ≫ firstFactorInclusion X) ≫ p₁ X = (zr X (𝟙 _) ≫ dg X) ≫ p₁ X
        rw [Category.assoc, Category.assoc, j₁, (pullback.lift_fst _ _ _ : dg X ≫ p₁ X = 𝟙 _)]
      · show (zr X (𝟙 _) ≫ firstFactorInclusion X) ≫ p₂ X = (zr X (𝟙 _) ≫ dg X) ≫ p₂ X
        rw [Category.assoc, Category.assoc, j₂, (pullback.lift_snd _ _ _ : dg X ≫ p₂ X = 𝟙 _), reassoc_of% (zr_comp_f X (𝟙 _))]
        simp
    have e₁ : firstFactorInclusion X (zr X (𝟙 _) c) = dg X (zr X (𝟙 _) c) := congr($e₀ c)
    show firstFactorInclusion X (zr X (𝟙 _) c) ∈ E
    rw [e₁]; exact hdiag _
  have hsurj : Surjective π := ⟨fun x => by
    obtain ⟨z, hz₁, hz₂, hz₃⟩ := fib_meet hBC X E Wd hdiag hWd x
    exact ⟨⟨z, hz₁, hz₂⟩, hz₃⟩⟩
  have hQ : pullback.fst π π ≫ h = pullback.snd π π ≫ h := by
    have hcd := pullback.condition (f := π) (g := π)
    have hsm : Smooth (pullback.fst π π ≫ π ≫ X.f) := inferInstance
    have : IsReduced (pullback π π) := red_of_smooth R ((pullback.fst π π ≫ π ≫ X.f) ≫ spm sC)
    refine ext_B G.ιB G.dn (pullback.fst π π ≫ π ≫ X.f) Y.f _ _ ?_ ?_ fun {W} c r hc => ?_
    · rw [Category.assoc, add_points_comp_structure]
    · rw [Category.assoc, add_points_comp_structure, reassoc_of% hcd]
    · have h₀ : ((c ≫ pullback.fst π π) ≫ π) ≫ X.f = r ≫ G.ιB := by simpa using hc
      have h₁ : ((c ≫ pullback.snd π π) ≫ π) ≫ X.f = r ≫ G.ιB := by
        rw [Category.assoc, Category.assoc, ← reassoc_of% hcd]; simpa using hc
      rw [← Category.assoc, ← Category.assoc, hH _ r h₀, hH _ r h₁]
      refine sub_points_congr Y _ _ _ _ rfl (G.U0_congr _ _ ?_ rfl) rfl
      rw [Category.assoc, Category.assoc, hcd]
  have hcomp : ∀ {Z : SmallScheme₄} (g₁ g₂ : Z ⟶ GG.toScheme), g₁ ≫ π = g₂ ≫ π → g₁ ≫ h = g₂ ≫ h := fun g₁ g₂ hg => by
    rw [← pullback.lift_fst g₁ g₂ hg, Category.assoc, hQ, ← Category.assoc, pullback.lift_snd]
  let n := EffectiveEpi.desc π h hcomp
  have hn : π ≫ n = h := EffectiveEpi.fac π h hcomp
  refine ⟨n, ?_, fun {W} b r hb => ?_⟩
  · rw [← cancel_epi π, reassoc_of% hn, add_points_comp_structure]
  · rw [← cancel_epi (pullback.fst b π), ← Category.assoc, pullback.condition, Category.assoc, hn]
    have h₀ : (pullback.snd b π ≫ π) ≫ X.f = (pullback.fst b π ≫ r) ≫ G.ιB := by
      rw [← pullback.condition, Category.assoc, Category.assoc, hb]
    rw [hH _ _ h₀, comp_sub_points]
    refine sub_points_congr Y _ _ _ _ (Category.assoc _ _ _) ?_ ?_
    · rw [G.comp_U0]
      exact G.U0_congr _ _ pullback.condition.symm rfl
    · rw [G.comp_U0]
      exact G.U0_congr _ _ ((zr_eq_of_eq X (Category.assoc _ _ _)).trans (comp_zero_point X _ _).symm) rfl

end DerivedPatching.SmoothSchemeStalks
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS
noncomputable section
namespace DerivedPatching.SmoothSchemeStalks

theorem nzd {R C : Type} [CommRing R] [IsDomain R] [CommRing C] (sC : R →+* C) (hsC : Smooth (spm sC)) :
    (nonZeroDivisors R).map sC ≤ nonZeroDivisors C := by
  rintro _ ⟨a, ha, rfl⟩
  have hf : sC.Flat := (Flat.SpecMap_iff (f := CommRingCat.ofHom sC)).1 inferInstance
  let := sC.toAlgebra
  have : Module.Flat R C := hf
  have hr := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C) ha
  refine mem_nonZeroDivisors_iff_right.2 fun x hx => hr ?_
  show a • x = a • 0
  rw [smul_zero, Algebra.smul_def]
  show sC a * x = 0
  rw [mul_comm]
  exact hx

theorem denseRange_spm_of_injective {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Injective f) :
    DenseRange (spm f) := by
  have h : DenseRange (PrimeSpectrum.comap f) := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot f).1 hf]; exact bot_le)
  exact h

theorem fg_lift {C L : Type} [CommRing C] [CommRing L] [Algebra C L] (M : Submonoid C) [IsLocalization M L]
    (hM : M ≤ nonZeroDivisors C) (T : Subalgebra C L) (hT : T.FG) :
    ∃ s ∈ M, ∃ (θ : T →ₐ[C] Localization.Away s) (ρ : Localization.Away s →ₐ[C] L), ρ.comp θ = T.val := by
  classical
  obtain ⟨t, ht, rfl⟩ := Subalgebra.fg_def.1 hT
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset M ht.toFinset
  have hsM : (b : C) ∈ M := b.2
  have hu : ∀ y : Submonoid.powers (b : C), IsUnit (Algebra.ofId C L y) := by
    rintro ⟨_, k, rfl⟩
    show IsUnit (Algebra.ofId C L ((b : C) ^ k))
    rw [map_pow]
    exact (IsLocalization.map_units L b).pow k
  let ρ : Localization.Away (b : C) →ₐ[C] L := IsLocalization.liftAlgHom (M := Submonoid.powers (b : C)) hu
  have hρ : ∀ c : C, ρ (algebraMap C _ c) = algebraMap C L c := fun c => ρ.commutes c
  have hinjL := IsLocalization.injective L hM
  have hinj : Function.Injective ρ := (injective_iff_map_eq_zero ρ).2 fun x hx => by
    obtain ⟨⟨c, y⟩, h⟩ := IsLocalization.surj (Submonoid.powers (b : C)) x
    have h1 : algebraMap C L c = 0 := by
      rw [← hρ, ← h, map_mul, hx, zero_mul]
    have h2 : c = 0 := hinjL (by rw [h1, map_zero])
    rw [h2, map_zero] at h
    exact ((IsLocalization.map_units _ y).mul_left_eq_zero).1 h
  have hle : Algebra.adjoin C t ≤ ρ.range := Algebra.adjoin_le fun a ha => by
    obtain ⟨c, hc⟩ := hb a (ht.mem_toFinset.2 ha)
    let y := IsLocalization.mk' (Localization.Away (b : C)) c (⟨b, Submonoid.mem_powers _⟩ : Submonoid.powers (b : C))
    have h1 : y * algebraMap C _ (b : C) = algebraMap C _ c := IsLocalization.mk'_spec _ _ _
    have h2 := congrArg ρ h1
    rw [map_mul, hρ, hρ, hc, Algebra.smul_def, mul_comm (algebraMap C L _) a] at h2
    exact ⟨y, (IsLocalization.map_units L b).mul_right_cancel h2⟩
  refine ⟨b, hsM, ((AlgEquiv.ofInjective ρ hinj).symm : _ →ₐ[C] _).comp (Subalgebra.inclusion hle), ρ, ?_⟩
  ext x
  have := (AlgEquiv.ofInjective ρ hinj).apply_symm_apply (Subalgebra.inclusion hle x)
  exact congrArg Subtype.val this

theorem specMap_comp_specMap₁₂ {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (h : B →+* D) :
    spm h ≫ spm f = spm (h.comp f) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

section spread
variable {C L : Type} [CommRing C] [CommRing L] [Algebra C L] {g g' : ℕ} {X : AbS C g} {Y : AbS C g'}
  {X' : AbS L g} {Y' : AbS L g'} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A}

theorem spread (M : Submonoid C) [IsLocalization M L] (hM : M ≤ nonZeroDivisors C)
    (hX : IsBC (algebraMap C L) X X' gX) (hY : IsBC (algebraMap C L) Y Y' gY) (Φ : X'.A ⟶ Y'.A)
    (hΦ : Φ ≫ Y'.f = X'.f) [QuasiCompact X.f] [QuasiSeparated X.f] [LocallyOfFinitePresentation Y.f] :
    ∃ s ∈ M, ∃ (ρ : Localization.Away s →ₐ[C] L) (u : pullback X.f (spm (algebraMap C (Localization.Away s))) ⟶ Y.A),
      u ≫ Y.f = pullback.fst _ _ ≫ X.f ∧
      ∀ hc : gX ≫ X.f = (X'.f ≫ spm ρ.toRingHom) ≫ spm (algebraMap C (Localization.Away s)),
        pullback.lift gX (X'.f ≫ spm ρ.toRingHom) hc ≫ u = Φ ≫ gY := by
  let iX := hX.pb.isoPullback
  let iY := hY.pb.isoPullback
  let G₀ : pullback X.f (spm (algebraMap C L)) ⟶ pullback Y.f (spm (algebraMap C L)) := iX.inv ≫ Φ ≫ iY.hom
  have hg : G₀ ≫ pullback.snd _ _ = pullback.snd _ _ := by
    simp only [G₀, iX, iY, Category.assoc, IsPullback.isoPullback_hom_snd, hΦ, IsPullback.isoPullback_inv_snd]
  obtain ⟨T, hT, -, g₀, hg₀, hq⟩ :=
    exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation X.f Y.f G₀ hg ∅
  obtain ⟨s, hs, θ, ρ, hρθ⟩ := fg_lift M hM T hT
  have hαθ : spm θ.toRingHom ≫ spm (algebraMap C T) = spm (algebraMap C (Localization.Away s)) := by
    have h3 : θ.toRingHom.comp (algebraMap C T) = algebraMap C _ := θ.comp_algebraMap
    rw [specMap_comp_specMap₁₂, h3]
  let a : pullback X.f (spm (algebraMap C (Localization.Away s))) ⟶ pullback X.f (spm (algebraMap C T)) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spm θ.toRingHom) (by
      rw [pullback.condition, Category.assoc, hαθ])
  refine ⟨s, hs, ρ, a ≫ g₀ ≫ pullback.fst _ _, ?_, fun hc => ?_⟩
  · simp only [Category.assoc]
    rw [pullback.condition, reassoc_of% hg₀, pullback.lift_snd_assoc, Category.assoc, hαθ, pullback.condition]
  · have hT' : spm ρ.toRingHom ≫ spm θ.toRingHom = spm T.val.toRingHom := by
      have h3 : ρ.toRingHom.comp θ.toRingHom = T.val.toRingHom := congrArg AlgHom.toRingHom hρθ
      rw [specMap_comp_specMap₁₂, h3]
    have hT₂ : T.val.toRingHom.comp (algebraMap C T) = algebraMap C L := T.val.comp_algebraMap
    let q₁ : pullback X.f (spm (algebraMap C L)) ⟶ pullback X.f (spm (algebraMap C T)) :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spm T.val.toRingHom) (by
        rw [pullback.condition, Category.assoc, specMap_comp_specMap₁₂, hT₂])
    let q₂ : pullback Y.f (spm (algebraMap C L)) ⟶ pullback Y.f (spm (algebraMap C T)) :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spm T.val.toRingHom) (by
        rw [pullback.condition, Category.assoc, specMap_comp_specMap₁₂, hT₂])
    have hh := hq q₁ q₂ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    have a₁ : a ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    have a₂ : a ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spm θ.toRingHom := pullback.lift_snd _ _ _
    have q₁₁ : q₁ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    have q₁₂ : q₁ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spm T.val.toRingHom := pullback.lift_snd _ _ _
    have q₂₁ : q₂ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    have i₁ : iX.hom ≫ pullback.fst _ _ = gX := hX.pb.isoPullback_hom_fst
    have i₂ : iX.hom ≫ pullback.snd _ _ = X'.f := hX.pb.isoPullback_hom_snd
    have j₁ : iY.hom ≫ pullback.fst _ _ = gY := hY.pb.isoPullback_hom_fst
    have e : pullback.lift gX (X'.f ≫ spm ρ.toRingHom) hc ≫ a = iX.hom ≫ q₁ := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, a₁, q₁₁, i₁, pullback.lift_fst]
      · rw [Category.assoc, Category.assoc, a₂, q₁₂, pullback.lift_snd_assoc, reassoc_of% i₂, Category.assoc, hT']
    rw [reassoc_of% e, reassoc_of% hh, q₂₁]
    simp only [G₀, Category.assoc, j₁, Iso.hom_inv_id_assoc]

end spread

end DerivedPatching.SmoothSchemeStalks
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def HeckeMapsOverDedekind : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀),
  Function.Injective s₀ → i.Ok s₀ → i'.Ok s₀ → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) →
  IsUnit (i.m : R) → IsUnit (i'.m : R) → Smooth S.f → Smooth S'.f →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ IsFinite a ∧ Etale a ∧
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : R →+* Ω) (p p' : InfiniteLevelPoint₃ D (s.comp s₀))
      (u : NaiveModuliObject₃ i' Ω) (u' : NaiveModuliObject₃ i Ω) (x : Sp Ω ⟶ S'.X), Function.Injective s → Rel δ p p' → IsImageAtLevel₃ i' p u → IsImageAtLevel₃ i p' u' →
      x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u') ∧
    IsogCl S S' δ a
def GraphClosed : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X Y XK YK : SmallScheme₄) (f : X ⟶ Sp R)
  (g : Y ⟶ Sp R) (fK : XK ⟶ Sp K) (gK : YK ⟶ Sp K) (jX : XK ⟶ X) (jY : YK ⟶ Y) (aK : XK ⟶ YK),
  IsPullback jX fK f (spm (algebraMap R K)) → IsPullback jY gK g (spm (algebraMap R K)) → IsSeparated gK →
  aK ≫ gK = fK → ∀ (h₁ : jX ≫ f = (aK ≫ jY) ≫ g)
    (h₂ : pullback.lift jX (aK ≫ jY) h₁ ≫ pullback.fst f g ≫ f = fK ≫ spm (algebraMap R K)),
    IsClosedImmersion (pullback.lift _ fK h₂)
def ProperMonoIso : Prop := ∀ (R K : Type) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (X XK Z : SmallScheme₄) (f : X ⟶ Sp R) (fK : XK ⟶ Sp K) (j : XK ⟶ X) (q : Z ⟶ X) (s : XK ⟶ Z),
  IsPullback j fK f (spm (algebraMap R K)) → Flat f → IsProper q → Mono q → s ≫ q = j → IsIso q
def FlatCorrValuativeProper : Prop := ∀ (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] (X X' C : SmallScheme₄) (f : X ⟶ Sp R)
  (f' : X' ⟶ Sp R) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (c : C ⟶ X) (c' : C ⟶ X')
  (h : c' ≫ f' = c ≫ f), IsFiniteOverQuasiProjective f' → LocallyOfFiniteType f' → IsFinite (pullback.lift c' c h) → Flat (c ≫ f) →
  (∀ (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ X) (z : Sp L ⟶ C) (s : R →+* T), x ≫ f = spm s → Function.Injective s →
    z ≫ c = spm (algebraMap T L) ≫ x →
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ X'),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧ spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ c') →
  IsProper c
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
def IsGenericFibreModel {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) {K : Type} [Field K] [Algebra R K]
    (SK : Sh i ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) : Prop :=
  IsPullback j SK.f S.f (spm (algebraMap R K)) ∧ j ≫ S.c = SK.c ≫ jM ∧
    ∀ (T : Type) [CommRing T] (s : K →+* T) (u : NaiveModuliObject₃ i T), SK.pt s u ≫ jM = S.pt (s.comp (algebraMap R K)) u
def HeckeModelHypotheses₂ {i i' : Lev D} (δ : D.G) {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (S' : Sh i' s₀) {K : Type}
    [Field K] [Algebra R K] (SK : Sh i ((algebraMap R K).comp s₀)) (S'K : Sh i' ((algebraMap R K).comp s₀))
    (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M) (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) : Prop :=
  Function.Injective s₀ ∧ i.Ok s₀ ∧ i'.Ok s₀ ∧ (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) ∧ IsUnit (i.m : R) ∧
    IsUnit (i'.m : R) ∧ IsGenericFibreModel S SK jM j ∧ IsGenericFibreModel S' S'K jM' j' ∧ HeckePointDescription SK S'K δ aK ∧ IsogCl SK S'K δ aK
def HeckeGraphClosureMono : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (Z : SmallScheme₄) (c : Z ⟶ pullback S'.f S.f) (jZ : S'K.X ⟶ Z),
  HeckeModelHypotheses₂ δ S S' SK S'K jM j jM' j' aK → IsClosedImmersion c → jZ ≫ c ≫ pullback.fst S'.f S.f = j' →
  jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j →
  IsPullback jZ S'K.f (c ≫ pullback.fst S'.f S.f ≫ S'.f) (spm (algebraMap R K)) →
  Flat (c ≫ pullback.fst S'.f S.f ≫ S'.f) →
  Mono (c ≫ pullback.fst S'.f S.f) ∧
  ∀ (T L : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field L] [CharZero L] [Algebra T L]
    [IsFractionRing T L] (x : Sp T ⟶ S'.X) (z : Sp L ⟶ Z) (s : R →+* T), x ≫ S'.f = spm s →
    Function.Injective s → z ≫ c ≫ pullback.fst S'.f S.f = spm (algebraMap T L) ≫ x →
    ∃ (T' L' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsLocalRing T') (_ : Field L') (_ : Algebra T' L')
      (_ : IsFractionRing T' L') (φ : T →+* T') (_ : IsLocalHom φ) (χ : L →+* L') (x' : Sp T' ⟶ S.X),
      χ.comp (algebraMap T L) = (algebraMap T' L').comp φ ∧
      spm (algebraMap T' L') ≫ x' = spm χ ≫ z ≫ c ≫ pullback.snd S'.f S.f
def HkExt : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (a : S'.X ⟶ S.X),
  HeckeModelHypotheses₂ δ S S' SK S'K jM j jM' j' aK → a ≫ S.f = S'.f → j' ≫ a = aK ≫ j →
  IsFinite a ∧ Etale a ∧ HeckePointDescription S S' δ a ∧ IsogCl S S' δ a
namespace WeakIsogenyClause
theorem isog_weak {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G}
    {a : S'.X ⟶ S.X} (h : IsogCl S S' δ a) :
    ∀ (T : Type) [CommRing T] (x : Sp T ⟶ S'.X) (s : R →+* T) (u : NaiveModuliObject₃ i' T) (u' : NaiveModuliObject₃ i T)
      (U : S'.X.Opens), IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u' →
      ∃ (m : ℕ) (φ : Hom u.X u'.X) (ψ : Hom u'.X u.X), 0 < m ∧ IsOrderLinearHom u.ι u'.ι φ ∧ Hom.comp ψ φ = m • Hom.id _ := by
  obtain ⟨_m, n, -, hn, -, -, H⟩ := h
  intro T _ x s u u' U hU hxU hx hx'
  obtain ⟨φ, ψ, h1, -, h2, -⟩ := H T x s u u' U hU hxU hx hx'
  exact ⟨n, φ, ψ, hn, h1, h2⟩
end WeakIsogenyClause
theorem hecke_maps_of_field_of_dedekind (hF : HeckeMapsOverField) (hD : HeckeMapsOverDedekind) : HeckeR := by
  intro k _ _ D i i' δ R _ _ _ _ s₀ S S' hs₀ hi hi' hK hR hm hm' hsmS hsm hMa
  rcases hR with hR | hR
  · obtain ⟨a, h1, h2, h3, h4, h5⟩ := hD k D i i' δ R s₀ S S' hs₀ hi hi' hK hm hm' hsmS hsm hMa
    exact ⟨a, h1, h2, h3, h4, WeakIsogenyClause.isog_weak h5⟩
  · obtain ⟨a, h1, h2, h3, h4, h5⟩ := hF k D i i' δ R s₀ S S' hs₀ hK hMa hR
    exact ⟨a, h1, h2, h3, fun Ω _ _ _ s p p' u u' x _ => h4 Ω s p p' u u' x, WeakIsogenyClause.isog_weak h5⟩
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def HomSpread : Prop := ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (C : Type) [CommRing C] [IsNoetherianRing C]
  (sC : R →+* C), Smooth (spm sC) → ∀ (g g' : ℕ) (X : AbS C g) (Y : AbS C g')
  (X' : AbS (Localization ((nonZeroDivisors R).map sC)) g) (Y' : AbS (Localization ((nonZeroDivisors R).map sC)) g')
  (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A), IsBC (algebraMap C _) X X' gX → IsBC (algebraMap C _) Y Y' gY →
  ∀ Φ' : Hom X' Y', ∃ Φ : Hom X Y, Hom.m Φ' ≫ gY = gX ≫ Hom.m Φ ∧
    ∀ Φ₂ : Hom X Y, Hom.m Φ' ≫ gY = gX ≫ Hom.m Φ₂ → Φ₂ = Φ
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
def IsogClN {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (S' : Sh i' s₀) (δ : D.G)
    (a : S'.X ⟶ S.X) (m n : ℕ) : Prop :=
  ∀ (T : Type) [CommRing T] (x : Sp T ⟶ S'.X) (s : R →+* T) (u : NaiveModuliObject₃ i' T) (u' : NaiveModuliObject₃ i T)
    (U : S'.X.Opens), IsAffineOpen U → ⊤ ≤ x ⁻¹ᵁ U → x ≫ S'.c = S'.pt s u → x ≫ a ≫ S.c = S.pt s u' →
    ∃ (φ : Hom u.X u'.X) (ψ : Hom u'.X u.X), IsOrderLinearHom u.ι u'.ι φ ∧ IsOrderLinearHom u'.ι u.ι ψ ∧ Hom.comp ψ φ = n • Hom.id _ ∧
      Hom.comp φ ψ = n • Hom.id _ ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : T →+* Ω) (v : NaiveModuliObject₃ i' Ω) (v' : NaiveModuliObject₃ i Ω)
        (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φΩ : Hom v.X v'.X) (p p' : InfiniteLevelPoint₃ D ((σ.comp s).comp s₀))
        (θ : Hom p.X v.X) (θ' : Hom p'.X v'.X), Function.Injective (σ.comp s) → u.IsNaiveObjectBaseChange₃ σ v g → u'.IsNaiveObjectBaseChange₃ σ v' g' →
        Hom.m φΩ ≫ g' = g ≫ Hom.m φ →
        Rel δ p p' → IsLevelImageBy i' p v θ → IsLevelImageBy i p' v' θ' →
        ∀ y, Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y))
theorem isogCl_iff {i i' : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} {S : Sh i s₀} {S' : Sh i' s₀} {δ : D.G}
    {a : S'.X ⟶ S.X} : IsogCl S S' δ a ↔ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ∣ n ∧ IsUnit (n : R) ∧ IsogClN S S' δ a m n :=
  Iff.rfl
def IsogExtU : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (a : S'.X ⟶ S.X),
  HeckeModelHypotheses₂ δ S S' SK S'K jM j jM' j' aK →
  (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ∣ n ∧ IsUnit (n : R) ∧ IsogClN SK S'K δ aK m n) →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  Smooth S.f → Smooth S'.f → a ≫ S.f = S'.f → j' ≫ a = aK ≫ j → IsogCl S S' δ a
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace HeckeMapPointExt
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {R K : Type} [CommRing R] [Field K] [Algebra R K]
  {s₀ : 𝓞 k →+* R}

theorem specMap_comp_eq₆ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    spm (ψ.comp φ) = spm ψ ≫ spm φ := by
  simp [spm, Spec.map_comp]

theorem pt_gen {i : Lev D} {S : Sh i s₀} {SK : Sh i ((algebraMap R K).comp s₀)} {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X}
    (h : IsGenericFibreModel S SK jM j) {Ω : Type} [CommRing Ω] (sK : K →+* Ω) (x : Sp Ω ⟶ SK.X) (hx : x ≫ SK.f = spm sK)
    (u : NaiveModuliObject₃ i Ω) (e : x ≫ j ≫ S.c = S.pt (sK.comp (algebraMap R K)) u) : x ≫ SK.c = SK.pt sK u := by
  obtain ⟨w, hw⟩ := SK.pt_surj sK (x ≫ SK.c) (by rw [Category.assoc]; exact hx)
  have e' : S.pt (sK.comp (algebraMap R K)) w = S.pt (sK.comp (algebraMap R K)) u := by
    rw [← h.2.2 Ω sK w, hw, ← e, h.2.1, Category.assoc]
  rw [← hw]
  exact (SK.pt_iff sK w u).2 ((S.pt_iff _ w u).1 e')

theorem heckePointDescription_ext [IsDomain R] [IsFractionRing R K] {i i' : Lev D} {δ : D.G} {S : Sh i s₀} {S' : Sh i' s₀}
    {SK : Sh i ((algebraMap R K).comp s₀)} {S'K : Sh i' ((algebraMap R K).comp s₀)} {jM : SK.M ⟶ S.M} {j : SK.X ⟶ S.X}
    {jM' : S'K.M ⟶ S'.M} {j' : S'K.X ⟶ S'.X} {aK : S'K.X ⟶ SK.X} {a : S'.X ⟶ S.X} (h : IsGenericFibreModel S SK jM j)
    (h' : IsGenericFibreModel S' S'K jM' j') (hk : HeckePointDescription SK S'K δ aK) (h₁ : a ≫ S.f = S'.f) (ha : j' ≫ a = aK ≫ j) :
    HeckePointDescription S S' δ a := by
  refine ⟨h₁, fun Ω _ _ _ s p p' u u' x hs hr hu hu' hx => ?_⟩
  obtain ⟨sK, rfl⟩ : ∃ sK : K →+* Ω, sK.comp (algebraMap R K) = s :=
    ⟨IsFractionRing.lift hs, RingHom.ext fun r => IsFractionRing.lift_algebraMap hs r⟩
  have hf : x ≫ S'.f = spm sK ≫ spm (algebraMap R K) := by
    rw [← specMap_comp_eq₆, ← Category.assoc, hx, S'.pt_over]
  let y := h'.1.lift x (spm sK) hf
  have hy : y ≫ j' = x := h'.1.lift_fst _ _ _
  have hy' : y ≫ S'K.f = spm sK := h'.1.lift_snd _ _ _
  have e := pt_gen h' sK y hy' u (by rw [← Category.assoc, hy, hx])
  have e2 := hk.2 Ω sK p p' u u' y sK.injective hr hu hu' e
  rw [← hy, Category.assoc, ← Category.assoc j', ha, ← h.2.2 Ω sK u', ← e2]
  simp only [Category.assoc, h.2.1]

end HeckeMapPointExt
end MiddleDegreeVanishing.SG
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
def HeckeMapExtends : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X), HeckeModelHypotheses₂ δ S S' SK S'K jM j jM' j' aK →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) → Smooth S.f → Smooth S'.f →
  ∃ a : S'.X ⟶ S.X, a ≫ S.f = S'.f ∧ j' ≫ a = aK ≫ j
def IsogExtR : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (a : S'.X ⟶ S.X), HeckeModelHypotheses₂ δ S S' SK S'K jM j jM' j' aK →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) → Smooth S.f → Smooth S'.f →
  a ≫ S.f = S'.f → j' ≫ a = aK ≫ j → IsogCl S S' δ a
def HeckeExtensionOverDedekind : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (R : Type)
  [CommRing R] [IsDedekindDomain R] [CharZero R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  (s₀ : 𝓞 k →+* R) (S : Sh i s₀) (S' : Sh i' s₀) (SK : Sh i ((algebraMap R K).comp s₀))
  (S'K : Sh i' ((algebraMap R K).comp s₀)) (jM : SK.M ⟶ S.M) (j : SK.X ⟶ S.X) (jM' : S'K.M ⟶ S'.M)
  (j' : S'K.X ⟶ S'.X) (aK : S'K.X ⟶ SK.X) (a : S'.X ⟶ S.X), HeckeModelHypotheses₂ δ S S' SK S'K jM j jM' j' aK →
  (∃ M : ℕ, 0 < M ∧ IsUnit (M : R) ∧ ∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) → Smooth S.f → Smooth S'.f →
  a ≫ S.f = S'.f → j' ≫ a = aK ≫ j → IsFinite a ∧ Etale a ∧ HeckePointDescription S S' δ a ∧ IsogCl S S' δ a
namespace HeckeMapPointExt
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
  {s₀ : 𝓞 k →+* R}

theorem hecke (hm : HeckeMapExtends) (rf : HeckeMapsOverField) (se : ShEx) (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (hs₀ : Function.Injective s₀) {M : ℕ} (hM : 0 < M) (hu : IsUnit (M : R)) (l₁ l₂ : Lev D) (A : Sh l₁ s₀) (B : Sh l₂ s₀)
    (ε : D.G) (o₁ : l₁.Ok s₀) (o₂ : l₂.Ok s₀) (m₁ : IsUnit (l₁.m : R)) (m₂ : IsUnit (l₂.m : R))
    (hc : ∀ b ∈ l₁.K, ε⁻¹ * b * ε ∈ l₂.K) (hε : ∀ y ∈ D.Λ, M • ε • y ∈ D.Λ ∧ M • ε⁻¹ • y ∈ D.Λ)
    (sA : Smooth A.f) (sB : Smooth B.f) : ∃ b : A.X ⟶ B.X, HeckePointDescription B A ε b := by
  have inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have : CharZero K := charZero_of_injective_algebraMap inj
  obtain ⟨AK, jMA, jA, a1, a2, a3⟩ := (se k D l₁ R s₀ hs₀ o₁).2 A |>.1 K (nonZeroDivisors R)
  obtain ⟨BK, jMB, jB, b1, b2, b3⟩ := (se k D l₂ R s₀ hs₀ o₂).2 B |>.1 K (nonZeroDivisors R)
  have hK : Function.Injective ((algebraMap R K).comp s₀) := inj.comp hs₀
  obtain ⟨aK, h1, -, -, h4, h5⟩ := rf k D l₂ l₁ ε K ((algebraMap R K).comp s₀) BK AK hK hc
    ⟨M, hM, (Nat.cast_ne_zero.2 hM.ne').isUnit, hε⟩ fun x hx => hx.isUnit
  have hp : HeckePointDescription BK AK ε aK := ⟨h1, fun Ω _ _ _ s p p' u u' x _ => h4 Ω s p p' u u' x⟩
  have gA : IsGenericFibreModel A AK jMA jA := ⟨a1, a2, a3⟩
  have gB : IsGenericFibreModel B BK jMB jB := ⟨b1, b2, b3⟩
  obtain ⟨b, e1, e2⟩ := hm k D l₂ l₁ ε R K s₀ B A BK AK jMB jB jMA jA aK
    ⟨hs₀, o₂, o₁, hc, m₂, m₁, gB, gA, hp, h5⟩ ⟨M, hM, hu, hε⟩ sB sA
  exact ⟨b, heckePointDescription_ext gB gA hp e1 e2⟩

end HeckeMapPointExt

theorem heckeExtensionOverDedekind_of_overField (et : EtForR) (cr : HeckeCompR) (etr : EtTrick) (se : ShEx) (rf : HeckeMapsOverField) (hm : HeckeMapExtends)
    (ie : IsogExtR) : HeckeExtensionOverDedekind := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK a hd hM sm sm' h₁ h₂
  obtain ⟨hs₀, o, o', -, m, m', g, g', hp, -⟩ := id hd
  have hpa := HeckeMapPointExt.heckePointDescription_ext g g' hp h₁ h₂
  obtain ⟨M, hM0, hu, hδ⟩ := id hM
  obtain ⟨e1, e2⟩ := HeckeMapPointExt.core et cr etr se hs₀ S S' o o' m m' hM0 hu hδ sm sm'
    (fun l₁ l₂ A B ε => HeckeMapPointExt.hecke hm rf se K hs₀ hM0 hu l₁ l₂ A B ε) a hpa
  exact ⟨e1, e2, hpa, ie k D i i' δ R K s₀ S S' SK S'K jM j jM' j' aK a hd hM sm sm' h₁ h₂⟩

end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels
def IsogPtsN : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i i' : Lev D) (δ : D.G) (K : Type)
  [Field K] [CharZero K] (s₀ : 𝓞 k →+* K) (S : Sh i s₀) (S' : Sh i' s₀) (a : S'.X ⟶ S.X),
  Function.Injective s₀ → (∀ a ∈ i'.K, δ⁻¹ * a * δ ∈ i.K) → IsHeckeMap₃ S' S δ a →
  ∀ M : ℕ, 0 < M → (∀ y ∈ D.Λ, M • δ • y ∈ D.Λ ∧ M • δ⁻¹ • y ∈ D.Λ) →
  ∃ N m : ℕ, 0 < N ∧ 0 < m ∧ (∀ p : ℕ, p.Prime → p ∣ N → p ∣ M * (i.n * i.m) * (i'.n * i'.m)) ∧ m ∣ N ^ 2 ∧
    IsogClN S S' δ a m (N ^ 2)
end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels

theorem graphClosed_holds₂ : GraphClosed := by
  intro R K _ _ _ X Y XK YK f g fK gK jX jY aK hX hY hs hk h₁ h₂
  have hP := IsPullback.of_hasPullback f g
  have hQ := IsPullback.of_hasPullback (pullback.fst f g ≫ f) (spm (algebraMap R K))
  set u := pullback.fst (pullback.fst f g ≫ f) (spm (algebraMap R K)) with hu
  set w := pullback.snd (pullback.fst f g ≫ f) (spm (algebraMap R K)) with hw
  let π := hX.lift (u ≫ pullback.fst f g) w (by simpa using hQ.w)
  have π₁ : π ≫ jX = u ≫ pullback.fst f g := hX.lift_fst _ _ _
  have π₂ : π ≫ fK = w := hX.lift_snd _ _ _
  have H1 : IsPullback u π (pullback.fst f g) jX :=
    IsPullback.of_bot (by rw [π₂]; exact hQ) π₁.symm hX
  have H2 := H1.paste_horiz hP.flip
  have e₀ : (u ≫ pullback.snd f g) ≫ g = (π ≫ fK) ≫ spm (algebraMap R K) := by
    rw [Category.assoc, ← hP.w, π₂, ← hQ.w]
  let q := hY.lift (u ≫ pullback.snd f g) (π ≫ fK) e₀
  have q₁ : q ≫ jY = u ≫ pullback.snd f g := hY.lift_fst _ _ _
  have q₂ : q ≫ gK = π ≫ fK := hY.lift_snd _ _ _
  have H3 : IsPullback q π gK fK :=
    IsPullback.of_right (by rw [q₁, ← hX.w]; exact H2) q₂ hY
  have hsep : IsSeparated π := MorphismProperty.of_isPullback (P := @IsSeparated) H3 hs
  have e : pullback.lift (pullback.lift jX (aK ≫ jY) h₁) fK h₂ ≫ π = 𝟙 _ := by
    apply hX.hom_ext
    · rw [Category.assoc, π₁, Category.id_comp, hu, pullback.lift_fst_assoc, pullback.lift_fst]
    · rw [Category.assoc, π₂, Category.id_comp, hw, pullback.lift_snd]
  have hc : IsClosedImmersion (pullback.lift (pullback.lift jX (aK ≫ jY) h₁) fK h₂ ≫ π) := by
    rw [e]; infer_instance
  exact MorphismProperty.of_postcomp (W := @IsClosedImmersion) (W' := @IsSeparated) _ π hsep hc

theorem properMonoIso_holds₂ : ProperMonoIso := by
  intro R K _ _ _ _ _ X XK Z f fK j q s hX hf hp hm hs
  have : IsClosedImmersion q := (IsClosedImmersion.iff_isProper_and_mono q).2 ⟨hp, hm⟩
  exact (((clos_holds R K).2 X XK f fK j hX).1 Z q) ⟨s, hs⟩

end MiddleDegreeVanishing.SG
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitaryShimuraModels UnitaryShimuraModels.AbS
noncomputable section
namespace DerivedPatching.SmoothSchemeStalks

theorem zero_point_comp_baseChange₂ {A A' : Type} [CommRing A] [CommRing A'] {φ : A →+* A'} {g : ℕ} {X : AbS A g} {X' : AbS A' g}
    {gA : X'.A ⟶ X.A} (h : IsBC φ X X' gA) {T : SmallScheme₄} (t' : T ⟶ Sp A') :
    (0 : X'.Pt t').1 ≫ gA = zr X (t' ≫ spm φ) := by
  have hz : ((0 : X'.Pt t').1 ≫ gA) ≫ X.f = t' ≫ spm φ := by
    rw [Category.assoc, h.pb.w, ← Category.assoc, (0 : X'.Pt t').2]
  have h1 : mk X _ _ hz + mk X _ _ hz = mk X _ _ hz := by
    refine Subtype.ext ?_
    have := h.add t' (0 : X'.Pt t') 0
    rw [add_zero] at this
    exact this.symm
  have h2 : mk X _ _ hz = 0 := add_eq_left.1 h1
  exact congrArg Subtype.val h2

end DerivedPatching.SmoothSchemeStalks

namespace MiddleDegreeVanishing.SG
open DerivedPatching.SmoothSchemeStalks

theorem homSpread_holds₂ : HomSpread := by
  intro R _ _ C _ _ sC hsC g g' X Y X' Y' gX gY hX hY Φ'
  let M := (nonZeroDivisors R).map sC
  have hM : M ≤ nonZeroDivisors C := nzd sC hsC
  have hs : Smooth X.f := X.bundle.smooth
  have hsY : Smooth Y.f := Y.bundle.smooth
  have hpX : IsProper X.f := X.bundle.proper
  have hpY : IsProper Y.f := Y.bundle.proper
  let L := Localization M
  obtain ⟨s, hsM, ρ, u, hov, hcomp⟩ := spread M hM hX hY (Hom.m Φ') (Hom.over Φ')
  let ιB := spm (algebraMap C (Localization.Away s))
  have hinj : Function.Injective (algebraMap C (Localization.Away s)) :=
    IsLocalization.injective _ (Submonoid.powers_le.2 (hM hsM))
  let G : MorphismOverDenseBase X Y := ⟨Sp (Localization.Away s), ιB, inferInstance, denseRange_spm_of_injective _ hinj, u, hov⟩
  obtain ⟨n, hn, hchar⟩ := G.extend _root_.UnitaryShimuraModels.bcEx_holds R sC hsC hs
  let αL := spm (algebraMap C L)
  have dL : DenseRange αL := denseRange_spm_of_injective _ (IsLocalization.injective L hM)
  have hrX : IsReduced X.A := red_of_smooth R (X.f ≫ spm sC)
  have hrP : IsReduced (PP X) := red_of_smooth R (tP X ≫ spm sC)
  let r₀ : X'.A ⟶ Sp (Localization.Away s) := X'.f ≫ spm ρ.toRingHom
  have hρ : spm ρ.toRingHom ≫ ιB = αL := by
    have h3 : ρ.toRingHom.comp (algebraMap C _) = algebraMap C L := ρ.comp_algebraMap
    rw [DerivedPatching.SmoothSchemeStalks.specMap_comp_specMap₁₂, h3]
  have hr₀ : r₀ ≫ ιB = X'.f ≫ αL := by simp only [r₀, Category.assoc, hρ]
  have hc : gX ≫ X.f = r₀ ≫ ιB := by rw [hr₀]; exact hX.pb.w
  have hgen : ∀ {W : SmallScheme₄} (c : W ⟶ X'.A) (h₁), G.U0 (c ≫ gX) (c ≫ r₀) h₁ = c ≫ Hom.m Φ' ≫ gY := fun c h₁ => by
    rw [← hcomp hc, ← G.comp_U0 c gX r₀ hc]
    rfl
  have hKey : gX ≫ n = Hom.m Φ' ≫ gY := by
    have hz : zr X (r₀ ≫ ιB) = (0 : X'.Pt X'.f).1 ≫ gX := (zr_eq_of_eq X hr₀).trans (zero_point_comp_baseChange₂ hX X'.f).symm
    have z₂ : (0 : X'.Pt X'.f).1 ≫ X'.f = X'.f := (0 : X'.Pt X'.f).2
    have hzr : (0 : X'.Pt X'.f).1 ≫ r₀ = r₀ := by simp only [r₀]; rw [← Category.assoc, z₂]
    have hz₁ : ((0 : X'.Pt X'.f).1 ≫ gX) ≫ X.f = ((0 : X'.Pt X'.f).1 ≫ r₀) ≫ ιB := by
      rw [← hz, hzr, zr_comp_f]
    have U0z : G.U0 (zr X (r₀ ≫ ιB)) r₀ (zr_comp_f X _) = zr Y (r₀ ≫ ιB) := by
      calc G.U0 (zr X (r₀ ≫ ιB)) r₀ (zr_comp_f X _) = G.U0 ((0 : X'.Pt X'.f).1 ≫ gX) ((0 : X'.Pt X'.f).1 ≫ r₀) hz₁ :=
            G.U0_congr _ _ hz hzr.symm
        _ = (0 : X'.Pt X'.f).1 ≫ Hom.m Φ' ≫ gY := hgen _ _
        _ = (0 : Y'.Pt X'.f).1 ≫ gY := by
            rw [← Category.assoc]
            exact congrArg (· ≫ gY) (congrArg Subtype.val (map_zero (Hom.app Φ' X'.f)))
        _ = zr Y (X'.f ≫ αL) := zero_point_comp_baseChange₂ hY X'.f
        _ = zr Y (r₀ ≫ ιB) := (zr_eq_of_eq Y hr₀).symm
    have hU : G.U0 gX r₀ hc = Hom.m Φ' ≫ gY := hcomp hc
    have hx' : (Hom.m Φ' ≫ gY) ≫ Y.f = r₀ ≫ ιB := by rw [← hU]; exact G.U0_comp_structure _ _ _
    rw [hchar gX r₀ hc]
    exact (sub_points_congr Y _ _ hx' (zr_comp_f Y _) rfl hU U0z).trans (sb_zr_eq_self Y _ _ hx' _)
  have lft : ∀ {W : SmallScheme₄} (c : W ⟶ X.A) (r : W ⟶ Sp L), c ≫ X.f = r ≫ αL →
      ∃ c' : W ⟶ X'.A, c' ≫ gX = c ∧ c' ≫ X'.f = r := fun c r h =>
    ⟨hX.pb.lift c r h, hX.pb.lift_fst _ _ _, hX.pb.lift_snd _ _ _⟩
  let A := ad X (tP X) (p₁ X) (p₂ X) rfl (snd_proj_comp_structure X)
  have hAov : A ≫ X.f = tP X := add_points_comp_structure _ _ _ _ _ _
  have ovn₁ : (p₁ X ≫ n) ≫ Y.f = tP X := by rw [Category.assoc, hn]
  have ovn₂ : (p₂ X ≫ n) ≫ Y.f = tP X := by rw [Category.assoc, hn, snd_proj_comp_structure]
  have hAn : A ≫ n = ad Y (tP X) (p₁ X ≫ n) (p₂ X ≫ n) ovn₁ ovn₂ := by
    refine ext_B αL dL (tP X) Y.f _ _ (by rw [Category.assoc, hn, hAov]) (add_points_comp_structure _ _ _ _ _ _) fun {W} c r hcr => ?_
    have h₁ : (c ≫ p₁ X) ≫ X.f = r ≫ αL := by rw [Category.assoc]; exact hcr
    have h₂ : (c ≫ p₂ X) ≫ X.f = r ≫ αL := by rw [Category.assoc, snd_proj_comp_structure]; exact hcr
    obtain ⟨c₁, e₁, f₁⟩ := lft _ r h₁
    obtain ⟨c₂, e₂, f₂⟩ := lft _ r h₂
    let x' : X'.Pt r := mk X' r c₁ f₁
    let y' : X'.Pt r := mk X' r c₂ f₂
    have a₁ := hX.add r x' y'
    have a₂ := hY.add r (Hom.app Φ' r x') (Hom.app Φ' r y')
    have b₁ : c ≫ A = (x' + y').1 ≫ gX := by
      rw [a₁]
      show c ≫ A = ad X (r ≫ αL) (c₁ ≫ gX) (c₂ ≫ gX) _ _
      rw [comp_ad]
      exact ad_congr X _ _ _ _ hcr e₁.symm e₂.symm
    have b₂ : (x' + y').1 ≫ Hom.m Φ' = (Hom.app Φ' r x' + Hom.app Φ' r y').1 :=
      congrArg Subtype.val (map_add (Hom.app Φ' r) x' y')
    rw [← Category.assoc, b₁, Category.assoc, hKey, comp_ad, ← Category.assoc, b₂, a₂]
    show ad Y (r ≫ αL) ((c₁ ≫ Hom.m Φ') ≫ gY) ((c₂ ≫ Hom.m Φ') ≫ gY) _ _ = _
    refine ad_congr Y _ _ _ _ hcr.symm ?_ ?_
    · rw [Category.assoc, ← hKey, ← Category.assoc, e₁, Category.assoc]
    · rw [Category.assoc, ← hKey, ← Category.assoc, e₂, Category.assoc]
  have hadd : IsHom X Y ⟨n, hn⟩ := by
    intro T t x y
    let l : T ⟶ PP X := pullback.lift x.1 y.1 (x.2.trans y.2.symm)
    have l₁ : l ≫ p₁ X = x.1 := pullback.lift_fst _ _ _
    have l₂ : l ≫ p₂ X = y.1 := pullback.lift_snd _ _ _
    have ht : l ≫ tP X = t := by
      show l ≫ p₁ X ≫ X.f = t
      rw [reassoc_of% l₁]
      exact x.2
    have e₁ : (x + y).1 = l ≫ A := by
      show ad X t x.1 y.1 x.2 y.2 = l ≫ A
      rw [comp_ad]
      exact ad_congr X _ _ _ _ ht.symm l₁.symm l₂.symm
    refine Subtype.ext ?_
    show (x + y).1 ≫ n = ad Y t (x.1 ≫ n) (y.1 ≫ n) _ _
    rw [e₁, Category.assoc, hAn, comp_ad]
    exact ad_congr Y _ _ _ _ ht (by rw [← Category.assoc, l₁]) (by rw [← Category.assoc, l₂])
  refine ⟨⟨⟨n, hn⟩, hadd⟩, hKey.symm, fun Φ₂ h₂ => Hom.ext' ?_⟩
  refine ext_B αL dL X.f Y.f _ _ (Hom.over Φ₂) hn fun {W} c r hcr => ?_
  obtain ⟨c', e, -⟩ := lft c r hcr
  show c ≫ Hom.m Φ₂ = c ≫ n
  rw [← e, Category.assoc, Category.assoc, ← h₂, hKey]

end MiddleDegreeVanishing.SG

end
end
