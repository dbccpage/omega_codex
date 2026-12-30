import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.Nagata
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.Deformations
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.SeparatingForms
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.RegularSequences
namespace ArtinSoluble.CA
open IsLocalRing

theorem charP_of_map (p : ℕ) [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] [CharP R p] (f : R →+* S) :
    CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast f, CharP.cast_eq_zero, map_zero])

theorem residue_bijective {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsAlgClosed (ResidueField R)]
    (f : R →+* S) (hf : ((residue S).comp f).Finite) : ∃ _ : IsLocalHom f, Function.Bijective (ResidueField.map f) := by
  have := Ideal.bot_isMaximal (K := ResidueField S)
  have hk := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ hf.to_isIntegral ⊥)
  have : IsLocalHom f := ⟨fun a h => by_contra fun ha => (h.map (residue S)).ne_zero (hk.ge ha)⟩
  exact ⟨this, IsAlgClosed.ringHom_bijective_of_isIntegral _ (.tower_top (residue R) _ hf.to_isIntegral)⟩

theorem perfectField_of_finite {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsAlgClosed (ResidueField R)]
    (f : R →+* S) (hf : f.Finite) : PerfectField (ResidueField S) := by
  obtain ⟨_, h⟩ := residue_bijective f ((RingHom.Finite.of_surjective _ residue_surjective).comp hf)
  exact perfectField_of_equiv (.ofBijective _ h)

section
open Seq
variable (p : ℕ) [Fact p.Prime] {D : Type} [CommRing D] [IsDomain D] [IsCNL D] [CharP D p] [PerfectField (ResidueField D)]

include p in
theorem exists_colon_killer : ∃ (d : ℕ) (x : Fin d → D) (c : D), c ≠ 0 ∧ Prim (maximalIdeal D) x ∧
    ∀ (q : ℕ) s i, i ∉ s → ∀ b, x i ^ q * b ∈ SubfamilySpan (fun j => x j ^ q) s → c * b ∈ SubfamilySpan (fun j => x j ^ q) s := by
  have := charP_of_map p (residue D)
  obtain ⟨V, _, _, d, f, hf, hi, hV, -⟩ := cohen p D
  have : CharP V p := (f.comp MvPowerSeries.C).charP (hi.comp MvPowerSeries.C_injective) p
  have hr := radical_map_maximalIdeal hf.to_isIntegral
  rw [maximalIdeal_mvPowerSeries, hV, CharP.cast_eq_zero, Ideal.span_singleton_zero, ← RingHom.ker, ker_constantCoeff, map_span_range] at hr
  algebraize [f]
  obtain ⟨c, r, ℓ, e, c0, hc⟩ := exists_almost_basis (MvPowerSeries (Fin d) V) D
  refine ⟨d, _, f c, (map_ne_zero_iff f hi).2 c0, ⟨span_range_le.1 (Ideal.le_radical.trans hr.le), hr.ge⟩, fun q s i hs b hb => ?_⟩
  have hm : ∀ a b, f a * b ∈ SubfamilySpan (fun j => f (.X j) ^ q) s ↔
      a • b ∈ (SubfamilySpan (fun j => (.X j ^ q : MvPowerSeries (Fin d) V)) s • ⊤ : Submodule (MvPowerSeries (Fin d) V) D) := fun a b => by
    simp only [Ideal.smul_top_eq_map, map_spanOn, map_pow]; rfl
  rw [← map_pow, hm] at hb
  rw [hm, ← hc]
  refine sum_mem fun k _ => Submodule.smul_mem_smul (X_pow_regular q hs _ ?_) trivial
  simpa [SubfamilySpan] using Submodule.smul_top_le_comap_smul_top _ (ℓ k) hb

theorem Deform.hasBigCM (Z : Deform D)
    (h : ∀ n : ℕ, ∃ (Y : Deform D) (ψ : Z.A →+* Y.A), ψ Z.u = Y.u ∧ ∀ a, Y.π (ψ a) = Z.π a ^ p ^ n) : HasBigCM Z.A := by
  choose Y ψ hu hψ using h
  obtain ⟨d, x, c, c0, hx, hc⟩ := exists_colon_killer (D := D) p
  choose y hy using fun i => Z.surj (x i)
  choose γ hγ using fun n => (Y n).surj c
  have hm := eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Z.surj (K := maximalIdeal D))
  have hsp : ∀ (W : Deform D) (z : Option (Fin d) → W.A) s, z none = W.u → none ∈ s →
      SubfamilySpan z s = (SubfamilySpan (fun j => W.π (z (some j))) s.eraseNone).comap W.π := fun W z s h0 hs => by
    rw [← map_spanOn, Ideal.comap_map_of_surjective' _ W.surj, W.ker_eq]
    exact eq_of_forall_ge_iff fun J => by simp [spanOn_le_iff, Option.forall, hs, h0, and_comm]
  obtain ⟨z, z0, z1⟩ : ∃ z : Option (Fin d) → Z.A, z none = Z.u ∧ ∀ i, Z.π (z (some i)) = x i := ⟨fun o => o.elim Z.u y, rfl, hy⟩
  obtain ⟨f, hf⟩ : ∃ f : Z.A →+* ∀ n, (Y n).A, ∀ a n, f a n = ψ n a := ⟨RingHom.pi ψ, fun _ _ => rfl⟩
  refine hasBigCM_of_almost f (c := γ) ?_ (x := z) ⟨?_, ?_⟩ {none} fun s i hi hs b hb => ?_
  · rintro ⟨k, hk⟩
    refine pow_ne_zero k c0 (eq_zero_of_mem_pow (maximalIdeal D) fun n =>
      Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le ?_)
    have : (maximalIdeal Z.A).map f ≤ (maximalIdeal D ^ p ^ n).comap ((Y n).π.comp (Pi.evalRingHom (fun n => (Y n).A) n)) :=
      Ideal.map_le_iff_le_comap.2 fun a ha => by simpa [hf, hψ] using Ideal.pow_mem_pow (Ideal.mem_comap.1 (hm.ge ha)) (p ^ n)
    simpa [hγ] using this hk
  · rintro (_ | i) <;> rw [← hm, Ideal.mem_comap]
    · simp [z0]
    · rw [z1]; exact hx.1 i
  · rw [← spanOn_univ, hsp Z z _ z0 (by simp), ← Ideal.comap_radical, ← hm]
    simp only [z1]
    exact Ideal.comap_mono (hx.2.trans (Ideal.radical_mono (span_range_le.2 fun i => mem_spanOn_of_mem x (by simp))))
  have hpi : ∀ b, b ∈ SubfamilySpan (fun j => f (z j)) s ↔ ∀ n, b n ∈ SubfamilySpan (fun j => ψ n (z j)) s := fun b => by
    simp only [mem_spanOn_iff_exists_sum, funext_iff, Finset.sum_apply, Pi.mul_apply, hf]
    exact ⟨fun ⟨c, h⟩ n => ⟨_, h n⟩, fun h => by choose c h using h; exact ⟨fun i n => c n i, h⟩⟩
  rw [hpi] at hb ⊢
  intro n
  specialize hb n
  rw [Pi.mul_apply, hf] at hb
  obtain hs | hs := hs
  · obtain ⟨rfl, rfl | rfl⟩ : i = none ∧ (s = ∅ ∨ s = {none}) := by simpa using Finset.insert_subset_iff.1 hs
    · have : b n = 0 := by simpa [SubfamilySpan, z0, hu, nonZeroDivisors.ne_zero (Y n).reg] using hb
      simp [this]
    · simp at hi
  · rw [Finset.singleton_subset_iff] at hs
    obtain _ | i := i
    · exact absurd hs hi
    rw [hsp (Y n) _ s (by simp [z0, hu]) hs] at hb ⊢
    simp only [Ideal.mem_comap, Pi.mul_apply, map_mul, hψ, z1, hγ] at hb ⊢
    exact hc _ _ i (by simpa) _ hb

end

theorem exists_goodSlice (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ]
    [IsLocalRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [IsIntegrallyClosed Λ] [IsAlgClosed (ResidueField Λ)]
    (𝔓 : Ideal Λ) [𝔓.IsPrime] (h𝔓 : 𝔓.height = 1) (hp : (p : Λ) ∈ 𝔓) :
    ∃ (Λ' : Type) (_ : CommRing Λ') (_ : IsNormalCompleteNoetherianLocal Λ') (_ : HasBigCM Λ') (f : Λ →+* Λ') (_ : IsLocalHom f)
      (u : Λ'), Function.Injective f ∧ Function.Bijective (ResidueField.map f) ∧ Prime u ∧
      (Ideal.span {u}).comap f = 𝔓 ∧ IsIntegrallyClosed (Λ' ⧸ Ideal.span {u}) ∧
      ((Ideal.Quotient.mk (Ideal.span {u})).comp f).Finite ∧
      (∃ ϖ H, ¬ u ∣ H ∧ f ϖ = H * u) ∧ (∀ x : Λ', ∃ h ∉ 𝔓, ∃ a, u ∣ f h * x - f a) := by
  have := isDiscreteValuationRing_of_height_one 𝔓 h𝔓
  obtain ⟨ϖ, ϖ0, ϖ1, hϖ⟩ : ∃ ϖ : Λ, ϖ ≠ 0 ∧ ϖ ∈ 𝔓 ∧ ∀ a ∈ 𝔓, ∃ h ∉ 𝔓, ϖ ∣ h * a := by
    obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime 𝔓)
    obtain ⟨⟨ϖ, s⟩, e⟩ := IsLocalization.surj 𝔓.primeCompl t
    have hi : Irreducible (algebraMap Λ (Localization.AtPrime 𝔓) ϖ) :=
      e ▸ (irreducible_mul_isUnit (IsLocalization.map_units _ s)).2 ht
    have hm := fun a => IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔓) 𝔓 a
    refine ⟨ϖ, fun h => hi.ne_zero (by simp [h]), (hm _).1 hi.not_isUnit, fun a ha => ?_⟩
    rw [← hm, hi.maximalIdeal_eq, ← Set.image_singleton, ← Ideal.map_span,
      IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔓.primeCompl] at ha
    simpa [Ideal.mem_span_singleton] using ha
  obtain ⟨E, _, _, π, hπ, kπ⟩ : ∃ (E : Type) (_ : CommRing E) (_ : IsDomain E) (π : Λ →+* E), Function.Surjective π ∧ ∀ a, π a = 0 ↔ a ∈ 𝔓 :=
    ⟨Λ ⧸ 𝔓, inferInstance, inferInstance, _, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have := isCNL_of_surjective_of_nontrivial π hπ
  have := perfectField_of_finite π (.of_surjective π hπ)
  have : CharP E p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using (kπ _).2 hp)
  have := charP_of_map p (residue E)
  obtain ⟨D, _, _, _, ν, νf, νi, νb⟩ : ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsIntegrallyClosed D) (ν : E →+* D),
      ν.Finite ∧ Function.Injective ν ∧ ∀ x, ∃ h ≠ 0, ∃ a, x * ν h = ν a := by
    refine ⟨integralClosure E (FractionRing E), inferInstance, inferInstance,
      integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing E), algebraMap _ _,
      RingHom.finite_algebraMap.2 (finite_integralClosure p E (FractionRing E) _),
      fun a b h => IsFractionRing.injective E (FractionRing E) (congrArg Subtype.val h), fun x => ?_⟩
    obtain ⟨⟨a, h⟩, e⟩ := IsLocalization.surj (nonZeroDivisors E) x.1
    exact ⟨h, nonZeroDivisors.ne_zero h.2, a, Subtype.ext e⟩
  have kν := fun a => map_eq_zero_iff ν νi (x := a)
  have := isCNL_of_finite_of_isDomain ν νf
  have hfin := νf.comp (.of_surjective π hπ)
  have := perfectField_of_finite _ hfin
  have := charP_of_map p ν
  obtain ⟨h, h0, hh⟩ := Deform.exists_uniform π ϖ (by simpa [kπ] using hϖ)
  obtain ⟨Z₀, a, a1, a2, -⟩ := Deform.exists_rescale (mem_nonZeroDivisors_of_ne_zero ϖ0) π hπ ((kπ _).2 ϖ1) h0 hh
  obtain ⟨_, b3, hL⟩ := Deform.lifts_finite ν νf νi
  obtain ⟨Z₁, b, H₁, b1, b2, rfl⟩ := hL Z₀
  obtain ⟨Z, c, H₂, c1, c2, c3, hF⟩ := Z₁.exists_frobenius p (by simpa using finite_iterateFrobenius p D 1)
  obtain ⟨f, H, f1, f2, f3⟩ : ∃ (f : Λ →+* Z.A) (H : Z.A), (∀ x, Z.π (f x) = ν (π x)) ∧ f ϖ = H * Z.u ∧ Z.π H ≠ 0 :=
    ⟨c.comp (b.comp a), c (b (a h) * H₁) * H₂, by simp [c1, b1, a1, a2, b2, c2, mul_assoc, kν, h0, b3, c3]⟩
  have := isIntegrallyClosed_of_reduction Z.π Z.surj Z.u Z.ker (IsAdicComplete.le_jacobson_bot _)
  have u0 := nonZeroDivisors.ne_zero Z.reg
  have hu : Prime Z.u := ⟨u0, by simp [isUnit_iff_dvd_one, ← Z.ker], by simp [← Z.ker]⟩
  have hc : (Ideal.span {Z.u}).comap f = 𝔓 := by ext x; simp [← Z.ker_eq, f1, kν, kπ]
  have hf : ((Ideal.Quotient.mk (Ideal.span {Z.u})).comp f).Finite :=
    finite_of_comp_injective _ Z.equiv.toRingHom Z.equiv.injective (by convert hfin using 1; exact RingHom.ext f1)
  obtain ⟨hl, hb⟩ := residue_bijective f ((RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective
    ((Ideal.span_singleton_le_iff_mem (maximalIdeal Z.A)).2 hu.not_unit))).comp hf)
  refine ⟨Z.A, inferInstance, {}, Z.hasBigCM p hF, f, hl, Z.u, ?_, hb, hu, hc, .of_equiv Z.equiv.symm, hf,
    ⟨ϖ, H, (Z.ker H).not.1 f3, f2⟩, fun x => ?_⟩
  · have := RingHom.ker_isPrime f
    have hlt : RingHom.ker f < 𝔓 := SetLike.lt_iff_le_and_exists.2 ⟨hc ▸ Ideal.ker_le_comap f, ϖ, ϖ1, by
      rw [RingHom.mem_ker, f2]; exact mul_ne_zero (fun e => f3 (by simp [e])) u0⟩
    have := Ideal.height_strict_mono_of_isPrime hlt
    rwa [h𝔓, ENat.lt_one_iff_eq_zero, Ideal.height_eq_zero_iff_eq_bot, ← RingHom.injective_iff_ker_eq_bot] at this
  · obtain ⟨s, s0, t, e⟩ := νb (Z.π x)
    obtain ⟨s, rfl⟩ := hπ s
    obtain ⟨t, rfl⟩ := hπ t
    exact ⟨s, (kπ s).not.1 s0, t, (Z.ker _).1 (by simp [f1, ← e, mul_comm])⟩

end ArtinSoluble.CA
