import Gln.ArtinConjecture.GaloisFields.Families.Bases.CompleteNormalBases
import Gln.ArtinConjecture.GaloisFields.Families.Bases.OccurringPointsFinite
import Gln.ArtinConjecture.GaloisFields.Families.Bases.EtaleCover
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.f6_64
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (b : Bse D c) (C : Cx D c H)

theorem nat_unit {q : ℕ} (h : B.p.Coprime q) : IsUnit (q : b.T) := by
  have h1 : IsUnit (q : ℤ_[B.p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 h)
  have h2 : IsUnit (q : c.O) := by
    let := O_alg c
    simpa using h1.map (algebraMap ℤ_[B.p] c.O)
  have h3 : IsUnit (q : ∀ n, LevelWeightDiamondAlgebra D c n) := Pi.isUnit_iff.2 fun n => by
    have := h2.map ((algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).comp (algebraMap c.O (WeightIwasawaAlgebra D c)))
    rwa [map_natCast] at this
  have h4 : IsUnit (q : bS D c) := h3
  have := (h4.map b.s).map (algebraMap b.A b.T)
  simpa using this

theorem char0 {L : Type} [Field L] (y : b.T →+* L) (hy : y (B.p : b.T) ≠ 0) : CharZero L := by
  rcases CharP.exists' L with h | ⟨q, hq, hL⟩
  · exact h
  · exfalso
    rw [map_natCast] at hy
    by_cases e : q = B.p
    · subst e; exact hy (CharP.cast_eq_zero L B.p)
    · have := (nat_unit b ((Nat.coprime_primes Fact.out hq.out).2 (Ne.symm e))).map y
      rw [map_natCast, CharP.cast_eq_zero L q] at this
      exact not_isUnit_zero this

theorem x_red : IsReduced (b.X C) := by
  refine (Ideal.isRadical_iff_quotient_reduced _).1 fun x hx => ?_
  obtain ⟨k, hk⟩ := hx
  refine Submodule.mem_sInf.2 fun P hP => ?_
  obtain ⟨L, hL, y, rfl, hy⟩ := hP
  exact (RingHom.ker_isPrime y).mem_of_pow_mem k (Submodule.mem_sInf.1 hk _ ⟨L, hL, y, rfl, hy⟩)

theorem min_mk {Q : Ideal b.T} (h : Q ∈ (b.OccurringPointsIdeal C).minimalPrimes) :
    ∃ P ∈ minimalPrimes (b.X C), Ideal.comap (Ideal.Quotient.mk (b.OccurringPointsIdeal C)) P = Q := by
  rw [Ideal.minimalPrimes_eq_comap] at h
  exact h

theorem xi_le {L : Type} [Field L] {y : b.T →+* L} (h : C.IsUnobstructed₂ D.β (y.comp b.incl)) : b.OccurringPointsIdeal C ≤ RingHom.ker y :=
  sInf_le ⟨L, inferInstance, y, rfl, h.1.2.1⟩

def Nice (g : b.X C) : Prop :=
  Algebra.Etale b.A (Localization.Away g) ∧
    ∀ (L' : Type) [Field L'] (y' : b.X C →+* L'), y' g ≠ 0 → C.IsUnobstructed₂ D.β (b.pt C y')

theorem nice_at (h63 : SimplePointEtaleOverBase) (hC : C.FamilyComplexHypotheses) {L : Type} [Field L] [CharZero L] {y : b.T →+* L}
    (hU : C.IsUnobstructed₂ D.β (y.comp b.incl)) :
    ∃ yb : b.X C →+* L, yb.comp (Ideal.Quotient.mk (b.OccurringPointsIdeal C)) = y ∧ ∃ g, yb g ≠ 0 ∧ Nice b C g := by
  refine ⟨Ideal.Quotient.lift _ y fun a ha => xi_le b C hU ha, RingHom.ext fun _ => rfl, ?_⟩
  set yb : b.X C →+* L := Ideal.Quotient.lift _ y fun a ha => xi_le b C hU ha
  have hU' : C.IsUnobstructed₂ D.β (b.pt C yb) := hU
  obtain ⟨g, hg, het, hh⟩ := h63 B D c H C hC b L yb hU'.1 (.inl hU')
  exact ⟨g, hg, het, fun L' _ y' h' => (hh L' y' h').2 hU'⟩

theorem one_comp (h63 : SimplePointEtaleOverBase) (hC : C.FamilyComplexHypotheses) (J : Ideal (bT D c)) {L : Type} [Field L] (y : b.T →+* L)
    (hy : C.IsUnobstructedOutside J (y.comp b.incl)) : ∃! Q, Q ∈ (b.OccurringPointsIdeal C).minimalPrimes ∧ Q ≤ RingHom.ker y := by
  have := familyBase_isNormalCompleteNoetherianLocal b
  obtain ⟨h0, hU, -⟩ := hy
  have : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  obtain ⟨Q, hQ, hle⟩ := Ideal.exists_minimalPrimes_le (xi_le b C hU)
  obtain ⟨yb, he, g, hg, het, -⟩ := nice_at b C h63 hC hU
  have : (RingHom.ker yb).IsPrime := RingHom.ker_isPrime yb
  refine ⟨Q, ⟨hQ, hle⟩, fun Q' ⟨hQ', hle'⟩ => ?_⟩
  obtain ⟨P, hP, rfl⟩ := min_mk b C hQ
  obtain ⟨P', hP', rfl⟩ := min_mk b C hQ'
  have hl : ∀ P₀ : Ideal (b.X C), Ideal.comap (Ideal.Quotient.mk (b.OccurringPointsIdeal C)) P₀ ≤ RingHom.ker y →
      P₀ ≤ RingHom.ker yb := by
    intro P₀ h0 x hx
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    have := h0 hx
    rw [← he] at this
    exact this
  have := unique_away (A := b.A) (g := g) (P := RingHom.ker yb) hg hP' hP (hl _ hle') (hl _ hle)
  rw [this]

theorem comp_facts (h63 : SimplePointEtaleOverBase) (hC : C.FamilyComplexHypotheses) (J : Ideal (bT D c)) (Z : b.GoodFamilyComponent C J) :
    IsLocalRing Z.Z ∧ Function.Injective (algebraMap b.A Z.Z) ∧ Module.Finite b.A Z.Z ∧
      (∃ J' : Ideal Z.Z, (∀ (L : Type) [Field L] (y : Z.Z →+* L),
        C.IsUnobstructedOutside J ((y.comp Z.π).comp b.incl) ↔ ∃ a ∈ J', y a ≠ 0) ∧
        ∀ a ∈ J', Algebra.Etale b.A (Localization.Away a)) ∧
      ∀ g : AbsGaloisRat, GalK D g → ∀ t t', ActRel g t t' → Z.π (b.incl t') = Z.π (b.incl t) := by
  classical
  have := familyBase_isNormalCompleteNoetherianLocal b
  have hfin := x_finite b C hC
  have := x_red b C
  have : IsNoetherianRing (b.X C) := .of_finite b.A _
  have : Algebra.FinitePresentation b.A (b.X C) := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let φ : b.X C →ₐ[b.A] Z.Z :=
    { Ideal.Quotient.lift (b.OccurringPointsIdeal C) Z.π (fun a ha => Z.comp.1.2 ha) with
      commutes' := fun a => Z.hπ a }
  have hφ : ∀ t, φ (Ideal.Quotient.mk _ t) = Z.π t := fun _ => rfl
  have hs : Function.Surjective φ := fun z => by
    obtain ⟨t, rfl⟩ := Z.surj z; exact ⟨_, hφ t⟩
  have hZf : Module.Finite b.A Z.Z := Module.Finite.of_surjective φ.toLinearMap hs
  have hloc : IsLocalRing Z.Z := by
    have := ArtinSoluble.CA.isCNL_of_finite_of_isDomain (algebraMap b.A Z.Z) (RingHom.finite_algebraMap.2 hZf)
    infer_instance
  have hker : RingHom.ker φ.toRingHom ∈ minimalPrimes (b.X C) := by
    obtain ⟨P, hP, e⟩ := min_mk b C Z.comp
    have : P = RingHom.ker φ.toRingHom :=
      Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective (e.trans (RingHom.comap_ker φ.toRingHom (Ideal.Quotient.mk (b.OccurringPointsIdeal C))).symm)
    exact this ▸ hP
  have : Algebra.FinitePresentation b.A Z.Z := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let s : Set (b.X C) := {u | ∃ g h a, Nice b C g ∧ (∀ x, φ x = 0 → h * x = 0) ∧ a ∈ J ∧
    u = g * h * Ideal.Quotient.mk (b.OccurringPointsIdeal C) (b.incl a) * (B.p : b.X C)}
  let J' : Ideal Z.Z := Ideal.span (φ '' s)
  have hgood : ∀ (L : Type) [Field L] (y : Z.Z →+* L),
      C.IsUnobstructedOutside J ((y.comp Z.π).comp b.incl) ↔ ∃ a ∈ J', y a ≠ 0 := by
    intro L _ y
    constructor
    · rintro ⟨h0, hU, a, ha, hya⟩
      obtain ⟨yb, he, g, hg, hn⟩ := nice_at b C h63 hC hU
      have hye : ∀ x, yb x = y (φ x) := fun x => by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact DFunLike.congr_fun he t
      have : (RingHom.ker yb).IsPrime := RingHom.ker_isPrime yb
      have hge := hn.1
      have hle : RingHom.ker φ.toRingHom ≤ RingHom.ker yb := fun x hx => by
        rw [RingHom.mem_ker, hye, show φ x = 0 from hx, map_zero]
      obtain ⟨h, hh, hk⟩ := exists_killer (P := RingHom.ker yb) (Q := RingHom.ker φ.toRingHom)
        fun Q' hQ' hl => unique_away (A := b.A) (g := g) (P := RingHom.ker yb) hg hQ' hker hl hle
      refine ⟨φ _, Ideal.subset_span ⟨_, ⟨g, h, a, hn, fun x hx => hk x hx, ha, rfl⟩, rfl⟩, ?_⟩
      rw [← hye, map_mul, map_mul, map_mul, map_natCast]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hg hh) ?_) (Nat.cast_ne_zero.2 (Nat.Prime.ne_zero Fact.out))
      rw [hye, hφ]; exact hya
    · rintro ⟨z, hz, hyz⟩
      obtain ⟨u, ⟨g, h, a, hn, -, ha, rfl⟩, hu⟩ : ∃ u ∈ s, y (φ u) ≠ 0 := by
        by_contra hne
        push Not at hne
        have : J' ≤ RingHom.ker y := Ideal.span_le.2 (by rintro _ ⟨u, hu, rfl⟩; exact hne u hu)
        exact hyz (this hz)
      simp only [map_mul, map_natCast, hφ, mul_ne_zero_iff] at hu
      obtain ⟨⟨⟨hg, -⟩, hya⟩, hp⟩ := hu
      refine ⟨char0 b (y.comp Z.π) (by rwa [map_natCast]), hn.2 L (y.comp φ.toRingHom) hg, a, ha, hya⟩
  have het : ∀ a ∈ J', Algebra.Etale b.A (Localization.Away a) := fun a ha => by
    refine etale_cover (φ '' s) ?_ ha
    rintro _ ⟨_, ⟨g, h, a, hn, hk, -, rfl⟩, rfl⟩
    have := hn.1
    exact etale_image φ hs hk (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨L, hL, y, hy⟩ := Z.good
  obtain ⟨a, ha, hya⟩ := (hgood L y).1 hy
  have ha0 : a ≠ 0 := fun h => hya (by rw [h, map_zero])
  refine ⟨hloc, ?_, hZf, ⟨J', hgood, het⟩, fun g hg t t' ht => ?_⟩
  · have := het a ha
    have hne : Nontrivial (Localization.Away a) :=
      (IsLocalization.injective (Localization.Away a)
        (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)).nontrivial
    intro x x' hxx
    refine inj_etale (A := b.A) (S := Localization.Away a) ?_
    rw [IsScalarTower.algebraMap_apply b.A Z.Z (Localization.Away a),
      IsScalarTower.algebraMap_apply b.A Z.Z (Localization.Away a), hxx]
  · have hi := IsFractionRing.injective Z.Z (FractionRing Z.Z)
    obtain ⟨-, hU, -⟩ := (hgood (FractionRing Z.Z) (algebraMap _ _)).2 ⟨a, ha, fun h => ha0 (hi (h.trans (map_zero _).symm))⟩
    exact hi (hU.2.1 g hg t t' ht)

end ArtinGaloisProofs.f6_64

theorem ArtinGalois.Fam.simplePointFamilyImplication_holds : ArtinGalois.Fam.SimplePointFamilyImplication := by
  unfold ArtinGalois.Fam.SimplePointFamilyImplication
  intro _ h63 B D c H C hC J b
  exact ⟨fun L _ y hy => ArtinGaloisProofs.f6_64.one_comp b C h63 hC J y hy, fun Z => ArtinGaloisProofs.f6_64.comp_facts b C h63 hC J Z⟩
