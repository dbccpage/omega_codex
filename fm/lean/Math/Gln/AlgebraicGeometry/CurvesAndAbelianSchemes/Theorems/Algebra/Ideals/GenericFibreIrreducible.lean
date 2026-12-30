import Mathlib
import Gln.ForMathlib.Compatibility.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DimensionTheory.KrullHeightDimensionFormula
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.FinitelyGenerated.IrreducibleHypersurfaceModel
section
namespace FermatProofs.S_MvPolynomial_exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure

set_option autoImplicit false

open MvPolynomial

namespace BertiniNoetherIrreducibility

universe u v w

variable {σ : Type v}

def BddExp (σ : Type v) (d : ℕ) : Type v := {α : σ →₀ ℕ // ∀ s, α s ≤ d}

scoped instance instFiniteBddExp [Finite σ] (d : ℕ) : Finite (BddExp σ d) := by
  classical
  refine Finite.of_injective (fun α : BddExp σ d => fun s : σ => (⟨α.1 s, Nat.lt_succ_of_le
    (α.2 s)⟩ : Fin (d + 1))) ?_
  intro α β h
  apply Subtype.ext
  ext s
  have := congrArg (fun f : σ → Fin (d + 1) => (f s : ℕ)) h
  simpa using this

noncomputable scoped instance instFintypeBddExp [Finite σ] (d : ℕ) : Fintype (BddExp σ d) :=
  Fintype.ofFinite _

abbrev Vars (σ : Type v) (d : ℕ) : Type v := BddExp σ d ⊕ BddExp σ d ⊕ Bool

scoped instance instFiniteVars [Finite σ] (d : ℕ) : Finite (Vars σ d) := by
  unfold Vars; infer_instance

section System

variable {R : Type u} [CommRing R] [Finite σ] (d : ℕ)

noncomputable def genG : MvPolynomial σ (MvPolynomial (Vars σ d) R) :=
  ∑ b : BddExp σ d, monomial b.1 (X (Sum.inl b))

noncomputable def genH : MvPolynomial σ (MvPolynomial (Vars σ d) R) :=
  ∑ b : BddExp σ d, monomial b.1 (X (Sum.inr (Sum.inl b)))

noncomputable def genRel (F : MvPolynomial σ R) : MvPolynomial σ (MvPolynomial (Vars σ d) R) :=
  genG d * genH d - map (C : R →+* MvPolynomial (Vars σ d) R) F

noncomputable def sysIdeal (F : MvPolynomial σ R) (a b : BddExp σ d) :
    Ideal (MvPolynomial (Vars σ d) R) :=
  Ideal.span (Set.range fun m : σ →₀ ℕ => (genRel d F).coeff m) ⊔
    Ideal.span {X (Sum.inr (Sum.inr false)) * X (Sum.inl a) - 1,
      X (Sum.inr (Sum.inr true)) * X (Sum.inr (Sum.inl b)) - 1}

variable {d}

noncomputable def readG {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E) :
    MvPolynomial σ E :=
  ∑ b : BddExp σ d, monomial b.1 (ψ (X (Sum.inl b)))

noncomputable def specializedSecondFactor {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E) :
    MvPolynomial σ E :=
  ∑ b : BddExp σ d, monomial b.1 (ψ (X (Sum.inr (Sum.inl b))))

lemma map_genericFirstFactor {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E) :
    map ψ (genG (R := R) d) = readG ψ := by
  simp only [genG, readG, map_sum, map_monomial]

lemma map_genericSecondFactor {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E) :
    map ψ (genH (R := R) d) = specializedSecondFactor ψ := by
  simp only [genH, specializedSecondFactor, map_sum, map_monomial]

lemma map_genRel {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E)
    (F : MvPolynomial σ R) :
    map ψ (genRel d F) = readG ψ * specializedSecondFactor ψ - map (ψ.comp C) F := by
  simp only [genRel, map_sub, map_mul, map_genericFirstFactor, map_genericSecondFactor, map_map]

lemma coeff_sum_monomial {E : Type w} [CommRing E] (c : BddExp σ d → E) (a : BddExp σ d) :
    (∑ b : BddExp σ d, monomial b.1 (c b) : MvPolynomial σ E).coeff a.1 = c a := by
  classical
  rw [CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Subtype.ext h)
  · intro h; exact absurd (Finset.mem_univ a) h

lemma coeff_specializedFirstFactor {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E)
    (a : BddExp σ d) : (readG ψ).coeff a.1 = ψ (X (Sum.inl a)) :=
  coeff_sum_monomial _ a

lemma coeff_specializedSecondFactor {E : Type w} [CommRing E] (ψ : MvPolynomial (Vars σ d) R →+* E)
    (b : BddExp σ d) : (specializedSecondFactor ψ).coeff b.1 = ψ (X (Sum.inr (Sum.inl b))) :=
  coeff_sum_monomial _ b

lemma factor_of_forall_mem_sysIdeal {E : Type w} [CommRing E]
    (ψ : MvPolynomial (Vars σ d) R →+* E) (F : MvPolynomial σ R) (a b : BddExp σ d)
    (hψ : ∀ p ∈ sysIdeal d F a b, ψ p = 0) :
    readG ψ * specializedSecondFactor ψ = map (ψ.comp C) F ∧
      ψ (X (Sum.inr (Sum.inr false))) * (readG ψ).coeff a.1 = 1 ∧
      ψ (X (Sum.inr (Sum.inr true))) * (specializedSecondFactor ψ).coeff b.1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : map ψ (genRel d F) = 0 := by
      ext m
      rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero]
      exact hψ _ (Ideal.mem_sup_left (Ideal.subset_span ⟨m, rfl⟩))
    rw [map_genRel] at h0
    exact sub_eq_zero.mp h0
  · rw [coeff_specializedFirstFactor]
    have := hψ _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _)))
    rw [map_sub, map_one, map_mul, sub_eq_zero] at this
    exact this
  · rw [coeff_specializedSecondFactor]
    have := hψ _ (Ideal.mem_sup_right (Ideal.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rw [map_sub, map_one, map_mul, sub_eq_zero] at this
    exact this

lemma eq_sum_monomial_of_bdd {E : Type w} [CommRing E] (g : MvPolynomial σ E)
    (hg : ∀ m ∈ g.support, ∀ s, m s ≤ d) :
    g = ∑ b : BddExp σ d, monomial b.1 (g.coeff b.1) := by
  classical
  ext m
  by_cases hm : ∀ s, m s ≤ d
  · rw [coeff_sum_monomial (fun b : BddExp σ d => g.coeff b.1) ⟨m, hm⟩]
  · rw [CompatibilityTheory.MvPolynomial.coeff_sum]
    simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_zero]
    · by_contra h
      exact hm (hg m (CompatibilityTheory.MvPolynomial.mem_support_iff.mpr h))
    · intro b _
      rw [if_neg]
      intro h
      exact hm (h ▸ b.2)

lemma exists_hom_of_factor {E : Type w} [CommRing E] (φ : R →+* E) (F : MvPolynomial σ R)
    (g h : MvPolynomial σ E) (hg : ∀ m ∈ g.support, ∀ s, m s ≤ d)
    (hh : ∀ m ∈ h.support, ∀ s, m s ≤ d) (hgh : g * h = map φ F) (a b : BddExp σ d)
    (t t' : E) (ht : t * g.coeff a.1 = 1) (ht' : t' * h.coeff b.1 = 1) :
    ∃ ψ : MvPolynomial (Vars σ d) R →+* E, ψ.comp C = φ ∧ ∀ p ∈ sysIdeal d F a b, ψ p = 0 := by
  classical
  let x : Vars σ d → E := Sum.elim (fun b => g.coeff b.1)
    (Sum.elim (fun b => h.coeff b.1) (fun bb => cond bb t' t))
  refine ⟨eval₂Hom φ x, eval₂Hom_comp_C φ x, ?_⟩
  have hG : readG (eval₂Hom φ x) = g := by
    rw [readG, eq_sum_monomial_of_bdd g hg]
    simp only [coe_eval₂Hom, eval₂_X, x, Sum.elim_inl]
  have hH : specializedSecondFactor (eval₂Hom φ x) = h := by
    rw [specializedSecondFactor, eq_sum_monomial_of_bdd h hh]
    simp only [coe_eval₂Hom, eval₂_X, x, Sum.elim_inr, Sum.elim_inl]
  intro p hp
  rw [← RingHom.mem_ker]
  revert p
  change sysIdeal d F a b ≤ RingHom.ker (eval₂Hom φ x)
  rw [sysIdeal, sup_le_iff, Ideal.span_le, Ideal.span_le]
  constructor
  · rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← CompatibilityTheory.MvPolynomial.coeff_map, map_genRel, hG, hH, eval₂Hom_comp_C, hgh,
      sub_self, CompatibilityTheory.MvPolynomial.coeff_zero]
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hp with rfl | rfl
    · rw [map_sub, map_mul, map_one]
      simp only [coe_eval₂Hom, eval₂_X, x, Sum.elim_inr, Sum.elim_inl, cond_false]
      rw [ht, sub_self]
    · rw [map_sub, map_mul, map_one]
      simp only [coe_eval₂Hom, eval₂_X, x, Sum.elim_inr, Sum.elim_inl, cond_true]
      rw [ht', sub_self]

end System

set_option backward.isDefEq.respectTransparency false in

theorem exists_C_mem_of_forall_exists_aeval_ne_zero
    {R : Type u} [CommRing R] [IsDomain R] {ι : Type v} [Finite ι]
    (J : Ideal (MvPolynomial ι R))
    (hJ : ∀ x : ι → AlgebraicClosure (FractionRing R), ∃ p ∈ J, aeval x p ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ C c ∈ J := by
  classical
  by_contra hcon
  push Not at hcon
  letI : Algebra (MvPolynomial ι R) (MvPolynomial ι (FractionRing R)) :=
    MvPolynomial.algebraMvPolynomial
  haveI : IsLocalization ((nonZeroDivisors R).map (C : R →+* MvPolynomial ι R))
      (MvPolynomial ι (FractionRing R)) :=
    MvPolynomial.isLocalization _ _
  have hdisj : Disjoint
      (((nonZeroDivisors R).map (C : R →+* MvPolynomial ι R) : Submonoid (MvPolynomial ι R)) :
        Set (MvPolynomial ι R)) (J : Set (MvPolynomial ι R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨c, hc, rfl⟩ hcJ
    exact hcon c (nonZeroDivisors.ne_zero hc) hcJ
  have hne : J.map (algebraMap (MvPolynomial ι R) (MvPolynomial ι (FractionRing R))) ≠ ⊤ :=
    (IsLocalization.map_algebraMap_ne_top_iff_disjoint
      ((nonZeroDivisors R).map (C : R →+* MvPolynomial ι R)) _ J).mpr hdisj
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal _ hne
  haveI : m.IsMaximal := hm
  have hint : ((Ideal.Quotient.mk m).comp C :
      FractionRing R →+* MvPolynomial ι (FractionRing R) ⧸ m).IsIntegral := by
    letI : Field (MvPolynomial ι (FractionRing R) ⧸ m) := Ideal.Quotient.field m
    exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing _
      Ideal.Quotient.mk_surjective
  haveI : Algebra.IsIntegral (FractionRing R) (MvPolynomial ι (FractionRing R) ⧸ m) :=
    ⟨fun x => hint x⟩
  haveI : IsDomain (MvPolynomial ι (FractionRing R) ⧸ m) := Ideal.Quotient.isDomain m
  let θ : (MvPolynomial ι (FractionRing R) ⧸ m) →ₐ[FractionRing R]
      AlgebraicClosure (FractionRing R) :=
    IsAlgClosed.lift (R := FractionRing R) (M := AlgebraicClosure (FractionRing R))
      (S := MvPolynomial ι (FractionRing R) ⧸ m)
  let f : MvPolynomial ι R →+* AlgebraicClosure (FractionRing R) :=
    θ.toRingHom.comp ((Ideal.Quotient.mk m).comp
      (MvPolynomial.map (algebraMap R (FractionRing R))))
  have hfC : ∀ r : R, f (C r) = algebraMap R (AlgebraicClosure (FractionRing R)) r := by
    intro r
    simp only [f, RingHom.coe_comp, Function.comp_apply, map_C]
    rw [← MvPolynomial.algebraMap_eq, ← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  set x : ι → AlgebraicClosure (FractionRing R) := fun i => f (X i) with hx
  have hfx : ∀ p, aeval x p = f p := by
    intro p
    have : (aeval x : MvPolynomial ι R →ₐ[R] _).toRingHom = f := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [hfC]
        simp
      · intro i
        simp [hx]
    exact congrArg (fun g : MvPolynomial ι R →+* _ => g p) this
  obtain ⟨p, hpJ, hp⟩ := hJ x
  apply hp
  rw [hfx]
  have hpm : MvPolynomial.map (algebraMap R (FractionRing R)) p ∈ m :=
    hJm (Ideal.mem_map_of_mem _ hpJ)
  simp only [f, RingHom.coe_comp, Function.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hpm,
    map_zero]

section Main

variable {R : Type u} [CommRing R]

lemma exists_coeff_ne_zero_of_not_isUnit {E : Type w} [Field E] {p : MvPolynomial σ E}
    (hp0 : p ≠ 0) (hp : ¬ IsUnit p) : ∃ m : σ →₀ ℕ, m ≠ 0 ∧ p.coeff m ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  apply hp
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  refine ⟨p.coeff 0, ?_, ?_⟩
  · rw [isUnit_iff_ne_zero]
    intro h0
    apply hp0
    ext m
    by_cases hm : m = 0
    · rw [hm, h0, CompatibilityTheory.MvPolynomial.coeff_zero]
    · rw [hcon m hm, CompatibilityTheory.MvPolynomial.coeff_zero]
  · ext m
    rw [CompatibilityTheory.MvPolynomial.coeff_C]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (Ne.symm hm), hcon m hm]

lemma not_isUnit_of_coeff_ne_zero {E : Type w} [CommRing E] [IsReduced E] {p : MvPolynomial σ E}
    {m : σ →₀ ℕ} (hm : m ≠ 0) (h : p.coeff m ≠ 0) : ¬ IsUnit p := by
  classical
  intro hu
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
  obtain ⟨r, -, rfl⟩ := hu
  rw [CompatibilityTheory.MvPolynomial.coeff_C, if_neg (Ne.symm hm)] at h
  exact h rfl

lemma totalDegree_map_le {E : Type w} [CommRing E] (φ : R →+* E) (F : MvPolynomial σ R) :
    (map φ F).totalDegree ≤ F.totalDegree :=
  Finset.sup_mono (support_map_subset φ F)

lemma bdd_of_dvd {E : Type w} [Field E] {φ : R →+* E} {F : MvPolynomial σ R}
    {g : MvPolynomial σ E} (hg : g ∣ map φ F) (hF : map φ F ≠ 0) :
    ∀ m ∈ g.support, ∀ s, m s ≤ F.totalDegree := by
  intro m hm s
  calc m s ≤ m.sum (fun _ e => e) := by
        have h__af := Finsupp.le_degree s m
        simp [Finsupp.degree] at h__af
        exact h__af
    _ ≤ g.totalDegree := le_totalDegree hm
    _ ≤ (map φ F).totalDegree := totalDegree_le_of_dvd_of_isDomain hg hF
    _ ≤ F.totalDegree := totalDegree_map_le φ F

end Main

section Final

set_option backward.isDefEq.respectTransparency false in

theorem bertiniNoether {R : Type u} [CommRing R] [IsDomain R] [Finite σ]
    (F : MvPolynomial σ R)
    (hF : Irreducible (map (algebraMap R (AlgebraicClosure (FractionRing R))) F)) :
    ∃ c : R, c ≠ 0 ∧ ∀ (E : Type w) [Field E] (φ : R →+* E), φ c ≠ 0 →
      Irreducible (map φ F) := by
  classical

  have hnopt : ∀ a b : BddExp σ F.totalDegree, a.1 ≠ 0 → b.1 ≠ 0 →
      ∀ x : Vars σ F.totalDegree → AlgebraicClosure (FractionRing R),
        ∃ p ∈ sysIdeal F.totalDegree F a b, aeval x p ≠ 0 := by
    intro a b ha hb x
    by_contra hcon
    push Not at hcon
    obtain ⟨hgh, ht, ht'⟩ := factor_of_forall_mem_sysIdeal
      ((aeval x : MvPolynomial (Vars σ F.totalDegree) R →ₐ[R]
        AlgebraicClosure (FractionRing R)) :
        MvPolynomial (Vars σ F.totalDegree) R →+* AlgebraicClosure (FractionRing R)) F a b hcon
    have hC : ((aeval x : MvPolynomial (Vars σ F.totalDegree) R →ₐ[R]
        AlgebraicClosure (FractionRing R)) :
        MvPolynomial (Vars σ F.totalDegree) R →+* AlgebraicClosure (FractionRing R)).comp C =
        algebraMap R (AlgebraicClosure (FractionRing R)) := by
      ext r
      simp
    rw [hC] at hgh
    have hg : ¬ IsUnit (readG ((aeval x : MvPolynomial (Vars σ F.totalDegree) R →ₐ[R]
        AlgebraicClosure (FractionRing R)) :
        MvPolynomial (Vars σ F.totalDegree) R →+* AlgebraicClosure (FractionRing R))) :=
      not_isUnit_of_coeff_ne_zero ha (fun h0 => by
        rw [h0, mul_zero] at ht; exact zero_ne_one ht)
    have hh : ¬ IsUnit (specializedSecondFactor ((aeval x : MvPolynomial (Vars σ F.totalDegree) R →ₐ[R]
        AlgebraicClosure (FractionRing R)) :
        MvPolynomial (Vars σ F.totalDegree) R →+* AlgebraicClosure (FractionRing R))) :=
      not_isUnit_of_coeff_ne_zero hb (fun h0 => by
        rw [h0, mul_zero] at ht'; exact zero_ne_one ht')
    rcases hF.isUnit_or_isUnit hgh.symm with h | h
    exacts [hg h, hh h]

  have hc : ∀ a b : BddExp σ F.totalDegree, ∃ c : R, c ≠ 0 ∧
      (a.1 ≠ 0 → b.1 ≠ 0 → C c ∈ sysIdeal F.totalDegree F a b) := by
    intro a b
    by_cases hab : a.1 ≠ 0 ∧ b.1 ≠ 0
    · obtain ⟨c, hc0, hcJ⟩ :=
        exists_C_mem_of_forall_exists_aeval_ne_zero _ (hnopt a b hab.1 hab.2)
      exact ⟨c, hc0, fun _ _ => hcJ⟩
    · exact ⟨1, one_ne_zero, fun ha hb => (hab ⟨ha, hb⟩).elim⟩
  choose cf hcf0 hcfJ using hc

  obtain ⟨m₁, hm₁, hFm₁⟩ := exists_coeff_ne_zero_of_not_isUnit hF.ne_zero hF.not_isUnit
  rw [CompatibilityTheory.MvPolynomial.coeff_map] at hFm₁
  have hFm₁' : F.coeff m₁ ≠ 0 := fun h => hFm₁ (by rw [h, map_zero])
  refine ⟨F.coeff m₁ * ∏ ab : BddExp σ F.totalDegree × BddExp σ F.totalDegree, cf ab.1 ab.2,
    mul_ne_zero hFm₁' (Finset.prod_ne_zero_iff.mpr fun ab _ => hcf0 ab.1 ab.2), ?_⟩
  intro E _ φ hφ
  rw [map_mul, map_prod] at hφ
  have hφ₁ : φ (F.coeff m₁) ≠ 0 := left_ne_zero_of_mul hφ
  have hφ₂ : ∀ a b : BddExp σ F.totalDegree, φ (cf a b) ≠ 0 := fun a b =>
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hφ)) (a, b) (Finset.mem_univ _)
  have hφF0 : map φ F ≠ 0 := fun h => hφ₁ (by rw [← CompatibilityTheory.MvPolynomial.coeff_map, h, CompatibilityTheory.MvPolynomial.coeff_zero])
  refine irreducible_iff.mpr ⟨not_isUnit_of_coeff_ne_zero hm₁ (by rwa [CompatibilityTheory.MvPolynomial.coeff_map]), ?_⟩
  intro g h hgh
  by_contra hu
  push Not at hu
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hφF0 (by rw [hgh, zero_mul])
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hφF0 (by rw [hgh, mul_zero])
  obtain ⟨ma, hma, hga⟩ := exists_coeff_ne_zero_of_not_isUnit hg0 hu.1
  obtain ⟨mb, hmb, hhb⟩ := exists_coeff_ne_zero_of_not_isUnit hh0 hu.2
  have hgbd := bdd_of_dvd (Dvd.intro _ hgh.symm) hφF0
  have hhbd := bdd_of_dvd (Dvd.intro_left _ hgh.symm) hφF0
  obtain ⟨ψ, hψC, hψ⟩ := exists_hom_of_factor φ F g h hgbd hhbd hgh.symm
    ⟨ma, hgbd ma (CompatibilityTheory.MvPolynomial.mem_support_iff.mpr hga)⟩ ⟨mb, hhbd mb (CompatibilityTheory.MvPolynomial.mem_support_iff.mpr hhb)⟩
    (g.coeff ma)⁻¹ (h.coeff mb)⁻¹ (inv_mul_cancel₀ hga) (inv_mul_cancel₀ hhb)
  have := hψ _ (hcfJ ⟨ma, hgbd ma (CompatibilityTheory.MvPolynomial.mem_support_iff.mpr hga)⟩
    ⟨mb, hhbd mb (CompatibilityTheory.MvPolynomial.mem_support_iff.mpr hhb)⟩ hma hmb)
  rw [← RingHom.comp_apply, hψC] at this
  exact hφ₂ _ _ this

end Final

end BertiniNoetherIrreducibility
p2m_reactivate "FermatProofs.S_MvPolynomial_exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure.BertiniNoetherIrreducibility"

universe u v w

theorem solution
    {R : Type u} [CommRing R] [IsDomain R] {σ : Type v} [Finite σ] (F : MvPolynomial σ R)
    (hF : Irreducible (MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing R))) F)) :
    ∃ c : R, c ≠ 0 ∧ ∀ (E : Type w) [Field E] (φ : R →+* E), φ c ≠ 0 →
      Irreducible (MvPolynomial.map φ F) :=
  BertiniNoetherIrreducibility.bertiniNoether F hF
end S_MvPolynomial_exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure
end FermatProofs
end
section

set_option autoImplicit false

universe u v w

theorem MvPolynomial.exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure
    {R : Type u} [CommRing R] [IsDomain R] {σ : Type v} [Finite σ] (F : MvPolynomial σ R)
    (hF : Irreducible (MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing R))) F)) :
    ∃ c : R, c ≠ 0 ∧ ∀ (E : Type w) [Field E] (φ : R →+* E), φ c ≠ 0 →
      Irreducible (MvPolynomial.map φ F) := by p2m_exact_reverting @_root_.FermatProofs.S_MvPolynomial_exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure.solution
end
section
namespace FermatProofs.S_Ideal_natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent

set_option autoImplicit false

universe u v w

namespace FibreDimensionBound

open Ideal

private lemma exists_ltSeries_comap_eq_last {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S))
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ L : LTSeries (PrimeSpectrum S), L.length = l.length ∧
      PrimeSpectrum.comap (algebraMap R S) L.last = l.last := by
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  induction l using RelSeries.inductionOn' with
  | singleton x =>
    obtain ⟨q, hq⟩ := Algebra.IsIntegral.comap_surjective R S x
    exact ⟨RelSeries.singleton _ q, rfl, hq⟩
  | snoc l x hx ih =>
    obtain ⟨L, hlen, hlast⟩ := ih
    have hle : L.last.asIdeal.comap (algebraMap R S) ≤ x.asIdeal := by
      have h1 : PrimeSpectrum.comap (algebraMap R S) L.last ≤ x := hlast ▸ le_of_lt hx
      exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr h1
    obtain ⟨Q, hQge, hQprime, hQcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal L.last.asIdeal hle
    have hlx : l.last < x := hx
    have hQlt : L.last < (⟨Q, hQprime⟩ : PrimeSpectrum S) := by
      refine lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hQge) ?_
      intro h
      refine absurd ?_ (ne_of_lt hlx)
      calc l.last = PrimeSpectrum.comap (algebraMap R S) L.last := hlast.symm
        _ = PrimeSpectrum.comap (algebraMap R S) ⟨Q, hQprime⟩ := by rw [h]
        _ = x := PrimeSpectrum.ext hQcomap
    refine ⟨L.snoc ⟨Q, hQprime⟩ hQlt, by simp [hlen], ?_⟩
    simp only [RelSeries.last_snoc]
    exact PrimeSpectrum.ext hQcomap

theorem ringKrullDim_le_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R ≤ ringKrullDim S := by
  change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
  refine iSup_le fun l => ?_
  obtain ⟨L, hlen, -⟩ := exists_ltSeries_comap_eq_last hinj l
  rw [← hlen]
  exact Order.LTSeries.length_le_krullDim L

theorem ringKrullDim_localization_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] : ringKrullDim S ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
  refine Monotone.strictMono_of_injective ?_ (PrimeSpectrum.localization_comap_injective S M)
  intro a b hab
  exact Ideal.comap_mono hab

lemma exists_nat_eq {x : WithBot ℕ∞} {n : ℕ} (h0 : 0 ≤ x) (h : x ≤ n) : ∃ a : ℕ, x = a := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (n : ℕ∞) := h
      exact absurd (WithBot.coe_le_coe.mp this) (by simp)
    | coe a => exact ⟨a, rfl⟩

section Main

variable (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
  [IsScalarTower k R C] [Algebra.FiniteType R C]

theorem exists_ringKrullDim_eq_natCast (A : Type*) [CommRing A]
    [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] : ∃ n : ℕ, ringKrullDim A = n := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  letI : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨RingHom.Finite.to_isIntegral hfin⟩
  have h1 : ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin s) k) := by
    change Order.krullDim (PrimeSpectrum A) ≤ Order.krullDim (PrimeSpectrum (MvPolynomial (Fin s) k))
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap _ A)) ?_
    intro q1 q2 hlt
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    obtain ⟨y, hy2, hy1⟩ := SetLike.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt)
    exact CompatibilityTheory.Ideal.comap_lt_comap_of_integral_mem_sdiff
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
      (Algebra.IsIntegral.isIntegral y)
  have h2 : ringKrullDim (MvPolynomial (Fin s) k) = s := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [h2] at h1
  exact exists_nat_eq (ringKrullDim_nonneg_of_nontrivial) h1

include k in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6400000 in

theorem ringKrullDim_localization_add_le
    {d : ℕ} (z : Fin d → C) (hz : AlgebraicIndependent R z) (r : R) (hr : r ≠ 0)
    (hint : ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c)) :
    ringKrullDim (Localization.Away r) + d ≤ ringKrullDim C := by
  classical
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hrC : algebraMap R C r ≠ 0 := (map_ne_zero_iff _ hz.algebraMap_injective).mpr hr
  haveI : IsDomain (Localization.Away (algebraMap R C r)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hrC)
  let f : Localization.Away r →+* Localization.Away (algebraMap R C r) :=
    IsLocalization.Away.map (Localization.Away r) (Localization.Away (algebraMap R C r)) (algebraMap R C) r
  letI : Algebra (Localization.Away r) (Localization.Away (algebraMap R C r)) := f.toAlgebra
  have hf : ∀ x : R, algebraMap (Localization.Away r) (Localization.Away (algebraMap R C r))
      (algebraMap R (Localization.Away r) x) =
      algebraMap C (Localization.Away (algebraMap R C r)) (algebraMap R C x) := by
    intro x
    change f _ = _
    exact IsLocalization.map_eq _ _
  haveI : IsScalarTower R (Localization.Away r) (Localization.Away (algebraMap R C r)) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [hf, ← IsScalarTower.algebraMap_apply])

  let ψ : MvPolynomial (Fin d) (Localization.Away r) →ₐ[Localization.Away r]
      Localization.Away (algebraMap R C r) :=
    MvPolynomial.aeval fun i => algebraMap C (Localization.Away (algebraMap R C r)) (z i)
  have hψC : ∀ y : Localization.Away r, ψ (MvPolynomial.C y) =
      algebraMap (Localization.Away r) (Localization.Away (algebraMap R C r)) y := fun y =>
    MvPolynomial.algHom_C ψ y
  have hψ : ∀ q : MvPolynomial (Fin d) R,
      ψ (MvPolynomial.map (algebraMap R (Localization.Away r)) q) =
        algebraMap C (Localization.Away (algebraMap R C r)) (MvPolynomial.aeval z q) := by
    intro q
    rw [MvPolynomial.aeval_map_algebraMap]
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl

  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    letI : Algebra (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) (Localization.Away r)) :=
      MvPolynomial.algebraMvPolynomial
    haveI hloc := MvPolynomial.isLocalization (σ := Fin d) (Submonoid.powers r) (Localization.Away r)
    obtain ⟨⟨q₀, s⟩, hqs⟩ := IsLocalization.surj
      ((Submonoid.powers r).map (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)) q
    have hqs' : q * MvPolynomial.map (algebraMap R (Localization.Away r)) s =
        MvPolynomial.map (algebraMap R (Localization.Away r)) q₀ := hqs
    have h1 : ψ (MvPolynomial.map (algebraMap R (Localization.Away r)) q₀) = 0 := by
      rw [← hqs', map_mul, hq, zero_mul]
    rw [hψ] at h1
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap R C r))
        (Localization.Away (algebraMap R C r)) _).mp h1
    have h2 : MvPolynomial.aeval z q₀ = 0 := by
      rcases mul_eq_zero.mp hm with h | h
      · exact absurd h (pow_ne_zero _ hrC)
      · exact h
    have h3 : q₀ = 0 := hz (by rw [h2, map_zero])
    have h4 : q * MvPolynomial.map (algebraMap R (Localization.Away r)) s = 0 := by
      rw [hqs', h3, map_zero]
    have hsunit : IsUnit (MvPolynomial.map (algebraMap R (Localization.Away r)) (s : MvPolynomial (Fin d) R)) :=
      IsLocalization.map_units (M := (Submonoid.powers r).map (MvPolynomial.C : R →+* MvPolynomial (Fin d) R))
        (MvPolynomial (Fin d) (Localization.Away r)) s
    exact (hsunit.mul_left_eq_zero).mp h4

  letI : Algebra (MvPolynomial (Fin d) (Localization.Away r)) (Localization.Away (algebraMap R C r)) :=
    ψ.toRingHom.toAlgebra
  have halg : ∀ t, algebraMap (MvPolynomial (Fin d) (Localization.Away r))
      (Localization.Away (algebraMap R C r)) t = ψ t := fun _ => rfl

  have hrange : ∀ a ∈ Algebra.adjoin R (Set.range z),
      algebraMap C (Localization.Away (algebraMap R C r)) a ∈ ψ.range := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨MvPolynomial.X i, by simp [ψ]⟩
    | algebraMap x =>
      refine ⟨MvPolynomial.C (algebraMap R (Localization.Away r) x), ?_⟩
      change ψ (MvPolynomial.C _) = _
      rw [hψC, hf, ← IsScalarTower.algebraMap_apply]
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

  have hunitR : IsUnit (algebraMap R (Localization.Away r) r) := IsLocalization.Away.algebraMap_isUnit r
  have hintC : ∀ c : C, IsIntegral (MvPolynomial (Fin d) (Localization.Away r))
      (algebraMap C (Localization.Away (algebraMap R C r)) c) := by
    intro c
    obtain ⟨n, P, hPm, hP⟩ := hint c

    let P₂ : Polynomial (Localization.Away (algebraMap R C r)) :=
      P.map ((algebraMap C (Localization.Away (algebraMap R C r))).comp
        (algebraMap (Algebra.adjoin R (Set.range z)) C))
    have hP₂m : P₂.Monic := hPm.map _
    have hP₂ : P₂.eval (algebraMap C (Localization.Away (algebraMap R C r)) (r ^ n • c)) = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hP, map_zero]
    have hlift : P₂ ∈ Polynomial.lifts (algebraMap (MvPolynomial (Fin d) (Localization.Away r))
        (Localization.Away (algebraMap R C r))) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j
      rw [Polynomial.coeff_map, RingHom.comp_apply]
      obtain ⟨t, ht⟩ := hrange _ (P.coeff j).2
      exact ⟨t, ht⟩
    obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hP₂m
    have hint1 : IsIntegral (MvPolynomial (Fin d) (Localization.Away r))
        (algebraMap C (Localization.Away (algebraMap R C r)) (r ^ n • c)) := by
      refine ⟨Q, hQm, ?_⟩
      rw [Polynomial.eval₂_eq_eval_map, hQ]
      exact hP₂

    obtain ⟨u, hu⟩ := hunitR
    have hru : algebraMap C (Localization.Away (algebraMap R C r)) (algebraMap R C r) =
        algebraMap (Localization.Away r) (Localization.Away (algebraMap R C r)) u := by
      rw [hu, hf]
    have heq : algebraMap C (Localization.Away (algebraMap R C r)) c =
        algebraMap (MvPolynomial (Fin d) (Localization.Away r)) (Localization.Away (algebraMap R C r))
          (MvPolynomial.C (↑(u⁻¹ ^ n) : Localization.Away r)) *
        algebraMap C (Localization.Away (algebraMap R C r)) (r ^ n • c) := by
      rw [halg, hψC, Algebra.smul_def, map_mul, map_pow, map_pow, hru, ← map_pow, ← mul_assoc, ← map_mul,
        ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, map_one,
        one_mul]
    rw [heq]
    exact (isIntegral_algebraMap).mul hint1

  haveI hIntAll : Algebra.IsIntegral (MvPolynomial (Fin d) (Localization.Away r))
      (Localization.Away (algebraMap R C r)) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨c, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap R C r)) x
    obtain ⟨m, hsm⟩ : ∃ m : ℕ, algebraMap R C r ^ m = (s : C) := (Submonoid.mem_powers_iff _ _).mp s.2
    have hsunit : IsUnit (algebraMap C (Localization.Away (algebraMap R C r)) (s : C)) :=
      IsLocalization.map_units _ s
    obtain ⟨u, hu⟩ := hunitR

    have hs : algebraMap C (Localization.Away (algebraMap R C r)) (s : C) =
        algebraMap (Localization.Away r) (Localization.Away (algebraMap R C r)) (↑(u ^ m)) := by
      rw [← hsm, map_pow, Units.val_pow_eq_pow_val, map_pow, hu, hf]
    have hx : IsLocalization.mk' (Localization.Away (algebraMap R C r)) c s =
        algebraMap C (Localization.Away (algebraMap R C r)) c *
          algebraMap (MvPolynomial (Fin d) (Localization.Away r)) (Localization.Away (algebraMap R C r))
            (MvPolynomial.C (↑(u ^ m)⁻¹ : Localization.Away r)) := by
      rw [halg, hψC]
      apply (hsunit.mul_left_inj).mp
      rw [IsLocalization.mk'_spec, mul_assoc, hs, ← map_mul, Units.inv_mul, map_one, mul_one]
    rw [hx]
    exact (hintC c).mul isIntegral_algebraMap

  have hinjAlg : Function.Injective (algebraMap (MvPolynomial (Fin d) (Localization.Away r))
      (Localization.Away (algebraMap R C r))) := hψinj
  have h1 := ringKrullDim_le_of_isIntegral_of_injective hinjAlg
  have h2 : ringKrullDim (Localization.Away (algebraMap R C r)) ≤ ringKrullDim C :=
    ringKrullDim_localization_le (Submonoid.powers (algebraMap R C r))
  have h3 : ringKrullDim (MvPolynomial (Fin d) (Localization.Away r)) =
      ringKrullDim (Localization.Away r) + d := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_eq_fintype_card, Fintype.card_fin]
  calc ringKrullDim (Localization.Away r) + d
      = ringKrullDim (MvPolynomial (Fin d) (Localization.Away r)) := h3.symm
    _ ≤ ringKrullDim (Localization.Away (algebraMap R C r)) := h1
    _ ≤ ringKrullDim C := h2

include k in
set_option backward.isDefEq.respectTransparency false in

theorem main {d : ℕ} (z : Fin d → C) (hz : AlgebraicIndependent R z) (r : R) (hr : r ≠ 0)
    (hint : ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c))
    (p : Ideal R) [p.IsMaximal] (hrp : r ∉ p)
    (Q : Ideal C) (hQ : Q ∈ (p.map (algebraMap R C)).minimalPrimes) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (C ⧸ Q) := by
  classical
  haveI hQprime : Q.IsPrime := hQ.1.1
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  haveI : Algebra.FiniteType k C := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C

  have hQp : Q.under R = p := by
    have h1 : p ≤ Q.under R := by
      rw [Ideal.under_def, ← Ideal.map_le_iff_le_comap]; exact hQ.1.2
    exact (Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsPrime.ne_top inferInstance) h1).symm
  haveI : Q.LiesOver p := ⟨hQp.symm⟩

  have hker : p.map (algebraMap R C) ≤ Q := hQ.1.2
  haveI hQb : (Q.map (Ideal.Quotient.mk (p.map (algebraMap R C)))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have exists_place_above₆ : (Q.map (Ideal.Quotient.mk (p.map (algebraMap R C)))).height = 0 := by
    rw [Ideal.height_eq_zero_iff]
    refine ⟨⟨hQb, bot_le⟩, ?_⟩
    rintro P' ⟨hP', -⟩ hle
    haveI := hP'
    have hcm : (Q.map (Ideal.Quotient.mk (p.map (algebraMap R C)))).comap
        (Ideal.Quotient.mk (p.map (algebraMap R C))) = Q := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker]
      exact sup_eq_left.mpr hker
    have h1 : P'.comap (Ideal.Quotient.mk (p.map (algebraMap R C))) ≤ Q := by
      rw [← hcm]; exact Ideal.comap_mono hle
    have h2 : p.map (algebraMap R C) ≤ P'.comap (Ideal.Quotient.mk (p.map (algebraMap R C))) := by
      intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact zero_mem _
    have h3 : Q ≤ P'.comap (Ideal.Quotient.mk (p.map (algebraMap R C))) :=
      hQ.2 ⟨Ideal.comap_isPrime _ P', h2⟩ h1
    exact (Ideal.map_mono h3).trans Ideal.map_comap_le
  have hhtQ : Q.height ≤ p.height := by
    have := Ideal.height_le_height_add_of_liesOver p Q
    rwa [exists_place_above₆, add_zero] at this

  have hdisj : Disjoint ((Submonoid.powers r : Submonoid R) : Set R) (p : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hrp (Ideal.IsPrime.mem_of_pow_mem inferInstance n hn)
  have hhtp : (p.height : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away r) := by
    rw [← IsLocalization.height_map_of_disjoint (S := Localization.Away r) (Submonoid.powers r) p hdisj]
    exact Ideal.height_le_ringKrullDim_of_ne_top
      ((IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers r) (Localization.Away r) p).mpr
        hdisj)

  have hDF := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k Q
  have hC := ringKrullDim_localization_add_le k z hz r hr hint

  haveI : Nontrivial (C ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
  haveI : Nontrivial (Localization.Away r) :=
    (IsLocalization.isDomain_localization (M := Submonoid.powers r)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hr)).toNontrivial
  obtain ⟨nR, hnR⟩ := exists_ringKrullDim_eq_natCast k R
  obtain ⟨nC, hnC⟩ := exists_ringKrullDim_eq_natCast k C
  obtain ⟨e, he⟩ := exists_ringKrullDim_eq_natCast k (C ⧸ Q)
  have hRr_le : ringKrullDim (Localization.Away r) ≤ nR :=
    hnR ▸ ringKrullDim_localization_le (Submonoid.powers r)
  obtain ⟨a, ha⟩ := exists_nat_eq (ringKrullDim_nonneg_of_nontrivial) hRr_le
  obtain ⟨hq, hhq⟩ : ∃ hq : ℕ, Q.height = hq :=
    ⟨_, (ENat.coe_toNat (Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance))).symm⟩
  obtain ⟨hp, hhp⟩ : ∃ hp : ℕ, p.height = hp :=
    ⟨_, (ENat.coe_toNat (Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance))).symm⟩
  rw [hhq, hnC, he] at hDF
  rw [ha, hnC] at hC
  rw [hhp, ha] at hhtp
  rw [hhq, hhp] at hhtQ
  rw [he]
  have e1 : hq + e = nC := by exact_mod_cast hDF
  have e2 : a + d ≤ nC := by exact_mod_cast hC
  have e3 : hp ≤ a := by exact_mod_cast hhtp
  have e4 : hq ≤ hp := by exact_mod_cast hhtQ
  have : d ≤ e := by omega
  exact_mod_cast this

end Main

end FibreDimensionBound

theorem solution
    (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C]
    {d : ℕ} (z : Fin d → C) (hz : AlgebraicIndependent R z) (r : R) (hr : r ≠ 0)
    (hint : ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c))
    (p : Ideal R) [p.IsMaximal] (hrp : r ∉ p)
    (Q : Ideal C) (hQ : Q ∈ (p.map (algebraMap R C)).minimalPrimes) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (C ⧸ Q) :=
  FibreDimensionBound.main k z hz r hr hint p hrp Q hQ
end S_Ideal_natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent
end FermatProofs
end
section

set_option autoImplicit false

universe u v w

theorem Ideal.natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent
    (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C]
    {d : ℕ} (z : Fin d → C) (hz : AlgebraicIndependent R z) (r : R) (hr : r ≠ 0)
    (hint : ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c))
    (p : Ideal R) [p.IsMaximal] (hrp : r ∉ p)
    (Q : Ideal C) (hQ : Q ∈ (p.map (algebraMap R C)).minimalPrimes) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (C ⧸ Q) := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent.solution
end
section
namespace FermatProofs.S_Ideal_exists_ne_zero_and_forall_isMaximal_radical_map_isPrime

set_option autoImplicit false

universe u v w

namespace GenericIrreducibilityAffine

open Ideal

theorem nilradical_isPrime_of_radicial {A D : Type*} [CommRing A] [Nontrivial A] [CommRing D] [IsDomain D]
    (j : D →+* A) (hj : Function.Injective j) (g : A)
    (hg : ∀ Q ∈ minimalPrimes A, g ∉ Q)
    (hrad : ∀ a : A, ∃ m M : ℕ, 0 < M ∧ (g ^ m * a) ^ M ∈ j.range) :
    (nilradical A).IsPrime := by

  have hmem : ∀ a : A, (∀ Q ∈ minimalPrimes A, a ∈ Q) → a ∈ nilradical A := by
    intro a ha
    rw [nilradical, Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP0, hP⟩
    haveI := hP
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hP0
    exact hQP (ha Q hQ)

  have hnil : ∀ (a : A) (m M : ℕ), 0 < M → (g ^ m * a) ^ M = 0 → a ∈ nilradical A := by
    intro a m M hM h0
    apply hmem
    intro Q hQ
    haveI : Q.IsPrime := hQ.1.1
    have h1 : g ^ m * a ∈ Q := Ideal.IsPrime.mem_of_pow_mem inferInstance M (by rw [h0]; exact zero_mem Q)
    rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h | h
    · exact absurd (Ideal.IsPrime.mem_of_pow_mem inferInstance m h) (hg Q hQ)
    · exact h
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : A) ∈ nilradical A := htop ▸ Submodule.mem_top
    rw [mem_nilradical] at h1
    obtain ⟨N, hN⟩ := h1
    rw [one_pow] at hN
    exact one_ne_zero hN
  · intro a b hab
    rw [mem_nilradical] at hab
    obtain ⟨N, hN⟩ := hab
    obtain ⟨m, M, hM, α, hα⟩ := hrad a
    obtain ⟨m', M', hM', β, hβ⟩ := hrad b

    have h1 : j ((α ^ M' * β ^ M) ^ N) = 0 := by
      rw [map_pow, map_mul, map_pow, map_pow, hα, hβ, ← pow_mul, ← pow_mul, mul_comm M' M,
        ← mul_pow, show (g ^ m * a) * (g ^ m' * b) = g ^ (m + m') * (a * b) by ring, mul_pow,
        mul_pow, ← pow_mul (a * b), mul_comm (M * M') N, pow_mul (a * b), hN,
        zero_pow (Nat.pos_iff_ne_zero.mp (Nat.mul_pos hM hM')), mul_zero]
    have h2 : (α ^ M' * β ^ M) ^ N = 0 := hj (by rw [h1, map_zero])
    have h3 : α ^ M' * β ^ M = 0 := pow_eq_zero_iff'.mp h2 |>.1
    rcases mul_eq_zero.mp h3 with h | h
    · left
      have hα0 : α = 0 := pow_eq_zero_iff'.mp h |>.1
      refine hnil a m M hM ?_
      rw [← hα, hα0, map_zero]
    · right
      have hβ0 : β = 0 := pow_eq_zero_iff'.mp h |>.1
      refine hnil b m' M' hM' ?_
      rw [← hβ, hβ0, map_zero]

section OptionEquiv

variable {R S : Type*} [CommRing R] [CommRing S] {σ : Type*}

lemma optionEquivLeft_symm_C (p : MvPolynomial σ R) :
    (MvPolynomial.optionEquivLeft R σ).symm (Polynomial.C p) = MvPolynomial.rename some p := by
  simp [MvPolynomial.optionEquivLeft]

lemma map_optionEquivLeft_symm (f : R →+* S) (F : Polynomial (MvPolynomial σ R)) :
    MvPolynomial.map f ((MvPolynomial.optionEquivLeft R σ).symm F) =
      (MvPolynomial.optionEquivLeft S σ).symm (F.map (MvPolynomial.map f)) := by
  have key : (MvPolynomial.map f).comp
      ((MvPolynomial.optionEquivLeft R σ).symm : Polynomial (MvPolynomial σ R) →+* MvPolynomial (Option σ) R) =
      ((MvPolynomial.optionEquivLeft S σ).symm : Polynomial (MvPolynomial σ S) →+* MvPolynomial (Option σ) S).comp
        (Polynomial.mapRingHom (MvPolynomial.map f)) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, Polynomial.coe_mapRingHom,
        Polynomial.map_C, optionEquivLeft_symm_C, MvPolynomial.map_rename]
    · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, Polynomial.coe_mapRingHom,
        Polynomial.map_X, MvPolynomial.optionEquivLeft_symm_X, MvPolynomial.map_X]
  exact congrArg (fun φ => φ F) key

lemma aeval_optionEquivLeft_symm {C : Type*} [CommRing C] [Algebra R C] {d : ℕ}
    (z : Fin d → C) (w : C) (F : Polynomial (MvPolynomial (Fin d) R)) :
    MvPolynomial.aeval (fun o : Option (Fin d) => o.elim w z) ((MvPolynomial.optionEquivLeft R (Fin d)).symm F) =
      F.eval₂ (MvPolynomial.aeval z : MvPolynomial (Fin d) R →ₐ[R] C).toRingHom w := by
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, map_optionEquivLeft_symm,
    MvPolynomial.optionEquivLeft_elim_eval, AlgEquiv.apply_symm_apply, Polynomial.map_map,
    Polynomial.eval_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro i
    simp

end OptionEquiv

section General

theorem ringKrullDim_le_of_isIntegral {B S : Type*} [CommRing B] [CommRing S] (f : B →+* S)
    (hf : f.IsIntegral) : ringKrullDim S ≤ ringKrullDim B := by
  letI : Algebra B S := f.toAlgebra
  haveI : Algebra.IsIntegral B S := ⟨hf⟩
  change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum B)
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B S)) ?_
  intro q1 q2 hlt
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
  obtain ⟨y, hy2, hy1⟩ := SetLike.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt)
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff
    ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
    (Algebra.IsIntegral.isIntegral y)

theorem radical_eq_comap_nilradical {C : Type*} [CommRing C] (I : Ideal C) :
    I.radical = (nilradical (C ⧸ I)).comap (Ideal.Quotient.mk I) := by
  ext x
  rw [Ideal.mem_comap, mem_nilradical, Ideal.mem_radical_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hn]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_pow]; exact hn)⟩

theorem comap_mem_minimalPrimes {C : Type*} [CommRing C] (I : Ideal C) {Qb : Ideal (C ⧸ I)}
    (hQb : Qb ∈ minimalPrimes (C ⧸ I)) : Qb.comap (Ideal.Quotient.mk I) ∈ I.minimalPrimes := by
  haveI : Qb.IsPrime := hQb.1.1
  refine ⟨⟨Ideal.comap_isPrime _ Qb, ?_⟩, ?_⟩
  · intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  · rintro P ⟨hP, hIP⟩ hle
    haveI := hP
    have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by rwa [Ideal.mk_ker]
    haveI hPm : (P.map (Ideal.Quotient.mk I)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
    have h1 : P.map (Ideal.Quotient.mk I) ≤ Qb := by
      rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective Qb]
      exact Ideal.map_mono hle
    have h2 : Qb ≤ P.map (Ideal.Quotient.mk I) := hQb.2 ⟨hPm, bot_le⟩ h1
    intro x hx
    have h3 : x ∈ (P.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) := h2 hx
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hker] at h3

end General

section Main

variable (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C] [FaithfulSMul R C]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12800000 in
set_option synthInstance.maxHeartbeats 1600000 in
theorem main
    (hgi : ∀ θ : FractionRing C,
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) :
    ∃ r : R, r ≠ 0 ∧ ∀ n : Ideal R, n.IsMaximal → r ∉ n →
      n.map (algebraMap R C) = ⊤ ∨ (n.map (algebraMap R C)).radical.IsPrime := by
  classical

  obtain ⟨r₁, hr₁, d, z, w, F, g, hz, hFm, hFroot, hFirr, hg0, hrad, hint⟩ :=
    Algebra.exists_monic_irreducible_map_algebraicClosure_hypersurfaceModel_of_forall_isSeparable k hgi

  let G : MvPolynomial (Option (Fin d)) R := (MvPolynomial.optionEquivLeft R (Fin d)).symm F
  have hGirr : Irreducible (MvPolynomial.map (algebraMap R (AlgebraicClosure (FractionRing R))) G) := by
    change Irreducible (MvPolynomial.map _ ((MvPolynomial.optionEquivLeft R (Fin d)).symm F))
    rw [map_optionEquivLeft_symm]
    exact (MulEquiv.irreducible_iff
      (MvPolynomial.optionEquivLeft (AlgebraicClosure (FractionRing R)) (Fin d)).symm.toMulEquiv).mpr hFirr
  obtain ⟨c₂, hc₂, hBN⟩ :=
    MvPolynomial.exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure G hGirr

  obtain ⟨μ, hμ⟩ := CompatibilityTheory.MvPolynomial.ne_zero_iff.mp hg0
  refine ⟨r₁ * c₂ * g.coeff μ, mul_ne_zero (mul_ne_zero hr₁ hc₂) hμ, ?_⟩
  intro n hn hrn
  haveI := hn
  have hr₁n : r₁ ∉ n := fun h => hrn (n.mul_mem_right _ (n.mul_mem_right _ h))
  have hc₂n : c₂ ∉ n := fun h => hrn (n.mul_mem_right _ (n.mul_mem_left _ h))
  have hγn : g.coeff μ ∉ n := fun h => hrn (n.mul_mem_left _ h)
  by_cases htop : n.map (algebraMap R C) = ⊤
  · exact Or.inl htop
  right

  haveI hAnt : Nontrivial (C ⧸ n.map (algebraMap R C)) := Ideal.Quotient.nontrivial_iff.mpr htop
  let φ : R →+* n.ResidueField := algebraMap R n.ResidueField
  have hφ0 : ∀ x : R, φ x = 0 ↔ x ∈ n := fun x => Ideal.algebraMap_residueField_eq_zero
  let π : C →+* C ⧸ n.map (algebraMap R C) := Ideal.Quotient.mk (n.map (algebraMap R C))
  let πₐ : C →ₐ[R] C ⧸ n.map (algebraMap R C) := Ideal.Quotient.mkₐ R (n.map (algebraMap R C))
  have hππ : ∀ c, πₐ c = π c := fun _ => rfl
  have hπsurj : Function.Surjective π := Ideal.Quotient.mk_surjective

  have hi₁ : n ≤ RingHom.ker (π.comp (algebraMap R C)) := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hx
  have hi₂ : n.primeCompl ≤ (IsUnit.submonoid (C ⧸ n.map (algebraMap R C))).comap (π.comp (algebraMap R C)) := by
    intro x hx
    obtain ⟨y, u, hu, hyx⟩ := hn.exists_inv hx
    change IsUnit (π (algebraMap R C x))
    refine isUnit_iff_exists_inv.mpr ⟨π (algebraMap R C y), ?_⟩
    rw [← map_mul, ← map_mul, mul_comm x y, show y * x = 1 - u by rw [← hyx]; ring, map_sub, map_one,
      map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hu), sub_zero]
  let i : n.ResidueField →+* C ⧸ n.map (algebraMap R C) := Ideal.ResidueField.lift n _ hi₁ hi₂
  have hiφ : ∀ x : R, i (φ x) = π (algebraMap R C x) := fun x => Ideal.ResidueField.lift_algebraMap n _ hi₁ hi₂ x
  have hiφ' : i.comp φ = π.comp (algebraMap R C) := RingHom.ext hiφ

  let zb : Fin d → C ⧸ n.map (algebraMap R C) := fun i => π (z i)
  let wb : C ⧸ n.map (algebraMap R C) := π w
  let ψ : MvPolynomial (Fin d) n.ResidueField →+* C ⧸ n.map (algebraMap R C) := MvPolynomial.eval₂Hom i zb
  have hψC : ∀ y, ψ (MvPolynomial.C y) = i y := fun y => MvPolynomial.eval₂Hom_C i zb y
  have hψX : ∀ t, ψ (MvPolynomial.X t) = zb t := fun t => MvPolynomial.eval₂Hom_X' i zb t
  have hψmap : ∀ q : MvPolynomial (Fin d) R, ψ (MvPolynomial.map φ q) = π (MvPolynomial.aeval z q) := by
    intro q
    change MvPolynomial.eval₂Hom i zb (MvPolynomial.map φ q) = π (MvPolynomial.eval₂ (algebraMap R C) z q)
    rw [MvPolynomial.eval₂Hom_map_hom, hiφ', MvPolynomial.eval₂_comp_left]
    rfl

  have hGbirr : Irreducible (MvPolynomial.map φ G) := hBN n.ResidueField φ ((hφ0 c₂).not.mpr hc₂n)
  have hGbprime : Prime (MvPolynomial.map φ G) :=
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hGbirr)
  haveI hDprime : (Ideal.span {MvPolynomial.map φ G}).IsPrime :=
    (Ideal.span_singleton_prime hGbprime.ne_zero).mpr hGbprime
  haveI : IsDomain (MvPolynomial (Option (Fin d)) n.ResidueField ⧸ Ideal.span {MvPolynomial.map φ G}) :=
    Ideal.Quotient.isDomain _

  let j₀ : MvPolynomial (Option (Fin d)) n.ResidueField →+* C ⧸ n.map (algebraMap R C) :=
    MvPolynomial.eval₂Hom i fun o => o.elim wb zb
  have hj₀G : j₀ (MvPolynomial.map φ G) = 0 := by
    have h1 : j₀ (MvPolynomial.map φ G) =
        π (MvPolynomial.aeval (fun o : Option (Fin d) => o.elim w z) G) := by
      change MvPolynomial.eval₂Hom i _ (MvPolynomial.map φ G) =
        π (MvPolynomial.eval₂ (algebraMap R C) (fun o : Option (Fin d) => o.elim w z) G)
      rw [MvPolynomial.eval₂Hom_map_hom, hiφ', MvPolynomial.eval₂_comp_left]
      change MvPolynomial.eval₂ _ _ G = MvPolynomial.eval₂ _ _ G
      congr 1
      funext o
      cases o <;> rfl
    rw [h1, aeval_optionEquivLeft_symm, hFroot, map_zero]
  let j : (MvPolynomial (Option (Fin d)) n.ResidueField ⧸ Ideal.span {MvPolynomial.map φ G}) →+*
      C ⧸ n.map (algebraMap R C) :=
    Ideal.Quotient.lift _ j₀ (by
      intro a ha
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, hj₀G, mul_zero])
  have hjmk : ∀ q, j (Ideal.Quotient.mk _ q) = j₀ q := fun q => rfl

  have hrangeA : ∀ a ∈ Algebra.adjoin R (Set.range z), π a ∈ ψ.range := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact ⟨MvPolynomial.X t, hψX t⟩
    | algebraMap x =>
      exact ⟨MvPolynomial.C (φ x), by rw [hψC, hiφ]⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hintA : ψ.IsIntegral := by
    intro ab
    obtain ⟨c, rfl⟩ := hπsurj ab
    obtain ⟨n₀, P, hPm, hP⟩ := hint c
    let P₂ : Polynomial (C ⧸ n.map (algebraMap R C)) :=
      P.map (π.comp (algebraMap (Algebra.adjoin R (Set.range z)) C))
    have hP₂m : P₂.Monic := hPm.map _
    have hP₂ : P₂.eval (π (r₁ ^ n₀ • c)) = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hP, map_zero]
    have hlift : P₂ ∈ Polynomial.lifts ψ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro t
      rw [Polynomial.coeff_map, RingHom.comp_apply]
      obtain ⟨s, hs⟩ := hrangeA _ (P.coeff t).2
      exact ⟨s, hs⟩
    obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hP₂m
    have hint1 : ψ.IsIntegralElem (π (r₁ ^ n₀ • c)) := by
      refine ⟨Q, hQm, ?_⟩
      rw [Polynomial.eval₂_eq_eval_map, hQ]
      exact hP₂

    have hu : φ r₁ ≠ 0 := (hφ0 r₁).not.mpr hr₁n
    have heq : π c = ψ (MvPolynomial.C ((φ r₁)⁻¹ ^ n₀)) * π (r₁ ^ n₀ • c) := by
      rw [hψC, Algebra.smul_def, map_mul, ← hiφ, map_pow, map_pow, map_pow, ← mul_assoc, ← mul_pow,
        ← map_mul, inv_mul_cancel₀ hu, map_one, one_pow, one_mul]
    rw [heq]
    exact RingHom.IsIntegralElem.mul ψ (RingHom.isIntegralElem_map ψ) hint1

  let θ₀ : MvPolynomial (Fin d) n.ResidueField →+* MvPolynomial (Option (Fin d)) n.ResidueField :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun t => MvPolynomial.X (some t)
  let θ : MvPolynomial (Fin d) n.ResidueField →+*
      (MvPolynomial (Option (Fin d)) n.ResidueField ⧸ Ideal.span {MvPolynomial.map φ G}) :=
    (Ideal.Quotient.mk _).comp θ₀
  have hθ₀ : θ₀ = (MvPolynomial.rename (R := n.ResidueField) (some : Fin d → Option (Fin d))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro y; simp [θ₀]
    · intro t; simp [θ₀, MvPolynomial.rename_X]
  have hjθ : j.comp θ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro y
      change j (Ideal.Quotient.mk _ (θ₀ (MvPolynomial.C y))) = ψ (MvPolynomial.C y)
      rw [hjmk, hψC]
      simp [θ₀, j₀]
    · intro t
      change j (Ideal.Quotient.mk _ (θ₀ (MvPolynomial.X t))) = ψ (MvPolynomial.X t)
      rw [hjmk, hψX]
      simp [θ₀, j₀]
  have hθint : θ.IsIntegral := by

    have ht : θ.IsIntegralElem (Ideal.Quotient.mk (Ideal.span {MvPolynomial.map φ G}) (MvPolynomial.X none)) := by
      refine ⟨F.map (MvPolynomial.map φ), hFm.map _, ?_⟩
      have h1 : (F.map (MvPolynomial.map φ)).eval₂ θ₀ (MvPolynomial.X none) = MvPolynomial.map φ G := by
        change _ = MvPolynomial.map φ ((MvPolynomial.optionEquivLeft R (Fin d)).symm F)
        rw [map_optionEquivLeft_symm, hθ₀]
        rfl
      have h2 := congrArg (Ideal.Quotient.mk (Ideal.span {MvPolynomial.map φ G})) h1
      rw [Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)] at h2
      exact h2
    intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction q using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk (Ideal.span {MvPolynomial.map φ G}) (MvPolynomial.C a) = θ (MvPolynomial.C a) := by
        change _ = Ideal.Quotient.mk _ (θ₀ (MvPolynomial.C a))
        simp [θ₀]
      rw [this]
      exact RingHom.isIntegralElem_map θ
    | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add θ hp hq
    | mul_X p o hp =>
      rw [map_mul]
      refine RingHom.IsIntegralElem.mul θ hp ?_
      cases o with
      | none => exact ht
      | some t =>
        have : Ideal.Quotient.mk (Ideal.span {MvPolynomial.map φ G}) (MvPolynomial.X (some t)) =
            θ (MvPolynomial.X t) := by
          change _ = Ideal.Quotient.mk _ (θ₀ (MvPolynomial.X t))
          simp [θ₀]
        rw [this]
        exact RingHom.isIntegralElem_map θ

  have hinjQ : ∀ Qb ∈ minimalPrimes (C ⧸ n.map (algebraMap R C)),
      ∀ b : MvPolynomial (Fin d) n.ResidueField, Ideal.Quotient.mk Qb (ψ b) = 0 → b = 0 := by
    intro Qb hQb
    haveI hQbp : Qb.IsPrime := hQb.1.1

    have hQ : Qb.comap (Ideal.Quotient.mk (n.map (algebraMap R C))) ∈ (n.map (algebraMap R C)).minimalPrimes :=
      comap_mem_minimalPrimes _ hQb
    have hdimQ := Ideal.natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent
      k z hz r₁ hr₁ hint n hr₁n _ hQ
    have hQbeq : Qb = (Qb.comap (Ideal.Quotient.mk (n.map (algebraMap R C)))).map
        (Ideal.Quotient.mk (n.map (algebraMap R C))) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Qb).symm
    have hdimQb : (d : WithBot ℕ∞) ≤ ringKrullDim ((C ⧸ n.map (algebraMap R C)) ⧸ Qb) := by
      have e := (Ideal.quotEquivOfEq hQbeq).trans
        (DoubleQuot.quotQuotEquivQuotOfLE (comap_mem_minimalPrimes _ hQb).1.2)
      rw [ringKrullDim_eq_of_ringEquiv e]
      exact hdimQ

    let ψb : MvPolynomial (Fin d) n.ResidueField →+* (C ⧸ n.map (algebraMap R C)) ⧸ Qb :=
      (Ideal.Quotient.mk Qb).comp ψ
    have hψb : ∀ b, ψb b = Ideal.Quotient.mk Qb (ψ b) := fun _ => rfl
    haveI : IsDomain ((C ⧸ n.map (algebraMap R C)) ⧸ Qb) := Ideal.Quotient.isDomain Qb
    haveI hpprime : (RingHom.ker ψb).IsPrime := RingHom.ker_isPrime ψb

    have hψbint : ψb.IsIntegral :=
      RingHom.IsIntegral.trans ψ (Ideal.Quotient.mk Qb) hintA
        (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
    have hlift_int : (RingHom.kerLift ψb).IsIntegral := by
      refine RingHom.IsIntegral.tower_top (Ideal.Quotient.mk (RingHom.ker ψb)) (RingHom.kerLift ψb) ?_
      have hc : (RingHom.kerLift ψb).comp (Ideal.Quotient.mk (RingHom.ker ψb)) = ψb :=
        RingHom.ext fun b => RingHom.kerLift_mk ψb b
      rw [hc]
      exact hψbint
    have hdim1 : ringKrullDim ((C ⧸ n.map (algebraMap R C)) ⧸ Qb) ≤
        ringKrullDim (MvPolynomial (Fin d) n.ResidueField ⧸ RingHom.ker ψb) :=
      ringKrullDim_le_of_isIntegral (RingHom.kerLift ψb) hlift_int

    have hDF := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType n.ResidueField (RingHom.ker ψb)
    have hdimB : ringKrullDim (MvPolynomial (Fin d) n.ResidueField) = d := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hdimB] at hDF
    have hht0 : (RingHom.ker ψb).height = 0 := by
      obtain ⟨hq, hhq⟩ : ∃ hq : ℕ, (RingHom.ker ψb).height = hq :=
        ⟨_, (ENat.coe_toNat (Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance))).symm⟩
      have hle : (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin d) n.ResidueField ⧸ RingHom.ker ψb) :=
        hdimQb.trans hdim1
      have hlt : ringKrullDim (MvPolynomial (Fin d) n.ResidueField ⧸ RingHom.ker ψb) ≤ d := by
        rw [← hdimB]; exact ringKrullDim_quotient_le _
      have heq : ringKrullDim (MvPolynomial (Fin d) n.ResidueField ⧸ RingHom.ker ψb) = d := le_antisymm hlt hle
      rw [hhq, heq] at hDF
      have : hq + d = d := by exact_mod_cast hDF
      have : hq = 0 := by omega
      rw [hhq, this]; rfl
    have hker : RingHom.ker ψb = ⊥ := by
      have hmin := Ideal.height_eq_zero_iff.mp hht0
      rw [IsDomain.minimalPrimes_eq_singleton_bot] at hmin
      exact hmin
    intro b hb
    have : b ∈ RingHom.ker ψb := by rw [RingHom.mem_ker, hψb]; exact hb
    rwa [hker] at this

  obtain ⟨Q₀, hQ₀, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal (C ⧸ n.map (algebraMap R C))))
    (J := (Classical.arbitrary (MaximalSpectrum (C ⧸ n.map (algebraMap R C)))).asIdeal) bot_le
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact hinjQ Q₀ hQ₀ b (by rw [hb, map_zero])
  let gb : C ⧸ n.map (algebraMap R C) := ψ (MvPolynomial.map φ g)
  have hgb : ∀ Qb ∈ minimalPrimes (C ⧸ n.map (algebraMap R C)), gb ∉ Qb := by
    intro Qb hQb hmem
    have h1 : MvPolynomial.map φ g = 0 := hinjQ Qb hQb _ (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    have h2 : (MvPolynomial.map φ g).coeff μ = 0 := by rw [h1, CompatibilityTheory.MvPolynomial.coeff_zero]
    rw [CompatibilityTheory.MvPolynomial.coeff_map] at h2
    exact hγn ((hφ0 _).mp h2)

  have hjinj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    letI : Algebra (MvPolynomial (Fin d) n.ResidueField)
        (MvPolynomial (Option (Fin d)) n.ResidueField ⧸ Ideal.span {MvPolynomial.map φ G}) := θ.toAlgebra
    have hxint : IsIntegral (MvPolynomial (Fin d) n.ResidueField) x := hθint x
    have hne := CompatibilityTheory.Ideal.comap_ne_bot_of_integral_mem (I := RingHom.ker j) hx0 ((RingHom.mem_ker).mpr hx) hxint
    apply hne
    rw [eq_bot_iff]
    intro b hb
    rw [Ideal.mem_comap, RingHom.mem_ker] at hb
    change j (θ b) = 0 at hb
    rw [← RingHom.comp_apply, hjθ] at hb
    exact (Submodule.mem_bot _).mpr (hψinj (by rw [hb, map_zero]))

  have hrangeJ : ∀ a ∈ Algebra.adjoin R (insert w (Set.range z)), π a ∈ j.range := by
    have hj₀r : ∀ q, j₀ q ∈ j.range := fun q => ⟨Ideal.Quotient.mk _ q, hjmk q⟩
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨t, rfl⟩
      · refine ⟨Ideal.Quotient.mk _ (MvPolynomial.X none), ?_⟩
        rw [hjmk]; exact MvPolynomial.eval₂Hom_X' _ _ _
      · refine ⟨Ideal.Quotient.mk _ (MvPolynomial.X (some t)), ?_⟩
        rw [hjmk]; exact MvPolynomial.eval₂Hom_X' _ _ _
    | algebraMap x =>
      refine ⟨Ideal.Quotient.mk _ (MvPolynomial.C (φ x)), ?_⟩
      rw [hjmk]
      change j₀ (MvPolynomial.C (φ x)) = π (algebraMap R C x)
      rw [MvPolynomial.eval₂Hom_C, hiφ]
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hradA : ∀ a : C ⧸ n.map (algebraMap R C), ∃ m M : ℕ, 0 < M ∧ (gb ^ m * a) ^ M ∈ j.range := by
    intro a
    obtain ⟨c, rfl⟩ := hπsurj a
    obtain ⟨m, M, hM, hmem⟩ := hrad c
    refine ⟨m, M, hM, ?_⟩
    have h1 : gb = π (MvPolynomial.aeval z g) := hψmap g
    rw [h1, ← map_pow, ← map_mul, ← map_pow]
    exact hrangeJ _ hmem

  have hprime : (nilradical (C ⧸ n.map (algebraMap R C))).IsPrime :=
    nilradical_isPrime_of_radicial j hjinj gb hgb hradA
  rw [radical_eq_comap_nilradical]
  exact Ideal.comap_isPrime _ _

end Main

end GenericIrreducibilityAffine

theorem solution
    (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C] [FaithfulSMul R C]
    (hgi : ∀ θ : FractionRing C,
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) :
    ∃ r : R, r ≠ 0 ∧ ∀ n : Ideal R, n.IsMaximal → r ∉ n →
      n.map (algebraMap R C) = ⊤ ∨ (n.map (algebraMap R C)).radical.IsPrime :=
  GenericIrreducibilityAffine.main k hgi
end S_Ideal_exists_ne_zero_and_forall_isMaximal_radical_map_isPrime
end FermatProofs
end
section

set_option autoImplicit false

universe u v w

theorem Ideal.exists_ne_zero_and_forall_isMaximal_radical_map_isPrime
    (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C] [FaithfulSMul R C]
    (hgi : ∀ θ : FractionRing C,
      IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) θ →
      θ ∈ IntermediateField.adjoin k (Set.range (algebraMap R (FractionRing C)))) :
    ∃ r : R, r ≠ 0 ∧ ∀ n : Ideal R, n.IsMaximal → r ∉ n →
      n.map (algebraMap R C) = ⊤ ∨ (n.map (algebraMap R C)).radical.IsPrime := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_exists_ne_zero_and_forall_isMaximal_radical_map_isPrime.solution
end
