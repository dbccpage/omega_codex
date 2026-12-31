import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.MiddleDegreeStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.DualSteinbergSequences
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.DimensionShifting
import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.PointsSeparate
section
open Polynomial IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.ReducedSubalgebraAnnihilator

theorem semi_aux {O B : Type} [CommRing O] [IsDomain O] [CommRing B] [Algebra O B] [Algebra.IsIntegral O B]
    (C : Subalgebra O B) (hC : ∀ a ∈ C, ∀ n : ℕ, a ^ n = 0 → a = 0) {a : B} (ha : a ∈ C) :
    ∃ (q : O) (b : B), q ≠ 0 ∧ algebraMap O B q * a = a ^ 2 * b := by
  obtain ⟨p, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := O) a
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hm.ne_zero 0
  set k := rootMultiplicity 0 p
  have hp' : a ^ k * aeval a q = 0 := by
    have : aeval a p = 0 := by simpa [aeval_def] using hp
    rw [hq] at this
    simpa using this
  have h0 : q.coeff 0 ≠ 0 := fun h => hnd (by
    rw [map_zero, sub_zero]; exact X_dvd_iff.2 h)
  have hmem : aeval a q ∈ C := by
    have h := (aeval (⟨a, ha⟩ : C) q).2
    have e := aeval_algHom_apply C.val (⟨a, ha⟩ : C) q
    simp only [Subalgebra.coe_val] at e
    rw [e]; exact h
  have hz : a * aeval a q = 0 := by
    refine hC _ (C.mul_mem ha hmem) (k + 1) ?_
    rw [mul_pow]
    calc a ^ (k + 1) * aeval a q ^ (k + 1) = (a ^ k * aeval a q) * (a * aeval a q ^ k) := by ring
      _ = 0 := by rw [hp', zero_mul]
  have hq0 : aeval a q = aeval a q.divX * a + algebraMap O B (q.coeff 0) := by
    conv_lhs => rw [← divX_mul_X_add q]
    simp
  refine ⟨q.coeff 0, -aeval a q.divX, h0, ?_⟩
  rw [hq0] at hz
  linear_combination hz

theorem semi {O B : Type} [CommRing O] [IsDomain O] [CommRing B] [Algebra O B] [Algebra.IsIntegral O B]
    [NoZeroSMulDivisors O B] (C : Subalgebra O B) (hC : ∀ a ∈ C, ∀ n : ℕ, a ^ n = 0 → a = 0) {a s : B} (ha : a ∈ C)
    {n : ℕ} (h : a ^ n * s = 0) : a * s = 0 := by
  obtain ⟨q, b, hq0, hq⟩ := semi_aux C hC ha
  have key : ∀ m : ℕ, algebraMap O B q ^ m * a = a ^ (m + 1) * b ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => linear_combination (algebraMap O B q) ^ m * hq + a * b * ih
  have : (q ^ n) • (a * s) = 0 := by
    rw [Algebra.smul_def, map_pow]
    linear_combination s * key n + a * b ^ n * h
  exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero n hq0)

theorem idem_of_eval {k R : Type} [Field k] [CommRing R] (φ : k →+* R) (β : R) (P : k[X]) (hP : P ≠ 0)
    (h : eval₂ φ β P = 0) : ∃ n > 0, ∃ h' : R, β ^ n = β ^ (n + 1) * h' := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  set m := rootMultiplicity 0 P
  have h0 : q.coeff 0 ≠ 0 := fun h => hnd (by
    rw [map_zero, sub_zero]; exact X_dvd_iff.2 h)
  have h1 : β ^ m * (eval₂ φ β q.divX * β + φ (q.coeff 0)) = 0 := by
    have e : eval₂ φ β q = eval₂ φ β q.divX * β + φ (q.coeff 0) := by
      conv_lhs => rw [← divX_mul_X_add q]
      simp [eval₂_add, eval₂_mul]
    rw [hq] at h
    rw [← e]
    simpa [eval₂_mul, eval₂_pow] using h
  have hv : φ (q.coeff 0) * φ (q.coeff 0)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  refine ⟨m + 1, Nat.succ_pos m, -(eval₂ φ β q.divX * φ (q.coeff 0)⁻¹), ?_⟩
  linear_combination β * φ (q.coeff 0)⁻¹ * h1 - β ^ (m + 1) * hv

theorem idem_quot {R : Type} [CommRing R] {β h : R} {n : ℕ} (e : β ^ n = β ^ (n + 1) * h) :
    ∃ f u : R, f * f = f ∧ f = β ^ n * u ∧ β ^ n * (1 - f) = 0 := by
  have key : ∀ j : ℕ, β ^ n = β ^ (n + j) * h ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => linear_combination ih + β ^ j * h ^ j * e
  have hk := key n
  exact ⟨β ^ n * h ^ n, h ^ n, by linear_combination (-h ^ n) * hk, rfl, by linear_combination hk⟩

theorem lift_idem {B : Type} [CommRing B] (J : Ideal B) [IsAdicComplete J B] (e : B) (he : e * e - e ∈ J) :
    ∃ f, f * f = f ∧ f - e ∈ J := by
  have hm : (X ^ (1 + 1) - X : B[X]).Monic := monic_X_pow_sub ((degree_X_le (R := B)).trans_lt (by norm_num))
  have hu : IsUnit (Ideal.Quotient.mk J ((derivative (X ^ (1 + 1) - X : B[X])).eval e)) := by
    have d : (derivative (X ^ (1 + 1) - X : B[X])).eval e = 2 * e - 1 := by
      simp
      ring
    rw [d]
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk J (2 * e - 1)) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    have : (2 * e - 1) * (2 * e - 1) - 1 = 4 * (e * e - e) := by ring
    rw [this]
    exact J.mul_mem_left _ he
  obtain ⟨f, h1, h2⟩ := HenselianRing.is_henselian (I := J) _ hm e (by
    have : (X ^ (1 + 1) - X : B[X]).eval e = e * e - e := by simp [pow_two]
    rwa [this]) hu
  refine ⟨f, ?_, h2⟩
  have : (X ^ (1 + 1) - X : B[X]).eval f = f * f - f := by simp [pow_two]
  rw [IsRoot.def, this] at h1
  exact sub_eq_zero.1 h1

variable {O B : Type} [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B] [Algebra.IsIntegral O B]

theorem sep_idem [IsAdicComplete ((maximalIdeal O).map (algebraMap O B)) B] (b : B) :
    ∃ f, f * f = f ∧ ∃ n > 0, ∃ u, f - b ^ n * u ∈ (maximalIdeal O).map (algebraMap O B) ∧
      b ^ n * (1 - f) ∈ (maximalIdeal O).map (algebraMap O B) := by
  set J := (maximalIdeal O).map (algebraMap O B)
  let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
  have hle : maximalIdeal O ≤ J.comap (algebraMap O B) := Ideal.le_comap_map
  let φ : (O ⧸ maximalIdeal O) →+* B ⧸ J := Ideal.quotientMap J (algebraMap O B) hle
  obtain ⟨p, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := O) b
  have hφ : φ.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk J).comp (algebraMap O B) :=
    Ideal.quotientMap_comp_mk hle
  have hev : eval₂ φ (Ideal.Quotient.mk J b) (p.map (Ideal.Quotient.mk _)) = 0 := by
    rw [eval₂_map, hφ, ← hom_eval₂, hp, map_zero]
  obtain ⟨n, hn, h', e⟩ := idem_of_eval φ _ _ (hm.map _).ne_zero hev
  obtain ⟨f₀, u₀, hf, hfu, hf1⟩ := idem_quot e
  obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective f₀
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u₀
  obtain ⟨f, h1, h2⟩ := lift_idem J f₁ (by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hf, sub_self])
  have hff : Ideal.Quotient.mk J f = Ideal.Quotient.mk J f₁ := Ideal.Quotient.eq.2 h2
  refine ⟨f, h1, n, hn, u, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hff, hfu, map_mul, map_pow, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, hff, map_pow, map_one, hf1]

theorem loc [IsNoetherianRing B] [IsAdicComplete ((maximalIdeal O).map (algebraMap O B)) B] {K : Type} [Field K]
    (r : B →+* K) (hr : ∀ x ∈ (maximalIdeal O).map (algebraMap O B), r x = 0) :
    ∃ e : B, e * e = e ∧ r e = 1 ∧ ∀ g : B →+* K, (∀ x ∈ (maximalIdeal O).map (algebraMap O B), g x = 0) → g e ≠ 0 →
      ∀ b, r b = 0 → g b = 0 := by
  obtain ⟨I, ⟨e, he, hre, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian B B)
    {I : Ideal B | ∃ e, e * e = e ∧ r e = 1 ∧ I = Ideal.span {1 - e}} ⟨_, 1, by simp, by simp, rfl⟩
  refine ⟨e, he, hre, fun g hg hge b hb => ?_⟩
  by_contra hgb
  obtain ⟨f, hf, n, hn, u, h1, h2⟩ := sep_idem (O := O) b
  have rf : r f = 0 := by
    have := hr _ h1
    rw [map_sub, map_mul, map_pow, hb, zero_pow hn.ne', zero_mul, sub_zero] at this
    exact this
  have gf : g f = 1 := by
    have := hg _ h2
    rw [map_mul, map_pow, map_sub, map_one] at this
    have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero n hgb)
    exact (sub_eq_zero.1 this).symm
  have ge : g e = 1 := by
    have : g e * g e = g e := by rw [← map_mul, he]
    exact mul_left_cancel₀ hge (by rw [this, mul_one])
  have he' : (e * (1 - f)) * (e * (1 - f)) = e * (1 - f) := by
    linear_combination (1 - f) * (1 - f) * he + e * hf
  have hre' : r (e * (1 - f)) = 1 := by simp [hre, rf]
  have hle : Ideal.span {1 - e} ≤ Ideal.span {1 - e * (1 - f)} := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨1 - e, by linear_combination (1 - f) * he⟩
  have hnl := hmax _ ⟨_, he', hre', rfl⟩
  have hge : Ideal.span {1 - e * (1 - f)} ≤ Ideal.span {1 - e} := by
    by_contra h
    exact hnl (lt_of_le_not_ge hle h)
  have hm : 1 - e * (1 - f) ∈ Ideal.span {1 - e} := hge (Ideal.mem_span_singleton_self _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
  have := congrArg g hc
  simp [ge, gf] at this

theorem ext_dom {R S K : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    [Field K] [IsAlgClosed K] (hinj : Function.Injective (algebraMap R S)) (φ : R →+* K) (hφ : Function.Injective φ) :
    ∃ ψ : S →+* K, ψ.comp (algebraMap R S) = φ := by
  algebraize [φ]
  have : Module.IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.2 hφ
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : Algebra.IsAlgebraic R S := inferInstance
  let χ : S →ₐ[R] K := IsAlgClosed.lift
  exact ⟨χ.toRingHom, RingHom.ext fun a => χ.commutes a⟩

theorem exists_ringHom_extend_of_liesOver {A B K : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] [Field K] [IsAlgClosed K]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p] (φ : A →+* K) (hp : ∀ a, φ a = 0 ↔ a ∈ p) :
    ∃ ψ : B →+* K, ψ.comp (algebraMap A B) = φ := by
  have hinj1 : Function.Injective (Ideal.Quotient.lift p φ fun a ha => (hp a).2 ha) :=
    (injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hp a).1 hx)
  have hinj2 : Function.Injective (algebraMap (A ⧸ p) (B ⧸ q)) :=
    (injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have h : algebraMap A B a ∈ q := Ideal.Quotient.eq_zero_iff_mem.1 hx
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.mem_of_liesOver q p a).2 h)
  obtain ⟨χ, hχ⟩ := ext_dom hinj2 _ hinj1
  refine ⟨χ.comp (Ideal.Quotient.mk q), RingHom.ext fun a => ?_⟩
  exact congrArg (fun f : (A ⧸ p) →+* K => f (Ideal.Quotient.mk p a)) hχ

theorem ext_gen {A B K : Type} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] [Field K] [IsAlgClosed K]
    (hinj : Function.Injective (algebraMap A B)) (φ : A →+* K) : ∃ ψ : B →+* K, ψ.comp (algebraMap A B) = φ := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, -, hq, hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal B) (fun a ha => by
    have h0 : a = 0 := hinj (by simpa using ha)
    rw [h0]; exact Ideal.zero_mem _)
  have : q.LiesOver (RingHom.ker φ) := ⟨hc.symm⟩
  exact exists_ringHom_extend_of_liesOver (RingHom.ker φ) q φ fun a => RingHom.mem_ker.symm

end LocallySymmetricDeRham.ReducedSubalgebraAnnihilator
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.PointsSeparateAlgebra
variable {l : ℕ} [Fact l.Prime] (E : Cf l)

def Cpt (A : Type) [CommRing A] [Algebra (OE E) A] (φ : A →+* Ol l) : Prop :=
  ∀ o : OE E, (φ (algebraMap _ A o) : Ql l) = o

theorem mem_integers_of_isIntegral (x : Ql l) (h : IsIntegral (OE E) x) : x ∈ Ol l := by
  let ι : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right
  obtain ⟨p, hm, hp⟩ := h
  have : IsIntegral (Ol l) x := ⟨p.map ι, hm.map _, by
    rw [eval₂_map]; exact hp⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  rw [← hy]; exact y.2

variable {E}

theorem exists_ringHom_to_integers_of_isIntegral {D : Type} [CommRing D] [Algebra (OE E) D] [Algebra.IsIntegral (OE E) D] (ψ : D →+* Ql l)
    (h : ∀ o : OE E, ψ (algebraMap _ D o) = o) : ∃ φ : D →+* Ol l, Cpt E D φ ∧ ∀ d, (φ d : Ql l) = ψ d := by
  have e : ψ.comp (algebraMap (OE E) D) = algebraMap (OE E) (Ql l) := RingHom.ext h
  have mem : ∀ d, ψ d ∈ Ol l := fun d => by
    obtain ⟨p, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := OE E) d
    refine mem_integers_of_isIntegral E _ ⟨p, hm, ?_⟩
    rw [← e, ← hom_eval₂, hp, map_zero]
  exact ⟨ψ.codRestrict (Ol l) mem, fun o => h o, fun d => rfl⟩

theorem pt_prime {A : Type} [CommRing A] [Algebra (OE E) A] [Algebra.IsIntegral (OE E) A] (p : Ideal A) [p.IsPrime]
    (hp : ∀ o : OE E, o ≠ 0 → algebraMap _ A o ∉ p) : ∃ φ : A →+* Ol l, Cpt E A φ ∧ ∀ a, a ∉ p → φ a ≠ 0 := by
  have hint : Algebra.IsIntegral (OE E) (A ⧸ p) :=
    Algebra.IsIntegral.of_surjective (Ideal.Quotient.mkₐ (OE E) p) (Ideal.Quotient.mkₐ_surjective _ _)
  have hinj : Function.Injective (algebraMap (OE E) (A ⧸ p)) := (injective_iff_map_eq_zero _).2 fun o ho => by
    by_contra h
    exact hp o h (Ideal.Quotient.eq_zero_iff_mem.1 ho)
  have : Module.IsTorsionFree (OE E) (A ⧸ p) := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : Module.IsTorsionFree (OE E) (Ql l) := Module.isTorsionFree_iff_algebraMap_injective.2 Subtype.val_injective
  let χ : (A ⧸ p) →ₐ[OE E] Ql l := IsAlgClosed.lift
  obtain ⟨φ, h1, h2⟩ := exists_ringHom_to_integers_of_isIntegral (E := E) (D := A) (χ.toRingHom.comp (Ideal.Quotient.mk p)) fun o => χ.commutes o
  refine ⟨φ, h1, fun a ha h0 => ?_⟩
  have ha' : Ideal.Quotient.mk p a ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨o, ho, d, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := OE E) (Ideal.Quotient.mk p a)).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha')
  have h3 : χ (Ideal.Quotient.mk p a) = 0 := by
    have := h2 a
    rw [h0] at this
    exact this.symm
  have h4 := congrArg χ hd
  rw [map_mul, h3, zero_mul, χ.commutes] at h4
  exact ho (Subtype.ext h4)

theorem pt_ext {B : Type} [CommRing B] [Algebra (OE E) B] [Algebra.IsIntegral (OE E) B] (A : Subalgebra (OE E) B)
    (φ : A →+* Ol l) (hφ : Cpt E A φ) : ∃ ψ : B →+* Ol l, Cpt E B ψ ∧ ∀ a : A, ψ a = φ a := by
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.tower_top (OE E)
  obtain ⟨χ, hχ⟩ := LocallySymmetricDeRham.ReducedSubalgebraAnnihilator.ext_gen (A := A) (B := B) Subtype.val_injective ((Ol l).subtype.comp φ)
  have hA : ∀ a : A, χ (a : B) = φ a := fun a => congrArg (fun f : A →+* Ql l => f a) hχ
  obtain ⟨ψ, h1, h2⟩ := exists_ringHom_to_integers_of_isIntegral (E := E) (D := B) χ fun o => by
    have := hA (algebraMap _ A o)
    rw [hφ] at this
    exact this
  exact ⟨ψ, h1, fun a => Subtype.ext ((h2 a).trans (hA a))⟩

theorem pts_finite {A : Type} [CommRing A] [Algebra (OE E) A] [Module.Finite (OE E) A] :
    Finite {φ : A →+* Ol l // Cpt E A φ} := by
  classical
  have hint : Algebra.IsIntegral (OE E) A := inferInstance
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule (OE E) A).FG)
  choose P hm hP using fun a : A => Algebra.IsIntegral.isIntegral (R := OE E) a
  have mem : ∀ (φ : {φ : A →+* Ol l // Cpt E A φ}) (a : A),
      (φ.1 a : Ql l) ∈ ((P a).map (algebraMap (OE E) (Ql l))).roots.toFinset := fun φ a => by
    rw [Multiset.mem_toFinset, mem_roots ((hm a).map _).ne_zero, IsRoot.def, eval_map]
    have e : ((Ol l).subtype.comp φ.1).comp (algebraMap (OE E) A) = algebraMap (OE E) (Ql l) := RingHom.ext φ.2
    rw [← e]
    have := hom_eval₂ (P a) (algebraMap (OE E) A) ((Ol l).subtype.comp φ.1) a
    rw [hP a, map_zero] at this
    exact this.symm
  refine Finite.of_injective (β := ∀ a : s, ((P a).map (algebraMap (OE E) (Ql l))).roots.toFinset)
    (fun φ a => ⟨_, mem φ a⟩) fun φ φ' h => Subtype.ext (RingHom.ext fun a => ?_)
  have hs' : a ∈ Submodule.span (OE E) (s : Set A) := hs ▸ Submodule.mem_top
  induction hs' using Submodule.span_induction with
  | mem x hx =>
    have := congrArg Subtype.val (congrFun h ⟨x, hx⟩)
    exact Subtype.ext this
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul o x _ hx =>
    rw [Algebra.smul_def, map_mul, map_mul, hx]
    exact congrArg (· * _) (Subtype.ext ((φ.2 o).trans (φ'.2 o).symm))

theorem sep_pt {A : Type} [CommRing A] [Algebra (OE E) A] [Algebra.IsIntegral (OE E) A] [NoZeroSMulDivisors (OE E) A]
    (hred : ∀ (a : A) (n : ℕ), a ^ n = 0 → a = 0) {a : A} (ha : a ≠ 0) : ∃ φ : A →+* Ol l, Cpt E A φ ∧ φ a ≠ 0 := by
  let S : Submonoid A :=
    { carrier := {x | ∃ o : OE E, o ≠ 0 ∧ ∃ n : ℕ, x = algebraMap _ A o * a ^ n}
      one_mem' := ⟨1, one_ne_zero, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨o, ho, n, rfl⟩ ⟨o', ho', n', rfl⟩
        exact ⟨o * o', mul_ne_zero ho ho', n + n', by rw [map_mul, pow_add]; ring⟩ }
  have h0 : (0 : A) ∉ S := by
    rintro ⟨o, ho, n, h⟩
    have : o • a ^ n = 0 := by rw [Algebra.smul_def]; exact h.symm
    exact ha (hred a n ((smul_eq_zero.1 this).resolve_left ho))
  obtain ⟨p, hp, -, hd⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal A) S (Set.disjoint_left.2 fun x hx => by
    have : x = 0 := hx
    exact this ▸ h0)
  obtain ⟨φ, h1, h2⟩ := pt_prime (E := E) p fun o ho h => Set.disjoint_left.1 hd h ⟨o, ho, 0, by simp⟩
  exact ⟨φ, h1, h2 a fun h => Set.disjoint_left.1 hd h ⟨1, one_ne_zero, 1, by simp⟩⟩

end LocallySymmetricDeRham.PointsSeparateAlgebra
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
variable {l : ℕ} [Fact l.Prime]
def systemSequenceOfVariables {I A : Type} [CommRing A] (y : ℕ → I) (r : MvPolynomial I A →+* kl l) (i : ℕ) : kl l :=
  if 1 ≤ i ∧ i ≤ 4 then r (X (y i)) else 1
def GenAt {F : Fld} [NumberField F] {I A : Type} [CommRing A] (V : Finset (Pl F)) (y : Pl F → ℕ → I)
    (r : MvPolynomial I A →+* kl l) : Prop :=
  ∀ B : Finset ℕ, ∃ p : ℕ, p.Prime ∧ p ∉ B ∧ (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal F) ∧
    ∀ w ∈ UnitaryTraceFormula.ovP F p, w ∉ V ∧ ∃ α : Fin 4 → kl l, LocalGlobalTorsion.IsGenericQuadruple (p : kl l) α ∧
      (UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) (systemSequenceOfVariables (y w) r)) = ∏ j, (Polynomial.X - Polynomial.C (α j))
def OpenOff {F : Fld} [NumberField F] [IsCMField F] {A : Type} [CommRing A] (L : Level A (UUa F)) (V : Finset (Pl F)) :
    Prop := L.K ≤ unitaryProductLevel₃ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧ ∃ J'', IsLev J'' ∧ (∀ w ∉ V, J'' w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧
  ∀ k ∈ unitaryProductLevel₃ J'', ∃ h : k ∈ L.K, L.χ ⟨k, h⟩ = 1
def SphVar {F : Fld} [NumberField F] [IsCMField F] {A I : Type} [CommRing A] {L : Level A (UUa F)}
    (a : L.Act (MvPolynomial I A)) (V : Finset (Pl F)) (j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F) (ϖ : ∀ w : Pl F, (Fv w)ˣ)
    (y : Pl F → ℕ → I) : Prop :=
  ∀ w ∉ V, cP (E := F) w ≠ w → IsUnitaryLocalEmbedding w (j w) ∧ TameTaylorWilesSystems.Unif (ϖ w) ∧ ∀ i, 1 ≤ i → i ≤ 4 →
    a.op (X (y w i)) - L.hk (j w) (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 4 i)) ∈ L.ideal
def FinLocA (E : Cf l) (A : Type) [CommRing A] [Algebra (OE E) A] : Prop :=
  IsLocalRing A ∧ Module.Finite (OE E) A ∧ Module.Free (OE E) A
def DiesFiniteLengthLevel : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (A I : Type)
  [CommRing A] [Algebra (OE E) A] (L : Level A (UUa F)) (a : L.Act (MvPolynomial I A)) (V : Finset (Pl F)) j ϖ y
  (r : MvPolynomial I A →+* kl l) (Nm : Type) [AddCommGroup Nm] [Module A Nm],
  ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → UnitaryLift.Unr F → PolarisedDeformation.Lrg C₀ l F → FiniteDimensional ℚ_[l] E → FinLocA E A → OpenOff L V →
  SphVar a V j ϖ y →
  GenAt V y r → (∀ o : OE E, r (C (algebraMap _ A o)) = rs E o) → IsArtinian A Nm → IsNoetherian A Nm →
  ∀ n < 4 * Fintype.card (AutomorphicRepresentationsGL.CP F), LocalisationVanishes (RingHom.ker r) (coh a Nm (unitaryRationalToAdelic F) n)
def UnitaryCohomologyData.swp {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ} (R : UnitaryCohomologyData F E q N m) (x : R.D.I) : R.D.I :=
  if h : (cP (E := F) x.1.1, x.1.2) ∈ R.D.I ∧ x.1.1 ∉ R.B then ⟨_, h.1⟩ else x
def FlatCoefficientCohomologyFiniteness : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ)
  (R : UnitaryCohomologyData F E q N m) (Λ : Type) [CommRing Λ] [Algebra (Aco E q N m) Λ], ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → UnitaryLift.Unr F →
  PolarisedDeformation.Lrg C₀ l F →
  FiniteDimensional ℚ_[l] E → R.Ok → Finite Λ → Function.Surjective (algebraMap (Aco E q N m) Λ) →
  let N₁ := RingHom.ker (algebraMap (Aco E q N m) Λ)
  let H := coh R.Y.a N₁ (unitaryRationalToAdelic F) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))
  Module.Finite (OE E) (RestrictScalars (OE E) R.T H) ∧
  (∃ t ∉ RingHom.ker R.res, ∀ x : H, (∃ o : OE E, o ≠ 0 ∧ algebraMap (OE E) R.T o • x = 0) → t • x = 0) ∧
  ∀ c : ℕ, ∃ t ∉ RingHom.ker R.res, ∀ x : coh R.Y.a N₁ ((unitaryRationalToAdelic F).comp (siegel F).subtype) (4 * Fintype.card (AutomorphicRepresentationsGL.CP F)),
    ((l : R.T) ^ c) • x = 0 → t • x ∈ LinearMap.range (resSiegel R.Y.a N₁ (4 * Fintype.card (AutomorphicRepresentationsGL.CP F))).hom
def Level.mapCharacterComplex {A 𝒢 : Type} [CommRing A] [Group 𝒢] (L : Level A 𝒢) (σ : A →+* ℂ) : Level ℂ 𝒢 :=
  ⟨L.K, (Units.map σ.toMonoidHom).comp L.χ⟩
def UnitaryCohomologyBaseChange : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (A I : Type)
  [CommRing A] [Algebra (OE E) A] (L : Level A (UUa F)) (a : L.Act (MvPolynomial I A)) (V : Finset (Pl F))
  (𝔫 : Ideal A) (n : ℕ) (aσ : ∀ σ : A →+* ℂ, (L.mapCharacterComplex σ).Act (MvPolynomial I ℂ)), FiniteDimensional ℚ_[l] E →
  UnitaryLift.Unr F → FinLocA E A → IsReduced A → OpenOff L V → IsTorsionFreeLevel (unitaryRationalToAdelic F) L.K → L.χ.ker.FiniteIndex → Finite (A ⧸ 𝔫) →
  (∀ σ t, (aσ σ).op (MvPolynomial.map σ t) - MonoidAlgebra.mapRingHom _ σ (a.op t) ∈ (L.mapCharacterComplex σ).ideal) →
  Module.Finite (OE E) (RestrictScalars (OE E) (MvPolynomial I A) (coh a 𝔫 (unitaryRationalToAdelic F) n)) ∧
  ∃ Φ : ∀ σ : A →+* ℂ, coh a 𝔫 (unitaryRationalToAdelic F) n →+ coh (aσ σ) ℂ (unitaryRationalToAdelic F) n,
    (∀ σ (t : MvPolynomial I A) x, Φ σ (t • x) = MvPolynomial.map σ t • Φ σ x) ∧
    (∀ σ (x : coh (aσ σ) ℂ (unitaryRationalToAdelic F) n), x ∈ Submodule.span (MvPolynomial I ℂ) (Set.range (Φ σ))) ∧
    (∀ x : coh a 𝔫 (unitaryRationalToAdelic F) n, (∀ σ, Φ σ x = 0) → ∃ o : OE E, o ≠ 0 ∧ (algebraMap (OE E) (MvPolynomial I A) o) • x = 0) ∧
    ∀ (τ : OE E →+* ℂ) (r : ℕ) (x : Fin r → coh a 𝔫 (unitaryRationalToAdelic F) n) (c : Fin r → ℂ),
      (∀ σ : A →+* ℂ, σ.comp (algebraMap (OE E) A) = τ → ∑ i, (MvPolynomial.C (c i) : MvPolynomial I ℂ) • Φ σ (x i) = 0) →
      ∀ lam : RestrictScalars (OE E) (MvPolynomial I A) (coh a 𝔫 (unitaryRationalToAdelic F) n) →ₗ[OE E] OE E,
        ∑ i, c i * τ (lam (x i)) = 0
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def SatakeHeckePolynomialGL4 : Prop := ∀ (F : Fld) [NumberField F] (Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4)) (w : Pl F) (ϖ : (Fv w)ˣ) (y : (Pi.loc w).Y)
  (t : ℕ → ℂ), TameTaylorWilesSystems.Unif ϖ → (Pi.loc w).Sph → y ≠ 0 → y ∈ TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.Kx w 4) 1 → t 0 = 1 →
  (∀ i, 1 ≤ i → i ≤ 4 → TameTaylorWilesSystems.hkR (Pi.loc w).π (TameTaylorWilesSystems.Kx w 4) (TameTaylorWilesSystems.Kx w 4) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 4 i)) y = t i • y) →
  UnitaryTraceFormula.NormalizedHeckePolynomial 4 w (AutomorphicTensorProduct.sat (Pi.loc w)) = UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) t
def PointSeparatedAlgebra : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (T : CompleteNoetherianLocalAlgebra E) (A X J : Type) [CommRing A] [Algebra (OE E) A]
  (x : X → T.R) (c : X → A) (θ : J → A →+* Ol l) (M : Type) [AddCommGroup M] [Module A M] (ρ : T.R →+* AddMonoid.End M),
  FiniteDimensional ℚ_[l] E → Module.Finite (OE E) A → NoZeroSMulDivisors (OE E) A → Finite J →
  (∀ j (o : OE E), (θ j (algebraMap _ A o) : Ql l) = o) → (∀ a : A, (∀ j, θ j a = 0) → a = 0) →
  (∀ φ : A →+* Ol l, (∀ o : OE E, (φ (algebraMap _ A o) : Ql l) = o) → ∃ j, φ = θ j) →
  Function.Injective ρ → (∀ (o : OE E) (y : M), ρ (algebraMap _ _ o) y = algebraMap (OE E) A o • y) →
  (∀ i y, ρ (x i) y = c i • y) → LocalGlobalTorsion.SatisfiesPointRelations T x fun j i => θ j (c i)
def UniversalCoefficientsDvr : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ)
  (τ : OE E →+* ℂ), FiniteDimensional ℚ_[l] E → Function.Injective τ →
  (letI : MulAction Γ (𝒢 ⧸ K) := MulAction.compHom _ ι
   ∀ r ≤ n + 1, Module.Finite (OE E) (groupHomology (Rep.ofMulAction (OE E) Γ (𝒢 ⧸ K)) r)) →
  Module.Finite (OE E) (coh (Level.triv (OE E) K).scalarHeckeAction (OE E) ι n) ∧
  ∃ Φ : coh (Level.triv (OE E) K).scalarHeckeAction (OE E) ι n →+ coh (Level.triv ℂ K).scalarHeckeAction ℂ ι n,
    (∀ (o : OE E) x, Φ (o • x) = τ o • Φ x) ∧
    (∀ x : coh (Level.triv ℂ K).scalarHeckeAction ℂ ι n, x ∈ Submodule.span ℂ (Set.range Φ)) ∧
    (∀ x, Φ x = 0 → ∃ o : OE E, o ≠ 0 ∧ o • x = 0) ∧
    (∀ (r : ℕ) (x : Fin r → coh (Level.triv (OE E) K).scalarHeckeAction (OE E) ι n) (c : Fin r → ℂ), ∑ i, c i • Φ (x i) = 0 →
      ∀ lam : coh (Level.triv (OE E) K).scalarHeckeAction (OE E) ι n →ₗ[OE E] OE E, ∑ i, c i * τ (lam (x i)) = 0) ∧
    ∀ z : groupCohomology.cocycles (coef (Level.triv (OE E) K).scalarHeckeAction (OE E) ι) n,
      ∃ z' : groupCohomology.cocycles (coef (Level.triv ℂ K).scalarHeckeAction ℂ ι) n, Φ (groupCohomology.π _ _ z) = groupCohomology.π _ _ z' ∧
        ∀ γ g, Fn.val (a := (Level.triv ℂ K).scalarHeckeAction) (N := ℂ)
            ((groupCohomology.iCocycles _ _ z' : (Fin n → Γ) → Fn (Level.triv ℂ K).scalarHeckeAction ℂ) γ) g =
          τ (Fn.val (a := (Level.triv (OE E) K).scalarHeckeAction) (N := OE E)
            ((groupCohomology.iCocycles _ _ z : (Fin n → Γ) → Fn (Level.triv (OE E) K).scalarHeckeAction (OE E)) γ) g)
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def SubQTor : Prop := ∀ (O T H HP M : Type) [CommRing O] [CommRing T] [Algebra O T] [AddCommGroup H] [Module T H]
  [AddCommGroup HP] [Module T HP] [AddCommGroup M] [Module T M] (res : H →ₗ[T] HP) (𝔪 : Ideal T) (ϖ : O),
  𝔪.IsPrime → Finite M → (∀ t ∈ 𝔪, ∃ k : ℕ, ∀ y : M, t ^ k • y = 0) → Finite (T ⧸ 𝔪) →
  (∃ (P : Submodule T HP) (f : P →ₗ[T] M) (c : ℕ), Function.Surjective f ∧ ∀ x ∈ P, (algebraMap O T ϖ) ^ c • x = 0) →
  (∀ c : ℕ, ∃ t ∉ 𝔪, ∀ x : HP, (algebraMap O T ϖ ^ c) • x = 0 → t • x ∈ LinearMap.range res) →
  (∃ t ∉ 𝔪, ∀ x : H, (∃ o : O, o ≠ 0 ∧ algebraMap O T o • x = 0) → t • x = 0) →
  ∃ (P : Submodule T H) (f : P →ₗ[T] M), Function.Surjective f ∧
    ∀ x (hx : x ∈ P), (∃ o : O, o ≠ 0 ∧ algebraMap O T o • x = 0) → f ⟨x, hx⟩ = 0
variable {l : ℕ} [Fact l.Prime]
def UnitaryCohomologyData.IsComplexSystem {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ} (R : UnitaryCohomologyData F E q N m) (σ : Aco E q N m →+* ℂ)
    (aσ : (R.Y.L.mapCharacterComplex σ).Act (MvPolynomial R.D.I ℂ)) : Prop :=
  ∀ t, aσ.op (MvPolynomial.map σ t) - MonoidAlgebra.mapRingHom _ σ (R.Y.a.op t) ∈ (R.Y.L.mapCharacterComplex σ).ideal
def NoLowU : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (q N m : ℕ) (R : UnitaryCohomologyData F E q N m) (σ : Aco E q N m →+* ℂ) (aσ : (R.Y.L.mapCharacterComplex σ).Act (MvPolynomial R.D.I ℂ))
  (θ : MvPolynomial R.D.I ℂ →ₐ[ℂ] ℂ) (θ₀ : R.T →+* Ol l), ModularityOverCMFields.IsAdmissibleCMField F → UnitaryTraceFormula.IsLargeCMField F 5 → UnitaryLift.Unr F → PolarisedDeformation.Lrg C₀ l F →
  FiniteDimensional ℚ_[l] E → R.Ok → R.IsComplexSystem σ aσ → (∀ t, residue _ (θ₀ t) = R.res t) →
  (∀ t, θ (MvPolynomial.map σ t) = ι (θ₀ t)) → LocallySymmetricDeRham.NoLow aσ (R.D.Y ∪ R.D.Z) θ
def ChrForm : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (q N m : ℕ) (R : UnitaryCohomologyData F E q N m) (σ : Aco E q N m →+* ℂ) (aσ : (R.Y.L.mapCharacterComplex σ).Act (MvPolynomial R.D.I ℂ))
  (θ : MvPolynomial R.D.I ℂ →ₐ[ℂ] ℂ) (θ₀ : R.T →+* Ol l) (Pi : AutomorphicRepresentationsGL.Cusp F (Fin 4)), SatakeHeckePolynomialGL4 → R.Ok → R.IsComplexSystem σ aσ →
  (∀ t, residue _ (θ₀ t) = R.res t) → (∀ t, θ (MvPolynomial.map σ t) = ι (θ₀ t)) →
  (∀ o : OE E, (θ₀ (R.cS (algebraMap _ _ o)) : Ql l) = o) →
  UnitaryTraceFormula.Coh 0 Pi → UnitaryTraceFormula.SphIn Pi → (∀ w j, cP (E := F) w ≠ w → IsUnitaryLocalEmbedding w j →
    ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z (h : j z ∈ (R.Y.L.mapCharacterComplex σ).K), (Pi.loc w).π z y = ((R.Y.L.mapCharacterComplex σ).χ ⟨j z, h⟩ : ℂ) • y) ∧
      ∀ t z, aσ.op t - MonoidAlgebra.mapDomain j z ∈ (R.Y.L.mapCharacterComplex σ).ideal → (Pi.loc w).π.asAlgebraHom z y = θ t • y) →
  R.Form ι θ₀ Pi
def CoefficientRingFiniteFreeLocal : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (q N m : ℕ), FiniteDimensional ℚ_[l] E → 0 < m →
  FinLocA E (Aco E q N m) ∧ IsReduced (Aco E q N m)
def RunFinIdx : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (E : Cf l) (q N m : ℕ)
  (R : UnitaryCohomologyData F E q N m), R.Ok → R.Y.L.χ.ker.FiniteIndex
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
variable {l : ℕ} [Fact l.Prime]
def CoefRed : Prop := ∀ (A 𝒢 Γ I : Type) [CommRing A] [IsLocalRing A] [Group 𝒢] [Group Γ] (L : Level A 𝒢)
  (a : L.Act (MvPolynomial I A)) (ι : Γ →* 𝒢), (∀ k, (L.χ k : A) - 1 ∈ maximalIdeal A) →
  ∃ ak : (Level.triv (ResidueField A) L.K).Act (MvPolynomial I (ResidueField A)),
    (∀ i, ak.op (X i) = MonoidAlgebra.mapRingHom 𝒢 (residue A) (a.op (X i))) ∧ ∀ j,
    ∃ e : coh a (ResidueField A) ι j ≃+ coh ak (ResidueField A) ι j,
      ∀ (t : MvPolynomial I A) x, e (t • x) = MvPolynomial.map (residue A) t • e x
abbrev Gd (F : Fld) [NumberField F] [IsCMField F] (V : Finset (Pl F)) : Type := {w : Pl F // w ∉ V ∧ cP (E := F) w ≠ w}
def sphOp {F : Fld} [NumberField F] [IsCMField F] (k : Type) [Field k] (V : Finset (Pl F)) (j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F)
    (ϖ : ∀ w : Pl F, (Fv w)ˣ) (x : Gd F V × Fin 4) : MonoidAlgebra k (UUa F) :=
  dbl k (j x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin 4)) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ x.1.1) (TameTaylorWilesSystems.firstS 4 (x.2.val + 1)))
def sphOpC {F : Fld} [NumberField F] [IsCMField F] (k : Type) [Field k] (V : Finset (Pl F)) (j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F)
    (ϖ : ∀ w : Pl F, (Fv w)ˣ) (x : Gd F V × Fin 4) : MonoidAlgebra k (UUa F) :=
  dbl k (j (cP (E := F) x.1.1)) (SymplecticTransfer.IntegralGLSubgroup (cP (E := F) x.1.1) (Fin 4)) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ (cP (E := F) x.1.1)) (TameTaylorWilesSystems.firstS 4 (x.2.val + 1)))
def TranspU : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (k : Type) [Field k] (K : Subgroup (UUa F)) (V : Finset (Pl F))
  (j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F) (ϖ : ∀ w : Pl F, (Fv w)ˣ) (a a' : (Level.triv k K).Act (MvPolynomial (Gd F V × Fin 4) k)),
  K ≤ unitaryProductLevel₃ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) → (∀ w ∉ V, ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4), j w x ∈ K) → (∀ g ∈ K, ∀ w ∉ V, g * (j w (unitaryComponent w g))⁻¹ ∈ K) →
  (∀ w, cP (E := F) w ≠ w → IsUnitaryLocalEmbedding w (j w)) → (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) →
  a.op = polyOp (sphOp k V j ϖ) → a'.op = polyOp (sphOpC k V j ϖ) → Transp a a'
def PlaceCarriesOperator {F : Fld} [NumberField F] [IsCMField F] {I A : Type} [CommRing A] (V : Finset (Pl F)) (ϖ : ∀ w : Pl F, (Fv w)ˣ)
    (y : Pl F → ℕ → I) (r : MvPolynomial I A →+* kl l) : Prop :=
  ∀ (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (Z : Finset (Pl F)), IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) → ∃ w ∉ V ∪ Z,
    cP (E := F) w ≠ w ∧ (∃ a : Fˣ, ((AutomorphicRepresentationsGL.principalIdele₂ F a).2)⁻¹ * (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (ϖ w)).2 ∈ U) ∧ LocalGlobalTorsion.qw w ≡ 1 [MOD l] ∧
    (UnitarySimilitudeShimura.hpoly 4 (LocalGlobalTorsion.qw w) (systemSequenceOfVariables (y w) r)).eval 1 ≠ 0
def KlingenBorelStrataDie : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F] (k : Type) [Field k] [Finite k] [CharP k l]
  (K : Subgroup (UUa F)) (V : Finset (Pl F)) (I : Type) (a : (Level.triv k K).Act (MvPolynomial I k)) j ϖ y
  (r : MvPolynomial I k →+* kl l), OpenOff (Level.triv k K) V → SphVar a V j ϖ y → PlaceCarriesOperator V ϖ y r →
  ∀ R ∈ ({klingen F, borelU F} : Set (Subgroup (UUq F))), ∀ n,
    LocalisationVanishes (RingHom.ker r) (groupCohomology (Rep.res R.subtype (coef a k (unitaryRationalToAdelic F))) n)
def SteinF : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (X : Geom ι K n)
  (Λ T : Type) [Field Λ] [Finite Λ] [CommRing T] [Algebra Λ T] (a a' : (Level.triv Λ K).Act T) (𝔪 : Ideal T) (q r : ℕ),
  TopBd → 𝔪.IsPrime → X.Conn → Transp a a' → q + 1 + r = n → 0 < q → LocalisationVanishes 𝔪 (coh a' Λ ι r) →
  (∀ j, LocalisationVanishes 𝔪 (groupCohomology (funRep X.Lin (coef a Λ ι)) j)) →
  (∀ j, LocalisationVanishes 𝔪 (groupCohomology (funRep X.Flag (coef a Λ ι)) j)) →
  LocalisationVanishes 𝔪 (groupCohomology (X.stein (coef a Λ ι)) (q - 1))
def SteinbergDevissage : Prop := ∀ (A T Γ 𝒢 : Type) [CommRing A] [IsLocalRing A] [CommRing T] [Algebra A T] [Group Γ] [Group 𝒢]
  (ι : Γ →* 𝒢) (L : Level A 𝒢) (a : L.Act T) (a₀ : (Level.triv A L.K).Act T) (n : ℕ) (X : Geom ι L.K n)
  (Nm : Type) [AddCommGroup Nm] [Module A Nm] (𝔪 : Ideal T) (j : ℕ), 𝔪.IsPrime → IsArtinian A Nm → IsNoetherian A Nm →
  (∀ k, (L.χ k : A) - 1 ∈ maximalIdeal A) → (∀ t, a.op t = a₀.op t) → X.Conn →
  (LocalisationVanishes 𝔪 (groupCohomology (X.stein (coef a₀ (ResidueField A) ι)) j) → LocalisationVanishes 𝔪 (groupCohomology (X.stein (coef a Nm ι)) j)) ∧
  (Finite (ResidueField A) → (∀ i, Finite (groupCohomology (X.stein (coef a₀ (ResidueField A) ι)) i)) →
    Finite Nm → Finite (groupCohomology (X.stein (coef a Nm ι)) j)) ∧
  ∀ Y : Type, ∀ _ : MulAction Γ Y, LocalisationVanishes 𝔪 (groupCohomology (funRep Y (coef a₀ (ResidueField A) ι)) j) →
    LocalisationVanishes 𝔪 (groupCohomology (funRep Y (coef a Nm ι)) j)
abbrev QuotientByPowerSMul {A : Type} [CommRing A] (N : Ideal A) (ϖ : A) (c : ℕ) : Type := N ⧸ (Ideal.span {ϖ ^ c} • ⊤ : Submodule A N)
def IntegralDiagramChase : Prop := ∀ (O A T Γ 𝒢 : Type) [CommRing O] [IsNoetherianRing O] [CommRing A] [Algebra O A] [CommRing T] [Algebra A T]
  [Algebra O T] [IsScalarTower O A T]
  [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (L : Level A 𝒢) (a : L.Act T) (n : ℕ) (X : Geom ι L.K n) (ϖ : O) (N : Ideal A)
  (𝔪 : Ideal T) (n₀ : ℕ), 𝔪.IsPrime → algebraMap O T ϖ ∈ 𝔪 → X.Conn → 0 < n₀ → Module.Finite O A →
  (∀ x : A, algebraMap O A ϖ * x = 0 → x = 0) → IsAdicComplete (Ideal.span {ϖ}) O →
  (∀ c j, LocalisationVanishes 𝔪 (groupCohomology (funRep X.Flag (coef a (QuotientByPowerSMul N (algebraMap O A ϖ) c) ι)) j) ∧
    LocalisationVanishes 𝔪 (groupCohomology (funRep X.Lin (coef a (QuotientByPowerSMul N (algebraMap O A ϖ) c) ι)) j)) →
  LocalisationVanishes 𝔪 (groupCohomology (X.stein (coef a (QuotientByPowerSMul N (algebraMap O A ϖ) 1) ι)) (n₀ - 1)) →
  Module.Finite O (RestrictScalars O T (groupCohomology (X.stein (coef a (QuotientByPowerSMul N (algebraMap O A ϖ) 1) ι)) (n₀ - 1))) →
  LocalisationVanishes 𝔪 (coh a (QuotientByPowerSMul N (algebraMap O A ϖ) 1) ι (n₀ - 1)) →
  Module.Finite O (RestrictScalars O T (coh a (QuotientByPowerSMul N (algebraMap O A ϖ) 1) ι n₀)) →
  Module.Finite O (RestrictScalars O T (coh a N ι n₀)) ∧
  (∃ t ∉ 𝔪, ∀ x : coh a N ι n₀, (∃ c : ℕ, (algebraMap O T ϖ ^ c) • x = 0) → t • x = 0) ∧
  ∀ c : ℕ, ∃ t ∉ 𝔪, ∀ x : groupCohomology (funRep X.Pln (coef a N ι)) n₀, (algebraMap O T ϖ ^ c) • x = 0 →
    t • x ∈ LinearMap.range (toStr X.Pln (coef a N ι) n₀)
end ArithmeticGroupCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology

theorem steinDv : SteinbergDevissage := by
  intro A T Γ 𝒢 _ _ _ _ _ _ ι L a a₀ n X Nm _ _ 𝔪 j h𝔪 hA hN hχ hop hX
  obtain ⟨h1, h2, h3⟩ := SteinbergLengthDevissage.steinberg_devissage A T Γ 𝒢 ι L a a₀ n X Nm 𝔪 j h𝔪 hA hN hχ hop hX
  exact ⟨h1, fun _ h _ => h2 h, fun Y _ h => h3 Y h⟩

end ArithmeticGroupCohomology

end
end
section
open CategoryTheory groupCohomology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.HeckePolynomialMap
open ArithmeticGroupCohomology ArithmeticGroupCohomology.SteinbergLengthDevissage
variable {T T' Γ 𝒢 : Type} [CommRing T] [CommRing T'] [Group Γ] [Group 𝒢]

theorem induces_inv (M' : Rep T' Γ) (M : Rep T Γ)
    (b : M'.V →+ M.V) (b' : M.V →+ M'.V) (n : ℕ) (β : groupCohomology M' n →+ groupCohomology M n)
    (β' : groupCohomology M n →+ groupCohomology M' n) (hβ : Induces (MonoidHom.id Γ) M' M b n β)
    (hβ' : Induces (MonoidHom.id Γ) M M' b' n β') (hb : ∀ x, b' (b x) = x) (x : groupCohomology M' n) :
    β' (β x) = x := by
  obtain ⟨z, rfl⟩ := CupProductInjectivity₂.pi_surj M' n x
  obtain ⟨z', h1, e1⟩ := hβ z
  obtain ⟨z'', h2, e2⟩ := hβ' z'
  rw [e1, e2]
  have : z'' = z := PolynomialOperatorMap₂.i_inj M' n (funext fun γ => (h2 γ).trans ((congrArg b' (h1 γ)).trans (hb _)))
  rw [this]

theorem semi_eqv (M : Rep T Γ) (M' : Rep T' Γ) (b : M.V ≃+ M'.V) (hb : ∀ γ x, b (M.ρ γ x) = M'.ρ γ (b x)) (n : ℕ) :
    ∃ β : groupCohomology M n ≃+ groupCohomology M' n, Induces (MonoidHom.id Γ) M M' b.toAddMonoidHom n β.toAddMonoidHom ∧
      ∀ (t : T) (t' : T'), (∀ x, b (t • x) = t' • b x) → ∀ x, β (t • x) = t' • β x := by
  obtain ⟨β, h1, h2, -⟩ := semiMap T' T Γ Γ (MonoidHom.id Γ) M M' b.toAddMonoidHom n hb
  obtain ⟨β', h1', -, -⟩ := semiMap T T' Γ Γ (MonoidHom.id Γ) M' M b.symm.toAddMonoidHom n
    (fun γ x => b.injective (by simpa using (hb γ (b.symm x)).symm))
  refine ⟨{ toFun := β, invFun := β', map_add' := map_add β,
            left_inv := induces_inv _ _ _ _ n β β' h1 h1' (fun x => by simp),
            right_inv := induces_inv _ _ _ _ n β' β h1' h1 (fun x => by simp) }, h1, fun t t' h x => h2 t' t h x⟩

variable {ι : Γ →* 𝒢} {K K₁ : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n)

def steinH {M : Rep T Γ} {M' : Rep T' Γ} (b : M.V →+ M'.V) : (X.stein M).V →+ (X.stein M').V :=
  QuotientAddGroup.lift (LinearMap.range (X.bdry M).hom.toLinearMap).toAddSubgroup
    { toFun := fun f => mkS X M' fun p => b (f p)
      map_zero' := by
        have : (fun p => b ((0 : X.Flag → M.V) p)) = 0 := funext fun p => map_zero b
        show mkS X M' _ = 0
        rw [this]; rfl
      map_add' := fun f g => by
        have : (fun p => b ((f + g) p)) = (fun p => b (f p)) + fun p => b (g p) := funext fun p => map_add b _ _
        show mkS X M' _ = _
        rw [this]; rfl } (by
    rintro _ ⟨g, rfl⟩
    have : (fun p : X.Flag => b (g (.inl p.1.1) - g (.inr p.1.2))) =
        fun p => (fun y => b (g y)) (.inl p.1.1) - (fun y => b (g y)) (.inr p.1.2) := funext fun p => map_sub b _ _
    show mkS X M' _ = 0
    exact (congrArg (mkS X M') this).trans (steinbergMk_boundary X M' fun y => b (g y)))

theorem steinH_mk {M : Rep T Γ} {M' : Rep T' Γ} (b : M.V →+ M'.V) (f : X.Flag → M.V) :
    steinH X b (mkS X M f) = mkS X M' fun p => b (f p) := rfl

theorem stein_coh (M : Rep T Γ) (M' : Rep T' Γ) (b : M.V ≃+ M'.V) (hb : ∀ γ x, b (M.ρ γ x) = M'.ρ γ (b x)) (j : ℕ) :
    ∃ β : groupCohomology (X.stein M) j ≃+ groupCohomology (X.stein M') j,
      ∀ (t : T) (t' : T'), (∀ x, b (t • x) = t' • b x) → ∀ x, β (t • x) = t' • β x := by
  let e : (X.stein M).V ≃+ (X.stein M').V :=
    { steinH X b.toAddMonoidHom with
      invFun := steinH X b.symm.toAddMonoidHom
      left_inv := fun q => by
        obtain ⟨f, rfl⟩ := steinbergMk_surjective X M q
        show mkS X M _ = _
        congr 1; funext p; simp
      right_inv := fun q => by
        obtain ⟨f, rfl⟩ := steinbergMk_surjective X M' q
        show mkS X M' _ = _
        congr 1; funext p; simp }
  have he : ∀ f, e (mkS X M f) = mkS X M' fun p => b (f p) := fun f => rfl
  obtain ⟨β, -, h⟩ := semi_eqv (X.stein M) (X.stein M') e (fun γ q => by
    obtain ⟨f, rfl⟩ := steinbergMk_surjective X M q
    show mkS X M' _ = mkS X M' _
    congr 1; funext p; exact hb _ _) j
  refine ⟨β, fun t t' ht => h t t' fun q => ?_⟩
  obtain ⟨f, rfl⟩ := steinbergMk_surjective X M q
  show mkS X M' _ = mkS X M' _
  congr 1; funext p; exact ht _

section retract
variable {S : Type} [CommRing S] [Algebra S T] {L L' : Level S 𝒢} {a : L.Act T} {a' : L'.Act T}
  [hn : (L'.K.subgroupOf L.K).Normal] [Fintype (LevelDescentCohomology.Delta L L')]

theorem stein_inj (Nm : Type) [AddCommGroup Nm] [Module S Nm] (D : LevelDescentCohomology.Datum a a') (u : Sˣ)
    (hu : (u : S) = (Fintype.card (LevelDescentCohomology.Delta L L') : S)) (j : ℕ) :
    ∃ f : groupCohomology (X.stein (coef a Nm ι)) j →ₗ[T] groupCohomology (X.stein (coef a' Nm ι)) j,
      Function.Injective f := by
  let e : coef a Nm ι ⟶ coef a' Nm ι := Rep.ofHom (ρ := Fn.rho a Nm ι) (σ := Fn.rho a' Nm ι)
    ⟨LevelDescentCohomology.levelInclusion₂ Nm D, fun γ => LinearMap.ext fun x => (LevelDescentCohomology.levelInclusionRepMap Nm ι D).h γ x⟩
  let v : coef a' Nm ι ⟶ coef a Nm ι := Rep.ofHom (ρ := Fn.rho a' Nm ι) (σ := Fn.rho a Nm ι)
    ⟨LevelDescentCohomology.levelAverageToInvariants Nm D u, fun γ => LinearMap.ext fun x => (LevelDescentCohomology.levelAverageRepMap Nm ι D u).h γ x⟩
  have h : e ≫ v = 𝟙 _ :=
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => LevelDescentCohomology.avg_emb Nm D u hu x))
  have h2 : (functor T Γ j).map ((steinF X).map e) ≫ (functor T Γ j).map ((steinF X).map v) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  refine ⟨((functor T Γ j).map ((steinF X).map e)).hom, Function.LeftInverse.injective
    (g := ((functor T Γ j).map ((steinF X).map v)).hom) fun x => ?_⟩
  exact congr($(h2).hom x)
end retract

theorem reps (h : K₁ ≤ K) (hf : (K₁.subgroupOf K).FiniteIndex) : ∃ R : Finset 𝒢, ∀ k ∈ K, ∃ r ∈ R, r⁻¹ * k ∈ K₁ := by
  have : Finite (K ⧸ K₁.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (K ⧸ K₁.subgroupOf K)
  classical
  refine ⟨Finset.univ.image fun x : K ⧸ K₁.subgroupOf K => ((Quotient.out x : K) : 𝒢), fun k hk => ?_⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk (⟨k, hk⟩ : K))), ?_⟩
  have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := K₁.subgroupOf K) (⟨k, hk⟩ : K)))
  exact Subgroup.mem_subgroupOf.1 this

def geoRes (h : K₁ ≤ K) (hf : (K₁.subgroupOf K).FiniteIndex) : Geom ι K₁ n :=
  { X with
    cls := by
      classical
      obtain ⟨s, hs⟩ := X.cls
      obtain ⟨R, hR⟩ := reps h hf
      refine ⟨s * R, fun g => ?_⟩
      obtain ⟨γ, y, hy, hk⟩ := hs g
      obtain ⟨r, hr, hk'⟩ := hR _ hk
      exact ⟨γ, y * r, Finset.mul_mem_mul hy hr, by simpa [mul_assoc] using hk'⟩
    prop := fun C hC g g' => (X.prop C hC g g').subset fun γ hγ => ⟨hγ.1, h hγ.2⟩
    free := fun γ x g hx hg => X.free γ x g hx (h hg)
    invK := fun ℓ g x k hk => X.invK ℓ g x k (h hk)
    core := fun ε hε => by
      classical
      obtain ⟨C, hC, s, hs⟩ := X.core ε hε
      obtain ⟨R, hR⟩ := reps h hf
      refine ⟨C, hC, s * R, fun g x hx => ?_⟩
      obtain ⟨γ, hγ, y, hy, hk⟩ := hs g x hx
      obtain ⟨r, hr, hk'⟩ := hR _ hk
      exact ⟨γ, hγ, y * r, Finset.mul_mem_mul hy hr, by simpa [mul_assoc] using hk'⟩ }

theorem coh_fin {S : Type} [CommRing S] [IsLocalRing S] [Algebra S T] {L : Level S 𝒢} (a : L.Act T)
    (b : (Level.triv S L.K).Act T) (j : ℕ) (hχ : ∀ k, (L.χ k : S) - 1 ∈ IsLocalRing.maximalIdeal S)
    (hop : ∀ t, a.op t = b.op t) (hk : Finite (coh b (IsLocalRing.ResidueField S) ι j))
    {M : Type} [AddCommGroup M] [Module S M] (hM : IsFiniteLength S M) : Finite (coh a M ι j) :=
  groupCohomology_devissage_finiteLength extFin (𝟭 _) (fun _ h => h.map_of_exact _) ι a b j hχ hop hk hM
end DerivedPatching.HeckePolynomialMap
end
end
section
open CategoryTheory groupCohomology IsLocalRing MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.HeckePolynomialMap
open ArithmeticGroupCohomology ArithmeticGroupCohomology.SteinbergLengthDevissage
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢]

section fn
variable {S S' T T' : Type} [CommRing S] [CommRing S'] [CommRing T] [CommRing T'] [Algebra S T] [Algebra S' T'] {K : Subgroup 𝒢}
  (N : Type) [AddCommGroup N] [Module S N] [Module S' N]

omit [Module S' N] in
theorem triv_sub {f : 𝒢 → N} : f ∈ (Level.triv S K).sub N ↔ ∀ (k : K) g, f (g * k) = f g := by
  show (∀ (k : K) g, f (g * k) = ((1 : K →* Sˣ) k).val • f g) ↔ _
  simp

def fnE (a : (Level.triv S K).Act T) (a' : (Level.triv S' K).Act T') : Fn a N ≃+ Fn a' N where
  toFun f := ⟨f.val, (triv_sub N).2 ((triv_sub N).1 f.2)⟩
  invFun f := ⟨f.val, (triv_sub N).2 ((triv_sub N).1 f.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem fnE_val_eq (a : (Level.triv S K).Act T) (a' : (Level.triv S' K).Act T') (f : Fn a N) :
    (fnE N a a' f).val = f.val := rfl

theorem fnE_coef_rho (a : (Level.triv S K).Act T) (a' : (Level.triv S' K).Act T') (ι : Γ →* 𝒢) (γ : Γ) (f : Fn a N) :
    fnE N a a' ((coef a N ι).ρ γ f) = (coef a' N ι).ρ γ (fnE N a a' f) := rfl
end fn

section res
variable {A T : Type} [CommRing A] [IsLocalRing A] {J : Type} {K : Subgroup 𝒢}

theorem transl_res (x : MonoidAlgebra A 𝒢) (f : 𝒢 → ResidueField A) :
    transl (S := A) (ResidueField A) x f = transl (S := ResidueField A) (ResidueField A) (MonoidAlgebra.mapRingHom 𝒢 (residue A) x) f := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c =>
    funext g
    rw [MonoidAlgebra.mapRingHom_single, transl_single, transl_single]
    rfl

theorem fnE_smul_eq_map_residue_smul (a : (Level.triv A K).Act (MvPolynomial J A)) (ak : (Level.triv (ResidueField A) K).Act (MvPolynomial J (ResidueField A)))
    (h : ∀ i, ak.op (X i) - MonoidAlgebra.mapRingHom 𝒢 (residue A) (a.op (X i)) ∈ (Level.triv (ResidueField A) K).ideal)
    (t : MvPolynomial J A) (f : Fn a (ResidueField A)) :
    fnE (ResidueField A) a ak (t • f) = MvPolynomial.map (residue A) t • fnE (ResidueField A) a ak f := by
  induction t using MvPolynomial.induction_on generalizing f with
  | C c =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul]
    rfl
  | add p q hp hq => rw [add_smul, map_add, map_add, add_smul, hp, hq]
  | mul_X p i hp =>
    have hx : fnE (ResidueField A) a ak ((X i : MvPolynomial J A) • f) =
        (X i : MvPolynomial J (ResidueField A)) • fnE (ResidueField A) a ak f := Fn.ext fun g => by
      show transl (S := A) _ (a.op (X i)) f.val g = transl (S := ResidueField A) _ (ak.op (X i)) f.val g
      rw [transl_res]
      exact (congrFun (Level.Act.congr _ (h i) (f := f.val) ((triv_sub _).2 ((triv_sub _).1 f.2))) g).symm
    rw [mul_smul, hp, map_mul, mul_smul, hx, MvPolynomial.map_X]
end res

theorem dies_ker_of_semilinear_equiv {T T' R' M M' : Type} [CommRing T] [CommRing T'] [CommRing R'] [AddCommGroup M] [Module T M] [AddCommGroup M']
    [Module T' M'] (r : T →+* R') (rk : T' →+* R') (φ : T →+* T') (hφ : Function.Surjective φ) (hr : ∀ t, r t = rk (φ t))
    (β : M ≃+ M') (hβ : ∀ t x, β (t • x) = φ t • β x) (h : LocalisationVanishes (RingHom.ker rk) M') : LocalisationVanishes (RingHom.ker r) M := by
  obtain ⟨t', ht', hk⟩ := h
  obtain ⟨t, rfl⟩ := hφ t'
  exact ⟨t, fun h0 => ht' (by rw [RingHom.mem_ker] at h0 ⊢; rwa [← hr]), fun x => β.injective (by rw [hβ, hk, map_zero])⟩

open ShrunkenLevelCoefficientChange
variable {A J R' : Type} [CommRing A] [IsLocalRing A] [CommRing R'] [IsDomain R']

structure Dat (L : Level A 𝒢) (J R' : Type) [CommRing R'] where
  a : L.Act (MvPolynomial J A)
  a₁ : (Lth L).Act (MvPolynomial J A)
  a₀ : (Level.triv A (Lth L).K).Act (MvPolynomial J A)
  ak : (Level.triv (ResidueField A) (Lth L).K).Act (MvPolynomial J (ResidueField A))
  ak' : (Level.triv (ResidueField A) (Lth L).K).Act (MvPolynomial J (ResidueField A))
  r : MvPolynomial J A →+* R'
  rk : MvPolynomial J (ResidueField A) →+* R'
  e₁ : ∀ t, a.op t = a₁.op t
  e₂ : ∀ t, a₁.op t = a₀.op t
  c₁ : ∀ t (k : (Lth L).K), a₀.op t * MonoidAlgebra.single k.1 1 - MonoidAlgebra.single k.1 1 * a₀.op t ∈
    (Level.triv A (Lth L).K).ideal
  c₂ : ∀ t (k : L.K), a₁.op t * MonoidAlgebra.single k.1 1 - MonoidAlgebra.single k.1 1 * a₁.op t ∈ (Lth L).ideal
  hk : ∀ i, ak.op (X i) - MonoidAlgebra.mapRingHom 𝒢 (residue A) (a₀.op (X i)) ∈
    (Level.triv (ResidueField A) (Lth L).K).ideal
  hr : ∀ t, r t = rk (MvPolynomial.map (residue A) t)
  hf : ((Lth L).K.subgroupOf L.K).FiniteIndex

variable {L : Level A 𝒢} (D : Dat L J R') (ι : Γ →* 𝒢)

theorem map_surj : Function.Surjective (MvPolynomial.map (σ := J) (residue A)) :=
  MvPolynomial.map_surjective _ IsLocalRing.residue_surjective

theorem Dat.dies_of_dies_residueField (ι' : Γ →* 𝒢) (j : ℕ) (h : LocalisationVanishes (RingHom.ker D.rk) (coh D.ak (ResidueField A) ι' j)) :
    LocalisationVanishes (RingHom.ker D.r) (coh D.a₀ (ResidueField A) ι' j) := by
  obtain ⟨β, -, hβ⟩ := semi_eqv (coef D.a₀ (ResidueField A) ι') (coef D.ak (ResidueField A) ι')
    (fnE _ D.a₀ D.ak) (fun _ _ => rfl) j
  exact dies_ker_of_semilinear_equiv D.r D.rk _ map_surj D.hr β (fun t x => hβ t _ (fun f => fnE_smul_eq_map_residue_smul D.a₀ D.ak D.hk t f) x) h

theorem self_normal (K : Subgroup 𝒢) : (K.subgroupOf K).Normal := by rw [Subgroup.subgroupOf_self]; infer_instance
theorem finiteIndex_subgroupOf_self (K : Subgroup 𝒢) : (K.subgroupOf K).FiniteIndex := by rw [Subgroup.subgroupOf_self]; infer_instance

theorem Dat.stratum [Finite (ResidueField A)] (hLD : LevDesc) (hDC : CharacterDevissage) (hSh : ShapiroLemma₃) {Y : Type} [MulAction Γ Y] (P : Subgroup Γ) (hP : Orb Y P)
    (hd : ∀ j, LocalisationVanishes (RingHom.ker D.rk) (groupCohomology (Rep.res P.subtype (coef D.ak (ResidueField A) ι)) j))
    (M : Type) [AddCommGroup M] [Module A M] (hA : IsArtinian A M) (hN : IsNoetherian A M) (j : ℕ) :
    LocalisationVanishes (RingHom.ker D.r) (groupCohomology (funRep Y (coef D.a M ι)) j) := by
  obtain ⟨x, h1, h2⟩ := hP
  obtain ⟨e, -⟩ := hSh _ Γ Y x P (coef D.a M ι) h1 h2 j
  refine ShrunkenLevelCoefficientChange.dies_of_injective e.toLinearMap e.injective ?_
  exact descent hLD hDC (ι.comp P.subtype) L (Lth L) (Lth L).K (Lth_le L) (Lth_normal L) D.hf (Lth_unit L D.hf) (Lth_chi L) le_rfl
    (self_normal _) (finiteIndex_subgroupOf_self _) D.a D.a₁ D.a₀ D.a₀ D.e₁ D.e₂ (fun _ => rfl) D.c₁ D.c₂ (Lth_res L) M hA hN _
    (RingHom.ker_isPrime _) j fun i _ => D.dies_of_dies_residueField _ i (hd i)

theorem Dat.dies_stratum_residueField_coef (hSh : ShapiroLemma₃) {Y : Type} [MulAction Γ Y] (P : Subgroup Γ) (hP : Orb Y P)
    (hd : ∀ j, LocalisationVanishes (RingHom.ker D.rk) (groupCohomology (Rep.res P.subtype (coef D.ak (ResidueField A) ι)) j)) (j : ℕ) :
    LocalisationVanishes (RingHom.ker D.rk) (groupCohomology (funRep Y (coef D.ak (ResidueField A) ι)) j) := by
  obtain ⟨x, h1, h2⟩ := hP
  obtain ⟨e, -⟩ := hSh _ Γ Y x P (coef D.ak (ResidueField A) ι) h1 h2 j
  exact ShrunkenLevelCoefficientChange.dies_of_injective e.toLinearMap e.injective (hd j)

variable {n : ℕ} (X : Geom ι L.K n)

theorem Dat.inj [Finite (ResidueField A)] (M : Type) [AddCommGroup M] [Module A M] (j : ℕ) :
    ∃ f : groupCohomology (X.stein (coef D.a M ι)) j →ₗ[MvPolynomial J A] groupCohomology (X.stein (coef D.a₁ M ι)) j,
      Function.Injective f := by
  haveI := Lth_normal L
  haveI := D.hf
  haveI : Finite (LevelDescentCohomology.Delta L (Lth L)) := Subgroup.finite_quotient_of_finiteIndex
  letI := Fintype.ofFinite (LevelDescentCohomology.Delta L (Lth L))
  obtain ⟨u, hu⟩ := Lth_unit L D.hf
  refine stein_inj X M (a := D.a) (a' := D.a₁) ⟨Lth_le L, Lth_chi L, D.e₁, D.c₂⟩ u ?_ j
  rw [hu, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

theorem Dat.dies_groupCohomology_dual_steinberg [Finite (ResidueField A)] (hSF : SteinF) (hSD : SteinbergDevissage) (hTB : TopBd) (hC : X.Conn) (n₀ r₀ : ℕ) (hq : n₀ + 1 + r₀ = n)
    (h0 : 0 < n₀) (sF : ∀ j, LocalisationVanishes (RingHom.ker D.rk) (groupCohomology (funRep X.Flag (coef D.ak (ResidueField A) ι)) j))
    (sL : ∀ j, LocalisationVanishes (RingHom.ker D.rk) (groupCohomology (funRep X.Lin (coef D.ak (ResidueField A) ι)) j))
    (hTr : Transp D.ak D.ak') (hD' : LocalisationVanishes (RingHom.ker D.rk) (coh D.ak' (ResidueField A) ι r₀))
    (M : Type) [AddCommGroup M] [Module A M] (hA : IsArtinian A M) (hN : IsNoetherian A M) :
    LocalisationVanishes (RingHom.ker D.r) (groupCohomology (X.stein (coef D.a M ι)) (n₀ - 1)) := by
  let X₁ := geoRes X (Lth_le L) D.hf
  have s1 := hSF Γ 𝒢 ι (Lth L).K n X₁ (ResidueField A) _ D.ak D.ak' (RingHom.ker D.rk) n₀ r₀ hTB (RingHom.ker_isPrime _) hC hTr hq h0
    hD' sL sF
  obtain ⟨β, hβ⟩ := stein_coh X₁ (coef D.a₀ (ResidueField A) ι) (coef D.ak (ResidueField A) ι) (fnE _ D.a₀ D.ak)
    (fun _ _ => rfl) (n₀ - 1)
  have s2 := dies_ker_of_semilinear_equiv D.r D.rk _ map_surj D.hr β (fun t x => hβ t _ (fun f => fnE_smul_eq_map_residue_smul D.a₀ D.ak D.hk t f) x) s1
  have s3 := (hSD A _ Γ 𝒢 ι (Lth L) D.a₁ D.a₀ n X₁ M (RingHom.ker D.r) (n₀ - 1) (RingHom.ker_isPrime _) hA hN (Lth_res L) D.e₂ hC).1 s2
  obtain ⟨f, hf⟩ := D.inj ι X M (n₀ - 1)
  exact ShrunkenLevelCoefficientChange.dies_of_injective f hf s3

theorem Dat.stein_fin [Finite (ResidueField A)] (hSD : SteinbergDevissage) (hTS : TopSt) (hC : X.Conn)
    (M : Type) [AddCommGroup M] [Module A M] [Finite M] (j : ℕ) :
    Finite (groupCohomology (X.stein (coef D.a M ι)) j) := by
  let X₁ := geoRes X (Lth_le L) D.hf
  have h1 : ∀ i, Finite (groupCohomology (X₁.stein (coef D.a₀ (ResidueField A) ι)) i) := fun i => by
    obtain ⟨β, -⟩ := stein_coh X₁ (coef (Level.triv (ResidueField A) (Lth L).K).scalarHeckeAction (ResidueField A) ι) (coef D.a₀ (ResidueField A) ι)
      (fnE _ _ D.a₀) (fun _ _ => rfl) i
    have := hTS Γ 𝒢 ι (Lth L).K n X₁ (ResidueField A) i hC
    exact Finite.of_equiv _ β.toEquiv
  have s3 : Finite (groupCohomology (X.stein (coef D.a₁ M ι)) j) :=
    (hSD A _ Γ 𝒢 ι (Lth L) D.a₁ D.a₀ n X₁ M (RingHom.ker D.r) j (RingHom.ker_isPrime _) inferInstance inferInstance
      (Lth_res L) D.e₂ hC).2.1 inferInstance h1 inferInstance
  obtain ⟨f, hf⟩ := D.inj ι X M j
  exact Finite.of_injective f hf

theorem Dat.coh_finite (Xg : Geom ι L.K n) (hLD : LevDesc) (hTF : TopFin) (M : Type) [AddCommGroup M] [Module A M] [Finite M] [Finite (ResidueField A)] (q : ℕ) :
    Finite (coh D.a M ι q) := by
  let X₁ := geoRes Xg (Lth_le L) D.hf
  have hM : IsFiniteLength A M := isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩
  refine (hLD A _ Γ 𝒢 ι L (Lth L) D.a D.a₁ M (Lth_le L) (Lth_normal L) D.hf (Lth_chi L) D.e₁ D.c₂).2.2.1 q fun j _ =>
    coh_fin D.a₁ D.a₀ j (Lth_res L) D.e₂ ?_ hM
  obtain ⟨β, -⟩ := semi_eqv (coef (Level.triv (ResidueField A) (Lth L).K).scalarHeckeAction (ResidueField A) ι) (coef D.a₀ (ResidueField A) ι)
    (fnE _ _ D.a₀) (fun _ _ => rfl) j
  have := (hTF Γ 𝒢 ι (Lth L).K n X₁ (ResidueField A) j).1
  exact Finite.of_equiv _ β.toEquiv

theorem Dat.core {O : Type} [CommRing O] [IsNoetherianRing O] [Algebra O A] [Finite (ResidueField A)]
    (hAbs : IntegralDiagramChase) (hSF : SteinF) (hSD : SteinbergDevissage) (hTB : TopBd) (hTS : TopSt) (hTF : TopFin) (hLD : LevDesc) (hDC : CharacterDevissage) (hSh : ShapiroLemma₃)
    (hC : X.Conn) (n₀ r₀ : ℕ) (hq : n₀ + 1 + r₀ = n) (h0 : 0 < n₀) (hr₀ : r₀ = n₀ - 1) (ϖ : O) (N : Ideal A)
    (hϖ : algebraMap O (MvPolynomial J A) ϖ ∈ RingHom.ker D.r) (hOA : Module.Finite O A)
    (hnz : ∀ x : A, algebraMap O A ϖ * x = 0 → x = 0) (hcp : IsAdicComplete (Ideal.span {ϖ}) O)
    (hQ : ∀ c, Finite (QuotientByPowerSMul N (algebraMap O A ϖ) c))
    (PF PL : Subgroup Γ) (oF : Orb X.Flag PF) (oL : Orb X.Lin PL)
    (dF : ∀ j, LocalisationVanishes (RingHom.ker D.rk) (groupCohomology (Rep.res PF.subtype (coef D.ak (ResidueField A) ι)) j))
    (dL : ∀ j, LocalisationVanishes (RingHom.ker D.rk) (groupCohomology (Rep.res PL.subtype (coef D.ak (ResidueField A) ι)) j))
    (hTr : Transp D.ak D.ak') (hD' : LocalisationVanishes (RingHom.ker D.rk) (coh D.ak' (ResidueField A) ι r₀))
    (hDL : LocalisationVanishes (RingHom.ker D.r) (coh D.a (QuotientByPowerSMul N (algebraMap O A ϖ) 1) ι (n₀ - 1))) :
    Module.Finite O (RestrictScalars O (MvPolynomial J A) (coh D.a N ι n₀)) ∧
    (∃ t ∉ RingHom.ker D.r, ∀ x : coh D.a N ι n₀, (∃ c : ℕ, (algebraMap O (MvPolynomial J A) ϖ ^ c) • x = 0) → t • x = 0) ∧
    ∀ c : ℕ, ∃ t ∉ RingHom.ker D.r, ∀ x : groupCohomology (funRep X.Pln (coef D.a N ι)) n₀,
      (algebraMap O (MvPolynomial J A) ϖ ^ c) • x = 0 → t • x ∈ LinearMap.range (toStr X.Pln (coef D.a N ι) n₀) := by
  have f1 : ∀ c, IsArtinian A (QuotientByPowerSMul N (algebraMap O A ϖ) c) := fun c => by have := hQ c; infer_instance
  have f2 : ∀ c, IsNoetherian A (QuotientByPowerSMul N (algebraMap O A ϖ) c) := fun c => by have := hQ c; infer_instance
  have := hQ 1
  have g1 := D.stein_fin ι X hSD hTS hC (QuotientByPowerSMul N (algebraMap O A ϖ) 1) (n₀ - 1)
  have g2 := D.coh_finite ι X hLD hTF (QuotientByPowerSMul N (algebraMap O A ϖ) 1) n₀
  exact hAbs O A _ Γ 𝒢 ι L D.a n X ϖ N (RingHom.ker D.r) n₀ (RingHom.ker_isPrime _) hϖ hC h0 hOA hnz hcp
    (fun c j => ⟨D.stratum ι hLD hDC hSh PF oF dF _ (f1 c) (f2 c) j, D.stratum ι hLD hDC hSh PL oL dL _ (f1 c) (f2 c) j⟩)
    (D.dies_groupCohomology_dual_steinberg ι X hSF hSD hTB hC n₀ r₀ hq h0 (D.dies_stratum_residueField_coef ι hSh PF oF dF) (D.dies_stratum_residueField_coef ι hSh PL oL dL) hTr hD' _ (f1 1) (f2 1))
    (by haveI : Finite (RestrictScalars O (MvPolynomial J A) (groupCohomology (X.stein (coef D.a (QuotientByPowerSMul N (algebraMap O A ϖ) 1) ι)) (n₀ - 1))) := g1
        exact Module.Finite.of_finite)
    hDL
    (by haveI : Finite (RestrictScalars O (MvPolynomial J A) (coh D.a (QuotientByPowerSMul N (algebraMap O A ϖ) 1) ι n₀)) := g2
        exact Module.Finite.of_finite)
end DerivedPatching.HeckePolynomialMap
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
theorem steinF : SteinF := by
  intro Γ 𝒢 _ _ ι K n X Λ T _ _ _ _ a a' 𝔪 q r hT h𝔪 hC ht hn hq hr hL hF
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  obtain ⟨h1, h2⟩ := hT Γ 𝒢 ι K n X Λ T a a' 𝔪 (p + 1) r h𝔪 ht hn hr hL hF
  exact DualSteinbergSequences.dies_groupCohomology_steinberg X _ hC h𝔪 p (hL _) (hF _) h1 h2
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open LocallySymmetricDeRham.PointsSeparateAlgebra ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.LocalIdempotentCore
variable {l : ℕ} [Fact l.Prime]

theorem end_zero {R : Type} [Ring R] {z : R} (hz : z * z = z) {k : ℕ} (h : z ^ k = 0) : z = 0 := by
  have key : ∀ n : ℕ, z ^ (n + 1) = z := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, hz]
  cases k with
  | zero => rw [pow_zero] at h; rw [← mul_one z, h, mul_zero]
  | succ k => rw [← key k, h]

theorem loc_O {E : Cf l} (B : Type) [CommRing B] [Algebra (OE E) B] [Module.Finite (OE E) B]
    (hfd : FiniteDimensional ℚ_[l] E) (r : B →+* kl l) (hr0 : ∀ o, r (algebraMap _ _ o) = rs E o) :
    ∃ e : B, e * e = e ∧ r e = 1 ∧ ∀ g : B →+* kl l, (∀ o, g (algebraMap _ _ o) = rs E o) → g e ≠ 0 →
      ∀ b, r b = 0 → g b = 0 := by
  have := noethO hfd
  have := complO' hfd
  have cB : IsAdicComplete (maximalIdeal (OE E)) B := ArithmeticGroupCohomology.AdicCompletenessTelescope.finite_adic _
  have cJ : IsAdicComplete ((maximalIdeal (OE E)).map (algebraMap (OE E) B)) B :=
    { toIsHausdorff := IsHausdorff.map_algebraMap_iff.2 cB.toIsHausdorff
      toIsPrecomplete := IsPrecomplete.map_algebraMap_iff.2 cB.toIsPrecomplete }
  have : IsNoetherianRing B := IsNoetherianRing.of_finite (OE E) B
  have kill : ∀ g : B →+* kl l, (∀ o, g (algebraMap _ _ o) = rs E o) →
      ∀ x ∈ (maximalIdeal (OE E)).map (algebraMap (OE E) B), g x = 0 := fun g hg x hx => by
    have : (maximalIdeal (OE E)).map (algebraMap (OE E) B) ≤ RingHom.ker g :=
      Ideal.map_le_iff_le_comap.2 fun o ho => by
        rw [Ideal.mem_comap, RingHom.mem_ker, hg, residue_eq_zero_iff_norm_lt_one₃]
        exact mem_lam.1 ho
    exact this hx
  obtain ⟨e, h1, h2, h3⟩ := ReducedSubalgebraAnnihilator.loc (O := OE E) r (kill r hr0)
  exact ⟨e, h1, h2, fun g hg => h3 g (kill g hg)⟩

theorem core (hclo : PointSeparatedAlgebra) {E : Cf l} (B X M : Type) [CommRing B] [Algebra (OE E) B] [AddCommGroup M]
    (hfd : FiniteDimensional ℚ_[l] E) [Module.Finite (OE E) B] [NoZeroSMulDivisors (OE E) B]
    (r : B →+* kl l) (hr0 : ∀ o, r (algebraMap _ _ o) = rs E o) (hr1 : ∀ b, ∃ o, r b = rs E o)
    (C : Subalgebra (OE E) B) (hC : ∀ a ∈ C, ∀ n : ℕ, a ^ n = 0 → a = 0) (c : X → B) (hc : ∀ i, c i ∈ C)
    (act : B →+* AddMonoid.End M) (hnil : ∀ b, r b = 0 → ∃ k : ℕ, act b ^ k = 0)
    (T₁ : CompleteNoetherianLocalAlgebra E) (ρ : T₁.R →+* AddMonoid.End M) (x : X → T₁.R) (hρ : Function.Injective ρ)
    (hρo : ∀ o : OE E, ρ (algebraMap _ _ o) = act (algebraMap _ _ o)) (hρx : ∀ i, ρ (x i) = act (c i)) :
    ∃ (J : Type) (_ : Finite J) (θ : J → B →+* Ol l), (∀ j, Cpt E B (θ j)) ∧ (∀ j b, residue _ (θ j b) = r b) ∧
      LocalGlobalTorsion.SatisfiesPointRelations T₁ x fun j i => θ j (c i) := by
  obtain ⟨e, he, hre, hloc⟩ := loc_O B hfd r hr0
  have hint : Algebra.IsIntegral (OE E) B := inferInstance
  have := noethO hfd
  let I : Ideal B := Ideal.span {1 - e}
  let π : B →ₐ[OE E] B ⧸ I := Ideal.Quotient.mkₐ (OE E) I
  have hπ1 : π e = 1 := (Ideal.Quotient.eq.2 (by
    rw [← neg_sub]; exact I.neg_mem (Ideal.mem_span_singleton_self _)) : Ideal.Quotient.mk I e = Ideal.Quotient.mk I 1).trans
      (map_one _)
  have hK : ∀ b, π b = 0 ↔ e * b = 0 := fun b => ⟨fun h => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    linear_combination (-y) * he, fun h => by
    have := congrArg π h
    rwa [map_mul, hπ1, one_mul, map_zero] at this⟩
  have hact1 : act (1 - e) = 0 := by
    obtain ⟨k, hk⟩ := hnil (1 - e) (by simp [hre])
    refine end_zero ?_ hk
    rw [← map_mul]
    congr 1
    linear_combination he
  let actQ : (B ⧸ I) →+* AddMonoid.End M := Ideal.Quotient.lift I act fun a ha => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, hact1, mul_zero]
  have fQ : Module.Finite (OE E) (B ⧸ I) := Module.Finite.of_surjective π.toLinearMap (Ideal.Quotient.mkₐ_surjective (OE E) I)
  let A : Subalgebra (OE E) (B ⧸ I) := C.map π
  have fA : Module.Finite (OE E) A := Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
  have tA : NoZeroSMulDivisors (OE E) A := ⟨fun {o a} h => by
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, -, rfl⟩ := Subalgebra.mem_map.1 ha
    have h1 : π (o • b) = 0 := congrArg Subtype.val h
    have h2 : o • (e * b) = 0 := by
      rw [← mul_smul_comm]; exact (hK _).1 h1
    refine (smul_eq_zero.1 h2).imp id fun h3 => Subtype.ext ((hK b).2 h3)⟩
  have hredA : ∀ (a : A) (n : ℕ), a ^ n = 0 → a = 0 := fun a n h => by
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 ha
    have h1 : π (b ^ n) = 0 := by
      rw [map_pow]; exact congrArg Subtype.val h
    have h2 : b ^ n * e = 0 := by rw [mul_comm]; exact (hK _).1 h1
    have h3 := ReducedSubalgebraAnnihilator.semi C hC hb h2
    exact Subtype.ext ((hK b).2 (by rw [mul_comm]; exact h3))
  let c' : X → A := fun i => ⟨π (c i), Subalgebra.mem_map.2 ⟨_, hc i, rfl⟩⟩
  let actA : A →+* AddMonoid.End M := actQ.comp A.val.toRingHom
  letI : Module A M := Module.compHom M actA
  have hJ : Finite {φ : A →+* Ol l // Cpt E A φ} := pts_finite
  have clo := hclo l E T₁ A X {φ : A →+* Ol l // Cpt E A φ} x c' (fun j => j.1) M ρ hfd fA tA hJ (fun j o => j.2 o)
    (fun a h => by
      by_contra ha
      obtain ⟨φ, h1, h2⟩ := sep_pt (E := E) hredA ha
      exact h2 (h ⟨φ, h1⟩))
    (fun φ h => ⟨⟨φ, h⟩, rfl⟩) hρ
    (fun o y => by rw [hρo]; rfl)
    (fun i y => by rw [hρx]; rfl)
  choose ψ h1 h2 using fun j : {φ : A →+* Ol l // Cpt E A φ} => pt_ext (B := B ⧸ I) A j.1 j.2
  refine ⟨_, hJ, fun j => (ψ j).comp π.toRingHom, fun j o => h1 j o, fun j b => ?_, ?_⟩
  · let g : B →+* kl l := (residue (Ol l)).comp ((ψ j).comp π.toRingHom)
    have hg : ∀ o, g (algebraMap _ _ o) = rs E o := fun o => by
      have : (ψ j).comp π.toRingHom (algebraMap _ _ o) = Subring.inclusion (T := (Ol l).toSubring) inf_le_right o :=
        Subtype.ext (h1 j o)
      exact congrArg (residue (Ol l)) this
    have hge : g e ≠ 0 := by
      have : g e = 1 := by
        change residue (Ol l) (ψ j (π e)) = 1
        rw [hπ1, map_one, map_one]
      rw [this]; exact one_ne_zero
    obtain ⟨o, ho⟩ := hr1 b
    have := hloc g hg hge (b - algebraMap _ _ o) (by rw [map_sub, hr0, ho, sub_self])
    rw [map_sub, hg, sub_eq_zero] at this
    exact this.trans ho.symm
  · have : (fun j i => ((ψ j).comp π.toRingHom) (c i)) = fun (j : {φ : A →+* Ol l // Cpt E A φ}) i => j.1 (c' i) :=
      funext₂ fun j i => h2 j (c' i)
    rw [this]
    exact clo

end LocallySymmetricDeRham.LocalIdempotentCore
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocallySymmetricDeRham.HeckeIdealActionMap
variable {A 𝒢 I : Type} [CommRing A] [Group 𝒢] (L : Level A 𝒢) (σ : A →+* ℂ)

abbrev mp (𝒢 : Type) [Group 𝒢] (σ : A →+* ℂ) : MonoidAlgebra A 𝒢 →+* MonoidAlgebra ℂ 𝒢 := MonoidAlgebra.mapRingHom 𝒢 σ

theorem map_gen (k : L.K) : mp 𝒢 σ (MonoidAlgebra.single k.1 (1 : A) - MonoidAlgebra.single 1 (L.χ k).val) =
    MonoidAlgebra.single k.1 (1 : ℂ) - MonoidAlgebra.single 1 ((L.mapCharacterComplex σ).χ k).val := by
  simp [map_sub, MonoidAlgebra.mapRingHom_single, Level.mapCharacterComplex]
  rfl

theorem map_ideal {x} (hx : x ∈ L.ideal) : mp 𝒢 σ x ∈ (L.mapCharacterComplex σ).ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [map_gen]
    exact Ideal.subset_span ⟨k, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

theorem map_hecke {t} (ht : t ∈ L.hecke) : mp 𝒢 σ t ∈ (L.mapCharacterComplex σ).hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    let k' : L.K := k
    show (MonoidAlgebra.single k'.1 (1 : ℂ) - MonoidAlgebra.single 1 ((L.mapCharacterComplex σ).χ k').val) * _ ∈ _
    rw [← map_gen L σ k', ← map_mul]
    exact map_ideal L σ (ht _ (Ideal.subset_span ⟨k', rfl⟩))
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

theorem ideal_mul {L : Level A 𝒢} {x t} (hx : x ∈ L.ideal) (ht : t ∈ L.hecke) : x * t ∈ L.ideal := ht x hx

theorem act_map (hA : ActMk) (a : L.Act (MvPolynomial I A)) : ∃ b : (L.mapCharacterComplex σ).Act (MvPolynomial I ℂ),
    (∀ i, b.op (X i) = mp 𝒢 σ (a.op (X i))) ∧
    ∀ t, b.op (MvPolynomial.map σ t) - mp 𝒢 σ (a.op t) ∈ (L.mapCharacterComplex σ).ideal := by
  obtain ⟨b, -, hb⟩ := (hA ℂ 𝒢 I (L.mapCharacterComplex σ)).1 (fun i => mp 𝒢 σ (a.op (X i)))
    (fun i => map_hecke L σ (a.mem _)) (fun i j => by
      rw [← map_mul, ← map_mul, ← map_sub]
      refine map_ideal L σ ?_
      have h1 := a.mul (X i) (X j)
      have h2 := a.mul (X j) (X i)
      rw [mul_comm (X j) (X i)] at h2
      have := sub_mem h2 h1
      simpa using this)
  refine ⟨b, hb, fun t => ?_⟩
  induction t using MvPolynomial.induction_on with
  | C s =>
    have h1 := b.alg (σ s)
    have h2 := map_ideal L σ (a.alg s)
    rw [map_sub] at h2
    have e : mp 𝒢 σ (algebraMap A _ s) = algebraMap ℂ _ (σ s) := by
      simp [MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single]
    rw [e] at h2
    have := sub_mem h1 h2
    have e2 : MvPolynomial.map σ (C s) = algebraMap ℂ (MvPolynomial I ℂ) (σ s) := by simp [MvPolynomial.algebraMap_eq]
    have e3 : (C s : MvPolynomial I A) = algebraMap A _ s := rfl
    rw [e2, e3]
    simpa using this
  | add p q hp hq =>
    have h1 := b.add (MvPolynomial.map σ p) (MvPolynomial.map σ q)
    have h2 := map_ideal L σ (a.add p q)
    rw [map_sub, map_add] at h2
    rw [map_add]
    have := add_mem (add_mem hp hq) (sub_mem h1 h2)
    convert this using 1
    abel
  | mul_X p i hp =>
    have h1 := b.mul (MvPolynomial.map σ p) (X i)
    have h2 := map_ideal L σ (a.mul p (X i))
    rw [map_sub, map_mul] at h2
    rw [map_mul, MvPolynomial.map_X]
    have h3 := ideal_mul hp (b.mem (X i))
    have := add_mem (sub_mem h1 h2) h3
    convert this using 1
    rw [hb i]
    noncomm_ring

end LocallySymmetricDeRham.HeckeIdealActionMap
end
end
section
open scoped Classical
open TameTaylorWilesSystems MvPolynomial ArithmeticGroupCohomology
noncomputable section
namespace LocallySymmetricDeRham.HeckeCosetsAndCyclicCharacters
section gen
variable {S G : Type} [CommRing S] [Group G]

theorem chi_val (L : Level S G) (σ : S →+* ℂ) (k : L.K) : (((L.mapCharacterComplex σ).χ k : ℂˣ) : ℂ) = σ (L.χ k : S) := rfl

theorem map_gen (L : Level S G) (σ : S →+* ℂ) (k : L.K) :
    MonoidAlgebra.mapRingHom G σ (MonoidAlgebra.single k.1 (1 : S) - MonoidAlgebra.single 1 (L.χ k).val) =
      (MonoidAlgebra.single k.1 (1 : ℂ) - MonoidAlgebra.single 1 ((L.mapCharacterComplex σ).χ k).val : MonoidAlgebra ℂ G) := by
  rw [map_sub, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapRingHom_single, chi_val, map_one]

theorem map_ideal (L : Level S G) (σ : S →+* ℂ) {x : MonoidAlgebra S G} (hx : x ∈ L.ideal) :
    MonoidAlgebra.mapRingHom G σ x ∈ (L.mapCharacterComplex σ).ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact Ideal.subset_span ⟨k, (map_gen L σ k).symm⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

theorem map_hecke (L : Level S G) (σ : S →+* ℂ) {t : MonoidAlgebra S G} (ht : t ∈ L.hecke) :
    MonoidAlgebra.mapRingHom G σ t ∈ (L.mapCharacterComplex σ).hecke := by
  have ht' : ∀ x ∈ L.ideal, x * t ∈ L.ideal := ht
  show ∀ x ∈ (L.mapCharacterComplex σ).ideal, x * _ ∈ (L.mapCharacterComplex σ).ideal
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h := map_ideal L σ (ht' _ (Ideal.subset_span ⟨k, rfl⟩))
    rw [map_mul, map_gen L σ k] at h
    exact h
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

theorem exists_act {I : Type} (hA : ActMk) (L : Level S G) (σ : S →+* ℂ) (a : L.Act (MvPolynomial I S)) :
    ∃ b : (L.mapCharacterComplex σ).Act (MvPolynomial I ℂ), ∀ i, b.op (X i) = MonoidAlgebra.mapRingHom G σ (a.op (X i)) := by
  obtain ⟨b, -, hb⟩ := (hA ℂ G I (L.mapCharacterComplex σ)).1 (fun i => MonoidAlgebra.mapRingHom G σ (a.op (X i)))
    (fun i => map_hecke L σ (a.mem _)) (fun i j => by
      have h1 := a.mul (X i) (X j)
      have h2 := a.mul (X j) (X i)
      rw [mul_comm (X j) (X i)] at h2
      have h3 := map_ideal L σ (sub_mem h2 h1)
      have e : a.op (X i * X j) - a.op (X j) * a.op (X i) - (a.op (X i * X j) - a.op (X i) * a.op (X j)) =
          a.op (X i) * a.op (X j) - a.op (X j) * a.op (X i) := by abel
      rw [e] at h3
      simpa [map_sub, map_mul] using h3)
  exact ⟨b, hb⟩

theorem isC {I : Type} (L : Level S G) (σ : S →+* ℂ) (a : L.Act (MvPolynomial I S))
    (b : (L.mapCharacterComplex σ).Act (MvPolynomial I ℂ)) (hb : ∀ i, b.op (X i) = MonoidAlgebra.mapRingHom G σ (a.op (X i)))
    (t : MvPolynomial I S) :
    b.op (MvPolynomial.map σ t) - MonoidAlgebra.mapRingHom G σ (a.op t) ∈ (L.mapCharacterComplex σ).ideal := by
  induction t using MvPolynomial.induction_on with
  | C s =>
    have h1 := b.alg (σ s)
    have h2 := map_ideal L σ (a.alg s)
    have e : MonoidAlgebra.mapRingHom G σ (algebraMap S (MonoidAlgebra S G) s) =
        algebraMap ℂ (MonoidAlgebra ℂ G) (σ s) := by
      simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.mapRingHom_single]
    rw [map_sub, e] at h2
    have h3 := sub_mem h1 h2
    rw [sub_sub_sub_cancel_right] at h3
    simpa [MvPolynomial.algebraMap_eq] using h3
  | add p q hp hq =>
    have h1 := b.add (MvPolynomial.map σ p) (MvPolynomial.map σ q)
    have h2 := map_ideal L σ (a.add p q)
    have h3 := add_mem (sub_mem h1 h2) (add_mem hp hq)
    rw [map_add]
    convert h3 using 1
    simp only [map_sub, map_add]
    abel
  | mul_X p i hp =>
    have h1 := b.mul (MvPolynomial.map σ p) (X i)
    have h2 := map_ideal L σ (a.mul p (X i))
    have h3 : ∀ x ∈ (L.mapCharacterComplex σ).ideal, x * MonoidAlgebra.mapRingHom G σ (a.op (X i)) ∈ (L.mapCharacterComplex σ).ideal :=
      map_hecke L σ (a.mem _)
    have h4 := add_mem (sub_mem h1 h2) (h3 _ hp)
    rw [map_mul, MvPolynomial.map_X]
    convert h4 using 1
    rw [hb i]
    simp only [map_sub, map_mul]
    noncomm_ring
end gen
section root
variable {S : Type} [CommRing S]

theorem sum_root (n : ℕ) : ∑ i ∈ Finset.range n, AdjoinRoot.root (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S) ^ i = 0 := by
  simpa [map_sum] using AdjoinRoot.mk_self (f := (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S))

theorem sig_root {n : ℕ} (hn : n ≠ 0) (σ : GeometricSumRing S n →+* ℂ) : σ (AdjoinRoot.root _) ^ n = 1 ∧ σ (AdjoinRoot.root _) ≠ 1 := by
  have h : ∑ i ∈ Finset.range n, σ (AdjoinRoot.root _) ^ i = 0 := by
    have := congrArg σ (sum_root (S := S) n)
    simpa [map_sum] using this
  refine ⟨?_, fun e => ?_⟩
  · have := geom_sum_mul (σ (AdjoinRoot.root _)) n
    rw [h, zero_mul] at this
    exact sub_eq_zero.1 this.symm
  · rw [e] at h
    simp at h
    exact hn h

def yChar (n : ℕ) [NeZero n] (ζ : ℂˣ) (h : ζ ^ n = 1) : Multiplicative (ZMod n) →* ℂˣ where
  toFun a := ζ ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ h]

theorem yChar_ne (n : ℕ) [NeZero n] [Fact (1 < n)] (ζ : ℂˣ) (h : ζ ^ n = 1) (h1 : ζ ≠ 1) : yChar n ζ h ≠ 1 := fun e => by
  have := DFunLike.congr_fun e (Multiplicative.ofAdd 1)
  apply h1
  simpa [yChar, ZMod.val_one] using this
end root
end LocallySymmetricDeRham.HeckeCosetsAndCyclicCharacters
end
end
section
open scoped Classical
open TameTaylorWilesSystems MvPolynomial
noncomputable section
namespace LocallySymmetricDeRham.HeckeIsotypicMembership
section gen
variable {S G H : Type} [CommRing S] [Group G] [Group H]

theorem map_ideal (L : ArithmeticGroupCohomology.Level S G) (σ : S →+* ℂ) {x : MonoidAlgebra S G} (hx : x ∈ L.ideal) :
    MonoidAlgebra.mapRingHom G σ x ∈ (L.mapCharacterComplex σ).ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Ideal.subset_span ⟨k, ?_⟩
    simp [ArithmeticGroupCohomology.Level.mapCharacterComplex, MonoidAlgebra.mapRingHom_single]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

theorem chi_map (L : ArithmeticGroupCohomology.Level S G) (σ : S →+* ℂ) (g : G) : (L.mapCharacterComplex σ).chi g = σ (L.chi g) := by
  unfold ArithmeticGroupCohomology.Level.chi
  by_cases h : g ∈ L.K
  · rw [dif_pos h, dif_pos (show g ∈ (L.mapCharacterComplex σ).K from h)]
    rfl
  · rw [dif_neg h, dif_neg (show g ∉ (L.mapCharacterComplex σ).K from h), map_one]

def localHeckeElement₃ (Lc : ArithmeticGroupCohomology.Level ℂ G) (j : H →* G) (J : Subgroup H) (δ : H) : MonoidAlgebra ℂ H :=
  ∑ᶠ x : J ⧸ cap J J δ, MonoidAlgebra.single ((x.out : J) * δ) (Lc.chi (j (x.out : J)⁻¹.val))

theorem monoidAlgebra_mapDomain_sum₂ {A B ι : Type} [Monoid A] (f : A → B) (s : Finset ι) (g : ι → MonoidAlgebra ℂ A) :
    MonoidAlgebra.mapDomain f (∑ i ∈ s, g i) = ∑ i ∈ s, MonoidAlgebra.mapDomain f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.mapDomain_add, ih]

theorem hk_eq (L : ArithmeticGroupCohomology.Level S G) (σ : S →+* ℂ) (j : H →* G) (J : Subgroup H) (δ : H) [Finite (J ⧸ cap J J δ)] :
    MonoidAlgebra.mapRingHom G σ (L.hk j J δ) = MonoidAlgebra.mapDomain j (localHeckeElement₃ (L.mapCharacterComplex σ) j J δ) := by
  have := Fintype.ofFinite (J ⧸ cap J J δ)
  rw [ArithmeticGroupCohomology.Level.hk, localHeckeElement₃, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, monoidAlgebra_mapDomain_sum₂]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapRingHom_single, chi_map]

theorem op_mem {I : Type} (L : ArithmeticGroupCohomology.Level S G) (σ : S →+* ℂ) (aT : L.Act (MvPolynomial I S))
    (aσ : (L.mapCharacterComplex σ).Act (MvPolynomial I ℂ))
    (hC : ∀ t, aσ.op (MvPolynomial.map σ t) - MonoidAlgebra.mapRingHom _ σ (aT.op t) ∈ (L.mapCharacterComplex σ).ideal)
    (x : I) (j : H →* G) (J : Subgroup H) (δ : H) [Finite (J ⧸ cap J J δ)] (hop : aT.op (X x) - L.hk j J δ ∈ L.ideal) :
    aσ.op (X x) - MonoidAlgebra.mapDomain j (localHeckeElement₃ (L.mapCharacterComplex σ) j J δ) ∈ (L.mapCharacterComplex σ).ideal := by
  have e1 := hC (X x)
  rw [MvPolynomial.map_X] at e1
  have e2 := map_ideal L σ hop
  rw [map_sub, hk_eq] at e2
  simpa using add_mem e1 e2
end gen
section loc
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {a : ℕ} {M G : Type} [AddCommGroup M] [Module ℂ M] [Group G]

theorem asAlgebraHom_zL_eq_heckeOperator₂ (ρ : Representation ℂ (Gv v a) M) (Lc : ArithmeticGroupCohomology.Level ℂ G) (j : Gv v a →* G) (J : Subgroup (Gv v a)) (δ : Gv v a)
    [Finite (J ⧸ cap J J δ)] (y : M) :
    ρ.asAlgebraHom (localHeckeElement₃ Lc j J δ) y = hkR ρ J J (fun g => Lc.chi (j g)) δ y := by
  have := Fintype.ofFinite (J ⧸ cap J J δ)
  rw [hkR, localHeckeElement₃, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Representation.asAlgebraHom_single]

theorem heckeOperator_congr_character₂ (ρ : Representation ℂ (Gv v a) M) (U V : Subgroup (Gv v a)) {ψ ψ' : Gv v a → ℂ} (δ : Gv v a)
    (h : ∀ g ∈ U, ψ g = ψ' g) : hkR ρ U V ψ δ = hkR ρ U V ψ' δ := by
  unfold hkR
  exact finsum_congr fun c => by rw [h _ (c.out : U)⁻¹.2]

theorem mem_iso (ρ : Representation ℂ (Gv v a) M) (U : Subgroup (Gv v a)) (ψ : Gv v a → ℂ) (y : M)
    (h : ∀ u ∈ U, ρ u y = ψ u • y) : y ∈ Iso ρ U ψ := by
  unfold Iso
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro u hu
  simp [h u hu]
end loc
end LocallySymmetricDeRham.HeckeIsotypicMembership
end
end
section
open CategoryTheory groupCohomology ArithmeticGroupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocallySymmetricDeRham.DiesLiftCoefficients
variable {O A I 𝒢 Γ : Type} [CommRing O] [CommRing A] [Algebra O A] [Group 𝒢] [Group Γ]

theorem dies_coh_top_of_dies_coh_quotient {L : Level A 𝒢} (a : L.Act (MvPolynomial I A)) (ι : Γ →* 𝒢) (n : ℕ) (c : O)
    (hc : IsSMulRegular A (algebraMap O A c))
    (𝔪 : Ideal (MvPolynomial I A)) (hm : 𝔪.IsPrime) (hc𝔪 : algebraMap O (MvPolynomial I A) c ∈ 𝔪)
    (hf : Module.Finite O (RestrictScalars O (MvPolynomial I A) (coh a (⊤ : Ideal A) ι n)))
    (hd : LocalisationVanishes 𝔪 (coh a (A ⧸ Ideal.span {algebraMap O A c}) ι n)) : LocalisationVanishes 𝔪 (coh a (⊤ : Ideal A) ι n) := by
  let i : (⊤ : Ideal A) →ₗ[A] (⊤ : Ideal A) := (algebraMap O A c) • LinearMap.id
  let p : (⊤ : Ideal A) →ₗ[A] (A ⧸ Ideal.span {algebraMap O A c}) :=
    (Submodule.mkQ (Ideal.span {algebraMap O A c})).comp (Submodule.subtype ⊤)
  have h0 : ∀ x, p (i x) = 0 := fun x => by
    show Ideal.Quotient.mk _ (algebraMap O A c * x.1) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hi : Function.Injective i := fun x y e => Subtype.ext (hc (congrArg Subtype.val e))
  have hex : Function.Exact i p := fun x => by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
      exact ⟨⟨y, trivial⟩, Subtype.ext (by
        show algebraMap O A c * y = x.1
        rw [mul_comm]; exact hy)⟩
    · rintro ⟨y, rfl⟩
      exact h0 y
  have hp : Function.Surjective p := fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨⟨y, trivial⟩, rfl⟩
  have hse := FiniteLengthDevissage.coefficientShortComplex₃_exact a i p ι h0 hi hex hp
  have hsm : ∀ x, (StratumEmbeddingCup.fnHom a i ι).hom x = algebraMap O (MvPolynomial I A) c • x := fun x => by
    rw [IsScalarTower.algebraMap_apply O A (MvPolynomial I A), algebraMap_smul]
    exact Fn.ext (a := a) (N := (⊤ : Ideal A)) fun g => rfl
  have hq : ∀ x : coh a (⊤ : Ideal A) ι n, ((functor _ Γ n).map (StratumEmbeddingCup.fnHom a p ι)).hom x = 0 →
      ∃ y, x = algebraMap O (MvPolynomial I A) c • y := by
    intro x hx
    have hE := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (mapShortComplex₂_exact hse n)
    obtain ⟨y, hy⟩ := (hE x).1 hx
    exact ⟨y, hy.symm.trans (ModularityOverCMFields.CohomologyVanishingAdicLift.coh_smul _ _ (StratumEmbeddingCup.fnHom a i ι) hsm n y)⟩
  obtain ⟨t, ht, hk⟩ := hd
  letI : Module (MvPolynomial I A) (RestrictScalars O (MvPolynomial I A) (coh a (⊤ : Ideal A) ι n)) := RestrictScalars.moduleOrig O _ _
  have : IsScalarTower O (MvPolynomial I A) (RestrictScalars O (MvPolynomial I A) (coh a (⊤ : Ideal A) ι n)) :=
    RestrictScalars.isScalarTower O _ _
  exact ModularityOverCMFields.CohomologyVanishingAdicLift.cayleyHamilton_exists_not_mem_smul_eq_zero (R := O) (T := MvPolynomial I A)
    (H := RestrictScalars O (MvPolynomial I A) (coh a (⊤ : Ideal A) ι n)) c 𝔪 hm hc𝔪 t ht fun x => by
    have hx : ∃ y : coh a (⊤ : Ideal A) ι n, t • (show coh a (⊤ : Ideal A) ι n from x) = algebraMap O (MvPolynomial I A) c • y :=
      hq _ (by
        rw [map_smul]
        exact hk _)
    exact hx

end LocallySymmetricDeRham.DiesLiftCoefficients
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing
open AutomorphyLiftingStatement hiding Pl
set_option linter.style.haveILetI false
noncomputable section
namespace ModularityOverCMFields.ValuationRingReducedAlgebra

variable {l : ℕ} [Fact l.Prime]

theorem valRing (E : Cf l) : ValuationRing (OE E) where
  cond' a b := by
    by_cases hb : b = 0
    · exact ⟨0, Or.inl (by simp [hb])⟩
    have hb' : (b : Ql l) ≠ 0 := fun h => hb (Subtype.ext h)
    have hE : ((a : Ql l) / b) ∈ E := div_mem a.2.1 b.2.1
    rcases (Ol l).mem_or_inv_mem ((a : Ql l) / b) with h | h
    · refine ⟨⟨(a : Ql l) / b, hE, h⟩, Or.inr (Subtype.ext ?_)⟩
      change (b : Ql l) * ((a : Ql l) / b) = a
      field_simp
    · by_cases ha : a = 0
      · exact ⟨0, Or.inr (by simp [ha])⟩
      have ha' : (a : Ql l) ≠ 0 := fun h => ha (Subtype.ext h)
      have hE' : ((a : Ql l) / b)⁻¹ ∈ E := inv_mem hE
      refine ⟨⟨((a : Ql l) / b)⁻¹, hE', h⟩, Or.inl (Subtype.ext ?_)⟩
      change (a : Ql l) * ((a : Ql l) / b)⁻¹ = b
      field_simp

end ModularityOverCMFields.ValuationRingReducedAlgebra

namespace ArithmeticGroupCohomology

theorem cloAlg : PointSeparatedAlgebra := by
  intro l _ E T A X J _ _ x c θ M _ _ ρ _ hfin htf _ hθ hsep hall hinj hO hxc
  haveI := ModularityOverCMFields.ValuationRingReducedAlgebra.valRing E
  haveI : CharZero (OE E) := ⟨fun a b h => Nat.cast_injective (R := Ql l) (by simpa using congrArg Subtype.val h)⟩
  haveI : FaithfulSMul (OE E) (Ql l) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  letI : Algebra (OE E) (Ol l) :=
    (Subring.inclusion (T := (Ol l).toSubring) inf_le_right : OE E →+* Ol l).toAlgebra
  haveI : IsScalarTower (OE E) (Ol l) (Ql l) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.IsTorsionFree (OE E) A := Module.IsTorsionFree.of_smul_eq_zero fun r m h =>
    NoZeroSMulDivisors.eq_zero_or_eq_zero_of_smul_eq_zero h
  let θ' : J → A →ₐ[OE E] Ol l := fun j =>
    { θ j with commutes' := fun o => Subtype.ext (hθ j o) }
  have hall' : ∀ φ : A →ₐ[OE E] Ol l, ∃ j, φ = θ' j := by
    intro φ
    obtain ⟨j, hj⟩ := hall (φ : A →+* Ol l) fun o => congrArg Subtype.val (φ.commutes o)
    exact ⟨j, AlgHom.ext fun a => congrFun (congrArg DFunLike.coe hj) a⟩
  have key : ∀ (p : MvPolynomial X (OE E)) (y : M), ρ (MvPolynomial.aeval x p) y = MvPolynomial.aeval c p • y := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => intro y; simpa using hO a y
    | add p q hp hq =>
      intro y
      rw [map_add (MvPolynomial.aeval x), map_add ρ, map_add (MvPolynomial.aeval c), add_smul, ← hp y, ← hq y]
      rfl
    | mul_X p i hp => intro y; simp [hp, hxc, mul_smul, mul_comm]
  have rel : ∀ p : MvPolynomial X (OE E), MvPolynomial.aeval c p = 0 → MvPolynomial.aeval x p = 0 := by
    intro p hp
    apply hinj
    rw [map_zero]
    ext y
    rw [key, hp, zero_smul]
    rfl
  intro B _ u v hc Q hQ
  exact ModularityOverCMFields.ValuationRingReducedAlgebra.mvPolynomial_eval_eq_zero_of_points θ' hsep hall' x c rel u v hc Q hQ

end ArithmeticGroupCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.PrimaryModuleInverse

theorem invOn {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (𝔪 : Ideal T) (hp : 𝔪.IsPrime)
    (hk : ∀ t ∈ 𝔪, ∃ k : ℕ, ∀ y : M, t ^ k • y = 0) (hf : Finite (T ⧸ 𝔪)) (s : T) (hs : s ∉ 𝔪) :
    ∃ v : T, ∀ y : M, v • s • y = y := by
  have := hp
  have hfield : IsField (T ⧸ 𝔪) := Finite.isField_of_domain _
  have hne : Ideal.Quotient.mk 𝔪 s ≠ 0 := fun h => hs (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨b, hb⟩ := hfield.mul_inv_cancel hne
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective b
  have ha : 1 - s * u ∈ 𝔪 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hb, map_one, sub_self]
  obtain ⟨k, hk'⟩ := hk _ ha
  refine ⟨u * ∑ i ∈ Finset.range k, (1 - s * u) ^ i, fun y => ?_⟩
  have hg := mul_neg_geom_sum (1 - s * u) k
  have he : (u * ∑ i ∈ Finset.range k, (1 - s * u) ^ i) * s = 1 - (1 - s * u) ^ k := by
    rw [← hg]; ring
  rw [smul_smul, he, sub_smul, one_smul, hk' y, sub_zero]

end ModularityOverCMFields.PrimaryModuleInverse

theorem ArithmeticGroupCohomology.subQTor : ArithmeticGroupCohomology.SubQTor := by
  intro O T H HP M _ _ _ _ _ _ _ _ _ res 𝔪 ϖ hp _ hk hf hP hr ht
  obtain ⟨P, f, c, hsurj, hc⟩ := hP
  obtain ⟨t, htm, hres⟩ := hr c
  obtain ⟨t₂, ht₂, hkill⟩ := ht
  obtain ⟨v, hv⟩ := ModularityOverCMFields.PrimaryModuleInverse.invOn (M := M) 𝔪 hp hk hf t htm
  obtain ⟨v₂, hv₂⟩ := ModularityOverCMFields.PrimaryModuleInverse.invOn (M := M) 𝔪 hp hk hf t₂ ht₂
  let g : (P.comap res) →ₗ[T] M := f ∘ₗ (res.restrict (p := P.comap res) (q := P) (fun _ h => h))
  refine ⟨P.comap res, g, fun y => ?_, fun x hx ho => ?_⟩
  · obtain ⟨z, hz⟩ := hsurj (v • y)
    obtain ⟨h, hh⟩ := hres z.1 (hc z.1 z.2)
    have hmem : h ∈ P.comap res := by
      show res h ∈ P
      rw [hh]; exact P.smul_mem t z.2
    refine ⟨⟨h, hmem⟩, ?_⟩
    have h1 : res.restrict (p := P.comap res) (q := P) (fun _ h => h) ⟨h, hmem⟩ = t • z := 
      Subtype.ext hh
    have h2 : g ⟨h, hmem⟩ = t • v • y := by
      simp only [g, LinearMap.comp_apply, h1, map_smul, hz]
    rw [h2, smul_comm]
    exact hv y
  · have h0 : t₂ • (⟨x, hx⟩ : P.comap res) = 0 := Subtype.ext (hkill x ho)
    have h1 : t₂ • g ⟨x, hx⟩ = 0 := by rw [← map_smul, h0, map_zero]
    rw [← hv₂ (g ⟨x, hx⟩), h1, smul_zero]

end
end
