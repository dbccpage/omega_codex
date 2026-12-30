import Gln.ArtinConjecture.AllFields.PadicFamilies.GenericFibre.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty

set_option synthInstance.maxHeartbeats 200000
open PadicHodge IsLocalRing
open scoped TensorProduct Topology
noncomputable section
namespace ArtinAllFields.SL.RigidGenericFibre
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A σ : Type} [CommRing A] [Algebra (OE E) A]
  [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Fintype σ]

namespace Aux

scoped instance pid : IsPrincipalIdealRing (OE E) :=
  have : ValuationRing (OE E) := ValuationRing.iff_dvd_total.2 ⟨fun a b => by
    obtain rfl | ha := eq_or_ne a 0
    · exact .inr (dvd_zero _)
    obtain rfl | hb := eq_or_ne b 0
    · exact .inl (dvd_zero _)
    exact (le_total _ _).imp (dvd_of_norm fun h => ha (Subtype.ext h)) (dvd_of_norm fun h => hb (Subtype.ext h))⟩
  inferInstance

scoped instance algebraic : Algebra.IsAlgebraic (OE E) (Qp p) :=
  have : Algebra.IsAlgebraic ℤ_[p] (Qp p) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ_[p])).2 inferInstance
  .extendScalars (R := ℤ_[p]) fun _ _ h => Subtype.ext ((algebraMap ℚ_[p] (Qp p)).injective (congrArg Subtype.val h))

theorem dvd_pow {a o : OE E} (ha : a ≠ 0) (h : ‖o.val‖ < 1) : ∃ k : ℕ, a ∣ o ^ k :=
  have ha : a.val ≠ 0 := fun h => ha (Subtype.ext h)
  (exists_pow_lt_of_lt_one (norm_pos_iff.2 ha) h).imp fun k h => dvd_of_norm ha (by simpa using h.le)

omit [Algebra (OE E) A] in
theorem norm_lt_aux (i : LocalLiftingRing.OE E →+* A) (x : A →+* Qp p) (e : ∀ o, x (i o) = o.val) {a : A} (h : a ∈ maximalIdeal A) : ‖x a‖ < 1 :=
  letI := i.toAlgebra
  LocalLiftingRing.pt_lt (E := E) ⟨x, e⟩ h

theorem norm_lt (x : Pts E A) {a : A} (h : a ∈ maximalIdeal A) : ‖x a‖ < 1 :=
  norm_lt_aux ((algebraMap (OE E) A).comp (integerRingCopyEquiv E).toRingHom) x.toRingHom (fun o => x.commutes (integerRingCopyEquiv E o)) h

theorem norm_unit (x : Pts E A) {a : A} (h : a ∉ maximalIdeal A) : ‖x a‖ = 1 := by
  have := Fintype.ofFinite (ResidueField A)
  have lt := norm_lt x (a := a ^ (Fintype.card (ResidueField A) - 1) - 1) (by
    rw [← residue_eq_zero_iff] at h ⊢
    rw [map_sub, map_pow, map_one, FiniteField.pow_card_sub_one_eq_one _ h, sub_self])
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (lt.trans_eq (norm_one (α := Qp p)).symm).ne
  rw [norm_one, max_eq_right lt.le, map_sub, map_one, sub_add_cancel, map_pow, norm_pow] at e
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)).1 e

theorem finite_residue {B : Type} [CommRing B] [IsLocalRing B] (f : A →+* B) (h : f.Finite) : Finite (ResidueField B) := by
  have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f h.to_isIntegral (maximalIdeal B)
  have loc : IsLocalHom f := ⟨fun a u => by_contra fun n => (eq_maximalIdeal this).ge n u⟩
  algebraize [f]
  have : IsLocalHom (algebraMap A B) := loc
  exact ResidueField.finite_of_finite (R := A) inferInstance

end Aux
open Aux

theorem norm_lt_one_iff (x : Pts E A) {a : A} : ‖x a‖ < 1 ↔ a ∈ maximalIdeal A := 
  ⟨fun h => by_contra fun n => h.ne (norm_unit x n), norm_lt x⟩

theorem norm_le_one (x : Pts E A) (a : A) : ‖x a‖ ≤ 1 := (em (a ∈ maximalIdeal A)).elim (norm_lt x · |>.le) (norm_unit x · |>.le)

theorem algebraMap_mem_iff {o : OE E} : algebraMap _ A o ∈ maximalIdeal A ↔ ‖o.val‖ < 1 := by
  refine ⟨fun h => mem_maximalIdeal_integers_iff_norm_lt_one.1 fun u => h (u.map _), fun h => ?_⟩
  have := Fintype.ofFinite (ResidueField A)
  obtain ⟨k, d⟩ := Aux.dvd_pow (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := ResidueField A))) h
  have := map_dvd ((residue A).comp (algebraMap (OE E) A)) d
  rw [map_natCast, FiniteField.cast_card_eq_zero, zero_dvd_iff, map_pow] at this
  exact (residue_eq_zero_iff _).1 (eq_zero_of_pow_eq_zero this)

namespace Aux

variable (E) in
include E in
theorem p_mem : (p : A) ∈ maximalIdeal A := by simpa only [map_natCast] using (algebraMap_mem_iff (A := A) (o := (p : OE E))).2 norm_p

theorem algebraMap_mem {P : Ideal A} (hP : P.IsPrime) (hp : (p : A) ∈ P) {o : OE E} (h : ‖o.val‖ < 1) : algebraMap _ A o ∈ P := by
  obtain ⟨k, d⟩ := Aux.dvd_pow (Nat.cast_ne_zero.2 (NeZero.ne p)) h
  exact hP.mem_of_pow_mem k (P.mem_of_dvd (by simpa only [map_natCast, map_pow] using map_dvd (algebraMap _ A) d) hp)

def below (x : Pts E A) {c : ℝ} (h : 0 < c) : Ideal A where
  carrier := {a | ‖x a‖ < c}
  zero_mem' := by simpa
  add_mem' {a b} ha hb := show ‖x (a + b)‖ < c by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  smul_mem' a b hb := show ‖x (a * b)‖ < c by
    rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one x a)).trans_lt hb

theorem finite_of_complete {R : Type} [CommRing R] [Algebra R A] (I : Ideal R) [IsAdicComplete I R]
    (le : I.map (algebraMap R A) ≤ maximalIdeal A)
    (h : ∀ P : Ideal A, P.IsPrime → (∀ r ∈ I, algebraMap R A r ∈ P) → P = maximalIdeal A) : Module.Finite R A := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal A) (J := I.map (algebraMap R A)) (by
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P hP => (h P hP.2 fun r hr => hP.1 (Ideal.mem_map_of_mem _ hr)).ge) (Ideal.fg_of_isNoetherianRing _)
  have : Finite (A ⧸ maximalIdeal A) := ‹Finite (ResidueField A)›
  have := Ideal.finite_quotient_pow (maximalIdeal A).fg_of_isNoetherianRing k
  have : IsHausdorff I A := .of_map le
  have fg := Submodule.fg_span (R := R) (Set.finite_range fun a : A ⧸ maximalIdeal A ^ k => a.out)
  refine ⟨ArtinSoluble.CA.eq_top_of_complete I fg (eq_top_iff.2 fun a _ => ?_) ▸ fg⟩
  rw [Ideal.smul_top_eq_map, ← add_sub_cancel (Ideal.Quotient.mk (maximalIdeal A ^ k) a).out a]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, rfl⟩) (hk (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _).symm))

variable (E) in
theorem finite_quotient (P : Ideal A) [P.IsPrime] {a : A} (ha : p * a ∉ P) (h : ∀ Q : Ideal A, Q.IsPrime → P < Q → p * a ∈ Q) :
    Module.Finite (OE E) (A ⧸ P) := by
  have := ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have := finite_residue (Ideal.Quotient.mk P) (.of_surjective _ Ideal.Quotient.mk_surjective)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast] at ha
  refine finite_of_complete (maximalIdeal (OE E)) (Ideal.map_le_iff_le_comap.2 fun o h => algebraMap_mem_iff.2 (mem_maximalIdeal_integers_iff_norm_lt_one.1 h))
    fun Q _ le => LocalLiftingRing.A.one_prime ha (Ideal.mul_mem_right _ _ (p_mem E)) (fun Q hQ ne => ?_) Q ?_
  · have lt := (Ideal.orderEmbeddingOfSurjective _ (Ideal.Quotient.mk_surjective (I := P))).strictMono ne.bot_lt
    simpa only [Ideal.mem_comap, map_mul, map_natCast] using h _ (hQ.comap (Ideal.Quotient.mk P)) (Ideal.mk_ker.ge.trans_lt lt)
  · rintro rfl
    exact left_ne_zero_of_mul ha (by simpa only [map_natCast, Ideal.mem_bot] using le p (mem_maximalIdeal_integers_iff_norm_lt_one.2 norm_p))

theorem exists_embedding (R B K : Type) [CommRing R] [IsDomain R] [CommRing B] [IsDomain B] [Field K] [IsAlgClosed K] [Algebra R B]
    [Algebra R K] [Algebra.IsIntegral R B] (hB : Function.Injective (algebraMap R B)) (hK : Function.Injective (algebraMap R K)) :
    ∃ y : B →ₐ[R] K, ∀ b, y b = 0 → b = 0 := by
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 hB
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 hK
  have y : B →ₐ[R] K := IsAlgClosed.lift
  exact ⟨y, fun b h => (Ideal.eq_bot_of_comap_eq_bot (R := R) (I := RingHom.ker y) (by ext; simp)).le h⟩

theorem exists_above {R B K : Type} [CommRing R] [CommRing B] [Field K] [IsAlgClosed K] (f : R →+* B) (fin : f.Finite)
    (inj : Function.Injective f) (v : R →+* K) : ∃ y : B →+* K, ∀ r, y (f r) = v r := by
  algebraize [f]
  have := RingHom.ker_isPrime v
  obtain ⟨Q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker v) (⊥ : Ideal B) (Ideal.comap_bot_le_of_injective _ inj)
  let := (Ideal.Quotient.lift (Q.comap (algebraMap R B)) v fun _ h => e.le h).toAlgebra
  obtain ⟨y, -⟩ := exists_embedding (R ⧸ Q.comap (algebraMap R B)) (B ⧸ Q) K Ideal.algebraMap_quotient_injective
    (RingHom.lift_injective_of_ker_le_ideal _ (fun _ h => e.le h) e.ge)
  exact ⟨y.toRingHom.comp (Ideal.Quotient.mk Q), fun r => y.commutes (Ideal.Quotient.mk _ r)⟩

end Aux

theorem exists_bound (x : Pts E A) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ n : ℕ, ∀ a ∈ maximalIdeal A ^ n, ‖x a‖ ≤ c ^ n := by
  obtain ⟨s, hs⟩ := (maximalIdeal A).fg_of_isNoetherianRing
  obtain ⟨c, lt, pos, h⟩ := ((lt_mem_nhds one_pos).and
    (s.eventually_all.2 fun a ha => lt_mem_nhds (norm_lt x (hs.le (Ideal.subset_span ha))))).exists_lt
  have le : maximalIdeal A ≤ below x pos := hs.ge.trans (Ideal.span_le.2 h)
  refine ⟨c, pos, lt, fun n => ?_⟩
  induction n with
  | zero => exact fun a _ => (norm_le_one x a).trans (pow_zero _).ge
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine fun a ha => Submodule.mul_induction_on ha (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [map_mul, norm_mul]; exact mul_le_mul (ih a ha) (le_of_lt (le hb)) (norm_nonneg _) (by positivity)
    · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem tendsto_of_adic (x : Pts E A) {T : Type} {l : Filter T} {f : T → A} {a : A}
    (h : ∀ n : ℕ, ∀ᶠ t in l, f t - a ∈ maximalIdeal A ^ n) : l.Tendsto (fun t => x (f t)) (𝓝 (x a)) := by
  obtain ⟨c, -, lt, hc⟩ := exists_bound x
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε lt
  exact (h n).mono fun t h => by rw [dist_eq_norm, ← map_sub]; exact (hc n _ h).trans_lt hn

theorem Formal.adic_of_tendsto (X : Formal p) {T : Type} {l : Filter T} {f : T → X.A} {a : X.A}
    (h : ∀ x : X.Pts, l.Tendsto (fun t => x (f t)) (𝓝 (x a))) (n : ℕ) : ∀ᶠ t in l, f t - a ∈ maximalIdeal X.A ^ n := by
  obtain ⟨s, hs⟩ := ArtinSoluble.CA.chevalley (fun s : Finset (X.Pts × {c : ℝ // 0 < c}) => s.inf fun i => below i.1 i.2.2)
    (Antitone.directed_ge fun _ _ => Finset.inf_mono) (eq_bot_iff.2 fun a ha => X.reduced a fun x => by_contra fun ne => by
      have := Ideal.mem_iInf.1 ha {(x, ⟨_, norm_pos_iff.2 ne⟩)}
      rw [Finset.inf_singleton] at this
      exact lt_irrefl ‖x a‖ this) n
  refine (s.eventually_all.2 fun i _ => Metric.tendsto_nhds.1 (h i.1) _ i.2.2).mono fun t h => hs (Submodule.mem_finsetInf.2 fun i hi => ?_)
  have := h i hi
  rwa [dist_eq_norm, ← map_sub] at this

theorem exists_field (x : Pts E A) : ∃ E' : PadicCoeffField p, FiniteDimensional ℚ_[p] E' ∧ E ≤ E' ∧ ∀ a, x a ∈ E' := by
  have := RingHom.ker_isPrime x
  have := finite_quotient E (RingHom.ker x) (a := 1) (by simpa using p_ne (p := p)) fun Q hQ lt => by
    obtain ⟨a, ha, ne⟩ := SetLike.exists_of_lt lt
    obtain ⟨q, q0, hq⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := OE E) (x a)).exists_nonzero_coeff_and_aeval_eq_zero
      (mem_nonZeroDivisors_of_ne_zero ne)
    rw [Polynomial.aeval_algHom_apply] at hq
    have mem := lt.le hq
    rw [← q.divX_mul_X_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Q.add_mem_iff_right (Q.mul_mem_left _ ha)] at mem
    obtain ⟨k, d⟩ := Aux.dvd_pow (o := (p : OE E)) q0 norm_p
    exact hQ.mem_of_pow_mem k (by simpa using Q.mem_of_dvd (map_dvd (algebraMap _ A) d) mem)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := OE E) (M := A ⧸ RingHom.ker x)
  let C : PadicCoeffField p := .adjoin _ (Set.range fun i => Ideal.kerLiftAlg x (s i))
  have : FiniteDimensional ℚ_[p] C := IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  refine ⟨E ⊔ C, inferInstance, le_sup_left, fun a => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.mem_top (x := Ideal.Quotient.mk _ a)))
  rw [← Ideal.kerLiftAlg_mk x, ← hc, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul]
  exact (E ⊔ C).mul_mem (le_sup_left (a := E) (c i).2.1) (le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))

variable (E) in
theorem exists_pt (P : Ideal A) [P.IsPrime] (hp : (p : A) ∉ P) {a : A} (ha : a ∉ P) :
    ∃ x : Pts E A, (∀ b ∈ P, x b = 0) ∧ x a ≠ 0 := by
  obtain ⟨Q, ⟨hQ, le, ne⟩, max⟩ := set_has_maximal_iff_noetherian.2 ‹IsNoetherianRing A› {Q : Ideal A | Q.IsPrime ∧ P ≤ Q ∧ p * a ∉ Q}
    ⟨P, ‹_›, le_rfl, fun h => (‹P.IsPrime›.mem_or_mem h).elim hp ha⟩
  have := finite_quotient E Q ne fun Q' h lt => by_contra fun n => max Q' ⟨h, le.trans lt.le, n⟩ lt
  obtain ⟨y, hy⟩ := exists_embedding (OE E) (A ⧸ Q) (Qp p) ((injective_iff_map_eq_zero _).2 fun o h => by_contra fun o0 => by
    obtain ⟨k, d⟩ := Aux.dvd_pow (o := (p : OE E)) o0 norm_p
    exact ne (Ideal.mul_mem_right _ Q (hQ.mem_of_pow_mem k (by
      simpa using Ideal.mem_of_dvd Q (map_dvd (algebraMap _ A) d) (Ideal.Quotient.eq_zero_iff_mem.1 h))))) Subtype.val_injective
  exact ⟨y.comp (Ideal.Quotient.mkₐ _ Q), fun b h => (congrArg y (Ideal.Quotient.eq_zero_iff_mem.2 (le h))).trans (map_zero y),
    fun h => ne (Ideal.mul_mem_left Q _ (Ideal.Quotient.eq_zero_iff_mem.1 (hy _ h)))⟩

theorem dvd_pow_of_ne_zero {a : A} (h : ∀ x : Pts E A, x a ≠ 0) : ∃ k : ℕ, a ∣ (p : A) ^ k := by
  suffices (p : A) ∈ (Ideal.span {a}).radical from this.imp fun _ => Ideal.mem_span_singleton.1
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨le, _⟩
  by_contra hp
  obtain ⟨x, hx, -⟩ := exists_pt E P hp hp
  exact h x (hx a (le (Ideal.mem_span_singleton_self a)))

variable (E) in
abbrev Formal.point : Formal p := { E := E, A := OE E, reduced := fun _ h => Subtype.ext (h (Algebra.ofId _ _)) }

theorem Formal.irred_point : (Formal.point E).Irred :=
  (Algebra.TensorProduct.rid (OE E) (OE E) (Qp p)).toMulEquiv.isDomain

def van (Z : Set (Pts E A)) : Ideal A := ⨅ x ∈ Z, RingHom.ker x

theorem mem_van {Z : Set (Pts E A)} {a : A} : a ∈ van Z ↔ ∀ x ∈ Z, x a = 0 := by simp [van]

abbrev Formal.closure {Z : Set (Pts E A)} (ne : Z.Nonempty) : Formal p :=
  haveI : Nontrivial (A ⧸ van Z) := Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one _).2 fun h =>
    ne.elim fun x hx => by simpa using mem_van.1 h x hx)
  haveI := ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk (van Z)) Ideal.Quotient.mk_surjective
  haveI := IsLocalHom.of_surjective (algebraMap A (A ⧸ van Z)) Ideal.Quotient.mk_surjective
  { E := E, A := A ⧸ van Z
    finiteResidue := ResidueField.finite_of_finite (R := A) inferInstance
    reduced := Ideal.Quotient.mk_surjective.forall.2 fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 (mem_van.2 fun x hx =>
      h (Ideal.Quotient.liftₐ _ x fun _ hb => mem_van.1 hb x hx)) }

def Hom.closure {Z : Set (Pts E A)} (ne : Z.Nonempty) : Hom (.closure ne) E A := ⟨le_rfl, Ideal.Quotient.mk _, fun _ => rfl⟩

theorem Hom.closure_injective {Z : Set (Pts E A)} (ne : Z.Nonempty) : Function.Injective (closure ne).pts :=
  fun _ _ h => Ideal.Quotient.algHom_ext _ h

theorem Hom.closure_range {Z : Set (Pts E A)} (ne : Z.Nonempty) (x : Pts E A) :
    (∃ y, (closure ne).pts y = x) ↔ ∀ a, (∀ z ∈ Z, z a = 0) → x a = 0 :=
  ⟨fun ⟨y, h⟩ _ ha => h ▸ (congrArg y (Ideal.Quotient.eq_zero_iff_mem.2 (mem_van.2 ha))).trans (map_zero y),
    fun h => ⟨Ideal.Quotient.liftₐ _ x fun a ha => h a (mem_van.1 ha), rfl⟩⟩

end ArtinAllFields.SL.RigidGenericFibre
