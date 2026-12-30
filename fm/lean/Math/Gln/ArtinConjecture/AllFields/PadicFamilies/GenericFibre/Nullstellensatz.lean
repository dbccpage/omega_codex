import Gln.ArtinConjecture.AllFields.PadicFamilies.GenericFibre.Points

set_option synthInstance.maxHeartbeats 200000
open PadicHodge IsLocalRing
open scoped TensorProduct Topology
noncomputable section
namespace ArtinAllFields.SL.RigidGenericFibre
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {A σ : Type} [CommRing A] [Algebra (OE E) A]
  [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] [Fintype σ]

namespace Aux

variable (E A) in
def toFn : A →+* Fn E A := (Algebra.TensorProduct.includeRight : A →ₐ[OE E] Fn E A).toRingHom

@[simp] theorem ev_toFn (x : Pts E A) (a : A) : ev x (toFn E A a) = x a := one_mul _

theorem toFn_algebraMap (o : OE E) : toFn E A (algebraMap _ _ o) = algebraMap (Qp p) _ o.val :=
  (Algebra.TensorProduct.includeRight : A →ₐ[OE E] Fn E A).commutes o

theorem tmul_eq (c : Qp p) (a : A) : (c ⊗ₜ a : Fn E A) = algebraMap _ _ c * toFn E A a := by
  change _ = (c ⊗ₜ[OE E] (1 : A)) * (1 ⊗ₜ a)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

@[elab_as_elim] theorem fn_induction {P : Fn E A → Prop} (c : Fn E A) (mul : ∀ (c : Qp p) a, P (algebraMap _ _ c * toFn E A a))
    (add : ∀ a b, P a → P b → P (a + b)) : P c := by
  simp only [← tmul_eq] at mul
  exact TensorProduct.induction_on c (by simpa only [TensorProduct.tmul_zero] using mul 0 0) mul add

theorem isUnit_p (T : Type) [CommRing T] [Algebra (Qp p) T] : IsUnit (p : T) := by
  simpa only [map_natCast] using (p_ne (p := p)).isUnit.map (algebraMap _ T)

theorem eventually_integral (c : Qp p) : ∀ᶠ k : ℕ in .atTop, ‖(p : Qp p) ^ k * c‖ ≤ 1 :=
  ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_p).mul_const c).norm.eventually_le_const (by simp)

theorem fn_integral (c : Fn E A) : ∀ᶠ k : ℕ in .atTop, (toFn E A).IsIntegralElem ((p : Fn E A) ^ k * c) := by
  induction c using fn_induction with
  | add a b ha hb => filter_upwards [ha, hb] with k ha hb; rw [mul_add]; exact ha.add _ hb
  | mul c a =>
    filter_upwards [eventually_integral c] with k h
    obtain ⟨q, monic, hq⟩ := LocalLiftingRing.integral_of_norm (E := E) h
    rw [← mul_assoc, ← map_natCast (algebraMap (Qp p) _), ← map_pow, ← map_mul]
    refine .mul _ ⟨_, monic.map ((algebraMap (OE E) A).comp (integerRingCopyEquiv E).toRingHom), ?_⟩ (RingHom.isIntegralElem_map _)
    rw [Polynomial.eval₂_map, show (toFn E A).comp ((algebraMap (OE E) A).comp (integerRingCopyEquiv E).toRingHom) =
      (algebraMap (Qp p) _).comp (algebraMap _ _) from RingHom.ext fun o => toFn_algebraMap _, ← Polynomial.hom_eval₂, hq, map_zero]

section
variable {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (u : IsUnit (p : T))
  (int : ∀ c, ∀ᶠ k : ℕ in .atTop, f.IsIntegralElem ((p : T) ^ k * c))
include u int

theorem exists_multiple (P : Ideal T) [P.IsPrime] {c : T} (hc : c ∉ P) : ∃ a, f a ∈ P ⊔ Ideal.span {c} ∧ f a ∉ P := by
  algebraize [f]
  obtain ⟨k, h⟩ := (int c).exists
  exact SetLike.exists_of_lt (Ideal.comap_lt_comap_of_integral_mem_sdiff (R := R) (I := P) le_sup_left
    ⟨Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)), mt (P.unit_mul_mem_iff_mem (u.pow k)).1 hc⟩ h)

theorem exists_dvd (dom : IsDomain T) {c : T} (hc : c ≠ 0) : ∃ a, a ≠ 0 ∧ c ∣ f a :=
  (exists_multiple f u int ⊥ hc).imp fun a h => ⟨fun e => h.2 (by simp [e]), Ideal.mem_span_singleton.1 (by simpa using h.1)⟩

theorem going_up (P : Ideal T) (q : Ideal R) [q.IsPrime] (le : P.comap f ≤ q) (hp : (p : R) ∉ q) :
    ∃ Q : Ideal T, Q.IsPrime ∧ P ≤ Q ∧ Q.comap f = q := by
  algebraize [f]
  have : IsLocalization.Away (p : integralClosure R T) T := .mk _ u
    (fun c => (int c).exists.imp fun k h => ⟨⟨_, h⟩, mul_comm _ _⟩) fun a b h => ⟨0, by rw [show a = b from Subtype.ext h]⟩
  obtain ⟨Q, PQ, hQ, rfl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q (P.comap (algebraMap (integralClosure R T) T)) le
  rw [Ideal.mem_comap, map_natCast] at hp
  obtain ⟨Q', e⟩ := (PrimeSpectrum.localization_away_comap_range T (p : integralClosure R T)).ge
    (show (⟨Q, hQ⟩ : PrimeSpectrum _) ∈ _ from hp)
  obtain rfl : Q'.1.comap _ = Q := congrArg (·.1) e
  refine ⟨Q'.1, Q'.2, fun c hc => ?_, rfl⟩
  obtain ⟨k, h⟩ := (int c).exists
  exact (Ideal.unit_mul_mem_iff_mem _ (u.pow k)).1 (@PQ ⟨_, h⟩ (P.mul_mem_left _ hc))

end

theorem exists_eq_const {K T : Type} [Field K] [IsAlgClosed K] [CommRing T] [Algebra K T] (P : Ideal T) [P.IsPrime] {c : T}
    {q : Polynomial K} (ne : q ≠ 0) (h : q.aeval c ∈ P) : ∃ u : K, c - algebraMap K T u ∈ P := by
  rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul, Polynomial.aeval_C,
    P.unit_mul_mem_iff_mem ((Polynomial.leadingCoeff_ne_zero.2 ne).isUnit.map _), map_multiset_prod,
    ‹P.IsPrime›.multiset_prod_mem_iff_exists_mem] at h
  simp only [Multiset.mem_map] at h
  obtain ⟨_, ⟨_, ⟨u, -, rfl⟩, rfl⟩, h⟩ := h
  exact ⟨u, by simpa using h⟩

theorem exists_hom {K T : Type} [Field K] [CommRing T] [Algebra K T] (P : Ideal T) [P.IsPrime]
    (h : ∀ c, ∃ u : K, c - algebraMap K T u ∈ P) : ∃ φ : T →ₐ[K] K, ∀ c, φ c = 0 ↔ c ∈ P := by
  have e : K ≃ₐ[K] T ⧸ P := .ofBijective (Algebra.ofId _ _)
    ⟨RingHom.injective _, Ideal.Quotient.mk_surjective.forall.2 fun c => (h c).imp fun u h => (Ideal.Quotient.eq.2 h).symm⟩
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K P), fun c => by simp [Ideal.Quotient.eq_zero_iff_mem]⟩

theorem ev_surjective (φ : Fn E A →ₐ[Qp p] Qp p) : ∃ x : Pts E A, ev x = φ := by
  refine ⟨⟨φ.toRingHom.comp (toFn E A), fun o => (congrArg φ (toFn_algebraMap o)).trans (φ.commutes _)⟩, AlgHom.ext fun c => ?_⟩
  induction c using fn_induction with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul c a => rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, ev_toFn]; rfl

theorem mem_of_fixed {t : Qp p} (h : ∀ γ : Qp p →ₐ[OE E] Qp p, γ t = t) : t ∈ E :=
  (InfiniteGalois.fixedField_fixingSubgroup E).le fun γ => h ⟨γ.1.toRingHom, fun o => γ.2 ⟨_, o.2.1⟩⟩

theorem eq_zero_of_conjugates {ι : Type} {b : ι → Qp p} (li : LinearIndependent (OE E) b) [Finite ι] (s : Finset ι) (t : ι → Qp p)
    (h : ∀ γ : Qp p →ₐ[OE E] Qp p, ∑ i ∈ s, b i * γ (t i) = 0) : ∀ i ∈ s, t i = 0 := by
  classical
  induction s using Finset.strongInduction generalizing t with | H s ih =>
  intro j hj
  by_contra ne
  have h' (γ : Qp p →ₐ[OE E] Qp p) : ∑ i ∈ s, b i * γ (t i / t j) = 0 := by
    simp only [map_div₀, ← mul_div_assoc, ← Finset.sum_div, h, zero_div]
  have mem (i) (hi : i ∈ s) : t i / t j ∈ E := mem_of_fixed fun δ => by
    obtain rfl | ij := eq_or_ne i j
    · rw [div_self ne, map_one]
    refine sub_eq_zero.1 (ih _ (Finset.erase_ssubset hj) (fun i => δ (t i / t j) - t i / t j) (fun γ => ?_) i (by simp [ij, hi]))
    rw [Finset.sum_erase _ (by simp [div_self ne])]
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ← γ.comp_apply, h', sub_self]
  obtain ⟨k, hk⟩ := (Filter.eventually_all.2 fun i => eventually_integral (t i / t j)).exists
  choose! o ho using fun i hi => (⟨⟨_, mul_mem (pow_mem (natCast_mem E p) k) (mem i hi), hk i⟩, rfl⟩ :
    ∃ o : OE E, o.val = (p : Qp p) ^ k * (t i / t j))
  have z := linearIndependent_iff'.1 li s o (by
    rw [← mul_zero ((p : Qp p) ^ k), ← h' (.id _ _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => show (o i).val * _ = _ by rw [ho i hi, AlgHom.id_apply]; ring) j hj
  exact mul_ne_zero (pow_ne_zero k p_ne) (div_ne_zero ne ne) ((ho j hj).symm.trans (congrArg Subtype.val z))

theorem exists_repr {R M N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
    [Module.IsTorsionFree R M] [AddCommGroup N] [Module R N] (c : M ⊗[R] N) :
    ∃ (n : ℕ) (b : Fin n → M) (a : Fin n → N), LinearIndependent R b ∧ c = ∑ i, b i ⊗ₜ a i := by
  obtain ⟨P, _, h⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite {c} (Set.finite_singleton c)
  obtain ⟨c, rfl⟩ := h rfl
  obtain ⟨a, rfl⟩ := TensorProduct.eq_repr_basis_left (Module.finBasis R P) c
  exact ⟨_, _, a, (Module.finBasis R P).linearIndependent.map' P.subtype P.ker_subtype, by simp [Finsupp.sum_fintype]⟩

variable (A) in
def teich (R : Type) [CommRing R] : Polynomial R := .X ^ Nat.card (ResidueField A) - .X

theorem teich_monic (R : Type) [CommRing R] [Nontrivial R] : (teich A R).Monic :=
  Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast Finite.one_lt_card)

theorem exists_teich (a : A) : ∃ t, a - t ∈ maximalIdeal A ∧ t ^ Nat.card (ResidueField A) = t := by
  have := Fintype.ofFinite (ResidueField A)
  obtain ⟨t, root, h⟩ := HenselianRing.is_henselian (I := maximalIdeal A) _ (teich_monic (A := A) A) a
    ((residue_eq_zero_iff _).1 (by simp [teich, FiniteField.pow_card]))
    (show IsUnit (residue A _) by simp [teich, Polynomial.derivative_X_pow])
  exact ⟨t, sub_mem_comm_iff.1 h, by simpa [teich, sub_eq_zero] using root⟩

theorem teich_const (P : Ideal (Fn E A)) (hP : P.IsPrime) {t : A} (h : t ^ Nat.card (ResidueField A) = t) {x y : Pts E A}
    (hx : ∀ c ∈ P, ev x c = 0) (hy : ∀ c ∈ P, ev y c = 0) : x t = y t := by
  obtain ⟨u, hu⟩ := exists_eq_const P (c := toFn E A t) (teich_monic (A := A) (Qp p)).ne_zero (by
    rw [teich, map_sub, map_pow, Polynomial.aeval_X, ← map_pow, h, sub_self]; exact P.zero_mem)
  simpa only [map_sub, ev_toFn, AlgHom.commutes, sub_left_inj] using (hx _ hu).trans (hy _ hu).symm

theorem bot_prime {T : Type} [CommRing T] (h : IsDomain T) : (⊥ : Ideal T).IsPrime := Ideal.isPrime_bot

theorem ev_bot (x : Pts E A) (c) (h : c ∈ (⊥ : Ideal (Fn E A))) : ev x c = 0 := by rw [Ideal.mem_bot.1 h, map_zero]

end Aux
open Aux

theorem mem_radical_iff {I : Ideal (Fn E A)} {c : Fn E A} :
    c ∈ I.radical ↔ ∀ x : Pts E A, (∀ b ∈ I, ev x b = 0) → ev x c = 0 := by
  refine ⟨fun ⟨n, h⟩ x hx => eq_zero_of_pow_eq_zero ((map_pow _ c n).symm.trans (hx _ h)), fun h => ?_⟩
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨le, hP⟩
  by_contra hc
  obtain ⟨a, mem, ha⟩ := exists_multiple (toFn E A) (isUnit_p _) fn_integral P hc
  obtain ⟨x, hx, ne⟩ := exists_pt E (P.comap (toFn E A))
    (fun h => hP.ne_top (P.eq_top_of_isUnit_mem h (by rw [map_natCast]; exact isUnit_p _))) (a := a) ha
  have := RingHom.ker_isPrime x
  obtain ⟨Q, hQ, PQ, e⟩ := going_up (toFn E A) (isUnit_p _) fn_integral P (RingHom.ker x) hx (by simpa using p_ne (p := p))
  obtain ⟨φ, hφ⟩ := exists_hom (K := Qp p) Q fun c => by
    induction c using fn_induction with
    | add a b ha hb => exact ha.elim fun u hu => hb.elim fun v hv => ⟨u + v, by rw [map_add, add_sub_add_comm]; exact Q.add_mem hu hv⟩
    | mul c a =>
      obtain ⟨q, q0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := OE E) (x a)
      rw [Polynomial.aeval_algHom_apply] at hq
      obtain ⟨u, hu⟩ := exists_eq_const Q (c := toFn E A a)
        ((Polynomial.map_ne_zero_iff (f := algebraMap (OE E) (Qp p)) Subtype.val_injective).2 q0) (by
          rw [← Polynomial.map_aeval_eq_aeval_map (φ := algebraMap (OE E) (Qp p)) (ψ := toFn E A) (RingHom.ext fun o => (toFn_algebraMap o).symm)]
          exact e.ge hq)
      exact ⟨c * u, by rw [map_mul, ← mul_sub]; exact Q.mul_mem_left _ hu⟩
  obtain ⟨y, rfl⟩ := ev_surjective φ
  exact ne (e.le (sup_le PQ ((Ideal.span_singleton_le_iff_mem _).2 ((hφ c).1 (h y fun b hb => (hφ b).2 (PQ (le hb))))) mem))

theorem Aux.exists_zero {I : Ideal (Fn E A)} (ne : I ≠ ⊤) : ∃ x : Pts E A, ∀ c ∈ I, ev x c = 0 := by_contra fun n =>
  ne (Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2 (mem_radical_iff.2 fun x h => (n ⟨x, h⟩).elim)))

theorem isMaximal_iff {I : Ideal (Fn E A)} : I.IsMaximal ↔ ∃ x : Pts E A, I = RingHom.ker (ev x) := 
  ⟨fun h => (exists_zero h.ne_top).imp fun _ le => h.eq_of_le (RingHom.ker_ne_top _) le,
    fun ⟨x, e⟩ => e ▸ RingHom.ker_isMaximal_of_surjective (ev x) fun c => ⟨_, (ev x).commutes c⟩⟩

theorem Formal.fn_eq_zero (X : Formal p) {c : X.Fn} (h : ∀ x : X.Pts, ev x c = 0) : c = 0 := by
  obtain ⟨n, b, a, li, rfl⟩ := exists_repr c
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [X.reduced (a i) fun x => eq_zero_of_conjugates li _ (x <| a ·) (fun γ => by simpa using h (γ.comp x)) i hi, TensorProduct.tmul_zero]

theorem Aux.fn_ext {X : Formal p} {a b : X.Fn} (h : ∀ x : X.Pts, ev x a = ev x b) : a = b :=
  sub_eq_zero.1 (X.fn_eq_zero fun x => by rw [map_sub, h, sub_self])

theorem Aux.toFn_injective (X : Formal p) : Function.Injective (toFn X.E X.A) := fun a b h =>
  X.eq_of_pts fun x => by rw [← ev_toFn, h, ev_toFn]

theorem Formal.Irred.isDomain {X : Formal p} (h : X.Irred) : IsDomain X.A := 
  have : IsDomain X.Fn := h
  (toFn_injective X).isDomain _

theorem Formal.Irred.exists_dvd {X : Formal p} (h : X.Irred) {c : X.Fn} (hc : c ≠ 0) : ∃ a : X.A, a ≠ 0 ∧ c ∣ 1 ⊗ₜ a := 
  Aux.exists_dvd (toFn X.E X.A) (isUnit_p _) fn_integral h hc

theorem Formal.Irred.split {X : Formal p} (h : X.Irred) : X.Split := fun a => by
  obtain ⟨t, mem, ht⟩ := exists_teich a
  obtain ⟨x⟩ := X.nonempty
  refine ⟨⟨x t, mem_of_fixed fun γ => teich_const ⊥ (bot_prime h) ht (ev_bot (γ.comp x)) (ev_bot x), norm_le_one x t⟩, ?_⟩
  rw [← norm_lt_one_iff x, map_sub] at mem ⊢
  rwa [x.commutes]

end ArtinAllFields.SL.RigidGenericFibre
