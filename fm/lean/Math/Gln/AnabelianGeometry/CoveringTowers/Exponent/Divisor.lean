import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Characters

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exponent

open Iwasawa IsFree IsLocalRing

variable (p : ℕ) [hp : Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T] (z : T)

def equation : Iwasawa p T := ∑ i ∈ .range p, of p z ^ i

abbrev DivisorRing := Iwasawa p T ⧸ Ideal.span {equation p z}

structure Point where
  char : T →* PadicAlgCl p
  isOpen : IsOpen (char.ker : Set T)
  primitive : IsPrimitiveRoot (char z) p

variable {p z}

theorem Point.ne_one (χ : Point p z) : χ.char ≠ 1 := fun h =>
  χ.primitive.ne_one hp.out.one_lt (by simp [h])

def Point.value (χ : Point p z) : DivisorRing p z →+* PadicAlgCl p :=
  Ideal.Quotient.lift _ (eval p χ.char χ.isOpen).toRingHom fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [equation, eval_of, χ.primitive.geom_sum_eq_zero hp.out.one_lt]

@[simp]
theorem Point.value_mk (χ : Point p z) (a : Iwasawa p T) :
    χ.value (Ideal.Quotient.mk _ a) = eval p χ.char χ.isOpen a := rfl

def Point.comp (χ : Point p z) {σ : T →ₜ* T} (hσ : σ z = z) : Point p z :=
  ⟨χ.char.comp σ.toMonoidHom, isOpen_ker_comp χ.isOpen σ, by
    change IsPrimitiveRoot (χ.char (σ z)) p
    rw [hσ]
    exact χ.primitive⟩

variable [IsFree p T]

instance instIsRegularLocalRingDivisorRing : IsRegularLocalRing (DivisorRing p z) := by
  have ha : augmentation p T (equation p z) = p := by simp [equation, augmentation_of]
  refine RegularLocal.quotient_span_singleton (mem_maximalIdeal_iff_dvd.2 ha.symm.dvd) fun h => ?_
  have : (p : ℤ_[p]) * p ∣ augmentation p T (equation p z) := by
    rw [sq] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [map_mul]
      exact mul_dvd_mul (mem_maximalIdeal_iff_dvd.1 ha) (mem_maximalIdeal_iff_dvd.1 hb)
    · rw [map_add]
      exact ha.add hb
  exact PadicInt.p_nonunit (PadicInt.irreducible_p.squarefree _ (this.trans ha.dvd))

instance instIsDomainDivisorRing : IsDomain (DivisorRing p z) := RegularLocal.isDomain _

instance instUniqueFactorizationMonoidDivisorRing : UniqueFactorizationMonoid (DivisorRing p z) := RegularLocal.uniqueFactorizationMonoid _

theorem apply_powerMap {χ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T)) {x : T}
    (hx : χ x ^ p = 1) {m : ℤ_[p]} {n : ℕ} (h : (p : ℤ_[p]) ∣ m - n) : χ (powerMap m x) = χ x ^ n := by
  have := isTopologicalGroup p T
  obtain ⟨t, ht⟩ := h
  have h1 : χ (powerMap t (x ^ p)) = 1 :=
    powerMap_mem (χ.ker.isClosed_of_isOpen hχ) t (by rwa [MonoidHom.mem_ker, map_pow])
  rw [sub_eq_iff_eq_add.1 ht, powerMap_add, mul_comm _ t, powerMap_mul, powerMap_natCast,
    powerMap_natCast, map_mul, h1, one_mul, map_pow]

theorem Point.apply_powerMap_eq_one_iff (χ : Point p z) {m : ℤ_[p]} :
    χ.char (powerMap m z) = 1 ↔ (p : ℤ_[p]) ∣ m := by
  have h := m.sub_zmodRepr_mem
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  rw [apply_powerMap χ.isOpen χ.primitive.pow_eq_one h, χ.primitive.pow_eq_one_iff_dvd,
    dvd_iff_dvd_of_dvd_sub h, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff]

def Point.pow (χ : Point p z) (m : ℤ_[p]ˣ) : Point p z where
  char := χ.char.comp (powerMap m.1).toMonoidHom
  isOpen := isOpen_ker_comp χ.isOpen _
  primitive := by
    refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime ?_ fun h => ?_)
    · change χ.char (powerMap m.1 z) ^ p = 1
      rw [← map_pow, ← powerMap_natCast (p := p), ← powerMap_mul, χ.apply_powerMap_eq_one_iff]
      exact dvd_mul_right _ _
    · exact PadicInt.p_nonunit (isUnit_of_dvd_unit (χ.apply_powerMap_eq_one_iff.1 h) m.isUnit)

theorem eq_zero_of_forall_value (hz : z ≠ 1) (a : DivisorRing p z)
    (h : ∀ χ : Point p z, χ.value a = 0) : a = 0 := by
  obtain ⟨_, _, _⟩ := profinite p T
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hz' : of p z - 1 ≠ 0 := fun h => hz (of_injective (p := p) (by simpa [sub_eq_zero] using h))
  rw [Ideal.Quotient.eq_zero_iff_dvd, ← mul_dvd_mul_iff_right hz', equation, geom_sum_mul,
    ← map_pow, ← Ideal.mem_span_singleton]
  let C := (Subgroup.closure {z ^ p}).topologicalClosure
  have : IsClosed (C : Set T) := Subgroup.isClosed_topologicalClosure _
  let q : T →ₜ* T ⧸ C := ⟨QuotientGroup.mk' C, QuotientGroup.continuous_mk⟩
  have hq : q (z ^ p) = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.le_topologicalClosure _ (Subgroup.mem_closure_singleton_self _))
  have := Profinite.totallyDisconnectedSpace_quotient C this
  refine ker_map_le q (isClosed_ideal _) (fun x hx => of_sub_one_mem_of_mem_closure
    (s := {z ^ p}) (isClosed_ideal _) (by rintro _ rfl; exact Ideal.mem_span_singleton_self _)
      ((QuotientGroup.eq_one_iff x).1 hx)) (ext_eval (b := 0) fun χ hχ => ?_)
  change eval p χ hχ (map p q _) = _
  rw [eval_map, map_zero, map_mul, map_sub, eval_of, map_one, mul_eq_zero, sub_eq_zero,
    or_iff_not_imp_right]
  refine fun h1 => h ⟨_, isOpen_ker_comp hχ q, IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime ?_ h1)⟩
  rw [← map_pow]
  exact (congrArg χ hq).trans χ.map_one

theorem apply_eq_of_associated {σ : T →ₜ* T} (hσ : σ z = z) (χ₁ : Point p z)
    (h₁ : ∀ x, χ₁.char (σ x) = χ₁.char x) {a b : DivisorRing p z} (hb : b ≠ 0) (h : Associated b a)
    {u v : T} (hu : ∀ χ : Point p z, (χ.comp hσ).value a = χ.char u * χ.value a)
    (hv : ∀ χ : Point p z, (χ.comp hσ).value b = χ.char v * χ.value b) : χ₁.char u = χ₁.char v := by
  have hz : z ≠ 1 := fun h => χ₁.primitive.ne_one hp.out.one_lt (by simp [h])
  obtain ⟨l, rfl⟩ := h
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective l.1
  have hσc (χ : Point p z) : eval p χ.char χ.isOpen (map p σ c) = (χ.comp hσ).value l := by
    rw [← hc]
    exact eval_map ..
  have := eq_zero_of_forall_value hz (b * Ideal.Quotient.mk _ (of p u * c - of p v * map p σ c))
    fun χ => by
      have := hu χ
      rw [map_mul, map_mul, hv, ← hσc, ← hc, χ.value_mk] at this
      simp only [map_mul, map_sub, χ.value_mk, eval_of]
      linear_combination -this
  have := congrArg χ₁.value ((mul_eq_zero.1 this).resolve_left hb)
  simp only [map_mul, map_sub, χ₁.value_mk, eval_of, eval_map_of_eq χ₁.isOpen χ₁.isOpen h₁, map_zero,
    sub_eq_zero] at this
  exact mul_right_cancel₀ (by rw [← χ₁.value_mk, hc]; exact (l.isUnit.map _).ne_zero) this

end MainClauses.AnabelianReciprocity.Tower.Exponent
