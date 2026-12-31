import Gln.ForMathlib.NumberTheory.ClassFieldTheory.CongruenceSubgroups
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.IdealGroup

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

def IsTotallyPositive (x : K) : Prop := ∀ φ : K →+* ℝ, 0 < φ x

example : IsTotallyPositive (2 : ℚ) ∧ ¬ IsTotallyPositive (-1 : ℚ) :=
  ⟨fun φ => by simp, fun h => by simpa using (h (Rat.castHom ℝ)).not_gt⟩

def coprimeIdeals (m : Ideal (𝓞 K)) : Subgroup (IdealGroup K) := Subgroup.closure {d | ∃ v : NonzeroPrime K, ¬ v.asIdeal ∣ m ∧ d = ofPrime v}

def rayIdeals (m : Ideal (𝓞 K)) : Subgroup (IdealGroup K) :=
  Subgroup.closure {d | ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ IsTotallyPositive (a : K) ∧ d = principalIdeal (a : K)}

def IsRayCharacter (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ) : Prop := rayIdeals m ≤ (idealLift χ).ker

def CongOneMod (m : Ideal (𝓞 K)) (x : K) : Prop :=
  ∀ v : NonzeroPrime K, v.asIdeal ∣ m →
    v.valuation K (x - 1) ≤ WithZero.exp (-((emultiplicity v.asIdeal m).untopD 1 : ℕ) : ℤ)

theorem congOneMod_iff_multiplicity {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (x : K) : CongOneMod m x ↔ ∀ v : NonzeroPrime K, v.asIdeal ∣ m →
    v.valuation K (x - 1) ≤ WithZero.exp (-(multiplicity v.asIdeal m : ℤ)) := by
  simp only [CongOneMod, untopD_emultiplicity_eq_multiplicity _ hm]

def rayElements (m : Ideal (𝓞 K)) : Subgroup Kˣ := Subgroup.closure {x | CongOneMod m (x : K) ∧ IsTotallyPositive (x : K)}

def coprimeElements (m : Ideal (𝓞 K)) : Subgroup Kˣ where
  carrier := Set.unit {v : NonzeroPrime K | ¬ v.asIdeal ∣ m} K
  mul_mem' := mul_mem
  one_mem' := one_mem _
  inv_mem' := inv_mem

def sUnits (m : Ideal (𝓞 K)) : Subgroup Kˣ where
  carrier := Set.unit {v : NonzeroPrime K | v.asIdeal ∣ m} K
  mul_mem' := mul_mem
  one_mem' := one_mem _
  inv_mem' := inv_mem

def dropPrimes (m : Ideal (𝓞 K)) : IdealGroup K →* IdealGroup K := idealLift fun v => if v.asIdeal ∣ m then 1 else ofPrime v

theorem mem_coprimeIdeals (m : Ideal (𝓞 K)) (d : IdealGroup K) :
    d ∈ coprimeIdeals m ↔ ∀ v : NonzeroPrime K, v.asIdeal ∣ m → ord v d = 0 := by
  refine ⟨fun hd v hv => (Subgroup.closure_le (ordHom v).ker).2 ?_ hd,
    fun h => mem_closure_ofPrime_of_ord _ d fun v hv hvm => hv (h v hvm)⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (ord_ofPrime v w).trans (if_neg fun h : v = w => hw (h ▸ hv))

example : coprimeIdeals (⊤ : Ideal (𝓞 K)) = ⊤ :=
  eq_top_iff.2 fun d _ => (mem_coprimeIdeals _ d).2 fun v hv => (v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd hv))).elim

theorem congOneMod_span_singleton_iff (g : 𝓞 K) (hg : g ≠ 0) (x : K) : CongOneMod (Ideal.span {g}) x ↔
    ∀ v : NonzeroPrime K, v.asIdeal ∣ Ideal.span {g} → v.valuation K (x - 1) ≤ v.valuation K (g : K) := by
  simp only [congOneMod_iff_multiplicity (Ideal.span_singleton_eq_bot.not.2 hg), valuation_coe_eq_exp_neg_multiplicity _ hg]

theorem map_eq_of_mem_coprimeIdeals {A : Type} [CommGroup A] (f g : IdealGroup K →* A) (m : Ideal (𝓞 K))
    (h : ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → f (ofPrime v) = g (ofPrime v)) : ∀ d ∈ coprimeIdeals m, f d = g d := fun d hd =>
  MonoidHom.eqOn_closure (f := f) (g := g) (by rintro _ ⟨v, hv, rfl⟩; exact h v hv) hd

theorem ofPrime_mem_coprimeIdeals (m : Ideal (𝓞 K)) (v : NonzeroPrime K) (hv : ¬ v.asIdeal ∣ m) : ofPrime v ∈ coprimeIdeals m :=
  Subgroup.subset_closure ⟨v, hv, rfl⟩

theorem CongOneMod.valuation_eq_one {m : Ideal (𝓞 K)} {x : K} (hx : CongOneMod m x) {v : NonzeroPrime K}
    (hv : v.asIdeal ∣ m) : v.valuation K x = 1 :=
  valuation_eq_one_of_sub_one_lt_one v (valuation_lt_one_of_le_exp_neg (untopD_emultiplicity_pos hv) (hx v hv))

theorem mem_rayElements (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (x : Kˣ) :
    x ∈ rayElements m ↔ CongOneMod m (x : K) ∧ IsTotallyPositive (x : K) := by
  refine ⟨fun h => ⟨fun v hv => ?_, fun φ => ?_⟩, fun h => Subgroup.subset_closure h⟩
  · exact ((Subgroup.closure_le (congruenceUnitsAt v _)).2
      (fun y hy => ⟨hy.1.valuation_eq_one hv, hy.1 v hv⟩) h).2
  · exact (Subgroup.closure_le ((Units.posSubgroup ℝ).comap (Units.map (φ : K →* ℝ)))).2 (fun y hy => hy.2 φ) h

theorem sUnits_eq_unit (m : Ideal (𝓞 K)) : sUnits m = Set.unit {v : NonzeroPrime K | v.asIdeal ∣ m} K := rfl

theorem coprimeElements_eq_unit (m : Ideal (𝓞 K)) :
    coprimeElements m = Set.unit {v : NonzeroPrime K | ¬ v.asIdeal ∣ m} K := rfl

theorem mem_sUnits (m : Ideal (𝓞 K)) (x : Kˣ) :
    x ∈ sUnits m ↔ ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → v.valuation K (x : K) = 1 := Iff.rfl

example : sUnits (⊥ : Ideal (𝓞 K)) = ⊤ :=
  eq_top_iff.2 fun x _ => (mem_sUnits _ x).2 fun _ hv => (hv (dvd_zero _)).elim

theorem mem_coprimeElements (m : Ideal (𝓞 K)) (x : Kˣ) :
    x ∈ coprimeElements m ↔ ∀ v : NonzeroPrime K, v.asIdeal ∣ m → v.valuation K (x : K) = 1 :=
  forall_congr' fun _ => imp_congr_left not_not

theorem sUnits_eq_closure (m : Ideal (𝓞 K)) : sUnits m =
    Subgroup.closure {x : Kˣ | ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → v.valuation K (x : K) = 1} :=
  (Subgroup.closure_eq _).symm

theorem coprimeElements_eq_closure (m : Ideal (𝓞 K)) : coprimeElements m =
    Subgroup.closure {x : Kˣ | ∀ v : NonzeroPrime K, v.asIdeal ∣ m → v.valuation K (x : K) = 1} :=
  (Subgroup.closure_eq _).symm.trans (congrArg _ (Set.ext (mem_coprimeElements m)))

theorem congOneMod_coe_iff (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (a : 𝓞 K) : CongOneMod m (a : K) ↔ a - 1 ∈ m := by
  have hd (v : NonzeroPrime K) (n : ℕ) :
      v.valuation K ((a : K) - 1) ≤ WithZero.exp (-(n : ℤ)) ↔ a - 1 ∈ v.asIdeal ^ n := by
    simpa using valuation_coe_le_exp_neg_iff v (a - 1) n
  rw [congOneMod_iff_multiplicity hm]
  constructor
  · intro h
    rcases eq_or_ne (a - 1) 0 with h0 | h0
    · rw [h0]; exact zero_mem m
    · rw [← Ideal.dvd_span_singleton, dvd_iff_idealExponents_le hm (Ideal.span_singleton_eq_bot.not.2 h0)]
      intro v
      rcases eq_or_ne (idealExponents m v) 0 with h1 | h1
      · rw [h1]; exact Nat.zero_le _
      have hv : v.asIdeal ∣ m := by
        by_contra hv
        exact h1 (by rw [← multiplicity_eq_idealExponents hm]; exact multiplicity_asIdeal_eq_zero hv)
      have h2 := (hd v _).1 (h v hv)
      rw [multiplicity_eq_idealExponents hm, ← Ideal.dvd_span_singleton, ← idealOfExponents_single,
        dvd_iff_idealExponents_le (idealOfExponents_ne_zero _) (Ideal.span_singleton_eq_bot.not.2 h0), idealExponents_idealOfExponents] at h2
      simpa using h2 v
  · intro h v _
    rw [hd]
    exact Ideal.le_of_dvd (pow_multiplicity_dvd _ _) h

omit [NumberField K] in
theorem isTotallyPositive_of_signs {a : K} (h : ∀ φ : K →+* ℝ, if (fun _ => true) φ then 0 < φ a else φ a < 0) :
    IsTotallyPositive a := fun φ => by simpa using h φ

theorem principalIdeal_mem_coprimeIdeals {m : Ideal (𝓞 K)} {x : K} (hx0 : x ≠ 0)
    (hx : ∀ v : NonzeroPrime K, v.asIdeal ∣ m → v.valuation K x = 1) : principalIdeal x ∈ coprimeIdeals m :=
  (mem_coprimeIdeals m _).2 fun v hv => (valuation_eq_one_iff_ord_principalIdeal_eq_zero v hx0).1 (hx v hv)

theorem principalIdeal_coe_mem_rayIdeals {m : Ideal (𝓞 K)} {a : 𝓞 K} (h0 : a ≠ 0) (h1 : a - 1 ∈ m) (h2 : IsTotallyPositive (a : K)) :
    principalIdeal (a : K) ∈ rayIdeals m :=
  Subgroup.subset_closure ⟨a, h0, h1, h2, rfl⟩

example : principalIdeal ((4 : 𝓞 ℚ) : ℚ) ∈ rayIdeals (Ideal.span {(3 : 𝓞 ℚ)}) :=
  principalIdeal_coe_mem_rayIdeals (by norm_num) (Ideal.mem_span_singleton.2 ⟨1, by norm_num⟩) fun φ => by
    simp [map_ofNat]

theorem rayIdeals_le_coprimeIdeals (m : Ideal (𝓞 K)) : rayIdeals m ≤ coprimeIdeals m := by
  refine (Subgroup.closure_le _).2 ?_
  rintro d ⟨a, h0, h1, -, rfl⟩
  refine principalIdeal_mem_coprimeIdeals (RingOfIntegers.coe_ne_zero_iff.2 h0) fun v hv => ?_
  refine v.valuation_eq_one_iff_notMem.2 fun ha => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have := sub_mem ha (Ideal.le_of_dvd hv h1)
  rwa [sub_sub_cancel] at this

theorem rayIdeals_anti (m m' : Ideal (𝓞 K)) (h : m ∣ m') : rayIdeals m' ≤ rayIdeals m := by
  refine Subgroup.closure_mono ?_
  rintro d ⟨a, h0, h1, h2, rfl⟩
  exact ⟨a, h0, Ideal.le_of_dvd h h1, h2, rfl⟩

theorem coprimeIdeals_anti (m m' : Ideal (𝓞 K)) (h : m ∣ m') : coprimeIdeals m' ≤ coprimeIdeals m := by
  refine Subgroup.closure_mono ?_
  rintro d ⟨v, hv, rfl⟩
  exact ⟨v, fun hd => hv (hd.trans h), rfl⟩

theorem rayElements_anti (m m' : Ideal (𝓞 K)) (hm' : m' ≠ ⊥) (h : m ∣ m') : rayElements m' ≤ rayElements m := by
  refine Subgroup.closure_mono ?_
  rintro x ⟨hc, hp⟩
  refine ⟨fun v hv => (hc v (hv.trans h)).trans (WithZero.exp_le_exp.2 ?_), hp⟩
  have := (FiniteMultiplicity.of_prime_left v.prime hm').le_multiplicity_of_pow_dvd
    ((pow_multiplicity_dvd v.asIdeal m).trans h)
  rw [untopD_emultiplicity_eq_multiplicity v hm', untopD_emultiplicity_eq_multiplicity v (ne_zero_of_dvd_ne_zero hm' h)]
  omega

theorem sup_eq_top_of_mem_coprimeIdeals (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (c : IdealGroup K) (hc : c ∈ coprimeIdeals m) (I : Ideal (𝓞 K))
    (hord : ∀ v : NonzeroPrime K, ord v c = ((emultiplicity v.asIdeal I).untopD 1 : ℕ)) : I ⊔ m = ⊤ := by
  by_contra h
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
  have hP0 : P ≠ ⊥ := fun hb => hm (le_bot_iff.1 (hb ▸ le_sup_right.trans hle))
  let v : NonzeroPrime K := ⟨P, hP.isPrime, hP0⟩
  have h0 := (mem_coprimeIdeals m c).1 hc v (Ideal.dvd_iff_le.2 (le_sup_right.trans hle))
  rw [hord v, Int.natCast_eq_zero] at h0
  exact (untopD_emultiplicity_pos (v := v) (Ideal.dvd_iff_le.2 (le_sup_left.trans hle))).ne' h0

theorem dropPrimes_ofPrime (m : Ideal (𝓞 K)) (v : NonzeroPrime K) :
    dropPrimes m (ofPrime v) = if v.asIdeal ∣ m then 1 else ofPrime v := idealLift_ofPrime _ v

theorem ord_dropPrimes (m : Ideal (𝓞 K)) (v : NonzeroPrime K) (d : IdealGroup K) :
    ord v (dropPrimes m d) = if v.asIdeal ∣ m then 0 else ord v d := by
  have : (ordHom v).comp (dropPrimes m) = if v.asIdeal ∣ m then 1 else ordHom v := by
    apply IdealGroup.hom_ext
    intro w
    rw [MonoidHom.comp_apply, dropPrimes_ofPrime]
    by_cases hv : v.asIdeal ∣ m <;> by_cases hw : w.asIdeal ∣ m
    · simp [hv, hw]
    · have : v ≠ w := fun h => hw (h ▸ hv)
      simp [hv, hw, ordHom_apply, ord_ofPrime, this]
    · have : v ≠ w := fun h => hv (h ▸ hw)
      simp [hv, hw, ordHom_apply, ord_ofPrime, this, ord_one]
    · simp [hv, hw]
  have h := DFunLike.congr_fun this d
  rw [MonoidHom.comp_apply] at h
  split_ifs at h ⊢ <;> exact congrArg Multiplicative.toAdd h

theorem dropPrimes_mem_coprimeIdeals (m : Ideal (𝓞 K)) (d : IdealGroup K) : dropPrimes m d ∈ coprimeIdeals m := by
  rw [mem_coprimeIdeals]
  intro v hv
  rw [ord_dropPrimes, if_pos hv]

theorem dropPrimes_of_mem_coprimeIdeals (m : Ideal (𝓞 K)) (d : IdealGroup K) (hd : d ∈ coprimeIdeals m) : dropPrimes m d = d := by
  apply idealGroup_ext
  intro v
  rw [ord_dropPrimes]
  split_ifs with hv
  · exact ((mem_coprimeIdeals m d).1 hd v hv).symm
  · rfl

theorem exists_idealLift_eq {A : Type} [CommGroup A] {m : Ideal (𝓞 K)} (f : coprimeIdeals m →* A) :
    ∃ χ : NonzeroPrime K → A, ∀ d (hd : d ∈ coprimeIdeals m), idealLift χ d = f ⟨d, hd⟩ := by
  let g := f.comp ((dropPrimes m).codRestrict _ (dropPrimes_mem_coprimeIdeals m))
  refine ⟨fun v => g (ofPrime v), fun d hd => ?_⟩
  rw [IdealGroup.hom_ext (g := g) (idealLift_ofPrime _)]
  exact congrArg f (Subtype.ext (dropPrimes_of_mem_coprimeIdeals m d hd))

def principalIdealAway (m : Ideal (𝓞 K)) : Kˣ →* IdealGroup K :=
  (dropPrimes m).comp (principalIdealHom K)

theorem principalIdealAway_apply (m : Ideal (𝓞 K)) (x : Kˣ) : principalIdealAway m x = dropPrimes m (principalIdeal (x : K)) := rfl

theorem ker_principalIdealAway_le_sUnits (m : Ideal (𝓞 K)) : (principalIdealAway m).ker ≤ sUnits m := by
  intro x hx
  rw [mem_sUnits]
  intro v hv
  have h : ord v (dropPrimes m (principalIdeal (x : K))) = 0 := by
    rw [← principalIdealAway_apply, MonoidHom.mem_ker.1 hx, ord_one]
  rw [ord_dropPrimes, if_neg hv] at h
  exact (valuation_eq_one_iff_ord_principalIdeal_eq_zero v x.ne_zero).2 h

theorem range_principalIdealAway (m : Ideal (𝓞 K)) (h : ∀ d ∈ coprimeIdeals m, ∃ x : K, x ≠ 0 ∧ dropPrimes m (principalIdeal x) = d) :
    (principalIdealAway m).range = coprimeIdeals m := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact dropPrimes_mem_coprimeIdeals m _
  · intro d hd
    obtain ⟨x, hx, hxd⟩ := h d hd
    exact ⟨Units.mk0 x hx, hxd⟩

def rayUnits (m : Ideal (𝓞 K)) : Subgroup (𝓞 K)ˣ where
  carrier := {u | (u : 𝓞 K) - 1 ∈ m ∧ IsTotallyPositive ((u : 𝓞 K) : K)}
  one_mem' := ⟨by simp, fun φ => by simp⟩
  mul_mem' {u v} hu hv := by
    refine ⟨?_, fun φ => ?_⟩
    · have : ((u * v : (𝓞 K)ˣ) : 𝓞 K) - 1 = ((u : 𝓞 K) - 1) * v + ((v : 𝓞 K) - 1) := by push_cast; ring
      rw [this]; exact m.add_mem (m.mul_mem_right _ hu.1) hv.1
    · have := mul_pos (hu.2 φ) (hv.2 φ)
      simpa using this
  inv_mem' {u} hu := by
    refine ⟨?_, fun φ => ?_⟩
    · have : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) - 1 = -((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ((u : 𝓞 K) - 1) := by
        rw [mul_sub, neg_mul, ← Units.val_mul, inv_mul_cancel]; push_cast; ring
      rw [this]; exact m.mul_mem_left _ hu.1
    · have h : φ ((u : 𝓞 K) : K) * φ (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
        rw [← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
      exact (pos_iff_pos_of_mul_pos (by rw [h]; exact one_pos)).1 (hu.2 φ)

theorem CongOneMod.mul (m : Ideal (𝓞 K)) (x y : K) (hx : CongOneMod m x) (hy : CongOneMod m y) : CongOneMod m (x * y) := by
  intro v hv
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
  refine (v.valuation K).map_add_le ?_ (hx v hv)
  rw [map_mul, hx.valuation_eq_one hv, one_mul]
  exact hy v hv

def congOneModUnits (m : Ideal (𝓞 K)) : Submonoid Kˣ where
  carrier := {x | CongOneMod m (x : K)}
  one_mem' := fun v _ => by simp
  mul_mem' := fun {a b} ha hb => by simpa using CongOneMod.mul m _ _ ha hb

end ClassFieldTheory
