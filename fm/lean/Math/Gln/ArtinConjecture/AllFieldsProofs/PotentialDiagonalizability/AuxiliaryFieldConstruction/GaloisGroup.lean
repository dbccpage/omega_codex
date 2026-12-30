import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TrinomialRootField
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy Polynomial
open scoped Classical Pointwise
variable {p : ℕ} [Fact p.Prime]

theorem hasDeg0_mul {s t : PadicAbsoluteGaloisGroup₂ p} (hs : HasDeg s 0) (ht : HasDeg t 0) : HasDeg (s * t) 0 := by
  intro y hy
  have h1 := hs (t y) (by rwa [PadicHodge.norm_gal])
  have h2 := ht y hy
  simp only [pow_zero, pow_one] at h1 h2 ⊢
  rw [AlgEquiv.mul_apply, show s (t y) - y = (s (t y) - t y) + (t y - y) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

theorem hasDeg0_pow {s : PadicAbsoluteGaloisGroup₂ p} (hs : HasDeg s 0) (n : ℕ) : HasDeg (s ^ n) 0 := by
  induction n with
  | zero => intro y _; simp
  | succ n ih => rw [pow_succ]; exact hasDeg0_mul ih hs

theorem norm_natCast_coprime {j : ℕ} (hj : p.Coprime j) : ‖(j : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.2 hj

theorem norm_root_of_unity {ζ : PadicAlgCl p} {j : ℕ} (hj : 0 < j) (h : ζ ^ j = 1) : ‖ζ‖ = 1 := by
  have : ‖ζ‖ ^ j = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hj.ne').1 this

theorem one_le_norm_sub_one {η : PadicAlgCl p} {j : ℕ} (hj : 0 < j) (hc : p.Coprime j) (h : η ^ j = 1)
    (hne : η ≠ 1) : 1 ≤ ‖η - 1‖ := by
  have hη : ‖η‖ = 1 := norm_root_of_unity hj h
  have hs : ∑ k ∈ Finset.range j, η ^ k = 0 := by
    have := geom_sum_mul η j
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have he : (j : PadicAlgCl p) = (η - 1) * ∑ k ∈ Finset.range j, -(∑ i ∈ Finset.range k, η ^ i) := by
    have : (j : PadicAlgCl p) = ∑ k ∈ Finset.range j, (1 - η ^ k) := by
      rw [Finset.sum_sub_distrib, hs]; simp
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := geom_sum_mul η k
    linear_combination this
  have hb : ‖∑ k ∈ Finset.range j, -(∑ i ∈ Finset.range k, η ^ i)‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_pow, hη, one_pow]
  have := congrArg norm he
  rw [norm_natCast_coprime hc, norm_mul] at this
  nlinarith [norm_nonneg (η - 1), norm_nonneg (∑ k ∈ Finset.range j, -(∑ i ∈ Finset.range k, η ^ i))]

theorem fix_root_of_unity {s : PadicAbsoluteGaloisGroup₂ p} (hs : HasDeg s 0) {ζ : PadicAlgCl p} {j : ℕ} (hj : 0 < j) (hc : p.Coprime j)
    (h : ζ ^ j = 1) : s ζ = ζ := by
  have hζ : ‖ζ‖ = 1 := norm_root_of_unity hj h
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  by_contra hne
  have hsj : (s ζ) ^ j = 1 := by rw [← map_pow, h, map_one]
  have hη : (s ζ * ζ⁻¹) ^ j = 1 := by rw [mul_pow, hsj, inv_pow, h, inv_one, one_mul]
  have hη1 : s ζ * ζ⁻¹ ≠ 1 := fun e => hne (by rw [mul_inv_eq_one₀ hζ0] at e; exact e)
  have h1 := one_le_norm_sub_one hj hc hη hη1
  have h2 := hs ζ hζ.le
  simp only [pow_zero, pow_one] at h2
  have : s ζ - ζ = ζ * (s ζ * ζ⁻¹ - 1) := by field_simp
  rw [this, norm_mul, hζ, one_mul] at h2
  linarith

theorem pow_apply_of_eq {s : PadicAbsoluteGaloisGroup₂ p} {y η : PadicAlgCl p} (hy : s y = η * y) (hη : s η = η) (k : ℕ) :
    (s ^ k) y = η ^ k * y := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hη, hy]; ring

theorem zpow_fix {s : PadicAbsoluteGaloisGroup₂ p} {y : PadicAlgCl p} (h : s y = y) (k : ℤ) : (s ^ k) y = y := by
  have hn : ∀ n : ℕ, (s ^ n) y = y := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, h]
  have hi : s⁻¹ y = y := by
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]; exact h.symm
  rcases k with n | n
  · simpa using hn n
  · rw [zpow_negSucc, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hn]

theorem fix_sup_adjoin {L : PField p} {T : Set (PadicAlgCl p)} {s : PadicAbsoluteGaloisGroup₂ p} (hL : ∀ z ∈ L, s z = z)
    (hT : ∀ t ∈ T, s t = t) : ∀ z ∈ L ⊔ IntermediateField.adjoin ℚ_[p] T, s z = z := by
  have hle : L ⊔ IntermediateField.adjoin ℚ_[p] T ≤ IntermediateField.fixedField (Subgroup.zpowers s) := by
    refine sup_le (fun z hz => ?_) ((IntermediateField.adjoin_le_iff).2 fun t ht => ?_)
    · rw [IntermediateField.mem_fixedField_iff]
      rintro _ ⟨k, rfl⟩; exact zpow_fix (hL z hz) k
    · rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      rintro _ ⟨k, rfl⟩; exact zpow_fix (hT t ht) k
  intro z hz
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hz) s (Subgroup.mem_zpowers s)

theorem stable_sup_adjoin {L : PField p} {T : Set (PadicAlgCl p)} {s : PadicAbsoluteGaloisGroup₂ p} (hL : ∀ z ∈ L, s z = z)
    (hT : ∀ t ∈ T, s t ∈ L ⊔ IntermediateField.adjoin ℚ_[p] T) :
    ∀ z ∈ L ⊔ IntermediateField.adjoin ℚ_[p] T, s z ∈ L ⊔ IntermediateField.adjoin ℚ_[p] T := by
  set E := L ⊔ IntermediateField.adjoin ℚ_[p] T
  have hle : E ≤ E.comap (s : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) := by
    refine sup_le (fun z hz => ?_) ((IntermediateField.adjoin_le_iff).2 fun t ht => ?_)
    · show s z ∈ E
      rw [hL z hz]; exact (le_sup_left : L ≤ E) hz
    · exact hT t ht
  exact fun z hz => hle hz

def mus (n : ℕ) : Finset (PadicAlgCl p) := (nthRoots n (1 : PadicAlgCl p)).toFinset

theorem mem_rootsOfUnitySet {n : ℕ} (hn : 0 < n) {z : PadicAlgCl p} : z ∈ mus n ↔ z ^ n = 1 := by
  rw [mus, Multiset.mem_toFinset, mem_nthRoots hn]

def adjRoot (L : PField p) (k : ℕ) (y : PadicAlgCl p) : PField p :=
  L ⊔ IntermediateField.adjoin ℚ_[p] (((mus k ∪ {y} : Finset (PadicAlgCl p))) : Set (PadicAlgCl p))

theorem le_adjRoot (L : PField p) (k : ℕ) (y : PadicAlgCl p) : L ≤ adjRoot L k y := le_sup_left

theorem mem_adjRoot_of_rootOfUnity {L : PField p} {k : ℕ} {y z : PadicAlgCl p} (hz : z ∈ mus k) : z ∈ adjRoot L k y :=
  (le_sup_right : IntermediateField.adjoin ℚ_[p] _ ≤ adjRoot L k y)
    (IntermediateField.subset_adjoin _ _ (by simp [hz]))

theorem mem_adjRoot_self (L : PField p) (k : ℕ) (y : PadicAlgCl p) : y ∈ adjRoot L k y :=
  (le_sup_right : IntermediateField.adjoin ℚ_[p] _ ≤ adjRoot L k y)
    (IntermediateField.subset_adjoin _ _ (by simp))

instance fd_adjRoot (L : PField p) [FiniteDimensional ℚ_[p] L] (k : ℕ) (y : PadicAlgCl p) :
    FiniteDimensional ℚ_[p] (adjRoot L k y) := by
  haveI : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p]
      (((mus k ∪ {y} : Finset (PadicAlgCl p))) : Set (PadicAlgCl p))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact IntermediateField.finiteDimensional_sup _ _

theorem adjRoot_stable {L : PField p} {k : ℕ} (hk : 0 < k) {c y : PadicAlgCl p} (hc : c ∈ L) (hc0 : c ≠ 0)
    (hy : y ^ k = c) : ∀ s ∈ L.fixingSubgroup, ∀ z ∈ adjRoot L k y, s z ∈ adjRoot L k y := by
  intro s hs
  have hL : ∀ z ∈ L, s z = z := fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs z hz
  refine stable_sup_adjoin hL fun t ht => ?_
  have hy0 : y ≠ 0 := by rintro rfl; exact hc0 (by rw [← hy, zero_pow hk.ne'])
  simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff] at ht
  rcases ht with ht | rfl
  · refine mem_adjRoot_of_rootOfUnity ((mem_rootsOfUnitySet hk).2 ?_)
    rw [← map_pow, (mem_rootsOfUnitySet hk).1 ht, map_one]
  · have hsy : (s t * t⁻¹) ^ k = 1 := by
      rw [mul_pow, ← map_pow, hy, hL c hc, inv_pow, hy, mul_inv_cancel₀ hc0]
    have : s t = (s t * t⁻¹) * t := by field_simp
    rw [this]
    exact mul_mem (mem_adjRoot_of_rootOfUnity ((mem_rootsOfUnitySet hk).2 hsy)) (mem_adjRoot_self L k t)

theorem lTow_adjRoot {L : PField p} {k : ℕ} (hk : 0 < k) {c y : PadicAlgCl p} (hc : c ∈ L) (hc0 : c ≠ 0)
    (hy : y ^ k = c) : IsGaloisTower₂ L (adjRoot L k y) :=
  Relation.ReflTransGen.single ⟨le_adjRoot L k y, adjRoot_stable hk hc hc0 hy⟩

theorem LTow.le {L L' : PField p} (h : IsGaloisTower₂ L L') : L ≤ L' := by
  unfold IsGaloisTower₂ at h
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1

theorem fixingSubgroup_anti {L L' : PField p} (h : L ≤ L') {s : PadicAbsoluteGaloisGroup₂ p} (hs : s ∈ L'.fixingSubgroup) :
    s ∈ L.fixingSubgroup :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs z (h hz)

theorem exists_primitive {n : ℕ} (hn : 0 < n) : ∃ ζ : PadicAlgCl p, IsPrimitiveRoot ζ n := by
  haveI : NeZero (n : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic n (PadicAlgCl p))
    (degree_cyclotomic_pos n _ hn).ne'
  exact ⟨ζ, (isRoot_cyclotomic_iff).1 hζ⟩

instance hasEnough (i : ℕ) : HasEnoughRootsOfUnity (PadicAlgCl p) (p ^ i) :=
  ⟨exists_primitive (pow_pos (Fact.out : p.Prime).pos i), rootsOfUnity.isCyclic _ _⟩

theorem fix_of_eps {s : PadicAbsoluteGaloisGroup₂ p} {k : ℕ} (hk : 0 < k) (h : (p : ℤ_[p]) ^ k ∣ (epsL s : ℤ_[p]) - 1) {ζ : PadicAlgCl p}
    (hζ : ζ ^ p ^ k = 1) : s ζ = ζ := by
  have hp : p.Prime := Fact.out
  have e := cyclotomicCharacter.spec (L := PadicAlgCl p) p (n := k)
    (MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p) s) ζ hζ
  have h1 : PadicInt.toZModPow k ((epsL s : ℤ_[p])) = 1 := by
    have : (epsL s : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
      rw [PadicInt.ker_toZModPow]; exact Ideal.mem_span_singleton.2 h
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
    exact this
  have hv : ((1 : ZMod (p ^ k))).val = 1 := by
    haveI : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.one_lt⟩
    exact ZMod.val_one _
  simp only [epsL, MonoidHom.coe_comp, Function.comp_apply] at h1
  rw [h1, hv, pow_one] at e
  exact e

theorem eps_of_fix {s : PadicAbsoluteGaloisGroup₂ p} {k : ℕ} {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ k)) (h : s ζ = ζ) :
    (p : ℤ_[p]) ^ k ∣ (epsL s : ℤ_[p]) - 1 := by
  have e := cyclotomicCharacter.spec (L := PadicAlgCl p) p (n := k)
    (MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p) s) ζ hζ.pow_eq_one
  have hp : p.Prime := Fact.out
  have e2 : ζ ^ (PadicInt.toZModPow k (epsL s : ℤ_[p])).val = ζ := e.symm.trans h
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ hp.ne_zero)
  set v := PadicInt.toZModPow k (epsL s : ℤ_[p]) with hvdef
  have e3 : ζ ^ ((v.val : ℤ) - 1) = 1 := by
    rw [zpow_sub_one₀ hζ0, zpow_natCast, e2, mul_inv_cancel₀ hζ0]
  have hd : ((p ^ k : ℕ) : ℤ) ∣ (v.val : ℤ) - 1 := (hζ.zpow_eq_one_iff_dvd _).1 e3
  have hv1 : v = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ k)).2 hd
    push_cast at this
    rw [ZMod.natCast_zmod_val, sub_eq_zero] at this
    exact this
  have : (epsL s : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    exact hv1
  rw [PadicInt.ker_toZModPow] at this
  exact Ideal.mem_span_singleton.1 this


theorem not_dvd_pow_sub_one {u : ℤ_[p]} (h1 : (p : ℤ_[p]) ∣ u - 1) (h2 : ¬ (p : ℤ_[p]) ^ 2 ∣ u - 1) {j : ℕ}
    (hj : p.Coprime j) : ¬ (p : ℤ_[p]) ^ 2 ∣ u ^ j - 1 := by
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  obtain ⟨a, ha⟩ := h1
  have hS : (p : ℤ_[p]) ∣ (∑ k ∈ Finset.range j, u ^ k) - j := by
    have : (∑ k ∈ Finset.range j, u ^ k) - j = ∑ k ∈ Finset.range j, (u ^ k - 1) := by simp [Finset.sum_sub_distrib]
    rw [this]
    refine Finset.dvd_sum fun k _ => ?_
    exact (show (p : ℤ_[p]) ∣ u - 1 from ⟨a, ha⟩).trans (sub_one_dvd_pow_sub_one u k)
  obtain ⟨b, hb⟩ := hS
  intro h
  have he : u ^ j - 1 = (p : ℤ_[p]) * a * ((j : ℤ_[p]) + p * b) := by
    rw [← ha, ← geom_sum_mul u j]
    linear_combination (u - 1) * hb
  rw [he, pow_two, mul_assoc] at h
  have h' : (p : ℤ_[p]) ∣ a * ((j : ℤ_[p]) + p * b) := (mul_dvd_mul_iff_left hp.ne_zero).1 h
  rcases hp.dvd_or_dvd h' with ha' | hj'
  · exact h2 (by rw [ha, pow_two]; exact mul_dvd_mul_left _ ha')
  · have : (p : ℤ_[p]) ∣ (j : ℤ_[p]) := by
      have := dvd_sub hj' (dvd_mul_right (p : ℤ_[p]) b)
      simpa using this
    obtain ⟨c, hc⟩ := this
    have h3 := congrArg PadicInt.toZMod hc
    rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, zero_mul, ZMod.natCast_eq_zero_iff] at h3
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hj h3

theorem isOpen_dep (y : PadicAlgCl p) (P : PadicAlgCl p → Prop) : IsOpen {s : PadicAbsoluteGaloisGroup₂ p | P (s y)} := by
  have hy : IsIntegral ℚ_[p] y := Algebra.IsIntegral.isIntegral y
  haveI : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {y}) :=
    IntermediateField.adjoin.finiteDimensional hy
  have hO := (IntermediateField.adjoin ℚ_[p] {y}).fixingSubgroup_isOpen
  rw [isOpen_iff_forall_mem_open]
  intro s hs
  refine ⟨s • ((IntermediateField.adjoin ℚ_[p] {y}).fixingSubgroup : Set (PadicAbsoluteGaloisGroup₂ p)), ?_, hO.leftCoset s, ?_⟩
  · rintro t ⟨h, hh, rfl⟩
    have : h y = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh y
      (IntermediateField.mem_adjoin_simple_self _ _)
    show P ((s * h) y)
    rw [AlgEquiv.mul_apply, this]; exact hs
  · exact ⟨1, one_mem _, mul_one s⟩

theorem isClosed_dep (y : PadicAlgCl p) (P : PadicAlgCl p → Prop) : IsClosed {s : PadicAbsoluteGaloisGroup₂ p | P (s y)} := by
  rw [← isOpen_compl_iff, Set.compl_setOf]
  exact isOpen_dep y fun z => ¬ P z

theorem isClosed_hasDeg0 : IsClosed {s : PadicAbsoluteGaloisGroup₂ p | HasDeg s 0} := by
  have : {s : PadicAbsoluteGaloisGroup₂ p | HasDeg s 0} = ⋂ y : PadicAlgCl p, {s : PadicAbsoluteGaloisGroup₂ p | ‖y‖ ≤ 1 → ‖s y ^ p ^ 0 - y‖ < 1} := by
    ext s; simp [HasDeg]
  rw [this]
  exact isClosed_iInter fun y => isClosed_dep y fun z => ‖y‖ ≤ 1 → ‖z ^ p ^ 0 - y‖ < 1

instance instIsGaloisPadicPadicAlgCl : IsGalois ℚ_[p] (PadicAlgCl p) := inferInstance

instance instCompactSpaceGp : CompactSpace (PadicAbsoluteGaloisGroup₂ p) := inferInstanceAs (CompactSpace Gal(PadicAlgCl p/ℚ_[p]))

end ArtinAllFieldsProofs.TrinomialRootField
