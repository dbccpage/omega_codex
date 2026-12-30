import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter Multiplicative Submodule
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_character_sum_eq_index {G : Type} [CommGroup G] (N : Subgroup G) (h : N.index ≠ 0) (ζ : G →* ℂ_[p]) : ∃ S : Finset (G →* ℂ_[p]), (∀ ψ, ψ ∈ S ↔ N ≤ ψ.eqLocus ζ) ∧ S.card = N.index ∧
    ∀ y, ∑ ψ ∈ S, ψ y = ζ y * if y ∈ N then (N.index : ℂ_[p]) else 0 := by
  have : N.FiniteIndex := ⟨h⟩
  have : NeZero (Monoid.exponent (G ⧸ N) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have c := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G ⧸ N) ℂ_[p]
  have := Fintype.ofFinite (G ⧸ N →* ℂ_[p]ˣ)
  have z : ∀ y, ζ y ≠ 0 := fun y => (ζ.toHomUnits y).ne_zero
  let f : (G ⧸ N →* ℂ_[p]ˣ) ↪ (G →* ℂ_[p]) := ⟨fun φ => ζ * (Units.coeHom _).comp (φ.comp (QuotientGroup.mk' N)), fun a b e => MonoidHom.ext (QuotientGroup.mk_surjective.forall.2 fun y =>
    Units.ext (mul_left_cancel₀ (z y) (DFunLike.congr_fun e y)))⟩
  have e : ∀ φ y, f φ y = ζ y * φ y := fun _ _ => rfl
  rw [Nat.card_eq_fintype_card, ← N.index_eq_card] at c
  refine ⟨Finset.univ.map f, fun ψ => Finset.mem_map.trans ⟨?_, fun o => ⟨QuotientGroup.lift N (ψ.toHomUnits / ζ.toHomUnits) fun y m => div_eq_one.2 (Units.ext (o m)), Finset.mem_univ _,
    MonoidHom.ext fun y => show ζ y * ((ψ.toHomUnits / ζ.toHomUnits) y).1 = ψ y by simp [mul_div_cancel₀ _ (z y)]⟩⟩, (Finset.card_map _).trans c, fun y => ?_⟩
  · rintro ⟨φ, -, rfl⟩ y m
    exact (e φ y).trans (by simp [(QuotientGroup.eq_one_iff y).2 m])
  simp only [Finset.sum_map, e, ← Finset.mul_sum]
  split_ifs with m
  · simp [(QuotientGroup.eq_one_iff y).2 m, c]
  obtain ⟨φ, o⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ N) ℂ_[p] (mt (QuotientGroup.eq_one_iff y).1 m)
  exact congrArg _ (sum_hom_units_eq_zero ((Units.coeHom ℂ_[p]).comp (MonoidHom.eval (y : G ⧸ N))) fun e => o (Units.ext (DFunLike.congr_fun e φ)))
section
variable {M : Type} [AddCommGroup M] [Module ℤ_[p] M] {B L : Submodule ℤ_[p] M}
theorem eventually_prime_pow_smul_mem_of_relIndex {H : AddSubgroup M} (h : H.relIndex B.toAddSubgroup ≠ 0) : ∀ᶠ n : ℕ in atTop, ∀ x ∈ B, (p : ℤ_[p]) ^ n • x ∈ H := by
  obtain ⟨m, k, d, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd h p hp.out.ne_one
  obtain ⟨u, o⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 d))).exists_right_inv
  filter_upwards [eventually_ge_atTop m] with n l x a
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  have : H.relIndex B.toAddSubgroup • (u * (p : ℤ_[p]) ^ n) • x ∈ H := (H.addSubgroupOf B.toAddSubgroup).nsmul_index_mem ⟨_, B.smul_mem _ a⟩
  rwa [e, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, Nat.cast_mul, mul_assoc, ← mul_assoc _ u, o, one_mul, Nat.cast_pow, ← pow_add] at this
variable (p M) in
def primePowMultiples (n : ℕ) : AddSubgroup M := (LinearMap.range (LinearMap.lsmul ℤ_[p] M (p ^ n))).toAddSubgroup
theorem index_primePowMultiples [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M] (n : ℕ) : (primePowMultiples p M n).index = p ^ (n * Module.finrank ℤ_[p] M) := by
  let b := Module.finBasis ℤ_[p] M
  let φ : M →+ Fin (Module.finrank ℤ_[p] M) → ZMod (p ^ n) := .mk' (fun x i => PadicInt.toZModPow n (b.equivFun x i)) fun _ _ => funext fun _ => by simp
  have k : primePowMultiples p M n = φ.ker := AddSubgroup.ext fun x => ⟨by
    rintro ⟨y, rfl⟩
    exact funext fun i => (PadicInt.ker_toZModPow n).ge (Ideal.mem_span_singleton.2 ⟨b.equivFun y i, by simp⟩), fun o => by
    choose y e using fun i => Ideal.mem_span_singleton'.1 ((PadicInt.ker_toZModPow n).le (congrFun o i))
    exact ⟨b.equivFun.symm y, b.equivFun.injective (funext fun i => by simpa [mul_comm, Finsupp.single_apply] using e i)⟩⟩
  rw [k, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 fun v => ?_, AddSubgroup.card_top, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_mul]
  choose y e using fun i => ZMod.ringHom_surjective (PadicInt.toZModPow n) (v i)
  exact ⟨b.equivFun.symm y, funext fun i => (congrArg (PadicInt.toZModPow n <| · i) (b.equivFun.apply_symm_apply y)).trans (e i)⟩
variable (L) in
def saturatedHull : Submodule ℤ_[p] M where
  carrier := {x | ∃ a : ℤ_[p], a ≠ 0 ∧ a • x ∈ L}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨a, b, c⟩ ⟨d, e, f⟩ => ⟨a * d, mul_ne_zero b e, by convert add_mem (L.smul_mem d c) (L.smul_mem a f) using 1; module⟩
  smul_mem' := fun r x ⟨a, b, c⟩ => ⟨a, b, smul_comm a r x ▸ L.smul_mem r c⟩
theorem le_saturatedHull : L ≤ saturatedHull L := fun x m => ⟨1, one_ne_zero, by rwa [one_smul]⟩
theorem saturatedHull_idem_le : saturatedHull (saturatedHull L) ≤ saturatedHull L := fun _ ⟨a, b, c, d, e⟩ => ⟨c * a, mul_ne_zero d b, by rwa [mul_smul]⟩
theorem padicInt_prime_pow_ne_zero₃ (n : ℕ) : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
theorem exists_avoid_saturated_submodules (m : ℕ) {t : M} (F : Finset (Submodule ℤ_[p] M)) (h : ∀ C ∈ F, saturatedHull C ≤ C ∧ ¬ B ≤ C) : ∃ u ∈ B, ∀ C ∈ F, t + (p : ℤ_[p]) ^ m • u ∉ C := by
  induction F using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert D F _ i =>
    obtain ⟨u, a, b⟩ := i fun C o => h C (Finset.mem_insert_of_mem o)
    obtain ⟨v, c, d⟩ := SetLike.not_le_iff_exists.1 (h D (by simp)).2
    obtain ⟨r, e⟩ := ((insert D F).finite_toSet.biUnion (t := fun C => {r : ℤ_[p] | t + (p : ℤ_[p]) ^ m • (u + r • v) ∈ C}) fun C o => Set.Subsingleton.finite fun r f s g => by_contra fun n => by
      have k : v ∈ C := (h C o).1 ⟨p ^ m * (r - s), mul_ne_zero (padicInt_prime_pow_ne_zero₃ m) (sub_ne_zero.2 n), by convert C.sub_mem f g using 1; module⟩
      obtain rfl | o := Finset.mem_insert.1 o
      · exact d k
      · exact b C o (by convert C.sub_mem f (C.smul_mem (p ^ m * r) k) using 1; module)).exists_notMem
    exact ⟨_, add_mem a (B.smul_mem r c), fun C o f => e (Set.mem_biUnion o f)⟩
variable [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
theorem relIndex_saturatedHull_ne_zero : L.toAddSubgroup.relIndex (saturatedHull L).toAddSubgroup ≠ 0 := by
  obtain ⟨S, s⟩ := IsNoetherian.noetherian (saturatedHull L)
  choose! a b c using fun x (m : x ∈ S) => s.le (subset_span m)
  have n := Finset.prod_ne_zero_iff.2 b
  have k : saturatedHull L ≤ L.comap (LinearMap.lsmul _ _ (∏ x ∈ S, a x)) := s.ge.trans (span_le.2 fun x m => by
    obtain ⟨d, e⟩ := Finset.dvd_prod_of_mem a m
    show (∏ x ∈ S, a x) • x ∈ L
    rw [e, mul_comm, mul_smul]
    exact L.smul_mem d (c x m))
  refine ne_zero_of_dvd_ne_zero ((index_primePowMultiples (p := p) (M := saturatedHull L) (∏ x ∈ S, a x).valuation).trans_ne (pow_ne_zero _ hp.out.ne_zero)) (AddSubgroup.index_dvd_of_le ?_)
  rintro _ ⟨y, rfl⟩
  have : (∏ x ∈ S, a x) • y.1 ∈ L := k y.2
  rw [PadicInt.unitCoeff_spec n, mul_smul] at this
  exact (L.smul_mem_iff_of_isUnit (Units.isUnit _)).1 this
omit [Module.Free ℤ_[p] M] in
theorem eventually_mem_sup_primePowMultiples_iff (t : M) : ∀ᶠ n : ℕ in atTop, t ∈ L.toAddSubgroup ⊔ primePowMultiples p M n ↔ t ∈ L := by
  by_cases m : t ∈ L
  · exact .of_forall fun _ => iff_of_true (AddSubgroup.mem_sup_left m) m
  obtain ⟨k, o⟩ := not_forall.1 fun o => m ((Quotient.mk_eq_zero L).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M ⧸ L) (Ideal.span {(p : ℤ_[p])}) (Ideal.span_singleton_ne_top PadicInt.p_nonunit)).le
    ((mem_iInf _).2 o)))
  filter_upwards [eventually_ge_atTop k] with n l
  refine iff_of_false (fun a => o ?_) m
  obtain ⟨x, q, _, ⟨y, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 a
  rw [Quotient.mk_add, (Quotient.mk_eq_zero L).2 q, zero_add]
  exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right l (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)) (Submodule.mem_top (x := L.mkQ y))
theorem index_mul_pow_eq_relIndex_mul_pow_key : ∀ᶠ n : ℕ in atTop, (L.toAddSubgroup ⊔ primePowMultiples p M n).index * p ^ (n * Module.finrank ℤ_[p] (saturatedHull L)) = L.toAddSubgroup.relIndex (saturatedHull L).toAddSubgroup * p ^ (n * Module.finrank ℤ_[p] M) := by
  filter_upwards [eventually_prime_pow_smul_mem_of_relIndex (relIndex_saturatedHull_ne_zero (L := L))] with n h
  have le : L.toAddSubgroup ≤ (saturatedHull L).toAddSubgroup := le_saturatedHull
  have s : ∀ y, (p : ℤ_[p]) ^ n • y ∈ saturatedHull L → y ∈ saturatedHull L := fun y o => saturatedHull_idem_le ⟨_, padicInt_prime_pow_ne_zero₃ n, o⟩
  have a : (L.toAddSubgroup ⊔ primePowMultiples p M n) ⊓ (saturatedHull L).toAddSubgroup = L.toAddSubgroup := le_antisymm (fun x ⟨m, o⟩ => by
    obtain ⟨x, a, _, ⟨y, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 m
    exact add_mem a (h y (s y (((saturatedHull L).add_mem_iff_right (le a)).1 o)))) (le_inf le_sup_left le)
  have b : (primePowMultiples p M n).addSubgroupOf (saturatedHull L).toAddSubgroup = primePowMultiples p (saturatedHull L) n := AddSubgroup.ext fun x =>
    ⟨fun ⟨y, e⟩ => ⟨⟨y, s y (Set.mem_of_eq_of_mem e x.2)⟩, Subtype.ext e⟩, fun ⟨y, e⟩ => ⟨y, congrArg Subtype.val e⟩⟩
  rw [← AddSubgroup.relIndex_mul_index (K := (saturatedHull L).toAddSubgroup ⊔ (L.toAddSubgroup ⊔ primePowMultiples p M n)) le_sup_right, AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right, a, ← sup_assoc, sup_eq_left.2 le,
    ← index_primePowMultiples (M := M), ← AddSubgroup.relIndex_mul_index (H := primePowMultiples p M n) (K := (saturatedHull L).toAddSubgroup ⊔ primePowMultiples p M n) le_sup_right, AddSubgroup.relIndex_sup_right, ← index_primePowMultiples, ← b, mul_assoc, mul_comm (AddSubgroup.index _)]
  rfl
end
variable {I : Type} [Fintype I] (c : Submodule ℤ_[p] (I → ℤ_[p]) × (Multiplicative (I → ℤ_[p]) →* ℂ_[p]) →₀ ℤ) {B : Submodule ℤ_[p] (I → ℤ_[p])} {t : I → ℤ_[p]}
omit [Fintype I] in
theorem transform_eq_zero_of_notMem (h : t ∉ B) : ph c B t = 0 := Finset.sum_eq_zero fun _ _ => if_neg fun o => h (o.1 o.2)
omit [Fintype I] in
theorem ph_eq_sum_over_hull (s : saturatedHull B ≤ B) : ph c B t = ∑ w ∈ c.support with saturatedHull w.1 = B, if t ∈ w.1 then c w * w.1.toAddSubgroup.relIndex (saturatedHull w.1).toAddSubgroup * w.2 (ofAdd (-t)) else 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases e : saturatedHull w.1 = B
  · simp [← e, le_saturatedHull]
  rw [if_neg e]
  beta_reduce
  split_ifs with o
  · rw [show w.1.toAddSubgroup.relIndex B.toAddSubgroup = 0 from by_contra fun n => e (le_antisymm (fun x ⟨a, b, d⟩ => s ⟨a, b, o.1 d⟩) fun x m => ⟨_, padicInt_prime_pow_ne_zero₃ _, (eventually_prime_pow_smul_mem_of_relIndex n).exists.choose_spec x m⟩)]
    simp
  rfl
omit [Fintype I] in
theorem eventually_character_prime_pow_smul_eq_one {ζ : Multiplicative (I → ℤ_[p]) →* ℂ_[p]} (z : ζ ∈ FiniteOrderCharacters₂ p _) : ∀ᶠ n : ℕ in atTop, ∀ x, ζ (ofAdd ((p : ℤ_[p]) ^ n • x)) = 1 := by
  have := ζ.ker.quotient_finite_of_isOpen (z {1})
  exact (eventually_prime_pow_smul_mem_of_relIndex (B := ⊤) (H := ζ.ker.toAddSubgroup') (by rw [top_toAddSubgroup, AddSubgroup.relIndex_top_right]; exact ζ.ker.index_ne_zero_of_finite)).mono fun _ h x => h x trivial
theorem primePowMultiples_le_eqLocus_iff (n : ℕ) (ψ : Multiplicative (I → ℤ_[p]) →* ℂ_[p]) : (primePowMultiples p (I → ℤ_[p]) n).toSubgroup ≤ ψ.eqLocus 1 ↔ ψ ∈ FiniteOrderCharacters₂ p _ ∧ ψ ^ p ^ n = 1 := by
  have e : ∀ y, (ψ ^ p ^ n) (ofAdd y) = ψ (ofAdd ((p : ℤ_[p]) ^ n • y)) := fun y => by rw [MonoidHom.pow_apply, ← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  refine ⟨fun h => ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, MonoidHom.ext fun y => (e y).trans (h ⟨y, rfl⟩)⟩, fun h x ⟨y, o⟩ => ?_⟩
  · have : (primePowMultiples p (I → ℤ_[p]) n).FiniteIndex := ⟨(index_primePowMultiples n).trans_ne (pow_ne_zero _ hp.out.ne_zero)⟩
    have o : IsOpen (primePowMultiples p (I → ℤ_[p]) n : Set (I → ℤ_[p])) := AddSubgroup.isOpen_of_isClosed_of_finiteIndex _ (isCompact_range (continuous_const_smul ((p : ℤ_[p]) ^ n))).isClosed
    filter_upwards [((o.preimage continuous_toAdd).preimage (continuous_const_mul x⁻¹)).mem_nhds (show x ∈ _ by simp)] with y m
    rw [← mul_inv_cancel_left x y, map_mul, show ψ (x⁻¹ * y) = 1 from h m, mul_one]
  · exact (congrArg (fun v => ψ (ofAdd v)) o).symm.trans ((e y).symm.trans (DFunLike.congr_fun h.2 _))
theorem character_sum_eq_sum_index_mul (n : ℕ) (t : I → ℤ_[p]) (h2 : ∀ w ∈ c.support, (-t ∈ w.1.toAddSubgroup ⊔ primePowMultiples p (I → ℤ_[p]) n ↔ -t ∈ w.1) ∧ ∀ x, w.2 (ofAdd ((p : ℤ_[p]) ^ n • x)) = 1) :
    ∃ S : Finset (Multiplicative (I → ℤ_[p]) →* ℂ_[p]), (∀ ψ, ψ ∈ S ↔ ψ ∈ FiniteOrderCharacters₂ p _ ∧ ψ ^ p ^ n = 1) ∧ S.card = p ^ (n * Module.finrank ℤ_[p] (I → ℤ_[p])) ∧
      ∑ ψ ∈ S, va c ψ * ψ (ofAdd (-t)) = ∑ w ∈ c.support, if t ∈ w.1 then (c w : ℂ_[p]) * (w.1.toAddSubgroup ⊔ primePowMultiples p (I → ℤ_[p]) n).index * w.2 (ofAdd (-t)) else 0 := by
  have i0 : (primePowMultiples p (I → ℤ_[p]) n).index ≠ 0 := (index_primePowMultiples n).trans_ne (pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨S, s1, s2, -⟩ := exists_character_sum_eq_index (p := p) (primePowMultiples p (I → ℤ_[p]) n).toSubgroup i0 1
  refine ⟨S, fun ψ => (s1 ψ).trans (primePowMultiples_le_eqLocus_iff n ψ), s2.trans (index_primePowMultiples (M := I → ℤ_[p]) n), ?_⟩
  simp only [va, Finsupp.sum, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun w o => ?_)
  obtain ⟨S', a1, -, a2⟩ := exists_character_sum_eq_index (w.1.toAddSubgroup ⊔ primePowMultiples p (I → ℤ_[p]) n).toSubgroup (show (w.1.toAddSubgroup ⊔ primePowMultiples p (I → ℤ_[p]) n).index ≠ 0 from ne_zero_of_dvd_ne_zero i0 (AddSubgroup.index_dvd_of_le le_sup_right)) w.2
  simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum, show S.filter _ = S' from Finset.ext fun ψ => ?_, a2]
  · have : ofAdd (-t) ∈ (w.1.toAddSubgroup ⊔ primePowMultiples p (I → ℤ_[p]) n).toSubgroup ↔ t ∈ w.1 := (h2 w o).1.trans neg_mem_iff
    simp only [this]
    split_ifs
    exacts [(mul_right_comm ..).trans (mul_assoc ..) |>.symm, by simp]
  rw [Finset.mem_filter, s1, a1, OrderIso.map_sup, sup_le_iff, and_comm]
  refine and_congr Iff.rfl (forall_congr' fun v => forall_congr' ?_)
  rintro ⟨y, e⟩
  have : w.2 v = 1 := (congrArg (fun v => w.2 (ofAdd v)) e).symm.trans ((h2 w o).2 y)
  exact iff_of_eq (congrArg (ψ v = ·) this.symm)
theorem transform_eq_zero_of_hasCharacterSumOrder_lt (z : ∀ w ∈ c.support, w.2 ∈ FiniteOrderCharacters₂ p _) (B : Submodule ℤ_[p] (I → ℤ_[p])) : saturatedHull B ≤ B → (∀ ψ ∈ FiniteOrderCharacters₂ p _, va c ψ = 0) ∨ (∃ j, HasCharacterSumOrder (va c) j ∧ j < Module.finrank ℤ_[p] B) → ∀ t, ph c B t = 0 := by
  induction B using WellFoundedGT.induction with | ind B ih
  intro s h t
  obtain ⟨m, h1⟩ := ((eventually_all_finset c.support).2 fun w o => (eventually_prime_pow_smul_mem_of_relIndex (relIndex_saturatedHull_ne_zero (L := w.1))).and (eventually_character_prime_pow_smul_eq_one (z w o))).exists
  obtain ⟨u, u1, u2⟩ := exists_avoid_saturated_submodules (B := B) m (t := t) ((c.support.image fun w => saturatedHull w.1).filter (¬ B ≤ ·)) fun C o => by
    obtain ⟨o, b⟩ := Finset.mem_filter.1 o
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 o
    exact ⟨saturatedHull_idem_le, b⟩
  rw [show ph c B t = ph c B (t + (p : ℤ_[p]) ^ m • u) by
    rw [ph_eq_sum_over_hull c s, ph_eq_sum_over_hull c s]
    refine Finset.sum_congr rfl fun w o => ?_
    obtain ⟨o, b⟩ := Finset.mem_filter.1 o
    rw [neg_add, ofAdd_add, map_mul, ← smul_neg, (h1 w o).2, mul_one]
    simp only [w.1.add_mem_iff_left ((h1 w o).1 u (b.ge u1))]]
  generalize t + (p : ℤ_[p]) ^ m • u = t at u2
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have k : ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Multiplicative (I → ℤ_[p]) →* ℂ_[p]), (∀ ψ, ψ ∈ S ↔ ψ ∈ FiniteOrderCharacters₂ p _ ∧ ψ ^ p ^ n = 1) ∧ S.card = p ^ (n * Module.finrank ℤ_[p] (I → ℤ_[p])) ∧
      (∑ ψ ∈ S, va c ψ * ψ (ofAdd (-t))) * p ^ (n * Module.finrank ℤ_[p] B) = ph c B t * p ^ (n * Module.finrank ℤ_[p] (I → ℤ_[p])) := by
    filter_upwards [(eventually_all_finset c.support).2 fun w o => ((index_mul_pow_eq_relIndex_mul_pow_key (L := w.1)).and (eventually_mem_sup_primePowMultiples_iff (L := w.1) (-t))).and (eventually_character_prime_pow_smul_eq_one (z w o))] with n h2
    obtain ⟨S, s1, s2, a⟩ := character_sum_eq_sum_index_mul c n t fun w o => ⟨(h2 w o).1.2, (h2 w o).2⟩
    refine ⟨S, s1, s2, ?_⟩
    set F := fun w : _ × (_ →* ℂ_[p]) => if t ∈ w.1 then c w * (w.1.toAddSubgroup ⊔ primePowMultiples p (I → ℤ_[p]) n).index * w.2 (ofAdd (-t)) else 0
    have b : ∀ C, saturatedHull C ≤ C → (∑ w ∈ c.support with saturatedHull w.1 = C, F w) * p ^ (n * Module.finrank ℤ_[p] C) = ph c C t * p ^ (n * Module.finrank ℤ_[p] (I → ℤ_[p])) := fun C o => by
      rw [ph_eq_sum_over_hull c o, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w q => ?_
      obtain ⟨q', rfl⟩ := Finset.mem_filter.1 q
      have := congrArg (Nat.cast (R := ℂ_[p])) (h2 w q').1.1
      push_cast at this
      simp only [F]
      split_ifs
      · linear_combination c w * w.2 (ofAdd (-t)) * this
      · simp
    rw [a, ← b B s, ← Finset.sum_fiberwise_of_maps_to (g := fun w => saturatedHull w.1) (t := insert B (c.support.image fun w => saturatedHull w.1)) fun w o => by simp [Finset.mem_image_of_mem _ o],
      Finset.sum_eq_single_of_mem B (by simp) fun C o n => ?_]
    replace o := (Finset.mem_insert.1 o).resolve_left n
    obtain ⟨w, -, e⟩ := Finset.mem_image.1 o
    have s' : saturatedHull C ≤ C := e ▸ saturatedHull_idem_le
    refine (mul_eq_zero.1 ((b C s').trans (mul_eq_zero_of_left ?_ _))).resolve_right (pow_ne_zero _ p0)
    by_cases l : B ≤ C
    · exact ih C (l.lt_of_ne' n) s' (h.imp_right fun ⟨j, a, b⟩ => ⟨j, a, b.trans_le (finrank_mono l)⟩) t
    · exact transform_eq_zero_of_notMem c (u2 C (Finset.mem_filter.2 ⟨o, l⟩))
  obtain h | ⟨j, ⟨r, h⟩, l⟩ := h
  · obtain ⟨n, S, a, -, b⟩ := k.exists
    rw [Finset.sum_eq_zero fun ψ o => by rw [h ψ ((a ψ).1 o).1, Int.cast_zero, zero_mul], zero_mul] at b
    exact (mul_eq_zero.1 b.symm).resolve_right (pow_ne_zero _ p0)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  refine norm_le_zero_iff.1 (ge_of_tendsto ((tendsto_pow_atTop_atTop_of_one_lt p1).const_div_atTop r) (k.mono fun n ⟨S, a, d, b⟩ => ?_))
  have e := h n (ofAdd (-t)) S a
  replace b := congrArg norm b
  rw [norm_mul, norm_mul, norm_pow, norm_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p, inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)] at b
  rw [d, Nat.cast_pow, b] at e
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right (.trans ?_ e) (by positivity)
  rw [mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p1.le (by nlinarith)) (norm_nonneg _)
theorem transformUniqueRankLeOrder_holds : ProPGrothendieck.VirtuallySolubleAction.TransformUniqueRankLeOrder := fun p _ I _ c B t z s h => transform_eq_zero_of_hasCharacterSumOrder_lt c z B (fun x ⟨a, a0, m⟩ => by_contra fun n => by
  obtain ⟨l, k, l1, l2⟩ := s (ofAdd x) (by simpa using n)
  have : ∀ a : ℤ_[p], (l (ofAdd (a • x))).toAdd = a * (l (ofAdd x)).toAdd := fun a => PadicInt.denseRange_natCast.induction_on a
    (isClosed_eq (continuous_toAdd.comp (k.comp (continuous_ofAdd.comp (continuous_id.smul continuous_const)))) (continuous_id.mul continuous_const)) fun n => by
      rw [Nat.cast_smul_eq_nsmul, ofAdd_nsmul, map_pow, toAdd_pow, nsmul_eq_mul]
  exact l1 ((mul_eq_zero.1 ((this a).symm.trans (congrArg toAdd (l2 _ ⟨_, m, rfl⟩)))).resolve_left a0)) h t
end ProPGrothendieck.VirtuallySolubleAction
