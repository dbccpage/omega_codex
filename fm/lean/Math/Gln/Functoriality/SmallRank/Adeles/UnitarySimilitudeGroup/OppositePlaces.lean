import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Topology
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {E₀ : Fld}

lemma cc_nat (n : ℕ) : cc (n : 𝓞 k) = n := map_natCast _ n

theorem opp_one (h : Base k E₀) {w : Pl k} (hs : SplitE E₀ w) {p : ℕ} (hp : p.Prime)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) {u : Pl k} (hpu : (p : 𝓞 k) ∈ u.asIdeal) :
    (Opp E₀ w u ∨ Opp E₀ w (conjPlace k u)) ∧ ¬ (Opp E₀ w u ∧ Opp E₀ w (conjPlace k u)) := by
  have hpu' : (p : 𝓞 k) ∈ (conjPlace k u).asIdeal := by rw [mem_cPl, cc_nat]; exact hpu
  have tr : ∀ m : ℤ, (m : 𝓞 k) ∈ u.asIdeal → (m : 𝓞 k) ∈ w.asIdeal := fun m hm =>
    (int_mem_iff hp hpw m).2 ((int_mem_iff hp hpu m).1 hm)
  have tr' : ∀ m : ℤ, (m : 𝓞 k) ∈ w.asIdeal → (m : 𝓞 k) ∈ u.asIdeal := fun m hm =>
    (int_mem_iff hp hpu m).2 ((int_mem_iff hp hpw m).1 hm)
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨x, hxw, hxE, hxc⟩ := hs
    have a1 : x ∈ u.asIdeal := by
      by_contra hx; exact h1 ⟨⟨p, hp, hpw, hpu⟩, x, hxw, hxE, hx⟩
    have a2 : cc x ∈ u.asIdeal := by
      by_contra hx; exact h2 ⟨⟨p, hp, hpw, hpu'⟩, x, hxw, hxE, hx⟩
    obtain ⟨-, ⟨m, hm⟩, -⟩ := conj_mem_and_trace_norm_int h x hxE
    have : (m : 𝓞 k) ∈ w.asIdeal := tr m (hm ▸ add_mem a1 a2)
    apply hxc
    rw [mem_cPl, show cc x = m - x by rw [← hm]; ring]
    exact sub_mem this hxw
  · rintro ⟨⟨-, y, hyw, hyE, hyu⟩, ⟨-, y', hy'w, hy'E, hy'u⟩⟩
    rw [mem_cPl] at hy'u
    set t := y * cc y'
    have tE : ((t : k) : Qb) ∈ E₀ := by
      change ((y : k) : Qb) * ((cc y' : k) : Qb) ∈ E₀
      exact mul_mem hyE (conj_mem_and_trace_norm_int h y' hy'E).1
    have tw : t ∈ w.asIdeal := Ideal.mul_mem_right _ _ hyw
    have ctw : cc t ∈ w.asIdeal := by
      rw [show cc t = cc y * y' by simp [t, cc_cc]]
      exact Ideal.mul_mem_left _ _ hy'w
    obtain ⟨-, ⟨m, hm⟩, ⟨n, hn⟩⟩ := conj_mem_and_trace_norm_int h t tE
    have hmu := tr' m (hm ▸ add_mem tw ctw)
    have hnu := tr' n (hn ▸ Ideal.mul_mem_right _ _ tw)
    have htt : t * t ∈ u.asIdeal := by
      rw [show t * t = m * t - n by rw [← hm, ← hn]; ring]
      exact sub_mem (Ideal.mul_mem_right _ _ hmu) hnu
    rcases u.isPrime.mem_or_mem htt with ht | ht <;>
    · rcases u.isPrime.mem_or_mem ht with h3 | h3
      · exact hyu h3
      · exact hy'u h3

theorem opp_not {w : Pl k} {p : ℕ} (hp : p.Prime) (hpw : (p : 𝓞 k) ∈ w.asIdeal) {u : Pl k}
    (hpu : (p : 𝓞 k) ∉ u.asIdeal) : ¬ Opp E₀ w u ∧ ¬ Opp E₀ w (conjPlace k u) := by
  constructor
  · rintro ⟨⟨q, hq, hqw, hqu⟩, -⟩
    exact hpu (prime_uniq hq hp hqw hpw ▸ hqu)
  · rintro ⟨⟨q, hq, hqw, hqu⟩, -⟩
    rw [mem_cPl, cc_nat] at hqu
    exact hpu (prime_uniq hq hp hqw hpw ▸ hqu)

theorem split_ne {w : Pl k} (hs : SplitE E₀ w) : conjPlace k w ≠ w := fun e => by
  obtain ⟨x, hxw, -, hxc⟩ := hs
  exact hxc (by rw [e]; exact hxw)

theorem int_val {u : Pl k} {l : ℕ} (hl : (l : 𝓞 k) ∈ u.asIdeal) {m : ℤ} {n : ℕ} (h : (l ^ n : ℤ) ∣ m) :
    Valued.v (m : Ew k u) ≤ WithZero.exp (-(n : ℤ)) := by
  obtain ⟨t, rfl⟩ := h
  have e : ((l ^ n * t : ℤ) : Ew k u) = algebraMap k (Ew k u) (algebraMap (𝓞 k) k ((l : 𝓞 k) ^ n * t)) := by
    simp
  rw [e, v_alg, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_le_pow_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hl n)

theorem tends_zero {u : Pl k} {x : ℕ → Ew k u}
    (h : ∀ᶠ n in atTop, Valued.v (x n) ≤ WithZero.exp (-(n : ℤ))) : Tendsto x atTop (𝓝 0) := by
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
  set g := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have g0 : g ≠ 0 := by simp [g]
  refine Filter.mem_map.2 ?_
  filter_upwards [h, eventually_gt_atTop (-(WithZero.log g)).toNat] with n hn hn'
  apply hγ
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  refine hn.trans_lt ?_
  change WithZero.exp (-(n : ℤ)) < g
  rw [← WithZero.exp_log g0, WithZero.exp_lt_exp]
  omega
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k]

def mm (p n : ℕ) : ℕ := ∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ j + 1), (j + 1)
def ss (p n : ℕ) : ℕ := mm p n ^ (n * Nat.totient (p ^ n))

lemma pow_dvd_ss_sub_one {p : ℕ} (hp : p.Prime) (n : ℕ) : ((p : ℤ) ^ n) ∣ (ss p n : ℤ) - 1 := by
  have hc : Nat.Coprime (mm p n) (p ^ n) := by
    refine Nat.Coprime.pow_right _ (Nat.Coprime.prod_left fun j hj => ?_)
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    exact (Finset.mem_filter.1 hj).2
  have h1 : mm p n ^ Nat.totient (p ^ n) ≡ 1 [MOD p ^ n] := Nat.ModEq.pow_totient hc
  have h2 : ss p n ≡ 1 [MOD p ^ n] := by
    have := h1.pow n
    rwa [one_pow, ← pow_mul, mul_comm] at this
  have := (Nat.modEq_iff_dvd.1 h2.symm)
  push_cast at this
  exact this

lemma pow_dvd_ss_of_ne {p l n : ℕ} (hp : p.Prime) (hl : l.Prime) (hne : l ≠ p) (hn : l ≤ n) :
    ((l : ℤ) ^ n) ∣ (ss p n : ℤ) := by
  have h1 : l ∣ mm p n := by
    have hm : l - 1 ∈ (Finset.range n).filter (fun j => ¬ p ∣ j + 1) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hl.two_le; omega), ?_⟩
      rw [Nat.sub_add_cancel hl.one_lt.le]
      intro hd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm
    have := Finset.dvd_prod_of_mem (fun j => j + 1) hm
    rwa [Nat.sub_add_cancel hl.one_lt.le] at this
  have ht : 0 < Nat.totient (p ^ n) := Nat.totient_pos.2 (pow_pos hp.pos n)
  have h2 : l ^ n ∣ ss p n :=
    (pow_dvd_pow_of_dvd h1 n).trans (pow_dvd_pow _ (Nat.le_mul_of_pos_right n ht))
  exact_mod_cast h2

lemma natCast_apply (m : ℕ) (u : Pl k) : ((m : Ad k) : Ad k) u = (m : Ew k u) := by
  rw [← ev_apply, map_natCast]

def eP (p : ℕ) : Ad k := mkAd (fun u => if (p : 𝓞 k) ∈ u.asIdeal then 1 else 0)
  (Set.finite_empty.subset fun u hu => hu (by split_ifs <;> simp))

lemma primeIdempotent_apply (p : ℕ) (u : Pl k) : eP (k := k) p u = if (p : 𝓞 k) ∈ u.asIdeal then 1 else 0 := rfl

theorem primeIdempotent_mem {p : ℕ} (hp : p.Prime) : eP (k := k) p ∈ RationalFiniteAdeles k := by
  let f : ℕ → Ad k := fun n => ((ss p n : ℕ) : Ad k) + 1 - eP (k := k) p
  have h1 : ∀ᶠ n in atTop, ∀ v : Pl k, Valued.v (f n v) ≤ 1 :=
    Eventually.of_forall fun n v => by
      simp only [f]
      rw [ad_sub, ad_add, natCast_apply, primeIdempotent_apply]
      split_ifs
      · rw [show ((1 : Ad k) v) = 1 from rfl, add_sub_cancel_right]; exact v_nat v _
      · rw [show ((1 : Ad k) v) = 1 from rfl, sub_zero]; exact_mod_cast v_nat v (ss p n + 1)
  have h2 : ∀ v : Pl k, Tendsto (fun n => f n v) atTop (𝓝 1) := by
    intro v
    simp only [f, ad_sub, ad_add, natCast_apply, primeIdempotent_apply, show ((1 : Ad k) v) = 1 from rfl]
    split_ifs with hv
    · simp only [add_sub_cancel_right]
      refine tendsto_sub_nhds_zero_iff.1 (tends_zero (Eventually.of_forall fun n => ?_))
      have := int_val hv (pow_dvd_ss_sub_one hp n)
      push_cast at this
      exact this
    · simp only [sub_zero]
      obtain ⟨l, hl, hlv⟩ := ex_prime v
      have hne : l ≠ p := fun e => hv (e ▸ hlv)
      have := (tends_zero (x := fun n => ((ss p n : ℕ) : Ew k v)) (by
        filter_upwards [eventually_ge_atTop l] with n hn
        have := int_val hlv (pow_dvd_ss_of_ne hp hl hne hn)
        push_cast at this
        exact this)).add_const 1
      simpa using this
  have hT := (ClassFieldsTheory.B.tends_ad' h1 h2).sub_const (1 - eP (k := k) p)
  simp only [f, add_sub_sub_cancel, sub_sub_cancel] at hT
  refine (Subring.isClosed_topologicalClosure _).mem_of_tendsto (by simpa using hT)
    (Eventually.of_forall fun n => natCast_mem _ _)
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {E₀ : Fld}

lemma rat_apply (q : ℚ) (u : Pl k) : (algebraMap k (Ad k) (q : k)) u = (q : Ew k u) := by
  rw [← ev_apply, AlgHom.commutes, map_ratCast]

lemma rat_mem (q : ℚ) : algebraMap k (Ad k) (q : k) ∈ RationalFiniteAdeles k :=
  Subring.le_topologicalClosure _ ⟨q, by simp⟩

def zO (E₀ : Fld) (w : Pl k) {p : ℕ} (hp : p.Prime) (hpw : (p : 𝓞 k) ∈ w.asIdeal) (a : ℚ) : Ad k :=
  mkAd (fun u => if Opp E₀ w u then (a : Ew k u) else 1) ((finite_over (k := k) p hp).subset fun u hu => by
    by_contra h
    exact hu (by rw [if_neg (opp_not (E₀ := E₀) hp hpw h).1]; simp))

lemma zO_apply_eq_ite (w : Pl k) {p : ℕ} (hp : p.Prime) (hpw : (p : 𝓞 k) ∈ w.asIdeal) (a : ℚ) (u : Pl k) :
    zO E₀ w hp hpw a u = if Opp E₀ w u then (a : Ew k u) else 1 := rfl

lemma zO_mul_zO_inv (w : Pl k) {p : ℕ} (hp : p.Prime) (hpw : (p : 𝓞 k) ∈ w.asIdeal) {a : ℚ} (ha : a ≠ 0) :
    zO E₀ w hp hpw a * zO E₀ w hp hpw a⁻¹ = 1 :=
  FiniteAdeleRing.ext _ fun u => by
    rw [ad_mul, zO_apply_eq_ite, zO_apply_eq_ite]
    split_ifs
    · push_cast; rw [mul_inv_cancel₀ (by exact_mod_cast ha)]; rfl
    · rw [one_mul]; rfl

lemma nu_eq (h : Base k E₀) {w : Pl k} (hs : SplitE E₀ w) {p : ℕ} (hp : p.Prime)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) (a : ℚ) :
    C.c (zO E₀ w hp hpw a) * zO E₀ w hp hpw a = 1 + algebraMap k (Ad k) ((a - 1 : ℚ) : k) * eP p :=
  FiniteAdeleRing.ext _ fun u => by
    rw [ad_mul, ad_add, ad_mul, c_apply C (cPl_cPl u), zO_apply_eq_ite, zO_apply_eq_ite, rat_apply, primeIdempotent_apply,
      show ((1 : Ad k) u) = 1 from rfl]
    by_cases hpu : (p : 𝓞 k) ∈ u.asIdeal
    · obtain ⟨h1, h2⟩ := opp_one h hs hp hpw hpu
      rw [if_pos hpu]
      rcases h1 with h1 | h1
      · have h3 : ¬ Opp E₀ w (conjPlace k u) := fun h3 => h2 ⟨h1, h3⟩
        rw [if_pos h1, if_neg h3, map_one]; push_cast; ring
      · have h3 : ¬ Opp E₀ w u := fun h3 => h2 ⟨h3, h1⟩
        rw [if_neg h3, if_pos h1, map_ratCast]; push_cast; ring
    · obtain ⟨h1, h2⟩ := opp_not (E₀ := E₀) hp hpw hpu
      rw [if_neg hpu, if_neg h1, if_neg h2, map_one]; simp

lemma nu_mem (h : Base k E₀) {w : Pl k} (hs : SplitE E₀ w) {p : ℕ} (hp : p.Prime)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) (a : ℚ) : C.c (zO E₀ w hp hpw a) * zO E₀ w hp hpw a ∈ RationalFiniteAdeles k := by
  rw [nu_eq h hs hp hpw]
  exact add_mem (one_mem _) (mul_mem (rat_mem _) (primeIdempotent_mem hp))
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {E₀ : Fld}

def unitaryCentralElement (z z' : Ad k) (h1 : z * z' = 1) (ν : (RationalFiniteAdeles k)ˣ) (hν : C.c z * z = ((ν : RationalFiniteAdeles k) : Ad k)) : UnitarySimilitudeGroupType B C :=
  ⟨Units.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := Ad k) (B := B)).toRingHom.toMonoidHom
    ⟨z, z', h1, by rw [mul_comm]; exact h1⟩, mem_unitarySimilitudes_iff.2 ⟨ν, by
      change dag B (adc C) (z ⊗ₜ[k] (1 : B)) * (z ⊗ₜ[k] (1 : B)) = _
      rw [dagger_tmul₂, star_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      change (C.c z * z) ⊗ₜ[k] (1 : B) = _
      rw [hν]⟩⟩

lemma centralSimilitude_val (z z' : Ad k) (h1 : z * z' = 1) (ν : (RationalFiniteAdeles k)ˣ) (hν : C.c z * z = ((ν : RationalFiniteAdeles k) : Ad k)) :
    ((unitaryCentralElement (B := B) z z' h1 ν hν).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = z ⊗ₜ[k] (1 : B) := rfl

lemma centralSimilitude_mem_center (z z' : Ad k) (h1 : z * z' = 1) (ν : (RationalFiniteAdeles k)ˣ) (hν : C.c z * z = ((ν : RationalFiniteAdeles k) : Ad k)) :
    unitaryCentralElement (B := B) z z' h1 ν hν ∈ Subgroup.center (UnitarySimilitudeGroupType B C) :=
  Subgroup.mem_center_iff.2 fun g => Subtype.ext (Units.ext (by
    change (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * (z ⊗ₜ[k] (1 : B)) = z ⊗ₜ[k] (1 : B) * (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
    exact (cen z _).symm))

theorem existsUnique_isOppositeCentral (h : Base k E₀) (w : Pl k) (a : ℚ) (hs : SplitE E₀ w) (ha : a ≠ 0) :
    conjPlace k w ≠ w ∧ ∃ c : UnitarySimilitudeGroupType B C, IsOppositeCentral E₀ w a c ∧ c ∈ Subgroup.center (UnitarySimilitudeGroupType B C) ∧
      ∀ c', IsOppositeCentral E₀ w a c' → c' = c := by
  refine ⟨split_ne hs, ?_⟩
  obtain ⟨p, hp, hpw⟩ := ex_prime w
  set z := zO E₀ w hp hpw a
  set z' := zO E₀ w hp hpw a⁻¹
  have hzz : z * z' = 1 := zO_mul_zO_inv w hp hpw ha
  let ν : (RationalFiniteAdeles k)ˣ := ⟨⟨C.c z * z, nu_mem (C := C) h hs hp hpw a⟩, ⟨C.c z' * z', nu_mem (C := C) h hs hp hpw a⁻¹⟩,
    Subtype.ext (by
      change (C.c z * z) * (C.c z' * z') = 1
      rw [mul_mul_mul_comm, ← map_mul, hzz, map_one, one_mul]),
    Subtype.ext (by
      change (C.c z' * z') * (C.c z * z) = 1
      rw [mul_mul_mul_comm, ← map_mul, mul_comm z', hzz, map_one, one_mul])⟩
  refine ⟨unitaryCentralElement (B := B) z z' hzz ν rfl, ⟨z, rfl, fun u => zO_apply_eq_ite w hp hpw a u⟩, centralSimilitude_mem_center _ _ _ _ _, ?_⟩
  rintro c' ⟨z₂, hz₂, hc⟩
  have : z₂ = z := FiniteAdeleRing.ext _ fun u => by rw [hc, zO_apply_eq_ite]
  exact Subtype.ext (Units.ext (by rw [hz₂, this]; rfl))
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {κ : Type} [Fintype κ]

theorem exists_finset_integral_mem_of_mem_nhds_zero {W : Set (Ad k)} (hW : W ∈ 𝓝 0) : ∃ F : Finset (Pl k), ∀ a : Ad k, (∀ u ∈ F, a u = 0) →
    (∀ u, Valued.v (a u) ≤ 1) → a ∈ W := by
  let j := RestrictedProduct.structureMap (fun v : Pl k => Ew k v) (fun v => (v.adicCompletionIntegers k : Set (Ew k v))) cofinite
  have hj : Continuous j := (RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite)).continuous
  have h0 : j 0 = 0 := rfl
  have : j ⁻¹' W ∈ 𝓝 (0 : ∀ v : Pl k, (v.adicCompletionIntegers k : Set (Ew k v))) :=
    hj.continuousAt.preimage_mem_nhds (by rw [h0]; exact hW)
  rw [nhds_pi, Filter.mem_pi] at this
  obtain ⟨I, hI, t, ht, hsub⟩ := this
  refine ⟨hI.toFinset, fun a ha hi => ?_⟩
  let y : ∀ v : Pl k, (v.adicCompletionIntegers k : Set (Ew k v)) := fun v => ⟨a v, hi v⟩
  have hy : y ∈ I.pi t := fun v hv => by
    have : y v = 0 := Subtype.ext (ha v (hI.mem_toFinset.2 hv))
    rw [this]; exact mem_of_mem_nhds (ht v)
  have e : j y = a := FiniteAdeleRing.ext _ fun v => rfl
  rw [← e]; exact hsub hy

abbrev localBasisCoord (e : Module.Basis κ k B) (u : Pl k) (y : Ad k ⊗[k] B) (i : κ) : Ew k u :=
  (e.baseChange (Ew k u)).repr (pr B u y) i

def IsIntegralVanishingOn (e : Module.Basis κ k B) (F : Finset (Pl k)) (y : Ad k ⊗[k] B) : Prop :=
  ∀ u i, Valued.v (localBasisCoord e u y i) ≤ 1 ∧ (u ∈ F → localBasisCoord e u y i = 0)

theorem exists_finset_one_add_mem_of_mem_nhds_one (e : Module.Basis κ k B) {W : Set (Ad k ⊗[k] B)} (hW : W ∈ 𝓝 1) :
    ∃ F : Finset (Pl k), ∀ y, IsIntegralVanishingOn e F y → 1 + y ∈ W := by
  have hc : ContinuousAt (fun y : Ad k ⊗[k] B => 1 + y) 0 :=
    (continuous_const_add (1 : Ad k ⊗[k] B)).continuousAt
  have hY : {y : Ad k ⊗[k] B | 1 + y ∈ W} ∈ 𝓝 0 :=
    hc.preimage_mem_nhds (by simp only [add_zero]; exact hW)
  let φ := linHomeo (e.baseChange (Ad k)).equivFun
  have : φ.symm ⁻¹' {y | 1 + y ∈ W} ∈ 𝓝 (0 : κ → Ad k) :=
    φ.symm.continuous.continuousAt.preimage_mem_nhds
      (by rw [show φ.symm 0 = 0 from (e.baseChange (Ad k)).equivFun.symm.map_zero]; exact hY)
  rw [nhds_pi, Filter.mem_pi] at this
  obtain ⟨I, -, t, ht, hsub⟩ := this
  obtain ⟨F, hF⟩ := exists_finset_integral_mem_of_mem_nhds_zero (Filter.iInter_mem.2 fun i => ht i)
  refine ⟨F, fun y hy => ?_⟩
  have h1 : φ y ∈ I.pi t := fun i _ => Set.mem_iInter.1 (hF _ (fun u hu => by
      have := (hy u i).2 hu
      rwa [localBasisCoord, repr_localComponent] at this) fun u => by
      have := (hy u i).1
      rwa [localBasisCoord, repr_localComponent] at this) i
  have := hsub h1
  simpa [φ] using this

theorem isInd : Topology.IsInducing fun x : UnitarySimilitudeGroupType B C => ((x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val, ((x.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val) := by
  have h1 := Units.isInducing_embedProduct (M := Ad k ⊗[k] B)
  have h2 := Topology.IsInducing.subtypeVal (t := (GUs B C : Set (UnitaryTraceComparison.FiniteAdelicUnits k B)))
  have h3 : Topology.IsInducing (Prod.map (id : Ad k ⊗[k] B → Ad k ⊗[k] B) MulOpposite.unop) :=
    ((Homeomorph.refl (Ad k ⊗[k] B)).prodCongr (MulOpposite.opHomeomorph (M := Ad k ⊗[k] B)).symm).isInducing
  exact h3.comp (h1.comp h2)

theorem exists_finset_mem_of_isOpen_subgroup (e : Module.Basis κ k B) (K : Subgroup (UnitarySimilitudeGroupType B C)) (hK : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) :
    ∃ F : Finset (Pl k), ∀ x : UnitarySimilitudeGroupType B C, IsIntegralVanishingOn e F ((x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val - 1) →
      IsIntegralVanishingOn e F (((x.1)⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val - 1) → x ∈ K := by
  have h := hK.mem_nhds K.one_mem
  rw [isInd.nhds_eq_comap, Filter.mem_comap] at h
  obtain ⟨S, hS, hsub⟩ := h
  simp only [OneMemClass.coe_one, Units.val_one, inv_one] at hS
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hS
  obtain ⟨W₁, h₁, W₂, h₂, hW⟩ := hS
  obtain ⟨F₁, hF₁⟩ := exists_finset_one_add_mem_of_mem_nhds_one e h₁
  obtain ⟨F₂, hF₂⟩ := exists_finset_one_add_mem_of_mem_nhds_one e h₂
  refine ⟨F₁ ∪ F₂, fun x hx hx' => hsub (hW ⟨?_, ?_⟩)⟩
  · have := hF₁ _ fun u i => ⟨(hx u i).1, fun hu => (hx u i).2 (Finset.mem_union_left _ hu)⟩
    simpa using this
  · have := hF₂ _ fun u i => ⟨(hx' u i).1, fun hu => (hx' u i).2 (Finset.mem_union_right _ hu)⟩
    simpa using this
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k]

lemma den_int (f : k →ₗ[ℚ] ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ t : 𝓞 k, ∃ n : ℤ, (D : ℚ) * f (t : k) = n := by
  let b := RingOfIntegers.basis k
  let D : ℕ := ∏ i, (f (b i : k)).den
  have D0 : 0 < D := Finset.prod_pos fun i _ => (f _).den_pos
  refine ⟨D, D0, fun t => ?_⟩
  have h1 : ∀ i, ∃ n : ℤ, (D : ℚ) * f (b i : k) = n := fun i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (f (b i : k)).den) (Finset.mem_univ i)
    refine ⟨(f (b i : k)).num * c, ?_⟩
    have h2 : (D : ℚ) = (f (b i : k)).den * c := by exact_mod_cast hc
    have h4 := Rat.mul_den_eq_num (f (b i : k))
    rw [h2]
    push_cast
    linear_combination (c : ℚ) * h4
  choose n hn using h1
  refine ⟨∑ i, b.repr t i * n i, ?_⟩
  have e : (t : k) = ∑ i, (b.repr t i) • ((b i : 𝓞 k) : k) := by
    have := congrArg (algebraMap (𝓞 k) k) (b.sum_repr t).symm
    simpa [map_sum] using this
  rw [e, map_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_left_comm, hn]

theorem exists_rat_of_mem_QA (r : k) (h : algebraMap k (Ad k) r ∈ RationalFiniteAdeles k) : ∃ q : ℚ, r = (q : k) := by
  by_contra hr
  push Not at hr
  let S : Submodule ℚ k := Submodule.span ℚ {1}
  have hrS : r ∉ S := fun hm => by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 hm
    exact hr q (by rw [← hq, Algebra.smul_def, mul_one]; simp)
  obtain ⟨f, hf, hS⟩ := S.exists_dual_map_eq_bot_of_notMem hrS inferInstance
  have hq0 : ∀ q : ℚ, f (q : k) = 0 := fun q =>
    LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 hS
      (Submodule.mem_span_singleton.2 ⟨q, by rw [Algebra.smul_def, mul_one]; simp⟩))
  obtain ⟨D, D0, hD⟩ := den_int f
  set M : ℕ := ⌈|(D : ℚ) * f r|⌉₊ + 1
  have M1 : M ≠ 0 := by simp [M]
  have M0 : (M : k) ≠ 0 := Nat.cast_ne_zero.2 M1
  let g : Ad k → Ad k := fun y => algebraMap k (Ad k) (M : k)⁻¹ * (algebraMap k (Ad k) r - y)
  have hg : Continuous g := continuous_const.mul (continuous_const.sub continuous_id)
  have hO := (hat_open (E := k)).preimage hg
  have hg0 : g (algebraMap k (Ad k) r) = 0 := by simp [g]
  have hr0 : algebraMap k (Ad k) r ∈ g ⁻¹' {x | ∀ w, Valued.v (x w) ≤ 1} := fun w => by
    rw [hg0]; exact (map_zero _ : Valued.v (0 : Ew k w) = 0).le.trans zero_le_one
  obtain ⟨y, hy, ⟨q, rfl⟩⟩ := mem_closure_iff.1 h _ hO hr0
  have e1 : g (((algebraMap k (Ad k)).comp (algebraMap ℚ k)) q) = algebraMap k (Ad k) ((M : k)⁻¹ * (r - (q : k))) := by
    simp [g, map_mul, map_sub]
  have hint : IsIntegral ℤ ((M : k)⁻¹ * (r - (q : k))) := (algebraMap_mem_finiteIntegralAdeles_iff _).1 (by
    have : g (((algebraMap k (Ad k)).comp (algebraMap ℚ k)) q) ∈ finiteIntegralAdeles k := hy
    rwa [e1] at this)
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 k, (t : k) = (M : k)⁻¹ * (r - (q : k)) := ⟨⟨_, hint⟩, rfl⟩
  have e2 : r = q + M * (t : k) := by rw [ht]; field_simp; ring
  obtain ⟨n, hn⟩ := hD t
  have e3 : (D : ℚ) * f r = M * n := by
    have h5 : f ((M : k) * (t : k)) = M * f (t : k) := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [e2, map_add, hq0, zero_add, h5, mul_left_comm, hn]
  have hne : (D : ℚ) * f r ≠ 0 := mul_ne_zero (by exact_mod_cast D0.ne') hf
  have hn0 : n ≠ 0 := fun e => hne (by rw [e3, e]; simp)
  have h1 : (1 : ℚ) ≤ |(n : ℚ)| := by exact_mod_cast Int.one_le_abs hn0
  have h2 : |(D : ℚ) * f r| < M := by
    have := Nat.le_ceil (|(D : ℚ) * f r|)
    simp only [M]; push_cast; linarith
  rw [e3, abs_mul, Nat.abs_cast] at h2
  have hM : (0 : ℚ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero M1)
  nlinarith
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {κ : Type} [Fintype κ]

lemma ex_coord (e : Module.Basis κ k B) : ∃ i, e.repr 1 i ≠ 0 := by
  by_contra h
  push Not at h
  have : e.repr (1 : B) = 0 := Finsupp.ext h
  exact one_ne_zero (e.repr.map_eq_zero_iff.1 this)

lemma scal_of (e : Module.Basis κ k B) (w₀ : Pl k) {s : B} {ν : Ad k}
    (h : (1 : Ad k) ⊗ₜ[k] s = ν ⊗ₜ[k] (1 : B)) : ∃ r : k, s = algebraMap k B r ∧ ν = algebraMap k (Ad k) r := by
  have _ : Nontrivial (Ad k) := (ev w₀).toRingHom.domain_nontrivial
  have ij := (algebraMap k (Ad k)).injective
  have hc : ∀ i, algebraMap k (Ad k) (e.repr s i) = algebraMap k (Ad k) (e.repr 1 i) * ν := fun i => by
    have := congrArg (fun z => (e.baseChange (Ad k)).repr z i) h
    simpa [Algebra.smul_def] using this
  obtain ⟨i₀, c0⟩ := ex_coord e
  have hν : ν = algebraMap k (Ad k) ((e.repr 1 i₀)⁻¹ * e.repr s i₀) := by
    rw [map_mul, hc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ c0, map_one, one_mul]
  refine ⟨_, e.ext_elem fun i => ij ?_, hν⟩
  have hB : ∀ r : k, e.repr (algebraMap k B r) i = e.repr 1 i * r := fun r => by
    rw [Algebra.algebraMap_eq_smul_one (A := B), map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [hc, hν, ← map_mul, hB]

lemma rat_int {a : ℚ} (h : IsIntegral ℤ (a : k)) : ∃ m : ℤ, a = m := by
  have h1 : IsIntegral ℤ (algebraMap ℚ k a) := by simpa using h
  have hi' : IsIntegral ℤ a :=
    (isIntegral_algHom_iff ((Algebra.ofId ℚ k).restrictScalars ℤ) (algebraMap ℚ k).injective).1 h1
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  exact ⟨m, by rw [← hm]; simp⟩

lemma inv_sim {β : B} (hβ : β ≠ 0) {a : k} (h : star β * β = algebraMap k B a) :
    star β⁻¹ * β⁻¹ = algebraMap k B a⁻¹ := by
  have h1 : β * star β = algebraMap k B a := by
    have : β * star β * β = algebraMap k B a * β := by
      rw [mul_assoc, h, Algebra.commutes]
    exact mul_right_cancel₀ hβ this
  rw [star_inv₀, ← mul_inv_rev, h1, map_inv₀]

lemma q_bound (e : Module.Basis κ k B) : ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ (M : ℕ) (a : ℚ), 0 < M → a ≠ 0 →
    M • (1 : Ad k) ⊗ₜ[k] (algebraMap k B (a : k)) ∈ Om e → |a⁻¹| ≤ M * D₀ := by
  obtain ⟨i₀, c0⟩ := ex_coord e
  obtain ⟨D₀, D0, hD⟩ := den_E (e.repr 1 i₀)⁻¹
  refine ⟨D₀, D0, fun M a hM ha h => ?_⟩
  rw [← TensorProduct.tmul_smul, one_tmul_mem_adelicBasisLattice_iff] at h
  have h1 := h i₀
  have h2 := h1.mul hD
  have h3 : e.repr (M • algebraMap k B (a : k)) i₀ * D₀ • (e.repr 1 i₀)⁻¹ = (((M * D₀ : ℕ) * a : ℚ) : k) := by
    rw [Algebra.algebraMap_eq_smul_one, map_nsmul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_mul_mul_comm, mul_assoc ((a : k)), mul_inv_cancel₀ c0]
    push_cast; ring
  rw [h3] at h2
  obtain ⟨m, hm⟩ := rat_int h2
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have hD' : (0 : ℚ) < D₀ := by exact_mod_cast D0
  have m0 : m ≠ 0 := fun e0 => by
    rw [e0] at hm
    have : ((M * D₀ : ℕ) : ℚ) * a ≠ 0 := mul_ne_zero (by push_cast; positivity) ha
    exact this (by simpa using hm)
  have h4 : (1 : ℚ) ≤ |(m : ℚ)| := by exact_mod_cast Int.one_le_abs m0
  have h5 : a⁻¹ = (M * D₀ : ℚ) / m := by
    have : (m : ℚ) ≠ 0 := by exact_mod_cast m0
    rw [eq_div_iff this, ← hm]; push_cast; field_simp
  rw [h5, abs_div, abs_of_pos (by positivity : (0 : ℚ) < M * D₀)]
  exact div_le_self (by positivity) h4
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
section
open scoped NumberField TensorProduct Classical Topology Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {κ : Type} [Fintype κ] {N : ℕ} {S : Finset (Pl k)}

lemma arch_bd (hD : Datum B N C S) (hN : ReducedNormProperties N k B) (e : Module.Basis κ k B) (Q₀ : ℝ) (hQ : 0 ≤ Q₀)
    (φ : k →+* ℂ) (i : κ) : ∃ c : ℝ, ∀ (b : B) (q : ℚ), star b * b = algebraMap k B (q : k) →
      |(q : ℝ)| ≤ Q₀ → ‖φ (e.repr b i)‖ ≤ c := by
  obtain ⟨ψ, h1, h2⟩ := hD.definite φ
  let := φ.toAlgebra
  obtain ⟨Ψ, h⟩ := hN.cx φ ψ h1
  let l := (e.baseChange ℂ).coord i ∘ₗ Ψ.symm.toLinearMap
  refine ⟨∑ j, ∑ j', (1 + Q₀) * ‖l (Matrix.single j j' 1)‖, fun b q hb hq => ?_⟩
  have hM : (ψ b)ᴴ * ψ b = Matrix.scalar _ (q : ℂ) := by
    rw [← h2, ← map_mul, hb, h1, map_ratCast]
  have hent : ∀ j j', ‖ψ b j j'‖ ≤ 1 + Q₀ := fun j j' => by
    have h3 := congrFun (congrFun hM j') j'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq] at h3
    have h4 : ∑ l, ((‖ψ b l j'‖ ^ 2 : ℝ) : ℂ) = q := by
      rw [← h3]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [RCLike.star_def, Complex.conj_mul']
      push_cast; rfl
    have h5 : ∑ l, ‖ψ b l j'‖ ^ 2 = (q : ℝ) := by exact_mod_cast h4
    have h6 : ‖ψ b j j'‖ ^ 2 ≤ (q : ℝ) := by
      rw [← h5]
      exact Finset.single_le_sum (f := fun l => ‖ψ b l j'‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
    have h7 := le_abs_self (q : ℝ)
    nlinarith [sq_nonneg (‖ψ b j j'‖ - 1), norm_nonneg (ψ b j j')]
  have e1 : φ (e.repr b i) = l (ψ b) := by
    have := h 1 b
    rw [one_smul] at this
    simp [l, ← this, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  rw [e1, Matrix.matrix_eq_sum_single (ψ b)]
  simp only [map_sum]
  refine norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun j' _ => ?_
  rw [← mul_one (ψ b j j'), ← smul_eq_mul, ← Matrix.smul_single, map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (hent j j') (norm_nonneg _)

theorem stab_fin (hD : Datum B N C S) (hN : ReducedNormProperties N k B) (K : Subgroup (UnitarySimilitudeGroupType B C))
    (hK : IsCompact (K : Set (UnitarySimilitudeGroupType B C))) (x : UnitarySimilitudeGroupType B C) : {b | b ∈ K ∧ x * b * x⁻¹ ∈ Del B C}.Finite := by
  let e := Module.finBasisOfFinrankEq k B hD.dim
  obtain ⟨w₀, -⟩ := hD.ne
  let val : UnitarySimilitudeGroupType B C → Ad k ⊗[k] B := fun g => (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
  have hv : Continuous val := Units.continuous_val.comp continuous_subtype_val
  have hQ : IsCompact (val '' ((fun b => x * b * x⁻¹) '' K)) := (hK.image (by fun_prop)).image hv
  let dy : Ad k ⊗[k] B → Ad k ⊗[k] B := fun y => dag B (adc C) y * y
  have hdy : Continuous dy := (cont_groupAlgebraAdjoint C).mul continuous_id
  obtain ⟨M₁, p₁, h₁⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e (hQ.image hdy)
  obtain ⟨M₂, p₂, h₂⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e hQ
  obtain ⟨D₀, D0, hD₀⟩ := q_bound e
  have hc := fun φ i => arch_bd hD hN e ((M₁ * D₀ : ℕ) : ℝ) (by positivity) φ i
  choose c hc using hc
  refine Set.Finite.of_finite_image (f := fun b => val (x * b * x⁻¹))
    (((fin_bd e M₂ p₂ c).image fun b => (1 : Ad k) ⊗ₜ[k] b).subset ?_) ?_
  · rintro _ ⟨b, ⟨hb, ⟨β, hβ⟩⟩, rfl⟩
    have e' : (1 : Ad k) ⊗ₜ[k] (β : B) = val (x * b * x⁻¹) := congrArg Units.val hβ
    have e'' : (1 : Ad k) ⊗ₜ[k] ((β : B)⁻¹) = val (x * b⁻¹ * x⁻¹) := by
      have : UnitaryTraceComparison.rationalToFiniteAdelicUnits β⁻¹ = ((x * b⁻¹ * x⁻¹ : UnitarySimilitudeGroupType B C).1 : UnitaryTraceComparison.FiniteAdelicUnits k B) := by
        have e0 : (x * b * x⁻¹)⁻¹ = x * b⁻¹ * x⁻¹ := by group
        rw [map_inv, hβ, ← map_inv, e0]; rfl
      have := congrArg Units.val this
      rwa [show (UnitaryTraceComparison.rationalToFiniteAdelicUnits (E := k) β⁻¹).val = (1 : Ad k) ⊗ₜ[k] ((β : B)⁻¹) by
        rw [← Units.val_inv_eq_inv_val]; rfl] at this
    obtain ⟨ν, hν⟩ := mem_unitarySimilitudes_iff.1 (x * b * x⁻¹ : UnitarySimilitudeGroupType B C).2
    have h3 : (1 : Ad k) ⊗ₜ[k] (star (β : B) * β) = ((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := by
      rw [← hν]
      change _ = dag B (adc C) (val (x * b * x⁻¹)) * val (x * b * x⁻¹)
      rw [← e', dagger_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    obtain ⟨r, hr, hνr⟩ := scal_of e w₀ h3
    obtain ⟨q, hq⟩ := exists_rat_of_mem_QA r (hνr ▸ (ν : RationalFiniteAdeles k).2)
    subst hq
    have q0 : q ≠ 0 := fun h0 => by
      rw [h0] at hr
      simp at hr
    have hin := h₁ _ ⟨val (x * b⁻¹ * x⁻¹), ⟨_, ⟨_, inv_mem hb, rfl⟩, rfl⟩, rfl⟩
    have hdq : dy (val (x * b⁻¹ * x⁻¹)) = (1 : Ad k) ⊗ₜ[k] (algebraMap k B ((q⁻¹ : ℚ) : k)) := by
      simp only [dy]
      rw [← e'', dagger_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, inv_sim β.ne_zero hr]
      push_cast; rfl
    rw [hdq] at hin
    have hb1 := hD₀ M₁ q⁻¹ p₁ (inv_ne_zero q0) hin
    rw [inv_inv] at hb1
    have hb2 : |(q : ℝ)| ≤ ((M₁ * D₀ : ℕ) : ℝ) := by exact_mod_cast hb1
    exact ⟨β, ⟨h₂ _ ⟨_, ⟨_, hb, rfl⟩, e'.symm⟩, fun φ i => hc φ i _ q hr hb2⟩, e'⟩
  · intro a _ b _ h
    have h1 : x * a * x⁻¹ = x * b * x⁻¹ := Subtype.ext (Units.ext h)
    simpa using h1
end UnitarySimilitudeShimura.AdelicSimilitudeGroup
end
end
