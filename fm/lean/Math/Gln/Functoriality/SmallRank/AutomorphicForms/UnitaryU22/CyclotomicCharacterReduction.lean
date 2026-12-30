import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.CyclotomicCharacterStatement
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion od CompletionUnits PrincipalUnits₅ mem_completionUnits_iff_ord mem_completionUnits_iff_valued completion_valued_eq_exp_neg_ord₂ completion_ord_mul completion_ord_zpow completion_ord_eq_iff)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ} {w : Pl F}

theorem res_int (hl : l.Prime) (hq : Nat.card (𝓞 F ⧸ w.asIdeal) = l) (x : 𝓞 F ⧸ w.asIdeal) :
    ∃ n : ℤ, x = n := by
  have fin : Finite (𝓞 F ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hq]; exact hl.ne_zero)
  have : Nontrivial (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  have h1 : addOrderOf (1 : 𝓞 F ⧸ w.asIdeal) = l := by
    have hd := addOrderOf_dvd_natCard (1 : 𝓞 F ⧸ w.asIdeal)
    rw [hq] at hd
    rcases (Nat.dvd_prime hl).1 hd with h | h
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h) one_ne_zero
    · exact h
  have h2 : AddSubgroup.zmultiples (1 : 𝓞 F ⧸ w.asIdeal) = ⊤ := by
    rw [← AddSubgroup.card_eq_iff_eq_top, Nat.card_zmultiples, h1, hq]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (h2 ▸ AddSubgroup.mem_top x)
  exact ⟨k, by rw [← hk, zsmul_one]⟩

theorem lt_one_iff {γ : ℤᵐ⁰} : γ < 1 ↔ γ ≤ exp (-1 : ℤ) := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [zero_lt_iff]
  · rw [← exp_log h, ← exp_zero, exp_lt_exp, exp_le_exp]; omega

theorem approx1 (hl : l.Prime) (hq : Nat.card (𝓞 F ⧸ w.asIdeal) = l) {z : FinitePlaceCompletion w} (hz : Valued.v z ≤ 1) :
    ∃ n : ℤ, Valued.v (z - n) ≤ exp (-1 : ℤ) := by
  have hc : IsClosed {x : FinitePlaceCompletion w | exp (-1 : ℤ) < Valued.v (z - x)} := by
    have := ((WeilDeligneTheory.F.open_le w (-1)).preimage (continuous_sub_left z)).isClosed_compl
    convert this using 1
    ext x; simp [not_le]
  by_contra hn
  push Not at hn
  have key := WeilDeligneTheory.F.int_dense hc (fun a => ?_) hz
  · simp at key
  obtain ⟨n, hn'⟩ := res_int hl hq (Ideal.Quotient.mk _ a)
  have hmem : a - n ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hn']; simp
  have h1 : Valued.v (algebraMap F (FinitePlaceCompletion w) ((a : F) - n)) < 1 := by
    rw [WeilDeligneTheory.F.val_alg]
    have := (w.valuation_lt_one_iff_mem (K := F) (a - n)).2 hmem
    simpa using this
  show exp (-1 : ℤ) < Valued.v (z - algebraMap F _ a)
  by_contra h2
  push Not at h2
  have h3 := hn n
  have e : z - (n : FinitePlaceCompletion w) = (z - algebraMap F _ a) + algebraMap F (FinitePlaceCompletion w) ((a : F) - n) := by
    simp
  rw [e] at h3
  exact absurd h3 (not_lt.2 (Valuation.map_add_le _ h2 (lt_one_iff.1 h1)))

structure Dg (l : ℕ) (w : Pl F) : Prop where
  prime : l.Prime
  card : Nat.card (𝓞 F ⧸ w.asIdeal) = l
  val : Valued.v (l : FinitePlaceCompletion w) = exp (-1 : ℤ)

theorem v_pow (h : Dg l w) (m : ℕ) : Valued.v ((l : FinitePlaceCompletion w) ^ m) = exp (-(m : ℤ)) := by
  rw [map_pow, h.val, ← exp_nsmul]; congr 1; simp

theorem l_ne (h : Dg l w) : (l : FinitePlaceCompletion w) ≠ 0 := fun e => by
  have := h.val; rw [e, map_zero] at this; exact exp_ne_zero this.symm

theorem v_int_le (k : ℤ) : Valued.v (k : FinitePlaceCompletion w) ≤ 1 :=
  WeilDeligneTheory.F.int_le (by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ (FinitePlaceCompletion w) k)))

theorem approx (h : Dg l w) (m : ℕ) {y : FinitePlaceCompletion w} (hy : Valued.v y ≤ 1) :
    ∃ n : ℤ, Valued.v (y - n) ≤ exp (-(m : ℤ)) := by
  induction m with
  | zero => exact ⟨0, by simpa using hy⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := ih
    have hz : Valued.v ((y - n) / (l : FinitePlaceCompletion w) ^ m) ≤ 1 := by
      rw [map_div₀, v_pow h]
      exact div_le_one_of_le₀ hn zero_le
    obtain ⟨k, hk⟩ := approx1 h.prime h.card hz
    refine ⟨n + l ^ m * k, ?_⟩
    have e : y - ((n + l ^ m * k : ℤ) : FinitePlaceCompletion w) = (l : FinitePlaceCompletion w) ^ m * ((y - n) / (l : FinitePlaceCompletion w) ^ m - k) := by
      rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ (l_ne h))]; push_cast; ring
    rw [e, map_mul, v_pow h]
    calc exp (-(m : ℤ)) * Valued.v ((y - n) / (l : FinitePlaceCompletion w) ^ m - k) ≤ exp (-(m : ℤ)) * exp (-1 : ℤ) :=
          by gcongr
      _ = exp (-((m + 1 : ℕ) : ℤ)) := by rw [← exp_add]; congr 1; push_cast; ring

theorem mem_of_v {k : ℤ} (hk : Valued.v (k : FinitePlaceCompletion w) < 1) : (k : 𝓞 F) ∈ w.asIdeal := by
  have := (w.valuation_lt_one_iff_mem (K := F) (k : 𝓞 F)).1
  apply this
  rw [← WeilDeligneTheory.F.val_alg]; simpa using hk

theorem dvd_of_v (h : Dg l w) {m : ℕ} : ∀ {k : ℤ}, Valued.v (k : FinitePlaceCompletion w) ≤ exp (-(m : ℤ)) → (l : ℤ) ^ m ∣ k := by
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    have hlt : Valued.v (k : FinitePlaceCompletion w) < 1 := hk.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)
    have hkw := mem_of_v hlt
    have hlw : ((l : ℤ) : 𝓞 F) ∈ w.asIdeal := mem_of_v (by
      rw [Int.cast_natCast, h.val, ← exp_zero, exp_lt_exp]; omega)
    have hd : (l : ℤ) ∣ k := by
      by_contra hn
      have hc : IsCoprime k (l : ℤ) :=
        ((Nat.prime_iff_prime_int.mp h.prime).coprime_iff_not_dvd.2 hn).symm
      obtain ⟨a, b, e⟩ := hc
      have : (1 : 𝓞 F) ∈ w.asIdeal := by
        have := w.asIdeal.add_mem (w.asIdeal.mul_mem_left (a : 𝓞 F) hkw) (w.asIdeal.mul_mem_left (b : 𝓞 F) hlw)
        rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, e, Int.cast_one] at this; exact this
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
    obtain ⟨k', rfl⟩ := hd
    have : Valued.v (k' : FinitePlaceCompletion w) ≤ exp (-(m : ℤ)) := by
      have e : Valued.v ((l * k' : ℤ) : FinitePlaceCompletion w) = exp (-1 : ℤ) * Valued.v (k' : FinitePlaceCompletion w) := by
        push_cast; rw [map_mul, h.val]
      rw [e] at hk
      calc Valued.v (k' : FinitePlaceCompletion w) = exp (1 : ℤ) * (exp (-1 : ℤ) * Valued.v (k' : FinitePlaceCompletion w)) := by
            rw [← mul_assoc, ← exp_add]; simp
        _ ≤ exp (1 : ℤ) * exp (-((m + 1 : ℕ) : ℤ)) := by gcongr
        _ = exp (-(m : ℤ)) := by rw [← exp_add]; congr 1; push_cast; ring
    rw [pow_succ, mul_comm ((l : ℤ) ^ m)]
    exact mul_dvd_mul_left _ (ih this)
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion od CompletionUnits PrincipalUnits₅ mem_completionUnits_iff_ord mem_completionUnits_iff_valued completion_valued_eq_exp_neg_ord₂ completion_ord_mul completion_ord_zpow completion_ord_eq_iff)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ} {w : Pl F}

def rdZ (h : Dg l w) (m : ℕ) (y : FinitePlaceCompletion w) : ZMod (l ^ m) :=
  if hy : Valued.v y ≤ 1 then ((approx h m hy).choose : ZMod (l ^ m)) else 0

theorem rdZ_eq_of_valued_sub_le (h : Dg l w) {m : ℕ} {y : FinitePlaceCompletion w} {n : ℤ} (hn : Valued.v (y - n) ≤ exp (-(m : ℤ))) :
    rdZ h m y = n := by
  have hy : Valued.v y ≤ 1 := by
    have := Valuation.map_add_le Valued.v (hn.trans (by rw [← exp_zero, exp_le_exp]; omega))
      (v_int_le (w := w) n)
    simpa using this
  rw [rdZ, dif_pos hy]
  have h0 := (approx h m hy).choose_spec
  set n₀ := (approx h m hy).choose
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have : Valued.v (((n - n₀ : ℤ)) : FinitePlaceCompletion w) ≤ exp (-(m : ℤ)) := by
    have e : ((n - n₀ : ℤ) : FinitePlaceCompletion w) = (y - n₀) - (y - n) := by push_cast; ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le h0 hn)
  exact_mod_cast dvd_of_v h this

def rdM (h : Dg l w) (m : ℕ) : CompletionUnits w →* ZMod (l ^ m) where
  toFun a := rdZ h m ((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)
  map_one' := by
    show rdZ h m ((1 : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = 1
    rw [← Int.cast_one (R := ZMod (l ^ m))]
    exact rdZ_eq_of_valued_sub_le h (by simp)
  map_mul' a b := by
    obtain ⟨na, ha⟩ := approx h m (mem_completionUnits_iff_valued.1 a.2).le
    obtain ⟨nb, hb⟩ := approx h m (mem_completionUnits_iff_valued.1 b.2).le
    show rdZ h m (((a : (FinitePlaceCompletion w)ˣ) * (b : (FinitePlaceCompletion w)ˣ) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) =
      rdZ h m ((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) * rdZ h m ((b : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)
    rw [rdZ_eq_of_valued_sub_le h ha, rdZ_eq_of_valued_sub_le h hb, ← Int.cast_mul]
    refine rdZ_eq_of_valued_sub_le h ?_
    have e : ((((a : (FinitePlaceCompletion w)ˣ) * (b : (FinitePlaceCompletion w)ˣ) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) - ((na * nb : ℤ) : FinitePlaceCompletion w)) =
        ((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) * (((b : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) - nb) + (nb : FinitePlaceCompletion w) * (((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) - na) := by
      push_cast; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, mem_completionUnits_iff_valued.1 a.2, one_mul]; exact hb
    · rw [map_mul]
      calc Valued.v (nb : FinitePlaceCompletion w) * Valued.v (((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) - na) ≤ 1 * Valued.v (((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) - na) := by
            gcongr; exact v_int_le nb
        _ ≤ _ := by rw [one_mul]; exact ha

def unitReductionModPow (h : Dg l w) (m : ℕ) : CompletionUnits w →* (ZMod (l ^ m))ˣ := (rdM h m).toHomUnits

def lu (h : Dg l w) : (FinitePlaceCompletion w)ˣ := Units.mk0 (l : FinitePlaceCompletion w) (l_ne h)
theorem od_lu_eq_one (h : Dg l w) : od (lu h) = 1 := completion_ord_eq_iff.2 (by simpa [lu] using h.val)

def up (h : Dg l w) : (FinitePlaceCompletion w)ˣ →* CompletionUnits w where
  toFun a := ⟨a * lu h ^ (-od a), WeilDeligneTheory.F.split (od_lu_eq_one h) a⟩
  map_one' := Subtype.ext (by show (1 : (FinitePlaceCompletion w)ˣ) * lu h ^ (-od 1) = 1; simp [od])
  map_mul' a b := Subtype.ext (by
    show a * b * lu h ^ (-od (a * b)) = a * lu h ^ (-od a) * (b * lu h ^ (-od b))
    rw [completion_ord_mul, neg_add, zpow_add]; exact mul_mul_mul_comm _ _ _ _)

def cl (h : Dg l w) (m : ℕ) : (FinitePlaceCompletion w)ˣ →* (ZMod (l ^ m))ˣ := ((unitReductionModPow h m).comp (up h))⁻¹

theorem up_of (h : Dg l w) {y : (FinitePlaceCompletion w)ˣ} (hy : Valued.v (y : FinitePlaceCompletion w) = 1) : ((up h y : CompletionUnits w) : (FinitePlaceCompletion w)ˣ) = y := by
  have : od y = 0 := completion_ord_eq_iff.2 (by simpa using hy)
  show y * lu h ^ (-od y) = y
  rw [this]; simp

theorem cl_spec (h : Dg l w) (m : ℕ) {y : (FinitePlaceCompletion w)ˣ} (hy : Valued.v (y : FinitePlaceCompletion w) = 1) {n : ℤ}
    (hn : Valued.v ((y : FinitePlaceCompletion w) - n) ≤ exp (-(m : ℤ))) : ((cl h m y : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) * n = 1 := by
  have e : ((unitReductionModPow h m (up h y) : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) = n := by
    show rdZ h m (((up h y : CompletionUnits w) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = n
    rw [up_of h hy]; exact rdZ_eq_of_valued_sub_le h hn
  show (((unitReductionModPow h m (up h y))⁻¹ : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) * n = 1
  rw [← e, Units.inv_mul]

theorem cl_one (h : Dg l w) (m : ℕ) {y : (FinitePlaceCompletion w)ˣ} (hy : Valued.v (y : FinitePlaceCompletion w) = 1)
    (h1 : Valued.v ((y : FinitePlaceCompletion w) - 1) ≤ exp (-(m : ℤ))) : cl h m y = 1 := by
  have := cl_spec h m hy (n := 1) (by simpa using h1)
  ext; simpa using this

theorem coprime_q (hl : l.Prime) (h : (l : 𝓞 F) ∉ w.asIdeal) : Nat.Coprime (Ideal.absNorm w.asIdeal) l := by
  haveI := w.isMaximal
  letI : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hne : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have hc : Ideal.absNorm w.asIdeal = Nat.card (𝓞 F ⧸ w.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : Finite (𝓞 F ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (hc ▸ hne)
  letI := Fintype.ofFinite (𝓞 F ⧸ w.asIdeal)
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 F ⧸ w.asIdeal)
  have hpp : p.Prime := CharP.char_is_prime (𝓞 F ⧸ w.asIdeal) p
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 F ⧸ w.asIdeal) p
  rw [hc, Nat.card_eq_fintype_card, hn]
  refine Nat.Coprime.pow_left _ ((Nat.coprime_primes hpp hl).2 fun e => h ?_)
  subst e
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact CharP.cast_eq_zero _ _

def qU (hl : l.Prime) (h : (l : 𝓞 F) ∉ w.asIdeal) (m : ℕ) : (ZMod (l ^ m))ˣ :=
  ZMod.unitOfCoprime _ ((coprime_q hl h).pow_right m)

def cq (hl : l.Prime) (h : (l : 𝓞 F) ∉ w.asIdeal) (m : ℕ) : (FinitePlaceCompletion w)ˣ →* (ZMod (l ^ m))ˣ where
  toFun a := qU hl h m ^ od a
  map_one' := by simp [od]
  map_mul' a b := by rw [completion_ord_mul, zpow_add]

theorem cq_eq_one_of_valued_eq_one (hl : l.Prime) (h : (l : 𝓞 F) ∉ w.asIdeal) (m : ℕ) {y : (FinitePlaceCompletion w)ˣ}
    (hy : Valued.v (y : FinitePlaceCompletion w) = 1) : cq hl h m y = 1 := by
  have : od y = 0 := completion_ord_eq_iff.2 (by simpa using hy)
  show qU hl h m ^ od y = 1
  rw [this, zpow_zero]

theorem cq_eq_absNorm_of_od_eq_one (hl : l.Prime) (h : (l : 𝓞 F) ∉ w.asIdeal) (m : ℕ) {y : (FinitePlaceCompletion w)ˣ} (hy : od y = 1) :
    ((cq hl h m y : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) = (Ideal.absNorm w.asIdeal : ZMod (l ^ m)) := by
  show ((qU hl h m ^ od y : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) = _
  rw [hy, zpow_one]; rfl
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ} {w : Pl F}

theorem fib_pos [IsTotallyComplex F] {a : F} (ha : a ≠ 0) (v : InfinitePlace F) :
    ∃ r : ℝ, 0 < r ∧ ∏ φ ∈ Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = v), φ a = r := by
  set φ₀ := v.embedding with hφ
  have hm : InfinitePlace.mk φ₀ = v := InfinitePlace.mk_embedding v
  have hne : ComplexEmbedding.conjugate φ₀ ≠ φ₀ := fun e =>
    (InfinitePlace.isComplex_iff.1 (IsTotallyComplex.isComplex v)) e
  have hf : Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = v) = {φ₀, ComplexEmbedding.conjugate φ₀} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [← hm, InfinitePlace.mk_eq_iff]
    constructor
    · rintro (e | e)
      · exact .inl e
      · exact .inr (by rw [← e]; exact (star_star φ).symm)
    · rintro (e | e)
      · exact .inl e
      · exact .inr (by rw [e]; exact star_star φ₀)
  have h0 : φ₀ a ≠ 0 := (map_ne_zero _).2 ha
  refine ⟨Complex.normSq (φ₀ a), Complex.normSq_pos.2 h0, ?_⟩
  rw [hf, Finset.prod_pair hne.symm, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj]

theorem norm_pos' [IsTotallyComplex F] {a : F} (ha : a ≠ 0) : 0 < Algebra.norm ℚ a := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ a
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun f : F →+* ℂ => f a) (fun φ => φ a)
    (fun _ => by simp [RingHom.equivRatAlgHom_apply]),
    ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : F →+* ℂ => φ a)] at h
  choose r r0 hr using fib_pos (F := F) ha
  simp only [hr] at h
  have h2 : ((Algebra.norm ℚ a : ℚ) : ℝ) = ∏ v, r v := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, ← h]; simp
  have : (0 : ℝ) < ((Algebra.norm ℚ a : ℚ) : ℝ) := h2 ▸ Finset.prod_pos fun v _ => r0 v
  exact_mod_cast this

def cnt (w : Pl F) (b : 𝓞 F) : ℕ := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {b})).factors

theorem span_ne {b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {b} ≠ (0 : Ideal (𝓞 F)) := by
  simpa using hb

theorem cnt_fin {b : 𝓞 F} (hb : b ≠ 0) : {w : Pl F | cnt w b ≠ 0}.Finite := by
  refine (Ideal.hasFiniteMulSupport (span_ne hb)).subset fun w hw => ?_
  show w.maxPowDividing _ ≠ 1
  intro e
  have h1 : w.asIdeal ^ cnt w b ≤ w.asIdeal := Ideal.pow_le_self hw
  rw [show w.asIdeal ^ cnt w b = 1 from e, Ideal.one_eq_top, top_le_iff] at h1
  exact w.isPrime.ne_top h1

theorem abs_norm_eq {b : 𝓞 F} (hb : b ≠ 0) :
    (Algebra.norm ℤ b).natAbs = ∏ᶠ w : Pl F, Ideal.absNorm w.asIdeal ^ cnt w b := by
  rw [← Ideal.absNorm_span_singleton b]
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_factorization (span_ne hb)]
  rw [map_finprod _ (Ideal.hasFiniteMulSupport (span_ne hb))]
  refine finprod_congr fun w => ?_
  simp [HeightOneSpectrum.maxPowDividing, map_pow, cnt]

theorem v_b {b : 𝓞 F} (hb : b ≠ 0) : Valued.v (algebraMap F (FinitePlaceCompletion w) b) = exp (-(cnt w b : ℤ)) := by
  rw [WeilDeligneTheory.F.val_alg, HeightOneSpectrum.valuation_of_algebraMap, w.intValuation_if_neg hb]; rfl
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {l : ℕ} [Fact l.Prime]

abbrev IntegralClosureModPow (l m : ℕ) [Fact l.Prime] : Type := Ol l ⧸ Ideal.span {(l : Ol l) ^ m}

theorem v_l_lt : Valued.v (l : Ql l) < 1 := by
  rw [PadicAlgCl.valuation_p]
  have h1 : (1 : NNReal) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  rw [one_div]; exact inv_lt_one_of_one_lt₀ h1

theorem valued_coe_integer_le_one (r : Ol l) : Valued.v (r : Ql l) ≤ 1 := r.2

theorem pow_surjective_units_integralClosureModPow (m n : ℕ) (hn : n ≠ 0) : Function.Surjective fun a : (IntegralClosureModPow l m)ˣ => a ^ n := by
  intro a
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (IntegralClosureModPow l 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    exact ⟨a, Subsingleton.elim _ _⟩
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a : IntegralClosureModPow l m)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((a⁻¹ : (IntegralClosureModPow l m)ˣ) : IntegralClosureModPow l m)
  have h1 : Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) (r * s) = 1 := by
    rw [map_mul, hr, hs]; simp
  have h2 : r * s - 1 ∈ Ideal.span {(l : Ol l) ^ m} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, map_one, sub_self]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
  have e : ((r : Ql l)) * s = 1 + t * (l : Ql l) ^ m := by
    have := congrArg (fun x : Ol l => (x : Ql l)) ht
    push_cast at this
    linear_combination (-1 : Ql l) * this
  have hx : Valued.v ((t : Ql l) * (l : Ql l) ^ m) < 1 := by
    rw [map_mul, map_pow]
    calc Valued.v (t : Ql l) * Valued.v (l : Ql l) ^ m ≤ 1 * Valued.v (l : Ql l) ^ m := by
          gcongr; exact valued_coe_integer_le_one t
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le v_l_lt hm.ne'
  have hv1 : Valued.v (r : Ql l) * Valued.v (s : Ql l) = 1 := by
    rw [← map_mul, e]; exact Valuation.map_one_add_of_lt _ hx
  have hv : Valued.v (r : Ql l) = 1 := le_antisymm (valued_coe_integer_le_one r) (by
    calc (1 : NNReal) = Valued.v (r : Ql l) * Valued.v (s : Ql l) := hv1.symm
      _ ≤ Valued.v (r : Ql l) * 1 := by gcongr; exact valued_coe_integer_le_one s
      _ = _ := mul_one _)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (r : Ql l) (Nat.pos_of_ne_zero hn)
  have hzv : Valued.v z = 1 := by
    have : Valued.v z ^ n = 1 := by rw [← map_pow, hz, hv]
    exact (pow_eq_one_iff_of_nonneg zero_le hn).1 this
  let zz : Ol l := ⟨z, hzv.le⟩
  have hzz : zz ^ n = r := Subtype.ext (by simpa [zz] using hz)
  have hu : (Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) zz) ^ n = a := by
    rw [← map_pow, hzz, hr]
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) zz) :=
    (isUnit_pow_iff hn).1 (hu ▸ a.isUnit)
  obtain ⟨b, hb⟩ := hunit
  exact ⟨b, Units.ext (by simpa [hb] using hu)⟩

def zHom {A : Type} [CommRing A] {l m : ℕ} (h : (l : A) ^ m = 0) : ZMod (l ^ m) →+* A :=
  (Ideal.Quotient.lift (Ideal.span {((l ^ m : ℕ) : ℤ)}) (Int.castRingHom A) (fun a ha => by
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [h])).comp (Int.quotientSpanNatEquivZMod (l ^ m)).symm.toRingHom

theorem prime_pow_eq_zero_integralClosureModPow (m : ℕ) : (l : IntegralClosureModPow l m) ^ m = 0 := by
  have h := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ((l : Ol l) ^ m))
  rw [map_pow, map_natCast] at h
  exact h

def lf {m : ℕ} (d : (IntegralClosureModPow l m)ˣ) : Ol l := (Ideal.Quotient.mk_surjective (d : IntegralClosureModPow l m)).choose
theorem quotient_mk_lf {m : ℕ} (d : (IntegralClosureModPow l m)ˣ) : Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) (lf d) = d :=
  (Ideal.Quotient.mk_surjective (d : IntegralClosureModPow l m)).choose_spec

def integersInclusion₃ (E : Cf l) : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right

theorem key_cong {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A] {m : ℕ} (hA : (l : A) ^ m = 0) {r r' : OE E}
    (h : Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) (integersInclusion₃ E r) = Ideal.Quotient.mk _ (integersInclusion₃ E r')) :
    algebraMap (OE E) A r = algebraMap (OE E) A r' := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have e : (t : Ql l) * (l : Ql l) ^ m = (r : Ql l) - r' := by
    have := congrArg (fun x : Ol l => (x : Ql l)) ht
    push_cast at this
    exact this
  have hE : (t : Ql l) ∈ E := by
    have e2 : (t : Ql l) = ((r : Ql l) - r') / (l : Ql l) ^ m := by
      rw [← e, mul_div_cancel_right₀ _ (pow_ne_zero _ l0)]
    rw [e2]
    exact E.div_mem (E.sub_mem (Subring.mem_inf.1 r.2).1 (Subring.mem_inf.1 r'.2).1)
      (pow_mem (natCast_mem E l) m)
  let t' : OE E := ⟨t, Subring.mem_inf.2 ⟨hE, t.2⟩⟩
  have e3 : r = r' + t' * (l : OE E) ^ m := Subtype.ext (by
    show (r : Ql l) = r' + t * (l : Ql l) ^ m
    rw [e]; ring)
  rw [e3, map_add, map_mul, map_pow, map_natCast, hA, mul_zero, add_zero]

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {m : ℕ}

theorem rc_of {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A] (hA : (l : A) ^ m = 0)
    (μ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (IntegralClosureModPow l m)ˣ) (ho : IsOpen (μ.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ))
    (ht : ∀ a : Fˣ, μ (AutomorphicRepresentationsGL.principalIdele₂ F a).2 = 1) (hE : ∀ x, (lf (μ x) : Ql l) ∈ E) :
    ∃ ψ : LocalGlobalTorsion.RC F A, (∀ a, ∃ o : OE E, (ψ.η a : A) = algebraMap _ _ o) ∧ (∀ x, μ x = 1 → ψ.η x = 1) ∧
      ∀ x (k : ℤ), ((μ x : (IntegralClosureModPow l m)ˣ) : IntegralClosureModPow l m) = (k : IntegralClosureModPow l m) → (ψ.η x : A) = k := by
  let g : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ → OE E := fun x => ⟨lf (μ x), Subring.mem_inf.2 ⟨hE x, (lf (μ x)).2⟩⟩
  have hg : ∀ x, Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) (integersInclusion₃ E (g x)) = ((μ x : (IntegralClosureModPow l m)ˣ) : IntegralClosureModPow l m) :=
    fun x => quotient_mk_lf (μ x)
  have hk : ∀ x (k : ℤ), ((μ x : (IntegralClosureModPow l m)ˣ) : IntegralClosureModPow l m) = (k : IntegralClosureModPow l m) → algebraMap (OE E) A (g x) = k := fun x k e => by
    rw [← map_intCast (algebraMap (OE E) A)]
    refine key_cong hA ?_
    rw [hg, e, map_intCast, map_intCast]
  have h1 : ∀ x, μ x = 1 → algebraMap (OE E) A (g x) = 1 := fun x e => by
    have := hk x 1 (by rw [e]; simp)
    simpa using this
  let f : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* A :=
    { toFun := fun x => algebraMap (OE E) A (g x)
      map_one' := h1 1 (map_one μ)
      map_mul' := fun x y => by
        rw [← map_mul]
        refine key_cong hA ?_
        rw [hg, map_mul, Units.val_mul, map_mul, map_mul, hg, hg] }
  have hker : ∀ x, μ x = 1 → f.toHomUnits x = 1 := fun x e => Units.ext (by
    rw [MonoidHom.coe_toHomUnits]; exact h1 x e)
  refine ⟨⟨f.toHomUnits, Subgroup.isOpen_mono (fun x hx => MonoidHom.mem_ker.2 (hker x (MonoidHom.mem_ker.1 hx))) ho,
    fun a => hker _ (ht a)⟩, fun a => ⟨g a, MonoidHom.coe_toHomUnits f a⟩, hker, fun x k e => ?_⟩
  exact (MonoidHom.coe_toHomUnits f x).trans (hk x k e)
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlaceLiesOverAlong₂ Ex PlacesOverHom exT isContinuousExtension_placesOverHom mem_placesOverHom)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
section gen
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {c : K →+* L} {v : Pl K} {w : Pl L}
  {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w} {l : ℕ}

theorem ex_val1 (h : Dg l w) (ho : PlaceLiesOverAlong₂ c v w) (hf : Ex c f) (a : FinitePlaceCompletion v) : Valued.v (f a) = Valued.v a := by
  obtain ⟨e, he, hv⟩ := hf.val ho
  have h1 := hv (l : FinitePlaceCompletion v)
  rw [map_natCast, h.val] at h1
  have g0 : Valued.v (l : FinitePlaceCompletion v) ≠ 0 := fun z => by
    rw [z, zero_pow he] at h1; exact exp_ne_zero h1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v (l : FinitePlaceCompletion v) = exp k := ⟨_, (exp_log g0).symm⟩
  rw [hk, ← exp_nsmul, exp_inj] at h1
  have e1 : e = 1 := by
    have : (e : ℤ) ∣ 1 := ⟨-k, by simp at h1; linarith⟩
    exact Nat.dvd_one.1 (by exact_mod_cast this)
  rw [hv a, e1, pow_one]

theorem ex_surj (h : Dg l w) (hf : Ex c f) : Function.Surjective f := by
  have hc : IsClosed (f '' {x : FinitePlaceCompletion v | Valued.v x ≤ 1}) := ((WeilDeligneTheory.F.compact_O v).image hf.1).isClosed
  have key : ∀ z : FinitePlaceCompletion w, Valued.v z ≤ 1 → z ∈ f '' {x : FinitePlaceCompletion v | Valued.v x ≤ 1} := fun z hz => by
    by_contra hn
    obtain ⟨n, hn⟩ := WeilDeligneTheory.F.small w (((continuous_add_const z).tendsto' 0 z (by simp)) (hc.isOpen_compl.mem_nhds hn))
    obtain ⟨k, hk⟩ := approx h n.natAbs hz
    have e : Valued.v ((k : FinitePlaceCompletion w) - z) ≤ exp n := by
      rw [Valuation.map_sub_swap]; exact hk.trans (exp_le_exp.2 (by omega))
    refine hn _ e ⟨(k : FinitePlaceCompletion v), v_int_le k, ?_⟩
    simp
  intro z
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, map_zero f⟩
  have hv0 : Valued.v z ≠ 0 := (Valuation.ne_zero_iff _).2 z0
  obtain ⟨t, ht⟩ : ∃ t : ℤ, Valued.v z = exp t := ⟨_, (exp_log hv0).symm⟩
  have : Valued.v ((l : FinitePlaceCompletion w) ^ t.toNat * z) ≤ 1 := by
    rw [map_mul, v_pow h, ht, ← exp_add, ← exp_zero, exp_le_exp]; omega
  obtain ⟨y, -, hy⟩ := key _ this
  refine ⟨y / (l : FinitePlaceCompletion v) ^ t.toNat, ?_⟩
  rw [map_div₀, hy, map_pow, map_natCast, mul_div_cancel_left₀ _ (pow_ne_zero _ (l_ne h))]

theorem norm_eq_of_surjective (hs : Function.Surjective f) (y : FinitePlaceCompletion v) : letI := f.toAlgebra; Algebra.norm (FinitePlaceCompletion v) (f y) = y := by
  letI := f.toAlgebra
  have h1 : Module.finrank (FinitePlaceCompletion v) (FinitePlaceCompletion w) = 1 := finrank_eq_one (1 : FinitePlaceCompletion w) one_ne_zero fun z => by
    obtain ⟨y, rfl⟩ := hs z
    exact ⟨y, by rw [Algebra.smul_def, mul_one]; rfl⟩
  have := Algebra.norm_algebraMap (R := FinitePlaceCompletion v) (S := FinitePlaceCompletion w) y
  rwa [h1, pow_one] at this
end gen
variable {F : Type} [Field F] [NumberField F] {l : ℕ}

def vOf (hl : l.Prime) : Pl ℚ where
  asIdeal := (Ideal.span {(l : ℤ)}).comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)
  isPrime := by
    have := (Ideal.span_singleton_prime (by exact_mod_cast hl.ne_zero)).2 (Nat.prime_iff_prime_int.mp hl)
    exact Ideal.comap_isPrime _ _
  ne_bot := fun e => by
    have h1 : (l : 𝓞 ℚ) ∈ (Ideal.span {(l : ℤ)}).comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) := by
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]; simp
    rw [e, Ideal.mem_bot] at h1
    exact hl.ne_zero (by exact_mod_cast h1)

theorem mem_vOf (hl : l.Prime) {x : 𝓞 ℚ} : x ∈ (vOf hl).asIdeal ↔ (l : ℤ) ∣ Rat.ringOfIntegersEquiv x := by
  show (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) x ∈ Ideal.span {(l : ℤ)} ↔ _
  rw [Ideal.mem_span_singleton]; rfl

theorem map_e (x : 𝓞 ℚ) : RingOfIntegers.mapRingHom (algebraMap ℚ F) x = ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 F) := by
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
  simp [map_intCast]

theorem ov_iff_mem_asIdeal (hl : l.Prime) {w : Pl F} : PlaceLiesOverAlong₂ (algebraMap ℚ F) (vOf hl) w ↔ (l : 𝓞 F) ∈ w.asIdeal := by
  constructor
  · intro h
    have h1 : (l : 𝓞 ℚ) ∈ (vOf hl).asIdeal := (mem_vOf hl).2 (by simp)
    rw [← h, Ideal.mem_comap, map_natCast] at h1
    exact h1
  · intro h
    ext x
    rw [Ideal.mem_comap, mem_vOf, map_e]
    constructor
    · intro hx
      by_contra hn
      obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.mp hl).coprime_iff_not_dvd.2 hn
      have h1 : (1 : 𝓞 F) ∈ w.asIdeal := by
        have h2 := w.asIdeal.add_mem (w.asIdeal.mul_mem_left (a : 𝓞 F) h) (w.asIdeal.mul_mem_left (b : 𝓞 F) hx)
        have e' := congrArg (Int.cast : ℤ → 𝓞 F) e
        push_cast at e'; rwa [e'] at h2
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    · rintro ⟨k, hk⟩
      rw [hk]; push_cast; exact w.asIdeal.mul_mem_right _ h

variable (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w)
include hS
theorem norm_loc (a : F) : ∃ y : PlacesOverHom (algebraMap ℚ F) (vOf hl) → FinitePlaceCompletion (vOf hl),
    (∀ u, exT u (y u) = algebraMap F (FinitePlaceCompletion u.1) a) ∧
      algebraMap ℚ (FinitePlaceCompletion (vOf hl)) (Algebra.norm ℚ a) = ∏ u, y u := by
  have hs : ∀ u : PlacesOverHom (algebraMap ℚ F) (vOf hl), Function.Surjective (exT u) := fun u =>
    ex_surj (hS _ ((ov_iff_mem_asIdeal hl).1 (mem_placesOverHom.1 u.2))) (isContinuousExtension_placesOverHom u)
  choose y hy using fun u => hs u (algebraMap F (FinitePlaceCompletion u.1) a)
  refine ⟨y, hy, ?_⟩
  have h2 := WeilDeligneTheory.F.norm_prod (c := algebraMap ℚ F) (vOf hl) a
  have e2 : ∀ u : PlacesOverHom (algebraMap ℚ F) (vOf hl), (letI := (exT u).toAlgebra;
      Algebra.norm (FinitePlaceCompletion (vOf hl)) (algebraMap F (FinitePlaceCompletion u.1) a)) = y u := fun u => by
    rw [← hy u]; exact norm_eq_of_surjective (hs u) (y u)
  rw [Finset.prod_congr rfl fun u _ => e2 u] at h2
  have ei : (algebraMap ℚ F).toAlgebra = (inferInstance : Algebra ℚ F) := Subsingleton.elim _ _
  have gen : ∀ (g g' : ℚ →+* FinitePlaceCompletion (vOf hl)) (x x' : ℚ), x = x' → g x = g' x' := fun g g' x x' e => by
    rw [e, Subsingleton.elim g g']
  rw [← h2]
  refine gen _ _ _ _ ?_
  rw [ei]
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlaceLiesOverAlong₂ Ex PlacesOverHom exT isContinuousExtension_placesOverHom mem_placesOverHom)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ}

def PrimeToLNorm (l : ℕ) (b : 𝓞 F) : ℕ :=
  ∏ᶠ w : Pl F, if (l : 𝓞 F) ∈ w.asIdeal then 1 else Ideal.absNorm w.asIdeal ^ cnt w b

theorem absNorm_eq_of_isDegreeOneUnramified {w : Pl F} (h : Dg l w) : Ideal.absNorm w.asIdeal = l := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact h.card

theorem prod_cong {K : Type} [Field K] [NumberField K] {v : Pl K} {ι : Type} (s : Finset ι) (x : ι → FinitePlaceCompletion v) (k : ι → ℤ) {γ : ℤᵐ⁰}
    (hx : ∀ i ∈ s, Valued.v (x i) ≤ 1) (h : ∀ i ∈ s, Valued.v (x i - k i) ≤ γ) (h1 : 0 < γ) :
    Valued.v (∏ i ∈ s, x i - ((∏ i ∈ s, k i : ℤ) : FinitePlaceCompletion v)) ≤ γ := by
  induction s using Finset.induction_on with
  | empty => simp [h1.le]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have i1 := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)) (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have e : x a * ∏ i ∈ s, x i - ((k a * ∏ i ∈ s, k i : ℤ) : FinitePlaceCompletion v) =
        x a * (∏ i ∈ s, x i - ((∏ i ∈ s, k i : ℤ) : FinitePlaceCompletion v)) + ((∏ i ∈ s, k i : ℤ) : FinitePlaceCompletion v) * (x a - k a) := by
      push_cast; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      calc _ ≤ 1 * Valued.v (∏ i ∈ s, x i - ((∏ i ∈ s, k i : ℤ) : FinitePlaceCompletion v)) := by
            gcongr; exact hx a (Finset.mem_insert_self _ _)
        _ ≤ γ := by rw [one_mul]; exact i1
    · rw [map_mul]
      calc _ ≤ 1 * Valued.v (x a - k a) := by gcongr; exact v_int_le _
        _ ≤ γ := by rw [one_mul]; exact h a (Finset.mem_insert_self _ _)

variable (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w)
include hS

theorem N_eq {b : 𝓞 F} (hb : b ≠ 0) : (Algebra.norm ℤ b).natAbs =
    PrimeToLNorm l b * l ^ ∑ w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl), cnt w b := by
  have f1 : (Function.mulSupport fun w : Pl F => if (l : 𝓞 F) ∈ w.asIdeal then 1 else
      Ideal.absNorm w.asIdeal ^ cnt w b).Finite := (cnt_fin hb).subset fun w hw => by
    intro e; apply hw; simp [show cnt w b = 0 from e]
  have f2 : (Function.mulSupport fun w : Pl F => if (l : 𝓞 F) ∈ w.asIdeal then l ^ cnt w b else 1).Finite :=
    (cnt_fin hb).subset fun w hw => by
      intro e; apply hw; simp [show cnt w b = 0 from e]
  have e1 : (∏ᶠ w : Pl F, Ideal.absNorm w.asIdeal ^ cnt w b) =
      ∏ᶠ w : Pl F, (if (l : 𝓞 F) ∈ w.asIdeal then 1 else Ideal.absNorm w.asIdeal ^ cnt w b) *
        (if (l : 𝓞 F) ∈ w.asIdeal then l ^ cnt w b else 1) := finprod_congr fun w => by
    by_cases h : (l : 𝓞 F) ∈ w.asIdeal
    · simp [h, absNorm_eq_of_isDegreeOneUnramified (hS w h)]
    · simp [h]
  rw [abs_norm_eq hb, e1, finprod_mul_distrib f1 f2, PrimeToLNorm]
  congr 1
  rw [finprod_eq_prod_of_mulSupport_subset (s := PlacesOverHom (algebraMap ℚ F) (vOf hl)) _ fun w hw => by
    rw [Finset.mem_coe, mem_placesOverHom, ov_iff_mem_asIdeal hl]
    by_contra h; exact hw (by simp [h]), ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun w hw => by
    rw [if_pos ((ov_iff_mem_asIdeal hl).1 (mem_placesOverHom.1 hw))]

theorem exists_pow_dvd_Qn_sub_prod [IsCMField F] (m : ℕ) {b : 𝓞 F} (hb : b ≠ 0) : ∃ n : Pl F → ℤ,
    (∀ w, (l : 𝓞 F) ∈ w.asIdeal →
      Valued.v (algebraMap F (FinitePlaceCompletion w) b / (l : FinitePlaceCompletion w) ^ cnt w b - n w) ≤ exp (-(m : ℤ))) ∧
    (l : ℤ) ^ m ∣ (PrimeToLNorm l b : ℤ) - ∏ w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl), n w := by
  have hd : ∀ u : PlacesOverHom (algebraMap ℚ F) (vOf hl), Dg l u.1 := fun u => hS _ ((ov_iff_mem_asIdeal hl).1 (mem_placesOverHom.1 u.2))
  have ho : ∀ u : PlacesOverHom (algebraMap ℚ F) (vOf hl), PlaceLiesOverAlong₂ (algebraMap ℚ F) (vOf hl) u.1 := fun u => mem_placesOverHom.1 u.2
  have huv : ∀ w : Pl F, Dg l w → Valued.v (algebraMap F (FinitePlaceCompletion w) b / (l : FinitePlaceCompletion w) ^ cnt w b) = 1 := fun w h => by
    rw [map_div₀, v_b hb, v_pow h]; exact div_self exp_ne_zero
  have hn : ∀ w : Pl F, ∃ k : ℤ, (l : 𝓞 F) ∈ w.asIdeal →
      Valued.v (algebraMap F (FinitePlaceCompletion w) b / (l : FinitePlaceCompletion w) ^ cnt w b - k) ≤ exp (-(m : ℤ)) := fun w => by
    by_cases h : (l : 𝓞 F) ∈ w.asIdeal
    · obtain ⟨k, hk⟩ := approx (hS w h) m (huv w (hS w h)).le
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun e => absurd e h⟩
  choose n hn using hn
  refine ⟨n, hn, ?_⟩
  obtain ⟨y, hy, hN⟩ := norm_loc hl hS (b : F)
  let y' : PlacesOverHom (algebraMap ℚ F) (vOf hl) → FinitePlaceCompletion (vOf hl) := fun u => y u / (l : FinitePlaceCompletion (vOf hl)) ^ cnt u.1 b
  have hf : ∀ u, exT u (y' u) = algebraMap F (FinitePlaceCompletion u.1) b / (l : FinitePlaceCompletion u.1) ^ cnt u.1 b := fun u => by
    simp only [y']; rw [map_div₀, hy, map_pow, map_natCast]
  have hv1 : ∀ u, Valued.v (y' u) ≤ 1 := fun u => by
    rw [← ex_val1 (hd u) (ho u) (isContinuousExtension_placesOverHom u), hf, huv _ (hd u)]
  have hv2 : ∀ u, Valued.v (y' u - n u.1) ≤ exp (-(m : ℤ)) := fun u => by
    rw [← ex_val1 (hd u) (ho u) (isContinuousExtension_placesOverHom u), map_sub, hf, map_intCast]
    exact hn _ ((ov_iff_mem_asIdeal hl).1 (ho u))
  have hp := prod_cong Finset.univ y' (fun u => n u.1) (fun u _ => hv1 u) (fun u _ => hv2 u)
    (zero_lt_iff.2 exp_ne_zero)
  have b0 : (b : F) ≠ 0 := by simpa using hb
  have hpos : 0 < Algebra.norm ℤ b := by
    have := norm_pos' b0
    rw [← Algebra.coe_norm_int] at this
    exact_mod_cast this
  have hnat : Algebra.norm ℚ (b : F) = (((Algebra.norm ℤ b).natAbs : ℕ) : ℚ) := by
    rw [← Algebra.coe_norm_int]
    have : (((Algebra.norm ℤ b).natAbs : ℕ) : ℤ) = Algebra.norm ℤ b := Int.natAbs_of_nonneg hpos.le
    calc ((Algebra.norm ℤ b : ℤ) : ℚ) = ((((Algebra.norm ℤ b).natAbs : ℕ) : ℤ) : ℚ) := by rw [this]
      _ = _ := Int.cast_natCast _
  have l0 : (l : FinitePlaceCompletion (vOf hl)) ≠ 0 := by
    have := hd
    exact Nat.cast_ne_zero.2 hl.ne_zero
  have hq : ∏ u, y' u = (PrimeToLNorm l b : FinitePlaceCompletion (vOf hl)) := by
    simp only [y']
    rw [Finset.prod_div_distrib, ← hN, hnat, map_natCast, N_eq hl hS hb, Finset.prod_pow_eq_pow_sum,
      Finset.sum_coe_sort (PlacesOverHom (algebraMap ℚ F) (vOf hl)) (fun w => cnt w b)]
    push_cast
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ l0)
  rw [hq, Finset.prod_coe_sort (PlacesOverHom (algebraMap ℚ F) (vOf hl)) n] at hp
  obtain ⟨w₀, h₀⟩ := QuaternionJacquetLanglands.HeckeCharacterExtension₃.exists_place_liesOver₃ (F := ℚ) (L := F) (vOf hl)
  let u₀ : PlacesOverHom (algebraMap ℚ F) (vOf hl) := ⟨w₀, mem_placesOverHom.2 h₀⟩
  have hz : Valued.v ((((PrimeToLNorm l b : ℤ) - ∏ w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl), n w : ℤ)) : FinitePlaceCompletion w₀) ≤ exp (-(m : ℤ)) := by
    have := ex_val1 (hd u₀) (ho u₀) (isContinuousExtension_placesOverHom u₀)
      ((PrimeToLNorm l b : FinitePlaceCompletion (vOf hl)) - ((∏ w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl), n w : ℤ) : FinitePlaceCompletion (vOf hl)))
    rw [map_sub, map_natCast, map_intCast] at this
    push_cast at this hp ⊢
    exact this.trans_le hp
  exact dvd_of_v (hd u₀) hz
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlaceLiesOverAlong₂ PlacesOverHom exT mem_placesOverHom od CompletionUnits PrincipalUnits₅ mem_completionUnits_iff_valued completion_ord_eq_iff)
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (evJ coe_ideleComponent UnitIdeles₂ mem_unitIdeles_iff₃ isOpen_unitIdeles io continuous_ideleComponent)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ}

def CongruenceUnitIdeles₂ (T : Finset (Pl F)) (n : ℤ) : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ := UnitIdeles₂ F ⊓ ⨅ w : T, (PrincipalUnits₅ w.1 n).comap (evJ w.1)

theorem isOpen_congruenceUnitIdeles (T : Finset (Pl F)) (n : ℤ) : IsOpen (CongruenceUnitIdeles₂ T n : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) := by
  simp only [CongruenceUnitIdeles₂, Subgroup.coe_inf, Subgroup.coe_iInf]
  exact isOpen_unitIdeles.inter (isOpen_iInter_of_finite fun p => (WeilDeligneTheory.F.isOpen_principalUnits₃ _ _).preimage (continuous_ideleComponent _))

theorem valued_of_mem_congruenceUnitIdeles {T : Finset (Pl F)} {n : ℤ} {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (hx : x ∈ CongruenceUnitIdeles₂ T n) :
    (∀ w : Pl F, Valued.v (x.val w) = 1) ∧ ∀ w ∈ T, Valued.v (x.val w - 1) ≤ exp n := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
  refine ⟨mem_unitIdeles_iff₃.1 h1, fun w hw => ?_⟩
  have := (Subgroup.mem_iInf.1 h2 ⟨w, hw⟩).2
  rwa [coe_ideleComponent] at this

theorem ideleEval_localInclusion_self (w : Pl F) (y : (FinitePlaceCompletion w)ˣ) : evJ w (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = y :=
  Units.ext (by rw [coe_ideleComponent]; exact AutomorphicRepresentationsGL.ev_update_self w 1 y.val)

theorem evJ_jI_of_ne {u w : Pl F} (hu : u ≠ w) (y : (FinitePlaceCompletion w)ˣ) : evJ u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = 1 :=
  Units.ext (by
    rw [coe_ideleComponent]
    show AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd w 1 y.val) = 1
    rw [AutomorphicRepresentationsGL.ev_update_ne hu, map_one])

theorem cl_gen {w : Pl F} (h : Dg l w) (m : ℕ) (y : (FinitePlaceCompletion w)ˣ) {c : ℕ} (hc : od y = c) {n : ℤ}
    (hn : Valued.v ((y : FinitePlaceCompletion w) / (l : FinitePlaceCompletion w) ^ c - n) ≤ exp (-(m : ℤ))) :
    ((cl h m y : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) * n = 1 := by
  have e : ((unitReductionModPow h m (up h y) : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) = n := by
    show rdZ h m (((up h y : CompletionUnits w) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = n
    have e2 : (((up h y : CompletionUnits w) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = (y : FinitePlaceCompletion w) / (l : FinitePlaceCompletion w) ^ c := by
      show ((y * lu h ^ (-od y) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = _
      rw [hc, zpow_neg, zpow_natCast, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        div_eq_mul_inv]
      rfl
    rw [e2]; exact rdZ_eq_of_valued_sub_le h hn
  show (((unitReductionModPow h m (up h y))⁻¹ : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) * n = 1
  rw [← e, Units.inv_mul]

variable (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w) (m : ℕ)

def cw (w : Pl F) : (FinitePlaceCompletion w)ˣ →* (ZMod (l ^ m))ˣ :=
  if h : (l : 𝓞 F) ∈ w.asIdeal then cl (hS w h) m else cq hl h m

theorem cw_eq_cl_of_mem_asIdeal {w : Pl F} (h : (l : 𝓞 F) ∈ w.asIdeal) : cw hl hS m w = cl (hS w h) m := dif_pos h
theorem cw_eq_cq_of_not_mem {w : Pl F} (h : (l : 𝓞 F) ∉ w.asIdeal) : cw hl hS m w = cq hl h m := dif_neg h

include hl in
theorem finite_places_above_prime : {w : Pl F | (l : 𝓞 F) ∈ w.asIdeal}.Finite :=
  (PlacesOverHom (algebraMap ℚ F) (vOf hl)).finite_toSet.subset fun w h => mem_placesOverHom.2 ((ov_iff_mem_asIdeal hl).2 h)

theorem supp_fin (x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : (Function.mulSupport fun w : Pl F => cw hl hS m w (evJ w x)).Finite := by
  refine ((finite_places_above_prime hl).union (Filter.eventually_cofinite.1
    (FiniteAdeleRing.isUnit_iff.1 x.isUnit).2)).subset fun w hw => ?_
  by_contra hn
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hn
  apply hw
  show cw hl hS m w (evJ w x) = 1
  rw [cw_eq_cq_of_not_mem hl hS m hn.1]
  exact cq_eq_one_of_valued_eq_one hl hn.1 m (by rw [coe_ideleComponent]; exact hn.2)

def cyc0 : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (ZMod (l ^ m))ˣ where
  toFun x := ∏ᶠ w, cw hl hS m w (evJ w x)
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul]
    exact finprod_mul_distrib (supp_fin hl hS m x) (supp_fin hl hS m y)

theorem cyc0_jI_eq_cw (w : Pl F) (y : (FinitePlaceCompletion w)ˣ) : cyc0 hl hS m (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = cw hl hS m w y := by
  show ∏ᶠ u, cw hl hS m u (evJ u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2) = _
  rw [finprod_eq_single _ w fun u hu => by rw [evJ_jI_of_ne hu, map_one], ideleEval_localInclusion_self]

theorem cw_evJ_eq_one_of_mem_Bo {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (hx : x ∈ CongruenceUnitIdeles₂ (PlacesOverHom (algebraMap ℚ F) (vOf hl)) (-(m : ℤ))) (w : Pl F) :
    cw hl hS m w (evJ w x) = 1 := by
  obtain ⟨h1, h2⟩ := valued_of_mem_congruenceUnitIdeles hx
  by_cases h : (l : 𝓞 F) ∈ w.asIdeal
  · rw [cw_eq_cl_of_mem_asIdeal hl hS m h]
    exact cl_one _ m (by rw [coe_ideleComponent]; exact h1 w)
      (by rw [coe_ideleComponent]; exact h2 w (mem_placesOverHom.2 ((ov_iff_mem_asIdeal hl).2 h)))
  · rw [cw_eq_cq_of_not_mem hl hS m h]
    exact cq_eq_one_of_valued_eq_one hl h m (by rw [coe_ideleComponent]; exact h1 w)

theorem cyc_open : IsOpen ((cyc0 hl hS m).ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) :=
  Subgroup.isOpen_mono (H₁ := CongruenceUnitIdeles₂ (PlacesOverHom (algebraMap ℚ F) (vOf hl)) (-(m : ℤ)))
    (fun x hx => MonoidHom.mem_ker.2 (finprod_eq_one_of_forall_eq_one fun w => cw_evJ_eq_one_of_mem_Bo hl hS m hx w)) (isOpen_congruenceUnitIdeles _ _)

theorem cyc_int [IsCMField F] {b : 𝓞 F} (hb : b ≠ 0) (b0 : (b : F) ≠ 0) : cyc0 hl hS m (io F (Units.mk0 (b : F) b0)) = 1 := by
  have hev : ∀ w : Pl F, ((evJ w (io F (Units.mk0 (b : F) b0)) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = algebraMap F (FinitePlaceCompletion w) b := fun w => by
    rw [coe_ideleComponent]; rfl
  have hod : ∀ w : Pl F, od (evJ w (io F (Units.mk0 (b : F) b0))) = cnt w b := fun w =>
    completion_ord_eq_iff.2 (by rw [hev]; exact v_b hb)
  obtain ⟨n, hn, hd⟩ := exists_pow_dvd_Qn_sub_prod hl hS m hb
  have f1 : (Function.mulSupport fun w : Pl F => ((if (l : 𝓞 F) ∈ w.asIdeal then 1 else
      Ideal.absNorm w.asIdeal ^ cnt w b : ℕ))).Finite := (cnt_fin hb).subset fun w hw => by
    intro e; apply hw; simp [show cnt w b = 0 from e]
  let x := io F (Units.mk0 (b : F) b0)
  let Gw : Pl F → ZMod (l ^ m) := fun w => ((cw hl hS m w (evJ w x) : (ZMod (l ^ m))ˣ) : ZMod (l ^ m))
  let aw : Pl F → ZMod (l ^ m) := fun w => (((if (l : 𝓞 F) ∈ w.asIdeal then 1 else
      Ideal.absNorm w.asIdeal ^ cnt w b : ℕ)) : ZMod (l ^ m))
  let bw : Pl F → ZMod (l ^ m) := fun w => if (l : 𝓞 F) ∈ w.asIdeal then Gw w else 1
  have hG : ∀ w, Gw w = aw w * bw w := fun w => by
    by_cases h : (l : 𝓞 F) ∈ w.asIdeal
    · simp [aw, bw, h]
    · have e1 : Gw w = ((qU hl h m ^ od (evJ w x) : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) := by
        simp only [Gw, cw_eq_cq_of_not_mem hl hS m h]; rfl
      have e2 : aw w = ((Ideal.absNorm w.asIdeal ^ cnt w b : ℕ) : ZMod (l ^ m)) := by simp [aw, h]
      have e3 : bw w = 1 := by simp [bw, h]
      rw [e1, e2, e3, mul_one, hod, zpow_natCast, Units.val_pow_eq_pow_val, Nat.cast_pow]
      rfl
  have hV : ((cyc0 hl hS m x : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) = ∏ᶠ w, Gw w :=
    map_finprod (Units.coeHom (ZMod (l ^ m))) (supp_fin hl hS m x)
  have fa : (Function.mulSupport aw).Finite := f1.subset fun w hw e => hw
    ((congrArg (Nat.cast : ℕ → ZMod (l ^ m)) e).trans Nat.cast_one)
  have sS : Function.mulSupport bw ⊆ (PlacesOverHom (algebraMap ℚ F) (vOf hl) : Set (Pl F)) := fun w hw => by
    rw [Finset.mem_coe, mem_placesOverHom, ov_iff_mem_asIdeal hl]
    by_contra h; exact hw (by simp [bw, h])
  have fb : (Function.mulSupport bw).Finite := (Finset.finite_toSet _).subset sS
  have hA : ∏ᶠ w, aw w = (PrimeToLNorm l b : ZMod (l ^ m)) := (map_finprod (Nat.castRingHom (ZMod (l ^ m))) f1).symm
  have hB : ∏ᶠ w, bw w = ∏ w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl), Gw w := by
    rw [finprod_eq_prod_of_mulSupport_subset _ sS]
    exact Finset.prod_congr rfl fun w hw => by simp [bw, (ov_iff_mem_asIdeal hl).1 (mem_placesOverHom.1 hw)]
  have hQ : (PrimeToLNorm l b : ZMod (l ^ m)) = ((∏ w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl), n w : ℤ) : ZMod (l ^ m)) := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (∏ w ∈ PlacesOverHom (algebraMap ℚ F) (vOf hl), n w) (PrimeToLNorm l b : ℤ) (l ^ m)).2
      (by exact_mod_cast hd)
    rw [this]; simp
  apply Units.ext
  rw [Units.val_one, hV, finprod_congr hG, finprod_mul_distrib fa fb, hA, hB, hQ, Int.cast_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w hw => ?_
  have h := (ov_iff_mem_asIdeal hl).1 (mem_placesOverHom.1 hw)
  have := cl_gen (hS w h) m (evJ w x) (hod w) (by rw [hev]; exact hn w h)
  rw [mul_comm]
  simp only [Gw, cw_eq_cl_of_mem_asIdeal hl hS m h]
  exact this

theorem cyc_triv [IsCMField F] (a : Fˣ) : cyc0 hl hS m (io F a) = 1 := by
  obtain ⟨b, c, hc, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (a : F)
  have c0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have cc : (c : F) ≠ 0 := by simpa using c0
  have bb : (b : F) ≠ 0 := fun z => a.ne_zero (by
    rw [← e]; show (b : F) / (c : F) = 0; rw [z, zero_div])
  have b0 : b ≠ 0 := fun z => bb (by simp [z])
  have h : a = Units.mk0 (b : F) bb * (Units.mk0 (c : F) cc)⁻¹ := Units.ext (by
    rw [← e]; simp [div_eq_mul_inv])
  rw [h, map_mul, map_inv, map_mul, map_inv, cyc_int hl hS m b0 bb, cyc_int hl hS m c0 cc]
  simp
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlacesOverHom mem_placesOverHom od PrincipalUnits₅)
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (evJ coe_ideleComponent UnitIdeles₂ mem_unitIdeles_iff₃ io)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ}

theorem mem_Bo_of_valued {T : Finset (Pl F)} {n : ℤ} {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (h1 : ∀ w : Pl F, Valued.v (x.val w) = 1)
    (h2 : ∀ w ∈ T, Valued.v (x.val w - 1) ≤ exp n) : x ∈ CongruenceUnitIdeles₂ T n :=
  Subgroup.mem_inf.2 ⟨mem_unitIdeles_iff₃.2 h1, Subgroup.mem_iInf.2 fun w =>
    ⟨by rw [coe_ideleComponent]; exact h1 w, by rw [coe_ideleComponent]; exact h2 w.1 w.2⟩⟩

theorem fin_range {G : Type} [CommGroup G] (μ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* G) {B : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ}
    (hB : IsOpen (B : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) (h1 : ∀ b ∈ B, μ b = 1) (h2 : ∀ a : Fˣ, μ (io F a) = 1) : Finite μ.range := by
  let W : Subgroup (AutomorphicRepresentationsGL.IdeleGroup₃ F) := B.comap (MonoidHom.snd _ _)
  let Z : Subgroup (AutomorphicRepresentationsGL.IdeleGroup₃ F) := (WeilDeligneTheory.principalIdele₄ F).range ⊔ W
  have hW : IsOpen (W : Set (AutomorphicRepresentationsGL.IdeleGroup₃ F)) := hB.preimage continuous_snd
  have hZ : IsOpen (Z : Set (AutomorphicRepresentationsGL.IdeleGroup₃ F)) := Subgroup.isOpen_mono le_sup_right hW
  have hf : Z.FiniteIndex := (ClassFieldsTheory.openSub F Z hZ).2.2.1 le_sup_left
  have h := Subgroup.relIndex_comap_ne_zero (MonoidHom.inr ((AutomorphicRepresentationsGL.RP F → ℝˣ) × (AutomorphicRepresentationsGL.CP F → ℂˣ)) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (J := Z) (K := ⊤)
    (by rw [Subgroup.relIndex_top_right]; exact hf.index_ne_zero)
  rw [Subgroup.comap_top, Subgroup.relIndex_top_right] at h
  haveI : (Z.comap (MonoidHom.inr ((AutomorphicRepresentationsGL.RP F → ℝˣ) × (AutomorphicRepresentationsGL.CP F → ℂˣ)) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)).FiniteIndex := ⟨h⟩
  have hle : Z.comap (MonoidHom.inr ((AutomorphicRepresentationsGL.RP F → ℝˣ) × (AutomorphicRepresentationsGL.CP F → ℂˣ)) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) ≤ μ.ker := fun y hy => by
    obtain ⟨a, ⟨ξ, rfl⟩, b, hb, hab⟩ := Subgroup.mem_sup.1 hy
    have h2' : io F ξ * b.2 = y := congrArg Prod.snd hab
    rw [MonoidHom.mem_ker, ← h2', map_mul, h2 ξ, one_mul]
    exact h1 b.2 hb
  haveI : μ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange μ).toEquiv

theorem pow_K (hl : l.Prime) (m : ℕ) (z : (ZMod (l ^ m))ˣ) : z ^ (l ^ m * (l - 1)) = 1 := by
  haveI : NeZero (l ^ m) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hc : Nat.card (ZMod (l ^ m))ˣ ∣ l ^ m * (l - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Nat.totient_prime_pow hl hm]
      exact mul_dvd_mul (pow_dvd_pow _ (Nat.sub_le _ _)) dvd_rfl
  obtain ⟨c, hc⟩ := hc
  rw [hc, pow_mul, pow_card_eq_one', one_pow]

theorem unit_of_val {a : Fˣ} (h : ∀ w : Pl F, w.valuation F (a : F) = 1) : ∃ ε : (𝓞 F)ˣ, ((ε : 𝓞 F) : F) = a := by
  obtain ⟨e₁, h₁⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F (a : F) fun w => (h w).le
  obtain ⟨e₂, h₂⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F ((a : F)⁻¹) fun w => by
    rw [map_inv₀, h w, inv_one]
  have e : e₁ * e₂ = 1 := RingOfIntegers.ext (by
    show algebraMap (𝓞 F) F (e₁ * e₂) = 1
    rw [map_mul, h₁, h₂]; exact mul_inv_cancel₀ a.ne_zero)
  exact ⟨⟨e₁, e₂, e, by rw [mul_comm]; exact e⟩, h₁⟩

variable (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w) (m : ℕ)

def prodSqLocalChar (T : Finset (Pl F)) : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (ZMod (l ^ m))ˣ where
  toFun x := ∏ w ∈ T, cw hl hS m w (evJ w x) ^ 2
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, mul_pow]; exact Finset.prod_mul_distrib

theorem chi_ker (T X : Finset (Pl F))
    (hu : ∀ u : (𝓞 F)ˣ, (∀ w ∈ X, (u : 𝓞 F) - 1 ∈ w.asIdeal) → ∃ y : (𝓞 F)ˣ, u = y ^ (l ^ m * (l - 1)))
    (a : Fˣ) {u : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (hU : u ∈ CongruenceUnitIdeles₂ X (-1)) (e : io F a * u = 1) : prodSqLocalChar hl hS m T u = 1 := by
  obtain ⟨h1, h2⟩ := valued_of_mem_congruenceUnitIdeles hU
  have hc : ∀ w : Pl F, algebraMap F (FinitePlaceCompletion w) (a : F) * u.val w = 1 := fun w => by
    have := congrArg (fun t : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ => ((evJ w t : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)) e
    simp only [map_mul, Units.val_mul, map_one, Units.val_one, coe_ideleComponent] at this
    exact this
  have hv : ∀ w : Pl F, w.valuation F (a : F) = 1 := fun w => by
    rw [← WeilDeligneTheory.F.val_alg]
    have := congrArg Valued.v (hc w)
    rwa [map_mul, h1 w, mul_one, map_one] at this
  obtain ⟨ε, hε⟩ := unit_of_val hv
  obtain ⟨y, hy⟩ := hu ε fun w hw => by
    rw [← w.valuation_lt_one_iff_mem (K := F), ← WeilDeligneTheory.F.val_alg, lt_one_iff]
    have e1 : algebraMap F (FinitePlaceCompletion w) (algebraMap (𝓞 F) F ((ε : 𝓞 F) - 1)) =
        algebraMap F (FinitePlaceCompletion w) (a : F) * (1 - u.val w) := by
      rw [mul_sub, hc w, mul_one, map_sub, map_one, map_sub, map_one]
      congr 1
      exact congrArg _ hε
    rw [e1, map_mul, WeilDeligneTheory.F.val_alg, hv w, one_mul, Valuation.map_sub_swap]
    exact h2 w hw
  let Y : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom y
  have ha : a = Y ^ (l ^ m * (l - 1)) := Units.ext (by
    rw [← hε, hy]; simp [Y])
  have hu' : u = (io F a)⁻¹ := (inv_eq_of_mul_eq_one_right e).symm
  rw [hu', ha, map_inv, map_pow, map_pow, pow_K hl, inv_one]

def zmodUnitsToIntegralClosureModPow (l m : ℕ) [Fact l.Prime] : (ZMod (l ^ m))ˣ →* (IntegralClosureModPow l m)ˣ := Units.map (zHom (prime_pow_eq_zero_integralClosureModPow m)).toMonoidHom

structure IsExtendedCharacter [Fact l.Prime] (T X : Finset (Pl F)) (μ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (IntegralClosureModPow l m)ˣ) : Prop where
  one : ∀ a, μ (io F a) = 1
  onU : ∀ u ∈ CongruenceUnitIdeles₂ X (-1), μ u = zmodUnitsToIntegralClosureModPow l m (prodSqLocalChar hl hS m T u)
  opn : IsOpen (μ.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)
  fin : Finite μ.range

theorem ex_mu [Fact l.Prime] (T X : Finset (Pl F))
    (hu : ∀ u : (𝓞 F)ˣ, (∀ w ∈ X, (u : 𝓞 F) - 1 ∈ w.asIdeal) → ∃ y : (𝓞 F)ˣ, u = y ^ (l ^ m * (l - 1))) :
    ∃ μ, IsExtendedCharacter hl hS m T X μ := by
  obtain ⟨μ, hμ⟩ := WeilDeligneTheory.B.extend_div (M := (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (K := Fˣ × CongruenceUnitIdeles₂ X (-1)) (A := (IntegralClosureModPow l m)ˣ)
    (fun n hn => pow_surjective_units_integralClosureModPow (l := l) m n hn)
    ((io F).coprod (CongruenceUnitIdeles₂ X (-1)).subtype)
    (((zmodUnitsToIntegralClosureModPow l m).comp (prodSqLocalChar hl hS m T)).comp ((CongruenceUnitIdeles₂ X (-1)).subtype.comp (MonoidHom.snd Fˣ (CongruenceUnitIdeles₂ X (-1))))) (by
      rintro ⟨a, u⟩ hz
      have : prodSqLocalChar hl hS m T u = 1 := chi_ker hl hS m T X hu a u.2 (MonoidHom.mem_ker.1 hz)
      rw [MonoidHom.mem_ker]
      show zmodUnitsToIntegralClosureModPow l m (prodSqLocalChar hl hS m T (u : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) = 1
      rw [this, map_one])
  have h1 : ∀ a, μ (io F a) = 1 := fun a => by simpa using hμ (a, 1)
  have h2 : ∀ u ∈ CongruenceUnitIdeles₂ X (-1), μ u = zmodUnitsToIntegralClosureModPow l m (prodSqLocalChar hl hS m T u) := fun u hu' => by
    simpa using hμ (1, ⟨u, hu'⟩)
  have hB : ∀ b ∈ CongruenceUnitIdeles₂ (X ∪ T) (-((m : ℤ) + 1)), μ b = 1 := fun b hb => by
    obtain ⟨b1, b2⟩ := valued_of_mem_congruenceUnitIdeles hb
    have hbX : b ∈ CongruenceUnitIdeles₂ X (-1) := mem_Bo_of_valued b1 fun w hw =>
      (b2 w (Finset.mem_union_left _ hw)).trans (exp_le_exp.2 (by omega))
    have hc : prodSqLocalChar hl hS m T b = 1 := Finset.prod_eq_one fun w hw => by
      have : cw hl hS m w (evJ w b) = 1 := by
        by_cases h : (l : 𝓞 F) ∈ w.asIdeal
        · rw [cw_eq_cl_of_mem_asIdeal hl hS m h]
          exact cl_one _ m (by rw [coe_ideleComponent]; exact b1 w) (by
            rw [coe_ideleComponent]; exact (b2 w (Finset.mem_union_right _ hw)).trans (exp_le_exp.2 (by omega)))
        · rw [cw_eq_cq_of_not_mem hl hS m h]
          exact cq_eq_one_of_valued_eq_one hl h m (by rw [coe_ideleComponent]; exact b1 w)
      rw [this, one_pow]
    rw [h2 b hbX, hc, map_one]
  exact ⟨μ, h1, h2, Subgroup.isOpen_mono (fun b hb => MonoidHom.mem_ker.2 (hB b hb)) (isOpen_congruenceUnitIdeles _ _),
    fin_range μ (isOpen_congruenceUnitIdeles _ _) hB h1⟩
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlacesOverHom mem_placesOverHom completion_ord_eq_iff)
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (evJ coe_ideleComponent io)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {l : ℕ} {F : CharactersWithLocalConditions.Fld} [NumberField F]

theorem isDegreeOneUnramified_of_splitC (hl : l.Prime) (h : MiddleDegreeVanishing.SplitsCompletelyIn F l) (w : Pl F) (hw : (l : 𝓞 F) ∈ w.asIdeal) : Dg l w :=
  ⟨hl, (h w hw).1, (h w hw).2⟩

theorem v_one_of {w : Pl F} {y : FinitePlaceCompletion w} (h : Valued.v (y - 1) < 1) : Valued.v y = 1 := by
  have := Valuation.map_one_add_of_lt Valued.v h
  simpa using this

theorem jI_mem_congruenceUnitIdeles {X : Finset (Pl F)} {w : Pl F} {y : (FinitePlaceCompletion w)ˣ} (hy : Valued.v (y : FinitePlaceCompletion w) = 1)
    (hX : w ∈ X → Valued.v ((y : FinitePlaceCompletion w) - 1) ≤ exp (-1 : ℤ)) : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 ∈ CongruenceUnitIdeles₂ X (-1) :=
  mem_Bo_of_valued (fun u => by
    rw [← coe_ideleComponent]
    by_cases e : u = w
    · subst e; rw [ideleEval_localInclusion_self]; exact hy
    · rw [evJ_jI_of_ne e]; simp) (fun u hu => by
    rw [← coe_ideleComponent]
    by_cases e : u = w
    · subst e; rw [ideleEval_localInclusion_self]; exact hX hu
    · rw [evJ_jI_of_ne e]; simp)

theorem chi_j_ne (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w) (m : ℕ) {T : Finset (Pl F)} {w : Pl F} (hw : w ∉ T) (y : (FinitePlaceCompletion w)ˣ) : prodSqLocalChar hl hS m T (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = 1 :=
  Finset.prod_eq_one fun u hu => by rw [evJ_jI_of_ne (ne_of_mem_of_not_mem hu hw), map_one, one_pow]

theorem chi_j_in (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w) (m : ℕ) {T : Finset (Pl F)} {w : Pl F} (hw : w ∈ T) (y : (FinitePlaceCompletion w)ˣ) :
    prodSqLocalChar hl hS m T (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = cw hl hS m w y ^ 2 := by
  show ∏ u ∈ T, cw hl hS m u (evJ u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2) ^ 2 = _
  rw [Finset.prod_eq_single w (fun u _ hu => by rw [evJ_jI_of_ne hu, map_one, one_pow])
    (fun h => absurd hw h), ideleEval_localInclusion_self]

theorem cyc_ex [Fact l.Prime] [IsCMField F] (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w) {m : ℕ} {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A] (hA : (l : A) ^ m = 0) :
    ∃ cyc : LocalGlobalTorsion.RC F A, (∀ a, ∃ o : OE E, (cyc.η a : A) = algebraMap _ _ o) ∧
      (∀ w ∉ UnitaryTraceFormula.ovP F l, cyc.Unr w ∧ ∀ ϖ, TameTaylorWilesSystems.Unif ϖ → (cyc.loc w ϖ.val : A) = LocalGlobalTorsion.qw w) ∧
      ∀ w ∈ UnitaryTraceFormula.ovP F l, ∀ y (n : ℤ), Valued.v y = 1 → CongruentIntModPow w m y n → (cyc.loc w y : A) * n = 1 := by
  let ι : (ZMod (l ^ m))ˣ →* Aˣ := Units.map (zHom hA).toMonoidHom
  have hι : ∀ c, ((ι c : Aˣ) : A) = zHom hA (c : ZMod (l ^ m)) := fun _ => rfl
  let cy : LocalGlobalTorsion.RC F A := ⟨ι.comp (cyc0 hl hS m), Subgroup.isOpen_mono (fun x hx => MonoidHom.mem_ker.2 (by
      rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one])) (cyc_open hl hS m), fun a => by
      show ι (cyc0 hl hS m (io F a)) = 1
      rw [cyc_triv hl hS m a, map_one]⟩
  have hloc : ∀ (w : Pl F) (y : FinitePlaceCompletion w) (y0 : y ≠ 0), ((cy.loc w y : Aˣ) : A) =
      zHom hA ((cw hl hS m w (Units.mk0 y y0) : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) := fun w y y0 => by
    rw [LocalGlobalTorsion.RC.loc, dif_neg y0]
    show ((ι (cyc0 hl hS m (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y y0)).2) : Aˣ) : A) = _
    rw [cyc0_jI_eq_cw]; rfl
  refine ⟨cy, fun a => ?_, fun w hw => ⟨fun y hy => ?_, fun ϖ hϖ => ?_⟩, fun w hw y n hy hn => ?_⟩
  · obtain ⟨k, hk⟩ := ZMod.intCast_surjective ((cyc0 hl hS m a : (ZMod (l ^ m))ˣ) : ZMod (l ^ m))
    refine ⟨(k : OE E), ?_⟩
    show ((ι (cyc0 hl hS m a) : Aˣ) : A) = _
    rw [hι, ← hk, map_intCast, map_intCast]
  · have y0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
    apply Units.ext
    rw [hloc w y y0, cw_eq_cq_of_not_mem hl hS m hw, cq_eq_one_of_valued_eq_one hl hw m (by simpa using hy)]
    simp
  · have y0 : ϖ.val ≠ 0 := ϖ.ne_zero
    have e : Units.mk0 ϖ.val y0 = ϖ := Units.ext rfl
    rw [hloc w _ y0, e, cw_eq_cq_of_not_mem hl hS m hw, cq_eq_absNorm_of_od_eq_one hl hw m (completion_ord_eq_iff.2 hϖ), map_natCast]
  · have y0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
    have := cl_spec (hS w hw) m (y := Units.mk0 y y0) (by simpa using hy) (n := n) hn
    rw [hloc w y y0, cw_eq_cl_of_mem_asIdeal hl hS m hw]
    have h2 := congrArg (zHom hA) this
    rwa [map_mul, map_intCast, map_one] at h2
end ArithmeticGroupCohomology.DegreeOneReductionModPower

namespace ArithmeticGroupCohomology
open DegreeOneReductionModPower
theorem psiEx2 : PsiEx2 := by
  intro l _ F _ _ E₁ m X fd hsp hX hu
  have hl : l.Prime := Fact.out
  have hS := isDegreeOneUnramified_of_splitC hl hsp
  choose μ hμ using fun T : Finset (Pl F) => ex_mu hl hS m T X hu
  let S := PlacesOverHom (algebraMap ℚ F) (vOf hl)
  let St : Set (IntegralClosureModPow l m)ˣ := ⋃ T ∈ S.powerset, ((μ T).range : Set (IntegralClosureModPow l m)ˣ)
  have hfin : St.Finite := S.powerset.finite_toSet.biUnion fun T _ =>
    have := (hμ T).fin
    Set.toFinite _
  let Lf : Set (Ql l) := (fun d => ((lf d : Ol l) : Ql l)) '' St
  have hLf : Lf.Finite := hfin.image _
  have fdA : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] Lf) :=
    have : Finite Lf := hLf
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E₁ ⊔ IntermediateField.adjoin ℚ_[l] Lf, le_sup_left, inferInstance, fun A _ _ hA =>
    ⟨cyc_ex hl hS hA, fun Js hJs => ?_⟩⟩
  let T := S.filter (· ∈ Js)
  have hT : T ∈ S.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have memT : ∀ w, w ∈ T ↔ w ∈ Js := fun w => by
    simp only [T, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => mem_placesOverHom.2 ((ov_iff_mem_asIdeal hl).2 (hJs h))
  have hE : ∀ x, ((lf (μ T x) : Ol l) : Ql l) ∈ E₁ ⊔ IntermediateField.adjoin ℚ_[l] Lf := fun x =>
    (le_sup_right : IntermediateField.adjoin ℚ_[l] Lf ≤ _)
      (IntermediateField.subset_adjoin _ _ ⟨μ T x, Set.mem_biUnion hT ⟨x, rfl⟩, rfl⟩)
  obtain ⟨ψ, h1, h2, h3⟩ := rc_of hA (μ T) (hμ T).opn (hμ T).one hE
  have hone : ∀ (w : Pl F) (y : FinitePlaceCompletion w) (y0 : y ≠ 0), w ∉ T → Valued.v y = 1 →
      (w ∈ X → Valued.v (y - 1) ≤ exp (-1 : ℤ)) → ψ.loc w y = 1 := fun w y y0 hw hy hx => by
    rw [LocalGlobalTorsion.RC.loc, dif_neg y0]
    apply h2
    rw [(hμ T).onU _ (jI_mem_congruenceUnitIdeles (by simpa using hy) (by simpa using hx)), chi_j_ne hl hS m hw, map_one]
  refine ⟨ψ, h1, fun w hwX hwJ y hy => ?_, fun w hw y hy => ?_, fun w hw y n hy hn => ?_⟩
  · have y0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
    exact hone w y y0 (fun h => hwJ ((memT w).1 h)) hy fun h => absurd h hwX
  · have hy1 := v_one_of hy
    have y0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy1; exact zero_ne_one hy1
    exact hone w y y0 (fun h => hX w hw (hJs ((memT w).1 h))) hy1 fun _ => lt_one_iff.1 hy
  · have y0 : y ≠ 0 := fun e => by rw [e, map_zero] at hy; exact zero_ne_one hy
    have hwT := (memT w).2 hw
    have hlw : (l : 𝓞 F) ∈ w.asIdeal := hJs hw
    have hj : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y y0)).2 ∈ CongruenceUnitIdeles₂ X (-1) :=
      jI_mem_congruenceUnitIdeles (by simpa using hy) fun hx => absurd (hJs hw) (hX w hx)
    have e1 := (hμ T).onU _ hj
    rw [chi_j_in hl hS m hwT] at e1
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective
      ((cw hl hS m w (Units.mk0 y y0) ^ 2 : (ZMod (l ^ m))ˣ) : ZMod (l ^ m))
    have e2 : ((μ T (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y y0)).2 : (IntegralClosureModPow l m)ˣ) : IntegralClosureModPow l m) = (k : IntegralClosureModPow l m) := by
      rw [e1]
      show zHom (prime_pow_eq_zero_integralClosureModPow m) ((cw hl hS m w (Units.mk0 y y0) ^ 2 : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) = _
      rw [← hk, map_intCast]
    have e3 := h3 _ k e2
    have hcl := cl_spec (hS w hlw) m (y := Units.mk0 y y0) (by simpa using hy) (n := n) hn
    rw [← cw_eq_cl_of_mem_asIdeal hl hS m hlw] at hcl
    have e4 : ((k : ZMod (l ^ m)) * (n : ZMod (l ^ m)) ^ 2) = 1 := by
      rw [hk, Units.val_pow_eq_pow_val, ← mul_pow, hcl, one_pow]
    have e5 := congrArg (zHom hA) e4
    rw [map_mul, map_pow, map_intCast, map_intCast, map_one] at e5
    rw [LocalGlobalTorsion.RC.loc, dif_neg y0, e3]
    exact e5
end ArithmeticGroupCohomology
end
end
