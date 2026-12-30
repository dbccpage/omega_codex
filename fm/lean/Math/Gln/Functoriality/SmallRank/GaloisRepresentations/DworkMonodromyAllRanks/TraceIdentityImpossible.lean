import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.BigImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.IntegralHeckeEigenvalues
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
open DworkFamily.M
variable {p : ℕ} [Fact p.Prime]

def In (j : Qb →+* Ql p) (x : Qb) : Prop := j x ∈ Ol p

variable {j : Qb →+* Ql p} {x y : Qb}

lemma residueMap_eq_residue_mk₂ {y : Ql p} (h : y ∈ Ol p) : rs p y = IsLocalRing.residue (Ol p) ⟨y, h⟩ := dif_pos h
lemma residueMap_coe₂ (y : Ol p) : rs p (y : Ql p) = IsLocalRing.residue (Ol p) y := residueMap_eq_residue_mk₂ y.2

lemma In.add (hx : In j x) (hy : In j y) : In j (x + y) := by
  unfold In; rw [map_add]; exact add_mem hx hy
lemma In.mul (hx : In j x) (hy : In j y) : In j (x * y) := by
  unfold In; rw [map_mul]; exact mul_mem hx hy
lemma In.neg (hx : In j x) : In j (-x) := by
  unfold In; rw [map_neg]; exact neg_mem hx
lemma In.pow (hx : In j x) (k : ℕ) : In j (x ^ k) := by
  unfold In; rw [map_pow]; exact pow_mem hx k
lemma in_one : In j 1 := by unfold In; rw [map_one]; exact one_mem _
lemma in_zero : In j 0 := by unfold In; rw [map_zero]; exact zero_mem _
lemma in_nat (m : ℕ) : In j (m : Qb) := by unfold In; rw [map_natCast]; exact natCast_mem _ m
lemma in_sum {ι : Type} (s : Finset ι) (f : ι → Qb) (h : ∀ i ∈ s, In j (f i)) : In j (∑ i ∈ s, f i) := by
  unfold In; rw [map_sum]; exact sum_mem h

lemma residue_embedding_add (hx : In j x) (hy : In j y) : rs p (j (x + y)) = rs p (j x) + rs p (j y) := by
  rw [residueMap_eq_residue_mk₂ (hx.add hy), residueMap_eq_residue_mk₂ hx, residueMap_eq_residue_mk₂ hy, ← map_add]
  congr 1; exact Subtype.ext (map_add j x y)
lemma residue_embedding_mul (hx : In j x) (hy : In j y) : rs p (j (x * y)) = rs p (j x) * rs p (j y) := by
  rw [residueMap_eq_residue_mk₂ (hx.mul hy), residueMap_eq_residue_mk₂ hx, residueMap_eq_residue_mk₂ hy, ← map_mul]
  congr 1; exact Subtype.ext (map_mul j x y)
lemma residue_embedding_neg (hx : In j x) : rs p (j (-x)) = - rs p (j x) := by
  rw [residueMap_eq_residue_mk₂ hx.neg, residueMap_eq_residue_mk₂ hx, ← map_neg]
  congr 1; exact Subtype.ext (map_neg j x)
lemma residue_embedding_one : rs p (j 1) = 1 := by
  rw [residueMap_eq_residue_mk₂ in_one, ← map_one (IsLocalRing.residue (Ol p))]
  congr 1; exact Subtype.ext (map_one j)
lemma residue_embedding_zero : rs p (j 0) = 0 := by
  rw [residueMap_eq_residue_mk₂ in_zero, ← map_zero (IsLocalRing.residue (Ol p))]
  congr 1; exact Subtype.ext (map_zero j)
lemma residue_embedding_pow (hx : In j x) (k : ℕ) : rs p (j (x ^ k)) = rs p (j x) ^ k := by
  induction k with
  | zero => simpa using (residue_embedding_one (j := j))
  | succ k ih => rw [pow_succ, residue_embedding_mul (hx.pow k) hx, ih, pow_succ]
lemma residue_embedding_natCast (m : ℕ) : rs p (j (m : Qb)) = (m : kl p) := by
  rw [residueMap_eq_residue_mk₂ (in_nat m), ← map_natCast (IsLocalRing.residue (Ol p))]
  congr 1; exact Subtype.ext (map_natCast j m)
lemma residue_embedding_sum {ι : Type} (s : Finset ι) (f : ι → Qb) (h : ∀ i ∈ s, In j (f i)) :
    rs p (j (∑ i ∈ s, f i)) = ∑ i ∈ s, rs p (j (f i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (residue_embedding_zero (j := j))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_embedding_add (h a (Finset.mem_insert_self _ _)) (in_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma in_of_int (h : IsIntegral ℤ x) : In j x := HilbertGaloisRepresentation.HeckeMaximumPrinciple.mem_Ol_of_isIntegral (by
  have := h.map j.toIntAlgHom
  simpa using this)
lemma embedding_integral_of_algebraicInteger (z : Zb) : In j ((z : Zb) : Qb) := in_of_int z.2
lemma in_inv_nat {m : ℕ} (h : ¬ p ∣ m) : In j ((m : Qb)⁻¹) := by
  have hc : p.Coprime m := ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)
  have h1 := B.norm_cop (l := p) hc 1
  rw [pow_one] at h1
  unfold In
  rw [map_inv₀, map_natCast, mem_padicClosureIntegers_iff_norm_le_one₂, norm_inv, h1]
  simp

lemma teichmullerLift_eq_zero_or_root (m : ℕ) (P : Ideal Zb) (a : Zb ⧸ P) :
    tch m P a = 0 ∨ ∃ z : Zb, z ^ m = 1 ∧ tch m P a = (z : Qb) := by
  unfold tch
  split_ifs with h
  · exact Or.inr ⟨h.choose, h.choose_spec.1, rfl⟩
  · exact Or.inl rfl
lemma algebraicInteger_coe_pow_eq_one {z : Zb} {m : ℕ} (h : z ^ m = 1) : ((z : Zb) : Qb) ^ m = 1 := by
  have := congrArg (algebraMap Zb Qb) h
  simpa using this
lemma embedding_integral_teichmullerLift (m : ℕ) (P : Ideal Zb) (a : Zb ⧸ P) : In j (tch m P a) := by
  rcases teichmullerLift_eq_zero_or_root m P a with h | ⟨z, _, h⟩
  · rw [h]; exact in_zero
  · rw [h]; exact embedding_integral_of_algebraicInteger z
lemma embedding_integral_teichmullerLift_inv {m : ℕ} (hm : 0 < m) (P : Ideal Zb) (a : Zb ⧸ P) : In j (tch m P a)⁻¹ := by
  rcases teichmullerLift_eq_zero_or_root m P a with h | ⟨z, hz, h⟩
  · rw [h, inv_zero]; exact in_zero
  · rw [h]
    have h1 := algebraicInteger_coe_pow_eq_one hz
    have h2 : (z : Qb) * (z : Qb) ^ (m - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hm, h1]
    rw [← eq_inv_of_mul_eq_one_right h2]
    exact (embedding_integral_of_algebraicInteger z).pow _

lemma free_dvd {U X : Type} [Group U] [Finite U] [MulAction U X]
    (h : ∀ (u : U) (x : X), u • x = x → u = 1) : Nat.card U ∣ Nat.card X := by
  have e := MulAction.selfEquivOrbitsQuotientProd (G := U) (X := X) (fun b => by
    refine Subgroup.ext fun u => ?_
    simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
    exact ⟨h u b, fun h => by rw [h, one_smul]⟩)
  rw [Nat.card_congr e, Nat.card_prod]
  exact Dvd.intro_left _ rfl

lemma line_dvd {K : Type} [Field K] {q s d : ℕ} (hq : q.Prime) (hq0 : (q : K) = 0)
    (F : (Fin s → K) → K) (hF : ∀ (c : K) x, F (fun i => c * x i) = c ^ d * F x) (ξ : Fin s → K) :
    (q - 1) ∣ Nat.card {x : Fin s → K // x ≠ 0 ∧ F x = 0 ∧ ∀ i, x i ^ q = ξ i * x i} := by
  have : Fact q.Prime := ⟨hq⟩
  have : CharP K q := (CharP.charP_iff_prime_eq_zero hq).2 hq0
  let ι : ZMod q →+* K := ZMod.castHom (dvd_refl q) K
  have hι : Function.Injective ι := ι.injective
  have hfer : ∀ u : ZMod q, ι u ^ q = ι u := fun u => by rw [← map_pow, ZMod.pow_card]
  let S := {x : Fin s → K // x ≠ 0 ∧ F x = 0 ∧ ∀ i, x i ^ q = ξ i * x i}
  have hu0 : ∀ u : (ZMod q)ˣ, ι u ≠ 0 := fun u h0 => u.ne_zero (hι (by rw [h0, map_zero]))
  let act : MulAction (ZMod q)ˣ S :=
    { smul := fun u x => ⟨fun i => ι u * x.1 i, by
        obtain ⟨x, h1, h2, h3⟩ := x
        refine ⟨fun h0 => h1 (funext fun i => ?_), ?_, fun i => ?_⟩
        · exact (mul_eq_zero.1 (congrFun h0 i)).resolve_left (hu0 u)
        · show F (fun i => ι u * x i) = 0
          rw [hF, h2, mul_zero]
        · rw [mul_pow, hfer, h3]; ring⟩
      one_smul := fun x => Subtype.ext (funext fun i => by
        show ι ((1 : (ZMod q)ˣ) : ZMod q) * x.1 i = x.1 i
        simp)
      mul_smul := fun a b x => Subtype.ext (funext fun i => by
        show ι ((a * b : (ZMod q)ˣ) : ZMod q) * x.1 i = ι a * (ι b * x.1 i)
        simp [mul_assoc]) }
  have hd := free_dvd (U := (ZMod q)ˣ) (X := S) (fun u x h => by
    obtain ⟨x, h1, h2, h3⟩ := x
    have : ∃ i, x i ≠ 0 := by
      by_contra hc; exact h1 (funext fun i => by_contra fun h => hc ⟨i, h⟩)
    obtain ⟨i, hi⟩ := this
    have e : ι u * x i = x i := congrFun (congrArg Subtype.val h) i
    have e1 : ι u = 1 := mul_right_cancel₀ hi (by rw [e, one_mul])
    exact Units.ext (hι (by rw [e1]; simp)))
  rwa [Nat.card_units, Nat.card_zmod] at hd

lemma card_diag {K : Type} [Field K] {s N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N)
    (h0 : Nat.card {ξ : Fin s → K | (∀ k, ξ k ^ N = 1) ∧ ∏ k, ξ k = 1} ≠ 0) :
    ¬ p ∣ Nat.card {ξ : Fin s → K | (∀ k, ξ k ^ N = 1) ∧ ∏ k, ξ k = 1} := by
  let A : Subgroup (Fin s → Kˣ) :=
    { carrier := {v | (∀ k, v k ^ N = 1) ∧ ∏ k, v k = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => ⟨fun k => by rw [Pi.mul_apply, mul_pow, ha.1, hb.1, one_mul], by
        simp only [Pi.mul_apply]; rw [Finset.prod_mul_distrib, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨fun k => by rw [Pi.inv_apply, inv_pow, ha.1, inv_one], by
        simp only [Pi.inv_apply]; rw [Finset.prod_inv_distrib, ha.2, inv_one]⟩ }
  have hne : ∀ ξ : {ξ : Fin s → K | (∀ k, ξ k ^ N = 1) ∧ ∏ k, ξ k = 1}, ∀ k, ξ.1 k ≠ 0 := fun ξ k h => by
    have := ξ.2.1 k
    rw [h, zero_pow hN.ne'] at this
    exact zero_ne_one this
  let e : A ≃ {ξ : Fin s → K | (∀ k, ξ k ^ N = 1) ∧ ∏ k, ξ k = 1} :=
    { toFun := fun v => ⟨fun k => (v.1 k : K), fun k => by
          have := congrArg Units.val (v.2.1 k); simpa using this, by
          have := congrArg Units.val v.2.2; simpa using this⟩
      invFun := fun ξ => ⟨fun k => Units.mk0 (ξ.1 k) (hne ξ k), fun k => Units.ext (by
          simpa using ξ.2.1 k), Units.ext (by simpa using ξ.2.2)⟩
      left_inv := fun v => Subtype.ext (funext fun k => Units.ext rfl)
      right_inv := fun ξ => Subtype.ext (funext fun k => rfl) }
  rw [← Nat.card_congr e] at h0 ⊢
  intro hd
  have : Finite A := Nat.finite_of_card_ne_zero h0
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  refine hp (hx ▸ orderOf_dvd_of_pow_eq_one ?_)
  exact Subtype.ext (funext fun k => x.2.1 k)

attribute [local instance] Ideal.Quotient.field

lemma dworkForm_homogeneous₂ {R : Type} [CommRing R] (N : ℕ) (a t c : R) (x : Fin N → R) :
    dw N a t (fun i => c * x i) = c ^ N * dw N a t x := by
  unfold dw
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_sub,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  · ring

theorem in_cnt {N n u q : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) (hq : q.Prime) (P : Ideal Zb) (hP : P.IsMaximal)
    (hqP : (q : Zb) ∈ P) (c t : Zb ⧸ P) : In j (cnt N n u P c t q) := by
  have hq0 : (q : Zb ⧸ P) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 hqP
    simpa using this
  unfold cnt twistedPointCount
  set H : Set (Fin N → Zb ⧸ P) := {ξ | (∀ k, ξ k ^ N = 1) ∧ ∏ k, ξ k = 1} with hH
  by_cases h0 : Nat.card H = 0
  · rw [h0]; simpa using (in_zero (j := j))
  have hpH : ¬ p ∣ Nat.card H := card_diag hN hp h0
  have hq1 : ((q : Qb) - 1) ≠ 0 := by
    have := hq.one_lt
    rw [sub_ne_zero]; exact_mod_cast this.ne'
  have key : ∃ T, In j T ∧ (∑ᶠ (ξ : Fin N → Zb ⧸ P) (_ : ξ ∈ H),
      (∏ i, tch N P (ξ i) ^ labelNat N n u i)⁻¹ *
        (Nat.card {x : Fin N → Zb ⧸ P // x ≠ 0 ∧ dw N c t x = 0 ∧ ∀ i, x i ^ q = ξ i * x i} : Qb)) =
      ((q : Qb) - 1) * T := by
    refine finsum_mem_induction (fun y => ∃ T, In j T ∧ y = ((q : Qb) - 1) * T) ⟨0, in_zero, by simp⟩ ?_ ?_
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, ha.add hb, by ring⟩
    · intro ξ _
      obtain ⟨M, hM⟩ := line_dvd (K := Zb ⧸ P) (d := N) hq hq0 (dw N c t) (fun a x => dworkForm_homogeneous₂ N c t a x) ξ
      refine ⟨(∏ i, tch N P (ξ i) ^ labelNat N n u i)⁻¹ * M, ?_, ?_⟩
      · refine In.mul ?_ (in_nat M)
        rw [← Finset.prod_inv_distrib]
        unfold In
        rw [map_prod]
        refine prod_mem fun i _ => ?_
        rw [← inv_pow]
        exact (embedding_integral_teichmullerLift_inv hN P (ξ i)).pow _
      · rw [hM]
        push_cast [hq.one_lt.le]
        ring
  obtain ⟨T, hT, hS⟩ := key
  rw [hS, mul_inv, mul_assoc, inv_mul_cancel_left₀ hq1]
  exact (in_inv_nat hpH).mul hT

end DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
open DworkFamily.M

structure IsDegreeOnePrimeWithFrobenius₂ (N p : ℕ) (P : Ideal Zb) (φ : G) : Prop where
  max : P.IsMaximal
  two : ((2 * N : ℕ) : Zb) ∉ P
  pp : (p : Zb) ∉ P
  qp : (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime
  fr : IsFrob (AutomorphyLiftingStatement.cyc N) P φ

lemma nat_notMem_of_mul {P : Ideal Zb} {a b : ℕ} (h : ((a * b : ℕ) : Zb) ∉ P) : (a : Zb) ∉ P := fun h' =>
  h (by rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ h')

lemma notMem_of_off {m : ℕ} (hm : m ≠ 0) {P : Ideal Zb} (hP : P.IsPrime)
    (h : Off m.primeFactors P) : (m : Zb) ∉ P := by
  induction m using Nat.recOnMul with
  | zero => exact absurd rfl hm
  | one => simpa using fun h1 => hP.ne_top ((Ideal.eq_top_iff_one P).2 h1)
  | prime q hq => exact h q (by simp [hq.primeFactors]) hq
  | mul a b ha hb =>
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hm
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hm
    rw [Nat.cast_mul]
    intro hab
    rcases hP.mem_or_mem hab with h1 | h1
    · exact ha ha0 (fun r hr => h r (Nat.primeFactors_mono (Dvd.intro _ rfl) hm hr)) h1
    · exact hb hb0 (fun r hr => h r (Nat.primeFactors_mono (Dvd.intro_left _ rfl) hm hr)) h1

lemma fix_root {N : ℕ} {g : G} (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc N)) {z : Qb} (hz : z ^ N = 1) : g z = z := by
  have : z ∈ AutomorphyLiftingStatement.cyc N := IntermediateField.subset_adjoin ℚ _ hz
  exact (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg z this

lemma cyc_two {N : ℕ} (hN : Odd N) : AutomorphyLiftingStatement.cyc (2 * N) = AutomorphyLiftingStatement.cyc N := by
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.2 fun z hz => ?_
    have hz' : (z ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact hz
    rcases mul_self_eq_one_iff.1 (by rw [← sq]; exact hz' : z ^ N * z ^ N = 1) with h | h
    · exact IntermediateField.subset_adjoin ℚ _ h
    · have h1 : (-z) ^ N = 1 := by rw [hN.neg_pow, h, neg_neg]
      have h2 : -z ∈ AutomorphyLiftingStatement.cyc N := IntermediateField.subset_adjoin ℚ _ h1
      simpa using neg_mem h2
  · refine IntermediateField.adjoin_le_iff.2 fun z hz => ?_
    refine IntermediateField.subset_adjoin ℚ _ ?_
    show z ^ (2 * N) = 1
    have hz' : z ^ N = 1 := hz
    rw [mul_comm, pow_mul, hz', one_pow]

section
variable {N p : ℕ} {P : Ideal Zb} {φ : G}

lemma IsDegreeOnePrimeWithFrobenius₂.N_notMem (h : IsDegreeOnePrimeWithFrobenius₂ N p P φ) : (N : Zb) ∉ P := by
  have h2 := h.two
  rw [mul_comm] at h2
  exact nat_notMem_of_mul h2
lemma IsDegreeOnePrimeWithFrobenius₂.two_notMem (h : IsDegreeOnePrimeWithFrobenius₂ N p P φ) : (2 : Zb) ∉ P := by
  have := nat_notMem_of_mul h.two
  simpa using this

lemma IsDegreeOnePrimeWithFrobenius₂.q_mem (h : IsDegreeOnePrimeWithFrobenius₂ N p P φ) : ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : ℕ) : Zb) ∈ P := by
  have hq := h.qp
  unfold GaloisComparison.qq at hq ⊢
  have hf : Finite (𝓞 (AutomorphyLiftingStatement.cyc N) ⧸ P.under (𝓞 (AutomorphyLiftingStatement.cyc N))) := Nat.finite_of_card_ne_zero hq.ne_zero
  have := Fintype.ofFinite (𝓞 (AutomorphyLiftingStatement.cyc N) ⧸ P.under (𝓞 (AutomorphyLiftingStatement.cyc N)))
  have h1 := Nat.cast_card_eq_zero (𝓞 (AutomorphyLiftingStatement.cyc N) ⧸ P.under (𝓞 (AutomorphyLiftingStatement.cyc N)))
  rw [← Nat.card_eq_fintype_card, ← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.under_def, Ideal.mem_comap, map_natCast] at h1
  exact h1

lemma IsDegreeOnePrimeWithFrobenius₂.dvd (h : IsDegreeOnePrimeWithFrobenius₂ N p P φ) (hN : Odd N) : 2 * N ∣ GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P - 1 := by
  have hN0 : 0 < N := hN.pos
  set Q := GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P with hQ
  have hq := h.qp
  have hm := h.N_notMem
  have : NeZero N := ⟨hN0.ne'⟩
  have : NeZero (N : Qb) := ⟨Nat.cast_ne_zero.2 hN0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  let z : Zb := ⟨ζ, FiniteSubfieldCharSum.int_of_pow hN0 hζ.pow_eq_one⟩
  have hinj : Function.Injective (algebraMap Zb Qb) := RingOfIntegers.coe_injective
  have hz : IsPrimitiveRoot z N := IsPrimitiveRoot.of_map_of_injective (f := algebraMap Zb Qb) (hf := hinj) hζ
  have hfix : φ • z = z := RingOfIntegers.ext (fix_root h.fr.1 hζ.pow_eq_one)
  have h1 := h.fr.2 z
  rw [hfix] at h1
  have h2 : Ideal.Quotient.mk P z = Ideal.Quotient.mk P (z ^ Q) := Ideal.Quotient.eq.2 h1
  have h3 : z = z ^ Q := FiniteSubfieldCharSum.mk_inj P hm hz.pow_eq_one
    (by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]) h2
  have hq1 := hq.one_lt
  have h4 : z ^ (Q - 1) = 1 := by
    have hz0 : z ≠ 0 := hz.ne_zero hN0.ne'
    refine mul_left_cancel₀ hz0 ?_
    rw [← pow_succ', Nat.sub_add_cancel hq1.le, mul_one]
    exact h3.symm
  have h5 : N ∣ Q - 1 := hz.dvd_of_pow_eq_one _ h4
  have h6 : Odd Q := by
    refine hq.odd_of_ne_two fun e => h.two_notMem ?_
    have := h.q_mem
    rw [e] at this
    simpa using this
  have h7 : 2 ∣ Q - 1 := by
    obtain ⟨k, hk⟩ := h6
    exact ⟨k, by omega⟩
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.2 hN) h7 h5

lemma IsDegreeOnePrimeWithFrobenius₂.std (h : IsDegreeOnePrimeWithFrobenius₂ N p P φ) (hN : Odd N) : Std (2 * N) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) := by
  have hq := h.qp
  refine ⟨h.max, h.two, hq.one_lt, ?_, _, 1, hq, h.q_mem, (pow_one _).symm⟩
  exact ((Nat.modEq_iff_dvd' hq.one_lt.le).2 (h.dvd hN)).symm

lemma IsDegreeOnePrimeWithFrobenius₂.isFrobenius_cyclotomic_two_mul_of_odd (h : IsDegreeOnePrimeWithFrobenius₂ N p P φ) (hN : Odd N) : IsFrob (AutomorphyLiftingStatement.cyc (2 * N)) P φ := by
  rw [cyc_two hN]; exact h.fr
lemma IsDegreeOnePrimeWithFrobenius₂.qq2 (hN : Odd N) : GaloisComparison.qq (AutomorphyLiftingStatement.cyc (2 * N)) P = GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P := by
  rw [cyc_two hN]
end

section chr
attribute [local instance] Ideal.Quotient.field
variable {P : Ideal Zb} {m d e Q : ℕ}

lemma root_of_mem {x : Zb ⧸ P} (hP : P.IsMaximal) (hQ : 1 < Q) (hx : x ∈ FQx P Q) : x ^ (Q - 1) = 1 := by
  refine mul_left_cancel₀ hx.2 ?_
  rw [← pow_succ', Nat.sub_add_cancel hQ.le, mul_one]
  exact hx.1

lemma chr_lift (hs : Std m P Q) {x : Zb ⧸ P} (hx : x ∈ FQx P Q) :
    ∃ z : Zb, z ^ m = 1 ∧ Ideal.Quotient.mk P z = x ^ ((Q - 1) / m) ∧ chr m P Q x = (z : Qb) := by
  obtain ⟨hP, hm, hQ, hmod, -⟩ := hs
  have hd : m ∣ Q - 1 := (Nat.modEq_iff_dvd' hQ.le).1 hmod.symm
  have h1 : (x ^ ((Q - 1) / m)) ^ m = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hd]; exact root_of_mem hP hQ hx
  obtain ⟨z, hz, hzx⟩ := FiniteSubfieldCharSum.lift P hm h1
  exact ⟨z, hz, hzx, by rw [chr, ← hzx, FiniteSubfieldCharSum.teichmuller_mk_eq P hm hz]⟩

lemma chr_pow_m (hs : Std m P Q) {x : Zb ⧸ P} (hx : x ∈ FQx P Q) : chr m P Q x ^ m = 1 := by
  obtain ⟨z, hz, -, h⟩ := chr_lift hs hx
  rw [h]; exact algebraicInteger_coe_pow_eq_one hz

lemma chr_div (hs : Std m P Q) (hde : m = d * e) (he : 0 < e) {x : Zb ⧸ P} (hx : x ∈ FQx P Q) :
    chr d P Q x = chr m P Q x ^ e := by
  obtain ⟨z, hz, hzx, h⟩ := chr_lift hs hx
  have hd0 : (d : Zb) ∉ P := nat_notMem_of_mul (hde ▸ hs.2.1)
  have hdv : m ∣ Q - 1 := (Nat.modEq_iff_dvd' hs.2.2.1.le).1 hs.2.2.2.1.symm
  obtain ⟨t, ht⟩ := hdv
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exact absurd (by simp [h0]) hd0
    · exact h0
  have hmpos : 0 < m := by rw [hde]; positivity
  have e1 : (Q - 1) / d = (Q - 1) / m * e := by
    rw [ht, Nat.mul_div_cancel_left _ hmpos, hde, mul_assoc, Nat.mul_div_cancel_left _ hdpos, mul_comm]
  have hz2 : (z ^ e) ^ d = 1 := by
    rw [← pow_mul, mul_comm, ← hde, hz]
  rw [chr, e1, pow_mul, ← hzx, ← map_pow, FiniteSubfieldCharSum.teichmuller_mk_eq P hd0 hz2, h]
  simp

lemma chr_one_eq (hP : (d : Zb) ∉ P) : chr d P Q 1 = 1 := by
  have := FiniteSubfieldCharSum.teichmuller_mk_eq P hP (z := 1) (one_pow _)
  rw [chr, one_pow]
  simpa using this

lemma chr_zero (hP : P.IsMaximal) (hQ : d < Q) (hd : d ∣ Q - 1) (h0 : 0 < d) : chr d P Q 0 = 0 := by
  have h1 : (Q - 1) / d ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (by omega) hd) h0
    omega
  rw [chr, zero_pow h1]
  rcases teichmullerLift_eq_zero_or_root d P 0 with h | ⟨z, hz, h⟩
  · exact h
  · unfold tch at h ⊢
    split_ifs at h ⊢ with hh
    · exfalso
      have h2 := congrArg (Ideal.Quotient.mk P) hh.choose_spec.1
      rw [map_pow, hh.choose_spec.2, zero_pow h0.ne', map_one] at h2
      exact zero_ne_one h2
    · rfl

lemma powerResidueSymbol_eq_kummer_frobenius_div (hP : P.IsMaximal) (hm : (m : Zb) ∉ P) (hm0 : 0 < m) (hd : m ∣ Q - 1) (hQ : 1 < Q) {φ : G}
    (hφ : ∀ x : Zb, φ • x - x ^ Q ∈ P) {a : ℤ} (ha : (a : Zb) ∉ P) {γ : Qb} (hγ : γ ^ m = (a : Qb)) :
    chr m P Q ((a : ℤ) : Zb ⧸ P) = φ γ / γ := by
  have hgi : IsIntegral ℤ γ := IsIntegral.of_pow hm0 (by
    rw [hγ]; simpa using (isIntegral_algebraMap (R := ℤ) (A := Qb) (x := a)))
  let g : Zb := ⟨γ, hgi⟩
  have hg : g ^ m = (a : Zb) := RingOfIntegers.ext (by
    show γ ^ m = _
    rw [hγ]; simp)
  have hmg : Ideal.Quotient.mk P g ≠ 0 := fun h => ha (by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hg, map_pow, h, zero_pow hm0.ne'])
  have hγ0 : γ ≠ 0 := fun h => hmg (by
    have : g = 0 := RingOfIntegers.ext (by
      show γ = _
      simpa using h)
    rw [this, map_zero])
  have ha0 : (a : Qb) ≠ 0 := by rw [← hγ]; exact pow_ne_zero _ hγ0
  have hz : (φ γ / γ) ^ m = 1 := by
    rw [div_pow, ← map_pow, hγ, map_intCast, div_self ha0]
  let zb : Zb := ⟨φ γ / γ, FiniteSubfieldCharSum.int_of_pow hm0 hz⟩
  have hzb : zb ^ m = 1 := RingOfIntegers.ext (by
    show (φ γ / γ) ^ m = _
    rw [hz]; simp)
  have hmul : zb * g = φ • g := RingOfIntegers.ext (by
    show (φ γ / γ) * γ = φ γ
    exact div_mul_cancel₀ _ hγ0)
  have h1 : Ideal.Quotient.mk P (φ • g) = Ideal.Quotient.mk P (g ^ Q) := Ideal.Quotient.eq.2 (hφ g)
  have h2 : Ideal.Quotient.mk P zb = Ideal.Quotient.mk P g ^ (Q - 1) := by
    refine mul_right_cancel₀ hmg ?_
    rw [← map_mul, hmul, h1, map_pow, ← pow_succ, Nat.sub_add_cancel hQ.le]
  have h3 : ((a : ℤ) : Zb ⧸ P) ^ ((Q - 1) / m) = Ideal.Quotient.mk P zb := by
    obtain ⟨t, ht⟩ := hd
    have e : (Q - 1) / m = t := by rw [ht, Nat.mul_div_cancel_left _ hm0]
    rw [h2, e, ht, pow_mul, ← map_pow, hg, map_intCast]
  rw [chr, h3, FiniteSubfieldCharSum.teichmuller_mk_eq P hm hzb]
  rfl
end chr

end DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
open DworkFamily.M
variable {p : ℕ} [Fact p.Prime]

def rU (p : ℕ) [Fact p.Prime] : (Ol p)ˣ →* (kl p)ˣ := Units.map (IsLocalRing.residue (Ol p)).toMonoidHom
def omU (p : ℕ) [Fact p.Prime] : G →* (kl p)ˣ := (rU p).comp (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p)

lemma modCyclotomicUnit_val (g : G) : ((omU p g : (kl p)ˣ) : kl p) = om p g := by
  show IsLocalRing.residue (Ol p) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g : Ol p) = rs p (eps p g)
  rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, residueMap_coe₂]

def Gd (M : Fld) (ψ : G → (kl p)ˣ) : Prop := IsHom (Gal M) ψ ∧ Sm (Gal M) ψ
def HasCyclotomicWeight (M : Fld) (ψ : G → (kl p)ˣ) (w : ℕ) : Prop :=
  ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal M, ψ g * ψ (c * g * c⁻¹) = omU p g ^ w

def iv (ψ : G → (kl p)ˣ) (g : G) : (kl p)ˣ := ψ g⁻¹

variable {M : Fld} {ψ ψ' : G → (kl p)ˣ} {w w' : ℕ}

lemma gal_anti' {a b : Fld} (h : a ≤ b) {g : G} (hg : g ∈ Gal b) : g ∈ Gal a :=
  (IntermediateField.mem_fixingSubgroup_iff _ g).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg x (h hx)

lemma Gd.mul (h : Gd M ψ) (h' : Gd M ψ') : Gd M (fun g => ψ g * ψ' g) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · show ψ (a * b) * ψ' (a * b) = _
    rw [h.1 a ha b hb, h'.1 a ha b hb]; exact mul_mul_mul_comm _ _ _ _
  · obtain ⟨A, fA, hA⟩ := h.2
    obtain ⟨B, fB, hB⟩ := h'.2
    refine ⟨A ⊔ B, inferInstance, fun g hg hn => ?_⟩
    show ψ g * ψ' g = 1
    rw [hA g hg (gal_anti' le_sup_left hn), hB g hg (gal_anti' le_sup_right hn), one_mul]

lemma HasCyclotomicWeight.mul (h : HasCyclotomicWeight M ψ w) (h' : HasCyclotomicWeight M ψ' w') : HasCyclotomicWeight M (fun g => ψ g * ψ' g) (w + w') := fun c hc g hg => by
  show ψ g * ψ' g * (ψ _ * ψ' _) = _
  rw [pow_add, ← h c hc g hg, ← h' c hc g hg]
  exact mul_mul_mul_comm _ _ _ _

lemma smoothCharacter_one : Gd (p := p) M (fun _ => 1) :=
  ⟨fun _ _ _ _ => (one_mul _).symm, ⟨⊥, inferInstance, fun _ _ _ => rfl⟩⟩
lemma wt_one : HasCyclotomicWeight (p := p) M (fun _ => 1) 0 := fun _ _ _ _ => by simp

lemma Gd.pow (h : Gd M ψ) (k : ℕ) : Gd M (fun g => ψ g ^ k) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · show ψ (a * b) ^ k = _
    rw [h.1 a ha b hb, mul_pow]
  · obtain ⟨A, fA, hA⟩ := h.2
    exact ⟨A, fA, fun g hg hn => by
      show ψ g ^ k = 1
      rw [hA g hg hn, one_pow]⟩
lemma HasCyclotomicWeight.weight_zero_pow₂ (h : HasCyclotomicWeight M ψ 0) (k : ℕ) : HasCyclotomicWeight M (fun g => ψ g ^ k) 0 := fun c hc g hg => by
  show ψ g ^ k * ψ _ ^ k = _
  rw [← mul_pow, h c hc g hg]; simp

lemma Gd.iv (h : Gd M ψ) : Gd M (iv ψ) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · show ψ (a * b)⁻¹ = ψ a⁻¹ * ψ b⁻¹
    rw [mul_inv_rev, h.1 _ (inv_mem hb) _ (inv_mem ha), mul_comm]
  · obtain ⟨A, fA, hA⟩ := h.2
    exact ⟨A, fA, fun g hg hn => hA _ (inv_mem hg) (inv_mem hn)⟩

lemma weight_inv_of_dual (h : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal M, ψ g * ψ (c * g * c⁻¹) * omU p g ^ w = 1) :
    HasCyclotomicWeight M (iv ψ) w := fun c hc g hg => by
  have h1 := h c hc g⁻¹ (inv_mem hg)
  show ψ g⁻¹ * ψ (c * g * c⁻¹)⁻¹ = _
  have e : (c * g * c⁻¹)⁻¹ = c * g⁻¹ * c⁻¹ := by group
  rw [e]
  rw [map_inv, inv_pow] at h1
  exact mul_inv_eq_one.1 h1

lemma smoothCharacter_reduction {K : Fld} {θ : G → (Ol p)ˣ} (h : IsRep (Gal K) (PolarisedDeformation.c1 θ)) : Gd K (fun g => rU p (θ g)) := by
  have hh : IsHom (Gal K) θ := (TensorProductLifting.isRep_diagonalCharacters_iff.1 h 0).1
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · show rU p (θ (a * b)) = _
    rw [hh a ha b hb, map_mul]
  · obtain ⟨A, fA, hA⟩ := PolarisedDeformation.th2.sm_red_of_isRep h
    refine ⟨A, fA, fun g hg hn => Units.ext ?_⟩
    have := congrArg (fun x : GL (Fin 1) (kl p) => x.val 0 0) (hA g hg hn)
    have h2 : IsLocalRing.residue (Ol p) (θ g : Ol p) = 1 := by simpa [red, TensorProductLifting.dg] using this
    exact h2

lemma smoothCharacter_modCyclotomic (M : Fld) : Gd M (fun g => omU p g) := by
  have h : Gd (p := p) (⊥ : Fld) (fun g => rU p (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g)) :=
    smoothCharacter_reduction (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter)
  refine ⟨fun a _ b _ => map_mul _ a b, ?_⟩
  obtain ⟨A, fA, hA⟩ := h.2
  exact ⟨A, fA, fun g _ hn => hA g (MonodromyResidueSums.mem_gal_bot g) hn⟩

lemma weight_modCyclotomic_two (M : Fld) (hM : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal M, omU p (c * g * c⁻¹) = omU p g) :
    HasCyclotomicWeight M (fun g => omU p g) 2 := fun c hc g hg => by
  show omU p g * omU p (c * g * c⁻¹) = _
  rw [hM c hc g hg, sq]

variable {j : Qb →+* Ql p}

def IsAdmissibleJacobiExponent₂ (p m s : ℕ) (a : Fin s → ZMod m) : Prop :=
  0 < m ∧ ¬ p ∣ m ∧ 2 ≤ s ∧ (∀ i, a i ≠ 0) ∧ ∑ i, a i = 0

def thU (J : Jac p j) (m s : ℕ) (a : Fin s → ZMod m) : G → (kl p)ˣ := iv fun g => rU p (J.th m s a g)

variable {m s : ℕ} {a : Fin s → ZMod m}

lemma smoothCharacter_jacobi (J : Jac p j) (h : IsAdmissibleJacobiExponent₂ p m s a) : Gd (AutomorphyLiftingStatement.cyc m) (thU J m s a) :=
  Gd.iv (smoothCharacter_reduction (J.rep m s a h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2))

lemma wt_th (J : Jac p j) (h : IsAdmissibleJacobiExponent₂ p m s a) : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc m) (thU J m s a) (s - 2) := by
  refine weight_inv_of_dual fun c hc g hg => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have d := J.dual m s a h1 h2 h3 h4 h5 g hg
  have e := J.conj m s a h1 h2 h3 h4 h5 c hc g hg
  rw [e, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter] at d
  have u : J.th m s a g * J.th m s a (c * g * c⁻¹) * WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g ^ (s - 2) = 1 := by
    apply Units.ext
    apply Subtype.ext
    simpa using d
  have := congrArg (rU p) u
  rw [map_mul, map_mul, map_pow, map_one] at this
  exact this

lemma jc (J : Jac p j) (h : IsAdmissibleJacobiExponent₂ p m s a) {P : Ideal Zb} {φ : G} (hP : P.IsMaximal) (hp : (p : Zb) ∉ P)
    (hm : (m : Zb) ∉ P) (hf : IsFrob (AutomorphyLiftingStatement.cyc m) P φ) :
    In j (fermatJacobiTwistedCount m s a P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P)) ∧
      rs p (j (fermatJacobiTwistedCount m s a P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P))) = (-1) ^ s * ((thU J m s a φ : (kl p)ˣ) : kl p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e := J.frob m s a P φ h1 h2 h3 h4 h5 hP hp hm hf
  set X := j (fermatJacobiTwistedCount m s a P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P)) with hX
  let y : Ol p := (-1) ^ s * (J.th m s a φ⁻¹ : Ol p)
  have e2 : X = (y : Ql p) := by
    have h1 : ((-1 : Ql p) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; simp
    simp only [y]
    push_cast
    rw [e, ← mul_assoc, h1, one_mul]
  refine ⟨by unfold In; rw [← hX, e2]; exact y.2, ?_⟩
  rw [e2, residueMap_coe₂]
  simp only [y, map_mul, map_pow, map_neg, map_one]
  rfl

end DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Finset
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
open DworkFamily.M
variable {N n u : ℕ}

def PowersInsertZero (N n u : ℕ) : Finset (ZMod N) := insert 0 ((range n).image fun i => (u : ZMod N) ^ i)

lemma label_eq_ite_powersInsertZero (k : ZMod N) : lab N n u k = if k ∈ PowersInsertZero N n u then 0 else k := by
  have : (k = 0 ∨ MemPowersMod N n u k) ↔ k ∈ PowersInsertZero N n u := by
    simp only [PowersInsertZero, mem_insert, mem_image, mem_range, MemPowersMod]
    exact or_congr Iff.rfl ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, e.symm⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, e.symm⟩⟩
  simp only [lab, this]

section
variable (h : IsDworkParameterAnyRank N n u) [NeZero N]
include h

lemma par_pos : 0 < N := by have := h.three; omega
lemma rank_pos_of_dworkParameter : 0 < n := h.np.pos

lemma nt : Nontrivial (ZMod N) := by
  have : Fact (1 < N) := ⟨by have := h.three; omega⟩
  infer_instance

lemma dworkParameter_pow_rank_eq_one : (u : ZMod N) ^ n = 1 := by
  rw [← h.ord]; exact pow_orderOf_eq_one _

lemma zero_notin : (0 : ZMod N) ∉ (range n).image fun i => (u : ZMod N) ^ i := by
  have := nt h
  intro h0
  obtain ⟨i, hi, e⟩ := mem_image.1 h0
  have hi' : i < n := mem_range.1 hi
  have h1 : (u : ZMod N) ^ n = 0 := by
    rw [show n = i + (n - i) by omega, pow_add, e, zero_mul]
  rw [dworkParameter_pow_rank_eq_one h] at h1
  exact one_ne_zero h1

lemma card_A : ((range n).image fun i => (u : ZMod N) ^ i).card = n := by
  rw [card_image_of_injOn, card_range]
  intro a ha b hb e
  have h1 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
  rw [h.ord] at h1
  exact h1 (by simpa using ha) (by simpa using hb) e

lemma card_Sa : (PowersInsertZero N n u).card = n + 1 := by
  rw [PowersInsertZero, card_insert_of_notMem (zero_notin h), card_A h]

lemma sum_A : ∑ k ∈ (range n).image (fun i => (u : ZMod N) ^ i), k = 0 := by
  have hinj : Set.InjOn (fun i => (u : ZMod N) ^ i) (range n : Set ℕ) := by
    intro a ha b hb e
    have h1 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
    rw [h.ord] at h1
    exact h1 (by simpa using ha) (by simpa using hb) e
  rw [sum_image hinj]
  have h1 := mul_neg_geom_sum (u : ZMod N) n
  rw [dworkParameter_pow_rank_eq_one h, sub_self] at h1
  exact h.unit1.mul_right_eq_zero.1 (by simpa using h1)

lemma sum_all : ∑ k : ZMod N, k = 0 := by
  have h1 : ∑ k : ZMod N, k = - ∑ k : ZMod N, k := by
    rw [← sum_neg_distrib]
    exact (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k => k)).symm
  have h2 : (2 : ZMod N) * ∑ k : ZMod N, k = 0 := by
    rw [two_mul]; nth_rw 1 [h1]; simp
  have h3 : IsUnit (2 : ZMod N) := by
    have := (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 h.odd)
    simpa using this
  exact h3.mul_right_eq_zero.1 h2

lemma sum_label_eq_zero_of_dworkParameter : ∑ k : ZMod N, lab N n u k = 0 := by
  simp only [label_eq_ite_powersInsertZero]
  have h1 : ∑ k : ZMod N, (if k ∈ PowersInsertZero N n u then (0 : ZMod N) else k) =
      ∑ k : ZMod N, k - ∑ k ∈ PowersInsertZero N n u, k := by
    have e : ∀ k : ZMod N, (if k ∈ PowersInsertZero N n u then (0 : ZMod N) else k) = k - (if k ∈ PowersInsertZero N n u then k else 0) := by
      intro k; split_ifs <;> simp
    simp only [e]
    rw [sum_sub_distrib, sum_ite_mem, univ_inter]
  rw [h1, sum_all h, PowersInsertZero, sum_insert (zero_notin h), sum_A h]; simp

lemma fin_bij : Function.Bijective fun k : Fin N => ((k.val : ℕ) : ZMod N) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => Fin.ext ?_, by simp [ZMod.card]⟩
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this

lemma sum_fin : ∑ k : Fin N, lab N n u ((k.val : ℕ) : ZMod N) = 0 := by
  rw [(fin_bij h).sum_comp (fun k => lab N n u k)]
  exact sum_label_eq_zero_of_dworkParameter h

lemma card_nz : (univ.filter fun k : Fin N => lab N n u ((k.val : ℕ) : ZMod N) ≠ 0).card = N - (n + 1) := by
  have e : (univ.filter fun k : Fin N => lab N n u ((k.val : ℕ) : ZMod N) ≠ 0).card =
      (univ.filter fun k : ZMod N => lab N n u k ≠ 0).card := by
    refine card_bij (fun k _ => ((k.val : ℕ) : ZMod N)) (fun k hk => by simpa using hk) ?_ ?_
    · exact fun a _ b _ e => (fin_bij h).1 e
    · intro b hb
      obtain ⟨a, rfl⟩ := (fin_bij h).2 b
      exact ⟨a, by simpa using hb, rfl⟩
  have e2 : (univ.filter fun k : ZMod N => lab N n u k ≠ 0) = (PowersInsertZero N n u)ᶜ := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_compl, label_eq_ite_powersInsertZero]
    by_cases hk : k ∈ PowersInsertZero N n u
    · simp [hk]
    · have : k ≠ 0 := fun h0 => hk (h0 ▸ mem_insert_self _ _)
      simp [hk, this]
  rw [e, e2, card_compl, card_Sa h, ZMod.card]

lemma exists_nonzero_label_list : ∃ (r : ℕ) (a : Fin r → ZMod N), ListsNonzeroLabels N n u r a ∧ r + (n + 1) = N ∧ 2 ≤ r ∧ (∀ i, a i ≠ 0) ∧
    ∑ i, a i = 0 := by
  set Ms : Multiset (ZMod N) := ((univ : Finset (Fin N)).val.filter
    (fun k => lab N n u (k.val : ZMod N) ≠ 0)).map (fun k => lab N n u (k.val : ZMod N)) with hMs
  have hlen : Ms.toList.length = N - (n + 1) := by
    rw [Multiset.length_toList, hMs, Multiset.card_map]
    exact card_nz h
  have hmap : (univ : Finset (Fin Ms.toList.length)).val.map Ms.toList.get = Ms := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hle : n + 1 ≤ N := by
    have := card_le_univ (PowersInsertZero N n u)
    rwa [card_Sa h, ZMod.card] at this
  have hsum : ∑ i, Ms.toList.get i = 0 := by
    have h1 : ∑ i, Ms.toList.get i = ((univ : Finset (Fin Ms.toList.length)).val.map Ms.toList.get).sum := rfl
    rw [h1, hmap, hMs]
    have h2 := sum_fin h
    rw [← sum_filter_add_sum_filter_not univ (fun k : Fin N => lab N n u ((k.val : ℕ) : ZMod N) ≠ 0)] at h2
    have h3 : ∑ k ∈ univ.filter (fun k : Fin N => ¬ lab N n u ((k.val : ℕ) : ZMod N) ≠ 0),
        lab N n u ((k.val : ℕ) : ZMod N) = 0 := sum_eq_zero fun k hk => by
      simpa using (mem_filter.1 hk).2
    rw [h3, add_zero] at h2
    exact h2
  have hne : ∀ i, Ms.toList.get i ≠ 0 := fun i => by
    have h1 : Ms.toList.get i ∈ Ms := by
      rw [← Multiset.mem_toList]; exact List.get_mem _ _
    obtain ⟨k, hk, e⟩ := Multiset.mem_map.1 h1
    rw [← e]
    exact (Multiset.mem_filter.1 hk).2
  refine ⟨Ms.toList.length, Ms.toList.get, hmap, by omega, ?_, hne, hsum⟩
  have h0 : Ms.toList.length ≠ 0 := by
    intro e0
    have hall : PowersInsertZero N n u = univ := by
      apply Finset.eq_univ_of_card
      rw [card_Sa h, ZMod.card]
      omega
    have hm : (-1 : ZMod N) ∈ PowersInsertZero N n u := hall ▸ mem_univ _
    rw [PowersInsertZero, mem_insert] at hm
    have := nt h
    rcases hm with h1 | h1
    · exact neg_ne_zero.2 one_ne_zero h1
    · obtain ⟨i, hi, e⟩ := mem_image.1 h1
      exact h.neg ⟨i, mem_range.1 hi, e.symm⟩
  have h1 : Ms.toList.length ≠ 1 := by
    intro e
    have i0 : Fin Ms.toList.length := ⟨0, by omega⟩
    refine hne i0 ?_
    have hu : (univ : Finset (Fin Ms.toList.length)) = {i0} := by
      ext x; simp only [mem_univ, mem_singleton, true_iff]; apply Fin.ext; omega
    rw [hu, sum_singleton] at hsum
    exact hsum
  omega

def vx (N n u : ℕ) (w : ZMod (2 * N)) (i : Fin (N + 1)) : ZMod (2 * N) :=
  w * if i.val < N then 2 * ((lab N n u (i.val : ZMod N)).val : ZMod (2 * N)) + N else -(N : ZMod (2 * N))

lemma twistedExponentVector_ne_zero {w : ZMod (2 * N)} (hw : w = 1 ∨ w = -1) (i : Fin (N + 1)) : vx N n u w i ≠ 0 := by
  have hpos := par_pos h
  have h1 : (if i.val < N then 2 * ((lab N n u (i.val : ZMod N)).val : ZMod (2 * N)) + N
      else -(N : ZMod (2 * N))) ≠ 0 := by
    split_ifs
    · intro e
      have e' : (((2 * (lab N n u (i.val : ZMod N)).val + N : ℕ)) : ZMod (2 * N)) = 0 := by
        push_cast; exact e
      rw [ZMod.natCast_eq_zero_iff] at e'
      obtain ⟨a, ha⟩ := h.odd
      obtain ⟨b, hb⟩ := e'
      have : 2 * (lab N n u (i.val : ZMod N)).val + N = 2 * (N * b) := by rw [hb]; ring
      omega
    · intro e
      have e' : ((N : ℕ) : ZMod (2 * N)) = 0 := neg_eq_zero.1 e
      rw [ZMod.natCast_eq_zero_iff] at e'
      have := Nat.le_of_dvd hpos e'
      omega
  unfold vx
  rcases hw with rfl | rfl
  · rw [one_mul]; exact h1
  · rw [neg_one_mul]; exact neg_ne_zero.2 h1

lemma sum_twistedExponentVector_eq_zero (w : ZMod (2 * N)) : ∑ i, vx N n u w i = 0 := by
  have hpos := par_pos h
  unfold vx
  rw [← mul_sum, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.is_lt, if_true, lt_irrefl, if_false]
  set T := ∑ k : Fin N, (lab N n u ((k.val : ℕ) : ZMod N)).val with hT
  have hd : N ∣ T := by
    rw [← ZMod.natCast_eq_zero_iff, hT, Nat.cast_sum]
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    exact sum_fin h
  obtain ⟨t, ht⟩ := hd
  obtain ⟨c, hc⟩ := h.odd
  have h1 : ∑ k : Fin N, (2 * ((lab N n u ((k.val : ℕ) : ZMod N)).val : ZMod (2 * N)) + (N : ZMod (2 * N))) =
      ((2 * T + N * N : ℕ) : ZMod (2 * N)) := by
    rw [sum_add_distrib, ← mul_sum, hT]
    simp
  have h2 : ((2 * T + N * N : ℕ) : ZMod (2 * N)) = ((N : ℕ) : ZMod (2 * N)) := by
    rw [show 2 * T + N * N = N + 2 * N * (t + c) by rw [ht]; nth_rw 3 [hc]; ring]
    simp
  rw [h1, h2]
  simp
end
end DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
open DworkFamily.M
variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p}

lemma conj_root {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {z : Qb} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) : c z = z⁻¹ := by
  obtain ⟨f, hf⟩ := hc
  apply f.injective
  rw [hf, map_inv₀]
  have h1 : f z ^ m = 1 := by rw [← map_pow, hz, map_one]
  have h2 : ‖f z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 hm.ne'
  exact (Complex.inv_eq_conj h2).symm

lemma root_gal {N : ℕ} {g : G} (h : ∀ z : Qb, z ^ N = 1 → g z = z) : g ∈ Gal (AutomorphyLiftingStatement.cyc N) := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ g).2 fun x hx => ?_
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact g.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

lemma conj_gal {N : ℕ} {c : G} {g : G} (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc N)) :
    c * g * c⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc N) := root_gal fun z hz => by
  have h1 : (c⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  show c (g (c⁻¹ z)) = z
  rw [fix_root hg h1]
  exact c.apply_symm_apply z

def ResidueUnit₆ (j : Qb →+* Ql p) (x : Qb) : (kl p)ˣ :=
  if h : rs p (j x) ≠ 0 then Units.mk0 _ h else 1

lemma residue_embedding_ne_zero_of_root {x : Qb} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) : rs p (j x) ≠ 0 := by
  have hi : In j x := in_of_int (FiniteSubfieldCharSum.int_of_pow hm hx)
  intro h0
  have h1 := residue_embedding_pow (j := j) hi m
  rw [hx, residue_embedding_one, h0, zero_pow hm.ne'] at h1
  exact one_ne_zero h1

lemma coe_residueUnit₂ {x : Qb} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) : ((ResidueUnit₆ j x : (kl p)ˣ) : kl p) = rs p (j x) := by
  unfold ResidueUnit₆
  rw [dif_pos (residue_embedding_ne_zero_of_root hm hx)]
  rfl

lemma residueUnit_mul₃ {x y : Qb} {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) (hy : y ^ m = 1) :
    ResidueUnit₆ j (x * y) = ResidueUnit₆ j x * ResidueUnit₆ j y := by
  have hxy : (x * y) ^ m = 1 := by rw [mul_pow, hx, hy, one_mul]
  apply Units.ext
  rw [Units.val_mul, coe_residueUnit₂ hm hxy, coe_residueUnit₂ hm hx, coe_residueUnit₂ hm hy,
    residue_embedding_mul (in_of_int (FiniteSubfieldCharSum.int_of_pow hm hx)) (in_of_int (FiniteSubfieldCharSum.int_of_pow hm hy))]

lemma residueUnit_one₄ : ResidueUnit₆ j 1 = 1 := by
  apply Units.ext
  rw [coe_residueUnit₂ one_pos (one_pow 1), residue_embedding_one, Units.val_one]

def kummerCharacter₄ (j : Qb →+* Ql p) (γ : Qb) (g : G) : (kl p)ˣ := ResidueUnit₆ j (g γ / γ)

section
variable {m : ℕ} {a : ℤ} {γ : Qb}

lemma kummer_quotient_pow_eq_one₂ (ha : a ≠ 0) (hγ : γ ^ m = (a : Qb)) (g : G) : (g γ / γ) ^ m = 1 := by
  have ha0 : (a : Qb) ≠ 0 := by exact_mod_cast ha
  rw [div_pow, ← map_pow, hγ, map_intCast, div_self ha0]

lemma kummer_root_ne_zero (ha : a ≠ 0) (hm : 0 < m) (hγ : γ ^ m = (a : Qb)) : γ ≠ 0 := fun h => by
  have ha0 : (a : Qb) ≠ 0 := by exact_mod_cast ha
  rw [h, zero_pow hm.ne'] at hγ
  exact ha0 hγ.symm

lemma smoothCharacter_kummerCharacter (ha : a ≠ 0) (hm : 0 < m) (hγ : γ ^ m = (a : Qb)) : Gd (AutomorphyLiftingStatement.cyc m) (kummerCharacter₄ j γ) := by
  have h0 := kummer_root_ne_zero ha hm hγ
  refine ⟨fun x hx y _ => ?_, ?_⟩
  · have e : (x * y) γ / γ = (x γ / γ) * (y γ / γ) := by
      have h1 : y γ = (y γ / γ) * γ := (div_mul_cancel₀ _ h0).symm
      show x (y γ) / γ = _
      rw [h1, map_mul, fix_root hx (kummer_quotient_pow_eq_one₂ ha hγ y), ← h1]
      field_simp
    exact (congrArg (ResidueUnit₆ j) e).trans (residueUnit_mul₃ hm (kummer_quotient_pow_eq_one₂ ha hγ x) (kummer_quotient_pow_eq_one₂ ha hγ y))
  · refine ⟨IntermediateField.adjoin ℚ {γ}, IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral γ), fun g _ hn => ?_⟩
    have h1 : g γ = γ := (IntermediateField.mem_fixingSubgroup_iff _ g).1 hn γ
      (IntermediateField.subset_adjoin ℚ _ rfl)
    show ResidueUnit₆ j (g γ / γ) = 1
    rw [h1, div_self h0, residueUnit_one₄]

lemma weight_kummerCharacter_zero₂ (ha : a ≠ 0) (hm : 0 < m) (hγ : γ ^ m = (a : Qb)) : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc m) (kummerCharacter₄ j γ) 0 := by
  intro c hc g hg
  have h0 := kummer_root_ne_zero ha hm hγ
  have hz := kummer_quotient_pow_eq_one₂ ha hγ g
  have hη := kummer_quotient_pow_eq_one₂ ha hγ c⁻¹
  have e1 : c⁻¹ γ = (c⁻¹ γ / γ) * γ := (div_mul_cancel₀ _ h0).symm
  have e2 : g γ = (g γ / γ) * γ := (div_mul_cancel₀ _ h0).symm
  have key : (c * g * c⁻¹) γ / γ = (g γ / γ)⁻¹ := by
    have e3 : g (c⁻¹ γ) = (g γ / γ) * c⁻¹ γ := by
      conv_lhs => rw [e1, map_mul, fix_root hg hη, e2]
      conv_rhs => rw [e1]
      ring
    have e4 : (c * g * c⁻¹) γ = c (g (c⁻¹ γ)) := rfl
    have e5 : c (c⁻¹ γ) = γ := c.apply_symm_apply γ
    rw [e4, e3, map_mul, e5, conj_root hc hm hz, mul_div_assoc, div_self h0, mul_one]
  show ResidueUnit₆ j (g γ / γ) * ResidueUnit₆ j ((c * g * c⁻¹) γ / γ) = _
  have hz' : ((g γ / γ)⁻¹) ^ m = 1 := by rw [inv_pow, hz, inv_one]
  rw [key, ← residueUnit_mul₃ hm hz hz', mul_inv_cancel₀ (div_ne_zero (by simpa using h0) h0), residueUnit_one₄, pow_zero]

lemma chr_val {P : Ideal Zb} {Q : ℕ} (hP : P.IsMaximal) (hm : (m : Zb) ∉ P) (hm0 : 0 < m) (hd : m ∣ Q - 1)
    (hQ : 1 < Q) {φ : G} (hφ : ∀ x : Zb, φ • x - x ^ Q ∈ P) (ha : (a : Zb) ∉ P) (ha0 : a ≠ 0)
    (hγ : γ ^ m = (a : Qb)) :
    rs p (j (chr m P Q ((a : ℤ) : Zb ⧸ P))) = ((kummerCharacter₄ j γ φ : (kl p)ˣ) : kl p) := by
  rw [powerResidueSymbol_eq_kummer_frobenius_div hP hm hm0 hd hQ hφ ha hγ]
  exact (coe_residueUnit₂ hm0 (kummer_quotient_pow_eq_one₂ ha0 hγ φ)).symm
end

lemma modCyclotomic_eq_of_action_on_roots {g : G} {a : ℕ} (h : ∀ z : Qb, z ^ p = 1 → g z = z ^ a) : ((omU p g : (kl p)ˣ) : kl p) = (a : kl p) := by
  have h1 : PadicInt.toZModPow 1 ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) = (a : ZMod (p ^ 1)) := by
    rw [cyclotomicCharacter.toZModPow]
    symm
    refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
    have hz : (t : Qb) ^ p ^ 1 = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
    rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hz]
    exact h t (by simpa using hz)
  have h2 : ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) - (a : ℤ_[p]) ∈
      RingHom.ker (PadicInt.toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1)) := by
    rw [RingHom.mem_ker, map_sub, h1, map_natCast, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h2
  obtain ⟨t, ht⟩ := h2
  let y : Ol p := ⟨algebraMap ℚ_[p] (Ql p) (t : ℚ_[p]), mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_algebraMap']; exact PadicInt.norm_le_one _)⟩
  have e : (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g : Ol p) = (a : Ol p) + (p : Ol p) * y := by
    apply Subtype.ext
    rw [WeilDeligneTheory.A.coe_integralCyclotomicCharacter]
    have e1 : ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) = a + p * t := by
      rw [pow_one] at ht
      rw [← ht]; ring
    unfold eps
    rw [e1]
    push_cast
    simp [y]
  show IsLocalRing.residue (Ol p) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g : Ol p) = _
  have hp0 : (p : kl p) = 0 := by
    have := PolarisedDeformation.hf.char_kl (l := p)
    exact CharP.cast_eq_zero _ p
  rw [e, map_add, map_mul, map_natCast, map_natCast, hp0, zero_mul, add_zero]

lemma exists_gen {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) :
    ∃ g ∈ Gal (AutomorphyLiftingStatement.cyc N), ∀ k, 0 < k → k < p - 1 → omU p g ^ k ≠ 1 := by
  have hpp : p.Prime := Fact.out
  have hcop : N.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hpp).2 hp).symm
  obtain ⟨a0, ha0⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf a0 = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha0, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hpp]
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hcop 1 (a0 : ZMod p).val
  have hc1 : a.Coprime N := by
    have := ha1.gcd_eq
    rw [Nat.Coprime, this]; simp
  have hc2 : a.Coprime p := by
    have := ha2.gcd_eq
    rw [Nat.Coprime, this]; exact ZMod.val_coe_unit_coprime a0
  have hNp : 0 < N * p := Nat.mul_pos hN hpp.pos
  have : NeZero (N * p) := ⟨hNp.ne'⟩
  have : NeZero ((N * p : ℕ) : Qb) := ⟨Nat.cast_ne_zero.2 hNp.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (N * p)
  have hζa : IsPrimitiveRoot (ζ ^ a) (N * p) := hζ.pow_of_coprime a (Nat.Coprime.mul_right hc1 hc2)
  have hmin : minpoly ℚ (ζ ^ a) = minpoly ℚ ζ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hNp, ← Polynomial.cyclotomic_eq_minpoly_rat hζa hNp]
  obtain ⟨g, hg⟩ := IsConjRoot.exists_algEquiv (K := ℚ) (L := Qb) (x := ζ ^ a) (y := ζ) hmin
  have hact : ∀ z : Qb, z ^ (N * p) = 1 → g z = z ^ a := fun z hz => by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, hg, ← pow_mul, ← pow_mul, mul_comm]
  refine ⟨g, root_gal fun z hz => ?_, fun k hk0 hk1 h1 => ?_⟩
  · rw [hact z (by rw [pow_mul, hz, one_pow]), pow_eq_pow_mod _ hz, ha1, ← pow_eq_pow_mod _ hz, pow_one]
  · have h2 : ((omU p g : (kl p)ˣ) : kl p) = (a : kl p) :=
      modCyclotomic_eq_of_action_on_roots fun z hz => hact z (by rw [mul_comm, pow_mul, hz, one_pow])
    have h3 := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val, h2, Units.val_one] at h3
    have := PolarisedDeformation.hf.char_kl (l := p)
    let ι : ZMod p →+* kl p := ZMod.castHom (dvd_refl p) (kl p)
    have hι : Function.Injective ι := ι.injective
    have h4 : ((a : ZMod p)) ^ k = 1 := hι (by rw [map_pow, map_natCast, h3, map_one])
    have h5 : (a : ZMod p) = a0 := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 ha2, ZMod.natCast_zmod_val]
    have h6 : a0 ^ k = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, ← h5, h4, Units.val_one])
    have h7 := orderOf_dvd_of_pow_eq_one h6
    rw [hord] at h7
    have := Nat.le_of_dvd hk0 h7
    omega
end DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Finset
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
open DworkFamily.M
attribute [local instance] Ideal.Quotient.field
variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {N n u Q : ℕ} {P : Ideal Zb}

def DD (m : ℕ) (P : Ideal Zb) (Q : ℕ) (α β : ZMod m) : Qb :=
  ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q) (_ : s ≠ 1), chr m P Q s ^ α.val * chr m P Q (1 - s) ^ β.val

lemma in_chr (m : ℕ) (P : Ideal Zb) (Q : ℕ) (x : Zb ⧸ P) : In j (chr m P Q x) := embedding_integral_teichmullerLift _ _ _

lemma finite_frobeniusFixedUnits₃ (hP : P.IsMaximal) (hQ : 1 < Q) : (FQx P Q).Finite := by
  refine ((Polynomial.nthRoots (Q - 1) (1 : Zb ⧸ P)).toFinset.finite_toSet).subset fun x hx => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_nthRoots (by omega)).2 (root_of_mem hP hQ hx)

lemma one_mem_frobeniusFixedUnits₂ (hP : P.IsMaximal) : (1 : Zb ⧸ P) ∈ FQx P Q := ⟨one_pow _, one_ne_zero⟩

lemma residueJacobiSum_eq_sum_erase_one (hP : P.IsMaximal) (hQ : 1 < Q) (m : ℕ) (α β : ZMod m) :
    DD m P Q α β = ∑ s ∈ (finite_frobeniusFixedUnits₃ hP hQ).toFinset.erase 1, chr m P Q s ^ α.val * chr m P Q (1 - s) ^ β.val := by
  rw [← finsum_mem_coe_finset]
  unfold DD
  refine finsum_congr fun s => ?_
  by_cases h1 : s ∈ FQx P Q <;> by_cases h2 : s = 1 <;> simp [h1, h2]

lemma pow_N (hN : Odd N) (hs : Std (2 * N) P Q) {x : Zb ⧸ P} (hx : x ∈ FQx P Q) (e : ZMod N) :
    chr N P Q x ^ e.val = chr (2 * N) P Q x ^ (((2 * e.val : ℕ) : ZMod (2 * N))).val := by
  have hpos := hN.pos
  have : NeZero N := ⟨hpos.ne'⟩
  have hlt : 2 * e.val < 2 * N := by have := ZMod.val_lt e; omega
  rw [ZMod.val_natCast_of_lt hlt, chr_div hs (mul_comm 2 N) two_pos hx, ← pow_mul]

lemma pow_2 (hN : Odd N) (hs : Std (2 * N) P Q) {x : Zb ⧸ P} (hx : x ∈ FQx P Q) (e : ZMod N) :
    chr 2 P Q x * chr N P Q x ^ e.val =
      chr (2 * N) P Q x ^ (((2 * e.val : ℕ) : ZMod (2 * N)) + (N : ZMod (2 * N))).val := by
  have hpos := hN.pos
  rw [chr_div hs rfl hpos hx, chr_div (d := N) hs (mul_comm 2 N) two_pos hx, ← pow_mul, ← pow_add,
    ← Nat.cast_add, ZMod.val_natCast, ← pow_eq_pow_mod _ (chr_pow_m hs hx)]
  congr 1
  ring

theorem ident (hN : Odd N) (hp : ¬ p ∣ N) (hs : Std (2 * N) P Q) (hq : Q.Prime) (hqP : (Q : Zb) ∈ P)
    (e : Fin n → ZMod N) (b : Fin n → ZMod (2 * N)) (t : Fin n → kl p)
    (H : ∀ s ∈ FQx P Q, s ≠ 1 → rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (Q - 2)) 1 Q)) =
      ∑ i, t i * rs p (j (chr N P Q s)) ^ (e i).val * rs p (j (chr (2 * N) P Q (1 - s))) ^ (b i).val) :
    rs p (j ((-1) ^ (N - 2) * ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), cnt N n u P (s ^ (Q - 2)) 1 Q)) -
      rs p (j ((-1) ^ (N - 2) * ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), chr 2 P Q s * cnt N n u P (s ^ (Q - 2)) 1 Q)) =
    ∑ i, t i * (rs p (j (DD (2 * N) P Q ((2 * (e i).val : ℕ) : ZMod (2 * N)) (b i))) -
      rs p (j (DD (2 * N) P Q (((2 * (e i).val : ℕ) : ZMod (2 * N)) + (N : ZMod (2 * N))) (b i)))) := by
  have hP : P.IsMaximal := hs.1
  have hQ : 1 < Q := hq.one_lt
  have hN0 := hN.pos
  have h2N : (2 : Zb) ∉ P := by
    have := nat_notMem_of_mul hs.2.1
    simpa using this
  have h2o : ((2 : ℕ) : Zb) ∉ P := by simpa using h2N
  set FF := (finite_frobeniusFixedUnits₃ hP hQ).toFinset with hFF
  have h1F : (1 : Zb ⧸ P) ∈ FF := (Set.Finite.mem_toFinset _).2 (one_mem_frobeniusFixedUnits₂ hP)
  have hsg : In j ((-1 : Qb) ^ (N - 2)) := in_one.neg.pow _
  let c : (Zb ⧸ P) → Qb := fun s => (-1) ^ (N - 2) * cnt N n u P (s ^ (Q - 2)) 1 Q
  have hc : ∀ s, In j (c s) := fun s => hsg.mul (in_cnt hN0 hp hq P hP hqP _ _)
  let A : (Zb ⧸ P) → kl p := fun s => rs p (j (c s))
  have e1 : rs p (j ((-1) ^ (N - 2) * ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), cnt N n u P (s ^ (Q - 2)) 1 Q)) =
      A 1 + ∑ s ∈ FF.erase 1, A s := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_frobeniusFixedUnits₃ hP hQ), ← hFF, mul_sum, residue_embedding_sum _ _ fun s _ => hc s]
    exact (add_sum_erase FF A h1F).symm
  have e2 : rs p (j ((-1) ^ (N - 2) * ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), chr 2 P Q s * cnt N n u P (s ^ (Q - 2)) 1 Q)) =
      A 1 + ∑ s ∈ FF.erase 1, rs p (j (chr 2 P Q s)) * A s := by
    have hm : ∀ s, (-1) ^ (N - 2) * (chr 2 P Q s * cnt N n u P (s ^ (Q - 2)) 1 Q) = chr 2 P Q s * c s := fun s => by
      simp only [c]; ring
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_frobeniusFixedUnits₃ hP hQ), ← hFF, mul_sum]
    simp only [hm]
    rw [residue_embedding_sum _ _ fun s _ => (in_chr 2 P Q s).mul (hc s)]
    simp only [residue_embedding_mul (in_chr 2 P Q _) (hc _)]
    rw [← add_sum_erase FF _ h1F, chr_one_eq h2o, residue_embedding_one, one_mul]
  have e3 : ∑ s ∈ FF.erase 1, A s = ∑ i, t i * rs p (j (DD (2 * N) P Q ((2 * (e i).val : ℕ) : ZMod (2 * N)) (b i))) := by
    have hfx : ∀ s ∈ FF.erase 1, s ∈ FQx P Q ∧ s ≠ 1 := fun s hs' =>
      ⟨(Set.Finite.mem_toFinset _).1 (mem_of_mem_erase hs'), ne_of_mem_erase hs'⟩
    rw [sum_congr rfl fun s hs' => H s (hfx s hs').1 (hfx s hs').2, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [residueJacobiSum_eq_sum_erase_one hP hQ, residue_embedding_sum _ _ fun s _ => ((in_chr _ _ _ _).pow _).mul ((in_chr _ _ _ _).pow _), mul_sum]
    refine sum_congr rfl fun s hs' => ?_
    rw [residue_embedding_mul ((in_chr _ _ _ _).pow _) ((in_chr _ _ _ _).pow _), ← pow_N hN hs (hfx s hs').1, residue_embedding_pow (in_chr _ _ _ _),
      residue_embedding_pow (in_chr _ _ _ _), mul_assoc]
  have e4 : ∑ s ∈ FF.erase 1, rs p (j (chr 2 P Q s)) * A s =
      ∑ i, t i * rs p (j (DD (2 * N) P Q (((2 * (e i).val : ℕ) : ZMod (2 * N)) + (N : ZMod (2 * N))) (b i))) := by
    have hfx : ∀ s ∈ FF.erase 1, s ∈ FQx P Q ∧ s ≠ 1 := fun s hs' =>
      ⟨(Set.Finite.mem_toFinset _).1 (mem_of_mem_erase hs'), ne_of_mem_erase hs'⟩
    rw [sum_congr rfl fun s hs' => by rw [show A s = _ from H s (hfx s hs').1 (hfx s hs').2, mul_sum], sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [residueJacobiSum_eq_sum_erase_one hP hQ, residue_embedding_sum _ _ fun s _ => ((in_chr _ _ _ _).pow _).mul ((in_chr _ _ _ _).pow _), mul_sum]
    refine sum_congr rfl fun s hs' => ?_
    rw [residue_embedding_mul ((in_chr _ _ _ _).pow _) ((in_chr _ _ _ _).pow _), ← pow_2 hN hs (hfx s hs').1,
      residue_embedding_mul (in_chr _ _ _ _) ((in_chr _ _ _ _).pow _), residue_embedding_pow (in_chr _ _ _ _), residue_embedding_pow (in_chr _ _ _ _)]
    ring
  rw [e1, e2, e3, e4, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm

end DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
open DworkFamily.M
attribute [local instance] Ideal.Quotient.field
variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p}

def ev (X : Multiset (G → (kl p)ˣ)) (φ : G) : kl p := (X.map fun ψ => ((ψ φ : (kl p)ˣ) : kl p)).sum

def IsVirtualCharacterSum (M : Fld) (Pr : Ideal Zb → G → Prop) (v : Ideal Zb → G → kl p) (W : Set ℕ) (k : ℕ) : Prop :=
  ∃ X Y : Multiset (G → (kl p)ˣ), Multiset.card X + Multiset.card Y ≤ k ∧
    (∀ ψ ∈ X + Y, Gd M ψ ∧ ∃ w ∈ W, HasCyclotomicWeight M ψ w) ∧ ∀ P φ, Pr P φ → v P φ = ev X φ - ev Y φ

variable {M : Fld} {Pr : Ideal Zb → G → Prop} {v v' : Ideal Zb → G → kl p} {W : Set ℕ} {k k' : ℕ}

lemma IsVirtualCharacterSum.congr (h : IsVirtualCharacterSum M Pr v W k) (e : ∀ P φ, Pr P φ → v' P φ = v P φ) : IsVirtualCharacterSum M Pr v' W k := by
  obtain ⟨X, Y, h1, h2, h3⟩ := h
  exact ⟨X, Y, h1, h2, fun P φ hh => (e P φ hh).trans (h3 P φ hh)⟩
lemma IsVirtualCharacterSum.mono {W' : Set ℕ} {k' : ℕ} (h : IsVirtualCharacterSum M Pr v W k) (hW : W ⊆ W') (hk : k ≤ k') : IsVirtualCharacterSum M Pr v W' k' := by
  obtain ⟨X, Y, h1, h2, h3⟩ := h
  exact ⟨X, Y, h1.trans hk, fun ψ hψ => ⟨(h2 ψ hψ).1, by
    obtain ⟨w, hw, h⟩ := (h2 ψ hψ).2
    exact ⟨w, hW hw, h⟩⟩, h3⟩
lemma isVirtualCharacterSum_zero : IsVirtualCharacterSum M Pr (fun _ _ => (0 : kl p)) W 0 :=
  ⟨0, 0, by simp, by simp, fun _ _ _ => by simp [ev]⟩
lemma isVirtualCharacterSum_of_character {ψ : G → (kl p)ˣ} {w : ℕ} (h1 : Gd M ψ) (h2 : HasCyclotomicWeight M ψ w) (hw : w ∈ W)
    (h3 : ∀ P φ, Pr P φ → v P φ = ((ψ φ : (kl p)ˣ) : kl p)) : IsVirtualCharacterSum M Pr v W 1 :=
  ⟨{ψ}, 0, by simp, fun θ hθ => by
    have : θ = ψ := by simpa using hθ
    exact this ▸ ⟨h1, w, hw, h2⟩, fun P φ hh => by simp [ev, h3 P φ hh]⟩
lemma IsVirtualCharacterSum.neg (h : IsVirtualCharacterSum M Pr v W k) : IsVirtualCharacterSum M Pr (fun P φ => - v P φ) W k := by
  obtain ⟨X, Y, h1, h2, h3⟩ := h
  exact ⟨Y, X, by omega, fun ψ hψ => h2 ψ (by rwa [add_comm]), fun P φ hh => by beta_reduce; rw [h3 P φ hh]; ring⟩
lemma ev_add (X Y : Multiset (G → (kl p)ˣ)) (φ : G) : ev (X + Y) φ = ev X φ + ev Y φ := by
  simp [ev]
lemma IsVirtualCharacterSum.add (h : IsVirtualCharacterSum M Pr v W k) (h' : IsVirtualCharacterSum M Pr v' W k') : IsVirtualCharacterSum M Pr (fun P φ => v P φ + v' P φ) W (k + k') := by
  obtain ⟨X, Y, h1, h2, h3⟩ := h
  obtain ⟨X', Y', h1', h2', h3'⟩ := h'
  refine ⟨X + X', Y + Y', by simp only [Multiset.card_add]; omega, fun ψ hψ => ?_, fun P φ hh => ?_⟩
  · simp only [Multiset.mem_add] at hψ h2 h2'
    rcases hψ with (h | h) | (h | h)
    · exact h2 ψ (Or.inl h)
    · exact h2' ψ (Or.inl h)
    · exact h2 ψ (Or.inr h)
    · exact h2' ψ (Or.inr h)
  · beta_reduce; rw [h3 P φ hh, h3' P φ hh, ev_add, ev_add]; ring
lemma isVirtualCharacterSum_sum {n : ℕ} {f : Fin n → Ideal Zb → G → kl p} (h : ∀ i, IsVirtualCharacterSum M Pr (f i) W k) :
    IsVirtualCharacterSum M Pr (fun P φ => ∑ i, f i P φ) W (n * k) := by
  have key : ∀ s : Finset (Fin n), IsVirtualCharacterSum M Pr (fun P φ => ∑ i ∈ s, f i P φ) W (s.card * k) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using isVirtualCharacterSum_zero
    | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm]
      exact ((h a).add ih).congr fun P φ _ => Finset.sum_insert ha
  simpa using key Finset.univ
lemma IsVirtualCharacterSum.mul_character {θ : G → (kl p)ˣ} {w : ℕ} (h : IsVirtualCharacterSum M Pr v W k) (h1 : Gd M θ) (h2 : HasCyclotomicWeight M θ w) :
    IsVirtualCharacterSum M Pr (fun P φ => ((θ φ : (kl p)ˣ) : kl p) * v P φ) ((· + w) '' W) k := by
  obtain ⟨X, Y, h3, h4, h5⟩ := h
  let f : (G → (kl p)ˣ) → G → (kl p)ˣ := fun ψ g => ψ g * θ g
  refine ⟨X.map f, Y.map f, by simpa using h3, fun ψ hψ => ?_, fun P φ hh => ?_⟩
  · rw [← Multiset.map_add, Multiset.mem_map] at hψ
    obtain ⟨a, ha, rfl⟩ := hψ
    obtain ⟨g1, w', hw, g2⟩ := h4 a ha
    exact ⟨g1.mul h1, w' + w, ⟨w', hw, rfl⟩, g2.mul h2⟩
  · have e : ∀ Z : Multiset (G → (kl p)ˣ), ev (Z.map f) φ = ((θ φ : (kl p)ˣ) : kl p) * ev Z φ := fun Z => by
      simp only [ev, Multiset.map_map, ← Multiset.sum_map_mul_left]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun ψ _ => by simp [f, mul_comm])
    beta_reduce; rw [h5 P φ hh, e, e, mul_sub]

lemma residue_embedding_neg_one_pow (s : ℕ) : rs p (j ((-1) ^ s)) = (-1) ^ s := by
  rw [residue_embedding_pow in_one.neg, residue_embedding_neg in_one, residue_embedding_one]

lemma IsVirtualCharacterSum.scale {y : Ideal Zb → G → Qb} (x : Qb) (hx : x = 1 ∨ x = -1) (h : IsVirtualCharacterSum M Pr v W k)
    (h1 : ∀ P φ, Pr P φ → In j (y P φ)) (h2 : ∀ P φ, Pr P φ → v P φ = rs p (j (y P φ))) :
    IsVirtualCharacterSum M Pr (fun P φ => rs p (j (x * y P φ))) W k := by
  rcases hx with rfl | rfl
  · exact h.congr fun P φ hh => by rw [one_mul, h2 P φ hh]
  · exact h.neg.congr fun P φ hh => by rw [neg_one_mul, residue_embedding_neg (h1 P φ hh), h2 P φ hh]

variable {N : ℕ}

lemma jc2 (J : Jac p j) (hN : Odd N) {s : ℕ} {a : Fin s → ZMod (2 * N)} (h : IsAdmissibleJacobiExponent₂ p (2 * N) s a) {P : Ideal Zb}
    {φ : G} (hk : IsDegreeOnePrimeWithFrobenius₂ N p P φ) :
    In j (fermatJacobiTwistedCount (2 * N) s a P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) ∧
      rs p (j (fermatJacobiTwistedCount (2 * N) s a P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) = (-1) ^ s * ((thU J (2 * N) s a φ : (kl p)ˣ) : kl p) := by
  have := jc J h hk.max hk.pp hk.two (hk.isFrobenius_cyclotomic_two_mul_of_odd hN)
  rwa [IsDegreeOnePrimeWithFrobenius₂.qq2 hN] at this

lemma residue_sign_mul_fermatTwistedCount (J : Jac p j) (hN : Odd N) {s : ℕ} {a : Fin s → ZMod (2 * N)} (h : IsAdmissibleJacobiExponent₂ p (2 * N) s a) {P : Ideal Zb}
    {φ : G} (hk : IsDegreeOnePrimeWithFrobenius₂ N p P φ) :
    rs p (j ((-1) ^ s * fermatJacobiTwistedCount (2 * N) s a P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) = ((thU J (2 * N) s a φ : (kl p)ˣ) : kl p) := by
  obtain ⟨h1, h2⟩ := jc2 J hN h hk
  have h3 : ((-1 : kl p) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; simp
  rw [residue_embedding_mul (in_one.neg.pow s) h1, residue_embedding_neg_one_pow, h2, ← mul_assoc, h3, one_mul]

lemma gd2 (hN : Odd N) {ψ : G → (kl p)ˣ} (h : Gd (AutomorphyLiftingStatement.cyc (2 * N)) ψ) : Gd (AutomorphyLiftingStatement.cyc N) ψ := by rwa [cyc_two hN] at h
lemma wt2 (hN : Odd N) {ψ : G → (kl p)ˣ} {w : ℕ} (h : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc (2 * N)) ψ w) : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) ψ w := by
  rwa [cyc_two hN] at h

end DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
open DworkFamily.M
attribute [local instance] Ideal.Quotient.field
variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {N n u : ℕ} {Pr : Ideal Zb → G → Prop}

lemma chr_m1 (hN : Odd N) {P : Ideal Zb} {φ : G} (hk : IsDegreeOnePrimeWithFrobenius₂ N p P φ) {γ : Qb} (hγ : γ ^ (2 * N) = ((-1 : ℤ) : Qb)) :
    rs p (j (chr (2 * N) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) (-1))) = ((kummerCharacter₄ j γ φ : (kl p)ˣ) : kl p) := by
  have h2N : 0 < 2 * N := by have := hN.pos; omega
  have ha : (((-1 : ℤ)) : Zb) ∉ P := fun h => hk.max.ne_top ((Ideal.eq_top_iff_one P).2 (by
    have := P.neg_mem_iff.2 h
    simpa using this))
  have := chr_val (j := j) hk.max hk.two h2N (hk.dvd hN) hk.qp.one_lt (φ := φ) (fun x => hk.fr.2 x) ha
    (by norm_num) hγ
  simpa using this

theorem isVirtualCharacterSum_residueJacobiSum (sd : PowerResidueJacobiSumChar) (J : Jac p j) (hN : Odd N) (hp : ¬ p ∣ 2 * N) (hPr : ∀ P φ, Pr P φ → IsDegreeOnePrimeWithFrobenius₂ N p P φ)
    (α β : ZMod (2 * N)) (hα : α ≠ 0) :
    IsVirtualCharacterSum (AutomorphyLiftingStatement.cyc N) Pr (fun P φ => rs p (j (DD (2 * N) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) α β))) {0, 1} 1 := by
  have hN0 := hN.pos
  have h3N : 1 < 2 * N := by omega
  have h2N : 0 < 2 * N := by omega
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (((-1 : ℤ)) : Qb) h2N
  have h1 : (-1 : ℤ) ≠ 0 := by norm_num
  have gk : Gd (AutomorphyLiftingStatement.cyc N) (kummerCharacter₄ j γ) := gd2 hN (smoothCharacter_kummerCharacter h1 h2N hγ)
  have wk : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) (kummerCharacter₄ j γ) 0 := wt2 hN (weight_kummerCharacter_zero₂ h1 h2N hγ)
  have hsd : ∀ P φ, Pr P φ →
      (β ≠ 0 → α + β ≠ 0 → DD (2 * N) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) α β =
        chr (2 * N) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) (-1) ^ (α + β).val *
          fermatJacobiTwistedCount (2 * N) 3 ![-α, -β, α + β] P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) ∧
      (β = 0 → DD (2 * N) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) α β = -1) ∧
      (α + β = 0 → DD (2 * N) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) α β =
        -(chr (2 * N) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) (-1)) ^ α.val) := fun P φ hh =>
    sd (2 * N) α β h3N hα P _ ((hPr P φ hh).std hN)
  by_cases hβ : β = 0
  · exact (isVirtualCharacterSum_of_character (v := fun _ _ => (1 : kl p)) (w := 0) smoothCharacter_one wt_one (by simp) (fun _ _ _ => by simp)).neg.congr
      fun P φ hh => by rw [(hsd P φ hh).2.1 hβ, residue_embedding_neg in_one, residue_embedding_one]
  by_cases hs : α + β = 0
  · refine (isVirtualCharacterSum_of_character (v := fun _ φ => ((kummerCharacter₄ j γ φ : (kl p)ˣ) : kl p) ^ α.val) (w := 0) (gk.pow α.val) (wk.weight_zero_pow₂ α.val)
      (by simp) (fun _ _ _ => by simp)).neg.congr fun P φ hh => ?_
    rw [(hsd P φ hh).2.2 hs, residue_embedding_neg ((in_chr _ _ _ _).pow _), residue_embedding_pow (in_chr _ _ _ _), chr_m1 hN (hPr P φ hh) hγ]
  · have hj : IsAdmissibleJacobiExponent₂ p (2 * N) 3 ![-α, -β, α + β] := by
      refine ⟨h2N, hp, by omega, fun i => ?_, ?_⟩
      · fin_cases i
        · simpa using hα
        · simpa using hβ
        · simpa using hs
      · simp [Fin.sum_univ_three]; ring
    refine (isVirtualCharacterSum_of_character (v := fun _ φ => ((kummerCharacter₄ j γ φ : (kl p)ˣ) : kl p) ^ (α + β).val *
        ((thU J (2 * N) 3 ![-α, -β, α + β] φ : (kl p)ˣ) : kl p)) (w := 0 + (3 - 2))
      ((gk.pow (α + β).val).mul (gd2 hN (smoothCharacter_jacobi J hj))) ((wk.weight_zero_pow₂ (α + β).val).mul (wt2 hN (wt_th J hj)))
      (by simp) (fun _ _ _ => by simp)).neg.congr fun P φ hh => ?_
    obtain ⟨i1, i2⟩ := jc2 J hN hj (hPr P φ hh)
    rw [(hsd P φ hh).1 hβ hs, residue_embedding_mul ((in_chr _ _ _ _).pow _) i1, residue_embedding_pow (in_chr _ _ _ _),
      chr_m1 hN (hPr P φ hh) hγ, i2]
    ring

lemma cyc_mono {a b : ℕ} (h : a ∣ b) : AutomorphyLiftingStatement.cyc a ≤ AutomorphyLiftingStatement.cyc b :=
  IntermediateField.adjoin_le_iff.2 fun z hz => IntermediateField.subset_adjoin ℚ _ (by
    obtain ⟨c, rfl⟩ := h
    show z ^ (a * c) = 1
    have hz' : z ^ a = 1 := hz
    rw [pow_mul, hz', one_pow])

variable {ψ : G → (kl p)ˣ} {w : ℕ} {a b : Fld}
lemma Gd.anti (h : a ≤ b) (g : Gd a ψ) : Gd b ψ :=
  ⟨fun x hx y hy => g.1 x (gal_anti' h hx) y (gal_anti' h hy), by
    obtain ⟨A, fA, hA⟩ := g.2
    exact ⟨A, fA, fun x hx => hA x (gal_anti' h hx)⟩⟩
lemma HasCyclotomicWeight.anti (h : a ≤ b) (g : HasCyclotomicWeight a ψ w) : HasCyclotomicWeight b ψ w := fun c hc x hx => g c hc x (gal_anti' h hx)

lemma neg_one_pow_mul_unit_mul_eq_one_or_neg_one (a b : ℕ) (ε : ℤˣ) : ((-1 : Qb) ^ a * ((ε : ℤ) : Qb) * (-1) ^ b) = 1 ∨
    ((-1 : Qb) ^ a * ((ε : ℤ) : Qb) * (-1) ^ b) = -1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases neg_one_pow_eq_or Qb a with h | h <;>
    rcases neg_one_pow_eq_or Qb b with h' | h' <;> simp [h, h']

theorem isVirtualCharacterSum_quadratic_fermatTwistedCount (J : Jac p j) (hpar : IsDworkParameterAnyRank N n u) (hp : ¬ p ∣ 2 * N) (hPr : ∀ P φ, Pr P φ → IsDegreeOnePrimeWithFrobenius₂ N p P φ)
    (ε : ℤˣ) (c : ℤ) (w : ZMod (2 * N)) (hw : w = 1 ∨ w = -1)
    (hc : ∀ P φ, Pr P φ → c ≠ 0 → (c : Zb) ∉ P) :
    IsVirtualCharacterSum (AutomorphyLiftingStatement.cyc N) Pr (fun P φ => rs p (j ((-1) ^ (N - 2) * (((ε : ℤ) : Qb) *
      chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
        fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))))) {N - 1} 1 := by
  have hN := hpar.odd
  have hN3 := hpar.three
  have h2N : 0 < 2 * N := by omega
  by_cases hc0 : c = 0
  · subst hc0
    refine ((isVirtualCharacterSum_zero (W := {N - 1})).mono subset_rfl (Nat.zero_le 1)).congr fun P φ hh => ?_
    have hk := hPr P φ hh
    have hd := hk.dvd hN
    have hq := hk.qp.one_lt
    have hle := Nat.le_of_dvd (by
      have := hk.qp.one_lt
      by_contra hcon
      have : GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P = 2 := by omega
      exact hk.two_notMem (by have := hk.q_mem; rw [‹GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P = 2›] at this; simpa using this)) hd
    have e : chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) (((0 : ℤ) : ℤ) : Zb ⧸ P) = 0 := by
      rw [Int.cast_zero]
      exact chr_zero hk.max (by omega) (Dvd.dvd.trans (Dvd.intro N rfl) hd) two_pos
    rw [e]
    simpa using (residue_embedding_zero (j := j))
  · have h2 : (0 : ℕ) < 2 := two_pos
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq ((c : ℤ) : Qb) h2
    have hle : AutomorphyLiftingStatement.cyc 2 ≤ AutomorphyLiftingStatement.cyc N := by
      rw [← cyc_two hN]; exact cyc_mono (Dvd.intro N rfl)
    have gk : Gd (AutomorphyLiftingStatement.cyc N) (kummerCharacter₄ j γ) := Gd.anti hle (smoothCharacter_kummerCharacter hc0 h2 hγ)
    have wk : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) (kummerCharacter₄ j γ) 0 := HasCyclotomicWeight.anti hle (weight_kummerCharacter_zero₂ hc0 h2 hγ)
    have : NeZero N := ⟨hN.pos.ne'⟩
    have hj : IsAdmissibleJacobiExponent₂ p (2 * N) (N + 1) (vx N n u w) := ⟨h2N, hp, by omega, twistedExponentVector_ne_zero hpar hw, sum_twistedExponentVector_eq_zero hpar w⟩
    have hx := neg_one_pow_mul_unit_mul_eq_one_or_neg_one (N - 2) (N + 1) ε
    let y : Ideal Zb → G → Qb := fun P _ => chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
      ((-1) ^ (N + 1) * fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))
    refine (IsVirtualCharacterSum.scale (j := j) (y := y) _ hx (isVirtualCharacterSum_of_character (v := fun _ φ => ((kummerCharacter₄ j γ φ : (kl p)ˣ) : kl p) *
        ((thU J (2 * N) (N + 1) (vx N n u w) φ : (kl p)ˣ) : kl p)) (w := 0 + (N + 1 - 2))
      (gk.mul (gd2 hN (smoothCharacter_jacobi J hj))) (wk.mul (wt2 hN (wt_th J hj)))
      (by show 0 + (N + 1 - 2) = N - 1; omega) (fun _ _ _ => by simp)) ?_ ?_).congr ?_
    · intro P φ hh
      exact (in_chr _ _ _ _).mul ((in_one.neg.pow _).mul (jc2 J hN hj (hPr P φ hh)).1)
    · intro P φ hh
      have hk := hPr P φ hh
      have hd2 : 2 ∣ GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P - 1 := Dvd.dvd.trans (Dvd.intro N rfl) (hk.dvd hN)
      have h2P : ((2 : ℕ) : Zb) ∉ P := by simpa using hk.two_notMem
      beta_reduce
      simp only [y]
      rw [residue_embedding_mul (in_chr _ _ _ _) ((in_one.neg.pow _).mul (jc2 J hN hj hk).1), residue_sign_mul_fermatTwistedCount J hN hj hk,
        chr_val hk.max h2P h2 hd2 hk.qp.one_lt (fun x => hk.fr.2 x) (hc P φ hh hc0) hc0 hγ]
    · intro P φ hh
      have hs2 : ((-1 : Qb) ^ (N + 1)) * (-1) ^ (N + 1) = 1 := by rw [← mul_pow]; simp
      beta_reduce
      simp only [y]
      congr 2
      linear_combination (-((-1 : Qb) ^ (N - 2) * ((ε : ℤ) : Qb) * chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
        fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) * hs2

end DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks
open DworkFamily.M
open TwistedCountIntegralityAnyRank
attribute [local instance] Ideal.Quotient.field

namespace TwistedCountIntegralityAnyRank
variable {p : ℕ} [Fact p.Prime] {N n u : ℕ}

lemma fd_cyc (hN : 0 < N) : FiniteDimensional ℚ (AutomorphyLiftingStatement.cyc N) := by
  have hf : Set.Finite {z : Qb | z ^ N = 1} :=
    ((Polynomial.nthRoots N (1 : Qb)).toFinset.finite_toSet).subset fun x hx => by
      rw [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_nthRoots hN).2 hx
  have := hf.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem contra (art : ART) (hpar : IsDworkParameterAnyRank N n u) (hp : ¬ p ∣ 2 * N) (norms_le_uniformBound : 8 * n + 8 < p) {r : ℕ}
    (hr : r + (n + 1) = N) {ψ0 : G → (kl p)ˣ} (g0 : Gd (AutomorphyLiftingStatement.cyc N) ψ0) (w0 : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) ψ0 r)
    (Z1 Z2 : Multiset (G → (kl p)ˣ)) (hc : Multiset.card Z1 + Multiset.card Z2 ≤ n * (1 + 1) + 1)
    (hz : ∀ ψ ∈ Z1 + Z2, Gd (AutomorphyLiftingStatement.cyc N) ψ ∧ ∃ w ∈ ({N - 2, N - 1} : Set ℕ), HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) ψ w) (B : Finset ℕ)
    (hid : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime →
      IsFrob (AutomorphyLiftingStatement.cyc N) P φ → ev (ψ0 ::ₘ Z1) φ = ev Z2 φ) : False := by
  have hN0 : 0 < N := hpar.odd.pos
  have hfd := fd_cyc hN0
  have hrel := art p (AutomorphyLiftingStatement.cyc N) (ψ0 ::ₘ Z1) Z2 hfd (fun θ hθ => by
    rw [Multiset.cons_add, Multiset.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · exact g0
    · exact (hz θ hθ).1) (by
      rw [Multiset.card_cons]; omega) ⟨B, hid⟩
  obtain ⟨y, ys, hy, -, rfl⟩ := Multiset.rel_cons_left.1 hrel
  obtain ⟨-, w, hw, wy⟩ := hz y (Multiset.mem_add.2 (Or.inr (Multiset.mem_cons_self _ _)))
  obtain ⟨c, hc'⟩ : ∃ c : G, PolarisedDeformation.GreenbergWilesCohomology.Conj c := by
    obtain ⟨f⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj f
    exact ⟨c, f, hc⟩
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  obtain ⟨g, hg, hgen⟩ := exists_gen (p := p) hN0 hpN
  have e1 := w0 c hc' g hg
  have e2 := wy c hc' g hg
  rw [hy g hg, hy _ (conj_gal hg)] at e1
  rw [e2] at e1
  have hnn : 3 ≤ n := hpar.n3
  have hN3 := hpar.three
  have hwr : r < w ∧ w - r < p - 1 := by
    rcases hw with rfl | rfl <;> omega
  refine hgen (w - r) (by omega) hwr.2 ?_
  have e3 : omU p g ^ w = omU p g ^ r * omU p g ^ (w - r) := by
    rw [← pow_add]; congr 1; omega
  rw [e3] at e1
  exact mul_left_cancel (a := omU p g ^ r) (by rw [e1, mul_one])
end TwistedCountIntegralityAnyRank

theorem traceIdentityImpossibleAnyRank_of_sums (sb : CharSumIdentityAnyRank) (sc : DworkCharacterSumEvaluation) (sd : PowerResidueJacobiSumChar) (art : ART) : TraceIdentityImpossibleAnyRank := by
  intro N n u p _ j J θ e b B hpar hp norms_le_uniformBound hθ H
  have hN := hpar.odd
  have hN0 : 0 < N := hN.pos
  have hN3 := hpar.three
  have : NeZero N := ⟨hN0.ne'⟩
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  obtain ⟨r, a, hnz, hr, hr2, ha0, hasum⟩ := exists_nonzero_label_list hpar
  obtain ⟨ε1, w1, hw1, hY1⟩ := sb N n u r a hpar hnz
  obtain ⟨ε2, c, w2, hw2, hY2⟩ := sc N n u hpar
  let Pr : Ideal Zb → G → Prop := fun P φ => IsDegreeOnePrimeWithFrobenius₂ N p P φ ∧ Off B P ∧ (c ≠ 0 → (c : Zb) ∉ P)
  have hPr : ∀ P φ, Pr P φ → IsDegreeOnePrimeWithFrobenius₂ N p P φ := fun _ _ h => h.1
  have gθ : ∀ i, Gd (AutomorphyLiftingStatement.cyc N) (iv (θ i)) := fun i => Gd.iv ⟨(hθ i).1, (hθ i).2.1⟩
  have wθ : ∀ i, HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) (iv (θ i)) (N - 2) := fun i => weight_inv_of_dual fun c' hc' g hg => by
    apply Units.ext
    have := (hθ i).2.2.2 c' hc' g hg
    rw [Units.val_mul, Units.val_pow_eq_pow_val, modCyclotomicUnit_val, Units.val_one]
    exact this
  have hα : ∀ i, (((2 * (e i).val : ℕ)) : ZMod (2 * N)) ≠ 0 := fun i h0 => by
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 : N ∣ (e i).val := Nat.dvd_of_mul_dvd_mul_left two_pos h0
    have h2 : (e i).val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)
    exact (hθ i).2.2.1 ((ZMod.val_eq_zero _).1 h2)
  have hαN : ∀ i, (((2 * (e i).val : ℕ)) : ZMod (2 * N)) + (N : ZMod (2 * N)) ≠ 0 := fun i h0 => by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨x, hx⟩ := h0
    obtain ⟨y, hy⟩ := hN
    have : 2 * (e i).val + N = 2 * (N * x) := by rw [hx]; ring
    omega
  let W : Set ℕ := {N - 2, N - 1}
  have R1 := isVirtualCharacterSum_sum (W := (· + (N - 2)) '' ({0, 1} : Set ℕ)) (k := 1 + 1) (M := AutomorphyLiftingStatement.cyc N) (Pr := Pr) (fun i : Fin n =>
    ((isVirtualCharacterSum_residueJacobiSum sd J hN hp hPr _ (b i) (hα i)).add (isVirtualCharacterSum_residueJacobiSum sd J hN hp hPr _ (b i) (hαN i)).neg).mul_character (gθ i) (wθ i))
  have R2 := isVirtualCharacterSum_quadratic_fermatTwistedCount (n := n) (u := u) J hpar hp hPr ε2 c w2 hw2 fun P φ h => h.2.2
  have hW1 : (· + (N - 2)) '' ({0, 1} : Set ℕ) ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by show 1 + (N - 2) = N - 1; omega)
  have hW2 : ({N - 1} : Set ℕ) ⊆ W := fun x hx => Or.inr hx
  obtain ⟨X, Y, hc, hz, hv⟩ := (R1.mono hW1 le_rfl).add (R2.mono hW2 le_rfl)
  have hj : IsAdmissibleJacobiExponent₂ p N r (fun i => w1 * a i) := by
    refine ⟨hN0, hpN, hr2, fun i => ?_, by rw [← Finset.mul_sum, hasum, mul_zero]⟩
    rcases hw1 with rfl | rfl
    · simpa using ha0 i
    · simpa using ha0 i
  let ψ0 : G → (kl p)ˣ := fun g => omU p g * thU J N r (fun i => w1 * a i) g
  have g0 : Gd (AutomorphyLiftingStatement.cyc N) ψ0 := (smoothCharacter_modCyclotomic _).mul (smoothCharacter_jacobi J hj)
  have w0 : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) ψ0 r := by
    have h1 := (weight_modCyclotomic_two (p := p) (AutomorphyLiftingStatement.cyc N) (fun c' _ g _ => by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm])).mul (wt_th J hj)
    rwa [show 2 + (r - 2) = r by omega] at h1
  have hsx := neg_one_pow_mul_unit_mul_eq_one_or_neg_one (N - 2) r ε1
  have key : ∀ P φ, Pr P φ → rs p (j ((-1) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (-1) ^ r *
      ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))))) =
        ev X φ - ev Y φ := fun P φ hh => by
    have hk := hh.1
    have hs := hk.std hN
    have hI := ident (j := j) (u := u) hN hpN hs hk.qp hk.q_mem e b (fun i => ((θ i φ⁻¹ : (kl p)ˣ) : kl p))
      (H P φ hk.max hh.2.1 hk.qp hk.fr)
    have e2 : ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)), chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) s *
        cnt N n u P (s ^ (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P - 2)) 1 (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) =
        ((ε2 : ℤ) : Qb) * chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
          fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w2) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) := hY2 P _ hs
    rw [hY1 P _ hs, e2] at hI
    have h3 := hv P φ hh
    beta_reduce at h3
    have hs2 : ((-1 : Qb) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    have e3 : (-1) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (-1) ^ r *
        ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) =
        (-1) ^ (N - 2) * (((ε1 : ℤ) : Qb) * (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) *
          fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) := by
      linear_combination ((-1 : Qb) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) *
        fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) * hs2
    rw [e3, ← h3, sub_eq_iff_eq_add.1 hI]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_add_neg]; rfl
  have hval : ∀ P φ, Pr P φ →
      In j ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) ∧
      rs p (j ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)))) =
        ((ψ0 φ : (kl p)ˣ) : kl p) := fun P φ hh => by
    have hk := hh.1
    obtain ⟨i1, i2⟩ := jc J hj hk.max hk.pp hk.N_notMem hk.fr
    have i3 : In j ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) := (in_one.neg.pow r).mul i1
    refine ⟨(in_nat _).mul i3, ?_⟩
    have h3 : ((-1 : kl p) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    have h4 : ((omU p φ : (kl p)ˣ) : kl p) = (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : kl p) := by
      rw [modCyclotomicUnit_val, om, LocalLiftingRing.B.eps_frob hk.max hk.pp hk.fr, ← map_natCast j, residue_embedding_natCast]
    rw [residue_embedding_mul (in_nat _) i3, residue_embedding_natCast, residue_embedding_mul (in_one.neg.pow r) i1, residue_embedding_neg_one_pow, i2, ← mul_assoc ((-1) ^ r), h3, one_mul,
      ← h4]
    rfl
  let B' : Finset ℕ := B ∪ (2 * N).primeFactors ∪ p.primeFactors ∪ c.natAbs.primeFactors
  have hB : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B' P → (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime →
      IsFrob (AutomorphyLiftingStatement.cyc N) P φ → Pr P φ := fun P φ a1 a2 a3 a4 => by
    have hpr : P.IsPrime := a1.isPrime
    have hpp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
    refine ⟨⟨a1, notMem_of_off (by omega) hpr fun q hq => a2 q (by simp only [B', Finset.mem_union]; tauto),
      notMem_of_off hpp hpr fun q hq => a2 q (by simp only [B', Finset.mem_union]; tauto), a3, a4⟩,
      fun q hq => a2 q (by simp only [B', Finset.mem_union]; tauto), fun hc0 => ?_⟩
    have h5 : ((c.natAbs : ℕ) : Zb) ∉ P := notMem_of_off (Int.natAbs_ne_zero.2 hc0) hpr fun q hq =>
      a2 q (by simp only [B', Finset.mem_union]; tauto)
    rcases Int.natAbs_eq c with h6 | h6
    · rw [h6]; simpa using h5
    · rw [h6]
      intro h7
      refine h5 ((P.neg_mem_iff).1 ?_)
      simpa using h7
  have hcons : ∀ (Z : Multiset (G → (kl p)ˣ)) (φ : G), ev (ψ0 ::ₘ Z) φ = ((ψ0 φ : (kl p)ˣ) : kl p) + ev Z φ :=
    fun Z φ => by simp [TwistedCountIntegralityAnyRank.ev]
  rcases hsx with h1 | h1
  · refine contra art hpar hp norms_le_uniformBound hr g0 w0 Y X (by omega) (fun ψ hψ => hz ψ (by rwa [add_comm])) B'
      fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, one_mul, (hval P φ hh).2] at k
    rw [hcons, k]; ring
  · refine contra art hpar hp norms_le_uniformBound hr g0 w0 X Y hc hz B' fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, neg_one_mul, residue_embedding_neg (hval P φ hh).1, (hval P φ hh).2] at k
    rw [hcons]
    linear_combination (-1 : kl p) * k

end DworkFamily.DworkMonodromyAllRanks

end
end
