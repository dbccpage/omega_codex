import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
section
open scoped NumberField Classical ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeEigenvalueUniqueness

lemma nat_surj {F : Type} [Field F] {p : ℕ} (hp : p.Prime) [CharP F p] (h : ∀ x : F, x ^ p = x) (x : F) :
    ∃ a < p, x = (a : F) := by
  by_contra hx
  push Not at hx
  have hQ : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.one_lt
  have hdeg : (X ^ p - X : F[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq F hp.one_lt
  have hroot : ∀ y : F, y ∈ (X ^ p - X : F[X]).roots.toFinset := fun y => by
    rw [Multiset.mem_toFinset, mem_roots hQ]
    simp [IsRoot, h y]
  have hinj : Set.InjOn (fun a : ℕ => (a : F)) (Finset.range p) := fun a ha b hb e => by
    have := (CharP.natCast_eq_natCast F p).1 e
    exact Nat.ModEq.eq_of_lt_of_lt this (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)
  have hc : (insert x ((Finset.range p).image fun a : ℕ => (a : F))).card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj, Finset.card_range]
    intro hm
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hm
    exact hx a (Finset.mem_range.1 ha) e.symm
  have h1 := Finset.card_le_card (fun y _ => hroot y :
    insert x ((Finset.range p).image fun a : ℕ => (a : F)) ⊆ (X ^ p - X : F[X]).roots.toFinset)
  have h2 := Multiset.toFinset_card_le (X ^ p - X : F[X]).roots
  have h3 := card_roots' (X ^ p - X : F[X])
  omega

lemma card_of_surj {F : Type} [Field F] {p : ℕ} [CharP F p] (hp : p.Prime)
    (h : ∀ x : F, ∃ a < p, x = (a : F)) : Nat.card F = p := by
  let f : Fin p → F := fun a => ((a : ℕ) : F)
  have hb : Function.Bijective f := ⟨fun a b e => Fin.ext (Nat.ModEq.eq_of_lt_of_lt
    ((CharP.natCast_eq_natCast F p).1 e) a.2 b.2), fun x => by
      obtain ⟨a, ha, e⟩ := h x
      exact ⟨⟨a, ha⟩, e.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hb)]
  simp

lemma frob_one {k : Fld} [NumberField k] {P : Ideal Zb} (hP : P.IsMaximal) {p : ℕ} (hp : p.Prime)
    (hpP : (p : Zb) ∈ P) {φ : G} (hF : IsFrob ⊥ P φ) (hk : φ ∈ Gal k) :
    IsFrob k P φ ∧ ∀ x : 𝓞 k, ∃ a : ℕ, x - a ∈ P.under (𝓞 k) := by
  haveI := hP
  have hfix : ∀ x : 𝓞 k, x - x ^ p ∈ P.under (𝓞 k) := fun x => by
    have h2 := hF.2 (algebraMap (𝓞 k) Zb x)
    rw [card_bot hp hP hpP] at h2
    have e : φ • algebraMap (𝓞 k) Zb x = algebraMap (𝓞 k) Zb x :=
      RingOfIntegers.ext (mem_Gal.1 hk _ (x : k).2)
    rw [e] at h2
    rw [Ideal.under, Ideal.mem_comap, map_sub, map_pow]
    exact h2
  let v : Pl k := ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩
  have hm : (P.under (𝓞 k)).IsMaximal := v.isMaximal
  letI : Field (𝓞 k ⧸ P.under (𝓞 k)) := Ideal.Quotient.field _
  haveI : CharP (𝓞 k ⧸ P.under (𝓞 k)) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (P.under (𝓞 k))), Ideal.Quotient.eq_zero_iff_mem]
    exact (nat_mem_under k P p).2 hpP)
  have hroot : ∀ x : 𝓞 k ⧸ P.under (𝓞 k), x ^ p = x := fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow]
    exact (Ideal.Quotient.eq.2 (hfix y)).symm
  have hs := nat_surj hp hroot
  have hc := card_of_surj hp hs
  refine ⟨⟨hk, fun x => ?_⟩, fun x => ?_⟩
  · rw [hc]
    have := hF.2 x
    rwa [card_bot hp hP hpP] at this
  · obtain ⟨a, -, e⟩ := hs (Ideal.Quotient.mk _ x)
    refine ⟨a, Ideal.Quotient.eq.1 ?_⟩
    rw [e, map_natCast]

lemma conj_sq {z : ℂ} {d : ℕ} (hd : 0 < d) (h : z ^ 2 = -(d : ℂ)) : conj z = -z := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.natCast_re,
    Complex.natCast_im, neg_zero] at hre him
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : z.re = 0 := by
    rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith) with h0 | h0
    · exact h0
    · rw [h0] at hre
      nlinarith [mul_self_nonneg z.re]
  apply Complex.ext <;> simp [ha]

lemma conj_delta {k : Fld} [NumberField k] [IsCMField k] {d : ℕ} (hd : 0 < d) (x : 𝓞 k)
    (h : x ^ 2 = -(d : 𝓞 k)) : IsCMField.ringOfIntegersComplexConj k x = -x := by
  obtain ⟨φ⟩ : Nonempty (k →+* ℂ) := inferInstance
  apply RingOfIntegers.ext
  rw [IsCMField.coe_ringOfIntegersComplexConj]
  apply φ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  have hz : φ (x : k) ^ 2 = -(d : ℂ) := by
    have := congrArg (fun y : 𝓞 k => φ (y : k)) h
    simpa using this
  rw [conj_sq hd hz]
  simp
end HeckeEigenvalueUniqueness
namespace Cg
open HeckeEigenvalueUniqueness in
theorem densF_holds : SplitFrobeniusDensity₃ := by
  intro k E₀ _ _ hb R Bp hBp g hg
  have hC : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨d, δ, hd8, hδ, hδ2⟩ := hb.two
  have hd0 : 0 < d := by omega
  have hδk : δ ∈ k := hb.le hδ
  have hint : IsIntegral ℤ (⟨δ, hδk⟩ : k) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have : (⟨δ, hδk⟩ : k) ^ 2 = algebraMap ℤ k (-(d : ℤ)) := by
      apply Subtype.ext
      simpa using hδ2
    rw [this]
    exact isIntegral_algebraMap
  let δ₀ : 𝓞 k := IsIntegralClosure.mk' (𝓞 k) (⟨δ, hδk⟩ : k) hint
  have hδ₀ : ((δ₀ : k) : Qb) = δ := by
    have : (δ₀ : k) = ⟨δ, hδk⟩ := IsIntegralClosure.algebraMap_mk' (𝓞 k) _ hint
    rw [this]
  have hsq : δ₀ ^ 2 = -(d : 𝓞 k) := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    simpa [hδ₀] using hδ2
  have hcj := conj_delta hd0 δ₀ hsq
  choose pr hpr1 hpr2 using UnitarySimilitudeShimura.E.ex_prime (k := k)
  rw [mem_closure_iff_nhds]
  intro t ht
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  have := c.tendsto (by rwa [one_mul])
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  have fd : FiniteDimensional ℚ k := inferInstance
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fd hN)
  let Bf : Finset ℕ := Bp ∪ R.image pr ∪ (4 * d).primeFactors
  have hBf : ∀ q ∈ Bf, q.Prime := fun q hq => by
    simp only [Bf, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with (hq | ⟨r, -, rfl⟩) | hq
    · exact hBp q hq
    · exact hpr1 r
    · exact Nat.prime_of_mem_primeFactors hq
  obtain ⟨P, p1, p2, -, φ, p3, p4⟩ := hC ⊥ M c1 (c3.over bot_le) g⁻¹ (mem_Gal.2 fun x hx => by
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 hx
    simp) Bf hBf
  have := p1
  have hφk : φ ∈ Gal k := by
    have h1 : φ⁻¹ * g⁻¹ ∈ Gal k := Gal_anti (le_sup_left.trans c2) p4
    have h2 : φ⁻¹ ∈ Gal k := by simpa using mul_mem h1 hg
    simpa using inv_mem h2
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨fk, hres⟩ := frob_one p1 hp hpP p3 hφk
  let w : Pl k := ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩
  have hnot : (4 * d : ℕ) ≠ 0 := by omega
  have hcop : Nat.Coprime p (4 * d) := (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdvd =>
    p2 p (by simp only [Bf, Finset.mem_union]; exact Or.inr (Nat.mem_primeFactors.2 ⟨hp, hdvd, hnot⟩)) hpP
  refine ⟨φ⁻¹, ⟨?_, w, ⟨P, p1, rfl⟩, φ, ?_, ?_, ?_, fk, rfl⟩⟩
  · have := hs (Gal_anti (le_sup_right.trans c2) p4)
    simpa using this
  · intro hw
    exact p2 (pr w) (by
      simp only [Bf, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image_of_mem pr hw))) ((nat_mem_under k P _).1 (hpr2 w))
  · obtain ⟨a, ha⟩ := hres δ₀
    refine ⟨δ₀ - a, ha, ?_, fun hx => ?_⟩
    · have e : (((δ₀ - (a : 𝓞 k) : 𝓞 k) : k) : Qb) = δ - a := by
        simp [hδ₀]
      rw [e]
      exact sub_mem hδ (natCast_mem _ a)
    · rw [UnitarySimilitudeShimura.E.mem_cPl, map_sub, hcj, map_natCast] at hx
      have h2 : 2 * δ₀ ∈ w.asIdeal := by
        have := sub_mem ha hx
        have e : δ₀ - (a : 𝓞 k) - (-δ₀ - (a : 𝓞 k)) = 2 * δ₀ := by ring
        rwa [e] at this
      have h3 : ((4 * d : ℕ) : 𝓞 k) ∈ w.asIdeal := by
        have := neg_mem (Ideal.mul_mem_left w.asIdeal (2 * δ₀) h2)
        have e : -(2 * δ₀ * (2 * δ₀)) = ((4 * d : ℕ) : 𝓞 k) := by
          push_cast
          linear_combination (-4 : 𝓞 k) * hsq
        rwa [e] at this
      have h4 : ((4 * d : ℕ) : Zb) ∈ P := (nat_mem_under k P _).1 h3
      obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.2 hcop).map (Int.castRingHom Zb)
      refine p1.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      simp only [eq_intCast, Int.cast_natCast] at huv
      rw [← huv]
      exact add_mem (Ideal.mul_mem_left _ _ hpP) (Ideal.mul_mem_left _ _ h4)
  · intro q hq
    exact p2 q (by
      simp only [Bf, Finset.mem_union]
      exact Or.inl (Or.inl hq))
end Cg
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Classical ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial UnitarySimilitudeShimura UnitarySimilitudeShimura.HeckeEigenvalueUniqueness
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation

theorem qw_eq_prime_of_residue_natCast {k : Fld} [NumberField k] {w : Pl k} {p : ℕ} (hp : p.Prime) (hm : (p : 𝓞 k) ∈ w.asIdeal)
    (hres : ∀ x : 𝓞 k, ∃ a : ℕ, x - a ∈ w.asIdeal) : qw w = p := by
  have := w.isMaximal
  letI : Field (𝓞 k ⧸ w.asIdeal) := Ideal.Quotient.field _
  haveI : CharP (𝓞 k ⧸ w.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact hm)
  refine card_of_surj hp fun x => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, ha⟩ := hres y
  refine ⟨a % p, Nat.mod_lt _ hp.pos, ?_⟩
  rw [← CharP.cast_eq_mod, Ideal.Quotient.eq.2 ha, map_natCast]

theorem densF1 (k E₀ : Fld) [NumberField k] [IsCMField k] (hb : UnitarySimilitudeShimura.Base k E₀) (R : Finset (Pl k)) (Bp : Finset ℕ)
    (hBp : ∀ p ∈ Bp, p.Prime) (g : G) (hg : g ∈ Gal k) :
    g ∈ closure {x : G | ∃ (w : Pl k) (v : Over k w) (φ : G), w ∉ R ∧ SplitE E₀ w ∧ (∀ p ∈ Bp, (p : Zb) ∉ v.P) ∧
      IsFrob k v.P φ ∧ x = φ⁻¹ ∧ (qw w).Prime ∧ ((qw w : ℕ) : Zb) ∈ v.P} := by
  have hC : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨d, δ, hd8, hδ, hδ2⟩ := hb.two
  have hd0 : 0 < d := by omega
  have hδk : δ ∈ k := hb.le hδ
  have hint : IsIntegral ℤ (⟨δ, hδk⟩ : k) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have : (⟨δ, hδk⟩ : k) ^ 2 = algebraMap ℤ k (-(d : ℤ)) := by
      apply Subtype.ext
      simpa using hδ2
    rw [this]
    exact isIntegral_algebraMap
  let δ₀ : 𝓞 k := IsIntegralClosure.mk' (𝓞 k) (⟨δ, hδk⟩ : k) hint
  have hδ₀ : ((δ₀ : k) : Qb) = δ := by
    have : (δ₀ : k) = ⟨δ, hδk⟩ := IsIntegralClosure.algebraMap_mk' (𝓞 k) _ hint
    rw [this]
  have hsq : δ₀ ^ 2 = -(d : 𝓞 k) := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    simpa [hδ₀] using hδ2
  have hcj := conj_delta hd0 δ₀ hsq
  choose pr hpr1 hpr2 using UnitarySimilitudeShimura.E.ex_prime (k := k)
  rw [mem_closure_iff_nhds]
  intro t ht
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  have := c.tendsto (by rwa [one_mul])
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  have fd : FiniteDimensional ℚ k := inferInstance
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fd hN)
  let Bf : Finset ℕ := Bp ∪ R.image pr ∪ (4 * d).primeFactors
  have hBf : ∀ q ∈ Bf, q.Prime := fun q hq => by
    simp only [Bf, Finset.mem_union, Finset.mem_image] at hq
    rcases hq with (hq | ⟨r, -, rfl⟩) | hq
    · exact hBp q hq
    · exact hpr1 r
    · exact Nat.prime_of_mem_primeFactors hq
  obtain ⟨P, p1, p2, -, φ, p3, p4⟩ := hC ⊥ M c1 (c3.over bot_le) g⁻¹ (mem_Gal.2 fun x hx => by
    obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 hx
    simp) Bf hBf
  have := p1
  have hφk : φ ∈ Gal k := by
    have h1 : φ⁻¹ * g⁻¹ ∈ Gal k := Gal_anti (le_sup_left.trans c2) p4
    have h2 : φ⁻¹ ∈ Gal k := by simpa using mul_mem h1 hg
    simpa using inv_mem h2
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨fk, hres⟩ := frob_one p1 hp hpP p3 hφk
  let w : Pl k := ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩
  have hnot : (4 * d : ℕ) ≠ 0 := by omega
  have hcop : Nat.Coprime p (4 * d) := (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdvd =>
    p2 p (by simp only [Bf, Finset.mem_union]; exact Or.inr (Nat.mem_primeFactors.2 ⟨hp, hdvd, hnot⟩)) hpP
  refine ⟨φ⁻¹, ⟨?_, w, ⟨P, p1, rfl⟩, φ, ?_, ?_, ?_, fk, rfl, ?_⟩⟩
  · have := hs (Gal_anti (le_sup_right.trans c2) p4)
    simpa using this
  · intro hw
    exact p2 (pr w) (by
      simp only [Bf, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image_of_mem pr hw))) ((nat_mem_under k P _).1 (hpr2 w))
  · obtain ⟨a, ha⟩ := hres δ₀
    refine ⟨δ₀ - a, ha, ?_, fun hx => ?_⟩
    · have e : (((δ₀ - (a : 𝓞 k) : 𝓞 k) : k) : Qb) = δ - a := by
        simp [hδ₀]
      rw [e]
      exact sub_mem hδ (natCast_mem _ a)
    · rw [UnitarySimilitudeShimura.E.mem_cPl, map_sub, hcj, map_natCast] at hx
      have h2 : 2 * δ₀ ∈ w.asIdeal := by
        have := sub_mem ha hx
        have e : δ₀ - (a : 𝓞 k) - (-δ₀ - (a : 𝓞 k)) = 2 * δ₀ := by ring
        rwa [e] at this
      have h3 : ((4 * d : ℕ) : 𝓞 k) ∈ w.asIdeal := by
        have := neg_mem (Ideal.mul_mem_left w.asIdeal (2 * δ₀) h2)
        have e : -(2 * δ₀ * (2 * δ₀)) = ((4 * d : ℕ) : 𝓞 k) := by
          push_cast
          linear_combination (-4 : 𝓞 k) * hsq
        rwa [e] at this
      have h4 : ((4 * d : ℕ) : Zb) ∈ P := (nat_mem_under k P _).1 h3
      obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.2 hcop).map (Int.castRingHom Zb)
      refine p1.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      simp only [eq_intCast, Int.cast_natCast] at huv
      rw [← huv]
      exact add_mem (Ideal.mul_mem_left _ _ hpP) (Ideal.mul_mem_left _ _ h4)
  · intro q hq
    exact p2 q (by
      simp only [Bf, Finset.mem_union]
      exact Or.inl (Or.inl hq))
  · have := qw_eq_prime_of_residue_natCast (w := w) hp ((nat_mem_under k P _).2 hpP) hres
    show (qw w).Prime ∧ ((qw w : ℕ) : Zb) ∈ P
    rw [this]
    exact ⟨hp, hpP⟩

variable {K : Type} [Field K] {n : ℕ}

def mT (A : Matrix (Fin n) (Fin n) K) : K := 2 * A.trace / n
def halfSquareDifference (A : Matrix (Fin n) (Fin n) K) : K := (mT A ^ 2 - mT (A * A)) / 2
def mQ (A : Matrix (Fin n) (Fin n) K) : Prop :=
  A.charpoly ^ 2 = (X ^ 2 - C (mT A) * X + C (halfSquareDifference A)) ^ n

theorem mT_mD_mQ_of_charpoly_sq [IsAlgClosed K] [CharZero K] (hn : 0 < n) (A : Matrix (Fin n) (Fin n) K) (a b : K)
    (h : A.charpoly ^ 2 = ((X - C a) * (X - C b)) ^ n) : mT A = a + b ∧ halfSquareDifference A = a * b ∧ mQ A := by
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hcp : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A.charpoly.roots :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _)
  have hS : 2 • A.charpoly.roots = n • ({a} + {b} : Multiset K) := by
    have := congrArg Polynomial.roots h
    rwa [Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_mul
      (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)), roots_X_sub_C, roots_X_sub_C] at this
  have t1 : A.trace = A.charpoly.roots.sum := Matrix.trace_eq_sum_roots_charpoly A
  have t2 : (A * A).trace = (A.charpoly.roots.map (· ^ 2)).sum := by
    rw [Matrix.trace_eq_sum_roots_charpoly, ← pow_two, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ hcp 2, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol,
      Polynomial.roots_multiset_prod_X_sub_C]
  have s1 : 2 * A.trace = n * (a + b) := by
    have := congrArg Multiset.sum hS
    rw [mul_add]
    simpa [Multiset.sum_nsmul, ← t1] using this
  have s2 : 2 * (A * A).trace = n * (a ^ 2 + b ^ 2) := by
    have := congrArg (fun s => (s.map (· ^ 2)).sum) hS
    rw [mul_add]
    simpa [Multiset.map_nsmul, Multiset.sum_nsmul, ← t2] using this
  have e1 : mT A = a + b := by rw [mT, s1]; field_simp
  have e2 : mT (A * A) = a ^ 2 + b ^ 2 := by rw [mT, s2]; field_simp
  have e3 : halfSquareDifference A = a * b := by rw [halfSquareDifference, e1, e2]; ring
  refine ⟨e1, e3, ?_⟩
  rw [mQ, h, e1, e3]
  congr 1
  simp only [C_add, C_mul]
  ring

variable [TopologicalSpace K] [IsTopologicalRing K]

theorem continuous_mT₂ : Continuous (mT : Matrix (Fin n) (Fin n) K → K) := by
  have : (mT : Matrix (Fin n) (Fin n) K → K) = fun A => (2 / n : K) * A.trace := by
    ext A; rw [mT]; ring
  rw [this]
  exact continuous_const.mul continuous_id.matrix_trace

theorem continuous_mD [CharZero K] : Continuous (halfSquareDifference : Matrix (Fin n) (Fin n) K → K) := by
  have : (halfSquareDifference : Matrix (Fin n) (Fin n) K → K) = fun A => (1 / 2 : K) * (mT A ^ 2 - mT (A * A)) := by
    ext A; rw [halfSquareDifference]; ring
  rw [this]
  exact continuous_const.mul ((continuous_mT₂.pow 2).sub (continuous_mT₂.comp (continuous_id.mul continuous_id)))

theorem isClosed_setOf_mQ [CharZero K] [T2Space K] : IsClosed {A : Matrix (Fin n) (Fin n) K | mQ A} := by
  have : {A : Matrix (Fin n) (Fin n) K | mQ A} = ⋂ x : K, {A | (Matrix.scalar (Fin n) x - A).det ^ 2 =
      (x ^ 2 - mT A * x + halfSquareDifference A) ^ n} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, mQ]
    refine ⟨fun h x => ?_, fun h => Polynomial.funext fun x => ?_⟩
    · have := congrArg (eval x) h
      simpa [Matrix.eval_charpoly] using this
    · simpa [Matrix.eval_charpoly] using h x
  rw [this]
  refine isClosed_iInter fun x => isClosed_eq ?_ ?_
  · exact ((continuous_const.sub continuous_id).matrix_det).pow 2
  · exact (((continuous_const.sub (continuous_mT₂.mul continuous_const)).add continuous_mD)).pow n

end HilbertGaloisRepresentation
end
end
