import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.KernelAtLevel

noncomputable section

namespace PadicSections
namespace G

theorem arith_a (A B l v : ℕ) (hA : l ^ v ∣ A) (hAB : A ∣ B) (hA0 : 0 < A) (hl : 0 < l) :
    B / A * (A / l ^ v) = B / l ^ v := by
  obtain ⟨k, rfl⟩ := hAB
  obtain ⟨t, rfl⟩ := hA
  have hlv : 0 < l ^ v := pow_pos hl v
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at hA0
    · exact h
  rw [Nat.mul_div_cancel_left _ hA0, Nat.mul_div_cancel_left _ hlv, mul_assoc,
    Nat.mul_div_cancel_left _ hlv, mul_comm]

theorem arith_b (A l c v : ℕ) (hcv : c ≤ v) (hv : l ^ v ∣ A) (hl : 0 < l) :
    A / l ^ v ∣ A / l ^ c := by
  obtain ⟨t, rfl⟩ := hv
  have e : l ^ v = l ^ c * l ^ (v - c) := by rw [← pow_add, Nat.add_sub_cancel' hcv]
  rw [Nat.mul_div_cancel_left _ (pow_pos hl v), e, mul_assoc,
    Nat.mul_div_cancel_left _ (pow_pos hl c)]
  exact Dvd.intro_left _ rfl

theorem pow_pow_totient_prime_pow_eq_self (p l b : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (hb : 1 ≤ b)
    {M : Type} [Monoid M] (x : M) (hx : x ^ (l ^ b) = 1) :
    1 ≤ Nat.totient (l ^ b) ∧ x ^ (p ^ Nat.totient (l ^ b)) = x := by
  have hcop : Nat.Coprime p (l ^ b) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hl).2 hpl)
  have hlb : 1 < l ^ b := Nat.one_lt_pow (by omega) hl.one_lt
  refine ⟨Nat.totient_pos.2 (by omega), ?_⟩
  have h1 := Nat.ModEq.pow_totient hcop
  have hmod : p ^ Nat.totient (l ^ b) % l ^ b = 1 := by
    rw [h1]; exact Nat.mod_eq_of_lt hlb
  rw [← Nat.div_add_mod (p ^ Nat.totient (l ^ b)) (l ^ b), hmod, pow_add, pow_mul, hx, one_pow,
    one_mul, pow_one]

theorem finite_rootsField_of_one_le {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K) (hp : p.Prime) (hl : l.Prime)
    (hpl : p ≠ l) [CharP D.Om p] (b : ℕ) (hb : 1 ≤ b) : Finite (HE.rootsField D.Om l b) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar D.Om p := ExpChar.prime hp
  set n := Nat.totient (l ^ b)
  let T : Subfield D.Om := RingHom.eqLocusField (iterateFrobenius D.Om p n) (RingHom.id D.Om)
  have hle : HE.rootsField D.Om l b ≤ T := by
    unfold HE.rootsField
    rw [Subfield.closure_le]
    intro x hx
    show iterateFrobenius D.Om p n x = x
    rw [iterateFrobenius_def]
    exact (pow_pow_totient_prime_pow_eq_self p l b hp hl hpl hb x hx).2
  have hq : 1 < p ^ n := Nat.one_lt_pow (Nat.pos_iff_ne_zero.1 (pow_pow_totient_prime_pow_eq_self p l b hp hl hpl hb (1 : D.Om) (one_pow _)).1) hp.one_lt
  have hne : (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial D.Om) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero D.Om hq
  have hfin : (T : Set D.Om).Finite := by
    refine (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial D.Om).roots.toFinset.finite_toSet.subset ?_
    intro x hx
    have hx' : iterateFrobenius D.Om p n x = x := hx
    rw [iterateFrobenius_def] at hx'
    simp [Polynomial.mem_roots hne, hx']
  exact (hfin.subset hle).to_subtype

theorem prime_pow_dvd_Qb_sub_one {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K) (hp : p.Prime) (hl : l.Prime)
    (hpl : p ≠ l) [CharP D.Om p] (hOm : HE.OmAx l D) (b : ℕ) (hb : 1 ≤ b) :
    0 < HE.Qb l D b - 1 ∧ l ^ b ∣ HE.Qb l D b - 1 := by
  have := finite_rootsField_of_one_le p l D hp hl hpl b hb
  obtain ⟨z, hz⟩ := hOm.1 b
  have hzF : z ∈ HE.rootsField D.Om l b := Subfield.subset_closure hz.pow_eq_one
  have hz0 : z ≠ 0 := hz.ne_zero (pow_ne_zero _ hl.ne_zero)
  set F := HE.rootsField D.Om l b
  let u : Fˣ := Units.mk0 ⟨z, hzF⟩ (fun h => hz0 (congrArg Subtype.val h))
  let f : Fˣ →* D.Om := F.subtype.toMonoidHom.comp (Units.coeHom F)
  have hf : Function.Injective f := fun a c h => Units.ext (Subtype.ext h)
  have hu : IsPrimitiveRoot u (l ^ b) := IsPrimitiveRoot.of_map_of_injective (f := f) hz hf
  have hcard : HE.Qb l D b - 1 = Nat.card Fˣ := by
    unfold HE.Qb; rw [Nat.card_units]
  rw [hcard]
  refine ⟨Nat.card_pos, ?_⟩
  rw [hu.eq_orderOf]
  exact orderOf_dvd_natCard u

theorem card_sub_one_dvd_card_sub_one_of_le {F : Type} [Field F] (A B : Subfield F) (hle : A ≤ B) [Finite B] :
    Nat.card A - 1 ∣ Nat.card B - 1 := by
  have hinj : Function.Injective (Subfield.inclusion hle) := by
    intro a c h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    exact h'
  rw [← Nat.card_units, ← Nat.card_units]
  exact Subgroup.card_dvd_of_injective (Units.map (Subfield.inclusion hle).toMonoidHom)
    (Units.map_injective hinj)

theorem rootsField_mono₃ {K : Type} [Field K] (l : ℕ) (D : HE.Datum K) (b b' : ℕ) (hbb : b ≤ b') :
    HE.rootsField D.Om l b ≤ HE.rootsField D.Om l b' := by
  unfold HE.rootsField
  apply Subfield.closure_mono
  intro x hx
  show x ^ (l ^ b') = 1
  have hx' : x ^ (l ^ b) = 1 := hx
  rw [show l ^ b' = l ^ b * l ^ (b' - b) by rw [← pow_add, Nat.add_sub_cancel' hbb], pow_mul,
    hx', one_pow]

theorem Qb_sub_one_dvd_of_le {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K) (hp : p.Prime) (hl : l.Prime)
    (hpl : p ≠ l) [CharP D.Om p] (b b' : ℕ) (hb : 1 ≤ b) (hbb : b ≤ b') :
    HE.Qb l D b - 1 ∣ HE.Qb l D b' - 1 := by
  have := finite_rootsField_of_one_le p l D hp hl hpl b' (by omega)
  exact card_sub_one_dvd_card_sub_one_of_le _ _ (rootsField_mono₃ l D b b' hbb)

theorem mem_levelGroup_of_mem_barPart {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K) (hp : p.Prime) (hl : l.Prime)
    (hpl : p ≠ l) (m b : ℕ) (hb : 1 ≤ b) (g : HE.GK K)
    (hg : g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup) : g ∈ HE.GLa l D m b := by
  unfold HE.GLa
  rw [IntermediateField.fixingSubgroup_sup]
  refine ⟨hg.1, ?_⟩
  have hz : Subgroup.zpowers g ≤ (HE.adjRoots (K := K) l b).fixingSubgroup := by
    rw [← IntermediateField.le_iff_le]
    unfold HE.adjRoots
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro h hh
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
    have hgx : g x = x := by
      obtain ⟨hn, hxn⟩ := pow_pow_totient_prime_pow_eq_self p l b hp hl hpl hb x hx
      exact hg.2 x ⟨_, hn, hxn⟩
    have hfix : ∀ k : ℤ, (g ^ k) x = x := by
      intro k
      have : g⁻¹ x = x := by
        conv_lhs => rw [← hgx]
        exact AlgEquiv.symm_apply_apply g x
      induction k using Int.induction_on with
      | zero => rfl
      | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, hgx, ih]
      | pred k ih => rw [zpow_sub_one, AlgEquiv.mul_apply, this, ih]
    exact hfix k
  exact hz (Subgroup.mem_zpowers g)

end G
end PadicSections
