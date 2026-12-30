import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.ForMathlib.Compatibility.MemLp
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

structure Ok (hy : Hy) (m m' k : ℕ) (K : Fld) [NumberField K] (D : Set (Ideal Zb)) (c : Cx) : Prop where
  pm : PrimeRankParameters m m' k
  fd : Fd K
  dg : IsDivisionPlaceSet 1 m K D
  kD : ∀ P ∈ D, (k : Zb) ∉ P
  twr : FieldTower₃ K c.E
  fdE : Fd c.E
  fN : FiniteDimensional ℚ c.N
  gN : GalOver ⊥ c.N
  EN : c.E ≤ c.N
  cN : AutomorphyLiftingStatement.cyc (4 * m ^ 2 * m') ≤ c.N
  hK : ∀ Ω : Fld, FiniteDimensional ℚ Ω → K ≤ Ω → K.relfinrank Ω ≤ (max m m').factorial →
    (∀ P' : Ideal Zb, P'.IsMaximal → Off (PrimesUpTo₂ c.Z) P' → Ine P' ⊓ Gal K ≤ Gal Ω) → Ω ≤ c.N
  hE : ∀ Ω : Fld, FiniteDimensional ℚ Ω → c.E ≤ Ω → c.E.relfinrank Ω ≤ m'.factorial →
    (∀ P' : Ideal Zb, P'.IsMaximal → Off (PrimesUpTo₂ c.Z) P' → Ine P' ⊓ Gal c.E ≤ Gal Ω) → Ω ≤ c.N
  zD : ∀ P ∈ D, ∃ p, p.Prime ∧ p ≤ c.Z ∧ (p : Zb) ∈ P
  qD : ∀ P ∈ D, GaloisComparison.qq K P ≤ c.Z
  ram : ∀ p, p.Prime → ¬ UnramIn p c.E → p ≤ c.Z
  big : m'.factorial * (hh m m' k + 1) + 1 + PrimeOrderBound m + PrimeOrderBound m' + 4 * m ^ 2 * m' + k + KwC hy m m 1 0 +
    KwC hy m' m k 2 + MvC hy pm + AuxiliaryPlaceConstant hy m m' (hh m m' k) + CongruenceChainConstant hy c.E pm.pm pm.m2 fdE ≤ c.Z
  P0D : c.P0 ∈ D
  sp : c.s.Prime ∧ PrimeOrderBound m < c.s ∧ c.s ≤ c.Z
  sp' : c.s'.Prime ∧ PrimeOrderBound m' < c.s' ∧ c.s' ≤ c.Z

structure ThreeTypedFormsState (c : Cx) (k : ℕ) {m m' : ℕ} {K : Fld} [NumberField K] (D : Set (Ideal Zb)) (A B : Cusp K (Fin m))
    (C : Cusp K (Fin m')) (W : Set (Ideal Zb)) (b : ℕ) : Prop where
  fa : IsTypedIwahoriForm A 1 1 (D ∪ W) ∅
  fb : IsTypedIwahoriForm B 1 1 (D ∪ W) ∅
  fc : IsTypedIwahoriForm C (m ^ 2 * k) 1 (D ∪ W) ∅
  da : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType A P e ϑ ∧ TypeTrivialOver c.E P e ϑ
  db : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType B P e ϑ ∧ TypeTrivialOver c.E P e ϑ
  dc : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m' < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType C P e ϑ ∧ TypeTrivialOver c.E P e ϑ
  wa : ∀ P ∈ W, ∃ e ϑ, e.Prime ∧ c.Z < e ∧ e ≤ b ∧ IsDepthZeroSupercuspidalType A P e ϑ
  wb : ∀ P ∈ W, ∃ e ϑ, e.Prime ∧ c.Z < e ∧ e ≤ b ∧ IsDepthZeroSupercuspidalType B P e ϑ
  wc : ∀ P ∈ W, ∃ e ϑ, e.Prime ∧ c.Z < e ∧ e ≤ b ∧ IsDepthZeroSupercuspidalType C P e ϑ
  sa : ∃ ϑ, IsDepthZeroSupercuspidalType A c.P0 c.s ϑ
  sb : ∃ ϑ, IsDepthZeroSupercuspidalType B c.P0 c.s ϑ
  sc : ∃ ϑ, IsDepthZeroSupercuspidalType C c.P0 c.s' ϑ
  wm : ∀ P ∈ W, P.IsMaximal ∧ Dec P ≤ Gal c.N ∧ ∃ q, q.Prime ∧ c.Z < q ∧ q ≤ b ∧ (q : Zb) ∈ P
  smulMemPlaceSet : ∀ P ∈ W, ∀ g ∈ Gal (kp K), g • P ∈ W
  newPlaces_finite : ∃ B : Finset ℕ, ∀ P ∈ W, ¬ Off B P
  bZ : c.Z ≤ b

theorem nat_not_mem {P : Ideal Zb} (hP : P.IsMaximal) {q n : ℕ} (hq : q.Prime) (hqP : (q : Zb) ∈ P)
    (hn : 0 < n) (hlt : n < q) : (n : Zb) ∉ P := fun h => by
  haveI := hP.isPrime
  obtain ⟨p, hp, hpP⟩ := exists_prime_mem (by omega) h
  have := prime_unique hP.ne_top (Nat.prime_of_mem_primeFactors hp) hq hpP hqP
  have := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  omega

theorem not_modEq_one_of_lt {a l : ℕ} (h2 : 2 ≤ a) (hl : a < l) : ¬ a ≡ 1 [MOD l] := fun h => by
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem isDepthZeroSupercuspidalType_smul₂ (hy : Hy) {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (rg : Rg π) {g : G}
    (hg : g ∈ Gal (kp K)) {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (it : IsDepthZeroSupercuspidalType π P e ϑ) :
    IsDepthZeroSupercuspidalType π (g • P) e fun x => ϑ (g⁻¹ * x * g) ^ (if g ∈ Gal K then 1 else -1 : ℤ) := by
  have n0 : 0 < n := by have := rg.one; omega
  exact ((hy.lo n K π P n0 rg.fd rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.2.2 g hg rg.conjSelfDual₂).2.2.2.2.2.2.2 e ϑ it

theorem spl_conj (hy : Hy) {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (rg : Rg π) {g : G}
    (hg : g ∈ Gal (kp K)) {P : Ideal Zb} (h : Spl K P) : Spl K (g • P) := by
  have n0 : 0 < n := by have := rg.one; omega
  exact ((hy.lo n K π P n0 rg.fd rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.2.2 g hg rg.conjSelfDual₂).1 h

theorem typedForm_l {K : Fld} [NumberField K] {n u l : ℕ} {π : Cusp K (Fin n)} {X : Set (Ideal Zb)}
    (f : IsTypedIwahoriForm π u 1 X ∅) (h : ∀ P ∈ X, ∃ e ϑ, e.Prime ∧ PrimeOrderBound n < e ∧ e < l ∧ IsDepthZeroSupercuspidalType π P e ϑ) : IsTypedIwahoriForm π u l X ∅ :=
  ⟨f.rg, f.ap, fun P hP => by
    obtain ⟨e, ϑ, pe, je, el, it⟩ := h P hP
    exact ⟨e, ϑ, pe, je, by omega, it⟩, f.sph, f.iwa⟩

section
variable {hy : Hy} {m m' k : ℕ} {K : Fld} [NumberField K] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {C : Cusp K (Fin m')} {W : Set (Ideal Zb)} {b : ℕ}

theorem Ok.le_N (ok : Ok hy m m' k K D c) : Gal c.N ≤ Gal K :=
  (Gal_anti ok.EN).trans (Gal_anti (mh1.le_of_fieldTower₃ ok.twr))

theorem Ok.spl (ok : Ok hy m m' k K D c) {l : ℕ} (hs : SplitsCompletelyPrime c.N l) :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K := fun P hP hl =>
  (hs.2 P hP hl).trans ok.le_N

theorem ThreeTypedFormsState.small (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {P : Ideal Zb} (h : P ∈ D ∪ W) :
    P.IsMaximal ∧ ∃ p, p.Prime ∧ p ≤ b ∧ (p : Zb) ∈ P := by
  rcases h with h | h
  · obtain ⟨p, hp, hz, hpP⟩ := ok.zD P h
    exact ⟨ok.dg.1.max P h, p, hp, hz.trans st.bZ, hpP⟩
  · obtain ⟨a, -, q, hq, -, hb, hqP⟩ := st.wm P h
    exact ⟨a, q, hq, hb, hqP⟩

theorem ThreeTypedFormsState.not_mem (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} (hl : l.Prime) (hb : b < l)
    {P : Ideal Zb} (h : P ∈ D ∪ W) : (l : Zb) ∉ P := fun z => by
  obtain ⟨hP, p, hp, hpb, hpP⟩ := st.small ok h
  have := prime_unique hP.ne_top hp hl hpP z
  omega

theorem ThreeTypedFormsState.dv (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} [Fact l.Prime] (hb : b < l) :
    IsSplitPlaceSetAwayFromEll l K (D ∪ W) where
  max P h := (st.small ok h).1
  spl P h := by
    rcases h with h | h
    · exact ok.dg.1.spl P h
    · exact fun g hg => ok.le_N ((st.wm P h).2.1 hg.1)
  ne P h := st.not_mem ok Fact.out hb h
  fin := by
    obtain ⟨B₁, h₁⟩ := ok.dg.1.fin
    obtain ⟨B₂, h₂⟩ := st.newPlaces_finite
    refine ⟨B₁ ∪ B₂, fun P h z => ?_⟩
    rcases h with h | h
    · exact h₁ P h fun p hp => z p (Finset.mem_union_left _ hp)
    · exact h₂ P h fun p hp => z p (Finset.mem_union_right _ hp)
  inv P h g hg := by
    rcases h with h | h
    · exact .inl (ok.dg.1.inv P h g hg)
    · exact .inr (st.smulMemPlaceSet P h g hg)

theorem ThreeTypedFormsState.dg (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} [Fact l.Prime] (hb : b < l) :
    IsDivisionPlaceSet l m K (D ∪ W) := by
  refine ⟨st.dv ok hb, ?_, fun P h => ?_⟩
  · obtain ⟨a, ha, b', hb', f, -, -⟩ := ok.dg.2.1
    exact ⟨a, .inl ha, b', .inl hb', f, id, id⟩
  · rcases h with h | h
    · exact ok.dg.2.2 P h
    · obtain ⟨hP, dN, q, hq, hZ, -, hqP⟩ := st.wm P h
      have := ok.big
      have hm := ok.pm.pm.pos
      have hm' := ok.pm.pm'.pos
      have h4 : 0 < 4 * m ^ 2 * m' := by positivity
      have := qq_modEq_one_of_loc_le_gal_cyc (F := K) (n := 4 * m ^ 2 * m') hP (nat_not_mem hP hq hqP h4 (by omega))
        (fun g hg => Gal_anti ok.cN (dN hg.1))
      exact Nat.ModEq.of_mul_right m' this

theorem ThreeTypedFormsState.kD (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) : ∀ P ∈ D ∪ W, (k : Zb) ∉ P := by
  intro P h
  rcases h with h | h
  · exact ok.kD P h
  · obtain ⟨hP, -, q, hq, hZ, -, hqP⟩ := st.wm P h
    have := ok.big
    exact nat_not_mem hP hq hqP ok.pm.pk.pos (by omega)

theorem ThreeTypedFormsState.placeNorm_le_of_mem_union (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {P : Ideal Zb} (h : P ∈ D ∪ W) :
    GaloisComparison.qq K P ≤ b := by
  rcases h with h | h
  · exact (ok.qD P h).trans st.bZ
  · obtain ⟨hP, dN, q, hq, -, hb, hqP⟩ := st.wm P h
    rw [qq_eq_of_dec_le_gal hP hq hqP (dN.trans ok.le_N)]; exact hb

theorem ThreeTypedFormsState.nq (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} {j : ℕ} (j0 : 0 < j)
    (jJ : j ≤ m * m * m' * k) (hl : b ^ (m * m * m' * k) < l) {P : Ideal Zb} (h : P ∈ D ∪ W) :
    ¬ GaloisComparison.qq K P ^ j ≡ 1 [MOD l] := by
  have q2 : 2 ≤ GaloisComparison.qq K P := GaloisComparison.two_le_residueCard₄ inferInstance (st.small ok h).1
  have b1 : 1 ≤ b := by have := st.placeNorm_le_of_mem_union ok h; omega
  refine not_modEq_one_of_lt ((q2.trans (Nat.le_self_pow j0.ne' _))) (lt_of_le_of_lt ?_ hl)
  exact (Nat.pow_le_pow_left (st.placeNorm_le_of_mem_union ok h) j).trans (Nat.pow_le_pow_right b1 jJ)

end

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

theorem pow_one_of {M : Type} [Monoid M] {x : M} {a n : ℕ} (h : x ^ a = 1) (hd : a ∣ n) : x ^ n = 1 := by
  obtain ⟨c, rfl⟩ := hd; rw [pow_mul, h, one_pow]

theorem red_pow {l n : ℕ} [Fact l.Prime] {r : Rep n (Ol l)} {g : G} {e : ℕ} (h : r g ^ e = 1) : red r g ^ e = 1 := by
  simp only [red, ← map_pow, h, map_one]

theorem frob_up {K : Fld} [NumberField K] {w : Ideal Zb} (wm : w.IsMaximal) {φ : G} (hφ : IsFrob ⊥ w φ)
    (dw : Dec w ≤ Gal K) : IsFrob K w φ := by
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  haveI := wm
  refine ⟨dw (frob_Dec hφ), fun x => ?_⟩
  have e : GaloisComparison.qq K w = GaloisComparison.qq ⊥ w := mh1.residueCard_eq_of_split₂ bot_le wm (fun g hg => dw hg.1)
  have := hφ.2 x
  simp only [GaloisComparison.qq] at e
  rw [e]; exact this

section
variable {hy : Hy} {m m' k : ℕ} {K : Fld} [NumberField K] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {C : Cusp K (Fin m')} {W : Set (Ideal Zb)} {b : ℕ}

theorem ThreeTypedFormsState.tyA (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} (hl : b < l) :
    ∀ P ∈ D ∪ W, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e < l ∧ IsDepthZeroSupercuspidalType A P e ϑ := by
  have := ok.big; have := st.bZ
  rintro P (h | h)
  · obtain ⟨e, ϑ, pe, je, ez, it, -⟩ := st.da P h; exact ⟨e, ϑ, pe, je, by omega, it⟩
  · obtain ⟨e, ϑ, pe, ze, eb, it⟩ := st.wa P h; exact ⟨e, ϑ, pe, by omega, by omega, it⟩

theorem ThreeTypedFormsState.tyB (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} (hl : b < l) :
    ∀ P ∈ D ∪ W, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e < l ∧ IsDepthZeroSupercuspidalType B P e ϑ := by
  have := ok.big; have := st.bZ
  rintro P (h | h)
  · obtain ⟨e, ϑ, pe, je, ez, it, -⟩ := st.db P h; exact ⟨e, ϑ, pe, je, by omega, it⟩
  · obtain ⟨e, ϑ, pe, ze, eb, it⟩ := st.wb P h; exact ⟨e, ϑ, pe, by omega, by omega, it⟩

theorem ThreeTypedFormsState.tyC (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} (hl : b < l) :
    ∀ P ∈ D ∪ W, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m' < e ∧ e < l ∧ IsDepthZeroSupercuspidalType C P e ϑ := by
  have := ok.big; have := st.bZ
  rintro P (h | h)
  · obtain ⟨e, ϑ, pe, je, ez, it, -⟩ := st.dc P h; exact ⟨e, ϑ, pe, je, by omega, it⟩
  · obtain ⟨e, ϑ, pe, ze, eb, it⟩ := st.wc P h; exact ⟨e, ϑ, pe, by omega, by omega, it⟩

theorem ThreeTypedFormsState.fA (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} (hl : b < l) :
    IsTypedIwahoriForm A (m ^ 0 * 1) l (D ∪ W) ∅ := by simpa using typedForm_l st.fa (st.tyA ok hl)
theorem ThreeTypedFormsState.fB (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} (hl : b < l) :
    IsTypedIwahoriForm B (m ^ 0 * 1) l (D ∪ W) ∅ := by simpa using typedForm_l st.fb (st.tyB ok hl)
theorem ThreeTypedFormsState.fC (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} (hl : b < l) :
    IsTypedIwahoriForm C (m ^ 2 * k) l (D ∪ W) ∅ := typedForm_l st.fc (st.tyC ok hl)

theorem Ok.factorial_bound_le (ok : Ok hy m m' k K D c) : m.factorial * (m * (m ^ 0 * 1) + 1) + 1 ≤ c.Z := by
  have := ok.big
  have h1 : m.factorial ≤ m'.factorial := Nat.factorial_le ok.pm.lt.le
  have h2 : m * (m ^ 0 * 1) + 1 ≤ hh m m' k + 1 := by
    simp only [hh, pow_zero, mul_one]
    have : m ≤ m' := ok.pm.lt.le
    have : 0 < m ^ 2 * k := Nat.mul_pos (pow_pos ok.pm.pm.pos 2) ok.pm.pk.pos
    have := Nat.le_mul_of_pos_right m' this
    omega
  have := Nat.mul_le_mul h1 h2
  omega

end

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

theorem not_sz {Z t : ℕ} (h : Z < t) : t ∉ PrimesUpTo₂ Z := fun z => by
  have := Finset.mem_range.1 (Finset.mem_filter.1 z).1; omega

section
variable {hy : Hy} {m m' k : ℕ} {K : Fld} [NumberField K] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {C : Cusp K (Fin m')} {W : Set (Ideal Zb)} {b : ℕ}

theorem exists_prime_red_inertia_pow_eq_one {n u : ℕ} (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} [Fact l.Prime]
    (hbl : b < l) {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} (fm : IsTypedIwahoriForm π u l (D ∪ W) ∅)
    (att : IsAttachedIntegerExponent π ι (hf n) r) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) (cmp : Cmp π ι r)
    (tw : ∀ P ∈ W, ∃ e ϑ, e.Prime ∧ c.Z < e ∧ e ≤ b ∧ IsDepthZeroSupercuspidalType π P e ϑ) {P : Ideal Zb} (hP : P.IsMaximal)
    (hW : P ∈ W) (hl : (l : Zb) ∉ P) : ∃ e, e.Prime ∧ c.Z < e ∧ ∀ g ∈ Ine P ⊓ Gal K, red r g ^ e = 1 := by
  have n0 : 0 < n := by have := fm.rg.one; omega
  obtain ⟨e, ϑ, pe, ze, eb, it⟩ := tw P hW
  have dg := st.dg ok hbl
  refine ⟨e, pe, ze, fun g hg => red_pow (pow_eq_one_on_inertia_of_depthZeroType hy fm.rg att ss dg.1 dg.2.1 (sc_D hy fm n0) hP hl it
    (fun d => by have := Nat.le_of_dvd pe.pos d; omega) g hg)⟩

theorem unram_of_isTypedIwahoriForm {n u : ℕ} (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {l : ℕ} [Fact l.Prime]
    (hbl : b < l) {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {r : Rep n (Ol l)} (fm : IsTypedIwahoriForm π u l (D ∪ W) ∅)
    (cmp : Cmp π ι r) {P : Ideal Zb} (hP : P.IsMaximal) (hD : P ∉ D ∪ W) (hl : (l : Zb) ∉ P) :
    Unram K P r := by
  have n0 : 0 < n := by have := fm.rg.one; omega
  have dg := st.dg ok hbl
  exact unr_sph cmp dg.1 dg.2.1 (sc_D hy fm n0) (fm.sph P hP hD (by simp)) hl

theorem Ok.notMem_of_off_small_primes (ok : Ok hy m m' k K D c) {P : Ideal Zb} (hP : P.IsMaximal) (h : Off (PrimesUpTo₂ c.Z) P) : P ∉ D :=
  fun z => by
    obtain ⟨p, hp, hz, hpP⟩ := ok.zD P z
    have := (off_sz hP).1 h p hp hpP; omega

theorem cop_fact {e n : ℕ} (pe : e.Prime) (h : n < e) : e.Coprime n.factorial :=
  (Nat.Prime.coprime_iff_not_dvd pe).2 fun d => by have := (Nat.Prime.dvd_factorial pe).1 d; omega

theorem exists_step_place (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {t t' : ℕ} [Fact t.Prime] [Fact t'.Prime]
    (hs : SplitsCompletelyPrime c.N t) (hs' : SplitsCompletelyPrime c.N t') {Pt Pt' : Ideal Zb} (hPt : Pt.IsMaximal) (htP : (t : Zb) ∈ Pt)
    (hPt' : Pt'.IsMaximal) (htP' : (t' : Zb) ∈ Pt') (hbt : b < t) (htt : t < t')
    {ι : Ql t ≃+* ℂ} {ι' : Ql t' ≃+* ℂ} {rA rB : Rep m (Ol t)} {rC : Rep m' (Ol t')}
    (aA : IsAttachedIntegerExponent A ι (hf m) rA) (sA : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rA)) (cA : Cmp A ι rA)
    (aB : IsAttachedIntegerExponent B ι (hf m) rB) (sB : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rB)) (cB : Cmp B ι rB)
    (aC : IsAttachedIntegerExponent C ι' (hf m') rC) (sC : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rC)) (cC : Cmp C ι' rC)
    (iA : Im K (red rA)) (iB : Im K (red rB)) (iC : Im K (red rC))
    (tA : TyG ι K c.P0 rA c.s) (tB : TyG ι K c.P0 rB c.s) (tC : TyG ι' K c.P0 rC c.s')
    (bA : ∀ P' : Ideal Zb, P'.IsMaximal → (t : Zb) ∈ P' →
      IsCrystallineWeightsInInterval (m * (m ^ 0 * 1)) K P' rA ∧ PadicHodge.D.dR m t K P' rA (hodgeTateArithProgression t m (m ^ 0 * 1)))
    (bB : ∀ P' : Ideal Zb, P'.IsMaximal → (t : Zb) ∈ P' →
      IsCrystallineWeightsInInterval (m * (m ^ 0 * 1)) K P' rB ∧ PadicHodge.D.dR m t K P' rB (hodgeTateArithProgression t m (m ^ 0 * 1)))
    (bC : ∀ P' : Ideal Zb, P'.IsMaximal → (t' : Zb) ∈ P' →
      IsCrystallineWeightsInInterval (m' * (m ^ 2 * k)) K P' rC ∧ PadicHodge.D.dR m' t' K P' rC (hodgeTateArithProgression t' m' (m ^ 2 * k))) :
    ∃ (w : Ideal Zb) (q : ℕ) (φ : G), w.IsMaximal ∧ q.Prime ∧ (q : Zb) ∈ w ∧ Dec w ≤ Gal c.N ∧
      IsFrob K w φ ∧ m'.factorial * (t * t' * (hh m m' k + 1)) + 1 < q ∧ t' < q ∧
      orderOf (q : ZMod t) = m ∧ orderOf (q : ZMod t') = m' ∧
      (∃ x, (red rA φ).val.charpoly = X ^ m - Polynomial.C x) ∧
      (∃ x, (red rB φ).val.charpoly = X ^ m - Polynomial.C x) ∧
      (∃ x, (red rC φ).val.charpoly = X ^ m' - Polynomial.C x) := by
  have big := ok.big; have := st.bZ
  have hm := ok.pm
  have m3 := hm.pm.two_le; have m2 := hm.m2; have mlt := hm.lt
  have hbt' : b < t' := by omega
  have mf : max m m' < c.Z := by
    have := Nat.self_le_factorial m'
    have : m'.factorial ≤ m'.factorial * (hh m m' k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [max_eq_right mlt.le]; omega
  have fA := st.fA ok hbt; have fB := st.fB ok hbt; have fC := st.fC ok hbt'
  have tt : t ≠ t' := by omega
  have ut : ∀ {P : Ideal Zb}, P.IsMaximal → (t' : Zb) ∈ P → (t : Zb) ∉ P := fun hP a z =>
    tt (prime_unique hP.ne_top Fact.out Fact.out z a)
  have ut' : ∀ {P : Ideal Zb}, P.IsMaximal → (t : Zb) ∈ P → (t' : Zb) ∉ P := fun hP a z =>
    tt (prime_unique hP.ne_top Fact.out Fact.out a z)
  have n4 : 0 < 4 * m ^ 2 * m' := Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hm.pm.pos 2)) hm.pm'.pos
  have mod4 := modEq_one_of_splitsCompletelyPrime hs hPt htP ok.cN (nat_not_mem hPt Fact.out htP n4 (by omega))
  have mod4' := modEq_one_of_splitsCompletelyPrime hs' hPt' htP' ok.cN (nat_not_mem hPt' Fact.out htP' n4 (by omega))
  have dvd1 : m ∣ 4 * m ^ 2 * m' := ⟨4 * m * m', by ring⟩
  have dvd2 : m' ∣ 4 * m ^ 2 * m' := ⟨4 * m ^ 2, by ring⟩
  have le1 : m ^ 0 * 1 * m ≤ hh m m' k := by
    have : 0 < m ^ 2 * k := Nat.mul_pos (pow_pos hm.pm.pos 2) hm.pk.pos
    have := Nat.le_mul_of_pos_right m' this
    simp only [hh, pow_zero, mul_one, one_mul]; omega
  have cop2 : (m ^ 2 * k).Coprime m' := Nat.Coprime.mul_left (Nat.Coprime.pow_left 2
    ((Nat.coprime_primes hm.pm hm.pm').2 (by omega))) ((Nat.coprime_primes hm.pk hm.pm').2 hm.km')
  obtain ⟨w, q, φ, wm, qp, -, bq, qw, dw, fr, o1, o2, cp, cp'⟩ :=
    Classical.choose_spec (hy.elt m m' (hh m m' k)) t t'
    (m'.factorial * (t * t' * (hh m m' k + 1)) + t') K c.N ι ι' (PrimesUpTo₂ c.Z) ![rA, rB] rC c.P0 c.s c.s'
    (m ^ 0 * 1) (m ^ 2 * k) (hf m - ((m ^ 0 * 1 : ℕ) : ℤ) * hf m) (hf m' - ((m ^ 2 * k : ℕ) : ℤ) * hf m')
    hm.pm hm.m2 hm.pm' (by omega) tt (by show AuxiliaryPlaceConstant hy m m' (hh m m' k) < t; omega)
    (by show AuxiliaryPlaceConstant hy m m' (hh m m' k) < t'; omega) (not_sz (by omega)) (not_sz (by omega))
    ((mh1.le_of_fieldTower₃ ok.twr).trans ok.EN) ok.fN ok.gN (fun P hP h => h.elim (hs.2 P hP) (hs'.2 P hP))
    (fun Ω a b c d => ok.hK Ω a b c d)
    (fun P hP hS => by
      by_cases hW : P ∈ W
      · by_cases hPt : (t : Zb) ∈ P
        · obtain ⟨e, pe, ze, he⟩ := exists_prime_red_inertia_pow_eq_one ok st hbt' fC aC sC cC st.wc hP hW (ut' hP hPt)
          exact ⟨e, cop_fact pe (by omega), fun g hg => ⟨fun z => absurd hPt z, fun _ => he g hg⟩⟩
        · obtain ⟨e₁, p₁, z₁, h₁⟩ := exists_prime_red_inertia_pow_eq_one ok st hbt fA aA sA cA st.wa hP hW hPt
          obtain ⟨e₂, p₂, z₂, h₂⟩ := exists_prime_red_inertia_pow_eq_one ok st hbt fB aB sB cB st.wb hP hW hPt
          by_cases hPt' : (t' : Zb) ∈ P
          · refine ⟨e₁ * e₂, Nat.Coprime.mul_left (cop_fact p₁ (by omega)) (cop_fact p₂ (by omega)),
              fun g hg => ⟨fun _ i => ?_, fun z => absurd hPt' z⟩⟩
            fin_cases i
            · exact pow_one_of (h₁ g hg) (dvd_mul_right _ _)
            · exact pow_one_of (h₂ g hg) (dvd_mul_left _ _)
          · obtain ⟨e₃, p₃, z₃, h₃⟩ := exists_prime_red_inertia_pow_eq_one ok st hbt' fC aC sC cC st.wc hP hW hPt'
            refine ⟨e₁ * e₂ * e₃, Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_fact p₁ (by omega))
              (cop_fact p₂ (by omega))) (cop_fact p₃ (by omega)),
              fun g hg => ⟨fun _ i => ?_, fun _ => pow_one_of (h₃ g hg) (dvd_mul_left _ _)⟩⟩
            fin_cases i
            · exact pow_one_of (h₁ g hg) ⟨e₂ * e₃, by ring⟩
            · exact pow_one_of (h₂ g hg) ⟨e₁ * e₃, by ring⟩
      · have hD : P ∉ D ∪ W := fun z => z.elim (ok.notMem_of_off_small_primes hP hS) hW
        refine ⟨1, Nat.coprime_one_left _, fun g hg => ⟨fun h i => ?_, fun h => ?_⟩⟩
        · fin_cases i
          · simpa using mt1.red_one (unram_of_isTypedIwahoriForm ok st hbt fA cA hP hD h g hg)
          · simpa using mt1.red_one (unram_of_isTypedIwahoriForm ok st hbt fB cB hP hD h g hg)
        · simpa using mt1.red_one (unram_of_isTypedIwahoriForm ok st hbt' fC cC hP hD h g hg))
    (Nat.ModEq.of_dvd dvd1 mod4) (Nat.ModEq.of_dvd dvd2 mod4') (by simp) cop2
    (Fin.forall_fin_two.2
      ⟨⟨aA.1, iA, tA, fun P hP => ⟨fun h => unram_of_isTypedIwahoriForm ok st hbt fA cA hP (st.not_mem ok Fact.out hbt' · h) (ut hP h),
        fun h => ⟨(bA P hP h).1.1, (bA P hP h).2⟩⟩⟩,
       ⟨aB.1, iB, tB, fun P hP => ⟨fun h => unram_of_isTypedIwahoriForm ok st hbt fB cB hP (st.not_mem ok Fact.out hbt' · h) (ut hP h),
        fun h => ⟨(bB P hP h).1.1, (bB P hP h).2⟩⟩⟩⟩)
    ⟨aC.1, iC, tC, fun P hP => ⟨fun h => unram_of_isTypedIwahoriForm ok st hbt' fC cC hP (st.not_mem ok Fact.out hbt · h) (ut' hP h),
        fun h => ⟨(bC P hP h).1.1, (bC P hP h).2⟩⟩⟩
    le1 (by simp [hh, mul_comm]) ∅ (by simp)
  have hbq : b < q := by omega
  have wD : w ∉ D ∪ W := fun z => st.not_mem ok qp hbq z qw
  have tw : (t : Zb) ∉ w := fun z => by have := prime_unique wm.ne_top Fact.out qp z qw; omega
  have tw' : (t' : Zb) ∉ w := fun z => by have := prime_unique wm.ne_top Fact.out qp z qw; omega
  have ur : ∀ {n u : ℕ} {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {r : Rep n (Ol l)},
      b < l → IsTypedIwahoriForm π u l (D ∪ W) ∅ → Cmp π ι r → (l : Zb) ∉ w → Unram K w (red r) := fun hb f cm hl g hg =>
    mt1.red_one (unram_of_isTypedIwahoriForm ok st hb f cm wm wD hl g hg)
  refine ⟨w, q, φ, wm, qp, qw, dw, frob_up wm fr (dw.trans ok.le_N), by omega, by omega, o1, o2,
    cp 0 (ur hbt fA cA tw), cp 1 (ur hbt fB cB tw), cp' (ur hbt' fC cC tw')⟩

end

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

theorem max_smul' (u : G) {Q : Ideal Zb} (hQ : Q.IsMaximal) : (u • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _

def Orb (K : Fld) (w : Ideal Zb) : Set (Ideal Zb) := {P | Same (kp K) w P}

theorem isSplitPlaceSetAwayFromEll_subset {l : ℕ} [Fact l.Prime] {K : Fld} {X Y : Set (Ideal Zb)} (h : IsSplitPlaceSetAwayFromEll l K X) (hs : Y ⊆ X)
    (inv : ∀ P ∈ Y, ∀ g ∈ Gal (kp K), g • P ∈ Y) : IsSplitPlaceSetAwayFromEll l K Y :=
  ⟨fun P hP => h.max P (hs hP), fun P hP => h.spl P (hs hP), fun P hP => h.ne P (hs hP),
    by obtain ⟨B, hB⟩ := h.fin; exact ⟨B, fun P hP => hB P (hs hP)⟩, inv⟩

theorem form_typed_on_union_orbit (hy : Hy) {K : Fld} [NumberField K] {n u l : ℕ} {π π'' : Cusp K (Fin n)} {X : Set (Ideal Zb)}
    {w : Ideal Zb} {θ : G → ℂˣ} (f : IsTypedIwahoriForm π u 1 X ∅) (rg : Rg π'') (ap : HasArithmeticProgressionWeights π'' u) (tyw : IsDepthZeroSupercuspidalType π'' w l θ)
    (lp : l.Prime) (jl : PrimeOrderBound n < l) (keep : ∀ P ∈ X, ∀ e ϑ, ¬ l ∣ e → IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π'' P e ϑ)
    (tyX : ∀ P ∈ X, ∃ e ϑ, e.Prime ∧ PrimeOrderBound n < e ∧ e < l ∧ IsDepthZeroSupercuspidalType π P e ϑ)
    (sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ X → ¬ Same (kp K) w P → Sph π'' P) :
    IsTypedIwahoriForm π'' u 1 (X ∪ Orb K w) ∅ := by
  refine ⟨rg, ap, fun P hP => ?_, fun P hP h1 h2 => sph P hP (fun z => h1 (.inl z)) (fun z => h1 (.inr z)),
    fun P h => absurd h (by simp)⟩
  rcases hP with h | ⟨g, hg, rfl⟩
  · obtain ⟨e, ϑ, pe, je, el, it⟩ := tyX P h
    exact ⟨e, ϑ, pe, je, pe.ne_one, keep P h e ϑ (fun d => by have := Nat.le_of_dvd pe.pos d; omega) it⟩
  · exact ⟨l, _, lp, jl, lp.ne_one, isDepthZeroSupercuspidalType_smul₂ hy rg hg tyw⟩

section
variable {hy : Hy} {m m' k : ℕ} {K : Fld} [NumberField K] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {C : Cusp K (Fin m')} {W : Set (Ideal Zb)} {b : ℕ}

theorem Ok.goodPrime_of_lt (ok : Ok hy m m' k K D c) {l : ℕ} [Fact l.Prime] (hl : c.Z < l) : IsDivisionPlaceSet l m K D :=
  ⟨⟨ok.dg.1.max, ok.dg.1.spl, fun P hP z => by
    obtain ⟨p, hp, hz, hpP⟩ := ok.zD P hP
    have := prime_unique (ok.dg.1.max P hP).ne_top hp Fact.out hpP z; omega, ok.dg.1.fin, ok.dg.1.inv⟩,
    ok.dg.2.1, ok.dg.2.2⟩

theorem Ok.nqD (ok : Ok hy m m' k K D c) {l j : ℕ} (j0 : 0 < j) (jJ : j ≤ m * m * m' * k)
    (hl : c.Z ^ (m * m * m' * k) < l) {P : Ideal Zb} (h : P ∈ D) : ¬ GaloisComparison.qq K P ^ j ≡ 1 [MOD l] := by
  have q2 : 2 ≤ GaloisComparison.qq K P := GaloisComparison.two_le_residueCard₄ inferInstance (ok.dg.1.max P h)
  have b1 : 1 ≤ c.Z := by have := ok.qD P h; omega
  refine not_modEq_one_of_lt ((q2.trans (Nat.le_self_pow j0.ne' _))) (lt_of_le_of_lt ?_ hl)
  exact (Nat.pow_le_pow_left (ok.qD P h) j).trans (Nat.pow_le_pow_right b1 jJ)

theorem ty1_D {n : ℕ} {π : Cusp K (Fin n)} {l : ℕ} (hl : c.Z < l)
    (h : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound n < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType π P e ϑ ∧ TypeTrivialOver c.E P e ϑ) :
    ∀ P ∈ D, HasLargePrimeOrderType π l P := fun P hP => by
  obtain ⟨e, ϑ, pe, je, ez, it, -⟩ := h P hP
  exact ⟨e, ϑ, pe, je, by omega, it⟩

theorem mvS (ok : Ok hy m m' k K D c) {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} (hs : SplitsCompletelyPrime c.N l)
    (hZ : c.Z < l) (hJ : c.Z ^ (m * m * m' * k) < l)
    {X X' : Cusp K (Fin m)} {Y Y' : Cusp K (Fin m')} {Wx Wx' Wy Wy' : Set (Ideal Zb)}
    (fx : IsTypedIwahoriForm X 1 1 (D ∪ Wx) ∅) (fx' : IsTypedIwahoriForm X' 1 1 (D ∪ Wx') ∅) (fy : IsTypedIwahoriForm Y (m ^ 2 * k) 1 (D ∪ Wy) ∅)
    (fy' : IsTypedIwahoriForm Y' (m ^ 2 * k) 1 (D ∪ Wy') ∅)
    (tx : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType X P e ϑ ∧ TypeTrivialOver c.E P e ϑ)
    (tx' : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType X' P e ϑ ∧ TypeTrivialOver c.E P e ϑ)
    (ty : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m' < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType Y P e ϑ ∧ TypeTrivialOver c.E P e ϑ)
    (ty' : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound m' < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType Y' P e ϑ ∧ TypeTrivialOver c.E P e ϑ)
    (dv : IsSplitPlaceSetAwayFromEll l K (Wx ∪ Wx' ∪ Wy ∪ Wy')) (dj : Disjoint D (Wx ∪ Wx' ∪ Wy ∪ Wy'))
    (cx : CongruentForms ι X X') (cy : CongruentForms ι Y Y') : PT X' Y' → PT X Y := by
  have := ok.big
  have hm := ok.pm
  have m1 := hm.pm.pos; have m1' := hm.pm'.pos; have k1 := hm.pk.pos
  have jJ : m * m' * k ≤ m * m * m' * k := by
    have : m * m' * k * 1 ≤ m * m' * k * m := Nat.mul_le_mul_left _ m1
    calc m * m' * k = m * m' * k * 1 := by ring
      _ ≤ m * m' * k * m := this
      _ = m * m * m' * k := by ring
  exact mv hy hm (by show MvC hy hm < l; omega) (ok.spl hs) (ok.goodPrime_of_lt hZ) ok.kD
    (fun P h => ok.nqD (Nat.mul_pos (Nat.mul_pos m1 m1') k1) jJ hJ h) dv dj fx fx' fy fy'
    (fun P h => ⟨ty1_D hZ tx P h, ty1_D hZ tx' P h, ty1_D hZ ty P h, ty1_D hZ ty' P h⟩) cx cy

theorem ThreeTypedFormsState.disj (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) : Disjoint D W :=
  Set.disjoint_left.2 fun P hD hW => by
    obtain ⟨p, hp, hz, hpP⟩ := ok.zD P hD
    obtain ⟨hP, -, q, hq, zq, -, hqP⟩ := st.wm P hW
    have := prime_unique hP.ne_top hp hq hpP hqP; omega

end

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

section
variable {hy : Hy} {m m' k : ℕ} {K : Fld} [NumberField K] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {C : Cusp K (Fin m')} {W : Set (Ideal Zb)} {b : ℕ}

theorem orb_facts (ok : Ok hy m m' k K D c) {w : Ideal Zb} {q : ℕ} (wm : w.IsMaximal) (qw : (q : Zb) ∈ w)
    (dw : Dec w ≤ Gal c.N) {P : Ideal Zb} (h : P ∈ Orb K w) :
    P.IsMaximal ∧ Dec P ≤ Gal c.N ∧ (q : Zb) ∈ P := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨max_smul' g wm, fun x hx => ?_, mh1.nat_mem_smul.2 qw⟩
  have := ok.gN.2 g (Gal_bot g) _ (dw (mem_Dec_smul.1 hx))
  simpa [mul_assoc] using this

theorem orb_inv {w : Ideal Zb} : ∀ P ∈ Orb K w, ∀ g ∈ Gal (kp K), g • P ∈ Orb K w := by
  rintro P ⟨h, hh, rfl⟩ g hg
  exact ⟨g * h, mul_mem hg hh, by rw [mul_smul]⟩

theorem ThreeTypedFormsState.dvW (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {w : Ideal Zb} {q : ℕ} (wm : w.IsMaximal)
    (qp : q.Prime) (qw : (q : Zb) ∈ w) (dw : Dec w ≤ Gal c.N) {l : ℕ} [Fact l.Prime] (hbl : b < l)
    (lw : (l : Zb) ∉ w) : IsSplitPlaceSetAwayFromEll l K (W ∪ Orb K w) := by
  have dv := st.dv ok hbl
  refine ⟨fun P h => h.elim (fun h => dv.max P (.inr h)) (fun h => (orb_facts ok wm qw dw h).1),
    fun P h => h.elim (fun h => dv.spl P (.inr h)) (fun h g hg => ok.le_N ((orb_facts ok wm qw dw h).2.1 hg.1)),
    fun P h => h.elim (fun h => dv.ne P (.inr h)) (fun h => by
      obtain ⟨g, -, rfl⟩ := h; exact fun z => lw (mh1.nat_mem_smul.1 z)), ?_,
    fun P h g hg => h.elim (fun h => .inl (st.smulMemPlaceSet P h g hg)) (fun h => .inr (orb_inv P h g hg))⟩
  obtain ⟨B₀, hB₀⟩ := st.newPlaces_finite
  refine ⟨insert q B₀, fun P h z => h.elim (fun h => hB₀ P h fun p hp => z p (Finset.mem_insert_of_mem hp))
    (fun h => z q (Finset.mem_insert_self _ _) qp (orb_facts ok wm qw dw h).2.2)⟩

theorem ThreeTypedFormsState.disjoint_union_orbit₂ (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {w : Ideal Zb} {q : ℕ} (wm : w.IsMaximal)
    (qp : q.Prime) (qw : (q : Zb) ∈ w) (dw : Dec w ≤ Gal c.N) (hq : c.Z < q) : Disjoint D (W ∪ Orb K w) :=
  Set.disjoint_left.2 fun P hD h => h.elim (fun h => Set.disjoint_left.1 (st.disj ok) hD h) fun h => by
    obtain ⟨p, hp, hz, hpP⟩ := ok.zD P hD
    obtain ⟨hP, -, hqP⟩ := orb_facts ok wm qw dw h
    have := prime_unique hP.ne_top hp qp hpP hqP; omega

theorem exists_depthZeroType_typeTrivialOver {n : ℕ} {π π'' : Cusp K (Fin n)} {l : ℕ} (hl : c.Z < l)
    (kp : ∀ P ∈ D ∪ W, ∀ e ϑ, ¬ l ∣ e → IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π'' P e ϑ)
    (h : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound n < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType π P e ϑ ∧ TypeTrivialOver c.E P e ϑ) :
    ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ PrimeOrderBound n < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType π'' P e ϑ ∧ TypeTrivialOver c.E P e ϑ := fun P hP => by
  obtain ⟨e, ϑ, pe, je, ez, it, kl⟩ := h P hP
  exact ⟨e, ϑ, pe, je, ez, kp P (.inl hP) e ϑ (fun d => by have := Nat.le_of_dvd pe.pos d; omega) it, kl⟩

theorem exists_depthZeroType_on_union_orbit {n : ℕ} {π π'' : Cusp K (Fin n)} {l q : ℕ} {w : Ideal Zb} {θ : G → ℂˣ} (hy' : Hy) (rg : Rg π'')
    (hbl : b < l) (lq : l ≤ q) (lp : l.Prime) (hZl : c.Z < l) (tyw : IsDepthZeroSupercuspidalType π'' w l θ)
    (kp : ∀ P ∈ D ∪ W, ∀ e ϑ, ¬ l ∣ e → IsDepthZeroSupercuspidalType π P e ϑ → IsDepthZeroSupercuspidalType π'' P e ϑ)
    (h : ∀ P ∈ W, ∃ e ϑ, e.Prime ∧ c.Z < e ∧ e ≤ b ∧ IsDepthZeroSupercuspidalType π P e ϑ) :
    ∀ P ∈ W ∪ Orb K w, ∃ e ϑ, e.Prime ∧ c.Z < e ∧ e ≤ q ∧ IsDepthZeroSupercuspidalType π'' P e ϑ := by
  rintro P (hP | ⟨g, hg, rfl⟩)
  · obtain ⟨e, ϑ, pe, ze, eb, it⟩ := h P hP
    exact ⟨e, ϑ, pe, ze, by omega, kp P (.inr hP) e ϑ (fun d => by have := Nat.le_of_dvd pe.pos d; omega) it⟩
  · exact ⟨l, _, lp, hZl, lq, isDepthZeroSupercuspidalType_smul₂ hy' rg hg tyw⟩

theorem newSt (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) {A' B' : Cusp K (Fin m)}
    {C' : Cusp K (Fin m')} {w : Ideal Zb} {q t t' : ℕ} {θ θ' : G → ℂˣ} (wm : w.IsMaximal) (qp : q.Prime)
    (qw : (q : Zb) ∈ w) (dw : Dec w ≤ Gal c.N) (hbt : b < t) (hbt' : b < t') (tq : t ≤ q) (tq' : t' ≤ q)
    (tp : t.Prime) (tp' : t'.Prime)
    (rgA : Rg A') (apA : HasArithmeticProgressionWeights A' 1) (tyA : IsDepthZeroSupercuspidalType A' w t θ)
    (kpA : ∀ P ∈ D ∪ W, ∀ e ϑ, ¬ t ∣ e → IsDepthZeroSupercuspidalType A P e ϑ → IsDepthZeroSupercuspidalType A' P e ϑ)
    (sphA : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D ∪ W → ¬ Same (kp K) w P → Sph A' P)
    (rgB : Rg B') (apB : HasArithmeticProgressionWeights B' 1) (tyB : IsDepthZeroSupercuspidalType B' w t θ)
    (kpB : ∀ P ∈ D ∪ W, ∀ e ϑ, ¬ t ∣ e → IsDepthZeroSupercuspidalType B P e ϑ → IsDepthZeroSupercuspidalType B' P e ϑ)
    (sphB : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D ∪ W → ¬ Same (kp K) w P → Sph B' P)
    (rgC : Rg C') (apC : HasArithmeticProgressionWeights C' (m ^ 2 * k)) (tyC : IsDepthZeroSupercuspidalType C' w t' θ')
    (kpC : ∀ P ∈ D ∪ W, ∀ e ϑ, ¬ t' ∣ e → IsDepthZeroSupercuspidalType C P e ϑ → IsDepthZeroSupercuspidalType C' P e ϑ)
    (sphC : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D ∪ W → ¬ Same (kp K) w P → Sph C' P) :
    ThreeTypedFormsState c k D A' B' C' (W ∪ Orb K w) q := by
  have big := ok.big; have bZ := st.bZ
  have hZt : c.Z < t := by omega
  have hZt' : c.Z < t' := by omega
  have nd : ∀ {l : ℕ}, b < l → ∀ {e : ℕ}, e.Prime → e ≤ c.s → ¬ l ∣ e := fun hl e pe es d => by
    have := Nat.le_of_dvd pe.pos d; have := ok.sp.2.2; omega
  have nd' : ∀ {l : ℕ}, b < l → ∀ {e : ℕ}, e.Prime → e ≤ c.s' → ¬ l ∣ e := fun hl e pe es d => by
    have := Nat.le_of_dvd pe.pos d; have := ok.sp'.2.2; omega
  have P0 : c.P0 ∈ D ∪ W := .inl ok.P0D
  refine ⟨?_, ?_, ?_, exists_depthZeroType_typeTrivialOver hZt kpA st.da, exists_depthZeroType_typeTrivialOver hZt kpB st.db, exists_depthZeroType_typeTrivialOver hZt' kpC st.dc,
    exists_depthZeroType_on_union_orbit hy rgA hbt tq tp hZt tyA kpA st.wa, exists_depthZeroType_on_union_orbit hy rgB hbt tq tp hZt tyB kpB st.wb,
    exists_depthZeroType_on_union_orbit hy rgC hbt' tq' tp' hZt' tyC kpC st.wc, ?_, ?_, ?_, fun P h => ?_, fun P h g hg => ?_, ?_, by omega⟩
  · rw [← Set.union_assoc]
    exact form_typed_on_union_orbit hy st.fa rgA apA tyA tp (by omega) kpA (st.tyA ok hbt) sphA
  · rw [← Set.union_assoc]
    exact form_typed_on_union_orbit hy st.fb rgB apB tyB tp (by omega) kpB (st.tyB ok hbt) sphB
  · rw [← Set.union_assoc]
    exact form_typed_on_union_orbit hy st.fc rgC apC tyC tp' (by omega) kpC (st.tyC ok hbt') sphC
  · obtain ⟨ϑ, it⟩ := st.sa
    exact ⟨ϑ, kpA _ P0 _ ϑ (nd hbt ok.sp.1 le_rfl) it⟩
  · obtain ⟨ϑ, it⟩ := st.sb
    exact ⟨ϑ, kpB _ P0 _ ϑ (nd hbt ok.sp.1 le_rfl) it⟩
  · obtain ⟨ϑ, it⟩ := st.sc
    exact ⟨ϑ, kpC _ P0 _ ϑ (nd' hbt' ok.sp'.1 le_rfl) it⟩
  · rcases h with h | h
    · obtain ⟨a, d, q₀, hq₀, z₀, b₀, h₀⟩ := st.wm P h
      exact ⟨a, d, q₀, hq₀, z₀, by omega, h₀⟩
    · obtain ⟨a, d, h₀⟩ := orb_facts ok wm qw dw h
      exact ⟨a, d, q, qp, by omega, le_rfl, h₀⟩
  · rcases h with h | h
    · exact .inl (st.smulMemPlaceSet P h g hg)
    · exact .inr (orb_inv P h g hg)
  · obtain ⟨B₀, hB₀⟩ := st.newPlaces_finite
    refine ⟨insert q B₀, fun P h z => h.elim (fun h => hB₀ P h fun p hp => z p (Finset.mem_insert_of_mem hp))
      (fun h => z q (Finset.mem_insert_self _ _) qp (orb_facts ok wm qw dw h).2.2)⟩

end

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

theorem u4 {a b c d V : Set (Ideal Zb)} (ha : a ⊆ V) (hb : b ⊆ V) (hc : c ⊆ V) (hd : d ⊆ V)
    (h : V ⊆ a ∨ V ⊆ b ∨ V ⊆ c ∨ V ⊆ d) : a ∪ b ∪ c ∪ d = V := by
  refine Set.Subset.antisymm (Set.union_subset (Set.union_subset (Set.union_subset ha hb) hc) hd) fun x hx => ?_
  rcases h with h | h | h | h
  · exact .inl (.inl (.inl (h hx)))
  · exact .inl (.inl (.inr (h hx)))
  · exact .inl (.inr (h hx))
  · exact .inr (h hx)

section
variable {hy : Hy} {m m' k : ℕ} {K : Fld} [NumberField K] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {C : Cusp K (Fin m')} {W : Set (Ideal Zb)} {b : ℕ}

theorem step (ok : Ok hy m m' k K D c) (st : ThreeTypedFormsState c k D A B C W b) :
    ∃ (A' B' : Cusp K (Fin m)) (C' : Cusp K (Fin m')) (w : Ideal Zb) (q t t' : ℕ) (θ θ' : G → ℂˣ),
      ThreeTypedFormsState c k D A' B' C' (W ∪ Orb K w) q ∧ b < t ∧ b < t' ∧ t ≠ t' ∧ t < q ∧ t' < q ∧
      w.IsMaximal ∧ q.Prime ∧ t.Prime ∧ t'.Prime ∧ (q : Zb) ∈ w ∧ Dec w ≤ Gal c.N ∧
      orderOf (q : ZMod t) = m ∧ orderOf (q : ZMod t') = m' ∧
      m'.factorial * (t * t' * (hh m m' k + 1)) + 1 < q ∧
      IsDepthZeroSupercuspidalType A' w t θ ∧ IsDepthZeroSupercuspidalType B' w t θ ∧ IsDepthZeroSupercuspidalType C' w t' θ' ∧
      (∀ P ∈ W, ∀ e ϑ, e.Prime → e ≤ b → IsDepthZeroSupercuspidalType A P e ϑ → IsDepthZeroSupercuspidalType A' P e ϑ) ∧
      (∀ P ∈ W, ∀ e ϑ, e.Prime → e ≤ b → IsDepthZeroSupercuspidalType B P e ϑ → IsDepthZeroSupercuspidalType B' P e ϑ) ∧
      (∀ P ∈ W, ∀ e ϑ, e.Prime → e ≤ b → IsDepthZeroSupercuspidalType C P e ϑ → IsDepthZeroSupercuspidalType C' P e ϑ) ∧
      (PT B C → PT B' C') ∧ (PT A' C' → PT A C) := by
  have big := ok.big; have bZ := st.bZ
  have hm := ok.pm
  have m3 := hm.pm.two_le; have m2 := hm.m2; have mlt := hm.lt
  have m0 := hm.pm.pos; have m0' := hm.pm'.pos; have k0 := hm.pk.pos
  obtain ⟨t, ht, hs, Pt, hPt, htP⟩ := exists_lt_splitsCompletelyPrime ok.fN ok.gN (b ^ (m * m * m' * k) + b)
  obtain ⟨t', ht', hs', Pt', hPt', htP'⟩ := exists_lt_splitsCompletelyPrime ok.fN ok.gN (t + b ^ (m * m * m' * k) + b)
  haveI : Fact t.Prime := ⟨hs.1⟩
  haveI : Fact t'.Prime := ⟨hs'.1⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota t
  obtain ⟨ι'⟩ := CellEstimates.HeckeCongruences.exists_iota t'
  have hbt : b < t := by omega
  have hbt' : b < t' := by omega
  have htt : t < t' := by omega
  have Jt : b ^ (m * m * m' * k) < t := by omega
  have Jt' : b ^ (m * m * m' * k) < t' := by omega
  have ZJ : c.Z ^ (m * m * m' * k) ≤ b ^ (m * m * m' * k) := Nat.pow_le_pow_left bZ _
  have spl := ok.spl hs
  have spl' := ok.spl hs'
  have P0 : c.P0 ∈ D ∪ W := .inl ok.P0D
  have s1 := ok.dg.1.spl c.P0 ok.P0D
  have fA := st.fA ok hbt; have fB := st.fB ok hbt; have fC := st.fC ok hbt; have fC' := st.fC ok hbt'
  have l0 := st.not_mem ok hs.1 hbt P0
  have l0' := st.not_mem ok hs'.1 hbt' P0
  obtain ⟨rA, aA, sA, cA⟩ := gal1 hy ι st.fa.rg spl s1 (sc_D hy fA m0 _ P0) l0
  obtain ⟨rB, aB, sB, cB⟩ := gal1 hy ι st.fb.rg spl s1 (sc_D hy fB m0 _ P0) l0
  obtain ⟨rC, aC, sC, cC⟩ := gal1 hy ι' st.fc.rg spl' s1 (sc_D hy fC' m0' _ P0) l0'
  have cgC : CongruentForms ι C C := congruentForms_refl hy ι st.fc.rg spl s1 (sc_D hy fC m0' _ P0) l0
  have kD1 : ∀ P ∈ D ∪ W, ((1 : ℕ) : Zb) ∉ P := fun P h z =>
    (st.small ok h).1.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using z))
  have hlk1 : ¬ t ∣ m ^ 0 * 1 := by
    simp only [pow_zero, one_mul]; exact fun h => (Fact.out : t.Prime).one_lt.ne' (Nat.dvd_one.1 h)
  have hlkC : ¬ t' ∣ m ^ 2 * k := fun h => by
    rcases (Nat.Prime.dvd_mul Fact.out).1 h with h | h
    · have := Nat.le_of_dvd hm.pm.pos (Nat.Prime.dvd_of_dvd_pow Fact.out h)
      have : m ≤ 4 * m ^ 2 * m' := by nlinarith
      omega
    · have := Nat.le_of_dvd hm.pk.pos h; omega
  have bm := ok.factorial_bound_le
  obtain ⟨ϑA, itA⟩ := st.sa
  obtain ⟨ϑB, itB⟩ := st.sb
  obtain ⟨ϑC, itC⟩ := st.sc
  have sZ := ok.sp.2.2; have sZ' := ok.sp'.2.2
  obtain ⟨tA, iA, i0A, irA, bA⟩ := localData_at_large_split_prime hy (n := m) (mm := m) (kk := 1) (a := 0) hm.pm hm.pm hm.m2 le_rfl
    (.inl rfl) odd_one (by omega) (by omega) (by norm_num) (fun h => absurd h (by norm_num)) hlk1 (by omega)
    (by omega) spl (st.dg ok hbt) kD1 fA aA sA P0 ok.sp.1 ok.sp.2.1 (by omega) itA
  obtain ⟨tB, iB, i0B, irB, bB⟩ := localData_at_large_split_prime hy (n := m) (mm := m) (kk := 1) (a := 0) hm.pm hm.pm hm.m2 le_rfl
    (.inl rfl) odd_one (by omega) (by omega) (by norm_num) (fun h => absurd h (by norm_num)) hlk1 (by omega)
    (by omega) spl (st.dg ok hbt) kD1 fB aB sB P0 ok.sp.1 ok.sp.2.1 (by omega) itB
  obtain ⟨tC, iC, i0C, irC, bC⟩ := localData_at_large_split_prime hy (n := m') (mm := m) (kk := k) (a := 2) hm.pm' hm.pm hm.m2 mlt.le
    (.inr hm.pk) (hm.pk.odd_of_ne_two hm.k2) hm.km hm.km' le_rfl (fun _ => by omega) hlkC (by omega)
    (by show m'.factorial * (hh m m' k + 1) + 1 < t'; omega) spl' (st.dg ok hbt') (st.kD ok) fC' aC sC P0
    ok.sp'.1 ok.sp'.2.1 (by omega) itC
  obtain ⟨w, q, φ, wm, qp, qw, dw, fr, bq, tq, o1, o2, ⟨xA, cpA⟩, ⟨xB, cpB⟩, ⟨xC, cpC⟩⟩ :=
    exists_step_place ok st hs hs' hPt htP hPt' htP' hbt htt aA sA cA aB sB cB aC sC cC iA iB iC tA tB tC bA bB bC
  have dwK := dw.trans ok.le_N
  have hqt : t < q := by omega
  obtain ⟨θ, hθ⟩ := AutomorphyLiftingStatement.tameExists w q t wm qp Fact.out (by omega) qw
  obtain ⟨θ', hθ'⟩ := AutomorphyLiftingStatement.tameExists w q t' wm qp Fact.out (by omega) qw
  have tm := tameType_of_tame dwK Fact.out hθ
  have tm' := tameType_of_tame dwK Fact.out hθ'
  have qqw : GaloisComparison.qq K w = q := qq_eq_of_dec_le_gal wm qp qw dwK
  have wD : w ∉ D ∪ W := fun z => st.not_mem ok qp (by omega) z qw
  have tw : (t : Zb) ∉ w := fun z => by have := prime_unique wm.ne_top Fact.out qp z qw; omega
  have tw' : (t' : Zb) ∉ w := fun z => by have := prime_unique wm.ne_top Fact.out qp z qw; omega
  have jA : m * m * 1 ≤ m * m * m' * k := by
    rw [mul_one, mul_assoc (m * m)]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos m0' k0)
  have jC : m' * m * k ≤ m * m * m' * k := by
    have : m' * m * k * 1 ≤ m' * m * k * m := Nat.mul_le_mul_left _ m0
    calc m' * m * k = m' * m * k * 1 := by ring
      _ ≤ m' * m * k * m := this
      _ = m * m * m' * k := by ring
  obtain ⟨A', rA₂, rgA, apA, aA₂, sA₂, isoA, tyA, kpA, sphA⟩ := kw1 hy (n := m) (mm := m) (kk := 1) (a := 0)
    hm.pm hm.pm hm.m2 le_rfl (.inl rfl) odd_one (by omega) (by omega) (by norm_num) (fun h => absurd h (by norm_num))
    (by show KwC hy m m 1 0 < t; omega) spl (st.dg ok hbt) kD1
    (fun P h => st.nq ok (by positivity) jA Jt h) fA aA sA i0A irA wm wD tw dwK fr (by rw [qqw]; exact o1) cpA tm
  obtain ⟨B', rB₂, rgB, apB, aB₂, sB₂, isoB, tyB, kpB, sphB⟩ := kw1 hy (n := m) (mm := m) (kk := 1) (a := 0)
    hm.pm hm.pm hm.m2 le_rfl (.inl rfl) odd_one (by omega) (by omega) (by norm_num) (fun h => absurd h (by norm_num))
    (by show KwC hy m m 1 0 < t; omega) spl (st.dg ok hbt) kD1
    (fun P h => st.nq ok (by positivity) jA Jt h) fB aB sB i0B irB wm wD tw dwK fr (by rw [qqw]; exact o1) cpB tm
  obtain ⟨C', rC₂, rgC, apC, aC₂, sC₂, isoC, tyC, kpC, sphC⟩ := kw1 hy (n := m') (mm := m) (kk := k) (a := 2)
    hm.pm' hm.pm hm.m2 mlt.le (.inr hm.pk) (hm.pk.odd_of_ne_two hm.k2) hm.km hm.km' le_rfl (fun _ => by omega)
    (by show KwC hy m' m k 2 < t'; omega) spl' (st.dg ok hbt') (st.kD ok)
    (fun P h => st.nq ok (by positivity) jC Jt' h) fC' aC sC i0C irC wm wD tw' dwK fr (by rw [qqw]; exact o2) cpC tm'
  have st' := newSt ok st wm qp qw dw hbt hbt' hqt.le tq.le Fact.out Fact.out rgA (by simpa using apA) tyA kpA sphA
    rgB (by simpa using apB) tyB kpB sphB rgC apC tyC kpC sphC
  have dvt := st.dvW ok wm qp qw dw hbt tw
  have dvt' := st.dvW ok wm qp qw dw hbt' tw'
  have dj := st.disjoint_union_orbit₂ ok wm qp qw dw (by omega)
  have hZt : c.Z < t := by omega
  have hZt' : c.Z < t' := by omega
  have hJt : c.Z ^ (m * m * m' * k) < t := by omega
  have hJt' : c.Z ^ (m * m * m' * k) < t' := by omega
  have sW : W ⊆ W ∪ Orb K w := Set.subset_union_left
  have e1 : W ∪ Orb K w ∪ W ∪ W ∪ W = W ∪ Orb K w := u4 le_rfl sW sW sW (.inl le_rfl)
  have e2 : W ∪ Orb K w ∪ (W ∪ Orb K w) ∪ (W ∪ Orb K w) ∪ W = W ∪ Orb K w := u4 le_rfl le_rfl le_rfl sW (.inl le_rfl)
  have e3 : W ∪ (W ∪ Orb K w) ∪ W ∪ W = W ∪ Orb K w := u4 sW le_rfl sW sW (.inr (.inl le_rfl))
  have e4 : W ∪ Orb K w ∪ (W ∪ Orb K w) ∪ W ∪ (W ∪ Orb K w) = W ∪ Orb K w := u4 le_rfl le_rfl sW le_rfl (.inl le_rfl)
  have sB' := sc_D hy st'.fb m0 _ (.inl ok.P0D)
  have sA' := sc_D hy st'.fa m0 _ (.inl ok.P0D)
  have f1 : PT B C → PT B' C := mvS ok hs hZt hJt st'.fb st.fb st.fc st.fc st'.db st.db st.dc st.dc
    (by rw [e1]; exact dvt) (by rw [e1]; exact dj) ⟨rB₂, rB, aB₂, aB, sB₂, sB, iso_symm isoB⟩ cgC
  have f2 : PT B' C → PT B' C' := mvS ok hs' hZt' hJt' st'.fb st'.fb st'.fc st.fc st'.db st'.db st'.dc st.dc
    (by rw [e2]; exact dvt') (by rw [e2]; exact dj)
    (congruentForms_refl hy ι' rgB spl' s1 sB' (st.not_mem ok hs'.1 hbt' P0)) ⟨rC₂, rC, aC₂, aC, sC₂, sC, iso_symm isoC⟩
  have g1 : PT A' C → PT A C := mvS ok hs hZt hJt st.fa st'.fa st.fc st.fc st.da st'.da st.dc st.dc
    (by rw [e3]; exact dvt) (by rw [e3]; exact dj) ⟨rA, rA₂, aA, aA₂, sA, sA₂, isoA⟩ cgC
  have g2 : PT A' C' → PT A' C := mvS ok hs' hZt' hJt' st'.fa st'.fa st.fc st'.fc st'.da st'.da st.dc st'.dc
    (by rw [e4]; exact dvt') (by rw [e4]; exact dj)
    (congruentForms_refl hy ι' rgA spl' s1 sA' (st.not_mem ok hs'.1 hbt' P0)) ⟨rC, rC₂, aC, aC₂, sC, sC₂, isoC⟩
  have nd : ∀ {l e : ℕ}, b < l → e.Prime → e ≤ b → ¬ l ∣ e := fun hl pe eb d => by
    have := Nat.le_of_dvd pe.pos d; omega
  exact ⟨A', B', C', w, q, t, t', θ, θ', st', hbt, hbt', by omega, hqt, tq, wm, qp, hs.1, hs'.1, qw, dw, o1, o2, bq,
    tyA, tyB, tyC, fun P h e ϑ pe eb it => kpA P (.inr h) e ϑ (nd hbt pe eb) it,
    fun P h e ϑ pe eb it => kpB P (.inr h) e ϑ (nd hbt pe eb) it,
    fun P h e ϑ pe eb it => kpC P (.inr h) e ϑ (nd hbt' pe eb) it, fun h => f2 (f1 h), fun h => g1 (g2 h)⟩

end

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

structure Three (c : Cx) (k : ℕ) {m m' : ℕ} {K : Fld} [NumberField K] (D : Set (Ideal Zb)) (A B : Cusp K (Fin m))
    (C : Cusp K (Fin m')) (w : Fin 3 → Ideal Zb) (q t t' : Fin 3 → ℕ) (θ θ' : Fin 3 → G → ℂˣ) (b : ℕ) : Prop where
  st : ThreeTypedFormsState c k D A B C (∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2)) b
  wm : ∀ i, (w i).IsMaximal
  qp : ∀ i, (q i).Prime
  tp : ∀ i, (t i).Prime
  tp' : ∀ i, (t' i).Prime
  qw : ∀ i, (q i : Zb) ∈ w i
  dw : ∀ i, Dec (w i) ≤ Gal c.N
  o1 : ∀ i, orderOf (q i : ZMod (t i)) = m
  o2 : ∀ i, orderOf (q i : ZMod (t' i)) = m'
  bq : ∀ i, m'.factorial * (t i * t' i * (hh m m' k + 1)) + 1 < q i
  zt : ∀ i, c.Z < t i ∧ c.Z < t' i ∧ t i ≠ t' i ∧ t i < q i ∧ t' i < q i ∧ q i ≤ b
  ord : q 0 < t 1 ∧ q 0 < t' 1 ∧ q 1 < t 2 ∧ q 1 < t' 2
  tyA : ∀ i, IsDepthZeroSupercuspidalType A (w i) (t i) (θ i)
  tyB : ∀ i, IsDepthZeroSupercuspidalType B (w i) (t i) (θ i)
  tyC : ∀ i, IsDepthZeroSupercuspidalType C (w i) (t' i) (θ' i)

theorem f3 {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i, p i := by
  intro i; fin_cases i; exacts [h0, h1, h2]

theorem mem_orb (K : Fld) (w : Ideal Zb) : w ∈ Orb K w := ⟨1, one_mem _, (one_smul G w).symm⟩

section
variable {hy : Hy} {m m' k : ℕ} {K : Fld} [NumberField K] {D : Set (Ideal Zb)} {c : Cx}

theorem three (ok : Ok hy m m' k K D c) {πa πb : Cusp K (Fin m)} {π' : Cusp K (Fin m')}
    (st : ThreeTypedFormsState c k D πa πb π' ∅ c.Z) :
    ∃ (A B : Cusp K (Fin m)) (C : Cusp K (Fin m')) (w : Fin 3 → Ideal Zb) (q t t' : Fin 3 → ℕ)
      (θ θ' : Fin 3 → G → ℂˣ) (b : ℕ), Three c k D A B C w q t t' θ θ' b ∧
      (PT πb π' → PT B C) ∧ (PT A C → PT πa π') := by
  obtain ⟨A₁, B₁, C₁, w₁, q₁, t₁, u₁, θ₁, η₁, s₁, b₁, c₁, d₁, e₁, f₁, wm₁, qp₁, tp₁, up₁, qw₁, dw₁, o₁, p₁, g₁,
    A₁t, B₁t, C₁t, -, -, -, F₁, G₁⟩ := step ok st
  obtain ⟨A₂, B₂, C₂, w₂, q₂, t₂, u₂, θ₂, η₂, s₂, b₂, c₂, d₂, e₂, f₂, wm₂, qp₂, tp₂, up₂, qw₂, dw₂, o₂, p₂, g₂,
    A₂t, B₂t, C₂t, kA₂, kB₂, kC₂, F₂, G₂⟩ := step ok s₁
  obtain ⟨A₃, B₃, C₃, w₃, q₃, t₃, u₃, θ₃, η₃, s₃, b₃, c₃, d₃, e₃, f₃, wm₃, qp₃, tp₃, up₃, qw₃, dw₃, o₃, p₃, g₃,
    A₃t, B₃t, C₃t, kA₃, kB₃, kC₃, F₃, G₃⟩ := step ok s₂
  have bZ := st.bZ
  have m1 : w₁ ∈ ∅ ∪ Orb K w₁ := .inr (mem_orb K w₁)
  have m1' : w₁ ∈ ∅ ∪ Orb K w₁ ∪ Orb K w₂ := .inl m1
  have m2 : w₂ ∈ ∅ ∪ Orb K w₁ ∪ Orb K w₂ := .inr (mem_orb K w₂)
  have z1 : c.Z < t₁ ∧ c.Z < u₁ ∧ t₁ ≠ u₁ ∧ t₁ < q₁ ∧ u₁ < q₁ ∧ q₁ ≤ q₃ := ⟨by omega, by omega, d₁, e₁, f₁, by omega⟩
  have z2 : c.Z < t₂ ∧ c.Z < u₂ ∧ t₂ ≠ u₂ ∧ t₂ < q₂ ∧ u₂ < q₂ ∧ q₂ ≤ q₃ := ⟨by omega, by omega, d₂, e₂, f₂, by omega⟩
  have z3 : c.Z < t₃ ∧ c.Z < u₃ ∧ t₃ ≠ u₃ ∧ t₃ < q₃ ∧ u₃ < q₃ ∧ q₃ ≤ q₃ := ⟨by omega, by omega, d₃, e₃, f₃, le_rfl⟩
  have a1 : IsDepthZeroSupercuspidalType A₃ w₁ t₁ θ₁ := kA₃ _ m1' _ _ tp₁ (by omega) (kA₂ _ m1 _ _ tp₁ (by omega) A₁t)
  have a2 : IsDepthZeroSupercuspidalType A₃ w₂ t₂ θ₂ := kA₃ _ m2 _ _ tp₂ (by omega) A₂t
  have bb1 : IsDepthZeroSupercuspidalType B₃ w₁ t₁ θ₁ := kB₃ _ m1' _ _ tp₁ (by omega) (kB₂ _ m1 _ _ tp₁ (by omega) B₁t)
  have bb2 : IsDepthZeroSupercuspidalType B₃ w₂ t₂ θ₂ := kB₃ _ m2 _ _ tp₂ (by omega) B₂t
  have cc1 : IsDepthZeroSupercuspidalType C₃ w₁ u₁ η₁ := kC₃ _ m1' _ _ up₁ (by omega) (kC₂ _ m1 _ _ up₁ (by omega) C₁t)
  have cc2 : IsDepthZeroSupercuspidalType C₃ w₂ u₂ η₂ := kC₃ _ m2 _ _ up₂ (by omega) C₂t
  exact ⟨A₃, B₃, C₃, ![w₁, w₂, w₃], ![q₁, q₂, q₃], ![t₁, t₂, t₃], ![u₁, u₂, u₃], ![θ₁, θ₂, θ₃],
    ![η₁, η₂, η₃], q₃, ⟨s₃, f3 wm₁ wm₂ wm₃, f3 qp₁ qp₂ qp₃, f3 tp₁ tp₂ tp₃, f3 up₁ up₂ up₃, f3 qw₁ qw₂ qw₃,
    f3 dw₁ dw₂ dw₃, f3 o₁ o₂ o₃, f3 p₁ p₂ p₃, f3 g₁ g₂ g₃, f3 z1 z2 z3,
    ⟨show q₁ < t₂ by omega, show q₁ < u₂ by omega, show q₂ < t₃ by omega, show q₂ < u₃ by omega⟩,
    f3 a1 a2 A₃t, f3 bb1 bb2 B₃t, f3 cc1 cc2 C₃t⟩, fun h => F₃ (F₂ (F₁ h)), fun h => G₁ (G₂ (G₃ h))⟩

end

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

section up
variable {hy : Hy} {n : ℕ} {K E : Fld} [NumberField K] [NumberField E] {π : Cusp K (Fin n)}
  {π' : Cusp E (Fin n)}

theorem isType_baseChange_of_split (hy : Hy) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    {P : Ideal Zb} (hP : P.IsMaximal) (lo : loc K P ≤ Gal E) {e : ℕ} {ϑ : G → ℂˣ} (it : IsDepthZeroSupercuspidalType π P e ϑ) :
    IsDepthZeroSupercuspidalType π' P e ϑ := by
  have kL := mh1.le_of_fieldTower₃ twr
  have hq : GaloisComparison.qq E P = GaloisComparison.qq K P := mh1.residueCard_eq_of_split₂ kL hP lo
  have ie := mh1.inertia_inf_gal_eq_of_decomposition_le kL lo
  have tm : Tm E P e ϑ := by
    have := it.1
    unfold Tm at this ⊢
    rw [ie]
    exact this
  exact (((hy.up n K E π π' fd twr u u' bc).2.2.2.2.2.2 P).2.2.2.2.2.2.2.1 e ϑ it).1 tm (by rw [hq]; exact it.2.2.1)

theorem tempered_of_baseChange (hy : Hy) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (it : IsDepthZeroSupercuspidalType π P e ϑ) (kl : TypeTrivialOver E P e ϑ) : IsTemperedSpherical π' P :=
  (((hy.up n K E π π' fd twr u u' bc).2.2.2.2.2.2 P).2.2.2.2.2.2.2.1 e ϑ it).2 kl.1 kl.2

theorem upSph (hy : Hy) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    {P : Ideal Zb} (h : Sph π P) : Sph π' P :=
  ((hy.up n K E π π' fd twr u u' bc).2.2.2.2.2.2 P).2.1 h

theorem dnSph (hy : Hy) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    {P : Ideal Zb} (lo : loc K P ≤ Gal E) (h : Sph π' P) : Sph π P :=
  (((hy.up n K E π π' fd twr u u' bc).2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 lo).1 h

theorem inDefiniteUnitaryRange_baseChange (hy : Hy) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    (rg : Rg π) : Rg π' :=
  (hy.up n K E π π' fd twr u u' bc).2.2.2.2.1 rg

theorem ap_baseChange (hy : Hy) (fd : Fd K) (twr : FieldTower₃ K E) (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    {a : ℕ} (h : HasArithmeticProgressionWeights π a) : HasArithmeticProgressionWeights π' a :=
  ((hy.up n K E π π' fd twr u u' bc).2.2.2.2.2.1 a).1 h

end up

theorem w0_of (hy : Hy) {n : ℕ} {K : Fld} [NumberField K] {π : Cusp K (Fin n)} (rg : Rg π) (ap : HasArithmeticProgressionWeights π 1) : W0 π := by
  have n0 : 0 < n := by have := rg.one; omega
  exact ((hy.lo n K π ⊥ n0 rg.fd rg.conjSelfDual₂.1).1).2 ⟨rg.conjSelfDual₂, ap⟩

theorem ap_of (hy : Hy) {n : ℕ} {K : Fld} [NumberField K] {π : Cusp K (Fin n)} (fd : Fd K) (n0 : 0 < n)
    (h : W0 π) : HasArithmeticProgressionWeights π 1 :=
  (((hy.lo n K π ⊥ n0 fd h.1.1).1).1 h).2

theorem act_symm {n : ℕ} {K : Fld} [NumberField K] {σ : ℂ ≃+* ℂ} {π π' : Cusp K (Fin n)} (h : Act σ π π') :
    Act σ.symm π' π := fun P hP => ⟨(h P hP).1.symm, fun s => by
  rw [(h P hP).2 ((h P hP).1.2 s), Polynomial.map_map]
  have : (σ.symm.toRingHom.comp σ.toRingHom) = RingHom.id ℂ := by ext x; simp
  rw [this, Polynomial.map_id]⟩

theorem spl_smul {K : Fld} (hK : CM (kp K) K) {g : G} (hg : g ∈ Gal (kp K)) {Q : Ideal Zb}
    (h : Dec Q ≤ Gal K) : Spl K (g • Q) := fun x hx => by
  have := h (mem_Dec_smul.1 hx.1)
  simpa [mul_assoc] using mh1.conj_mem_gal_of_cm_kp hK hg this

theorem inDefiniteUnitaryRangeOdd_of_isWeightZeroTypedForm (hy : Hy) {n : ℕ} {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
    {θ : Ideal Zb → G → ℂˣ} {π : Cusp K (Fin n)} (on : Odd n) (n1 : 1 < n) (fd : Fd K)
    (dT : ∀ P ∈ T, Dec P ≤ Gal K) (h : IsWeightZeroTypedForm T t θ π) : Rg π := by
  have n0 : 0 < n := by omega
  have lo := hy.lo n K π ⊥ n0 fd h.1.1.1
  have ap : HasArithmeticProgressionWeights π 1 := ((lo.1).1 h.1).2
  refine ⟨on, n1, fd, h.1.1, lo.2.1 1 one_pos on ap, fun P hP => ?_⟩
  by_cases o : GreenbergWilesCohomology.Out (kp K) T P
  · exact .inr (h.2.1 P hP o)
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out o
    exact .inl (spl_smul fd.1 hg (dT Q hQ))

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

theorem irreducible_tensor_of_coprime_types (hy : Hy) {K E : Fld} [NumberField K] {m m' : ℕ} {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}
    {B : Cusp K (Fin m)} {C : Cusp K (Fin m')} {rB : Rep m (Ol l)} {rC : Rep m' (Ol l)} {D : Set (Ideal Zb)}
    {w : Ideal Zb} {t t' : ℕ} {θ θ' : G → ℂˣ} (rgB : Rg B) (rgC : Rg C) (aB : IsAttachedIntegerExponent B ι (hf m) rB)
    (aC : IsAttachedIntegerExponent C ι (hf m') rC) (sB : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rB)) (sC : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rC))
    (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (scB : ∀ P ∈ D, IsSupercuspidalAt₂ B P) (scC : ∀ P ∈ D, IsSupercuspidalAt₂ C P) (wm : w.IsMaximal)
    (lw : (l : Zb) ∉ w) (tB : IsDepthZeroSupercuspidalType B w t θ) (tC : IsDepthZeroSupercuspidalType C w t' θ') (cop : t.Coprime t') (cpm : m.Coprime m')
    (pt : PT B C) (hE : loc K w ≤ Gal E) : Irr (Gal E) (gen (tn rB rC)) := by
  have m0 : 0 < m := by have := rgB.one; omega
  have m0' : 0 < m' := by have := rgC.one; omega
  obtain ⟨A, ⟨csdA, wtA, -⟩, -⟩ := pt
  have itA := (hy.lg m m' K B C A w rgB.fd rgB.conjSelfDual₂.1 rgC.conjSelfDual₂.1 csdA.1 wtA).2.2.2 t θ t' θ' cop cpm tB tC
  have iB := mt2.inertialType_of_potentiallyPrincipalSeries hy.gt rgB aB sB dv two scB wm lw tB.2.2.2
  have iC := mt2.inertialType_of_potentiallyPrincipalSeries hy.gt rgC aC sC dv two scC wm lw tC.2.2.2
  have rel := mt1.orb_rel (H := Ine w ⊓ Gal K) (fun g hg => tB.1.2.2.1 g hg) (fun g hg => tC.1.2.2.1 g hg)
    tB.2.2.1 tC.2.2.1 cpm m0 m0'
  obtain ⟨χ, Y, e1, e2⟩ := mt1.inertialType_tensor iB iC
  obtain ⟨χ', a, b⟩ := mh1.rel_fin _ χ _ (e1 ▸ rel)
  have iT : InT ι K w (tn rB rC) (charPowerOrbit (m * m') (GaloisComparison.qq K w) (θ * θ')) := ⟨χ', Y, a, fun g hg => by
    rw [e2 g hg]; congr 1; exact funext fun j => b j g hg⟩
  exact irr_mono hE (hy.tyirr l (m * m') (t * t') K ι (tn rB rC) w (θ * θ') inferInstance wm
    (mt1.isRep_tensor₂ (aB.1.mono inf_le_right) (aC.1.mono inf_le_right)) itA.1 itA.2.1 itA.2.2.1 iT).1

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

def ix3 (q : Fin 3 → ℕ) (P : Ideal Zb) : Fin 3 :=
  if (q 0 : Zb) ∈ P then 0 else if (q 1 : Zb) ∈ P then 1 else 2

theorem ix3_eq_of_mem {q : Fin 3 → ℕ} (hq : ∀ i, (q i).Prime) (inj : ∀ i j, q i = q j → i = j) {P : Ideal Zb}
    (hP : P.IsMaximal) {i : Fin 3} (h : (q i : Zb) ∈ P) : ix3 q P = i := by
  have ne : ∀ j, j ≠ i → (q j : Zb) ∉ P := fun j hj z => hj (inj j i (prime_unique hP.ne_top (hq j) (hq i) z h))
  fin_cases i
  · change (q 0 : Zb) ∈ P at h; simp [ix3, h]
  · change (q 1 : Zb) ∈ P at h; have := ne 0 (by decide); simp [ix3, h, this]
  · have := ne 0 (by decide); have := ne 1 (by decide); simp_all [ix3]

def conjugatingElement (K : Fld) (w : Fin 3 → Ideal Zb) (q : Fin 3 → ℕ) (P : Ideal Zb) : G :=
  if h : Same (kp K) (w (ix3 q P)) P then Classical.choose h else 1

theorem gsel_mem_and_eq_smul {K : Fld} {w : Fin 3 → Ideal Zb} {q : Fin 3 → ℕ} {P : Ideal Zb} (h : P ∈ Orb K (w (ix3 q P))) :
    conjugatingElement K w q P ∈ Gal (kp K) ∧ P = conjugatingElement K w q P • w (ix3 q P) := by
  have e : conjugatingElement K w q P = Classical.choose h := dif_pos h
  rw [e]; exact Classical.choose_spec h

def thT (K : Fld) (w : Fin 3 → Ideal Zb) (q : Fin 3 → ℕ) (θ : Fin 3 → G → ℂˣ) (P : Ideal Zb) : G → ℂˣ :=
  fun x => θ (ix3 q P) ((conjugatingElement K w q P)⁻¹ * x * conjugatingElement K w q P) ^ (if conjugatingElement K w q P ∈ Gal K then 1 else -1 : ℤ)

theorem isDepthZeroSupercuspidalType_of_mem_orbit (hy : Hy) {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (rg : Rg π)
    {w : Fin 3 → Ideal Zb} {q s : Fin 3 → ℕ} {θ : Fin 3 → G → ℂˣ} (h : ∀ i, IsDepthZeroSupercuspidalType π (w i) (s i) (θ i))
    {P : Ideal Zb} (hP : P ∈ Orb K (w (ix3 q P))) : IsDepthZeroSupercuspidalType π P (s (ix3 q P)) (thT K w q θ P) := by
  obtain ⟨hg, e⟩ := gsel_mem_and_eq_smul hP
  have := isDepthZeroSupercuspidalType_smul₂ hy rg hg (h (ix3 q P))
  rw [← e] at this
  exact this

section
variable {hy : Hy} {m m' k : ℕ} {K : Fld} [NumberField K] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {C : Cusp K (Fin m')} {w : Fin 3 → Ideal Zb} {q t t' : Fin 3 → ℕ}
  {θ θ' : Fin 3 → G → ℂˣ} {b : ℕ}

theorem Three.inj (th : Three c k D A B C w q t t' θ θ' b) : ∀ i j, q i = q j → i = j := by
  have z := th.zt; have o := th.ord
  have a0 := z 0; have a1 := z 1; have a2 := z 2
  intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

theorem Three.orb (th : Three c k D A B C w q t t' θ θ' b) {P : Ideal Zb}
    (h : P ∈ ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2)) : P ∈ Orb K (w (ix3 q P)) := by
  have key : ∀ i, P ∈ Orb K (w i) → P ∈ Orb K (w (ix3 q P)) := fun i hi => by
    obtain ⟨g, hg, rfl⟩ := hi
    rw [ix3_eq_of_mem th.qp th.inj (max_smul' g (th.wm i)) (mh1.nat_mem_smul.2 (th.qw i))]
    exact ⟨g, hg, rfl⟩
  rcases h with ((h | h) | h) | h
  · exact absurd h (Set.notMem_empty _)
  · exact key 0 h
  · exact key 1 h
  · exact key 2 h

theorem Three.q_mod (ok : Ok hy m m' k K D c) (th : Three c k D A B C w q t t' θ θ' b) (i : Fin 3) :
    q i ≡ 1 [MOD 4 * m ^ 2] := by
  haveI : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have big := ok.big
  have z := th.zt i
  have hm := ok.pm
  have n4 : 0 < 4 * m ^ 2 * m' := Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hm.pm.pos 2)) hm.pm'.pos
  have := qq_modEq_one_of_loc_le_gal_cyc (F := ⊥) (n := 4 * m ^ 2 * m') (th.wm i) (nat_not_mem (th.wm i) (th.qp i) (th.qw i) n4 (by omega))
    fun g hg => Gal_anti ok.cN (th.dw i hg.1)
  rw [qq_eq_of_dec_le_gal (th.wm i) (th.qp i) (th.qw i) (fun g _ => Gal_bot g)] at this
  exact Nat.ModEq.of_mul_right m' this

theorem Three.far (th : Three c k D A B C w q t t' θ θ' b) : Far (w 0) (w 1) := fun p hp a z => by
  have e0 := prime_unique (th.wm 0).ne_top hp (th.qp 0) a (th.qw 0)
  have e1 := prime_unique (th.wm 1).ne_top hp (th.qp 1) z (th.qw 1)
  exact absurd (th.inj 0 1 (e0.symm.trans e1)) (by decide)

end

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

section
variable {hy : Hy} {m m' k : ℕ} {K : Fld} [NumberField K] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {C : Cusp K (Fin m')} {w : Fin 3 → Ideal Zb} {q t t' : Fin 3 → ℕ}
  {θ θ' : Fin 3 → G → ℂˣ} {b : ℕ}

theorem Three.wmem (th : Three c k D A B C w q t t' θ θ' b) (i : Fin 3) :
    w i ∈ ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2) := by
  fin_cases i
  · exact .inl (.inl (.inr (mem_orb K _)))
  · exact .inl (.inr (mem_orb K _))
  · exact .inr (mem_orb K _)

theorem chainE (ok : Ok hy m m' k K D c) (th : Three c k D A B C w q t t' θ θ' b)
    {xa xb : Cusp c.E (Fin m)} {y : Cusp c.E (Fin m')} {T : Finset (Ideal Zb)}
    (reps : GreenbergWilesCohomology.Reps (kp c.E) T) (hT : ∀ P ∈ T, P ∈ ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2))
    (hT' : ∀ P ∈ ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2), ¬ GreenbergWilesCohomology.Out (kp c.E) T P)
    (ia : IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) xa) (ib : IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) xb)
    (rgy : Rg y) (apy : HasArithmeticProgressionWeights y (m ^ 2 * k)) (sy : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp c.E) T P → Sph y P)
    (ty : ∀ P ∈ T, IsDepthZeroSupercuspidalType y P (t' (ix3 q P)) (thT K w q θ' P)) : PT xb y → PT xa y := by
  have big := ok.big
  have hm := ok.pm
  have m0 := hm.pm.pos
  have fdE := ok.fdE
  have dT : ∀ P ∈ T, Dec P ≤ Gal c.E := fun P h => (th.st.wm P (hT P h)).2.1.trans (Gal_anti ok.EN)
  have zt := th.zt; have o := th.ord
  have a0 := zt 0; have a1 := zt 1; have a2 := zt 2
  have sur : ∀ i, ∃ P ∈ T, ix3 q P = i := fun i => by
    obtain ⟨Q, hQ, g, hg, e⟩ := mh1.not_out (hT' _ (th.wmem i))
    have h1 : (q i : Zb) ∈ g • Q := by rw [← e]; exact th.qw i
    exact ⟨Q, hQ, ix3_eq_of_mem th.qp th.inj (reps.1 Q hQ) (mh1.nat_mem_smul.1 h1)⟩
  have mem : ∀ P ∈ T, (q (ix3 q P) : Zb) ∈ P ∧ Dec P ≤ Gal c.E := fun P h => by
    obtain ⟨g, -, e⟩ := th.orb (hT P h)
    have h1 : (q (ix3 q P) : Zb) ∈ g • w (ix3 q P) := mh1.nat_mem_smul.2 (th.qw _)
    rw [← e] at h1
    exact ⟨h1, dT P h⟩
  have ty3 : ThreeTypePlaces m m' (m' * (m ^ 2 * k)) c.E T (ix3 q) q t t' (PrimesUpTo₂ c.Z) := by
    refine ⟨reps, sur, mem, fun i => ⟨th.qp i, th.tp i, th.tp' i, by have := zt i; omega, by have := zt i; omega,
      by have := zt i; have := Nat.self_le_factorial m'
         have : m'.factorial ≤ m'.factorial * (hh m m' k + 1) := Nat.le_mul_of_pos_right _ (by omega)
         omega, th.q_mod ok i, th.bq i, not_sz (by have := zt i; omega)⟩, ?_, ?_, ?_⟩
    · rintro (i | i | i) (j | j | j) h <;> fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
    · intro p hp h
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hp⟩
      rcases h with h | h
      · show p < c.Z + 1; simp only [hh] at big; omega
      · have := ok.ram p hp h; omega
    · intro Ω a b' c' d P hP g hg
      exact Gal_anti (ok.hE Ω a b' c' d) ((th.st.wm P (hT P hP)).2.1 hg.1)
  obtain ⟨Q0, hQ0, -⟩ := sur 0
  have spQ : ∀ P ∈ T, Spl c.E P := fun P h g hg => dT P h hg.1
  obtain ⟨M, fM, hM⟩ := hy.firstAuxHypothesis m m' 1 (m ^ 2 * k) c.E y Q0 hm.pm hm.pm' (by have := hm.lt; omega) rgy apy
    (spQ Q0 hQ0) ⟨t' (ix3 q Q0), _, th.tp' _, by have := zt (ix3 q Q0); omega, (th.tp' _).ne_one, ty Q0 hQ0⟩
    one_pos (by nlinarith [hm.pk.pos])
  have qqT : ∀ P ∈ T, GaloisComparison.qq c.E P = q (ix3 q P) := fun P h =>
    qq_eq_of_dec_le_gal (reps.1 P h) (th.qp _) (mem P h).1 (dT P h)
  have chain := Classical.choose_spec (hy.cor m c.E hm.pm hm.m2 fdE) T (fun P => t (ix3 q P)) (thT K w q θ) M
    reps ⟨Q0, hQ0⟩ fM (fun P h => ⟨spQ P h, dT P h, th.tp _,
      by show CongruenceChainConstant hy c.E hm.pm hm.m2 fdE < t (ix3 q P); have := zt (ix3 q P); omega,
      by show CongruenceChainConstant hy c.E hm.pm hm.m2 fdE < GaloisComparison.qq c.E P; rw [qqT P h]; have := zt (ix3 q P); omega⟩) xa xb ia ib
  have rgI : ∀ {x : Cusp c.E (Fin m)}, IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) x → Rg x := fun h =>
    inDefiniteUnitaryRangeOdd_of_isWeightZeroTypedForm hy (hm.pm.odd_of_ne_two hm.m2) hm.pm.one_lt fdE dT h
  have back : ∀ {u v : Cusp c.E (Fin m)}, (IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) u ∧
      IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) v ∧ ((∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ), HasCongruentHeckePolynomials ι u v) ∨
        ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ M, σ z = z) ∧ Act σ u v)) → PT v y → PT u y := by
    rintro u v ⟨iu, iv, ⟨l, hl, ι, cg⟩ | ⟨σ, hσ, hact⟩⟩
    · exact hy.link l m m' k c.E ι T (ix3 q) q t t' (PrimesUpTo₂ c.Z) (thT K w q θ) (thT K w q θ') u v y hm fdE ty3
        iu iv rgy apy sy ty cg
    · exact hM v u σ.symm (fun z hz => by rw [RingEquiv.symm_apply_eq]; exact (hσ z hz).symm) (rgI iv) (rgI iu)
        (ap_of hy fdE m0 iv.1) (ap_of hy fdE m0 iu.1)
        ⟨t (ix3 q Q0), _, th.tp _, by have := zt (ix3 q Q0); omega, (th.tp _).ne_one, iv.2.2 Q0 hQ0⟩
        (act_symm hact)
  clear ib
  induction chain with
  | refl => exact id
  | tail _ hr ih => exact fun p => ih (back hr p)

end

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

section
variable {hy : Hy} {m m' k : ℕ} {K : Fld} [NumberField K] {D : Set (Ideal Zb)} {c : Cx}
  {A B : Cusp K (Fin m)} {C : Cusp K (Fin m')} {w : Fin 3 → Ideal Zb} {q t t' : Fin 3 → ℕ}
  {θ θ' : Fin 3 → G → ℂˣ} {b : ℕ}

theorem spherical_of_out (ok : Ok hy m m' k K D c) (th : Three c k D A B C w q t t' θ θ' b) {n u J : ℕ}
    {π : Cusp K (Fin n)} {x : Cusp c.E (Fin n)} (f : IsTypedIwahoriForm π u 1 (D ∪ (∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2))) ∅)
    (ux : x.Unitary) (bc : IsWeakBaseChangeOf π x)
    (dk : ∀ P ∈ D, ∃ e ϑ, e.Prime ∧ J < e ∧ e ≤ c.Z ∧ IsDepthZeroSupercuspidalType π P e ϑ ∧ TypeTrivialOver c.E P e ϑ) {T : Finset (Ideal Zb)}
    (hT' : ∀ P ∈ ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2), ¬ GreenbergWilesCohomology.Out (kp c.E) T P) :
    ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp c.E) T P → Sph x P := fun P hP o => by
  have u := f.rg.conjSelfDual₂.1
  by_cases hD : P ∈ D
  · obtain ⟨e, ϑ, -, -, -, it, kl⟩ := dk P hD
    exact (tempered_of_baseChange hy ok.fd ok.twr u ux bc it kl).1
  · have hW : P ∉ ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2) := fun h => hT' P h o
    exact upSph hy ok.fd ok.twr u ux bc (f.sph P hP (fun z => z.elim hD hW) (by simp))

theorem final (ok : Ok hy m m' k K D c) (th : Three c k D A B C w q t t' θ θ' b) : PT B C → PT A C := by
  intro pt
  have big := ok.big; have hm := ok.pm; have st := th.st
  have m0 := hm.pm.pos; have m0' := hm.pm'.pos
  have fd := ok.fd; have twr := ok.twr; have fdE := ok.fdE
  have locE : ∀ P ∈ ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2), loc K P ≤ Gal c.E := fun P h g hg =>
    Gal_anti ok.EN ((st.wm P h).2.1 hg.1)
  have w0 := th.wmem 0
  have uA := st.fa.rg.conjSelfDual₂.1; have uB := st.fb.rg.conjSelfDual₂.1; have uC := st.fc.rg.conjSelfDual₂.1
  obtain ⟨xa, uxa, bca⟩ := hy.baseChangeSupercuspidal m K c.E A (w 0) m0 fd twr uA (mh1.isSupercuspidalAt_of_depthZeroType hy.lo m0 fd uA (th.tyA 0)) (locE _ w0)
  obtain ⟨xb, uxb, bcb⟩ := hy.baseChangeSupercuspidal m K c.E B (w 0) m0 fd twr uB (mh1.isSupercuspidalAt_of_depthZeroType hy.lo m0 fd uB (th.tyB 0)) (locE _ w0)
  obtain ⟨y, uy, bcy⟩ := hy.baseChangeSupercuspidal m' K c.E C (w 0) m0' fd twr uC (mh1.isSupercuspidalAt_of_depthZeroType hy.lo m0' fd uC (th.tyC 0)) (locE _ w0)
  obtain ⟨l, hl, hsl, -⟩ := exists_lt_splitsCompletelyPrime ok.fN ok.gN b
  haveI : Fact l.Prime := ⟨hsl.1⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  have hZl : c.Z < l := by have := st.bZ; omega
  have P0 := ok.P0D
  have lP0 : (l : Zb) ∉ c.P0 := fun z => by
    obtain ⟨p, hp, hz, hpP⟩ := ok.zD _ P0
    have := prime_unique (ok.dg.1.max _ P0).ne_top hp Fact.out hpP z; omega
  have sp0 := ok.dg.1.spl _ P0
  have scB := sc_D hy st.fb m0
  have scC := sc_D hy st.fc m0'
  have wl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P := fun P hP hl' g hg => ok.spl hsl P hP hl' hg.1
  obtain ⟨rB, aB, sB, -⟩ := hy.gal l m K ι B c.P0 st.fb.rg (.inr wl) sp0 (scB _ (.inl P0)) lP0
  obtain ⟨rC, aC, sC, -⟩ := hy.gal l m' K ι C c.P0 st.fc.rg (.inr wl) sp0 (scC _ (.inl P0)) lP0
  have dgl := ok.goodPrime_of_lt hZl
  have lw0 : (l : Zb) ∉ w 0 := fun z => by
    have := prime_unique (th.wm 0).ne_top Fact.out (th.qp 0) z (th.qw 0); have := th.zt 0; omega
  have cop : (t 0).Coprime (t' 0) := (Nat.coprime_primes (th.tp 0) (th.tp' 0)).2 (th.zt 0).2.2.1
  have cpm : m.Coprime m' := (Nat.coprime_primes hm.pm hm.pm').2 (by have := hm.lt; omega)
  have irr := irreducible_tensor_of_coprime_types hy (E := c.E) st.fb.rg st.fc.rg aB aC sB sC dgl.1 dgl.2.1 (fun P h => scB P (.inl h))
    (fun P h => scC P (.inl h)) (th.wm 0) lw0 (th.tyB 0) (th.tyC 0) cop cpm pt (locE _ w0)
  have ptE : PT xb y := (hy.pbc l m m' K c.E ι B C xb y (hf m) (hf m') rB rC fd twr uB uC uxb uy bcb bcy
    aB aC irr).2 pt (fun P s1 s2 => by
      by_cases hD : P ∈ D
      · obtain ⟨e, ϑ, -, -, -, it, kl⟩ := st.db P hD
        exact .inr (.inl (tempered_of_baseChange hy fd twr uB uxb bcb it kl))
      · by_cases hW : P ∈ ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2)
        · exact .inl ⟨dnSph hy fd twr uB uxb bcb (locE P hW) s1, dnSph hy fd twr uC uy bcy (locE P hW) s2⟩
        · have hP : P.IsMaximal := s1.1
          exact .inl ⟨st.fb.sph P hP (fun z => z.elim hD hW) (by simp),
            st.fc.sph P hP (fun z => z.elim hD hW) (by simp)⟩)
  obtain ⟨B0, hB0⟩ := st.newPlaces_finite
  obtain ⟨T, reps, hT, hT'⟩ := mh1.reps_of hy.fl fdE.1.tr.1 (S := ∅ ∪ Orb K (w 0) ∪ Orb K (w 1) ∪ Orb K (w 2))
    (fun P h => ⟨(st.wm P h).1, hB0 P h⟩)
  have inDefiniteUnitaryRange₂ := inDefiniteUnitaryRange_baseChange hy fd twr uA uxa bca st.fa.rg
  have rgb := inDefiniteUnitaryRange_baseChange hy fd twr uB uxb bcb st.fb.rg
  have rgy := inDefiniteUnitaryRange_baseChange hy fd twr uC uy bcy st.fc.rg
  have tyE : ∀ {n : ℕ} {π : Cusp K (Fin n)} {x : Cusp c.E (Fin n)} {s : Fin 3 → ℕ} {η : Fin 3 → G → ℂˣ},
      Rg π → x.Unitary → IsWeakBaseChangeOf π x → (∀ i, IsDepthZeroSupercuspidalType π (w i) (s i) (η i)) →
      ∀ P ∈ T, IsDepthZeroSupercuspidalType x P (s (ix3 q P)) (thT K w q η P) := fun rg ux bc h P hP =>
    isType_baseChange_of_split hy fd twr rg.conjSelfDual₂.1 ux bc (reps.1 P hP) (locE P (hT P hP)) (isDepthZeroSupercuspidalType_of_mem_orbit hy rg h (th.orb (hT P hP)))
  have ia : IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) xa :=
    ⟨w0_of hy inDefiniteUnitaryRange₂ (ap_baseChange hy fd twr uA uxa bca st.fa.ap), spherical_of_out ok th st.fa uxa bca st.da hT',
      tyE st.fa.rg uxa bca th.tyA⟩
  have ib : IsWeightZeroTypedForm T (fun P => t (ix3 q P)) (thT K w q θ) xb :=
    ⟨w0_of hy rgb (ap_baseChange hy fd twr uB uxb bcb st.fb.ap), spherical_of_out ok th st.fb uxb bcb st.db hT',
      tyE st.fb.rg uxb bcb th.tyB⟩
  have ptA : PT xa y := chainE ok th reps hT hT' ia ib rgy (ap_baseChange hy fd twr uC uy bcy st.fc.ap)
    (spherical_of_out ok th st.fc uy bcy st.dc hT') (tyE st.fc.rg uy bcy th.tyC) ptE
  have f : ∀ j, Spl K (w j) ∧ loc K (w j) ≤ Gal c.E ∧ HasLargePrimeOrderType A 1 (w j) ∧ HasLargePrimeOrderType C 1 (w j) := fun j =>
    ⟨fun g hg => ok.le_N (th.dw j hg.1), locE _ (th.wmem j),
      ⟨t j, θ j, th.tp j, by have := th.zt j; omega, (th.tp j).ne_one, th.tyA j⟩,
      ⟨t' j, θ' j, th.tp' j, by have := th.zt j; omega, (th.tp' j).ne_one, th.tyC j⟩⟩
  exact (hy.secondAuxHypothesis m m' 1 (m ^ 2 * k) K c.E A C xa y ![w 0, w 1] hm.pm hm.pm' (by have := hm.lt; omega) twr
    st.fa.rg st.fc.rg st.fa.ap st.fc.ap one_pos (by nlinarith [hm.pk.pos]) uxa uy bca bcy th.far
    (Fin.forall_fin_two.2 ⟨f 0, f 1⟩)).2 ptA

end

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

theorem cyc_mono {a n : ℕ} (h : a ∣ n) : AutomorphyLiftingStatement.cyc a ≤ AutomorphyLiftingStatement.cyc n :=
  IntermediateField.adjoin.mono _ _ _ fun z hz => by
    obtain ⟨c, rfl⟩ := h
    show z ^ (a * c) = 1
    rw [pow_mul, show z ^ a = 1 from hz, one_pow]

theorem prime_not_mem {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {e : ℕ} (pe : e.Prime)
    (cop : e.Coprime (GaloisComparison.qq K P)) : (e : Zb) ∉ P := fun z =>
  pe.one_lt.ne' (Nat.Coprime.eq_one_of_dvd cop (ha.prime_dvd_residue_card inferInstance hP pe z))

theorem finiteDimensional_finset_sup₃ {α : Type} (s : Finset α) (f : α → Fld) (h : ∀ a ∈ s, FiniteDimensional ℚ ↥(f a)) :
    FiniteDimensional ℚ ↥(s.sup f) :=
  Finset.sup_induction (p := fun x : Fld => FiniteDimensional ℚ ↥x) inferInstance
    (fun a ha b hb => AutomorphyLiftingStatement.fd_sup ha hb) h

theorem typeTrivialOver_smul (hy : Hy) {K E N₀ : Fld} [NumberField K] [NumberField E] (fd : Fd K)
    (nN : ∀ g : G, ∀ h ∈ Gal N₀, g * h * g⁻¹ ∈ Gal N₀) {n : ℕ} {π : Cusp K (Fin n)} (rg : Rg π)
    {Q : Ideal Zb} (hQ : Q.IsMaximal) {e : ℕ} {ϑ : G → ℂˣ} (pe : e.Prime) (it : IsDepthZeroSupercuspidalType π Q e ϑ)
    (hc : AutomorphyLiftingStatement.cyc e ≤ N₀) (hs : ∀ x ∈ Ine Q ⊓ Gal K, x ∈ Gal N₀ → ϑ x = 1) {g : G} (hg : g ∈ Gal (kp K))
    (hloc : loc E (g • Q) = loc K (g • Q) ⊓ Gal N₀) :
    IsDepthZeroSupercuspidalType π (g • Q) e (fun x => ϑ (g⁻¹ * x * g) ^ (if g ∈ Gal K then 1 else -1 : ℤ)) ∧
      TypeTrivialOver E (g • Q) e (fun x => ϑ (g⁻¹ * x * g) ^ (if g ∈ Gal K then 1 else -1 : ℤ)) := by
  have it' := isDepthZeroSupercuspidalType_smul₂ hy rg hg it
  refine ⟨it', qq_modEq_one_of_loc_le_gal_cyc (max_smul' g hQ) (prime_not_mem (max_smul' g hQ) pe it'.2.1) fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [hloc] at hx; exact Gal_anti hc hx.2
  · have h1 : x ∈ loc E (g • Q) := ⟨Ine_le_Dec _ hx.1, hx.2⟩
    rw [hloc] at h1
    have y1 : g⁻¹ * x * g ∈ Gal N₀ := by simpa using nN g⁻¹ x h1.2
    have y2 : g⁻¹ * x * g ∈ Ine Q := mem_Ine_smul.1 hx.1
    have y3 : g⁻¹ * x * g ∈ Gal K := by simpa using mh1.conj_mem_gal_of_cm_kp fd.1 (inv_mem hg) h1.1.2
    simp only [hs _ ⟨y2, y3⟩ y1, one_zpow]

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mk2

theorem setup (hy : Hy) {m m' k : ℕ} {K : Fld} [NumberField K] {D : Set (Ideal Zb)} {πa πb : Cusp K (Fin m)}
    {π' : Cusp K (Fin m')} (pm : PrimeRankParameters m m' k) (dg : IsDivisionPlaceSet 1 m K D) (kD : ∀ P ∈ D, (k : Zb) ∉ P)
    (fa : IsTypedIwahoriForm πa 1 1 D ∅) (fb : IsTypedIwahoriForm πb 1 1 D ∅) (fc : IsTypedIwahoriForm π' (m ^ 2 * k) 1 D ∅) (same : ∃ P ∈ D, HaveTypesOfSameOrder πa πb P) :
    ∃ c : Cx, Ok hy m m' k K D c ∧ ThreeTypedFormsState c k D πa πb π' ∅ c.Z := by
  have fd := fa.rg.fd
  obtain ⟨B₀, hB₀⟩ := dg.1.fin
  obtain ⟨T, reps, hT, hT'⟩ := mh1.reps_of hy.fl fd.1.tr.1 (S := D) (fun P h => ⟨dg.1.max P h, hB₀ P h⟩)
  have tyc : ∀ {n u : ℕ} {π : Cusp K (Fin n)}, IsTypedIwahoriForm π u 1 D ∅ → ∀ Q, ∃ (e : ℕ) (ϑ : G → ℂˣ) (N : Fld),
      FiniteDimensional ℚ N ∧ (Q ∈ D → e.Prime ∧ PrimeOrderBound n < e ∧ IsDepthZeroSupercuspidalType π Q e ϑ ∧
        ∀ x ∈ Ine Q ⊓ Gal K, x ∈ Gal N → ϑ x = 1) := by
    intro n u π f Q
    by_cases h : Q ∈ D
    · obtain ⟨e, ϑ, pe, je, -, it⟩ := f.ty Q h
      obtain ⟨N, fN, hN⟩ := it.1.2.1
      exact ⟨e, ϑ, N, fN, fun _ => ⟨pe, je, it, hN⟩⟩
    · exact ⟨0, 1, ⊥, inferInstance, fun h' => absurd h' h⟩
  choose eA ϑA NA fA hA using tyc fa
  choose eB ϑB NB fB hB using tyc fb
  choose eC ϑC NC fC hC using tyc fc
  let F : Ideal Zb → Fld := fun Q => NA Q ⊔ NB Q ⊔ NC Q ⊔ AutomorphyLiftingStatement.cyc (eA Q * eB Q * eC Q)
  have fF : ∀ Q ∈ T, FiniteDimensional ℚ ↥(F Q) := fun Q hQ => by
    have a := (hA Q (hT Q hQ)).1.pos; have b := (hB Q (hT Q hQ)).1.pos; have c := (hC Q (hT Q hQ)).1.pos
    exact AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (fA Q) (fB Q)) (fC Q)) (fd_cyc (Nat.mul_pos (Nat.mul_pos a b) c))
  haveI := finiteDimensional_finset_sup₃ T F fF
  obtain ⟨N₀, fN₀, hN₀, nN₀⟩ := CharactersWithLocalConditions.exists_normal (T.sup F)
  have gN₀ : GalOver ⊥ N₀ := ⟨bot_le, fun g _ h hh => nN₀ g h hh⟩
  obtain ⟨E, twr, fdE, -, -, hE⟩ := mt2.enlargeN hy.fl fd fd.1.tr.1
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ (S := D) (B := B₀)
    (fun P h => ⟨dg.1.max P h, hB₀ P h⟩) (fun _ => N₀) (fun P _ => ⟨fN₀, gN₀⟩) (fun P h g hg => ⟨dg.1.inv P h g hg, rfl⟩)
  haveI nE : NumberField E := mt1.nf fdE
  obtain ⟨nR, hR⟩ := AutomorphyLiftingStatement.ram_bound (inferInstance : FiniteDimensional ℚ E)
  obtain ⟨P0, hP0, s, ϑ1, ϑ2, ps, js, ia, ib⟩ := same
  obtain ⟨s', ϑ3, ps', js', -, ic⟩ := fc.ty P0 hP0
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = m'.factorial * (hh m m' k + 1) + 1 + PrimeOrderBound m + PrimeOrderBound m' + 4 * m ^ 2 * m' + k +
      KwC hy m m 1 0 + KwC hy m' m k 2 + MvC hy pm + AuxiliaryPlaceConstant hy m m' (hh m m' k) + CongruenceChainConstant hy E pm.pm pm.m2 fdE +
      (∑ Q ∈ T, (eA Q + eB Q + eC Q + GaloisComparison.qq K Q)) + s + s' + nR := ⟨_, rfl⟩
  have hsum : ∀ Q ∈ T, eA Q + eB Q + eC Q + GaloisComparison.qq K Q ≤ ∑ Q ∈ T, (eA Q + eB Q + eC Q + GaloisComparison.qq K Q) :=
    fun Q hQ => Finset.single_le_sum (f := fun Q => eA Q + eB Q + eC Q + GaloisComparison.qq K Q) (fun _ _ => Nat.zero_le _) hQ
  obtain ⟨NK, fNK, hNK⟩ := WeilDeligneTheory.hermite K (PrimesUpTo₂ Z) (max m m').factorial inferInstance
  obtain ⟨NE, fNE, hNE⟩ := WeilDeligneTheory.hermite E (PrimesUpTo₂ Z) m'.factorial inferInstance
  have c0 : 0 < 4 * m ^ 2 * m' := Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos pm.pm.pos 2)) pm.pm'.pos
  haveI : FiniteDimensional ℚ ↥(NK ⊔ NE ⊔ E ⊔ AutomorphyLiftingStatement.cyc (4 * m ^ 2 * m')) :=
    AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fNK fNE) inferInstance) (fd_cyc c0)
  obtain ⟨N, fN, hN, nN⟩ := CharactersWithLocalConditions.exists_normal (NK ⊔ NE ⊔ E ⊔ AutomorphyLiftingStatement.cyc (4 * m ^ 2 * m'))
  have qle : ∀ P ∈ D, GaloisComparison.qq K P ≤ Z := fun P h => by
    obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (hT' P h)
    rw [residueCard_smul₂ fd.1 hg Q]; have := hsum Q hQ; omega
  have hloc : ∀ P ∈ D, loc E P = loc K P ⊓ Gal N₀ := fun P h => (hE P h).2
  have kill : ∀ {n u : ℕ} {π : Cusp K (Fin n)}, IsTypedIwahoriForm π u 1 D ∅ → ∀ (e : Ideal Zb → ℕ) (ϑ : Ideal Zb → G → ℂˣ)
      (NX : Ideal Zb → Fld), (∀ Q ∈ D, (e Q).Prime ∧ PrimeOrderBound n < e Q ∧ IsDepthZeroSupercuspidalType π Q (e Q) (ϑ Q) ∧
        ∀ x ∈ Ine Q ⊓ Gal K, x ∈ Gal (NX Q) → ϑ Q x = 1) → (∀ Q ∈ T, AutomorphyLiftingStatement.cyc (e Q) ≤ N₀ ∧ NX Q ≤ N₀) →
      (∀ Q ∈ T, e Q ≤ Z) → ∀ P ∈ D, ∃ e' ϑ', e'.Prime ∧ PrimeOrderBound n < e' ∧ e' ≤ Z ∧ IsDepthZeroSupercuspidalType π P e' ϑ' ∧ TypeTrivialOver E P e' ϑ' := by
    intro n u π f e ϑ NX hX hin hz P hP
    obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (hT' P hP)
    obtain ⟨pe, je, it, hs⟩ := hX Q (hT Q hQ)
    obtain ⟨hc, hNX⟩ := hin Q hQ
    obtain ⟨a, b⟩ := typeTrivialOver_smul hy fd nN₀ f.rg (dg.1.max Q (hT Q hQ)) pe it hc
      (fun x hx hxN => hs x hx (Gal_anti hNX hxN)) hg (hloc _ hP)
    exact ⟨e Q, _, pe, je, hz Q hQ, a, b⟩
  have hram : ∀ p, p.Prime → ¬ UnramIn p E → p ≤ Z := fun p hp h => by
    by_contra z; exact h (hR p hp (by omega))
  have norms_le_uniformBound : m'.factorial * (hh m m' k + 1) + 1 + PrimeOrderBound m + PrimeOrderBound m' + 4 * m ^ 2 * m' + k +
      KwC hy m m 1 0 + KwC hy m' m k 2 + MvC hy pm + AuxiliaryPlaceConstant hy m m' (hh m m' k) + CongruenceChainConstant hy E pm.pm pm.m2 fdE ≤ Z := by
    rw [hZ]; omega
  have hsZ : s ≤ Z := by omega
  have hsZ' : s' ≤ Z := by omega
  have inF : ∀ Q ∈ T, F Q ≤ N₀ := fun Q hQ => (Finset.le_sup (f := F) hQ).trans hN₀
  refine ⟨⟨E, nE, N, Z, P0, s, s'⟩, ⟨pm, fd, dg, kD, twr, fdE, fN, ⟨bot_le, fun g _ h hh => nN g h hh⟩,
    (le_sup_right.trans le_sup_left).trans hN, le_sup_right.trans hN,
    fun Ω a b' c' d => (hNK Ω a b' c' d).trans (((le_sup_left.trans le_sup_left).trans le_sup_left).trans hN),
    fun Ω a b' c' d => (hNE Ω a b' c' d).trans (((le_sup_right.trans le_sup_left).trans le_sup_left).trans hN),
    fun P h => ?_, qle, hram, norms_le_uniformBound, hP0, ⟨ps, js, hsZ⟩, ⟨ps', js', hsZ'⟩⟩,
    ⟨by rw [Set.union_empty]; exact fa, by rw [Set.union_empty]; exact fb, by rw [Set.union_empty]; exact fc,
      kill fa eA ϑA NA (fun Q h => (hA Q h)) (fun Q hQ => ⟨(cyc_mono ⟨eB Q * eC Q, by ring⟩).trans
        (le_sup_right.trans (inF Q hQ)), ((le_sup_left.trans le_sup_left).trans le_sup_left).trans (inF Q hQ)⟩)
        (fun Q hQ => by have := hsum Q hQ; omega),
      kill fb eB ϑB NB (fun Q h => (hB Q h)) (fun Q hQ => ⟨(cyc_mono ⟨eA Q * eC Q, by ring⟩).trans
        (le_sup_right.trans (inF Q hQ)), ((le_sup_right.trans le_sup_left).trans le_sup_left).trans (inF Q hQ)⟩)
        (fun Q hQ => by have := hsum Q hQ; omega),
      kill fc eC ϑC NC (fun Q h => (hC Q h)) (fun Q hQ => ⟨(cyc_mono ⟨eA Q * eB Q, by ring⟩).trans
        (le_sup_right.trans (inF Q hQ)), (le_sup_right.trans le_sup_left).trans (inF Q hQ)⟩)
        (fun Q hQ => by have := hsum Q hQ; omega),
      fun P h => absurd h (Set.notMem_empty _), fun P h => absurd h (Set.notMem_empty _),
      fun P h => absurd h (Set.notMem_empty _), ⟨ϑ1, ia⟩, ⟨ϑ2, ib⟩, ⟨ϑ3, ic⟩,
      fun P h => absurd h (Set.notMem_empty _), fun P h => absurd h (Set.notMem_empty _),
      ⟨∅, fun P h => absurd h (Set.notMem_empty _)⟩, le_rfl⟩⟩
  obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (hT' P h)
  haveI := dg.1.max _ h
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under (g • Q)
  refine ⟨p, hp, ?_, hpP⟩
  have d := ha.prime_dvd_residue_card (K := K) inferInstance (dg.1.max _ h) hp hpP
  have q2 := GaloisComparison.two_le_residueCard₄ (k := K) inferInstance (dg.1.max _ h)
  have := Nat.le_of_dvd (by omega) d
  have := qle _ h
  show p ≤ Z
  omega

end mk2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation

theorem M.core (hUp : K.Up) (hLo : K.Lo) (hFl : K.Fl) (hAt : K.At) (hBc : K.BaseChangeSupercuspidalSplit) (hGt : K.InertialTypeCompatibility) (hLg : K.WeakTensorLocalConsequences)
    (hTy : K.TypeIrreducibleModEll) (hGAL : GaloisRepresentationAtSplitPlace) (hP92 : H.ResidualImageDichotomy) (hIrrT : H.IrreducibleOverCyclotomic) (hElt : H.FrobeniusPlaceWithCharpoly) (hHtw : M.Htw) (hKw : M.Kw)
    (hMove : M.Move) (hPbc : M.Pbc) (hPact : M.TensorPropertyAutInvariant) (hPde : M.Pde) (hLink : M.Link) (hCor : PrimeRankTameTypeExistence) :
    M.Core := by
  intro m m' k K _ πa πb π' D pm dg kD fa fb fc same
  have hy : mk2.Hy := ⟨hUp, hLo, hFl, hAt, hBc, hGt, hLg, hTy, hGAL, hP92, hIrrT, hElt, hHtw, hKw, hMove, hPbc,
    hPact, hPde, hLink, hCor⟩
  obtain ⟨c, ok, st⟩ := mk2.setup hy pm dg kD fa fb fc same
  obtain ⟨A, B, C, w, q, t, t', θ, θ', b, th, f, g⟩ := mk2.three ok st
  exact fun h => g (mk2.final ok th (f h))

end PolarisedDeformation
end
end
