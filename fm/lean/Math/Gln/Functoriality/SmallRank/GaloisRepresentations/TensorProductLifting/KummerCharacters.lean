import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt2

def kf (z : Qb) (hz : z ≠ 0) (g : G) : Qbˣ := Units.mk0 (g z / z) (div_ne_zero (by simpa using hz) hz)

section
variable {P : Ideal Zb} [hP : P.IsMaximal] {a q : ℕ} {z : Qb} {hz : z ≠ 0}

lemma fix_mu (aP : (a : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) {u : Qb} (hu : u ^ a = 1) : g u = u := by
  have a0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at aP)
  have ui : IsIntegral ℤ u := IsIntegral.of_pow a0 (by rw [hu]; exact isIntegral_one)
  exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := ⟨u, ui⟩) aP (RingOfIntegers.ext hu) hg)

lemma kf_pow (h : z ^ a = q) (g : G) : kf z hz g ^ a = 1 := by
  apply Units.ext
  simp only [kf, Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, Units.val_one, ← map_pow, h, map_natCast]
  exact div_self (by rw [← h]; exact pow_ne_zero _ hz)

lemma kf_mul (aP : (a : Zb) ∉ P) (h : z ^ a = q) {g g' : G} (hg : g ∈ Ine P) :
    kf z hz (g * g') = kf z hz g * kf z hz g' := by
  apply Units.ext
  have e : (g' z / z) ^ a = 1 := by
    have := congrArg Units.val (kf_pow (hz := hz) h g')
    simpa [kf] using this
  have f := fix_mu aP hg e
  simp only [kf, Units.val_mul, Units.val_mk0, AlgEquiv.mul_apply]
  have e2 : g (g' z) = g (g' z / z) * g z := by
    rw [← map_mul, div_mul_cancel₀ _ hz]
  rw [e2, f]
  field_simp

lemma kf_one_iff (hz : z ≠ 0) {g : G} : kf z hz g = 1 ↔ g z = z := by
  rw [Units.ext_iff]
  simp only [kf, Units.val_mk0, Units.val_one]
  exact div_eq_one_iff_eq hz

lemma fix_all (hz : z ≠ 0) (aP : (a : Zb) ∉ P) (h : z ^ a = q) {g : G} (hg : g ∈ Ine P) (e : g z = z) {w : Qb} (hw : w ^ a = q) :
    g w = w := by
  have u : (w / z) ^ a = 1 := by
    rw [div_pow, hw, h]
    exact div_self (by rw [← h]; exact pow_ne_zero _ hz)
  have f := fix_mu aP hg u
  rw [map_div₀, e] at f
  exact (div_left_inj' hz).1 f

end

lemma exists_root_prime {a q : ℕ} (ha : 0 < a) (hq : q.Prime) : ∃ z : Zb, z ^ a = q := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (q : Qb) ha
  have ui : IsIntegral ℤ z := IsIntegral.of_pow ha (by
    rw [hz]
    simpa using isIntegral_algebraMap (R := ℤ) (A := Qb) (x := (q : ℤ)))
  exact ⟨⟨z, ui⟩, RingOfIntegers.ext (by show z ^ a = _; simpa using hz)⟩

theorem kill_char {K : Fld} [NumberField K] {P : Ideal Zb} [hP : P.IsMaximal] {a q : ℕ} (ha : a.Prime) (hq : q.Prime)
    (aP : (a : Zb) ∉ P) (qP : (q : Zb) ∈ P) {ϑ : G → ℂˣ} (h1 : IsHom (Ine P ⊓ Gal K) ϑ)
    (h2 : Sm (Ine P ⊓ Gal K) ϑ) (h3 : ∀ g ∈ Ine P ⊓ Gal K, ϑ g ^ a = 1) (hI : Ine P ≤ Gal K) {g : G}
    (hg : g ∈ Ine P ⊓ Gal K) (fx : ∀ z : Qb, z ^ a = q → g z = z) : ϑ g = 1 := by
  have : Fact a.Prime := ⟨ha⟩
  obtain ⟨zz, hzz⟩ := exists_root_prime (q := q) ha.pos hq
  set z : Qb := (zz : Qb) with hzd
  have hzq : z ^ a = q := by simpa using congrArg (fun x : Zb => (x : Qb)) hzz
  have z0 : z ≠ 0 := fun e => hq.ne_zero (by
    rw [e, zero_pow ha.ne_zero] at hzq
    exact_mod_cast hzq.symm)
  let f : G → Qbˣ × ℂˣ := fun g => (kf z z0 g, ϑ g)
  have fh : IsHom (Ine P ⊓ Gal K) f := fun x hx y hy =>
    Prod.ext (kf_mul (hz := z0) aP hzq hx.1) (h1 x hx y hy)
  have := fd_adjoin z
  have fs : Sm (Ine P ⊓ Gal K) f := by
    obtain ⟨N, fN, hN⟩ := h2
    refine ⟨N ⊔ IntermediateField.adjoin ℚ {z}, fd_sup fN inferInstance, fun x hx hx' => Prod.ext ?_ (hN x hx (Gal_sup_le_left hx'))⟩
    exact (kf_one_iff z0).2 (mem_Gal_adjoin.1 (Gal_sup_le_right hx'))
  have fp : ∀ x ∈ Ine P ⊓ Gal K, ∃ b : ℕ, f x ^ a ^ b = 1 := fun x hx =>
    ⟨1, Prod.ext (by simpa using kf_pow hzq x) (by simpa using h3 x hx)⟩
  obtain ⟨τ, hτ⟩ := TameTaylorWilesSystems.TameRingComponents.exists_inertia_generator (l := a) (k := K) (P := P) ⟨inferInstance, hP, aP⟩
  have gen := hτ.2 _ f fh fs fp
  have : NumberField (IntermediateField.adjoin ℚ {z}) := nf _
  have nt : kf z z0 τ ≠ 1 := fun e => by
    refine no_root (k := IntermediateField.adjoin ℚ {z}) (z := zz) hq hzz ha.two_le qP
      (IntermediateField.mem_adjoin_simple_self ℚ _) fun x hx => ?_
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (gen x ⟨hx, hI hx⟩)
    have t := congrArg (MonoidHom.fst Qbˣ ℂˣ) hi
    rw [map_zpow] at t
    have t2 : kf z z0 τ ^ i = kf z z0 x := t
    rw [e, one_zpow] at t2
    exact mem_Gal_adjoin.2 ((kf_one_iff z0).1 t2.symm)
  have ord : orderOf (kf z z0 τ) = a := orderOf_eq_prime (kf_pow hzq τ) nt
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (gen g hg)
  have e1 := congrArg (MonoidHom.fst Qbˣ ℂˣ) hi
  have e2 := congrArg (MonoidHom.snd Qbˣ ℂˣ) hi
  rw [map_zpow] at e1 e2
  replace e1 : kf z z0 τ ^ i = kf z z0 g := e1
  replace e2 : ϑ τ ^ i = ϑ g := e2
  rw [(kf_one_iff z0).2 (fx z hzq)] at e1
  have dv : (a : ℤ) ∣ i := ord ▸ orderOf_dvd_iff_zpow_eq_one.2 e1
  obtain ⟨c, rfl⟩ := dv
  rw [← e2, zpow_mul, zpow_natCast, h3 τ hτ.1, one_zpow]

theorem rel_dvd {P : Ideal Zb} [hP : P.IsMaximal] {a b q : ℕ} (ha : a.Prime) (hb : b.Prime) (hq : q.Prime)
    (aP : (a : Zb) ∉ P) (bP : (b : Zb) ∉ P) : (Gal (rt a b q)).relIndex (Ine P) ∣ a * b := by
  have : NeZero a := ⟨ha.ne_zero⟩
  have : NeZero b := ⟨hb.ne_zero⟩
  obtain ⟨x, hx⟩ := exists_root_prime (q := q) ha.pos hq
  obtain ⟨y, hy⟩ := exists_root_prime (q := q) hb.pos hq
  have hx' : (x : Qb) ^ a = q := by simpa using congrArg (fun x : Zb => (x : Qb)) hx
  have hy' : (y : Qb) ^ b = q := by simpa using congrArg (fun x : Zb => (x : Qb)) hy
  have x0 : (x : Qb) ≠ 0 := fun e => hq.ne_zero (by
    rw [e, zero_pow ha.ne_zero] at hx'
    exact_mod_cast hx'.symm)
  have y0 : (y : Qb) ≠ 0 := fun e => hq.ne_zero (by
    rw [e, zero_pow hb.ne_zero] at hy'
    exact_mod_cast hy'.symm)
  let f : Ine P →* Qbˣ × Qbˣ := MonoidHom.mk' (fun g => (kf _ x0 g, kf _ y0 g)) fun g g' =>
    Prod.ext (kf_mul (hz := x0) aP hx' g.2) (kf_mul (hz := y0) bP hy' g.2)
  have hk : f.ker = (Gal (rt a b q)).subgroupOf (Ine P) := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_gal_radicalField_iff]
    constructor
    · intro e w hw
      have e1 := (kf_one_iff x0).1 (congrArg Prod.fst e)
      have e2 := (kf_one_iff y0).1 (congrArg Prod.snd e)
      rcases hw with h | h
      · exact fix_all x0 aP hx' g.2 e1 h
      · exact fix_all y0 bP hy' g.2 e2 h
    · intro h
      exact Prod.ext ((kf_one_iff x0).2 (h _ (.inl hx'))) ((kf_one_iff y0).2 (h _ (.inr hy')))
  have hr : f.range ≤ (rootsOfUnity a Qb).prod (rootsOfUnity b Qb) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨(mem_rootsOfUnity _ _).2 (kf_pow (hz := x0) hx' _), (mem_rootsOfUnity _ _).2 (kf_pow (hz := y0) hy' _)⟩
  have c1 : Nat.card ((rootsOfUnity a Qb).prod (rootsOfUnity b Qb)) = a * b := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
      HasEnoughRootsOfUnity.natCard_rootsOfUnity, HasEnoughRootsOfUnity.natCard_rootsOfUnity]
  rw [Subgroup.relIndex, ← hk, Subgroup.index_ker, ← c1]
  have : Finite ((rootsOfUnity a Qb).prod (rootsOfUnity b Qb)) := Nat.finite_of_card_ne_zero (by
    rw [c1]; exact Nat.mul_ne_zero ha.ne_zero hb.ne_zero)
  exact Subgroup.card_dvd_of_le hr

end mt2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType)

theorem exists_fin_three_index_ne_triple {q t t' : Fin 3 → ℕ} (hinj : Function.Injective (Sum.elim q (Sum.elim t t'))) (l : ℕ) :
    ∃ j a b : Fin 3, a ≠ b ∧ a ≠ j ∧ b ≠ j ∧ (∀ i, i = a ∨ i = b ∨ i = j) ∧
      ∀ i, i ≠ j → l ≠ q i ∧ l ≠ t i ∧ l ≠ t' i := by
  have key : ∃ j : Fin 3, ∀ i, i ≠ j → l ≠ q i ∧ l ≠ t i ∧ l ≠ t' i := by
    by_cases h : ∃ u, Sum.elim q (Sum.elim t t') u = l
    · obtain ⟨u, hu⟩ := h
      refine ⟨Sum.elim id (Sum.elim id id) u, fun i ne => ⟨fun e => ne ?_, fun e => ne ?_, fun e => ne ?_⟩⟩
      · obtain rfl : Sum.inl i = u := hinj (by simpa using e.symm.trans hu.symm)
        rfl
      · obtain rfl : Sum.inr (Sum.inl i) = u := hinj (by simpa using e.symm.trans hu.symm)
        rfl
      · obtain rfl : Sum.inr (Sum.inr i) = u := hinj (by simpa using e.symm.trans hu.symm)
        rfl
    · exact ⟨0, fun i _ => ⟨fun e => h ⟨.inl i, e.symm⟩, fun e => h ⟨.inr (.inl i), e.symm⟩,
        fun e => h ⟨.inr (.inr i), e.symm⟩⟩⟩
  obtain ⟨j, hj⟩ := key
  have : ∀ j : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ a ≠ j ∧ b ≠ j ∧ ∀ i, i = a ∨ i = b ∨ i = j := by decide
  obtain ⟨a, b, h1, h2, h3, h4⟩ := this j
  exact ⟨j, a, b, h1, h2, h3, h4, hj⟩

def PlacesOverIndex (K : Fld) (T : Finset (Ideal Zb)) (ix : Ideal Zb → Fin 3) (i : Fin 3) : Set (Ideal Zb) :=
  {P | P.IsMaximal ∧ ∃ Q ∈ T, ix Q = i ∧ Same (kp K) Q P}

section
variable {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} {ix : Ideal Zb → Fin 3} {i : Fin 3} {P : Ideal Zb}
  {m m' h : ℕ} {q t t' : Fin 3 → ℕ} {S : Finset ℕ}

lemma smul_mem_typePlaces (fd : Fd K) (hP : P ∈ PlacesOverIndex K T ix i) {g : G} (hg : g ∈ Gal (kp K)) : g • P ∈ PlacesOverIndex K T ix i := by
  obtain ⟨h, Q, hQ, e, s, hs, rfl⟩ := hP
  exact ⟨smul_max g h, Q, hQ, e, g * s, mul_mem hg hs, by rw [mul_smul]⟩

lemma exists_mem_typePlaces_of_not_out (hP : P.IsMaximal) (h : ¬ GreenbergWilesCohomology.Out (kp K) T P) : ∃ i, P ∈ PlacesOverIndex K T ix i := by
  obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out h
  exact ⟨ix Q, hP, Q, hQ, rfl, g, hg, rfl⟩

lemma not_out_of_mem_typePlaces (hP : P ∈ PlacesOverIndex K T ix i) : ¬ GreenbergWilesCohomology.Out (kp K) T P := fun o => by
  obtain ⟨_, Q, hQ, _, s⟩ := hP
  exact o Q hQ s

lemma prime_mem_of_threeTypePlaces (y : ThreeTypePlaces m m' h K T ix q t t' S) (hP : P ∈ PlacesOverIndex K T ix i) : (q i : Zb) ∈ P := by
  obtain ⟨_, Q, hQ, rfl, g, _, rfl⟩ := hP
  exact nat_mem_smul.2 (y.mem Q hQ).1

lemma typePlaces_dec (fd : Fd K) (y : ThreeTypePlaces m m' h K T ix q t t' S) (hP : P ∈ PlacesOverIndex K T ix i) : Dec P ≤ Gal K := by
  obtain ⟨_, Q, hQ, rfl, g, hg, rfl⟩ := hP
  intro x hx
  have := (y.mem Q hQ).2 (mem_Dec_smul.1 hx)
  simpa [mul_assoc] using conj_mem_gal_of_cm_kp fd.1 hg this

lemma typePlaces_spl (fd : Fd K) (y : ThreeTypePlaces m m' h K T ix q t t' S) (hP : P ∈ PlacesOverIndex K T ix i) : Spl K P :=
  fun _ hg => typePlaces_dec fd y hP hg.1

lemma typePlaces_qq (fd : Fd K) (y : ThreeTypePlaces m m' h K T ix q t t' S) (hP : P ∈ PlacesOverIndex K T ix i) : GaloisComparison.qq K P = q i := by
  have := hP.1
  have : NumberField (⊥ : Fld) := nf _
  have e := residueCard_eq_of_split₂ (K := ⊥) (K' := K) (P := P) bot_le hP.1 fun _ hg => typePlaces_dec fd y hP hg.1
  rw [e, GaloisComparison.qq]
  exact card_bot (y.pr i).1 hP.1 (prime_mem_of_threeTypePlaces y hP)

lemma exists_depthZero_type_of_mem_Tp (hLo : PolarisedDeformation.K.Lo) {n : ℕ} {π : Cusp K (Fin n)} {θ : Ideal Zb → G → ℂˣ} {ε : Fin 3 → ℕ} (n0 : 0 < n)
    (fd : Fd K) (c : IsUnitaryConjSelfDual π) (ty : ∀ Q ∈ T, IsDepthZeroSupercuspidalType π Q (ε (ix Q)) (θ Q)) (hP : P ∈ PlacesOverIndex K T ix i) :
    ∃ ϑ, IsDepthZeroSupercuspidalType π P (ε i) ϑ := by
  obtain ⟨_, Q, hQ, rfl, g, hg, rfl⟩ := hP
  exact ⟨_, (hLo n K π Q n0 fd c.1).2.2.2.2.2.2.2.2.2.2 g hg c |>.2.2.2.2.2.2.2 _ _ (ty Q hQ)⟩

lemma typePlaces_far (y : ThreeTypePlaces m m' h K T ix q t t' S) {a b : Fin 3} (ne : a ≠ b) {P P' : Ideal Zb} (hP : P ∈ PlacesOverIndex K T ix a)
    (hP' : P' ∈ PlacesOverIndex K T ix b) : Far P P' := fun p hp x x' => by
  have e1 := prime_unique hP.1.ne_top hp (y.pr a).1 x (prime_mem_of_threeTypePlaces y hP)
  have e2 := prime_unique hP'.1.ne_top hp (y.pr b).1 x' (prime_mem_of_threeTypePlaces y hP')
  exact ne (by simpa using @y.inj (.inl a) (.inl b) (by simpa using e1.symm.trans e2))

lemma notMem_of_threeTypePlaces (y : ThreeTypePlaces m m' h K T ix q t t' S) {l : ℕ} (hP : P ∈ PlacesOverIndex K T ix i) (hl : l.Prime) (n : l ≠ q i) :
    (l : Zb) ∉ P := fun x => n (prime_unique hP.1.ne_top hl (y.pr i).1 x (prime_mem_of_threeTypePlaces y hP))

lemma prime_notMem_of_threeTypePlaces (y : ThreeTypePlaces m m' h K T ix q t t' S) {r : ℕ} (hP : P ∈ PlacesOverIndex K T ix i) (hr : r.Prime) (n : r ≠ q i) :
    (r : Zb) ∉ P := notMem_of_threeTypePlaces y hP hr n

end

lemma lt_primeOrderBound (n : ℕ) : n < PrimeOrderBound n := by
  have a2 : n ^ 2 < 23 ^ n ^ 2 := Nat.lt_pow_self (by norm_num)
  have a3 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  exact lt_of_lt_of_le (a3.trans_lt a2) (le_max_right _ _)

end mt2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType)

theorem isTemperedSpherical_rt (hUp : PolarisedDeformation.K.Up) {n e a b q : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {π : Cusp K (Fin n)}
    {π' : Cusp K' (Fin n)} {P : Ideal Zb} [hP : P.IsMaximal] {ϑ : G → ℂˣ} (fd : Fd K) (twr : FieldTower₃ K K') (u : π.Unitary)
    (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') (it : IsDepthZeroSupercuspidalType π P e ϑ) (he : e.Prime) (hq : q.Prime) (ee : e = a ∨ e = b)
    (eP : (e : Zb) ∉ P) (qP : (q : Zb) ∈ P) (hI : Ine P ≤ Gal K) (lo : loc K' P ≤ Gal (rt a b q)) : IsTemperedSpherical π' P := by
  have up := ((hUp n K K' π π' fd twr u u' bc).2.2.2.2.2.2 P).2.2.2.2.2.2.2.1 e ϑ it
  have root : ∀ w : Qb, w ^ e = q → w ∈ rt a b q := fun w hw => IntermediateField.subset_adjoin _ _ (by
    rcases ee with rfl | rfl
    · exact .inl hw
    · exact .inr hw)
  refine up.2 (qq_modEq_one_of_rootsOfUnity_mem he.pos eP lo fun z hz => ?_) fun g hg => ?_
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (q : Qb) he.pos
    have w0 : w ≠ 0 := fun e' => hq.ne_zero (by
      rw [e', zero_pow he.ne_zero] at hw
      exact_mod_cast hw.symm)
    have h1 := root w hw
    have h2 := root (z * w) (by rw [mul_pow, hz, one_mul, hw])
    have := div_mem h2 h1
    rwa [mul_div_cancel_right₀ _ w0] at this
  · have tm := it.1
    exact kill_char he hq eP qP tm.1 tm.2.1 tm.2.2.1 hI ⟨hg.1, Gal_anti (le_of_fieldTower₃ twr) hg.2⟩ fun z hz =>
      mem_gal_radicalField_iff.1 (lo ⟨Ine_le_Dec P hg.1, hg.2⟩) z (by
        rcases ee with rfl | rfl
        · exact .inl hz
        · exact .inr hz)

section
variable {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} {ix : Ideal Zb → Fin 3} {i : Fin 3} {P : Ideal Zb}
  {m m' h : ℕ} {q t t' : Fin 3 → ℕ} {S : Finset ℕ}

lemma t_ne_q (y : ThreeTypePlaces m m' h K T ix q t t' S) (i : Fin 3) : t i ≠ q i := fun e => by
  have := @y.inj (.inr (.inl i)) (.inl i) (by simpa using e)
  simp at this

lemma t'_ne_q (y : ThreeTypePlaces m m' h K T ix q t t' S) (i : Fin 3) : t' i ≠ q i := fun e => by
  have := @y.inj (.inr (.inr i)) (.inl i) (by simpa using e)
  simp at this

lemma typePlaces_disj (y : ThreeTypePlaces m m' h K T ix q t t' S) {a b : Fin 3} (ne : a ≠ b) (hP : P ∈ PlacesOverIndex K T ix a)
    (hP' : P ∈ PlacesOverIndex K T ix b) : False := by
  have := hP.1
  obtain ⟨p, hp, x⟩ := exists_prime_under P
  exact typePlaces_far y ne hP hP' p hp x x

lemma finiteDimensional_galOver_ite (c : Prop) [Decidable c] (F : Fld) (h1 : FiniteDimensional ℚ F) (h2 : GalOver ⊥ F) :
    FiniteDimensional ℚ ↥(if c then F else (⊥ : Fld)) ∧ GalOver ⊥ (if c then F else (⊥ : Fld)) := by
  by_cases d : c
  · rw [if_pos d]; exact ⟨h1, h2⟩
  · rw [if_neg d]; exact ⟨inferInstance, galOver_bot⟩

lemma cop_fac {e n : ℕ} (he : e.Prime) (h : n < e) : e.Coprime n.factorial :=
  (Nat.Prime.coprime_iff_not_dvd he).2 fun z => absurd ((Nat.Prime.dvd_factorial he).1 z) (by omega)

theorem field1 (hFl : PolarisedDeformation.K.Fl) {l : ℕ} (lp : l.Prime) (fd : Fd K) {X : Fld} (fX : FiniteDimensional ℚ X)
    (gX : GalOver ⊥ X) (KX : K ≤ X) (y : ThreeTypePlaces m m' h K T ix q t t' S) (m0 : 0 < m) {j a b : Fin 3} (aj : a ≠ j) (bj : b ≠ j)
    (lD : ∀ i, i ≠ j → l ≠ q i) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois K K₁ X ∧
      (∀ P ∈ PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b, Spl K₁ P ∧ loc K₁ P = loc K P) ∧
      (∀ P ∈ PlacesOverIndex K T ix j, Spl K₁ P ∧ loc K₁ P ≤ Gal (rt (t j) (t' j) (q j))) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K₁ P ∧ ∃ _ : NumberField K₁, m ≤ GaloisComparison.qq K₁ P) ∧
      (l ∉ S → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ e', e' = (Gal K₁).relIndex (Ine P) ∧
        e'.Coprime m'.factorial ∧ m'.factorial * (e' * (h + 1)) + 1 < l) := by
  obtain ⟨pq, pt, pt', -⟩ := y.pr j
  have big1 := (y.pr j).2.2.2.2.1
  have big2 := (y.pr j).2.2.2.2.2.1
  have big3 := (y.pr j).2.2.2.2.2.2.2.1
  set Z := PlacesOverIndex K T ix j with hZ
  set D := PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b with hD
  set M := l ^ m - 1 with hM
  have l2 := lp.two_le
  have lm : m < l ^ m := Nat.lt_pow_self l2
  have M0 : 0 < M := by omega
  have Ml : M + 1 = l ^ m := by omega
  have nM : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (M : Zb) ∉ P := fun P hP hl c => by
    have e : (1 : Zb) = (l : Zb) ^ m - (M : Zb) := by
      have := congrArg (Nat.cast : ℕ → Zb) Ml
      push_cast at this
      rw [← this]; ring
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.sub_mem (P.pow_mem_of_mem hl m m0) c))
  set Lp : Set (Ideal Zb) := {P | P.IsMaximal ∧ (l : Zb) ∈ P} with hLp
  set Nf : Ideal Zb → Fld := fun P => (if P ∈ Z then rt (t j) (t' j) (q j) else ⊥) ⊔
    (if (l : Zb) ∈ P then rt M M 1 else ⊥) with hNf
  have hSm : ∀ P ∈ D ∪ Z ∪ Lp, P.IsMaximal ∧ ¬ Off {q a, q b, q j, l} P := by
    rintro P (((h | h) | h) | ⟨h, h'⟩)
    · exact ⟨h.1, fun o => o (q a) (by simp) (y.pr a).1 (prime_mem_of_threeTypePlaces y h)⟩
    · exact ⟨h.1, fun o => o (q b) (by simp) (y.pr b).1 (prime_mem_of_threeTypePlaces y h)⟩
    · exact ⟨h.1, fun o => o (q j) (by simp) pq (prime_mem_of_threeTypePlaces y h)⟩
    · exact ⟨h, fun o => o l (by simp) lp h'⟩
  have zinv : ∀ (P : Ideal Zb) (g : G), g ∈ Gal (kp K) → (g • P ∈ Z ↔ P ∈ Z) := fun P g hg =>
    ⟨fun h => by simpa using smul_mem_typePlaces fd h (inv_mem hg), fun h => smul_mem_typePlaces fd h hg⟩
  obtain ⟨K₁, t1, fd1, -, dj, s1⟩ := enlargeN hFl fd fX ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
    hSm Nf (fun P _ => by
      have A := finiteDimensional_galOver_ite (P ∈ Z) (rt (t j) (t' j) (q j)) (finiteDimensional_radicalField pt.pos pt'.pos) galOver_radicalField
      have B := finiteDimensional_galOver_ite ((l : Zb) ∈ P) (rt M M 1) (finiteDimensional_radicalField M0 M0) galOver_radicalField
      exact ⟨fd_sup A.1 B.1, galOver_sup A.2 B.2⟩)
    (fun P hP g hg => ⟨by
      rcases hP with ((h | h) | h) | ⟨h, h'⟩
      · exact .inl (.inl (.inl (smul_mem_typePlaces fd h hg)))
      · exact .inl (.inl (.inr (smul_mem_typePlaces fd h hg)))
      · exact .inl (.inr (smul_mem_typePlaces fd h hg))
      · exact .inr ⟨smul_max g h, nat_mem_smul.2 h'⟩, by simp only [hNf, zinv P g hg, nat_mem_smul]⟩)
  have le1 := le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := fd1.1.fd
  have nf1 : NumberField K₁ := nf K₁
  have nZ : ∀ P ∈ D, P ∉ Z := by
    rintro P (h | h) c
    · exact typePlaces_disj y aj h c
    · exact typePlaces_disj y bj h c
  have nL : ∀ P ∈ D, (l : Zb) ∉ P := by
    rintro P (h | h)
    · exact notMem_of_threeTypePlaces y h lp (lD a aj)
    · exact notMem_of_threeTypePlaces y h lp (lD b bj)
  refine ⟨K₁, t1, fd1, dj, fun P hP => ⟨(s1 P (.inl (.inl hP))).1, ?_⟩, fun P hP => ⟨(s1 P (.inl (.inr hP))).1, ?_⟩,
    fun P hP hl => ⟨(s1 P (.inr ⟨hP, hl⟩)).1, nf1, ?_⟩, fun hS P hP hl => ?_⟩
  · rw [(s1 P (.inl (.inl hP))).2]
    simp only [hNf, if_neg (nZ P hP), if_neg (nL P hP), sup_idem]
    exact inf_eq_left.2 fun x _ => Gal_bot x
  · rw [(s1 P (.inl (.inr hP))).2]
    simp only [hNf, if_pos hP]
    exact inf_le_right.trans (Gal_anti le_sup_left)
  · have lo : loc K₁ P ≤ Gal (rt M M 1) := by
      rw [(s1 P (.inr ⟨hP, hl⟩)).2]
      simp only [hNf, if_pos hl]
      exact inf_le_right.trans (Gal_anti le_sup_right)
    have := hP
    have c := qq_modEq_one_of_rootsOfUnity_mem M0 (nM P hP hl) lo fun z hz => IntermediateField.subset_adjoin _ _ (.inl (by simpa using hz))
    have q2 := TensorProductLifting.ST.two_le_residueCard_of_isMaximal (k := K₁) inferInstance hP
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 c.symm)
    omega
  · have sm : ∀ p : ℕ, p.Prime → p ≤ m'.factorial * (h + 1) + 1 → p ∈ S := fun p hp z => y.small p hp (.inl z)
    have un : UnramIn l K := by
      by_contra c
      exact hS (y.small l lp (.inr c))
    have hI : Ine P ≤ Gal K := un P hP hl
    have := hP
    have e1 : (Gal K₁).relIndex (Ine P) = (Gal (if P ∈ Z then rt (t j) (t' j) (q j) else ⊥)).relIndex (Ine P) := by
      rw [← Subgroup.inf_relIndex_right (Gal K₁), ← Subgroup.inf_relIndex_right (Gal _)]
      congr 1
      ext g
      simp only [Subgroup.mem_inf]
      refine and_congr_left fun hg => ⟨fun h1 => ?_, fun h1 => ?_⟩
      · have : g ∈ loc K₁ P := ⟨Ine_le_Dec P hg, h1⟩
        rw [(s1 P (.inr ⟨hP, hl⟩)).2] at this
        exact Gal_anti le_sup_left this.2
      · have : g ∈ loc K₁ P := by
          rw [(s1 P (.inr ⟨hP, hl⟩)).2]
          refine ⟨⟨Ine_le_Dec P hg, hI hg⟩, mem_Gal_sup.2 ⟨h1, ?_⟩⟩
          simp only [if_pos hl]
          exact mem_gal_radicalField_iff.2 fun z hz => fix_mu (nM P hP hl) hg (by
            rcases hz with e | e <;> simpa using e)
        exact this.2
    by_cases c : P ∈ Z
    · rw [if_pos c] at e1
      have lq : l = q j := prime_unique hP.ne_top lp pq hl (prime_mem_of_threeTypePlaces y c)
      have dv := rel_dvd (P := P) (q := q j) pt pt' pq (notMem_of_threeTypePlaces y c pt (t_ne_q y j)) (notMem_of_threeTypePlaces y c pt' (t'_ne_q y j))
      rw [← e1] at dv
      refine ⟨_, rfl, Nat.Coprime.coprime_dvd_left dv (Nat.Coprime.mul_left (cop_fac pt big2)
        (cop_fac pt' (lt_of_lt_of_le (lt_primeOrderBound m') big1.le))), ?_⟩
      have := Nat.le_of_dvd (Nat.mul_pos pt.pos pt'.pos) dv
      have : m'.factorial * ((Gal K₁).relIndex (Ine P) * (h + 1)) ≤ m'.factorial * (t j * t' j * (h + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
      omega
    · rw [if_neg c, Subgroup.relIndex_eq_one.2 (fun g _ => Gal_bot g)] at e1
      refine ⟨1, e1.symm, Nat.coprime_one_left _, ?_⟩
      by_contra z
      exact hS (sm l lp (by nlinarith))

end

end mt2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType)

section
variable {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} {ix : Ideal Zb → Fin 3} {i : Fin 3} {P : Ideal Zb}
  {m m' h n : ℕ} {q t t' : Fin 3 → ℕ} {S : Finset ℕ}

lemma typePlaces_self (y : ThreeTypePlaces m m' h K T ix q t t' S) {Q : Ideal Zb} (hQ : Q ∈ T) : Q ∈ PlacesOverIndex K T ix (ix Q) :=
  ⟨y.reps.1 Q hQ, Q, hQ, rfl, 1, one_mem _, (one_smul _ _).symm⟩

theorem range_and_ap_of_threeTypePlaces (hLo : PolarisedDeformation.K.Lo) (on : Odd n) (n1 : 1 < n) (fd : Fd K) (y : ThreeTypePlaces m m' h K T ix q t t' S)
    {e : Ideal Zb → ℕ} {θ : Ideal Zb → G → ℂˣ} {π : Cusp K (Fin n)} (ia : IsWeightZeroTypedForm T e θ π) : Rg π ∧ HasArithmeticProgressionWeights π 1 := by
  have lo := hLo n K π ⊥ (by omega) fd ia.1.1.1
  have ap := (lo.1.1 ia.1).2
  refine ⟨⟨on, n1, fd, ia.1.1, lo.2.1 1 one_pos on ap, fun P hP => ?_⟩, ap⟩
  by_cases c : GreenbergWilesCohomology.Out (kp K) T P
  · exact .inr (ia.2.1 P hP c)
  · obtain ⟨i, hi⟩ := exists_mem_typePlaces_of_not_out (ix := ix) hP c
    exact .inl (typePlaces_spl fd y hi)

theorem isTypedIwahoriForm_union_typePlaces (hLo : PolarisedDeformation.K.Lo) {u : ℕ} (fd : Fd K) {π : Cusp K (Fin n)} {ε : Fin 3 → ℕ} {θ : Ideal Zb → G → ℂˣ}
    {j a b : Fin 3} (rg : Rg π) (ap : HasArithmeticProgressionWeights π u) (sph : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out (kp K) T P → Sph π P)
    (ty : ∀ Q ∈ T, IsDepthZeroSupercuspidalType π Q (ε (ix Q)) (θ Q)) (pε : ∀ i, (ε i).Prime ∧ PrimeOrderBound n < ε i)
    (cov : ∀ i, i = a ∨ i = b ∨ i = j) :
    IsTypedIwahoriForm π u 1 (PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b ∪ PlacesOverIndex K T ix j) ∅ := by
  have n0 : 0 < n := by have := rg.one; omega
  have t1 : ∀ i, ∀ P ∈ PlacesOverIndex K T ix i, HasLargePrimeOrderType π 1 P := fun i P hP => by
    obtain ⟨ϑ, it⟩ := exists_depthZero_type_of_mem_Tp hLo n0 fd rg.conjSelfDual₂ ty hP
    exact ⟨ε i, ϑ, (pε i).1, (pε i).2, (pε i).1.ne_one, it⟩
  refine ⟨rg, ap, ?_, fun P hP c _ => sph P hP ?_, fun P h => h.elim⟩
  · rintro P ((h | h) | h)
    exacts [t1 _ P h, t1 _ P h, t1 _ P h]
  · by_contra o
    obtain ⟨i, hi⟩ := exists_mem_typePlaces_of_not_out (ix := ix) hP o
    rcases cov i with rfl | rfl | rfl
    exacts [c (.inl (.inl hi)), c (.inl (.inr hi)), c (.inr hi)]

theorem hasLargePrimeOrderType_of_mem_union (hLo : PolarisedDeformation.K.Lo) {l : ℕ} (fd : Fd K) {π : Cusp K (Fin n)} {ε : Fin 3 → ℕ} {θ : Ideal Zb → G → ℂˣ}
    {j a b : Fin 3} (aj : a ≠ j) (bj : b ≠ j) (n0 : 0 < n) (c : IsUnitaryConjSelfDual π) (ty : ∀ Q ∈ T, IsDepthZeroSupercuspidalType π Q (ε (ix Q)) (θ Q))
    (pε : ∀ i, (ε i).Prime ∧ PrimeOrderBound n < ε i) (ne : ∀ i, i ≠ j → l ≠ ε i) :
    ∀ P ∈ PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b, HasLargePrimeOrderType π l P := by
  have t1 : ∀ i, i ≠ j → ∀ P ∈ PlacesOverIndex K T ix i, HasLargePrimeOrderType π l P := fun i hi P hP => by
    obtain ⟨ϑ, it⟩ := exists_depthZero_type_of_mem_Tp hLo n0 fd c ty hP
    exact ⟨ε i, ϑ, (pε i).1, (pε i).2, (ne i hi).symm, it⟩
  rintro P (h | h)
  exacts [t1 _ aj P h, t1 _ bj P h]

theorem isDivisionPlaceSet_of_threeTypePlaces {l : ℕ} [Fact l.Prime] (fd : Fd K) (y : ThreeTypePlaces m m' h K T ix q t t' S) {j a b : Fin 3} (ab : a ≠ b) (aj : a ≠ j)
    (bj : b ≠ j) (hl : ∀ i, i ≠ j → l ≠ q i) : IsDivisionPlaceSet l m K (PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b) := by
  have lp : l.Prime := Fact.out
  have sp : ∀ P ∈ PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b, Spl K P := by
    rintro P (h | h)
    exacts [typePlaces_spl fd y h, typePlaces_spl fd y h]
  refine ⟨⟨fun P h => h.elim (·.1) (·.1), sp, ?_, ⟨{q a, q b}, ?_⟩, ?_⟩, ?_, ?_⟩
  · rintro P (h | h)
    exacts [notMem_of_threeTypePlaces y h lp (hl a aj), notMem_of_threeTypePlaces y h lp (hl b bj)]
  · rintro P (h | h) o
    · exact o (q a) (by simp) (y.pr a).1 (prime_mem_of_threeTypePlaces y h)
    · exact o (q b) (by simp) (y.pr b).1 (prime_mem_of_threeTypePlaces y h)
  · rintro P (h | h) g hg
    exacts [.inl (smul_mem_typePlaces fd h hg), .inr (smul_mem_typePlaces fd h hg)]
  · obtain ⟨Q, hQ, ea⟩ := y.sur a
    obtain ⟨Q', hQ', eb⟩ := y.sur b
    have h1 := typePlaces_self y hQ
    have h2 := typePlaces_self y hQ'
    rw [ea] at h1
    rw [eb] at h2
    exact ⟨Q, .inl h1, Q', .inr h2, typePlaces_far y ab h1 h2, by simp, by simp⟩
  · rintro P (h | h)
    · rw [typePlaces_qq fd y h]; exact (y.pr a).2.2.2.2.2.2.1
    · rw [typePlaces_qq fd y h]; exact (y.pr b).2.2.2.2.2.2.1

end

variable {l : ℕ} [Fact l.Prime]

theorem red_pow {n e q : ℕ} {ι : Ql l ≃+* ℂ} {K : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} {ϑ : G → ℂˣ}
    (h : InT ι K P R (charPowerOrbit n q ϑ)) (he : ∀ g ∈ Ine P ⊓ Gal K, ϑ g ^ e = 1) :
    ∀ g ∈ Ine P ⊓ Gal K, red R g ^ e = 1 := fun g hg => by
  obtain ⟨χ, Y, a, b⟩ := h
  have c : ∀ j, χ j g ^ e = 1 := fun j => by
    have : χ j ∈ charPowerOrbit n q ϑ := a ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 this
    rw [← hi]
    show (((ϑ g ^ q ^ i : ℂˣ) : ℂ)) ^ e = 1
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, he g hg, one_pow, Units.val_one]
  have d : ((Y * gen R g * Y⁻¹) ^ e).val = 1 := by
    apply Matrix.map_injective ι.injective
    show ((Y * gen R g * Y⁻¹) ^ e).val.map ι = Matrix.map 1 ι
    have hm : (ι : Ql l →+* ℂ).mapMatrix ((Y * gen R g * Y⁻¹) ^ e).val = (Matrix.diagonal fun j => χ j g) ^ e := by
      rw [Units.val_pow_eq_pow_val, map_pow]
      congr 1
      exact b g hg
    have hm' : ((Y * gen R g * Y⁻¹) ^ e).val.map ι = (Matrix.diagonal fun j => χ j g) ^ e := hm
    rw [hm', Matrix.diagonal_pow]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, c]
  have d' : (Y * gen R g * Y⁻¹) ^ e = 1 := Units.ext d
  have d2 : gen R g ^ e = 1 := by
    have : Y * gen R g ^ e * Y⁻¹ = 1 := by rw [← conj_pow]; exact d'
    simpa [mul_inv_eq_one] using this
  have d3 : R g ^ e = 1 := gen_inj (by rw [map_pow, map_one]; exact d2)
  have : red R g ^ e = Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) (R g ^ e) := by
    simp [red, map_pow]
  rw [this, d3, map_one]

theorem box_mono {n h h' : ℕ} {K : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} (b : IsCrystallineWeightsInInterval h K P R) (le : h ≤ h') :
    IsCrystallineWeightsInInterval h' K P R := by
  obtain ⟨c, M, a, d, f⟩ := b
  refine ⟨c, M, a, d, fun j hj x hx => ⟨(f j hj x hx).1, ?_⟩⟩
  have := (f j hj x hx).2
  have : (h : ℤ) ≤ h' := by exact_mod_cast le
  omega

end mt2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType)

variable {l : ℕ} [Fact l.Prime]

theorem bigS_image_of_iso {n : ℕ} {H H' : Subgroup G} {r s : Rep n (kl l)} (hle : H ≤ H') (i : Iso H' r s)
    (b : TameTaylorWilesSystems.IsBigSimpleModCentre (r '' (H : Subgroup G))) : TameTaylorWilesSystems.IsBigSimpleModCentre (s '' (H : Subgroup G)) := by
  obtain ⟨X, hX⟩ := i
  obtain ⟨f, F', N₀, H₀, H₁, Y, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := b
  refine ⟨f, F', N₀, H₀.map (MulAut.conj X).toMonoidHom, H₁, Y * X⁻¹, c1, c2, c3, ?_, ?_, ?_, c7, c8, c9, c10, c11⟩
  · ext g
    simp only [Subgroup.coe_map, Set.mem_image, SetLike.mem_coe, c4]
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨h, hh, by rw [hX h (hle hh)]; rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨_, ⟨h, hh, rfl⟩, by rw [hX h (hle hh)]; rfl⟩
  · rw [c5, Subgroup.map_map]
    congr 1
    ext g : 1
    simp [mul_assoc]
  · have := c6
    exact Finite.of_surjective (fun x : H₀ => (⟨_, Subgroup.mem_map_of_mem _ x.2⟩ : H₀.map (MulAut.conj X).toMonoidHom))
      (by rintro ⟨_, h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩)

theorem rep_of (hG : K.GaloisCompatibilityAwayFromEll) (hLo : K.Lo) {n : ℕ} {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin n)}
    {D : Set (Ideal Zb)} (rg : Rg π) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (ty : ∀ P ∈ D, HasLargePrimeOrderType π l P) :
    ∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) ∧ Cmp π ι R := by
  have n0 : 0 < n := by have := rg.one; omega
  obtain ⟨P₁, h1, P₂, h2, far, -, -⟩ := two
  obtain ⟨e₁, ϑ₁, -, -, -, t₁⟩ := ty P₁ h1
  obtain ⟨e₂, ϑ₂, -, -, -, t₂⟩ := ty P₂ h2
  have g := hG l n K ι π P₁ rg (dv.spl _ h1) (isSupercuspidalAt_of_depthZeroType hLo n0 rg.fd rg.conjSelfDual₂.1 t₁) (dv.ne _ h1)
  obtain ⟨R, att, irr⟩ := g.2 P₂ e₂ ϑ₂ far (dv.spl _ h2) (dv.ne _ h2) t₂
  have ss := AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (Irr.mono irr (loc_le (k := K) (P := P₂)))
  exact ⟨R, att, ss, g.1 R att ss⟩

theorem exists_tyG_of_semisimple (hLo : K.Lo) (hGt : K.InertialTypeCompatibility) {n : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {π : Cusp K (Fin n)} {R : Rep n (Ol l)} {D : Set (Ideal Zb)} {P : Ideal Zb} (rg : Rg π) (ty : ∀ P ∈ D, HasLargePrimeOrderType π l P)
    (att : IsAttachedIntegerExponent π ι (hf n) R) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (hP : P ∈ D) :
    ∃ e, TyG ι K P R e := by
  have n0 : 0 < n := by have := rg.one; omega
  have sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo n0 rg.fd rg.conjSelfDual₂.1 t
  obtain ⟨e, ϑ, pe, je, ne, it⟩ := ty P hP
  exact ⟨e, pe, je, ne, dv.max _ hP, dv.ne _ hP, ϑ, it.1, it.2.1, it.2.2.1,
    inertialType_of_potentiallyPrincipalSeries hGt rg att ss dv two sc (dv.max _ hP) (dv.ne _ hP) it.2.2.2⟩

theorem big_one (hGt : K.InertialTypeCompatibility) (hLo : K.Lo) (hP92 : H.ResidualImageDichotomy) {K K₁ : Fld} [NumberField K] {T : Finset (Ideal Zb)}
    {ix : Ideal Zb → Fin 3} {m m' h n u e : ℕ} {q t t' : Fin 3 → ℕ} {S : Finset ℕ} (y : ThreeTypePlaces m m' h K T ix q t t' S)
    (hn : n.Prime) (n2 : n ≠ 2) (nm : n ≤ m') {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {R : Rep n (Ol l)}
    {D Z : Set (Ideal Zb)} {Q : Ideal Zb} (fm : IsTypedIwahoriForm π u 1 (D ∪ Z) ∅) (att : IsAttachedIntegerExponent π ι (hf n) R)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (cmp : Cmp π ι R) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (hQ : Q ∈ T)
    (tg : TyG ι K Q R e) (le : K ≤ K₁) (f1 : FiniteDimensional ℚ K₁)
    (rel : l ∉ S → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ e', e' = (Gal K₁).relIndex (Ine P) ∧
      e'.Coprime m'.factorial ∧ m'.factorial * (e' * (h + 1)) + 1 < l)
    (box : l ∉ S → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsCrystallineWeightsInInterval h K₁ P R) :
    TameTaylorWilesSystems.IsBigSimpleModCentre (red R '' (Gal K ⊓ Gal (cyc l) : Subgroup G)) := by
  have rg := fm.rg
  have n0 := hn.pos
  have lp : l.Prime := Fact.out
  have sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := fm.ty P (.inl h)
    exact isSupercuspidalAt_of_depthZeroType hLo n0 rg.fd rg.conjSelfDual₂.1 t
  have fl := Nat.factorial_le nm
  refine (hP92 l n h K ι R Q e hn n2 inferInstance att.1 tg).2 S (fun P' hP' o => ⟨fun hl => ?_, fun hl => ?_⟩)
    fun Ω fΩ KΩ rk un => y.om Ω fΩ KΩ (rk.trans fl) un Q hQ
  · by_cases c : P' ∈ D ∪ Z
    · obtain ⟨e₁, ϑ, pe, je, -, it⟩ := fm.ty P' c
      exact ⟨e₁, cop_fac pe ((lt_primeOrderBound n).trans je), red_pow (inertialType_of_potentiallyPrincipalSeries hGt rg att ss dv two sc hP' hl it.2.2.2) it.1.2.2.1⟩
    · have sp := fm.sph P' hP' c (by simp)
      obtain ⟨Q', hQ', -, far⟩ := two_far two hP'
      have un := (((cmp.2 P' hP' ⟨Q', dv.spl _ hQ', sc _ hQ', dv.ne _ hQ', far⟩).1 hl).1 sp).1
      exact ⟨1, Nat.coprime_one_left _, fun g hg => by rw [pow_one]; exact mt1.red_one (un g hg)⟩
  · have lS : l ∉ S := fun z => o l z lp hl
    obtain ⟨e', he, cp, bd⟩ := rel lS P' hP' hl
    refine ⟨K₁, e', le, f1, box lS P' hP' hl, he, cp.coprime_dvd_right (Nat.factorial_dvd_factorial nm), ?_⟩
    have := Nat.mul_le_mul_right (e' * (h + 1)) fl
    omega

theorem isTemperedSpherical_of_split_rootField (hUp : K.Up) (hLo : K.Lo) {K K' : Fld} [NumberField K] [NumberField K'] {T : Finset (Ideal Zb)}
    {ix : Ideal Zb → Fin 3} {m m' h n : ℕ} {q t t' ε : Fin 3 → ℕ} {S : Finset ℕ} {θ : Ideal Zb → G → ℂˣ}
    (fd : Fd K) (y : ThreeTypePlaces m m' h K T ix q t t' S) {j : Fin 3} {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)}
    (n0 : 0 < n) (c : IsUnitaryConjSelfDual π) (ty : ∀ Q ∈ T, IsDepthZeroSupercuspidalType π Q (ε (ix Q)) (θ Q)) (pε : (ε j).Prime) (eq : ε j = t j ∨ ε j = t' j)
    (twr : FieldTower₃ K K') (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb} (hP : P ∈ PlacesOverIndex K T ix j)
    (lo : loc K' P ≤ Gal (rt (t j) (t' j) (q j))) : IsTemperedSpherical π' P := by
  have := hP.1
  obtain ⟨ϑ, it⟩ := exists_depthZero_type_of_mem_Tp hLo n0 fd c ty hP
  have ne : ε j ≠ q j := by
    rcases eq with e | e <;> rw [e]
    · exact t_ne_q y j
    · exact t'_ne_q y j
  exact isTemperedSpherical_rt hUp fd twr c.1 u' bc it pε (y.pr j).1 eq (notMem_of_threeTypePlaces y hP pε ne) (prime_mem_of_threeTypePlaces y hP)
    ((Ine_le_Dec P).trans (typePlaces_dec fd y hP)) lo

end mt2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType
  disj_trans disj_mono)

variable {l : ℕ} [Fact l.Prime] in
lemma irr_l {m n : ℕ} {H : Subgroup G} {a : Rep m (Ol l)} {b : Rep n (Ol l)} (h : Irr H (red (tn a b))) (n0 : 0 < n) :
    Irr H (red a) := by
  have e : red (tn a b) = tn (red a) (red b) := funext (mt1.red_tensor a b)
  rw [e] at h
  exact mh1.irr_left h n0

lemma k_lt {m m' k a b c : ℕ} (km : 0 < m) (m'0 : 0 < m') (ha : 0 < a) (hb : 0 < b)
    (h : m'.factorial * (a * b * (m' * (m ^ 2 * k) + 1)) + 1 < c) : k < c := by
  have f1 : 1 ≤ m'.factorial := Nat.factorial_pos _
  have e1 : k ≤ m ^ 2 * k := Nat.le_mul_of_pos_left _ (pow_pos km 2)
  have e2 : m ^ 2 * k ≤ m' * (m ^ 2 * k) := Nat.le_mul_of_pos_left _ m'0
  have e3 : m' * (m ^ 2 * k) + 1 ≤ a * b * (m' * (m ^ 2 * k) + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
  have e4 : a * b * (m' * (m ^ 2 * k) + 1) ≤ m'.factorial * (a * b * (m' * (m ^ 2 * k) + 1)) :=
    Nat.le_mul_of_pos_left _ f1
  omega

theorem _root_.PolarisedDeformation.M.link (hFl : K.Fl) (hKill : K.Kill) (hUp : K.Up) (hAt : K.At) (hBc : K.BaseChangeSupercuspidalSplit) (hLo : K.Lo)
    (hGt : K.InertialTypeCompatibility) (hTy : K.TypeIrreducibleModEll) (hG : K.GaloisCompatibilityAwayFromEll) (hHtw : M.Htw) (hP92 : H.ResidualImageDichotomy) (hIrrT : H.IrreducibleOverCyclotomic) (hIm : H.ImUp)
    (hW2 : W2) (hHs : M.HarrisStepTensorProduct) (hPbc : M.Pbc) (hPde : M.Pde) : M.Link := by
  intro l m m' k _ K _ ι T ix q t t' S θ θ' x y π' pm fd y3 ax ay rg' ap' sph' ty' cg pt
  have lp : l.Prime := Fact.out
  have hm := pm.pm
  have hm' := pm.pm'
  have pk := pm.pk
  have m2 := pm.m2
  have m'2 : m' ≠ 2 := by have := hm.two_le; have := pm.lt; omega
  have mo : Odd m := hm.odd_of_ne_two m2
  have m1 : 1 < m := hm.one_lt
  have m0 : 0 < m := hm.pos
  have m'0 : 0 < m' := hm'.pos
  obtain ⟨j, a, b, ab, aj, bj, cov, hl⟩ := exists_fin_three_index_ne_triple y3.inj l
  obtain ⟨rgx, apx⟩ := range_and_ap_of_threeTypePlaces hLo mo m1 fd y3 ax
  obtain ⟨rgy, apy⟩ := range_and_ap_of_threeTypePlaces hLo mo m1 fd y3 ay
  have pε : ∀ i, (t i).Prime ∧ PrimeOrderBound m < t i := fun i => ⟨(y3.pr i).2.1, (y3.pr i).2.2.2.1⟩
  have pε' : ∀ i, (t' i).Prime ∧ PrimeOrderBound m' < t' i := fun i => ⟨(y3.pr i).2.2.1, (y3.pr i).2.2.2.2.1⟩
  have fx := isTypedIwahoriForm_union_typePlaces (ε := t) (a := a) (b := b) (j := j) hLo fd rgx apx ax.2.1 ax.2.2 pε cov
  have fy := isTypedIwahoriForm_union_typePlaces (ε := t) (a := a) (b := b) (j := j) hLo fd rgy apy ay.2.1 ay.2.2 pε cov
  have fp := isTypedIwahoriForm_union_typePlaces (ε := t') (a := a) (b := b) (j := j) hLo fd rg' ap' sph' ty' pε' cov
  have tx := hasLargePrimeOrderType_of_mem_union (ε := t) (l := l) hLo fd aj bj m0 rgx.conjSelfDual₂ ax.2.2 pε fun i h => (hl i h).2.1
  have tY := hasLargePrimeOrderType_of_mem_union (ε := t) (l := l) hLo fd aj bj m0 rgy.conjSelfDual₂ ay.2.2 pε fun i h => (hl i h).2.1
  have tp := hasLargePrimeOrderType_of_mem_union (ε := t') (l := l) hLo fd aj bj m'0 rg'.conjSelfDual₂ ty' pε' fun i h => (hl i h).2.2
  have dg := isDivisionPlaceSet_of_threeTypePlaces (l := l) fd y3 ab aj bj fun i h => (hl i h).1
  set D := PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b with hD
  set Z := PlacesOverIndex K T ix j with hZ
  obtain ⟨dv, two, hq⟩ := id dg
  obtain ⟨rx, ax', sx, cx⟩ := rep_of hG hLo ι rgx dv two tx
  obtain ⟨ry, ay', sy, -⟩ := rep_of hG hLo ι rgy dv two tY
  obtain ⟨r', ap'', sp, cp⟩ := rep_of hG hLo ι rg' dv two tp
  obtain ⟨X₁, fX₁, gX₁, KX₁, -, -, up₁⟩ := hIm l m K rx fd ax'.1
  obtain ⟨X₂, fX₂, gX₂, KX₂, -, -, up₂⟩ := hIm l m' K r' fd ap''.1
  obtain ⟨X₃, fX₃, gX₃, KX₃, -, -, up₃⟩ := hIm l (m * m') K (tn rx r') fd (mt1.isRep_tensor₂ ax'.1 ap''.1)
  obtain ⟨X, hX⟩ : ∃ X, X = X₁ ⊔ X₂ ⊔ X₃ := ⟨_, rfl⟩
  have fX : FiniteDimensional ℚ X := hX ▸ fd_sup (fd_sup fX₁ fX₂) fX₃
  have gX : GalOver ⊥ X := hX ▸ galOver_sup (galOver_sup gX₁ gX₂) gX₃
  have l1 : X₁ ≤ X := hX ▸ le_sup_left.trans le_sup_left
  have l2 : X₂ ≤ X := hX ▸ le_sup_right.trans le_sup_left
  have l3 : X₃ ≤ X := hX ▸ le_sup_right
  obtain ⟨K₁, t1, fd1, dj1, sD, sZ, sL, rel⟩ := field1 hFl lp fd fX gX (KX₁.trans l1) y3 m0 aj bj fun i h => (hl i h).1
  have le1 := le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := fd1.1.fd
  have : NumberField K₁ := nf K₁
  have loD : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P h => (sD P h).2 ▸ loc_le
  obtain ⟨x₁, ux₁, bx₁, fx₁, ax₁, sx₁, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := Z) (K₁ := K₁) hUp hAt hBc hLo hGt hTy
    (rt (t j) (t' j) (q j)) fx tx ax' sx dv two t1 loD (fun P h => (sZ P h).2)
    fun π' u b P h s _ => isTemperedSpherical_of_split_rootField hUp hLo fd y3 m0 rgx.conjSelfDual₂ ax.2.2 (pε j).1 (.inl rfl) t1 u b h s
  obtain ⟨y₁, uy₁, by₁, fy₁, ay₁, sy₁, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := Z) (K₁ := K₁) hUp hAt hBc hLo hGt hTy
    (rt (t j) (t' j) (q j)) fy tY ay' sy dv two t1 loD (fun P h => (sZ P h).2)
    fun π' u b P h s _ => isTemperedSpherical_of_split_rootField hUp hLo fd y3 m0 rgy.conjSelfDual₂ ay.2.2 (pε j).1 (.inl rfl) t1 u b h s
  obtain ⟨p₁, up₁', bp₁, fp₁, ap₁, sp₁, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := Z) (K₁ := K₁) hUp hAt hBc hLo hGt hTy
    (rt (t j) (t' j) (q j)) fp tp ap'' sp dv two t1 loD (fun P h => (sZ P h).2)
    fun π' u b P h s _ => isTemperedSpherical_of_split_rootField hUp hLo fd y3 m'0 rg'.conjSelfDual₂ ty' (pε' j).1 (.inr rfl) t1 u b h s
  have dv1 : IsSplitPlaceSetAwayFromEll l K₁ D := mt1.isSplitPlaceSetAwayFromEll_of_le fd fd1 le1 dv
  have qD : ∀ P ∈ D, GaloisComparison.qq K₁ P = GaloisComparison.qq K P := fun P h => residueCard_eq_of_split₂ le1 (dv.max P h) (loD P h)
  have dg1 : IsDivisionPlaceSet l m K₁ D := ⟨dv1, two, fun P h => by rw [qD P h]; exact hq P h⟩
  have kD : ∀ P ∈ D, (k : Zb) ∉ P := by
    have kq : ∀ i, k ≠ q i := fun i => by
      have := k_lt m0 m'0 (pε i).1.pos (pε' i).1.pos (y3.pr i).2.2.2.2.2.2.2.1
      omega
    rintro P (h | h)
    exacts [notMem_of_threeTypePlaces y3 h pk (kq a), notMem_of_threeTypePlaces y3 h pk (kq b)]
  have mh : m ≤ m' * (m ^ 2 * k) := by
    have a1 : 1 ≤ m ^ 2 * k := Nat.mul_pos (pow_pos m0 2) pk.pos
    have := pm.lt
    nlinarith
  have kD1 : ∀ P ∈ D, ((1 : ℕ) : Zb) ∉ P := fun P h z =>
    (dv.max P h).ne_top (Ideal.eq_top_of_isUnit_mem _ (x := 1) (by simpa using z) isUnit_one)
  have boxx : l ∉ S → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsCrystallineWeightsInInterval (m' * (m ^ 2 * k)) K₁ P rx := fun _ P hP hlP =>
    box_mono (hHtw l m m 1 0 K₁ ι x₁ rx D hm hm m2 le_rfl (.inl rfl) odd_one hm.ne_one.symm hm.ne_one.symm
      (by omega) (by simp) (fun z => absurd (by simpa using z) lp.ne_one) dg1 kD1
      (by simpa using fx₁) ax₁ sx₁ P hP hlP).1 (by simpa using mh)
  have boxp : l ∉ S → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsCrystallineWeightsInInterval (m' * (m ^ 2 * k)) K₁ P r' := fun hS P hP hlP => by
    have nd : ¬ l ∣ m ^ 2 * k := fun z => by
      have h1 := Nat.le_of_dvd (Nat.mul_pos (pow_pos m0 2) pk.pos) z
      have h2 : m ^ 2 * k ≤ m' * (m ^ 2 * k) := Nat.le_mul_of_pos_left _ m'0
      have h3 : m' * (m ^ 2 * k) + 1 ≤ m'.factorial * (m' * (m ^ 2 * k) + 1) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      exact hS (y3.small l lp (.inl (by omega)))
    exact (hHtw l m' m k 2 K₁ ι p₁ r' D hm' hm m2 pm.lt.le (.inr pk) (pk.odd_of_ne_two pm.k2) pm.km pm.km' (by omega)
      (fun _ => pm.lt.ne') (fun z => absurd z nd) dg1 kD fp₁ ap₁ sp₁ P hP hlP).1
  obtain ⟨Qa, hQa, ea⟩ := y3.sur a
  have hQ : Qa ∈ D := .inl (ea ▸ typePlaces_self y3 hQa)
  obtain ⟨e₁, tg₁⟩ := exists_tyG_of_semisimple hLo hGt rgx tx ax' sx dv two hQ
  obtain ⟨e₂, tg₂⟩ := exists_tyG_of_semisimple hLo hGt rg' tp ap'' sp dv two hQ
  have bigx := big_one hGt hLo hP92 y3 hm m2 pm.lt.le fx ax' sx cx dv two hQa tg₁ le1 inferInstance rel boxx
  have bigp := big_one hGt hLo hP92 y3 hm' m'2 le_rfl fp ap'' sp cp dv two hQa tg₂ le1 inferInstance rel boxp
  obtain ⟨-, -, i2⟩ := hIrrT l m K ι rx Qa e₁ hm m2 inferInstance ax'.1 tg₁ (.inl bigx)
  have itn := i2 m' e₂ r' hm' m'2 pm.lt.ne ap''.1 tg₂ (.inl bigp)
  have ux := rgx.conjSelfDual₂.1
  have uy := rgy.conjSelfDual₂.1
  have up := rg'.conjSelfDual₂.1
  have itn₁ := (up₃ X K₁ l3 le1 dj1).2.2 itn
  have ixy := ((hAt l m K ι x (hf m) rx m0 ux ax').2.2.2.2.2.2.1 y ry fd rfl ay' cg).2
    (Irr.mono (irr_l itn m'0) inf_le_left)
  have irx₁ : Irr (Gal K₁) (red rx) := Irr.mono (irr_l itn₁ m'0) inf_le_left
  have iry₁ := AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso (ixy.mono (Gal_anti le1)) irx₁
  obtain ⟨P₁, hP₁, -⟩ := id two
  have scy₁ : ∀ P ∈ D, IsSupercuspidalAt₂ y₁ P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := fy₁.ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo m0 fd1 uy₁ t
  obtain ⟨π₃, c3, ap3, cg3, ut3, s3⟩ := hW2 l m 1 (m * k) K₁ ι y₁ D fy₁.rg fy₁.ap (Nat.mul_pos m0 pk.pos) dv1 ⟨P₁, hP₁⟩
    scy₁ (fun P hP hlP => let ⟨_, h⟩ := (sL P hP hlP).2; ⟨(sL P hP hlP).1, h⟩) (fun P hP c => fy₁.sph P hP c (by simp))
  have ty3 : ∀ P ∈ D, HasLargePrimeOrderType π₃ l P := fun P h => by
    obtain ⟨e, ϑ, pe, je, ne, it⟩ := fy₁.ty P h
    exact ⟨e, ϑ, pe, je, ne, ((hLo m K₁ π₃ P m0 fd1 c3.1).2.2.2.2.2.2.2.2.2.1 y₁ uy₁ (ut3 P h)).2.2 e ϑ it⟩
  have rg3 : Rg π₃ := ⟨mo, m1, fd1, c3, (hLo m K₁ π₃ ⊥ m0 fd1 c3.1).2.1 (m * k) (Nat.mul_pos m0 pk.pos) mo ap3, fun P hP => by
    by_cases c : P ∈ D
    · exact .inl (dv1.spl P c)
    by_cases d : (l : Zb) ∈ P
    · exact .inl (sL P hP d).1
    · exact .inr ((s3 P hP c).1 d)⟩
  obtain ⟨r₃, a3, -, -⟩ := rep_of hG hLo ι rg3 dv1 two ty3
  have i3 := ((hAt l m K₁ ι y₁ (hf m) ry m0 uy₁ ay₁).2.2.2.2.2.2.1 π₃ r₃ fd1 rfl a3 cg3).2 iry₁
  obtain ⟨N, fN, gN, kN⟩ := hKill m K₁ π₃ {P | P.IsMaximal ∧ (l : Zb) ∈ P} {l} fd1 c3.1 fun P h o => o l (by simp) lp h.2
  obtain ⟨B₀, hB₀⟩ := dv.fin
  have hS : ∀ P ∈ D ∪ {P | P.IsMaximal ∧ (l : Zb) ∈ P}, P.IsMaximal ∧ ¬ Off (insert l B₀) P := by
    rintro P (h | ⟨h, h'⟩)
    · exact ⟨dv.max P h, fun o => hB₀ P h fun p hp => o p (Finset.mem_insert_of_mem hp)⟩
    · exact ⟨h, fun o => o l (Finset.mem_insert_self _ _) lp h'⟩
  obtain ⟨K₂, t2, fd2, -, dj2, s2⟩ := enlargeN hFl fd1 (X := X ⊔ K₁) (fd_sup fX inferInstance)
    (mh1.galOver_sup fd1.1 rfl gX (inf_le_left.trans le_sup_right)) hS (fun P => if (l : Zb) ∈ P then N else ⊥)
    (fun P _ => finiteDimensional_galOver_ite _ N fN gN) (fun P hP g hg => ⟨by
      rcases hP with h | ⟨h, h'⟩
      · exact .inl (dv1.inv P h g hg)
      · exact .inr ⟨smul_max g h, nat_mem_smul.2 h'⟩, by simp only [nat_mem_smul]⟩)
  have le2 := le_of_fieldTower₃ t2
  have : FiniteDimensional ℚ K₂ := fd2.1.fd
  have : NumberField K₂ := nf K₂
  have loD2 : ∀ P ∈ D, loc K₁ P ≤ Gal K₂ := fun P h => by
    have e := (s2 P (.inl h)).2
    rw [if_neg (dv.ne P h)] at e
    exact (e.trans (inf_eq_left.2 fun x _ => Gal_bot x)) ▸ loc_le
  have lL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K₂ P ≤ Gal N := fun P h h' => by
    have e := (s2 P (.inr ⟨h, h'⟩)).2
    rw [if_pos h'] at e
    rw [e]
    exact inf_le_right
  obtain ⟨x₂, ux₂, bx₂, fx₂, ax₂, sx₂, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := ∅) (K₁ := K₂) (u := 1) (l₀ := l) hUp hAt hBc hLo hGt hTy ⊥
    (by rw [Set.union_empty]; exact fx₁) fx₁.ty ax₁ sx₁ dv1 two t2 loD2 (by simp) (by simp)
  obtain ⟨y₂, uy₂, by₂, fy₂, ay₂, sy₂, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := ∅) (K₁ := K₂) (u := 1) (l₀ := l) hUp hAt hBc hLo hGt hTy ⊥
    (by rw [Set.union_empty]; exact fy₁) fy₁.ty ay₁ sy₁ dv1 two t2 loD2 (by simp) (by simp)
  obtain ⟨p₂, up₂', bp₂, fp₂, ap₂, sp₂, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := ∅) (K₁ := K₂) (u := m ^ 2 * k) (l₀ := l) hUp hAt hBc hLo hGt hTy ⊥
    (by rw [Set.union_empty]; exact fp₁) fp₁.ty ap₁ sp₁ dv1 two t2 loD2 (by simp) (by simp)
  obtain ⟨_, _, _, _, _, t3⟩ := ty3 P₁ hP₁
  obtain ⟨π₄, u4, b4⟩ := hBc m K₁ K₂ π₃ P₁ m0 fd1 t2 c3.1 (isSupercuspidalAt_of_depthZeroType hLo m0 fd1 c3.1 t3) (loD2 _ hP₁)
  have up4 := hUp m K₁ K₂ π₃ π₄ fd1 t2 c3.1 u4 b4
  have f4 : IsTypedIwahoriForm π₄ (m * k) l D ∅ := ⟨up4.2.2.2.2.1 rg3, (up4.2.2.2.2.2.1 _).1 ap3,
    fun P h => ty1_up hUp fd1 t2 c3.1 u4 b4 (dv.max P h) (loD2 P h) (ty3 P h), fun P hP c _ => by
      by_cases d : (l : Zb) ∈ P
      · exact (kN K₂ π₄ t2 u4 b4 P ⟨hP, d⟩ (lL P hP d)).1 ((s3 P hP c).2 d)
      · exact (up4.2.2.2.2.2.2 P).2.1 ((s3 P hP c).1 d), fun P h => h.elim⟩
  have a4 : IsAttachedIntegerExponent π₄ ι (hf m) r₃ := att_baseChange hAt m0 c3.1 a3 le2 b4
  have leK := le1.trans le2
  have tK := t1.trans t2
  have djK : LinearlyDisjointFromGalois K K₂ X := disj_trans dj1 (disj_mono dj2 le_sup_left)
  have bx : TameTaylorWilesSystems.IsBigSimpleModCentre (red rx '' (Gal K₂ ⊓ Gal (cyc l) : Subgroup G)) := by
    rw [(up₁ X K₂ l1 leK djK).1]; exact bigx
  have bp : TameTaylorWilesSystems.IsBigSimpleModCentre (red r' '' (Gal K₂ ⊓ Gal (cyc l) : Subgroup G)) := by
    rw [(up₂ X K₂ l2 leK djK).1]; exact bigp
  have itn₂ := (up₃ X K₂ l3 leK djK).2.2 itn
  have ix3 : Iso (Gal K₂) (red rx) (red r₃) := (ixy.mono (Gal_anti leK)).trans (i3.mono (Gal_anti le2))
  have b3 := bigS_image_of_iso inf_le_left ix3 bx
  have iref : Iso (Gal K₂ ⊓ Gal (cyc l)) (red r') (red r') := ⟨1, by simp⟩
  have irr3 := irreducible_reduction_tensorRep_of_iso itn₂ (ix3.mono inf_le_left) iref
  have irry := irreducible_reduction_tensorRep_of_iso itn₂ ((ixy.mono (Gal_anti leK)).mono inf_le_left) iref
  have imsx : Ims (2 * (m * k)) K₂ rx r' := ⟨.inl bx, .inl bp, itn₂, fun _ => ⟨bx, bp⟩⟩
  have ims3 : Ims (2 * (m * k)) K₂ r₃ r' := ⟨.inl b3, .inl bp, irr3, fun _ => ⟨b3, bp⟩⟩
  have s₃ : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K₂) (gen r₃) := AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen (Irr.mono (irr_l irr3 m'0) inf_le_left))
  have dv2 : IsSplitPlaceSetAwayFromEll l K₂ D := mt1.isSplitPlaceSetAwayFromEll_of_le fd1 fd2 le2 dv1
  have dg2 : IsDivisionPlaceSet l m K₂ D := ⟨dv2, two, fun P h => by
    rw [residueCard_eq_of_split₂ le2 (dv.max P h) (loD2 P h), qD P h]; exact hq P h⟩
  have bcx : IsWeakBaseChangeOf x x₂ := baseChange_trans₂ hAt m0 ux ux₁ ax' le1 le2 bx₁ bx₂
  have bcy : IsWeakBaseChangeOf y y₂ := baseChange_trans₂ hAt m0 uy uy₁ ay' le1 le2 by₁ by₂
  have bcp : IsWeakBaseChangeOf π' p₂ := baseChange_trans₂ hAt m'0 up up₁' ap'' le1 le2 bp₁ bp₂
  have loK : ∀ P ∈ D, loc K P ≤ Gal K₂ := fun P h => by
    rw [← (sD P h).2]; exact loD2 P h
  have ptY : PT y₂ p₂ := (hPbc l m m' K K₂ ι y π' y₂ p₂ _ _ ry r' fd tK uy up uy₂ up₂' bcy bcp ay' ap''
    (TensorProductLifting.irr_gen (Irr.mono irry inf_le_left))).2 pt fun P s s' => by
      by_cases c : P ∈ Z
      · exact .inr (.inl (isTemperedSpherical_of_split_rootField hUp hLo fd y3 m0 rgy.conjSelfDual₂ ay.2.2 (pε j).1 (.inl rfl) tK uy₂ bcy c
          ((loc_mono le2).trans (sZ P c).2)))
      refine .inl ⟨?_, ?_⟩
      · by_cases d : P ∈ D
        · exact (((hUp m K K₂ y y₂ fd tK uy uy₂ bcy).2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (loK P d)).1 s
        · exact fy.sph P s.1 (by simp [c, d]) (by simp)
      · by_cases d : P ∈ D
        · exact (((hUp m' K K₂ π' p₂ fd tK up up₂' bcp).2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (loK P d)).1 s'
        · exact fp.sph P s'.1 (by simp [c, d]) (by simp)
  have hs1 : PT π₄ p₂ := hHs l m m' k (m * k) 1 K₂ ι π₄ y₂ p₂ r₃ ry r' D pm (.inr ⟨rfl, rfl⟩) dg2 kD f4 fy₂ fp₂ a4 ay₂ ap₂
    s₃ sy₂ sp₂ ((ix3.symm).trans (ixy.mono (Gal_anti leK))) ims3 ptY
  have hs2 : PT x₂ p₂ := hHs l m m' k 1 (m * k) K₂ ι x₂ π₄ p₂ rx r₃ r' D pm (.inl ⟨rfl, rfl⟩) dg2 kD fx₂ f4 fp₂ ax₂ a4 ap₂
    sx₂ s₃ sp₂ ix3 imsx hs1
  obtain ⟨Pa, ha, Pb, hb, far, -, -⟩ := id two
  have ok : ∀ P ∈ D, Spl K P ∧ loc K P ≤ Gal K₂ ∧ HasLargePrimeOrderType x 1 P ∧ HasLargePrimeOrderType π' 1 P := fun P h =>
    ⟨dv.spl P h, loK P h, fx.ty P (.inl h), fp.ty P (.inl h)⟩
  exact (hPde m m' 1 (m ^ 2 * k) K K₂ x π' x₂ p₂ ![Pa, Pb] hm hm' pm.lt.ne tK rgx rg' apx ap' one_pos
    (by nlinarith [Nat.mul_pos (pow_pos m0 2) pk.pos, pk.pos, hm.two_le, Nat.le_mul_of_pos_right (m ^ 2) pk.pos])
    ux₂ up₂' bcx bcp (by simpa using far)
    (Fin.forall_fin_two.2 ⟨by simpa using ok Pa ha, by simpa using ok Pb hb⟩)).2 hs2

end mt2
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b4b
open mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType
  disj_trans disj_mono)

theorem relIndex_inertia_rootField_dvd {P : Ideal Zb} [hP : P.IsMaximal] {a q : ℕ} (ha : a.Prime) (hq : q.Prime)
    (aP : (a : Zb) ∉ P) : (Gal (rt a a q)).relIndex (Ine P) ∣ a := by
  have : NeZero a := ⟨ha.ne_zero⟩
  obtain ⟨x, hx⟩ := exists_root_prime (q := q) ha.pos hq
  have hx' : (x : Qb) ^ a = q := by simpa using congrArg (fun x : Zb => (x : Qb)) hx
  have x0 : (x : Qb) ≠ 0 := fun e => hq.ne_zero (by
    rw [e, zero_pow ha.ne_zero] at hx'
    exact_mod_cast hx'.symm)
  let f : Ine P →* Qbˣ := MonoidHom.mk' (fun g => kf _ x0 g) fun g g' => kf_mul (hz := x0) aP hx' g.2
  have hk : f.ker = (Gal (rt a a q)).subgroupOf (Ine P) := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_gal_radicalField_iff]
    constructor
    · intro e w hw
      have e1 := (kf_one_iff x0).1 e
      rcases hw with h | h
      · exact fix_all x0 aP hx' g.2 e1 h
      · exact fix_all x0 aP hx' g.2 e1 h
    · intro h
      exact (kf_one_iff x0).2 (h _ (.inl hx'))
  have hr : f.range ≤ rootsOfUnity a Qb := by
    rintro _ ⟨g, rfl⟩
    exact (mem_rootsOfUnity _ _).2 (kf_pow (hz := x0) hx' _)
  have c1 : Nat.card (rootsOfUnity a Qb) = a := HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _
  rw [Subgroup.relIndex, ← hk, Subgroup.index_ker, ← c1]
  have : Finite (rootsOfUnity a Qb) := Nat.finite_of_card_ne_zero (by rw [c1]; exact ha.ne_zero)
  exact Subgroup.card_dvd_of_le hr

theorem exists_fin_three_index_ne_pair {q t : Fin 3 → ℕ} (hinj : Function.Injective (Sum.elim q t)) (l : ℕ) :
    ∃ j a b : Fin 3, a ≠ b ∧ a ≠ j ∧ b ≠ j ∧ (∀ i, i = a ∨ i = b ∨ i = j) ∧
      ∀ i, i ≠ j → l ≠ q i ∧ l ≠ t i := by
  have key : ∃ j : Fin 3, ∀ i, i ≠ j → l ≠ q i ∧ l ≠ t i := by
    by_cases h : ∃ u, Sum.elim q t u = l
    · obtain ⟨u, hu⟩ := h
      refine ⟨Sum.elim id id u, fun i ne => ⟨fun e => ne ?_, fun e => ne ?_⟩⟩
      · obtain rfl : Sum.inl i = u := hinj (by simpa using e.symm.trans hu.symm)
        rfl
      · obtain rfl : Sum.inr i = u := hinj (by simpa using e.symm.trans hu.symm)
        rfl
    · exact ⟨0, fun i _ => ⟨fun e => h ⟨.inl i, e.symm⟩, fun e => h ⟨.inr i, e.symm⟩⟩⟩
  obtain ⟨j, hj⟩ := key
  have : ∀ j : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ a ≠ j ∧ b ≠ j ∧ ∀ i, i = a ∨ i = b ∨ i = j := by decide
  obtain ⟨a, b, h1, h2, h3, h4⟩ := this j
  exact ⟨j, a, b, h1, h2, h3, h4, hj⟩

section
variable {K F : Fld} [NumberField K] [NumberField F] {T : Finset (Ideal Zb)} {ix : Ideal Zb → Fin 3} {i : Fin 3}
  {P : Ideal Zb} {m h : ℕ} {q t : Fin 3 → ℕ} {S : Finset ℕ}

lemma t_ne (y : TypePlaceRepresentatives m h K F T ix q t S) (i : Fin 3) : t i ≠ q i := fun e => by
  have := @y.inj (.inr i) (.inl i) (by simpa using e)
  simp at this

lemma typePlaces_self (y : TypePlaceRepresentatives m h K F T ix q t S) {Q : Ideal Zb} (hQ : Q ∈ T) : Q ∈ PlacesOverIndex K T ix (ix Q) :=
  ⟨y.reps.1 Q hQ, Q, hQ, rfl, 1, one_mem _, (one_smul _ _).symm⟩

lemma prime_mem_of_typePlaceRepresentatives (y : TypePlaceRepresentatives m h K F T ix q t S) (hP : P ∈ PlacesOverIndex K T ix i) : (q i : Zb) ∈ P := by
  obtain ⟨_, Q, hQ, rfl, g, _, rfl⟩ := hP
  exact nat_mem_smul.2 (y.mem Q hQ)

lemma dec_le_of_typePlaceRepresentatives (y : TypePlaceRepresentatives m h K F T ix q t S) (hP : P ∈ PlacesOverIndex K T ix i) : Dec P ≤ Gal F :=
  y.dec i P hP.1 (prime_mem_of_typePlaceRepresentatives y hP)

lemma typePlaces_dec (y : TypePlaceRepresentatives m h K F T ix q t S) (KF : K ≤ F) (hP : P ∈ PlacesOverIndex K T ix i) : Dec P ≤ Gal K :=
  (dec_le_of_typePlaceRepresentatives y hP).trans (Gal_anti KF)

lemma typePlaces_spl (y : TypePlaceRepresentatives m h K F T ix q t S) (KF : K ≤ F) (hP : P ∈ PlacesOverIndex K T ix i) : Spl K P :=
  fun _ hg => typePlaces_dec y KF hP hg.1

lemma split_of_typePlaceRepresentatives (y : TypePlaceRepresentatives m h K F T ix q t S) (hP : P ∈ PlacesOverIndex K T ix i) : Spl F P :=
  fun _ hg => dec_le_of_typePlaceRepresentatives y hP hg.1

lemma typePlaces_qq (y : TypePlaceRepresentatives m h K F T ix q t S) (KF : K ≤ F) (hP : P ∈ PlacesOverIndex K T ix i) : GaloisComparison.qq K P = q i := by
  have := hP.1
  have : NumberField (⊥ : Fld) := nf _
  have e := residueCard_eq_of_split₂ (K := ⊥) (K' := K) (P := P) bot_le hP.1 fun _ hg => typePlaces_dec y KF hP hg.1
  rw [e, GaloisComparison.qq]
  exact card_bot (y.pr i).1 hP.1 (prime_mem_of_typePlaceRepresentatives y hP)

lemma typePlaces_far (y : TypePlaceRepresentatives m h K F T ix q t S) {a b : Fin 3} (ne : a ≠ b) {P P' : Ideal Zb} (hP : P ∈ PlacesOverIndex K T ix a)
    (hP' : P' ∈ PlacesOverIndex K T ix b) : Far P P' := fun p hp x x' => by
  have e1 := prime_unique hP.1.ne_top hp (y.pr a).1 x (prime_mem_of_typePlaceRepresentatives y hP)
  have e2 := prime_unique hP'.1.ne_top hp (y.pr b).1 x' (prime_mem_of_typePlaceRepresentatives y hP')
  exact ne (by simpa using @y.inj (.inl a) (.inl b) (by simpa using e1.symm.trans e2))

lemma notMem_of_typePlaceRepresentatives (y : TypePlaceRepresentatives m h K F T ix q t S) {l : ℕ} (hP : P ∈ PlacesOverIndex K T ix i) (hl : l.Prime) (n : l ≠ q i) :
    (l : Zb) ∉ P := fun x => n (prime_unique hP.1.ne_top hl (y.pr i).1 x (prime_mem_of_typePlaceRepresentatives y hP))

lemma typePlaces_disj (y : TypePlaceRepresentatives m h K F T ix q t S) {a b : Fin 3} (ne : a ≠ b) (hP : P ∈ PlacesOverIndex K T ix a)
    (hP' : P ∈ PlacesOverIndex K T ix b) : False := by
  have := hP.1
  obtain ⟨p, hp, x⟩ := exists_prime_under P
  exact typePlaces_far y ne hP hP' p hp x x

theorem loc_le_gal_of_unramified_outside (y : TypePlaceRepresentatives m h K F T ix q t S) (KF : K ≤ F) (Ω : Fld) (fΩ : FiniteDimensional ℚ Ω) (KΩ : K ≤ Ω)
    (rk : K.relfinrank Ω ≤ m.factorial)
    (un : ∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → Ine P' ⊓ Gal K ≤ Gal Ω) (hP : P ∈ T) : loc K P ≤ Gal Ω := by
  have fS : FiniteDimensional ℚ ↥(Ω ⊔ F) := fd_sup fΩ inferInstance
  have r1 := relfinrank_eq KΩ
  have r2 := relfinrank_eq (F := F) (L := Ω ⊔ F) le_sup_right
  have le : F.relfinrank (Ω ⊔ F) ≤ K.relfinrank Ω := by
    have e : (Gal (Ω ⊔ F)).relIndex (Gal F) = (Gal Ω).relIndex (Gal F) := by
      rw [← Subgroup.inf_relIndex_right (Gal (Ω ⊔ F)), ← Subgroup.inf_relIndex_right (Gal Ω)]
      congr 1
      ext g
      simp only [Subgroup.mem_inf, mem_Gal_sup]
      tauto
    rw [r1.1, r2.1, e]
    exact Subgroup.relIndex_le_of_le_right (Gal_anti KF) (r1.1 ▸ r1.2)
  have o := y.om (Ω ⊔ F) fS le_sup_right (le.trans rk)
    (fun P' h o g hg => mem_Gal_sup.2 ⟨un P' h o ⟨hg.1, Gal_anti KF hg.2⟩, hg.2⟩) P hP
  have d := y.dec (ix P) P (y.reps.1 P hP) (y.mem P hP)
  exact fun g hg => Gal_anti le_sup_left (o ⟨hg.1, d hg.1⟩)

lemma dv_Tp_of_typePlaceRepresentatives {l : ℕ} (fd : Fd K) (y : TypePlaceRepresentatives m h K F T ix q t S) (KF : K ≤ F) (hl : l.Prime) (ne : l ≠ q i) :
    IsSplitPlaceSetAwayFromEll l K (PlacesOverIndex K T ix i) :=
  ⟨fun P h => h.1, fun P h => typePlaces_spl y KF h, fun P h => notMem_of_typePlaceRepresentatives y h hl ne,
    ⟨{q i}, fun P h o => o (q i) (by simp) (y.pr i).1 (prime_mem_of_typePlaceRepresentatives y h)⟩, fun P h g hg => smul_mem_typePlaces fd h hg⟩

lemma isSplitPlaceSetAwayFromEll_union {l : ℕ} {A B : Set (Ideal Zb)} (a : IsSplitPlaceSetAwayFromEll l K A) (b : IsSplitPlaceSetAwayFromEll l K B) : IsSplitPlaceSetAwayFromEll l K (A ∪ B) := by
  obtain ⟨B₁, h₁⟩ := a.fin
  obtain ⟨B₂, h₂⟩ := b.fin
  refine ⟨fun P h => h.elim (a.max P) (b.max P), fun P h => h.elim (a.spl P) (b.spl P), fun P h => h.elim (a.ne P) (b.ne P),
    ⟨B₁ ∪ B₂, ?_⟩, fun P h g hg => h.elim (fun x => .inl (a.inv P x g hg)) (fun x => .inr (b.inv P x g hg))⟩
  rintro P (x | x) o
  · exact h₁ P x fun p hp => o p (Finset.mem_union_left _ hp)
  · exact h₂ P x fun p hp => o p (Finset.mem_union_right _ hp)

end

end b4b
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b4b
open mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType
  disj_trans disj_mono)

section
variable {K F : Fld} [NumberField K] [NumberField F] {T : Finset (Ideal Zb)} {ix : Ideal Zb → Fin 3} {i : Fin 3}
  {P : Ideal Zb} {m h n : ℕ} {q t : Fin 3 → ℕ} {S : Finset ℕ}

theorem range_and_ap_of_typePlaceRepresentatives (hLo : PolarisedDeformation.K.Lo) (on : Odd n) (n1 : 1 < n) (fd : Fd K) (KF : K ≤ F) (y : TypePlaceRepresentatives m h K F T ix q t S)
    {e : Ideal Zb → ℕ} {θ : Ideal Zb → G → ℂˣ} {π : Cusp K (Fin n)} (ia : IsWeightZeroTypedForm T e θ π) : Rg π ∧ HasArithmeticProgressionWeights π 1 := by
  have lo := hLo n K π ⊥ (by omega) fd ia.1.1.1
  have ap := (lo.1.1 ia.1).2
  refine ⟨⟨on, n1, fd, ia.1.1, lo.2.1 1 one_pos on ap, fun P hP => ?_⟩, ap⟩
  by_cases c : GreenbergWilesCohomology.Out (kp K) T P
  · exact .inr (ia.2.1 P hP c)
  · obtain ⟨i, hi⟩ := exists_mem_typePlaces_of_not_out (ix := ix) hP c
    exact .inl (typePlaces_spl y KF hi)

theorem isDivisionPlaceSet_of_typePlaceRepresentatives {l : ℕ} [Fact l.Prime] (fd : Fd K) (KF : K ≤ F) (y : TypePlaceRepresentatives m h K F T ix q t S) {j a b : Fin 3} (ab : a ≠ b)
    (aj : a ≠ j) (bj : b ≠ j) (hl : ∀ i, i ≠ j → l ≠ q i) : IsDivisionPlaceSet l m K (PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b) := by
  have lp : l.Prime := Fact.out
  refine ⟨isSplitPlaceSetAwayFromEll_union (dv_Tp_of_typePlaceRepresentatives fd y KF lp (hl a aj)) (dv_Tp_of_typePlaceRepresentatives fd y KF lp (hl b bj)), ?_, ?_⟩
  · obtain ⟨Q, hQ, ea⟩ := y.sur a
    obtain ⟨Q', hQ', eb⟩ := y.sur b
    have h1 := typePlaces_self y hQ
    have h2 := typePlaces_self y hQ'
    rw [ea] at h1
    rw [eb] at h2
    exact ⟨Q, .inl h1, Q', .inr h2, typePlaces_far y ab h1 h2, by simp, by simp⟩
  · rintro P (h | h)
    · rw [typePlaces_qq y KF h]; exact (y.pr a).2.2.2.2.1
    · rw [typePlaces_qq y KF h]; exact (y.pr b).2.2.2.2.1

theorem fieldB (hFl : PolarisedDeformation.K.Fl) {l : ℕ} (lp : l.Prime) (fd : Fd K) (KF : K ≤ F) {X : Fld} (fX : FiniteDimensional ℚ X)
    (gX : GalOver ⊥ X) (KX : K ≤ X) (y : TypePlaceRepresentatives m h K F T ix q t S) (m0 : 0 < m) {j a b : Fin 3} (aj : a ≠ j) (bj : b ≠ j)
    (lD : ∀ i, i ≠ j → l ≠ q i) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois K K₁ X ∧
      (∀ P ∈ PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b, Spl K₁ P ∧ loc K₁ P = loc K P) ∧
      (∀ P ∈ PlacesOverIndex K T ix j, Spl K₁ P ∧ loc K₁ P ≤ Gal (rt (t j) (t j) (q j))) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K₁ P ∧ ∃ _ : NumberField K₁, m ≤ GaloisComparison.qq K₁ P) ∧
      (l ∉ S → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ e', e' = (Gal K₁).relIndex (Ine P) ∧
        e'.Coprime m.factorial ∧ m.factorial * (e' * (h + 1)) + 1 < l) := by
  obtain ⟨pq, pt, -⟩ := y.pr j
  have big2 := (y.pr j).2.2.2.1
  have big3 := (y.pr j).2.2.2.2.2.1
  set Z := PlacesOverIndex K T ix j with hZ
  set D := PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b with hD
  set M := l ^ m - 1 with hM
  have l2 := lp.two_le
  have lm : m < l ^ m := Nat.lt_pow_self l2
  have M0 : 0 < M := by omega
  have Ml : M + 1 = l ^ m := by omega
  have nM : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → (M : Zb) ∉ P := fun P hP hl c => by
    have e : (1 : Zb) = (l : Zb) ^ m - (M : Zb) := by
      have := congrArg (Nat.cast : ℕ → Zb) Ml
      push_cast at this
      rw [← this]; ring
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.sub_mem (P.pow_mem_of_mem hl m m0) c))
  set Lp : Set (Ideal Zb) := {P | P.IsMaximal ∧ (l : Zb) ∈ P} with hLp
  set Nf : Ideal Zb → Fld := fun P => (if P ∈ Z then rt (t j) (t j) (q j) else ⊥) ⊔
    (if (l : Zb) ∈ P then rt M M 1 else ⊥) with hNf
  have hSm : ∀ P ∈ D ∪ Z ∪ Lp, P.IsMaximal ∧ ¬ Off {q a, q b, q j, l} P := by
    rintro P (((h | h) | h) | ⟨h, h'⟩)
    · exact ⟨h.1, fun o => o (q a) (by simp) (y.pr a).1 (prime_mem_of_typePlaceRepresentatives y h)⟩
    · exact ⟨h.1, fun o => o (q b) (by simp) (y.pr b).1 (prime_mem_of_typePlaceRepresentatives y h)⟩
    · exact ⟨h.1, fun o => o (q j) (by simp) pq (prime_mem_of_typePlaceRepresentatives y h)⟩
    · exact ⟨h, fun o => o l (by simp) lp h'⟩
  have zinv : ∀ (P : Ideal Zb) (g : G), g ∈ Gal (kp K) → (g • P ∈ Z ↔ P ∈ Z) := fun P g hg =>
    ⟨fun h => by simpa using smul_mem_typePlaces fd h (inv_mem hg), fun h => smul_mem_typePlaces fd h hg⟩
  obtain ⟨K₁, t1, fd1, -, dj, s1⟩ := enlargeN hFl fd fX ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩
    hSm Nf (fun P _ => by
      have A := finiteDimensional_galOver_ite (P ∈ Z) (rt (t j) (t j) (q j)) (finiteDimensional_radicalField pt.pos pt.pos) galOver_radicalField
      have B := finiteDimensional_galOver_ite ((l : Zb) ∈ P) (rt M M 1) (finiteDimensional_radicalField M0 M0) galOver_radicalField
      exact ⟨fd_sup A.1 B.1, galOver_sup A.2 B.2⟩)
    (fun P hP g hg => ⟨by
      rcases hP with ((h | h) | h) | ⟨h, h'⟩
      · exact .inl (.inl (.inl (smul_mem_typePlaces fd h hg)))
      · exact .inl (.inl (.inr (smul_mem_typePlaces fd h hg)))
      · exact .inl (.inr (smul_mem_typePlaces fd h hg))
      · exact .inr ⟨smul_max g h, nat_mem_smul.2 h'⟩, by simp only [hNf, zinv P g hg, nat_mem_smul]⟩)
  have le1 := le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := fd1.1.fd
  have nf1 : NumberField K₁ := nf K₁
  have nZ : ∀ P ∈ D, P ∉ Z := by
    rintro P (h | h) c
    · exact typePlaces_disj y aj h c
    · exact typePlaces_disj y bj h c
  have nL : ∀ P ∈ D, (l : Zb) ∉ P := by
    rintro P (h | h)
    · exact notMem_of_typePlaceRepresentatives y h lp (lD a aj)
    · exact notMem_of_typePlaceRepresentatives y h lp (lD b bj)
  refine ⟨K₁, t1, fd1, dj, fun P hP => ⟨(s1 P (.inl (.inl hP))).1, ?_⟩, fun P hP => ⟨(s1 P (.inl (.inr hP))).1, ?_⟩,
    fun P hP hl => ⟨(s1 P (.inr ⟨hP, hl⟩)).1, nf1, ?_⟩, fun hS P hP hl => ?_⟩
  · rw [(s1 P (.inl (.inl hP))).2]
    simp only [hNf, if_neg (nZ P hP), if_neg (nL P hP), sup_idem]
    exact inf_eq_left.2 fun x _ => Gal_bot x
  · rw [(s1 P (.inl (.inr hP))).2]
    simp only [hNf, if_pos hP]
    exact inf_le_right.trans (Gal_anti le_sup_left)
  · have lo : loc K₁ P ≤ Gal (rt M M 1) := by
      rw [(s1 P (.inr ⟨hP, hl⟩)).2]
      simp only [hNf, if_pos hl]
      exact inf_le_right.trans (Gal_anti le_sup_right)
    have := hP
    have c := qq_modEq_one_of_rootsOfUnity_mem M0 (nM P hP hl) lo fun z hz => IntermediateField.subset_adjoin _ _ (.inl (by simpa using hz))
    have q2 := TensorProductLifting.ST.two_le_residueCard_of_isMaximal (k := K₁) inferInstance hP
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 c.symm)
    omega
  · have sm : ∀ p : ℕ, p.Prime → p ≤ m.factorial * (h + 1) + 1 → p ∈ S := fun p hp z => y.small p hp (.inl z)
    have un : UnramIn l F := by
      by_contra c
      exact hS (y.small l lp (.inr c))
    have hI : Ine P ≤ Gal K := (show Ine P ≤ Gal F from un P hP hl).trans (Gal_anti KF)
    have := hP
    have e1 : (Gal K₁).relIndex (Ine P) = (Gal (if P ∈ Z then rt (t j) (t j) (q j) else ⊥)).relIndex (Ine P) := by
      rw [← Subgroup.inf_relIndex_right (Gal K₁), ← Subgroup.inf_relIndex_right (Gal _)]
      congr 1
      ext g
      simp only [Subgroup.mem_inf]
      refine and_congr_left fun hg => ⟨fun h1 => ?_, fun h1 => ?_⟩
      · have : g ∈ loc K₁ P := ⟨Ine_le_Dec P hg, h1⟩
        rw [(s1 P (.inr ⟨hP, hl⟩)).2] at this
        exact Gal_anti le_sup_left this.2
      · have : g ∈ loc K₁ P := by
          rw [(s1 P (.inr ⟨hP, hl⟩)).2]
          refine ⟨⟨Ine_le_Dec P hg, hI hg⟩, mem_Gal_sup.2 ⟨h1, ?_⟩⟩
          simp only [if_pos hl]
          exact mem_gal_radicalField_iff.2 fun z hz => fix_mu (nM P hP hl) hg (by
            rcases hz with e | e <;> simpa using e)
        exact this.2
    by_cases c : P ∈ Z
    · rw [if_pos c] at e1
      have lq : l = q j := prime_unique hP.ne_top lp pq hl (prime_mem_of_typePlaceRepresentatives y c)
      have dv := relIndex_inertia_rootField_dvd (P := P) (q := q j) pt pq (notMem_of_typePlaceRepresentatives y c pt (t_ne y j))
      rw [← e1] at dv
      refine ⟨_, rfl, Nat.Coprime.coprime_dvd_left dv (cop_fac pt big2), ?_⟩
      have := Nat.le_of_dvd pt.pos dv
      have : m.factorial * ((Gal K₁).relIndex (Ine P) * (h + 1)) ≤ m.factorial * (t j * (h + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
      omega
    · rw [if_neg c, Subgroup.relIndex_eq_one.2 (fun g _ => Gal_bot g)] at e1
      refine ⟨1, e1.symm, Nat.coprime_one_left _, ?_⟩
      by_contra z
      exact hS (sm l lp (by nlinarith))

end

end b4b
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b4b
open mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType
  disj_trans disj_mono)

variable {l : ℕ} [Fact l.Prime]

theorem box_up {n h : ℕ} {E E' : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} (fd : FiniteDimensional ℚ E')
    (le : loc E' P ≤ loc E P) (b : IsCrystallineWeightsInInterval h E P R) : IsCrystallineWeightsInInterval h E' P R := by
  obtain ⟨c, M, a, d, f⟩ := b
  have lc : PadicHodge.Loc l E P R := c.1
  have r := PadicHodge.laws'.res n l E E' P R R ⟨lc.1, lc.2.1, lc.2.2.1⟩ ⟨fd, lc.2.1, lc.2.2.1⟩ le lc.2.2.2
    (lc.2.2.2.mono le) ⟨1, fun g _ => by simp⟩
  exact ⟨r.1 c, M, a, r.2 M d, f⟩

lemma rel_sup {E E' : Fld} {P : Ideal Zb} (hI : Ine P ≤ Gal E') :
    (Gal (E ⊔ E')).relIndex (Ine P) = (Gal E).relIndex (Ine P) := by
  rw [← Subgroup.inf_relIndex_right (Gal (E ⊔ E')), ← Subgroup.inf_relIndex_right (Gal E)]
  congr 1
  ext g
  simp only [Subgroup.mem_inf, mem_Gal_sup]
  exact and_congr_left fun hg => ⟨fun h => h.1, fun h => ⟨h, hI hg⟩⟩

theorem tyG_of_le_of_loc_le₂ {n e : ℕ} {K E : Fld} [NumberField K] [NumberField E] {ι : Ql l ≃+* ℂ} {P : Ideal Zb} {R : Rep n (Ol l)}
    (le : K ≤ E) (s : loc K P ≤ Gal E) (h : TyG ι K P R e) : TyG ι E P R e := by
  obtain ⟨a, b, c, d, f, ϑ, t, g, o, i⟩ := h
  have e1 := inertia_inf_gal_eq_of_decomposition_le le s
  have e2 := residueCard_eq_of_split₂ le d s
  refine ⟨a, b, c, d, f, ϑ, ?_, by rwa [e2], by rwa [e2], ?_⟩
  · unfold Tm at t ⊢; rwa [e1]
  · rw [e2]; unfold InT at i ⊢; rwa [e1]

theorem bigB (hGt : K.InertialTypeCompatibility) (hLo : K.Lo) (hP92 : H.ResidualImageDichotomy) {K E E₁ : Fld} [NumberField K] [NumberField E]
    {h n u e : ℕ} {S : Finset ℕ} (hn : n.Prime) (n2 : n ≠ 2) {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {R : Rep n (Ol l)}
    {D Z : Set (Ideal Zb)} {Q : Ideal Zb} (fm : IsTypedIwahoriForm π u 1 (D ∪ Z) ∅) (att : IsAttachedIntegerExponent π ι (hf n) R)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (cmp : Cmp π ι R) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅) (KE : K ≤ E)
    (tg : TyG ι E Q R e) (le : E ≤ E₁) (f1 : FiniteDimensional ℚ E₁)
    (rel : l ∉ S → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ e', e' = (Gal E₁).relIndex (Ine P) ∧
      e'.Coprime n.factorial ∧ n.factorial * (e' * (h + 1)) + 1 < l)
    (box : l ∉ S → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsCrystallineWeightsInInterval h E₁ P R)
    (om : ∀ Ω : Fld, FiniteDimensional ℚ Ω → E ≤ Ω → E.relfinrank Ω ≤ n.factorial →
      (∀ P' : Ideal Zb, P'.IsMaximal → Off S P' → Ine P' ⊓ Gal E ≤ Gal Ω) → loc E Q ≤ Gal Ω) :
    TameTaylorWilesSystems.IsBigSimpleModCentre (red R '' (Gal E ⊓ Gal (cyc l) : Subgroup G)) := by
  have rg := fm.rg
  have n0 := hn.pos
  have lp : l.Prime := Fact.out
  have sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := fm.ty P (.inl h)
    exact isSupercuspidalAt_of_depthZeroType hLo n0 rg.fd rg.conjSelfDual₂.1 t
  refine (hP92 l n h E ι R Q e hn n2 inferInstance (att.1.mono (Gal_anti KE)) tg).2 S
    (fun P' hP' o => ⟨fun hl => ?_, fun hl => ?_⟩) om
  · by_cases c : P' ∈ D ∪ Z
    · obtain ⟨e₁, ϑ, pe, je, -, it⟩ := fm.ty P' c
      exact ⟨e₁, cop_fac pe ((lt_primeOrderBound n).trans je), fun g hg =>
        red_pow (inertialType_of_potentiallyPrincipalSeries hGt rg att ss dv two sc hP' hl it.2.2.2) it.1.2.2.1 g ⟨hg.1, Gal_anti KE hg.2⟩⟩
    · have sp := fm.sph P' hP' c (by simp)
      obtain ⟨Q', hQ', -, far⟩ := two_far two hP'
      have un := (((cmp.2 P' hP' ⟨Q', dv.spl _ hQ', sc _ hQ', dv.ne _ hQ', far⟩).1 hl).1 sp).1
      exact ⟨1, Nat.coprime_one_left _, fun g hg => by
        rw [pow_one]; exact mt1.red_one (un g ⟨hg.1, Gal_anti KE hg.2⟩)⟩
  · have lS : l ∉ S := fun z => o l z lp hl
    obtain ⟨e', he, cp, bd⟩ := rel lS P' hP' hl
    exact ⟨E₁, e', le, f1, box lS P' hP' hl, he, cp, bd⟩

section
variable {K F E E' : Fld} [NumberField K] [NumberField F] [NumberField E] [NumberField E'] {T : Finset (Ideal Zb)}
  {ix : Ideal Zb → Fin 3} {m h n : ℕ} {q t : Fin 3 → ℕ} {S : Finset ℕ}

theorem isTemperedSpherical_of_loc_le_rootField (hUp : PolarisedDeformation.K.Up) (fd : Fd E) (y : TypePlaceRepresentatives m h K F T ix q t S) {j : Fin 3} {π : Cusp E (Fin n)}
    {π' : Cusp E' (Fin n)} {ϑ : G → ℂˣ} (twr : FieldTower₃ E E') (u : π.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') {P : Ideal Zb}
    (hP : P ∈ PlacesOverIndex K T ix j) (hI : Ine P ≤ Gal E) (it : IsDepthZeroSupercuspidalType π P (t j) ϑ)
    (lo : loc E' P ≤ Gal (rt (t j) (t j) (q j))) : IsTemperedSpherical π' P := by
  have := hP.1
  exact isTemperedSpherical_rt hUp fd twr u u' bc it (y.pr j).2.1 (y.pr j).1 (.inl rfl) (notMem_of_typePlaceRepresentatives y hP (y.pr j).2.1 (t_ne y j))
    (prime_mem_of_typePlaceRepresentatives y hP) hI lo

lemma isSplitPlaceSetAwayFromEll_one₂ {l₀ : ℕ} {D : Set (Ideal Zb)} (d : IsSplitPlaceSetAwayFromEll l₀ K D) : IsSplitPlaceSetAwayFromEll 1 K D :=
  ⟨d.max, d.spl, fun P h z => (d.max P h).ne_top (Ideal.eq_top_of_isUnit_mem _ (x := 1) (by simpa using z) isUnit_one),
    d.fin, d.inv⟩

lemma all_eq (y : TypePlaceRepresentatives m h K F T ix q t S) {j a b : Fin 3} (cov : ∀ i, i = a ∨ i = b ∨ i = j) :
    {P | ¬ GreenbergWilesCohomology.Out (kp K) T P} = PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b ∪ PlacesOverIndex K T ix j := by
  ext P
  constructor
  · intro c
    have hP : P.IsMaximal := by
      obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out c
      exact smul_max g (y.reps.1 Q hQ)
    obtain ⟨i, hi⟩ := exists_mem_typePlaces_of_not_out (ix := ix) hP c
    rcases cov i with rfl | rfl | rfl
    exacts [.inl (.inl hi), .inl (.inr hi), .inr hi]
  · rintro ((c | c) | c)
    exacts [not_out_of_mem_typePlaces c, not_out_of_mem_typePlaces c, not_out_of_mem_typePlaces c]

lemma lt_of_factorial_mul_add_one_lt {m k a c : ℕ} (m0 : 0 < m) (ha : 0 < a) (h : m.factorial * (a * (m * k + 1)) + 1 < c) : k < c := by
  have f1 : 1 ≤ m.factorial := Nat.factorial_pos _
  have e1 : k ≤ m * k := Nat.le_mul_of_pos_left _ m0
  have e3 : m * k + 1 ≤ a * (m * k + 1) := Nat.le_mul_of_pos_left _ ha
  have e4 : a * (m * k + 1) ≤ m.factorial * (a * (m * k + 1)) := Nat.le_mul_of_pos_left _ f1
  omega

end

end b4b
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b4b
open mt2
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType
  disj_trans disj_mono)

theorem _root_.PolarisedDeformation.B.link (hFl : K.Fl) (hKill : K.Kill) (hUp : K.Up) (hAt : K.At) (hBc : K.BaseChangeSupercuspidalSplit) (hLo : K.Lo)
    (hGt : K.InertialTypeCompatibility) (hTy : K.TypeIrreducibleModEll) (hG : K.GaloisCompatibilityAwayFromEll) (hHtw : M.Htw) (hP92 : H.ResidualImageDichotomy) (hIrrT : H.IrreducibleOverCyclotomic) (hIm : H.ImUp)
    (hW2 : W2) (hHs : B.HarrisStepSingleFactor) (hBUp : B.Up) (hDn : B.Dn) (hDe : B.TowerDescent₃) (hBTy : B.TypesTransfer) (hTw : B.Tw) : B.Link := by
  intro l m k _ K F _ _ ι T ix q t S θ x y pm fd fF KF yb ax ay cg bxy
  have lp : l.Prime := Fact.out
  have hm := pm.pm
  have pk := pm.pk
  have m2 := pm.m2
  have mo : Odd m := hm.odd_of_ne_two m2
  have m1 : 1 < m := hm.one_lt
  have m0 : 0 < m := hm.pos
  obtain ⟨j, a, b, ab, aj, bj, cov, hl⟩ := exists_fin_three_index_ne_pair yb.inj l
  obtain ⟨rgx, apx⟩ := range_and_ap_of_typePlaceRepresentatives hLo mo m1 fd KF yb ax
  obtain ⟨rgy, apy⟩ := range_and_ap_of_typePlaceRepresentatives hLo mo m1 fd KF yb ay
  have pε : ∀ i, (t i).Prime ∧ PrimeOrderBound m < t i := fun i => ⟨(yb.pr i).2.1, (yb.pr i).2.2.1⟩
  have fx := isTypedIwahoriForm_union_typePlaces (ε := t) (a := a) (b := b) (j := j) hLo fd rgx apx ax.2.1 ax.2.2 pε cov
  have fy := isTypedIwahoriForm_union_typePlaces (ε := t) (a := a) (b := b) (j := j) hLo fd rgy apy ay.2.1 ay.2.2 pε cov
  have tx := hasLargePrimeOrderType_of_mem_union (ε := t) (l := l) hLo fd aj bj m0 rgx.conjSelfDual₂ ax.2.2 pε fun i h => (hl i h).2
  have tY := hasLargePrimeOrderType_of_mem_union (ε := t) (l := l) hLo fd aj bj m0 rgy.conjSelfDual₂ ay.2.2 pε fun i h => (hl i h).2
  have dg := isDivisionPlaceSet_of_typePlaceRepresentatives (l := l) fd KF yb ab aj bj fun i h => (hl i h).1
  have hall := all_eq yb cov
  set D := PlacesOverIndex K T ix a ∪ PlacesOverIndex K T ix b with hD
  set Z := PlacesOverIndex K T ix j with hZ
  rw [hall] at bxy ⊢
  obtain ⟨dv, two, hq⟩ := id dg
  obtain ⟨rx, ax', sx, cx⟩ := rep_of hG hLo ι rgx dv two tx
  obtain ⟨ry, ay', sy, -⟩ := rep_of hG hLo ι rgy dv two tY
  have repF : IsRep (Gal F) rx := ax'.1.mono (Gal_anti KF)
  obtain ⟨X₁, fX₁, gX₁, KX₁, -, -, up₁⟩ := hIm l m K rx fd ax'.1
  obtain ⟨X₂, fX₂, gX₂, FX₂, -, -, up₂⟩ := hIm l m F rx fF repF
  obtain ⟨X, hX⟩ : ∃ X, X = X₁ ⊔ X₂ := ⟨_, rfl⟩
  have fX : FiniteDimensional ℚ X := hX ▸ fd_sup fX₁ fX₂
  have gX : GalOver ⊥ X := hX ▸ galOver_sup gX₁ gX₂
  have l1 : X₁ ≤ X := hX ▸ le_sup_left
  have l2 : X₂ ≤ X := hX ▸ le_sup_right
  obtain ⟨K₁, t1, fd1, dj1, sD, sZ, sL, rel⟩ := fieldB hFl lp fd KF fX gX (KX₁.trans l1) yb m0 aj bj fun i h => (hl i h).1
  have le1 := le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := fd1.1.fd
  have : NumberField K₁ := nf K₁
  have loD : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P h => (sD P h).2 ▸ loc_le
  have iK : ∀ P ∈ Z, Ine P ≤ Gal K := fun P h => (Ine_le_Dec P).trans (typePlaces_dec yb KF h)
  have killx : ∀ {w : Cusp K (Fin m)} {K' : Fld} [NumberField K'] (π' : Cusp K' (Fin m)), Rg w →
      (∀ Q ∈ T, IsDepthZeroSupercuspidalType w Q (t (ix Q)) (θ Q)) → FieldTower₃ K K' → π'.Unitary → IsWeakBaseChangeOf w π' → ∀ P ∈ Z,
      loc K' P ≤ Gal (rt (t j) (t j) (q j)) → IsTemperedSpherical π' P := fun π' rg ty tw u bc P h s => by
    obtain ⟨ϑ, it⟩ := exists_depthZero_type_of_mem_Tp hLo m0 fd rg.conjSelfDual₂ ty h
    exact isTemperedSpherical_of_loc_le_rootField hUp fd yb tw rg.conjSelfDual₂.1 u bc h (iK P h) it s
  obtain ⟨x₁, ux₁, bx₁, fx₁, ax₁, sx₁, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := Z) (K₁ := K₁) hUp hAt hBc hLo hGt hTy
    (rt (t j) (t j) (q j)) fx tx ax' sx dv two t1 loD (fun P h => (sZ P h).2)
    fun π' u b P h s _ => killx π' rgx ax.2.2 t1 u b P h s
  obtain ⟨y₁, uy₁, by₁, fy₁, ay₁, sy₁, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := Z) (K₁ := K₁) hUp hAt hBc hLo hGt hTy
    (rt (t j) (t j) (q j)) fy tY ay' sy dv two t1 loD (fun P h => (sZ P h).2)
    fun π' u b P h s _ => killx π' rgy ay.2.2 t1 u b P h s
  have dv1 : IsSplitPlaceSetAwayFromEll l K₁ D := mt1.isSplitPlaceSetAwayFromEll_of_le fd fd1 le1 dv
  have qD : ∀ P ∈ D, GaloisComparison.qq K₁ P = GaloisComparison.qq K P := fun P h => residueCard_eq_of_split₂ le1 (dv.max P h) (loD P h)
  have dg1 : IsDivisionPlaceSet l m K₁ D := ⟨dv1, two, fun P h => by rw [qD P h]; exact hq P h⟩
  have kD : ∀ P ∈ D, (k : Zb) ∉ P := by
    have kq : ∀ i, k ≠ q i := fun i => by
      have := lt_of_factorial_mul_add_one_lt m0 (pε i).1.pos (yb.pr i).2.2.2.2.2.1
      omega
    rintro P (h | h)
    exacts [notMem_of_typePlaceRepresentatives yb h pk (kq a), notMem_of_typePlaceRepresentatives yb h pk (kq b)]
  have mh : m ≤ m * k := Nat.le_mul_of_pos_right _ pk.pos
  have kD1 : ∀ P ∈ D, ((1 : ℕ) : Zb) ∉ P := fun P h z =>
    (dv.max P h).ne_top (Ideal.eq_top_of_isUnit_mem _ (x := 1) (by simpa using z) isUnit_one)
  have boxx : l ∉ S → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsCrystallineWeightsInInterval (m * k) K₁ P rx := fun _ P hP hlP =>
    box_mono (hHtw l m m 1 0 K₁ ι x₁ rx D hm hm m2 le_rfl (.inl rfl) odd_one hm.ne_one.symm hm.ne_one.symm
      (by omega) (by simp) (fun z => absurd (by simpa using z) lp.ne_one) dg1 kD1
      (by simpa using fx₁) ax₁ sx₁ P hP hlP).1 (by simpa using mh)
  obtain ⟨Qa, hQa, ea⟩ := yb.sur a
  have hQ : Qa ∈ D := .inl (ea ▸ typePlaces_self yb hQa)
  have decA : ∀ P ∈ D ∪ Z, Dec P ≤ Gal F := by
    rintro P ((h | h) | h)
    exacts [dec_le_of_typePlaceRepresentatives yb h, dec_le_of_typePlaceRepresentatives yb h, dec_le_of_typePlaceRepresentatives yb h]
  obtain ⟨e₁, tg₁⟩ := exists_tyG_of_semisimple hLo hGt rgx tx ax' sx dv two hQ
  have tgF : TyG ι F Qa rx e₁ := tyG_of_le_of_loc_le₂ KF (inf_le_left.trans (decA _ (.inl hQ))) tg₁
  have bigx := bigB hGt hLo hP92 (S := S) hm m2 fx ax' sx cx dv two le_rfl tg₁ le1 inferInstance rel boxx
    fun Ω f a b c => loc_le_gal_of_unramified_outside yb KF Ω f a b c hQa
  have unF : l ∉ S → UnramIn l F := fun hS => by
    by_contra c
    exact hS (yb.small l lp (.inr c))
  have bigF := bigB hGt hLo hP92 (S := S) (E₁ := K₁ ⊔ F) hm m2 fx ax' sx cx dv two KF tgF le_sup_right
    (fd_sup inferInstance inferInstance) (fun hS P hP hlP => by
      rw [rel_sup (show Ine P ≤ Gal F from unF hS P hP hlP)]
      exact rel hS P hP hlP)
    (fun hS P hP hlP => box_up (fd_sup inferInstance inferInstance) (loc_mono le_sup_left) (boxx hS P hP hlP))
    fun Ω f a b c => yb.om Ω f a b c Qa hQa
  obtain ⟨-, iKc, -⟩ := hIrrT l m K ι rx Qa e₁ hm m2 inferInstance ax'.1 tg₁ (.inl bigx)
  obtain ⟨-, iFc, -⟩ := hIrrT l m F ι rx Qa e₁ hm m2 inferInstance repF tgF (.inl bigF)
  have ux := rgx.conjSelfDual₂.1
  have uy := rgy.conjSelfDual₂.1
  have ixy := ((hAt l m K ι x (hf m) rx m0 ux ax').2.2.2.2.2.2.1 y ry fd rfl ay' cg).2 (Irr.mono iKc inf_le_left)
  have irx₁ : Irr (Gal K₁) (red rx) := Irr.mono ((up₁ X K₁ l1 le1 dj1).2.2 iKc) inf_le_left
  have iry₁ := AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso (ixy.mono (Gal_anti le1)) irx₁
  obtain ⟨P₁, hP₁, -⟩ := id two
  have scy₁ : ∀ P ∈ D, IsSupercuspidalAt₂ y₁ P := fun P h => by
    obtain ⟨_, _, _, _, _, t⟩ := fy₁.ty P h
    exact isSupercuspidalAt_of_depthZeroType hLo m0 fd1 uy₁ t
  obtain ⟨π₃, c3, ap3, cg3, ut3, s3⟩ := hW2 l m 1 (m * k) K₁ ι y₁ D fy₁.rg fy₁.ap (Nat.mul_pos m0 pk.pos) dv1 ⟨P₁, hP₁⟩
    scy₁ (fun P hP hlP => let ⟨_, h⟩ := (sL P hP hlP).2; ⟨(sL P hP hlP).1, h⟩) (fun P hP c => fy₁.sph P hP c (by simp))
  have ty3 : ∀ P ∈ D, HasLargePrimeOrderType π₃ l P := fun P h => by
    obtain ⟨e, ϑ, pe, je, ne, it⟩ := fy₁.ty P h
    exact ⟨e, ϑ, pe, je, ne, ((hLo m K₁ π₃ P m0 fd1 c3.1).2.2.2.2.2.2.2.2.2.1 y₁ uy₁ (ut3 P h)).2.2 e ϑ it⟩
  have rg3 : Rg π₃ := ⟨mo, m1, fd1, c3, (hLo m K₁ π₃ ⊥ m0 fd1 c3.1).2.1 (m * k) (Nat.mul_pos m0 pk.pos) mo ap3, fun P hP => by
    by_cases c : P ∈ D
    · exact .inl (dv1.spl P c)
    by_cases d : (l : Zb) ∈ P
    · exact .inl (sL P hP d).1
    · exact .inr ((s3 P hP c).1 d)⟩
  obtain ⟨r₃, a3, -, -⟩ := rep_of hG hLo ι rg3 dv1 two ty3
  have i3 := ((hAt l m K₁ ι y₁ (hf m) ry m0 uy₁ ay₁).2.2.2.2.2.2.1 π₃ r₃ fd1 rfl a3 cg3).2 iry₁
  obtain ⟨N, fN, gN, kN⟩ := hKill m K₁ π₃ {P | P.IsMaximal ∧ (l : Zb) ∈ P} {l} fd1 c3.1 fun P h o => o l (by simp) lp h.2
  obtain ⟨B₀, hB₀⟩ := dv.fin
  have hS : ∀ P ∈ D ∪ {P | P.IsMaximal ∧ (l : Zb) ∈ P}, P.IsMaximal ∧ ¬ Off (insert l B₀) P := by
    rintro P (h | ⟨h, h'⟩)
    · exact ⟨dv.max P h, fun o => hB₀ P h fun p hp => o p (Finset.mem_insert_of_mem hp)⟩
    · exact ⟨h, fun o => o l (Finset.mem_insert_self _ _) lp h'⟩
  obtain ⟨K₂, t2, fd2, -, dj2, s2⟩ := enlargeN hFl fd1 (X := X ⊔ K₁) (fd_sup fX inferInstance)
    (mh1.galOver_sup fd1.1 rfl gX (inf_le_left.trans le_sup_right)) hS (fun P => if (l : Zb) ∈ P then N else ⊥)
    (fun P _ => finiteDimensional_galOver_ite _ N fN gN) (fun P hP g hg => ⟨by
      rcases hP with h | ⟨h, h'⟩
      · exact .inl (dv1.inv P h g hg)
      · exact .inr ⟨smul_max g h, nat_mem_smul.2 h'⟩, by simp only [nat_mem_smul]⟩)
  have le2 := le_of_fieldTower₃ t2
  have : FiniteDimensional ℚ K₂ := fd2.1.fd
  have : NumberField K₂ := nf K₂
  have loD2 : ∀ P ∈ D, loc K₁ P ≤ Gal K₂ := fun P h => by
    have e := (s2 P (.inl h)).2
    rw [if_neg (dv.ne P h)] at e
    exact (e.trans (inf_eq_left.2 fun x _ => Gal_bot x)) ▸ loc_le
  have lL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K₂ P ≤ Gal N := fun P h h' => by
    have e := (s2 P (.inr ⟨h, h'⟩)).2
    rw [if_pos h'] at e
    rw [e]
    exact inf_le_right
  obtain ⟨x₂, ux₂, bx₂, fx₂, ax₂, sx₂, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := ∅) (K₁ := K₂) (u := 1) (l₀ := l) hUp hAt hBc hLo hGt hTy ⊥
    (by rw [Set.union_empty]; exact fx₁) fx₁.ty ax₁ sx₁ dv1 two t2 loD2 (by simp) (by simp)
  obtain ⟨y₂, uy₂, by₂, fy₂, ay₂, sy₂, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := ∅) (K₁ := K₂) (u := 1) (l₀ := l) hUp hAt hBc hLo hGt hTy ⊥
    (by rw [Set.union_empty]; exact fy₁) fy₁.ty ay₁ sy₁ dv1 two t2 loD2 (by simp) (by simp)
  obtain ⟨_, _, _, _, _, t3⟩ := ty3 P₁ hP₁
  obtain ⟨π₄, u4, b4⟩ := hBc m K₁ K₂ π₃ P₁ m0 fd1 t2 c3.1 (isSupercuspidalAt_of_depthZeroType hLo m0 fd1 c3.1 t3) (loD2 _ hP₁)
  have up4 := hUp m K₁ K₂ π₃ π₄ fd1 t2 c3.1 u4 b4
  have f4 : IsTypedIwahoriForm π₄ (m * k) l D ∅ := ⟨up4.2.2.2.2.1 rg3, (up4.2.2.2.2.2.1 _).1 ap3,
    fun P h => ty1_up hUp fd1 t2 c3.1 u4 b4 (dv.max P h) (loD2 P h) (ty3 P h), fun P hP c _ => by
      by_cases d : (l : Zb) ∈ P
      · exact (kN K₂ π₄ t2 u4 b4 P ⟨hP, d⟩ (lL P hP d)).1 ((s3 P hP c).2 d)
      · exact (up4.2.2.2.2.2.2 P).2.1 ((s3 P hP c).1 d), fun P h => h.elim⟩
  have a4 : IsAttachedIntegerExponent π₄ ι (hf m) r₃ := att_baseChange hAt m0 c3.1 a3 le2 b4
  have leK := le1.trans le2
  have tK := t1.trans t2
  have djK : LinearlyDisjointFromGalois K K₂ X := disj_trans dj1 (disj_mono dj2 le_sup_left)
  obtain ⟨twF, fdF2, djF'⟩ := hTw K K₂ F fd fF KF tK
  set F₂ := K₂ ⊔ F with hF₂
  have : FiniteDimensional ℚ F₂ := fdF2.1.fd
  have : NumberField F₂ := nf F₂
  have djF : LinearlyDisjointFromGalois F F₂ X := djF' X (FX₂.trans l2) fX
    ⟨KX₁.trans l1, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩ djK
  have bxK : TameTaylorWilesSystems.IsBigSimpleModCentre (red rx '' (Gal K₂ ⊓ Gal (cyc l) : Subgroup G)) := by
    rw [(up₁ X K₂ l1 leK djK).1]; exact bigx
  have bxF : TameTaylorWilesSystems.IsBigSimpleModCentre (red rx '' (Gal F₂ ⊓ Gal (cyc l) : Subgroup G)) := by
    rw [(up₂ X F₂ l2 le_sup_right djF).1]; exact bigF
  have irK := (up₁ X K₂ l1 leK djK).2.2 iKc
  have irF := (up₂ X F₂ l2 le_sup_right djF).2.2 iFc
  have ix3 : Iso (Gal K₂) (red rx) (red r₃) := (ixy.mono (Gal_anti leK)).trans (i3.mono (Gal_anti le2))
  have ix3F : Iso (Gal F₂) (red rx) (red r₃) := ix3.mono (Gal_anti le_sup_left)
  have b3 := bigS_image_of_iso inf_le_left ix3 bxK
  have b3F := bigS_image_of_iso inf_le_left ix3F bxF
  have ir3 : Irr (Gal K₂ ⊓ Gal (cyc l)) (red r₃) := AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso (ix3.mono inf_le_left) irK
  have ir3F : Irr (Gal F₂ ⊓ Gal (cyc l)) (red r₃) := AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso (ix3F.mono inf_le_left) irF
  have imx : CyclotomicImageCondition (2 * (m * k)) K₂ rx := ⟨.inl bxK, irK, fun _ => bxK⟩
  have imxF : CyclotomicImageCondition (2 * (m * k)) F₂ rx := ⟨.inl bxF, irF, fun _ => bxF⟩
  have im3 : CyclotomicImageCondition (2 * (m * k)) K₂ r₃ := ⟨.inl b3, ir3, fun _ => b3⟩
  have im3F : CyclotomicImageCondition (2 * (m * k)) F₂ r₃ := ⟨.inl b3F, ir3F, fun _ => b3F⟩
  have s₃ : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K₂) (gen r₃) := AutomorphicRepresentationsGL.semisimple_of_irreducible₈ (TensorProductLifting.irr_gen (Irr.mono ir3 inf_le_left))
  have dv2 : IsSplitPlaceSetAwayFromEll l K₂ D := mt1.isSplitPlaceSetAwayFromEll_of_le fd1 fd2 le2 dv1
  have dg2 : IsDivisionPlaceSet l m K₂ D := ⟨dv2, two, fun P h => by
    rw [residueCard_eq_of_split₂ le2 (dv.max P h) (loD2 P h), qD P h]; exact hq P h⟩
  have bcx : IsWeakBaseChangeOf x x₂ := baseChange_trans₂ hAt m0 ux ux₁ ax' le1 le2 bx₁ bx₂
  have bcy : IsWeakBaseChangeOf y y₂ := baseChange_trans₂ hAt m0 uy uy₁ ay' le1 le2 by₁ by₂
  have upx := hUp m K K₂ x x₂ fd tK ux ux₂ bcx
  have upy := hUp m K K₂ y y₂ fd tK uy uy₂ bcy
  have loK : ∀ P ∈ D, loc K P ≤ Gal K₂ := fun P h => by
    rw [← (sD P h).2]; exact loD2 P h
  have loF : ∀ P ∈ D, loc F P ≤ Gal F₂ := fun P h g hg =>
    mem_Gal_sup.2 ⟨loK P h ⟨hg.1, Gal_anti KF hg.2⟩, hg.2⟩
  have ov2 : IsSplitChainField K₂ F₂ D := ⟨fdF2, le_sup_left, fun P h g hg => mem_Gal_sup.2 ⟨hg.2, decA P (.inl h) hg.1⟩⟩
  have ovA : IsSplitChainField K F (D ∪ Z) := ⟨fF, KF, fun P h => inf_le_left.trans (decA P h)⟩
  have dvD : IsSplitPlaceSetAwayFromEll 1 K D := isSplitPlaceSetAwayFromEll_one₂ dv
  have dvZ : IsSplitPlaceSetAwayFromEll 1 K Z := isSplitPlaceSetAwayFromEll_one₂ (dv_Tp_of_typePlaceRepresentatives fd yb KF (pε j).1 (t_ne yb j))
  have two' : Two (D ∪ Z) ∅ := by
    obtain ⟨Pa, ha, Pb, hb, far, -, -⟩ := id two
    exact ⟨Pa, .inl ha, Pb, .inl hb, far, by simp, by simp⟩
  obtain ⟨A, bA, sA, scA⟩ := bxy
  obtain ⟨-, -, tyA⟩ := hBTy m 1 K F y A (D ∪ Z) (isSplitPlaceSetAwayFromEll_union dvD dvZ) two' ovA rgy apy fy.ty one_pos bA
    (fun P s _ => sA P s) scA
  obtain ⟨A₂, bA₂, cA₂⟩ := hBUp m K K₂ F F₂ y y₂ A P₁ fF leK le_sup_left twF uy uy₂ bcy upy.2.2.1 bA
    (scA P₁ (.inl hP₁)).1 (loF P₁ hP₁)
  have upA := hUp m F F₂ A A₂ fF twF bA.1.1 bA₂.1.1 cA₂
  have bxY : HasTypedTransfer F₂ y₂ D := ⟨A₂, bA₂, fun P s => by
    by_cases c : P ∈ Z
    · obtain ⟨ϑ, it⟩ := exists_depthZero_type_of_mem_Tp hLo m0 fd rgy.conjSelfDual₂ ay.2.2 c
      exact (isTemperedSpherical_of_loc_le_rootField hUp fF yb twF bA.1.1 bA₂.1.1 cA₂ c ((Ine_le_Dec P).trans (decA P (.inr c)))
        (tyA P (.inr c) _ _ it) ((loc_mono le_sup_left).trans ((loc_mono le2).trans (sZ P c).2))).1
    refine (upA.2.2.2.2.2.2 P).2.1 (sA P ?_)
    by_cases d : P ∈ D
    · exact ((upy.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (loK P d)).1 s
    · exact fy.sph P s.1 (by simp [c, d]) (by simp), fun P h => by
      obtain ⟨sc, Y, hY⟩ := scA P (.inl h)
      have u := (upA.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (loF P h)
      exact ⟨u.2.1 sc, Y, (u.2.2.2.1 Y).1 hY⟩⟩
  have hs1 : HasTypedTransfer F₂ π₄ D := hHs l m k (m * k) 1 K₂ F₂ ι π₄ y₂ r₃ ry D pm (.inr ⟨rfl, rfl⟩) dg2 kD ov2 f4 fy₂ a4 ay₂
    s₃ sy₂ ((ix3.symm).trans (ixy.mono (Gal_anti leK))) im3 im3F bxY
  obtain ⟨A', bA', sA', scA'⟩ : HasTypedTransfer F₂ x₂ D := hHs l m k 1 (m * k) K₂ F₂ ι x₂ π₄ rx r₃ D pm (.inl ⟨rfl, rfl⟩) dg2 kD ov2
    fx₂ f4 ax₂ a4 sx₂ s₃ ix3 imx imxF hs1
  have sphx : ∀ P, Sph x P → Sph A' P := fun P s => sA' P ((upx.2.2.2.2.2.2 P).2.1 s)
  obtain ⟨A₀, b₀, -, s₀, sc₀⟩ := hDe m 1 K F F₂ x A' D Z dvD two dvZ ovA rgx apx fx.ty one_pos twF loF
    ((hDn m K K₂ F₂ x x₂ A' le_sup_left bcx upx.2.2.1).1 bA')
    (fun P h => ⟨1, one_mem _, by rw [one_smul]; exact scA' P h⟩)
    (fun P h d => sA' P (fx₂.sph P (dvZ.max P h) d (by simp))) (fun P s _ => sphx P s)
  exact ⟨A₀, b₀, fun P s => s₀ P s (sphx P s), sc₀⟩

end b4b
end PolarisedDeformation
end
end
