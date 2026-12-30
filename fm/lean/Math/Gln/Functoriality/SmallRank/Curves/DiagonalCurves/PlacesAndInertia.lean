import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.CharacterCounting
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F
open scoped Classical Matrix Pointwise Topology
noncomputable section
namespace EllipticTateModule.InertiaCyclotomicReciprocity
variable {l : ℕ} [Fact l.Prime]
lemma numberField_intermediateField (k : Fld) (h : FiniteDimensional ℚ k) : NumberField k := { to_finiteDimensional := h }
lemma toZModPow_ez_eq_ep (n : ℕ) (g : G) :
    PadicInt.toZModPow n (ez l g : ℤ_[l]) = ((ClassFieldsTheory.R.ep (l ^ n) g : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)) := by
  have h1 : (ClassFieldsTheory.R.ze (l ^ n)) ^ l ^ n = 1 := (ClassFieldsTheory.R.isPrimitiveRoot_chosenRootOfUnity (l ^ n)).pow_eq_one
  have e1 := ClassFieldsTheory.R.modCyclotomicChar_eq_of_apply_eq_pow (m := l ^ n) (g := g) (padicCyclotomicCharacter_spec (l := l) g h1)
  rw [e1, ZMod.natCast_zmod_val]; rfl
lemma exists_mem_Ine_ep_eq (n : ℕ) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (t : (ZMod (l ^ n))ˣ) :
    ∃ g ∈ Ine P, ClassFieldsTheory.R.ep (l ^ n) g = t := by
  have hp : l.Prime := Fact.out
  let V : Subgroup G := ((Ine P).map (ClassFieldsTheory.R.ep (l ^ n))).comap (ClassFieldsTheory.R.ep (l ^ n))
  obtain ⟨g, rfl⟩ := ClassFieldsTheory.R.modCyclotomicChar_surjective (m := l ^ n) t
  have := ClassFieldsTheory.R.minkowski_mem_of_forall_inertia_le (F := AutomorphyLiftingStatement.cyc (l ^ n)) (V := V) (fun a ha => ⟨1, one_mem _, by
      rw [map_one]; exact (ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 ha).symm⟩) (fun Q hQ a ha => by
    by_cases hq : (l : Zb) ∈ Q
    · obtain ⟨s, rfl⟩ := same_bot hp hP hQ hl hq
      exact ⟨_, mem_Ine_smul.1 ha, by simp [mul_comm]⟩
    · refine ⟨1, one_mem _, ?_⟩
      rw [map_one]
      refine (ClassFieldsTheory.R.modCyclotomicChar_eq_one_of_mem_inertia (P := Q) (fun h => hq (hQ.isPrime.mem_of_pow_mem n ?_)) ha).symm
      simpa using h) g
  obtain ⟨i, hi, e⟩ := this
  exact ⟨i, hi, e⟩
lemma continuous_ez : Continuous fun g : G => (ez l g : ℤ_[l]) :=
  Units.continuous_val.comp (cyclotomicCharacter.continuous l ℚ Qb)
theorem cyclotomic_surjective_on_inertia (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (u : ℤ_[l]ˣ) : ∃ g ∈ Ine P, ez l g = u := by
  have hp : l.Prime := Fact.out
  let S : ℕ → Set G := fun n => (Ine P : Set G) ∩ {g | ‖(ez l g : ℤ_[l]) - (u : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(n : ℤ))}
  have cl : ∀ n, IsClosed (S n) := fun n => (LarsenPink.closed_Ine P).inter
    (isClosed_le ((continuous_ez.sub continuous_const).norm) continuous_const)
  have ne : ∀ n, (S n).Nonempty := fun n => by
    obtain ⟨g, hg, e⟩ := exists_mem_Ine_ep_eq (l := l) n hP hl (Units.map (PadicInt.toZModPow n).toMonoidHom u)
    refine ⟨g, hg, ?_⟩
    have h1 : PadicInt.toZModPow n ((ez l g : ℤ_[l]) - (u : ℤ_[l])) = 0 := by
      rw [map_sub, toZModPow_ez_eq_ep, e, sub_eq_zero]; rfl
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow] at h1
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (by simpa using h1)
  have dec : ∀ n, S (n + 1) ⊆ S n := fun n g hg => ⟨hg.1, hg.2.trans (zpow_le_zpow_right₀
    (show (1 : ℝ) ≤ l by exact_mod_cast hp.one_le) (show -((n + 1 : ℕ) : ℤ) ≤ -(n : ℤ) by push_cast; omega))⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S dec ne
    (cl 0).isCompact cl
  have hg := Set.mem_iInter.1 hg
  refine ⟨g, (hg 0).1, Units.ext (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))))⟩
  refine le_of_forall_pos_le_add fun ε h0 => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (show (l : ℝ)⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have : ‖(ez l g : ℤ_[l]) - (u : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(n : ℤ)) := (hg n).2
  rw [zpow_neg, zpow_natCast, ← inv_pow] at this
  linarith
theorem decomposition_eq_frobenius_pow_mul_inertia_mul_gal (k N : Fld) (P : Ideal Zb) (φ : G) (hk : FiniteDimensional ℚ k) (hN : FiniteDimensional ℚ N)
    (hP : P.IsMaximal) (h : IsFrob k P φ) : φ ∈ AutomorphyLiftingStatement.loc k P ∧ ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∃ (m : ℕ) (i h : G),
      i ∈ Ine P ⊓ Gal k ∧ h ∈ Gal N ∧ g = φ ^ m * i * h := by
  refine ⟨frob_loc h, fun g hg => ?_⟩
  obtain ⟨w, hw, e⟩ := exists_mem_weilGroup_inv_mul_mem_gal N hg
  have hs := frob_dec h hw
  set d := deg k P w
  have := finiteIndex_gal_of_finiteDimensional N
  obtain ⟨r, r0, hr⟩ := (Gal N).exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero φ
  have r1 : (1 : ℤ) ≤ r := by exact_mod_cast r0
  have hm : (0 : ℤ) ≤ d + r * d.natAbs := by
    have : (0 : ℤ) ≤ d + d.natAbs := by omega
    nlinarith [Int.natCast_nonneg d.natAbs]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hm
  set c : G := (φ ^ r) ^ (-(d.natAbs : ℤ)) with hc
  have cl : c ∈ AutomorphyLiftingStatement.loc k P := zpow_mem (pow_mem (frob_loc h) r) _
  have e1 : φ ^ m * c = φ ^ d := by
    rw [hc, ← zpow_natCast φ m, ← zpow_natCast φ r, ← zpow_mul, ← zpow_add, ← hm]
    congr 1; ring
  refine ⟨m, c * ((φ ^ d)⁻¹ * w) * c⁻¹, c * (w⁻¹ * g), conj_II' cl hs, mul_mem (zpow_mem hr.2 _) e, ?_⟩
  calc g = φ ^ d * ((φ ^ d)⁻¹ * w) * (w⁻¹ * g) := by group
    _ = _ := by rw [← e1]; group
end EllipticTateModule.InertiaCyclotomicReciprocity
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WithZero
open scoped Classical Matrix Pointwise Topology
noncomputable section
namespace EllipticTateModule.InertiaCyclotomicReciprocity
section
variable {k : Type} [Field k] [NumberField k] {v : HeightOneSpectrum (𝓞 k)}
lemma lt_exp {y : FinitePlaceCompletion v} (h : Valued.v y < 1) : Valued.v y ≤ exp (-1 : ℤ) := by
  by_cases y0 : y = 0
  · simp [y0]
  · have n0 : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 y0
    rw [← exp_log n0] at h ⊢
    rw [← exp_zero, exp_lt_exp] at h
    rw [exp_le_exp]; omega
lemma v_nat {p : ℕ} (hv : (p : 𝓞 k) ∈ v.asIdeal) : Valued.v (p : FinitePlaceCompletion v) ≤ exp (-1 : ℤ) := lt_exp (by
  have := (val_alg v ((p : 𝓞 k) : k)).trans_lt ((v.valuation_lt_one_iff_mem _).2 hv)
  simpa using this)
lemma principalUnits_mono₂ {m n : ℤ} (h : m ≤ n) : PrincipalUnits₅ v m ≤ PrincipalUnits₅ v n := fun _ ha =>
  ⟨ha.1, ha.2.trans (exp_le_exp.2 h)⟩
lemma pow_prime_mem_principalUnits_sub_one {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal) {m : ℤ} (hm : m ≤ -1) {z : (FinitePlaceCompletion v)ˣ}
    (hz : z ∈ PrincipalUnits₅ v m) : z ^ p ∈ PrincipalUnits₅ v (m - 1) := by
  refine ⟨by simp [hz.1], ?_⟩
  have ht1 : Valued.v ((z : FinitePlaceCompletion v) - 1) ≤ 1 := hz.2.trans (by
    rw [← exp_zero, exp_le_exp]; omega)
  let T : v.adicCompletionIntegers k := ⟨(z : FinitePlaceCompletion v) - 1, ht1⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp T 1
  have e := congrArg (Subtype.val) hr
  have e2 : (z : FinitePlaceCompletion v) ^ p - 1 = ((z : FinitePlaceCompletion v) - 1) ^ p + (p : FinitePlaceCompletion v) * ((z : FinitePlaceCompletion v) - 1) * (r : FinitePlaceCompletion v) := by
    have : ((z : FinitePlaceCompletion v) - 1 + 1) ^ p = ((z : FinitePlaceCompletion v) - 1) ^ p + 1 + (p : FinitePlaceCompletion v) * ((z : FinitePlaceCompletion v) - 1) * (r : FinitePlaceCompletion v) := by
      simpa [T] using e
    rw [sub_add_cancel] at this
    rw [this]; ring
  have hr1 : Valued.v (r : FinitePlaceCompletion v) ≤ 1 := r.2
  have ex : exp (m - 1) = exp m * exp (-1 : ℤ) := by rw [← exp_add]; rfl
  have hm1 : (exp m : WithZero (Multiplicative ℤ)) ≤ exp (-1 : ℤ) := exp_le_exp.2 hm
  obtain ⟨c, rfl⟩ : ∃ c, p = c + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  push_cast
  rw [e2]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_pow, pow_add, ex, sq]
    exact (mul_le_mul' (pow_le_one' ht1 c) (mul_le_mul' hz.2 (hz.2.trans hm1))).trans_eq (one_mul _)
  · rw [map_mul, map_mul, ex, mul_comm (exp m)]
    exact (mul_le_of_le_one_right' hr1).trans (mul_le_mul' (v_nat hv) hz.2)
lemma pow_prime_pow_mem_principalUnits {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal) {z : (FinitePlaceCompletion v)ˣ} (hz : z ∈ PrincipalUnits₅ v (-1)) (b : ℕ) :
    z ^ p ^ b ∈ PrincipalUnits₅ v (-1 - b) := by
  induction b with
  | zero => simpa using hz
  | succ b ih =>
    rw [pow_succ, pow_mul]
    have := pow_prime_mem_principalUnits_sub_one hp hv (by omega) ih
    convert this using 2
    push_cast; ring
attribute [local instance] Ideal.Quotient.field in
lemma q_int {u : (FinitePlaceCompletion v)ˣ} {n : 𝓞 k} (hn : n ∉ v.asIdeal) (e : (u : FinitePlaceCompletion v) = algebraMap k _ (n : k)) :
    u ^ (Nat.card (𝓞 k ⧸ v.asIdeal) - 1) ∈ PrincipalUnits₅ v (-1) := by
  have := v.isMaximal
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  have h1 : Valued.v (u : FinitePlaceCompletion v) = 1 := by
    rw [e, val_alg]; exact (v.valuation_eq_one_iff_notMem (K := k)).2 hn
  have h2 := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk v.asIdeal n)
    (mt Ideal.Quotient.eq_zero_iff_mem.1 hn)
  rw [← map_pow, ← map_one (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq,
    ← v.valuation_lt_one_iff_mem (K := k)] at h2
  refine ⟨by simp [h1], lt_exp ?_⟩
  rw [Nat.card_eq_fintype_card, Units.val_pow_eq_pow_val, e]
  have := (val_alg v _).trans_lt h2
  simpa using this
lemma q_unit {a : (FinitePlaceCompletion v)ˣ} (ha : a ∈ CompletionUnits v) : a ^ (Nat.card (𝓞 k ⧸ v.asIdeal) - 1) ∈ PrincipalUnits₅ v (-1) := by
  have h1 := mem_completionUnits_iff_valued.1 ha
  obtain ⟨w, hs⟩ := (HeightOneSpectrum.denseRange_algebraMap k v).exists_mem_open
    ((open_le v (-1)).preimage (continuous_const (y := (a : FinitePlaceCompletion v)).sub continuous_id)) ⟨a, by simp⟩
  have hs : Valued.v ((a : FinitePlaceCompletion v) - algebraMap k _ w) ≤ exp (-1 : ℤ) := hs
  have hs' : Valued.v ((a : FinitePlaceCompletion v) - algebraMap k _ w) < 1 := hs.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)
  have hw : v.valuation k w = 1 := by
    rw [← val_alg, show algebraMap k (FinitePlaceCompletion v) w = a - (a - algebraMap k _ w) by ring]
    rw [Valuation.map_sub_eq_of_lt_left _ (by rwa [h1]), h1]
  obtain ⟨n, d, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (K := k) _ hw.le
  have hd := (v.valuation_eq_one_iff_notMem (K := k)).2 d.2
  change w * ((d : 𝓞 k) : k) = (n : k) at hab
  change v.valuation k ((d : 𝓞 k) : k) = 1 at hd
  have hn : v.valuation k (n : k) = 1 := by rw [← hab, map_mul, hw, hd, mul_one]
  have mk : ∀ y : k, v.valuation k y = 1 → algebraMap k (FinitePlaceCompletion v) y ≠ 0 := fun y hy h => by
    have := val_alg v y
    rw [h, hy, map_zero] at this; exact zero_ne_one this
  let D : (FinitePlaceCompletion v)ˣ := Units.mk0 _ (mk _ hd)
  let M : (FinitePlaceCompletion v)ˣ := Units.mk0 _ (mk _ hn)
  have hc : a * D * M⁻¹ ∈ PrincipalUnits₅ v (-1) := by
    have vD : Valued.v (D : FinitePlaceCompletion v) = 1 := (val_alg v _).trans hd
    have vM : Valued.v (M : FinitePlaceCompletion v) = 1 := (val_alg v _).trans hn
    refine ⟨by simp [h1, vD, vM], ?_⟩
    have e : ((a * D * M⁻¹ : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 = ((a : FinitePlaceCompletion v) - algebraMap k _ w) * D * (M : FinitePlaceCompletion v)⁻¹ := by
      have : (M : FinitePlaceCompletion v) = algebraMap k _ w * D := by
        simp only [M, D, Units.val_mk0, ← map_mul, hab]
      rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
      rw [this]; ring
    rw [e, map_mul, map_mul, vD, map_inv₀, vM]; simpa using hs
  have := mul_mem (mul_mem (Subgroup.pow_mem _ hc (Nat.card (𝓞 k ⧸ v.asIdeal) - 1))
    (q_int (u := M) (n := n) ((v.valuation_eq_one_iff_notMem (K := k)).1 hn) rfl))
    (inv_mem (q_int (u := D) (n := d) d.2 rfl))
  convert this using 1
  rw [mul_pow, mul_pow, inv_pow]; group
lemma pw {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 k) ∈ v.asIdeal) {a : (FinitePlaceCompletion v)ˣ} (ha : a ∈ CompletionUnits v)
    {U : Subgroup (FinitePlaceCompletion v)ˣ} (hU : IsOpen (U : Set (FinitePlaceCompletion v)ˣ)) :
    ∃ b : ℕ, a ^ ((Nat.card (𝓞 k ⧸ v.asIdeal) - 1) * p ^ b) ∈ U := by
  obtain ⟨n, hn⟩ := exists_principalUnits_subset (hU.mem_nhds (one_mem U))
  refine ⟨(-n).toNat, hn ?_⟩
  rw [pow_mul]
  exact principalUnits_mono₂ (by omega) (pow_prime_pow_mem_principalUnits hp hv (q_unit ha) _)
end
theorem inertia_character_pow_eq_one (k : Fld) (A : Type) [CommGroup A] (χ : G → A) (p : ℕ) (P : Ideal Zb) (hk : FiniteDimensional ℚ k)
    (hp : p.Prime) (hP : P.IsMaximal) (hpP : (p : Zb) ∈ P) (hχ : IsOpenKernelHom (AutomorphyLiftingStatement.loc k P) χ) (g : G)
    (hg : g ∈ Ine P ⊓ Gal k) : ∃ b : ℕ, χ g ^ ((normOfPlaceUnder k P - 1) * p ^ b) = 1 := by
  have := numberField_intermediateField k hk
  have := Fact.mk hp
  obtain ⟨hh, N, hN, hker⟩ := hχ
  let x : WeilDeligneTheory.Pt := ptP k hk P hP
  let c : x.D →* A := MonoidHom.mk' (fun g => χ g) fun a b => hh a a.2 b b.2
  let K : Subgroup G := c.ker.map x.D.subtype
  have hKl : K ≤ AutomorphyLiftingStatement.loc k P := by rintro _ ⟨a, -, rfl⟩; exact a.2
  have hK : ∀ a (ha : a ∈ AutomorphyLiftingStatement.loc k P), χ a = 1 → a ∈ K := fun a ha e => ⟨⟨a, ha⟩, e, rfl⟩
  obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P hP hpP
  have hfd : FiniteDimensional ℚ (k ⊔ N : Fld) := inferInstance
  have op : IsOpen ((K.comap (PadicHodge.res j) : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) :=
    Subgroup.isOpen_mono (H₁ := PadicHodge.localGaloisComap j (k ⊔ N) P) (fun γ hγ => by
      have h1 : PadicHodge.res j γ ∈ AutomorphyLiftingStatement.loc (k ⊔ N) P := hγ
      have h2 : PadicHodge.res j γ ∈ AutomorphyLiftingStatement.loc k P := ⟨h1.1, Gal_anti le_sup_left h1.2⟩
      exact hK _ h2 (hker _ ⟨h2, Gal_anti le_sup_right h1.2⟩))
      ((PadicHodge.trans p).op P j (k ⊔ N) hj hfd).1
  obtain ⟨k', hk', fd', e⟩ := (PadicHodge.trans p).exact P j k hj hk (K.comap (PadicHodge.res j))
    (fun γ hγ => hKl hγ) op
  have eK : AutomorphyLiftingStatement.loc k' P = K := by
    refine le_antisymm (fun a ha => ?_) (fun a ha => ?_)
    · obtain ⟨γ, rfl⟩ := LarsenPink.res_surj hP hj ha.1
      have : γ ∈ PadicHodge.localGaloisComap j k' P := ha
      rw [e] at this; exact this
    · obtain ⟨γ, rfl⟩ := LarsenPink.res_surj hP hj (hKl ha).1
      have : γ ∈ PadicHodge.localGaloisComap j k' P := by rw [e]; exact ha
      exact this
  let y : WeilDeligneTheory.Pt := ptP k' fd' P hP
  have hab : x.Ab y := ⟨⟨hk', rfl⟩, fun a ha b hb => by
    change _ ∈ AutomorphyLiftingStatement.loc k' P
    rw [eK]
    refine hK _ (mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)) ?_
    have := map_commutatorElement c ⟨a, ha⟩ ⟨b, hb⟩
    simpa [commutatorElement_def, c] using this⟩
  obtain ⟨n, hn⟩ := exists_localNorm_hom hab.1
  have hNm : (n.range : Set x.Kˣ) = x.LocalNormGroup y := Set.ext fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, by rw [← e, hn]⟩, fun ⟨b, e⟩ => ⟨b, Units.ext (by rw [hn, e])⟩⟩
  have opn := ((ClassFieldsTheory.classFieldTheory_of_reciprocity.le x n.range).1 ⟨y, hab, hNm⟩).1
  have hgW : g ∈ x.W := localInertiaGroup_le_weilGroup hg
  let w : x.W := ⟨g, hgW⟩
  have ha : weilReciprocityMap x w ∈ CompletionUnits x.v := mem_completionUnits_iff_ord.2 ((ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x w).trans (neg_eq_zero.2 (deg_eq_zero_of_mem_localInertiaGroup (k := k) (P := P) hg)))
  obtain ⟨b, hb⟩ := pw hp ((R.mem_over x.ov).1 hpP) ha opn
  refine ⟨b, ?_⟩
  set m : ℕ := (Nat.card (𝓞 x.k ⧸ x.v.asIdeal) - 1) * p ^ b with hm
  have hq : (normOfPlaceUnder k P - 1) * p ^ b = m := rfl
  rw [hq]
  rw [← map_pow] at hb
  let gm : x.D := ⟨((w ^ m : x.W) : G), weilGroup_le_loc (w ^ m).2⟩
  have s1 : localArtinMap₂ x (weilReciprocityMap x (w ^ m)) = toAb gm⁻¹ := by rw [rec_spec ClassFieldsTheory.classFieldTheory_of_reciprocity x _ gm rfl, toAb_inv]
  have s2 : ((gm⁻¹ : x.D) : G) ∈ y.D := (((phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x).2 y hab).1 _ gm⁻¹ s1).2
    (by rw [← hNm]; exact hb)
  have s3 : ((gm⁻¹ : x.D) : G) ∈ K := eK ▸ s2
  obtain ⟨a, ha', e'⟩ := s3
  have s4 : a = gm⁻¹ := Subtype.ext e'
  have s5 : c gm = 1 := by
    have : c gm⁻¹ = 1 := s4 ▸ ha'
    simpa using this
  have s6 : gm = (⟨g, weilGroup_le_loc hgW⟩ : x.D) ^ m := Subtype.ext (by simp [gm, w])
  rw [s6, map_pow] at s5
  exact s5
end EllipticTateModule.InertiaCyclotomicReciprocity
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WithZero
open scoped Classical Matrix Pointwise Topology
noncomputable section
namespace EllipticTateModule.InertiaCyclotomicReciprocity
variable {l : ℕ} [Fact l.Prime]
lemma ex_emb (x : WeilDeligneTheory.Pt) {j : Qb →+* Ql l} (h : PadicHodge.Ind j x.P) : ∃ e, ClassFieldsTheory.T.Emb x j e := by
  obtain ⟨v, τ, H⟩ := R.exists_ellAdicCharacterLocal (j.comp (algebraMap x.k Qb))
  have : x.v = v := by
    have := v.isMaximal
    refine (HeightOneSpectrum.ext (v.isMaximal.eq_of_le x.v.isPrime.ne_top fun a ha => ?_)).symm
    rw [← x.ov]
    exact (h _).2 (H.lt ha)
  subst this
  exact ⟨τ, h, H.1, fun a => congrArg (fun f => f a) H.2⟩
theorem eps_sq (x : WeilDeligneTheory.Pt) (hs : Dec x.P ≤ Gal x.k) {j : Qb →+* Ql l} {e : x.K →+* Ql l} (h : ClassFieldsTheory.T.Emb x j e)
    (w : x.W) (hw : (w : G) ∈ LocalInertiaGroup x.k x.P) : eps l w ^ 2 = e (weilReciprocityMap x w) ^ 2 := by
  let x0 : WeilDeligneTheory.Pt := ptP ⊥ inferInstance x.P x.max
  have hle : x0.IsLocalExtension x := ⟨bot_le, rfl⟩
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext x0 x hle
  have h1 := locDeg hle hf
  have hD : x0.D ≤ x.D := fun g hg => ⟨hg.1, hs hg.1⟩
  rw [Subgroup.relIndex_eq_one.2 (show x0.D ≤ x.D from hD)] at h1
  let _ := f.toAlgebra
  have hW := (weil.sub x0 x hle).1
  have mW : (w : G) ∈ x0.W := (hW.le w.2).1
  let w0 : x0.W := ⟨w, mW⟩
  have h0 : ClassFieldsTheory.T.Emb x0 j (e.comp f) := ⟨h.1, h.2.1.comp hf.1, fun a => by
    have hb : (a : Qb) ∈ x.k := (bot_le : (⊥ : Fld) ≤ x.k) a.2
    rw [RingHom.comp_apply, hf.2 a ⟨_, hb⟩ rfl, h.2.2]⟩
  obtain ⟨γ, hγ⟩ := LarsenPink.res_surj x.max h.1 (weilGroup_le_loc w.2).1
  have e1 := ClassFieldsTheory.LA.eps_rec ClassFieldsTheory.classFieldTheory_of_reciprocity h0 rfl (w := w0) hγ.symm ⟨hw.1, (weilGroup_le_loc mW).2⟩
  have e2 := rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity x0 x hle w0 w rfl
  rw [localNorm_eq₂ hle.1 ((isExt_iff hle.1).1 hf)] at e2
  obtain ⟨c, hc⟩ : ∃ c, algebraMap x0.K x.K c = (weilReciprocityMap x w : x.K) := by
    have : (weilReciprocityMap x w : x.K) ∈ (⊥ : Subalgebra x0.K x.K) := by
      rw [Subalgebra.bot_eq_top_of_finrank_eq_one h1]; trivial
    exact Algebra.mem_bot.1 this
  rw [← hc, Algebra.norm_algebraMap, h1, pow_one] at e2
  rw [← hc, show e (algebraMap x0.K x.K c) = (e.comp f) c from rfl, ← e2, ← e1, ← hγ]
  exact congrArg (· ^ 2) ((PadicHodge.trans l).eps j γ)
end EllipticTateModule.InertiaCyclotomicReciprocity
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WithZero
open scoped Classical Matrix Pointwise Topology
noncomputable section
namespace EllipticTateModule.InertiaCyclotomicReciprocity
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]
abbrev iq (l : ℕ) [Fact l.Prime] : ℚ_[l] →+* Ql l := algebraMap ℚ_[l] (Ql l)
def At (τ : k →+* ℚ_[l]) (v : HeightOneSpectrum (𝓞 k)) : Prop := ∀ x : 𝓞 k, x ∈ v.asIdeal ↔ ‖τ x‖ < 1
structure IsPadicEmbeddingLift (τ : k →+* ℚ_[l]) (P : Ideal Zb) (j : Qb →+* Ql l) : Prop where
  max : P.IsMaximal
  hl : (l : Zb) ∈ P
  ind : PadicHodge.Ind j P
  ext : ∀ a : k, j a = iq l (τ a)
lemma exists_lift_of_padic_embedding (τ : k →+* ℚ_[l]) : ∃ P j, IsPadicEmbeddingLift τ P j := by
  obtain ⟨j, hj⟩ := R.ext_emb (algebraMap k Qb) ((iq l).comp τ)
  obtain ⟨P, h1, h2, h3⟩ := (PadicHodge.trans l).ind j
  exact ⟨P, j, h1, h2, h3, hj⟩
lemma norm_j {τ : k →+* ℚ_[l]} {j : Qb →+* Ql l} (h : ∀ a : k, j a = iq l (τ a)) (a : k) : ‖j a‖ = ‖τ a‖ := by
  rw [h, norm_algebraMap']
lemma IsPadicEmbeddingLift.under {τ : k →+* ℚ_[l]} {P j} (h : IsPadicEmbeddingLift τ P j) (x : 𝓞 k) : x ∈ P.under (𝓞 k) ↔ ‖τ x‖ < 1 := by
  rw [← norm_j h.ext]
  exact h.ind (algebraMap (𝓞 k) Zb x)
lemma IsPadicEmbeddingLift.over {τ : k →+* ℚ_[l]} {P j} {v : HeightOneSpectrum (𝓞 k)} (h : IsPadicEmbeddingLift τ P j) (a : At τ v) :
    P.under (𝓞 k) = v.asIdeal := Ideal.ext fun x => (h.under x).trans (a x).symm
lemma at_unique {τ τ' : k →+* ℚ_[l]} {v : HeightOneSpectrum (𝓞 k)} (a : At τ v) (a' : At τ' v) : τ = τ' := by
  obtain ⟨P, j, h⟩ := exists_lift_of_padic_embedding τ
  obtain ⟨P', j', h'⟩ := exists_lift_of_padic_embedding τ'
  have := h.max
  have := h'.max
  obtain ⟨g, hg, e⟩ := trans_primes k P P' ((h.over a).trans (h'.over a').symm)
  have i2 : PadicHodge.Ind (j'.comp (g : Qb →+* Qb)) P := by
    have := LarsenPink.Ind.comp h'.ind g
    rwa [e, inv_smul_smul] at this
  obtain ⟨γ, hγ⟩ := LarsenPink.exists_gal h.max h.ind i2
  refine RingHom.ext fun b => (iq l).injective ?_
  have e1 := hγ (b : Qb)
  have e2 : g (b : Qb) = b := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ b.2
  rw [h.ext, show (γ (iq l (τ b))) = iq l (τ b) from γ.commutes _] at e1
  rw [← h'.ext, ← e2]
  exact e1
lemma exists_place_embeddingLiesAt (τ : k →+* ℚ_[l]) : ∃ v : HeightOneSpectrum (𝓞 k), At τ v ∧ (l : 𝓞 k) ∈ v.asIdeal := by
  obtain ⟨P, j, h⟩ := exists_lift_of_padic_embedding τ
  let x := ptP k inferInstance P h.max
  exact ⟨x.v, h.under, (R.mem_over (l := l) x.ov).1 h.hl⟩
lemma ex_at (hs : SplC l k) {v : HeightOneSpectrum (𝓞 k)} (hv : (l : 𝓞 k) ∈ v.asIdeal) :
    ∃ τ : k →+* ℚ_[l], At τ v := by
  obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k v
  have hl : (l : Zb) ∈ P := (R.mem_over ho).2 hv
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P hP hl
  let σ : k →+* Ql l := j.comp (algebraMap k Qb)
  have hr : ∀ a, σ a ∈ (iq l).range := fun a => by
    have : σ a ∈ (⊥ : IntermediateField ℚ_[l] (Ql l)) := (InfiniteGalois.mem_bot_iff_fixed _).2 fun γ => by
      have h1 : PadicHodge.res j γ ∈ Dec P := ((PadicHodge.trans l).range P j hj) ▸ ⟨γ, rfl⟩
      have h2 : PadicHodge.res j γ (a : Qb) = a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hs P hP hl h1) _ a.2
      have := PadicHodge.res_spec j γ (a : Qb)
      rw [h2] at this
      exact this.symm
    exact IntermediateField.mem_bot.1 this
  let E := RingEquiv.ofBijective (iq l).rangeRestrict
    ⟨fun a b h => (iq l).injective (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let τ : k →+* ℚ_[l] := (E.symm : _ →+* _).comp (σ.codRestrict (iq l).range hr)
  have e : ∀ a : k, j a = iq l (τ a) := fun a =>
    (congrArg Subtype.val (E.apply_symm_apply (σ.codRestrict (iq l).range hr a))).symm
  exact ⟨τ, fun x => by rw [← ho, ← norm_j e]; exact hj (algebraMap (𝓞 k) Zb x)⟩
lemma prod_S {A : Type} [CommGroup A] (hs : SplC l k) (F : HeightOneSpectrum (𝓞 k) → A) (f : (k →+* ℚ_[l]) → A)
    (h : ∀ τ v, At τ v → (l : 𝓞 k) ∈ v.asIdeal → F v = f τ) : ∏ v ∈ R.PlacesOverPrime₅ k l, F v = ∏ᶠ τ, f τ := by
  choose pl h1 h2 using exists_place_embeddingLiesAt (k := k) (l := l)
  have inj : Function.Injective pl := fun a b e => at_unique (h1 a) (e ▸ h1 b)
  have : Finite (k →+* ℚ_[l]) := Finite.of_injective
    (fun τ => (⟨pl τ, mem_Sl.2 (h2 τ)⟩ : {v // v ∈ R.PlacesOverPrime₅ k l})) fun a b e => inj (congrArg Subtype.val e)
  have := Fintype.ofFinite (k →+* ℚ_[l])
  rw [finprod_eq_prod_of_fintype]
  refine (Finset.prod_bij (fun τ _ => pl τ) (fun τ _ => mem_Sl.2 (h2 τ)) (fun a _ b _ e => inj e)
    (fun v hv => ?_) fun τ _ => (h τ _ (h1 τ) (h2 τ)).symm).symm
  obtain ⟨τ, hτ⟩ := ex_at hs (mem_Sl.1 hv)
  exact ⟨τ, Finset.mem_univ _, HeightOneSpectrum.ext (Ideal.ext fun x => (h1 τ x).trans (hτ x).symm)⟩
end EllipticTateModule.InertiaCyclotomicReciprocity
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WithZero
open scoped Classical Matrix Pointwise Topology
noncomputable section
namespace EllipticTateModule.InertiaCyclotomicReciprocity
lemma val_gen {k : Fld} [NumberField k] {v : HeightOneSpectrum (𝓞 k)} {r : 𝓞 k} {h : ℕ} (r0 : r ≠ 0)
    (hr : Ideal.span {r} = v.asIdeal ^ h) (r1 : (r : k) ≠ 0) :
    od (evI v (principalIdele₄ k (Units.mk0 (r : k) r1))) = h ∧
      ∀ w, w ≠ v → evI w (principalIdele₄ k (Units.mk0 (r : k) r1)) ∈ CompletionUnits w := by
  have e : ∀ w : HeightOneSpectrum (𝓞 k), Valued.v (evI w (principalIdele₄ k (Units.mk0 (r : k) r1)) : FinitePlaceCompletion w) =
      w.intValuation r := fun w => (val_alg w _).trans (w.valuation_of_algebraMap r)
  refine ⟨completion_ord_eq_iff.2 ?_, fun w hw => mem_completionUnits_iff_valued.2 ?_⟩
  · rw [e, v.intValuation_if_neg r0, hr, Associates.mk_pow, Associates.count_pow
      (Associates.mk_ne_zero.2 v.ne_bot) v.associates_irreducible, Associates.count_self v.associates_irreducible,
      mul_one]
  · rw [e, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hm
    have := w.isPrime
    have : v.asIdeal ≤ w.asIdeal := Ideal.IsPrime.le_of_pow_le (hr ▸ (Ideal.span_singleton_le_iff_mem _).2 hm)
    exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top this).symm)
theorem recM : T.CyclotomicPowerReciprocity := by
  intro l _ k A _ e χ n N h π P₀ φ hk hs hχ hl hN hP₀ hl₀ hφ hπ
  have := numberField_intermediateField k hk
  obtain ⟨hh, M, hM, hker⟩ := hχ
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let c : Gal k →* A := MonoidHom.mk' (fun g => χ g) fun a b => hh a a.2 b b.2
  have co : IsOpen (c.ker : Set (Gal k)) := Subgroup.isOpen_mono (H₁ := (Gal M).subgroupOf (Gal k))
    (fun g hg => hker g ⟨g.2, hg⟩) ((isOpen_Gal M).preimage continuous_subtype_val)
  have cc : Continuous c := continuous_of_continuousAt_one c (by
    rw [ContinuousAt, nhds_discrete A, Filter.tendsto_pure]
    exact Filter.eventually_of_mem (co.mem_nhds (one_mem _)) fun g hg => by simpa using hg)
  obtain ⟨c1, c2, -, c4⟩ := (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k A c cc
  have hl4 : ∀ v P hP ho (w : WW k P), hecke k c (atF v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)) = χ w :=
    fun v P hP ho w => c4 v P hP ho w ⟨w, (weilGroup_le_loc w.2).2⟩ _ rfl (localIdele_spec _ _)
  let μ : IdeleGroup₄ k →* A := hecke k c ^ (2 * N)
  have μa : ∀ a, μ a = hecke k c a ^ (2 * N) := fun _ => rfl
  have inf : ∀ a : IdeleGroup₄ k, μ (a.1, 1) = 1 := fun a => by rw [μa, pow_mul, hecke_sq ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k cc, one_pow]
  obtain ⟨v₀, ho₀⟩ : ∃ v₀ : HeightOneSpectrum (𝓞 k), P₀.under (𝓞 k) = v₀.asIdeal := ⟨(ptP k hk P₀ hP₀).v, rfl⟩
  rw [ho₀] at hπ
  let x₀ : WeilDeligneTheory.Pt := ⟨k, inferInstance, v₀, P₀, hP₀, ho₀⟩
  have r0 : π ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h v₀.ne_bot (hπ.symm.trans (Ideal.span_singleton_eq_bot.2 rfl))
  have r1 : (π : k) ≠ 0 := by simpa using r0
  obtain ⟨od0, odv⟩ := val_gen (v := v₀) r0 hπ r1
  set u0 : kˣ := Units.mk0 (π : k) r1
  have unr : ∀ v P hP ho (w : WW k P), v ≠ v₀ → weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w = evI v (principalIdele₄ k u0) →
      (w : G) ∈ LocalInertiaGroup k P := fun v P hP ho w hv hw => (deg_eq_zero w.2).1 (neg_eq_zero.1
        ((ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, v, P, hP, ho⟩ w).symm.trans (by rw [hw]; exact odv v hv)))
  have hv₀ : v₀ ∉ PlacesOverPrime₅ k l := fun m => hl₀ ((mem_over ho₀).2 (mem_Sl.1 m))
  have pf := prod_formula (μ := μ) (c1.pow _) (insert v₀ (PlacesOverPrime₅ k l)) (a := principalIdele₄ k u0) (inf _) fun v hv => by
    rw [Finset.mem_insert, not_or] at hv
    obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k v
    obtain ⟨w, hw⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, v, P, hP, ho⟩ (evI v (principalIdele₄ k u0))
    have hI := unr v P hP ho w hv.1 hw
    rw [← hw, μa, hl4, mul_comm, pow_mul, hN P hP (fun m => hv.2 (mem_Sl.2 ((mem_over ho).1 m))) w hI, one_pow]
  rw [μa, c2, one_pow, Finset.prod_insert hv₀] at pf
  have t0 : μ (atF v₀ (evI v₀ (principalIdele₄ k u0))) = (χ φ ^ (2 * N * h))⁻¹ := by
    obtain ⟨w, hw⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x₀ (evI v₀ (principalIdele₄ k u0))
    have hd : deg k P₀ w = -h := by
      have := ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x₀ w; rw [hw, od0] at this; change (h : ℤ) = -deg k P₀ w at this; omega
    have hσ := frob_dec hφ w.2
    have e1 : (⟨w, (weilGroup_le_loc w.2).2⟩ : Gal k) = ⟨φ, hφ.1⟩ ^ (deg k P₀ w) * ⟨_, hσ.2⟩ := Subtype.ext (by simp)
    have e2 := congrArg c e1
    rw [map_mul, map_zpow] at e2
    change χ w = χ φ ^ deg k P₀ w * χ ((φ ^ deg k P₀ w)⁻¹ * w) at e2
    rw [← hw, μa, hl4 v₀ P₀ hP₀ ho₀ w, e2, hd, mul_pow,
      show χ ((φ ^ (-(h : ℤ)))⁻¹ * w) ^ (2 * N) = 1 by
        rw [← hd, mul_comm, pow_mul, hN P₀ hP₀ hl₀ _ ⟨hσ.1, hσ.2⟩, one_pow],
      mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
    congr 1; push_cast; ring
  have ne0 : ∀ (τ : k →+* ℚ_[l]) v, (l : 𝓞 k) ∈ v.asIdeal → v ≠ v₀ := fun τ v hlv e =>
    hl₀ ((mem_over ho₀).2 (e ▸ hlv))
  have hn1 : ∀ τ : k →+* ℚ_[l], ‖τ π‖ = 1 := fun τ => by
    obtain ⟨v, hv, hlv⟩ := exists_place_embeddingLiesAt τ
    have h1 : ‖τ π‖ ≤ 1 := by
      have := R.norm_int ((iq l).comp τ) π
      rwa [RingHom.comp_apply, norm_algebraMap'] at this
    refine le_antisymm h1 (not_lt.1 fun h2 => ?_)
    have h3 : Valued.v ((evI v (principalIdele₄ k u0) : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) = 1 := mem_completionUnits_iff_valued.1 (odv v (ne0 τ v hlv))
    exact (v.valuation_eq_one_iff_notMem (K := k)).1 ((val_alg v _).symm.trans h3) ((hv π).2 h2)
  refine ⟨fun τ => PadicInt.mkUnits (hn1 τ), fun τ => rfl, ?_⟩
  have tl := prod_S hs (fun v => μ (atF v (evI v (principalIdele₄ k u0))))
    (fun τ => e (PadicInt.mkUnits (hn1 τ)) ^ (2 * N * n τ)) fun τ v hv hlv => by
    obtain ⟨P, j, hL⟩ := exists_lift_of_padic_embedding τ
    have ho := hL.over hv
    let x : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hL.max, ho⟩
    obtain ⟨w, hw⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x (evI v (principalIdele₄ k u0))
    have hI := unr v P hL.max ho w (ne0 τ v hlv) hw
    have hχw := hl τ P hL.max hL.hl hL.under w hI.1
    obtain ⟨e', he'⟩ := ex_emb x hL.ind
    have sq := eps_sq x (hs P hL.max hL.hl) he' w hI
    have e3 : e' (weilReciprocityMap x w) = iq l (τ π) := by
      rw [hw]
      exact (he'.2.2 (π : k)).trans (hL.ext (π : k))
    rw [e3] at sq
    have ez2 : ez l w ^ 2 = PadicInt.mkUnits (hn1 τ) ^ 2 := by
      have sq' : iq l ((ez l w : ℤ_[l]) : ℚ_[l]) ^ 2 = iq l (τ π) ^ 2 := sq
      refine Units.ext (Subtype.ext ((iq l).injective ?_))
      simp only [Units.val_pow_eq_pow_val, PadicInt.coe_pow, map_pow]
      exact sq'
    have e4 : e (ez l w) ^ 2 = e (PadicInt.mkUnits (hn1 τ)) ^ 2 := by rw [← map_pow, ez2, map_pow]
    change μ (atF v (evI v (principalIdele₄ k u0))) = _
    rw [← hw, μa, hl4 v P hL.max ho w, hχw]
    calc (e (ez l w) ^ n τ) ^ (2 * N) = (e (ez l w) ^ 2) ^ ((N : ℤ) * n τ) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (e (ez l w)) 2, ← zpow_mul]
          congr 1; push_cast; ring
      _ = (e (PadicInt.mkUnits (hn1 τ)) ^ 2) ^ ((N : ℤ) * n τ) := by rw [e4]
      _ = _ := by
          rw [← zpow_natCast, ← zpow_mul]
          congr 1; push_cast; ring
  rw [t0, tl] at pf
  exact inv_mul_eq_one.1 pf.symm
end EllipticTateModule.InertiaCyclotomicReciprocity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F
noncomputable section
namespace EllipticTateModule
theorem rec : T.CyclotomicPowerReciprocity := InertiaCyclotomicReciprocity.recM
theorem ine : T.AbelianInertiaImages := by
  refine ⟨fun k A _ χ p P hk hp hP hpP hχ g hg => InertiaCyclotomicReciprocity.inertia_character_pow_eq_one k A χ p P hk hp hP hpP hχ g hg,
    fun l _ P hP hl u => InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP hl u, fun k P hk hP => ?_,
    fun k N P φ hk hN hP h => InertiaCyclotomicReciprocity.decomposition_eq_frobenius_pow_mul_inertia_mul_gal k N P φ hk hN hP h⟩
  have := InertiaCyclotomicReciprocity.numberField_intermediateField k hk
  exact exists_frob k P
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F
open scoped Classical Pointwise Topology
noncomputable section
namespace MoretBaillyTheory.PowerResidueRayClass
lemma geom {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) {e : ℕ} (he : (e : R) ∉ I) {t : R}
    (h : t ^ e = 1) (h1 : t - 1 ∈ I) : t = 1 := by
  by_contra hne
  have hg : ∑ i ∈ Finset.range e, t ^ i = 0 := by
    have := mul_geom_sum t e
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  apply he
  have q : Ideal.Quotient.mk I t = 1 := by
    rw [← map_one (Ideal.Quotient.mk I)]; exact Ideal.Quotient.eq.2 h1
  have h3 : Ideal.Quotient.mk I (e : R) = 0 := by
    have := congrArg (Ideal.Quotient.mk I) hg
    simpa [map_sum, q] using this
  exact Ideal.Quotient.eq_zero_iff_mem.1 h3
variable {k : Fld} [NumberField k]
lemma coe_am (a : 𝓞 k) : ((algebraMap (𝓞 k) Zb a : Zb) : Qb) = ((a : k) : Qb) := rfl
lemma coe_smul (g : G) (x : Zb) : ((g • x : Zb) : Qb) = g (x : Qb) := rfl
lemma am_inj : Function.Injective (algebraMap (𝓞 k) Zb) := fun a b h => by
  have h1 : ((a : k) : Qb) = ((b : k) : Qb) := by rw [← coe_am, ← coe_am, h]
  exact RingOfIntegers.ext (Subtype.ext h1)
lemma smul_am {g : G} (hg : g ∈ Gal k) (a : 𝓞 k) : g • algebraMap (𝓞 k) Zb a = algebraMap (𝓞 k) Zb a :=
  RingOfIntegers.ext (by
    rw [coe_smul, coe_am]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (a : k).2)
lemma ex_root {e : ℕ} (e0 : 0 < e) (c : 𝓞 k) : ∃ γ : Zb, γ ^ e = algebraMap (𝓞 k) Zb c := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((c : k) : Qb)) e0
  have hi : IsIntegral ℤ z := IsIntegral.of_pow e0 (hz ▸ RingOfIntegers.isIntegral_coe (algebraMap (𝓞 k) Zb c))
  exact ⟨⟨z, hi⟩, RingOfIntegers.ext hz⟩
lemma ex_z {e : ℕ} (e0 : 0 < e) {ζ : 𝓞 k} (prim : IsPrimitiveRoot ζ e) {c : 𝓞 k} (c0 : c ≠ 0) {γ : Zb}
    (hγ : γ ^ e = algebraMap (𝓞 k) Zb c) {g : G} (hg : g ∈ Gal k) :
    ∃ z : 𝓞 k, z ^ e = 1 ∧ g • γ = algebraMap (𝓞 k) Zb z * γ := by
  have := NeZero.of_pos e0
  have hc : ((γ : Qb)) ^ e = ((c : k) : Qb) := congrArg (fun x : Zb => (x : Qb)) hγ
  have c1 : ((c : k) : Qb) ≠ 0 := fun h => c0 (am_inj (RingOfIntegers.ext (by simpa using h)))
  have g0 : (γ : Qb) ≠ 0 := fun h => by
    rw [h, zero_pow e0.ne'] at hc; exact c1 hc.symm
  have fix : g ((c : k) : Qb) = ((c : k) : Qb) :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ (c : k).2
  have ht : (g (γ : Qb) / γ) ^ e = 1 := by
    rw [div_pow, ← map_pow, hc, fix, div_self c1]
  have pq : IsPrimitiveRoot (((ζ : k) : Qb)) e :=
    prim.map_of_injective (f := (algebraMap (𝓞 k) Zb)) am_inj |>.map_of_injective
      (f := algebraMap Zb Qb) RingOfIntegers.coe_injective
  obtain ⟨i, -, hi⟩ := pq.eq_pow_of_pow_eq_one ht
  refine ⟨ζ ^ i, by rw [← pow_mul, mul_comm, pow_mul, prim.pow_eq_one, one_pow], RingOfIntegers.ext ?_⟩
  rw [coe_smul]
  have : ((algebraMap (𝓞 k) Zb (ζ ^ i) * γ : Zb) : Qb) = ((ζ : k) : Qb) ^ i * γ := by
    change algebraMap Zb Qb (algebraMap (𝓞 k) Zb (ζ ^ i) * γ) = _
    rw [map_mul, map_pow, map_pow]; rfl
  rw [this, hi, div_mul_cancel₀ _ g0]
def kap {e : ℕ} (e0 : 0 < e) {γ : Zb} (γ0 : γ ≠ 0)
    (h : ∀ g : Gal k, ∃ z : 𝓞 k, z ^ e = 1 ∧ g.1 • γ = algebraMap (𝓞 k) Zb z * γ) : Gal k →* (𝓞 k)ˣ :=
  MonoidHom.mk' (fun g => Units.ofPowEqOne (h g).choose e (h g).choose_spec.1 e0.ne') fun a b => Units.ext (by
    change (h (a * b)).choose = (h a).choose * (h b).choose
    refine am_inj (mul_right_cancel₀ γ0 ?_)
    rw [← (h (a * b)).choose_spec.2, map_mul]
    calc (a * b : Gal k).1 • γ = a.1 • (b.1 • γ) := mul_smul _ _ _
      _ = a.1 • (algebraMap (𝓞 k) Zb (h b).choose * γ) := by rw [← (h b).choose_spec.2]
      _ = algebraMap (𝓞 k) Zb (h b).choose * (algebraMap (𝓞 k) Zb (h a).choose * γ) := by
        rw [smul_mul', smul_am a.2]; exact congrArg _ (h a).choose_spec.2
      _ = _ := by ring)
section
variable {e : ℕ} {e0 : 0 < e} {γ : Zb} {γ0 : γ ≠ 0}
  {h : ∀ g : Gal k, ∃ z : 𝓞 k, z ^ e = 1 ∧ g.1 • γ = algebraMap (𝓞 k) Zb z * γ}
lemma kap_spec (g : Gal k) : g.1 • γ = algebraMap (𝓞 k) Zb (kap e0 γ0 h g : 𝓞 k) * γ := (h g).choose_spec.2
lemma kap_pow (g : Gal k) : (kap e0 γ0 h g : 𝓞 k) ^ e = 1 := (h g).choose_spec.1
lemma kap_one {g : Gal k} (hg : g.1 • γ = γ) : kap e0 γ0 h g = 1 := Units.ext (am_inj (mul_right_cancel₀ γ0 (by
  rw [← kap_spec, hg]; simp)))
lemma kap_eq_one_of_mem_Ine {P : Ideal Zb} (hP : P.IsPrime) (he : (e : Zb) ∉ P) (hγ : γ ∉ P) {g : Gal k} (hi : g.1 ∈ Ine P) :
    kap e0 γ0 h g = 1 := by
  have h1 : (algebraMap (𝓞 k) Zb (kap e0 γ0 h g : 𝓞 k) - 1) * γ ∈ P := by
    have := (show ∀ x : Zb, g.1 • x - x ∈ P from hi) γ
    rw [kap_spec (e0 := e0) (γ0 := γ0) (h := h)] at this
    rwa [sub_mul, one_mul]
  have h2 := (hP.mem_or_mem h1).resolve_right hγ
  have h3 := geom P he (by rw [← map_pow, kap_pow, map_one]) h2
  exact Units.ext (am_inj (by rw [h3, Units.val_one, map_one]))
lemma kap_frob {c : 𝓞 k} (hc : γ ^ e = algebraMap (𝓞 k) Zb c) {P : Ideal Zb} (hP : P.IsPrime) (hγ : γ ∉ P)
    {g : Gal k} (hφ : IsFrob k P g.1) (hq : 0 < Nat.card (𝓞 k ⧸ P.under (𝓞 k)))
    (hd : e ∣ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) - 1) :
    (kap e0 γ0 h g : 𝓞 k) - c ^ ((Nat.card (𝓞 k ⧸ P.under (𝓞 k)) - 1) / e) ∈ P.under (𝓞 k) := by
  obtain ⟨m, hm⟩ := hd
  have hq1 : Nat.card (𝓞 k ⧸ P.under (𝓞 k)) = e * m + 1 := by omega
  have hmm : (Nat.card (𝓞 k ⧸ P.under (𝓞 k)) - 1) / e = m := by
    rw [hm, Nat.mul_div_cancel_left _ e0]
  rw [hmm, Ideal.under_def, Ideal.mem_comap]
  have h1 := hφ.2 γ
  rw [hq1, kap_spec (e0 := e0) (γ0 := γ0) (h := h), pow_succ, pow_mul, hc, ← sub_mul] at h1
  rw [map_sub, map_pow]
  exact (hP.mem_or_mem h1).resolve_right hγ
end
lemma e_dvd {e : ℕ} (e0 : 0 < e) {ζ : 𝓞 k} (prim : IsPrimitiveRoot ζ e) (v : HeightOneSpectrum (𝓞 k))
    (he : (e : 𝓞 k) ∉ v.asIdeal) : e ∣ Nat.card (𝓞 k ⧸ v.asIdeal) - 1 := by
  have := v.isMaximal
  have := v.isPrime
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  have hz : ζ ∉ v.asIdeal := fun hm => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (prim.pow_eq_one ▸ Ideal.pow_mem_of_mem _ hm e e0))
  have h2 := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk v.asIdeal ζ)
    (mt Ideal.Quotient.eq_zero_iff_mem.1 hz)
  rw [← map_pow, ← map_one (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq, ← Nat.card_eq_fintype_card] at h2
  exact prim.dvd_of_pow_eq_one _ (geom v.asIdeal he (by rw [← pow_mul, mul_comm, pow_mul, prim.pow_eq_one, one_pow]) h2)
end MoretBaillyTheory.PowerResidueRayClass
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace MoretBaillyTheory.PowerResidueRayClass
section
variable {k : Type} [Field k] [NumberField k]
lemma tendsto_finiteAdele_of_integral_of_tendsto_apply {I : Type} {F : Filter I} {y : I → FiniteAdeleRing (𝓞 k) k} {x : FiniteAdeleRing (𝓞 k) k}
    (h1 : ∀ i v, Valued.v (y i v) ≤ 1) (h2 : ∀ v, Valued.v (x v) ≤ 1)
    (h3 : ∀ v, Tendsto (fun i => y i v) F (𝓝 (x v))) : Tendsto y F (𝓝 x) := by
  have c := (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum (𝓞 k) => v.adicCompletion k)
    (A := fun v => (v.adicCompletionIntegers k : Set (v.adicCompletion k))) (𝓕 := cofinite)).continuous
  let Y : I → ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletionIntegers k : Set (v.adicCompletion k)) :=
    fun i v => ⟨y i v, h1 i v⟩
  have : Tendsto Y F (𝓝 fun v => ⟨x v, h2 v⟩) :=
    tendsto_pi_nhds.2 fun v => tendsto_subtype_rng.2 (h3 v)
  exact (c.tendsto _).comp this
lemma ideleAtPlace_finite_val (v w : HeightOneSpectrum (𝓞 k)) (b : (FinitePlaceCompletion v)ˣ) :
    (atF v b).2.val w = if h : w = v then (h ▸ (b : FinitePlaceCompletion v)) else 1 := by
  have s := localIdele_spec v b
  split_ifs with h
  · subst h; exact s.2.1
  · exact s.2.2 w h
lemma atF_key (v : HeightOneSpectrum (𝓞 k)) {s : CompletionUnits v → (FinitePlaceCompletion v)ˣ} (hs : Continuous s) (h1 : s 1 = 1)
    (h2 : ∀ b, s b ∈ CompletionUnits v) : Tendsto (fun b => (atF v (s b)).2.val) (𝓝 1) (𝓝 1) := by
  refine tendsto_finiteAdele_of_integral_of_tendsto_apply (fun b w => ?_) (fun w => ?_) fun w => ?_
  · rw [ideleAtPlace_finite_val]; split_ifs with h
    · subst h; exact (mem_completionUnits_iff_valued.1 (h2 b)).le
    · simp
  · change Valued.v (1 : w.adicCompletion k) ≤ 1
    simp
  · by_cases h : w = v
    · subst h
      have hc : Tendsto (fun b => ((s b : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)) (𝓝 1) (𝓝 ((s 1 : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)) :=
        (Units.continuous_val.comp hs).tendsto 1
      rw [h1] at hc
      refine hc.congr fun b => ?_
      rw [ideleAtPlace_finite_val]; simp
    · refine tendsto_const_nhds.congr fun b => ?_
      rw [ideleAtPlace_finite_val, dif_neg h]; rfl
lemma tendsto_ideleAtPlace_nhds_one (v : HeightOneSpectrum (𝓞 k)) : Tendsto (fun b : CompletionUnits v => atF v (b : (FinitePlaceCompletion v)ˣ)) (𝓝 1) (𝓝 1) := by
  refine (Prod.tendsto_iff _ _).2 ⟨by simp only [localIdele_fst₃]; exact tendsto_const_nhds, ?_⟩
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  have k1 := atF_key v (s := fun b => (b : (FinitePlaceCompletion v)ˣ)) continuous_subtype_val rfl fun b => b.2
  have k2 := atF_key v (s := fun b => (b : (FinitePlaceCompletion v)ˣ)⁻¹) continuous_subtype_val.inv (by simp) fun b => inv_mem b.2
  refine Tendsto.prodMk_nhds k1 ((MulOpposite.continuous_op.tendsto _).comp ?_)
  simpa using k2
lemma small_ker {A : Type} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A] {μ : IdeleGroup₄ k →* A}
    (h : Continuous μ) (v : HeightOneSpectrum (𝓞 k)) : ∃ n : ℤ, ∀ b ∈ PrincipalUnits₅ v n, μ (atF v b) = 1 := by
  have t : Tendsto (fun b : CompletionUnits v => μ (atF v (b : (FinitePlaceCompletion v)ˣ))) (𝓝 1) (𝓝 1) := by
    have := (h.tendsto 1).comp (tendsto_ideleAtPlace_nhds_one v)
    rwa [map_one] at this
  rw [nhds_discrete A, tendsto_pure] at t
  obtain ⟨u, hu, hs⟩ := (mem_nhds_subtype _ _ _).1 t
  obtain ⟨n, hn⟩ := exists_principalUnits_subset hu
  exact ⟨n, fun b hb => hs (a := ⟨b, mem_completionUnits_iff_valued.2 hb.1⟩) (hn hb)⟩
end
end MoretBaillyTheory.PowerResidueRayClass
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace MoretBaillyTheory.PowerResidueRayClass
variable {k : Fld} [NumberField k]
theorem hk (hR : ∀ v : InfinitePlace k, v.IsComplex) {A : Type} [CommGroup A] (c : Gal k →* A) (N : Fld)
    [FiniteDimensional ℚ N] (hN : ∀ g : Gal k, g.1 ∈ Gal N → c g = 1) (T : Finset (HeightOneSpectrum (𝓞 k)))
    (f : HeightOneSpectrum (𝓞 k) → A)
    (hf : ∀ v ∉ T, ∃ (P : Ideal Zb) (_ : P.IsMaximal) (_ : P.under (𝓞 k) = v.asIdeal) (g : Gal k),
      IsFrob k P g.1 ∧ c g = f v ∧ ∀ i : Gal k, i.1 ∈ Ine P → c i = 1) :
    ∃ n : ℤ, ∀ u : kˣ, (∀ v ∈ T, evI v (principalIdele₄ k u) ∈ PrincipalUnits₅ v n) → ∀ S : Finset (HeightOneSpectrum (𝓞 k)),
      Disjoint S T → (∀ v, v ∉ S → v ∉ T → od (evI v (principalIdele₄ k u)) = 0) →
      ∏ v ∈ S, f v ^ od (evI v (principalIdele₄ k u)) = 1 := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have co : IsOpen (c.ker : Set (Gal k)) := Subgroup.isOpen_mono (H₁ := (Gal N).subgroupOf (Gal k))
    (fun g hg => hN g hg) ((isOpen_Gal N).preimage continuous_subtype_val)
  have cc : Continuous c := continuous_of_continuousAt_one c (by
    rw [ContinuousAt, nhds_discrete A, Filter.tendsto_pure]
    exact Filter.eventually_of_mem (co.mem_nhds (one_mem _)) fun g hg => by simpa using hg)
  obtain ⟨c1, c2, -, c4⟩ := (hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity weil).spec k A c cc
  have loc : ∀ v ∉ T, ∀ b, hecke k c (atF v b) = f v ^ (-od b) := by
    intro v hv b
    obtain ⟨P, hP, ho, g, hg, e1, hi⟩ := hf v hv
    let x : WeilDeligneTheory.Pt := ⟨k, inferInstance, v, P, hP, ho⟩
    obtain ⟨w, rfl⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x b
    have hd := ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x w
    have hσ := frob_dec hg w.2
    have e2 : (⟨w, (weilGroup_le_loc w.2).2⟩ : Gal k) = g ^ (deg k P w) * ⟨_, hσ.2⟩ := Subtype.ext (by simp)
    have e3 := congrArg c e2
    rw [map_mul, map_zpow, hi ⟨_, hσ.2⟩ hσ.1, mul_one] at e3
    rw [c4 v P hP ho w ⟨w, (weilGroup_le_loc w.2).2⟩ _ rfl (localIdele_spec _ _), e3, e1, hd, neg_neg]
  choose n hn using fun v => small_ker c1 v
  obtain ⟨n₀, h₀⟩ := (T.image n).bddBelow
  refine ⟨n₀, fun u hu S hd hS => ?_⟩
  have h1 : hecke k c ((principalIdele₄ k u).1, 1) = 1 := by
    obtain ⟨-, h2⟩ := hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k cc
    have e : (principalIdele₄ k u).1.1 = 1 := funext fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (hR w.1))
    have e' : (principalIdele₄ k u).1 = (1, (principalIdele₄ k u).1.2) := Prod.ext e rfl
    rw [e']; exact h2 _
  have pf := prod_formula c1 (S ∪ T) (a := principalIdele₄ k u) h1 fun v hv => by
    rw [Finset.mem_union, not_or] at hv
    rw [loc v hv.2, hS v hv.1 hv.2]; simp
  rw [c2 u, Finset.prod_union hd, Finset.prod_eq_one (s := T) (fun v hv => hn v _
    (⟨(hu v hv).1, (hu v hv).2.trans (WithZero.exp_le_exp.2 (h₀ (Finset.mem_image_of_mem n hv)))⟩)), mul_one,
    Finset.prod_congr rfl (fun v hv => loc v (Finset.disjoint_left.1 hd hv) _)] at pf
  simp only [zpow_neg, Finset.prod_inv_distrib] at pf
  exact inv_eq_one.1 pf.symm
end MoretBaillyTheory.PowerResidueRayClass
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace MoretBaillyTheory.PowerResidueRayClass
section
variable {k : Type} [Field k] [NumberField k]
def pl (y : 𝓞 k) (y0 : y ≠ 0) : Finset (HeightOneSpectrum (𝓞 k)) :=
  (Ideal.finite_factors (I := Ideal.span {y}) (by simpa using y0)).toFinset
lemma mem_placesDividing_iff_mem_asIdeal {y : 𝓞 k} {y0 : y ≠ 0} {v} : v ∈ pl y y0 ↔ y ∈ v.asIdeal := by
  rw [pl, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
lemma val_x (v : HeightOneSpectrum (𝓞 k)) {x : 𝓞 k} {u : kˣ} (hu : (u : k) = x) :
    Valued.v ((evI v (principalIdele₄ k u) : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) = v.intValuation x := by
  have h1 : Valued.v (algebraMap k (FinitePlaceCompletion v) (u : k)) = v.intValuation x := by
    rw [val_alg, hu]; exact v.valuation_of_algebraMap x
  rw [ideleComponent_principalIdele₂]; exact h1
lemma ord_principalIdele_eq_ord_integer (v : HeightOneSpectrum (𝓞 k)) {x : 𝓞 k} (x0 : x ≠ 0) {u : kˣ} (hu : (u : k) = x) :
    od (evI v (principalIdele₄ k u)) = (DiagonalCurves.placeOrder₃ v x : ℤ) := by
  refine completion_ord_eq_iff.2 ?_
  have s0 : Ideal.span {x} ≠ 0 := by simpa using x0
  have h1 : (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x})).factors =
      multiplicity v.asIdeal (Ideal.span {x}) := by
    rw [Ideal.count_associates_factors_eq s0 v.isPrime v.ne_bot]
    refine (multiplicity_eq_of_emultiplicity_eq_some ?_).symm
    rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible s0, normalize_eq]
  rw [val_x v hu, v.intValuation_if_neg x0, DiagonalCurves.placeOrder₃, h1]
lemma principalIdele_mem_principalUnits_of_sub_one_mem (v : HeightOneSpectrum (𝓞 k)) {x : 𝓞 k} {u : kˣ} (hu : (u : k) = x) (hx : x ∉ v.asIdeal) {s : ℕ}
    (hs : x - 1 ∈ v.asIdeal ^ s) {n : ℤ} (hn : n ≥ -(s : ℤ)) : evI v (principalIdele₄ k u) ∈ PrincipalUnits₅ v n := by
  refine ⟨(val_x v hu).trans (v.intValuation_eq_one_iff.2 hx), ?_⟩
  have e : ((evI v (principalIdele₄ k u) : (FinitePlaceCompletion v)ˣ) : FinitePlaceCompletion v) - 1 = algebraMap k (FinitePlaceCompletion v) ((x - 1 : 𝓞 k) : k) := by
    rw [ideleComponent_principalIdele₂]
    simp [hu]
  rw [e, val_alg, v.valuation_of_algebraMap]
  exact ((v.intValuation_le_pow_iff_mem _ _).2 hs).trans (WithZero.exp_le_exp.2 hn)
end
variable {k : Fld} [NumberField k]
lemma frob_z {e : ℕ} (e0 : 0 < e) {ζ : 𝓞 k} (prim : IsPrimitiveRoot ζ e) {c : 𝓞 k} {γ : Zb}
    (hc : γ ^ e = algebraMap (𝓞 k) Zb c) (γ0 : γ ≠ 0)
    (h : ∀ g : Gal k, ∃ z : 𝓞 k, z ^ e = 1 ∧ g.1 • γ = algebraMap (𝓞 k) Zb z * γ)
    (T : Finset (HeightOneSpectrum (𝓞 k))) (hT : ∀ v, v ∉ T → (e : 𝓞 k) ∉ v.asIdeal ∧ c ∉ v.asIdeal)
    (v : HeightOneSpectrum (𝓞 k)) : ∃ z : (𝓞 k)ˣ, (v ∉ T → ∃ (P : Ideal Zb) (_ : P.IsMaximal)
      (_ : P.under (𝓞 k) = v.asIdeal) (g : Gal k), IsFrob k P g.1 ∧ kap e0 γ0 h g = z ∧
        ∀ i : Gal k, i.1 ∈ Ine P → kap e0 γ0 h i = 1) ∧ (z : 𝓞 k) ^ e = 1 ∧
      (v ∉ T → (z : 𝓞 k) - c ^ ((Nat.card (𝓞 k ⧸ v.asIdeal) - 1) / e) ∈ v.asIdeal) := by
  by_cases hv : v ∈ T
  · exact ⟨1, fun h' => absurd hv h', by simp, fun h' => absurd hv h'⟩
  obtain ⟨he, hcv⟩ := hT v hv
  obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k v
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have heP : (e : Zb) ∉ P := fun m => he (by
    rw [← ho, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact m)
  have hγP : γ ∉ P := fun m => hcv (by
    rw [← ho, Ideal.under_def, Ideal.mem_comap, ← hc]; exact Ideal.pow_mem_of_mem _ m e e0)
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have hq : 0 < Nat.card (𝓞 k ⧸ P.under (𝓞 k)) := by rw [ho]; exact Nat.card_pos
  have hd : e ∣ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) - 1 := by rw [ho]; exact e_dvd e0 prim v he
  refine ⟨kap e0 γ0 h ⟨φ, hφ.1⟩, fun _ => ⟨P, hP, ho, ⟨φ, hφ.1⟩, hφ, rfl, fun i hi =>
    kap_eq_one_of_mem_Ine hP.isPrime heP hγP hi⟩, kap_pow _, fun _ => ?_⟩
  have := kap_frob (e0 := e0) (γ0 := γ0) (h := h) hc hP.isPrime hγP (g := ⟨φ, hφ.1⟩) hφ hq hd
  generalize ((kap e0 γ0 h ⟨φ, hφ.1⟩ : (𝓞 k)ˣ) : 𝓞 k) = z at this ⊢
  rwa [ho] at this
theorem core (hR : ∀ v : InfinitePlace k, v.IsComplex) {e : ℕ} (e0 : 0 < e) {ζ : 𝓞 k}
    (prim : IsPrimitiveRoot ζ e) {c : 𝓞 k} (c0 : c ≠ 0) :
    ∃ (ξ : HeightOneSpectrum (𝓞 k) → 𝓞 k) (s : ℕ), 0 < s ∧ (∀ v, ξ v ^ e = 1) ∧
      (∀ v, (e : 𝓞 k) ∉ v.asIdeal → c ∉ v.asIdeal →
        ξ v - c ^ ((Nat.card (𝓞 k ⧸ v.asIdeal) - 1) / e) ∈ v.asIdeal) ∧
      ∀ x : 𝓞 k, x ≠ 0 → ((e : 𝓞 k) * c) ^ s ∣ x - 1 → ∏ᶠ v, ξ v ^ DiagonalCurves.placeOrder₃ v x = 1 := by
  obtain ⟨γ, hγ⟩ := ex_root e0 c
  have γ0 : γ ≠ 0 := fun h => c0 (am_inj (by rw [map_zero, ← hγ, h, zero_pow e0.ne']))
  have h : ∀ g : Gal k, ∃ z : 𝓞 k, z ^ e = 1 ∧ g.1 • γ = algebraMap (𝓞 k) Zb z * γ :=
    fun g => ex_z e0 prim c0 hγ g.2
  have ec0 : (e : 𝓞 k) * c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 e0.ne') c0
  let T := pl _ ec0
  have hT : ∀ v, v ∉ T → (e : 𝓞 k) ∉ v.asIdeal ∧ c ∉ v.asIdeal := fun v hv => by
    have : (e : 𝓞 k) * c ∉ v.asIdeal := fun m => hv (mem_placesDividing_iff_mem_asIdeal.2 m)
    exact ⟨fun m => this (Ideal.mul_mem_right _ _ m), fun m => this (Ideal.mul_mem_left _ _ m)⟩
  choose f f1 f2 f3 using frob_z e0 prim hγ γ0 h T hT
  let N : Fld := IntermediateField.adjoin ℚ {(γ : Qb)}
  have : FiniteDimensional ℚ N := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have hN : ∀ g : Gal k, g.1 ∈ Gal N → kap e0 γ0 h g = 1 := fun g hg => kap_one (RingOfIntegers.ext (by
    rw [coe_smul]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))))
  obtain ⟨n, hn⟩ := hk hR (kap e0 γ0 h) N hN T f f1
  refine ⟨fun v => f v, (-n).toNat + 1, by omega, f2, fun v he hc => f3 v fun m => ?_, fun x x0 hx => ?_⟩
  · rcases (Ideal.IsPrime.mem_or_mem v.isPrime (mem_placesDividing_iff_mem_asIdeal.1 m)) with m | m
    exacts [he m, hc m]
  set s := (-n).toNat + 1 with hs
  have hxs : ∀ v ∈ T, x - 1 ∈ v.asIdeal ^ s := fun v hv => by
    have h1 : (e : 𝓞 k) * c ∈ v.asIdeal := mem_placesDividing_iff_mem_asIdeal.1 hv
    exact Ideal.mem_of_dvd _ hx (Ideal.pow_mem_pow h1 s)
  have hxT : ∀ v ∈ T, x ∉ v.asIdeal := fun v hv m => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
    have h1 := Ideal.pow_le_self (by omega) (hxs v hv)
    simpa using sub_mem m h1))
  have x1 : (x : k) ≠ 0 := by simpa using x0
  let u : kˣ := Units.mk0 (x : k) x1
  have hu : (u : k) = x := rfl
  let S := pl x x0
  have hd : Disjoint S T := Finset.disjoint_left.2 fun v h1 h2 => hxT v h2 (mem_placesDividing_iff_mem_asIdeal.1 h1)
  have ho : ∀ v, x ∉ v.asIdeal → DiagonalCurves.placeOrder₃ v x = 0 := fun v hv => by
    have := ord_principalIdele_eq_ord_integer v x0 hu
    rw [mem_completionUnits_iff_ord.1 (mem_completionUnits_iff_valued.2 ((val_x v hu).trans (v.intValuation_eq_one_iff.2 hv)))] at this
    exact_mod_cast this.symm
  have pf := hn u (fun v hv => principalIdele_mem_principalUnits_of_sub_one_mem v hu (hxT v hv) (hxs v hv) (by omega)) S hd fun v h1 _ => by
    rw [ord_principalIdele_eq_ord_integer v x0 hu, ho v fun m => h1 (mem_placesDividing_iff_mem_asIdeal.2 m)]; rfl
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ (fun v hv => by
    by_contra h2
    have h3 : x ∉ v.asIdeal := fun m => h2 (by simpa [S] using mem_placesDividing_iff_mem_asIdeal.2 m)
    exact hv (by simp [ho v h3]))]
  have := congrArg Units.val pf
  simp only [ord_principalIdele_eq_ord_integer _ x0 hu, zpow_natCast, Units.coe_prod, Units.val_pow_eq_pow_val, Units.val_one] at this
  exact this
end MoretBaillyTheory.PowerResidueRayClass
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace MoretBaillyTheory.PowerResidueRayClass
section
variable {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k] (τ : 𝓞 K ≃+* 𝓞 k)
def plF (τ : 𝓞 K ≃+* 𝓞 k) (w : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 k) where
  asIdeal := w.asIdeal.comap (τ.symm : 𝓞 k →+* 𝓞 K)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := fun h => w.ne_bot ((Submodule.eq_bot_iff _).2 fun y hy => by
    have h1 : τ y ∈ w.asIdeal.comap (τ.symm : 𝓞 k →+* 𝓞 K) := by
      rw [Ideal.mem_comap]; simpa using hy
    rw [h, Ideal.mem_bot] at h1
    simpa using h1)
lemma map_mem_placeMap_asIdeal_iff (w : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) : τ x ∈ (plF τ w).asIdeal ↔ x ∈ w.asIdeal := by
  change τ x ∈ w.asIdeal.comap (τ.symm : 𝓞 k →+* 𝓞 K) ↔ _
  rw [Ideal.mem_comap]; simp
def plE : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 k) where
  toFun := plF τ
  invFun := plF τ.symm
  left_inv w := HeightOneSpectrum.ext (Ideal.ext fun x => by
    have := map_mem_placeMap_asIdeal_iff τ.symm (plF τ w) (τ x)
    rw [RingEquiv.symm_apply_apply] at this
    rw [this, map_mem_placeMap_asIdeal_iff])
  right_inv w := HeightOneSpectrum.ext (Ideal.ext fun x => by
    have := map_mem_placeMap_asIdeal_iff τ (plF τ.symm w) (τ.symm x)
    rw [RingEquiv.apply_symm_apply] at this
    rw [this, map_mem_placeMap_asIdeal_iff])
lemma placeMap_asIdeal_eq_map (w : HeightOneSpectrum (𝓞 K)) : (plF τ w).asIdeal = w.asIdeal.map (τ : 𝓞 K →+* 𝓞 k) :=
  (Ideal.map_comap_of_equiv (I := w.asIdeal) (f := τ)).symm
lemma card_quotient_placeMap_eq_absNorm (w : HeightOneSpectrum (𝓞 K)) : Nat.card (𝓞 k ⧸ (plF τ w).asIdeal) = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv w.asIdeal _ τ (placeMap_asIdeal_eq_map τ w)).toEquiv.symm
lemma ord_placeMap_map (w : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) : DiagonalCurves.placeOrder₃ (plF τ w) (τ x) = DiagonalCurves.placeOrder₃ w x := by
  refine multiplicity_eq_of_emultiplicity_eq (emultiplicity_eq_emultiplicity_iff.2 fun n => ?_)
  rw [Ideal.dvd_span_singleton, Ideal.dvd_span_singleton, placeMap_asIdeal_eq_map, ← Ideal.map_pow]
  rw [Ideal.map_comap_of_equiv, Ideal.mem_comap]
  simp
end
theorem projectionDatum : DiagonalCurves.T.PowerResidueIsRayClassChar := by
  intro K _ _ _ ι e D c e0 c0
  let f : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let k : Fld := f.fieldRange
  let e₁ : K ≃ₐ[ℚ] k := AlgEquiv.ofInjectiveField f
  have : NumberField k := { to_finiteDimensional := e₁.toLinearEquiv.finiteDimensional }
  let τ : 𝓞 K ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv (e₁ : K ≃+* k)
  have hR : ∀ v : InfinitePlace k, v.IsComplex := fun v =>
    InfinitePlace.IsComplex.of_comap ((e₁ : K ≃+* k) : K →+* k) (IsTotallyComplex.isComplex _)
  have prim : IsPrimitiveRoot (τ D.ζ) e := D.prim.map_of_injective τ.injective
  have τc : τ c ≠ 0 := by simpa using c0
  obtain ⟨ξ, s, s0, h1, h2, h3⟩ := core hR e0 prim τc
  refine ⟨s, fun x x0 hx => ?_⟩
  have hx' : ((e : 𝓞 k) * τ c) ^ s ∣ τ x - 1 := by
    simpa [map_pow, map_mul, map_natCast, map_sub, map_one] using map_dvd τ hx
  have h4 := h3 (τ x) (by simpa using x0) hx'
  let J : 𝓞 k →* ℂ := ((ι.comp (algebraMap (𝓞 K) K)).comp (τ.symm : 𝓞 k →+* 𝓞 K)).toMonoidHom
  have hJ : Function.Injective J := ι.injective.comp (RingOfIntegers.coe_injective.comp τ.symm.injective)
  have h5 := congrArg J h4
  rw [MonoidHom.map_finprod_of_injective J hJ, map_one, ← finprod_comp_equiv (plE τ)] at h5
  rw [← h5]
  refine finprod_congr fun w => ?_
  change _ = J (ξ (plF τ w) ^ DiagonalCurves.placeOrder₃ (plF τ w) (τ x))
  rw [ord_placeMap_map, map_pow]
  by_cases hw : DiagonalCurves.placeOrder₃ w x = 0
  · simp [hw]
  have hxw : x ∈ w.asIdeal := by
    by_contra hn
    exact hw (multiplicity_eq_zero_of_not_dvd fun h => hn (Ideal.dvd_span_singleton.1 h))
  have hec : (e : 𝓞 K) * c ∉ w.asIdeal := fun m => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
    have h6 : x - 1 ∈ w.asIdeal := Ideal.mem_of_dvd _ hx (Ideal.pow_mem_of_mem _ m s s0)
    simpa using sub_mem hxw h6))
  have he : (e : 𝓞 K) ∉ w.asIdeal := fun m => hec (Ideal.mul_mem_right _ _ m)
  have hc : c ∉ w.asIdeal := fun m => hec (Ideal.mul_mem_left _ _ m)
  have h7 := h2 (plF τ w) (fun m => he ((map_mem_placeMap_asIdeal_iff τ w _).1 (by simpa using m)))
    (fun m => hc ((map_mem_placeMap_asIdeal_iff τ w _).1 m))
  rw [card_quotient_placeMap_eq_absNorm] at h7
  have h8 : τ.symm (ξ (plF τ w)) - c ^ ((Ideal.absNorm w.asIdeal - 1) / e) ∈ w.asIdeal := by
    rw [← map_mem_placeMap_asIdeal_iff τ]
    simpa using h7
  have h9 : τ.symm (ξ (plF τ w)) ^ e = 1 := by rw [← map_pow, h1, map_one]
  rw [D.res w c _ he hc h9 h8]
  rfl
end MoretBaillyTheory.PowerResidueRayClass
end
end
