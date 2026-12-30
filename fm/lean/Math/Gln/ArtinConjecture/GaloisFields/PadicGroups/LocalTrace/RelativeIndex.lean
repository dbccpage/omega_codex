import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.ClearingEntries
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.loctrin
variable {x : LocalCorrespondence.LF} {n : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ)

def bl (a : ℤ) : AddSubgroup x.K where
  carrier := {y | Valued.v y ≤ ee a}
  zero_mem' := by simp
  add_mem' := fun {b c} (hb : Valued.v b ≤ ee a) (hc : Valued.v c ≤ ee a) => (Valuation.map_add_le _ hb hc : Valued.v (b + c) ≤ ee a)
  neg_mem' := fun {y} hy => by simpa [Valuation.map_neg] using hy

theorem mem_valuationBall_iff {a : ℤ} {y : x.K} : y ∈ bl a ↔ Valued.v y ≤ ee a := Iff.rfl

theorem bl_antitone {a b : ℤ} (h : a ≤ b) : (bl b : AddSubgroup x.K) ≤ bl a := fun _ hy => le_trans hy (valuationPower_le_iff.2 h)

include hu in
theorem relIndex_bl_add_one (a : ℤ) : (bl (a + 1) : AddSubgroup x.K).relIndex (bl a) = x.q := by
  let O := x.v.adicCompletionIntegers x.F
  let R := IsLocalRing.ResidueField O
  have hb : ∀ y : (bl a : AddSubgroup x.K), Valued.v ((y : x.K) * ((ϖ ^ (-a) : x.Kˣ) : x.K)) ≤ 1 := fun y => by
    rw [map_mul, valuation_uniformizer_zpow₃ hu]
    refine (mul_le_mul' y.2 le_rfl).trans ?_
    rw [valuationPower_mul, add_neg_cancel, valuationPower_zero]
  let φ : (bl a : AddSubgroup x.K) →+ R :=
    { toFun := fun y => IsLocalRing.residue O ⟨(y : x.K) * ((ϖ ^ (-a) : x.Kˣ) : x.K), hb y⟩
      map_zero' := by
        rw [← map_zero (IsLocalRing.residue O)]; exact congrArg _ (Subtype.ext (zero_mul _))
      map_add' := fun y z => by
        rw [← map_add]; exact congrArg _ (Subtype.ext (add_mul _ _ _)) }
  have hs : Function.Surjective φ := fun r => by
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective r
    refine ⟨⟨(s : x.K) * ((ϖ ^ a : x.Kˣ) : x.K), ?_⟩, ?_⟩
    · rw [mem_valuationBall_iff, map_mul, valuation_uniformizer_zpow₃ hu]
      exact mul_le_of_le_one_left' s.2
    · refine congrArg (IsLocalRing.residue O) (Subtype.ext ?_)
      show (s : x.K) * ((ϖ ^ a : x.Kˣ) : x.K) * ((ϖ ^ (-a) : x.Kˣ) : x.K) = s
      rw [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
  have hk : (bl (a + 1) : AddSubgroup x.K).addSubgroupOf (bl a) = φ.ker := by
    ext y
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, mem_valuationBall_iff]
    show _ ↔ IsLocalRing.residue O _ = 0
    rw [AutomorphyLiftingStatement.nonunit_iff, map_mul, valuation_uniformizer_zpow₃ hu]
    constructor
    · intro h
      refine lt_of_le_of_lt (mul_le_mul' h le_rfl) ?_
      rw [valuationPower_mul]; exact ee_lt_one_of_pos (by omega)
    · intro h
      have h1 := ArtinGaloisProofs.f42.v_le_unif (x := x) hu (z := (y : x.K) * ((ϖ ^ (-a) : x.Kˣ) : x.K))
        (by rw [map_mul, valuation_uniformizer_zpow₃ hu]; exact h)
      rw [map_mul, valuation_uniformizer_zpow₃ hu, show Valued.v (ϖ : x.K) = ee 1 from hu] at h1
      have h2 := mul_le_mul' h1 (le_refl (ee a))
      rwa [mul_assoc, valuationPower_mul, neg_add_cancel, valuationPower_zero, mul_one, valuationPower_mul, add_comm 1 a] at h2
  rw [AddSubgroup.relIndex, hk, AddSubgroup.index, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hs).toEquiv]
  exact AutomorphyLiftingStatement.card_res x.v

include hu in
theorem relIndex_bl_add_natCast (a : ℤ) (k : ℕ) : (bl (a + k) : AddSubgroup x.K).relIndex (bl a) = x.q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← AddSubgroup.relIndex_mul_relIndex (bl (a + (k + 1 : ℕ))) (bl (a + k)) (bl a)
      (bl_antitone (by push_cast; omega)) (bl_antitone (by omega)), ih, pow_succ']
    rw [show a + ((k + 1 : ℕ) : ℤ) = a + k + 1 by push_cast; ring, relIndex_bl_add_one hu]

include hu in
theorem Hs_relIndex {Q : Fin n → Fin n → Prop} (hQ : IsTransitiveUpperPositions Q) {M T : ℕ} {e : Fin n → ℤ}
    (h0 : ∀ a b, Q a b → 0 ≤ (M : ℤ) + e a - e b) (hT : ∀ a b, Q a b → (M : ℤ) + e a - e b ≤ T) :
    (ShiftedLevelSubgroup (x := x) Q hQ T 0).relIndex (ShiftedLevelSubgroup Q hQ M e) =
      ∏ p : {p : Fin n × Fin n // Q p.1 p.2}, x.q ^ ((T : ℤ) - ((M : ℤ) + e p.1.1 - e p.1.2)).toNat := by
  let f : Fin n → Fin n → ℤ := fun a b => (M : ℤ) + e a - e b
  let P := {p : Fin n × Fin n // Q p.1 p.2}
  let H : Subgroup (GL (Fin n) x.K) := ShiftedLevelSubgroup Q hQ M e
  let HL : Subgroup (GL (Fin n) x.K) := ShiftedLevelSubgroup Q hQ T 0
  have hint : ∀ g ∈ H, EntriesValuationLe₄ 0 g.val := fun g (hg : HasShiftedLevelShape Q M e g.val) a b => by
    by_cases hab : a = b
    · subst hab; rw [hg.1, map_one, valuationPower_zero]
    by_cases hq : Q a b
    · exact (hg.2.2 a b hq).trans (valuationPower_le_iff.2 (h0 a b hq))
    · rw [hg.2.1 a b hab hq]; simp
  let C : P → Type := fun p => (bl (x := x) (f p.1.1 p.1.2)) ⧸ (bl (x := x) T).addSubgroupOf (bl (f p.1.1 p.1.2))
  let φ : H → ((p : P) → C p) := fun g p => QuotientAddGroup.mk ⟨g.1.val p.1.1 p.1.2, g.2.2.2 p.1.1 p.1.2 p.2⟩
  have key : ∀ g g' : H, φ g = φ g' ↔ g⁻¹ * g' ∈ HL.subgroupOf H := by
    intro g g'
    have e1 : φ g = φ g' ↔ ∀ a b, Q a b → Valued.v (g'.1.val a b - g.1.val a b) ≤ ee T := by
      constructor
      · intro h a b hq
        have := (QuotientAddGroup.eq.1 (congrFun h ⟨(a, b), hq⟩))
        rw [AddSubgroup.mem_addSubgroupOf, mem_valuationBall_iff] at this
        simpa [neg_add_eq_sub] using this
      · intro h
        funext p
        refine QuotientAddGroup.eq.2 ?_
        rw [AddSubgroup.mem_addSubgroupOf, mem_valuationBall_iff]
        simpa [neg_add_eq_sub] using h p.1.1 p.1.2 p.2
    have e2 : EntriesValuationLe₄ (T : ℤ) (g'.1.val - g.1.val) ↔ ∀ a b, Q a b → Valued.v (g'.1.val a b - g.1.val a b) ≤ ee T := by
      refine ⟨fun h a b _ => h a b, fun h a b => ?_⟩
      rw [Matrix.sub_apply]
      by_cases hab : a = b
      · subst hab; rw [(show HasShiftedLevelShape Q M e g.1.val from g.2).1, (show HasShiftedLevelShape Q M e g'.1.val from g'.2).1, sub_self]; simp
      by_cases hq : Q a b
      · exact h a b hq
      · rw [(show HasShiftedLevelShape Q M e g.1.val from g.2).2.1 a b hab hq, (show HasShiftedLevelShape Q M e g'.1.val from g'.2).2.1 a b hab hq]
        simp
    rw [e1, ← e2, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      have hsh : HasShiftedLevelShape Q M e (g⁻¹ * g' : H).1.val := (g⁻¹ * g').2
      refine ⟨hsh.1, hsh.2.1, fun a b hq => ?_⟩
      have e3 : (g⁻¹ * g' : H).1.val - 1 = ((g⁻¹ : H).1).val * (g'.1.val - g.1.val) := by
        rw [mul_sub, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, Units.inv_mul]
      have h2 := (hint _ (g⁻¹).2).int_mul h a b
      rw [← e3, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt (hQ.lt _ _ hq)), sub_zero] at h2
      simpa using h2
    · intro h
      have e3 : g'.1.val - g.1.val = g.1.val * ((g⁻¹ * g' : H).1.val - 1) := by
        rw [mul_sub, mul_one, Subgroup.coe_mul, Units.val_mul, Subgroup.coe_inv, Units.mul_inv_cancel_left]
      rw [e3]; exact (hint _ g.2).int_mul (le_sub_one_of_hasShiftedLevelShape h)
  let ψ : H ⧸ HL.subgroupOf H → ((p : P) → C p) := Quotient.lift φ fun g g' h => (key g g').2 (QuotientGroup.leftRel_apply.1 h)
  have hb : Function.Bijective ψ := by
    refine ⟨?_, fun c => ?_⟩
    · rintro ⟨g⟩ ⟨g'⟩ h
      exact QuotientGroup.eq.2 ((key g g').1 h)
    · choose s hs using fun p => QuotientAddGroup.mk_surjective (c p)
      obtain ⟨a, a1, a2, a3⟩ := exists_Q hQ (fun i j => if h : Q i j then ((s ⟨(i, j), h⟩).1 : x.K) else 0)
      have ha : a ∈ H := ⟨a1, a2, fun i j h => by rw [a3 i j h, dif_pos h]; exact (s ⟨(i, j), h⟩).2⟩
      refine ⟨QuotientGroup.mk ⟨a, ha⟩, funext fun p => ?_⟩
      rw [← hs p]
      show QuotientAddGroup.mk _ = _
      congr 1
      exact Subtype.ext ((a3 _ _ p.2).trans (dif_pos p.2))
  show HL.relIndex H = _
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_congr (Equiv.ofBijective ψ hb), Nat.card_pi]
  refine Finset.prod_congr rfl fun p _ => ?_
  have := relIndex_bl_add_natCast (x := x) hu (f p.1.1 p.1.2) ((T : ℤ) - f p.1.1 p.1.2).toNat
  rw [Int.toNat_of_nonneg (by have := hT _ _ p.2; simp only [f]; omega), add_sub_cancel] at this
  exact this

end ArtinGaloisProofs.loctrin
