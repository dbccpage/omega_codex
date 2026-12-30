import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts

noncomputable section

namespace PadicSections
namespace G

def IsKummerPowerMatchRatio (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (c c0 : HE.Cl (RatFunc (ZMod p)))
    (j' : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (N : ℕ) (f : HE.Cl K') : Prop :=
  HE.ConstIso p j' ∧ 1 ≤ N ∧
    f ≠ 0 ∧ f ∈ IntermediateField.adjoin K' (HE.kSet (K := K') p) ∧
    ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ w : HE.Cl (RatFunc (ZMod p)), w ^ n = (HE.ratFuncVariableInClosure - c) / (HE.ratFuncVariableInClosure - c0) →
      ∀ w' : HE.Cl K', w' ^ n = f → ∀ g ∈ HE.barPart (K := K') p ⊤,
        j' (th g w / w) ^ N = g w' / w'

def HasHitOverPoint (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (l : ℕ) (c : HE.Cl (RatFunc (ZMod p))) : Prop :=
  ∃ s W, IsInertialPair p th l s W ∧ W.valuation (HE.ratFuncVariableInClosure - c) < 1

def HasHitOverInfinity (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (l : ℕ) : Prop :=
  ∃ s W, IsInertialPair p th l s W ∧ 1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p))

def HasPowerRelation (p : ℕ) [Fact p.Prime] {K' : Type} [Field K'] (j1 j2 : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') :
    Prop :=
  ∃ m1 m2 : ℤ, m1 ≠ 0 ∧ m2 ≠ 0 ∧
    ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, x ≠ 0 → j1 x ^ m1 = j2 x ^ m2

def HitAtInfinityOrBothPoints : Prop :=
  RatFuncUnpairedPointSubsingleton → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ c0 ∈ HE.kSet (K := RatFunc (ZMod p)) p, c ≠ c0 →
      HasHitOverInfinity p th l ∨ (HasHitOverPoint p th l c ∧ HasHitOverPoint p th l c0)

def PowerRelationAtFiniteHit : Prop :=
  InertiaImageInertialAtConjugate → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ c0 ∈ HE.kSet (K := RatFunc (ZMod p)) p, c ≠ c0 →
      ∀ j b, IsKummerMatchAt p th j b c → ∀ j' N f, IsKummerPowerMatchRatio p th c c0 j' N f →
        HasHitOverPoint p th l c → HasPowerRelation p j j'

def PowerRelationAtInfiniteHit : Prop :=
  InertiaImageInertialAtConjugate → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ c0 ∈ HE.kSet (K := RatFunc (ZMod p)) p, c ≠ c0 →
      ∀ j b j0 b0, IsKummerMatchAt p th j b c → IsKummerMatchAt p th j0 b0 c0 →
        HasHitOverInfinity p th l → HasPowerRelation p j j0

def FrobeniusRelatedOfPowerRelation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K' : Type) [Field K'] [CharP (HE.Cl K') p]
    (j1 j2 : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    Set.BijOn j1 (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K') p) →
    (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ x' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      j1 (x + x') = j1 x + j1 x' ∧ j1 (x * x') = j1 x * j1 x') →
    Set.BijOn j2 (HE.kSet (K := RatFunc (ZMod p)) p) (HE.kSet (K := K') p) →
    (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ x' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      j2 (x + x') = j2 x + j2 x' ∧ j2 (x * x') = j2 x * j2 x') →
    HasPowerRelation p j1 j2 → DifferByFrobeniusPower p j1 j2

namespace ConstantMapPowerRelations

private theorem powInj {R : Type} [Field R] {p : ℕ} [Fact p.Prime] [CharP R p] (k : ℕ) {x y : R}
    (h : x ^ (p ^ k) = y ^ (p ^ k)) : x = y :=
  iterateFrobenius_inj R p k (by simpa [iterateFrobenius_def] using h)

theorem memOfRoot {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {y : HE.Cl K} {n : ℕ} (hn : 0 < n)
    (hpn : ¬ p ∣ n) (h1 : y ^ n = 1) : y ∈ HE.kSet (K := K) p := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  have hmod := Nat.ModEq.pow_totient hcop
  refine ⟨Nat.totient n, Nat.totient_pos.2 hn, ?_⟩
  rw [← Nat.div_add_mod (p ^ Nat.totient n) n, pow_add, pow_mul, h1, one_pow, one_mul]
  have hm : p ^ Nat.totient n % n = 1 % n := hmod
  rw [hm]
  rcases Nat.lt_or_ge 1 n with h | h
  · rw [Nat.mod_eq_of_lt h, pow_one]
  · have : n = 1 := by omega
    subst this
    rw [pow_one] at h1
    rw [h1]; simp

theorem zeroMem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] : (0 : HE.Cl K) ∈ HE.kSet (K := K) p :=
  ⟨1, le_rfl, by simp [(Fact.out : p.Prime).pos.ne']⟩

theorem invMem {p : ℕ} {K : Type} [Field K] {y : HE.Cl K} (hy : y ∈ HE.kSet (K := K) p) :
    y⁻¹ ∈ HE.kSet (K := K) p := by
  obtain ⟨m, hm, h⟩ := hy
  exact ⟨m, hm, by rw [inv_pow, h]⟩

theorem jInv {p : ℕ} [Fact p.Prime] {C D : Type} [Field C] [Field D] {j : HE.Cl C → HE.Cl D}
    (hj : HE.ConstIso p j) {y : HE.Cl C} (hy : y ∈ HE.kSet (K := C) p) : j y⁻¹ = (j y)⁻¹ := by
  by_cases h0 : y = 0
  · subst h0
    have h := (hj.2.2 0 zeroMem 0 zeroMem).1
    simp only [add_zero] at h
    have h' : j 0 = 0 := by
      have := congrArg (fun t => t - j 0) h
      simpa using this.symm
    simp [h']
  · have h := (hj.2.2 y hy y⁻¹ (invMem hy)).2
    rw [mul_inv_cancel₀ h0, hj.2.1] at h
    exact eq_inv_of_mul_eq_one_right h.symm

theorem rev {p : ℕ} [Fact p.Prime] {K' : Type} [Field K'] (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
    (hker : ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g x = x)
    {c c0 : HE.Cl (RatFunc (ZMod p))} (hc : c ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    (hc0 : c0 ∈ HE.kSet (K := RatFunc (ZMod p)) p) {j' : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'} {N : ℕ}
    {f : HE.Cl K'} (hB : IsKummerPowerMatchRatio p th c c0 j' N f) : IsKummerPowerMatchRatio p th c0 c j' N f⁻¹ := by
  obtain ⟨hI, hN, hf, hfm, hb⟩ := hB
  refine ⟨hI, hN, inv_ne_zero hf, inv_mem hfm, ?_⟩
  intro n hn hpn w hw w' hw' g hg
  have h1 := hb n hn hpn w⁻¹ (by rw [inv_pow, hw, inv_div]) w'⁻¹ (by rw [inv_pow, hw', inv_inv]) g hg
  have hzz : th g (HE.ratFuncVariableInClosure (F := ZMod p)) = HE.ratFuncVariableInClosure := by
    simp only [HE.ratFuncVariableInClosure, AlgEquiv.commutes]
  have hy : th g w / w ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
    by_cases hw0 : w = 0
    · simpa [hw0] using (zeroMem : (0 : HE.Cl (RatFunc (ZMod p))) ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    · apply memOfRoot hn hpn
      have hfix : th g ((HE.ratFuncVariableInClosure - c0) / (HE.ratFuncVariableInClosure - c)) = (HE.ratFuncVariableInClosure - c0) / (HE.ratFuncVariableInClosure - c) := by
        rw [map_div₀, map_sub, map_sub, hzz, hker g hg c hc, hker g hg c0 hc0]
      have hne : (HE.ratFuncVariableInClosure - c0) / (HE.ratFuncVariableInClosure - c) ≠ 0 := hw ▸ pow_ne_zero n hw0
      rw [div_pow, ← map_pow, hw, hfix, div_self hne]
  have e1 : th g w⁻¹ / w⁻¹ = (th g w / w)⁻¹ := by rw [map_inv₀, inv_div_inv, inv_div]
  have e2 : g w'⁻¹ / w'⁻¹ = (g w' / w')⁻¹ := by rw [map_inv₀, inv_div_inv, inv_div]
  rw [e1, e2, jInv hI hy, inv_pow] at h1
  exact inv_injective h1

theorem trans {p : ℕ} [Fact p.Prime] {K' : Type} [Field K'] [CharP (HE.Cl K') p]
    {j j0 j' : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'} (h1 : DifferByFrobeniusPower p j j')
    (h2 : DifferByFrobeniusPower p j0 j') : DifferByFrobeniusPower p j j0 := by
  obtain ⟨a, ha | ha⟩ := h1 <;> obtain ⟨b, hb | hb⟩ := h2
  · rcases le_total a b with hab | hab
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      refine ⟨d, Or.inr fun x hx => powInj a ?_⟩
      rw [← pow_mul, ← pow_add, Nat.add_comm d a, hb x hx, ha x hx]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      refine ⟨d, Or.inl fun x hx => powInj b ?_⟩
      rw [← pow_mul, ← pow_add, Nat.add_comm d b, ha x hx, hb x hx]
  · exact ⟨a + b, Or.inl fun x hx => by rw [pow_add, pow_mul, ha x hx, hb x hx]⟩
  · exact ⟨b + a, Or.inr fun x hx => by rw [pow_add, pow_mul, hb x hx, ha x hx]⟩
  · rcases le_total a b with hab | hab
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact ⟨d, Or.inl fun x hx => by rw [← ha x hx, ← pow_mul, ← pow_add, hb x hx]⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      exact ⟨d, Or.inr fun x hx => by rw [← hb x hx, ← pow_mul, ← pow_add, ha x hx]⟩

end ConstantMapPowerRelations

theorem constantMapsFrobeniusRelated_of_powerRelation (h2 : RatFuncUnpairedPointSubsingleton) (h1d : InertiaImageInertialAtConjugate) (hM : HitAtInfinityOrBothPoints)
    (hF : PowerRelationAtFiniteHit) (hI : PowerRelationAtInfiniteHit) (hR : FrobeniusRelatedOfPowerRelation) :
    ConstantMapsFrobeniusRelated := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hK th a hin ha h7a c hc c0 hc0 hne j0 b0 hS0 hRat
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have hker : ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      th g x = x := fun g hg => (hin.ker g).2 hg.2
  obtain ⟨j, b, hS⟩ := h7a c hc
  refine ⟨j, b, hS, ?_⟩
  rcases hM h2 hC hN hH h0 p l hl hpl F K' hK th a hin ha c hc c0 hc0 hne with hInf | ⟨hA, hA0⟩
  · exact hR p K' j j0 hS.1 hS.2.1 hS0.1 hS0.2.1
      (hI h1d hC hN hH h0 p l hl hpl F K' hK th a hin ha c hc c0 hc0 hne j b j0 b0 hS hS0 hInf)
  · obtain ⟨j', N, f, hB⟩ := hRat
    have e1 := hR p K' j j' hS.1 hS.2.1 hB.1.1 hB.1.2.2
      (hF h1d hC hN hH h0 p l hl hpl F K' hK th a hin ha c hc c0 hc0 hne j b hS j' N f hB hA)
    have e2 := hR p K' j0 j' hS0.1 hS0.2.1 hB.1.1 hB.1.2.2
      (hF h1d hC hN hH h0 p l hl hpl F K' hK th a hin ha c0 hc0 c hc (Ne.symm hne) j0 b0 hS0 j' N
        f⁻¹ (ConstantMapPowerRelations.rev th hker hc hc0 hB) hA0)
    exact ConstantMapPowerRelations.trans e1 e2

end G
end PadicSections
