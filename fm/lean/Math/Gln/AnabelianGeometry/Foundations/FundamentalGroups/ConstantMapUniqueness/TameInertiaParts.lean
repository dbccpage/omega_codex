import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.PowerRelation

noncomputable section

namespace PadicSections
namespace G

def TameInertiaKummerRelation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ → ∀ b f : HE.Cl K', b ≠ 0 → f ≠ 0 →
    ∃ u v : ℤ, (u = 0 → s.valuation b = 1) ∧ (v = 0 → s.valuation f = 1) ∧
      ∀ r : ℕ, r.Prime → r ≠ p → ∃ τ : HE.GK K', HE.InertAt τ s ∧ HE.IsProLElement r τ ∧
        ∀ k : ℕ, ∃ ζ : HE.Cl K', IsPrimitiveRoot ζ (r ^ k) ∧
          (∀ w' : HE.Cl K', w' ^ (r ^ k) = b → τ w' / w' = ζ ^ u) ∧
          (∀ w' : HE.Cl K', w' ^ (r ^ k) = f → τ w' / w' = ζ ^ v)

def TameInertiaMovesRoot : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → ∀ (g : HE.GK (RatFunc (ZMod p)))
    (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
    HE.IsProLElement l g → g ≠ 1 → HE.InertAt g W → ∀ h ∈ HE.kz (F := ZMod p) p, h ≠ 0 → W.valuation h ≠ 1 →
    ∃ k : ℕ, ∃ w : HE.Cl (RatFunc (ZMod p)), w ^ (l ^ k) = h ∧ g w ≠ w

namespace TameInertiaPowerRelation

theorem exists_isPrimitiveRoot_zpow {D : Type} [Field D] {u : ℤ} (hu : u ≠ 0) {r : ℕ} (hr : r.Prime) :
    ∃ e : ℕ, ∀ (k : ℕ) (ζ : D), IsPrimitiveRoot ζ (r ^ (k + e)) → IsPrimitiveRoot (ζ ^ u) (r ^ k) := by
  obtain ⟨e, n', hn', he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hu) r hr.one_lt.ne'
  refine ⟨e, fun k ζ hζ => ?_⟩
  have h1 : IsPrimitiveRoot (ζ ^ (r ^ e)) (r ^ k) := hζ.pow (pow_pos hr.pos _) (by rw [pow_add, mul_comm])
  have hcop : Nat.Coprime n' (r ^ k) := Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hr).2 hn'))
  rcases Int.natAbs_eq u with hu' | hu'
  · rw [hu', he, zpow_natCast, pow_mul]
    exact h1.pow_of_coprime n' hcop
  · rw [hu', he, zpow_neg, zpow_natCast, pow_mul]
    exact (h1.pow_of_coprime n' hcop).inv

theorem lev {p : ℕ} [Fact p.Prime] {C D : Type} [Field C] [Field D] {j : HE.Cl C → HE.Cl D}
    (hj : HE.ConstIso p j) {et : HE.Cl C} (het : et ∈ HE.kSet (K := C) p) {r k : ℕ} (hr : r.Prime)
    (hp : IsPrimitiveRoot (j et) (r ^ k)) :
    ∀ x ∈ HE.kSet (K := C) p, x ^ (r ^ k) = 1 → ∃ i : ℕ, x = et ^ i := by
  intro x hx hxk
  have : NeZero (r ^ k) := ⟨(pow_pos hr.pos k).ne'⟩
  have hjx : j x ^ (r ^ k) = 1 := by rw [← ConstantPowerLemmas.jPow hj hx, hxk, hj.2.1]
  obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one hjx
  refine ⟨i, hj.1.injOn hx (ConstantPowerLemmas.kPow het i) ?_⟩
  rw [ConstantPowerLemmas.jPow hj het, hi]

theorem proLMap {C D : Type} [Field C] [Field D] (th : HE.GK C →* HE.GK D) (hc : Continuous th)
    {l : ℕ} {g : HE.GK C} (hg : HE.IsProLElement l g) : HE.IsProLElement l (th g) := by
  intro N hN
  obtain ⟨a, ha⟩ := hg (N.comap th) (hN.preimage hc)
  exact ⟨a, by simpa using ha⟩

theorem valOne {C : Type} [Field C] (V : ValuationSubring (HE.Cl C)) {x : HE.Cl C} (h0 : x ≠ 0)
    (h1 : x ∈ V) (h2 : x⁻¹ ∈ V) : V.valuation x = 1 := by
  refine le_antisymm ((V.valuation_le_one_iff x).2 h1) ?_
  by_contra h
  exact ConstantPowerLemmas.notInvMem V (lt_of_not_ge h) h0 h2

theorem memOfValOne {C : Type} [Field C] (V : ValuationSubring (HE.Cl C)) {x : HE.Cl C}
    (h : V.valuation x = 1) : x ∈ V ∧ x⁻¹ ∈ V := by
  refine ⟨(V.valuation_le_one_iff x).1 h.le, (V.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

theorem actOne {C : Type} [Field C] (g : HE.GK C) (W : ValuationSubring (HE.Cl C)) {x : HE.Cl C}
    (hx : g x = x) (h0 : x ≠ 0) (h : W.valuation x = 1) : (HE.act g W).valuation x = 1 := by
  have hs : g.symm x = x := by rw [AlgEquiv.symm_apply_eq]; exact hx.symm
  have hsi : g.symm x⁻¹ = x⁻¹ := by rw [map_inv₀, hs]
  obtain ⟨m1, m2⟩ := memOfValOne W h
  refine valOne _ h0 ?_ ?_
  · show x ∈ W.comap (g.symm : HE.Cl C →+* HE.Cl C)
    rw [ValuationSubring.mem_comap]
    have : (g.symm : HE.Cl C →+* HE.Cl C) x = x := hs
    rw [this]; exact m1
  · show x⁻¹ ∈ W.comap (g.symm : HE.Cl C →+* HE.Cl C)
    rw [ValuationSubring.mem_comap]
    have : (g.symm : HE.Cl C →+* HE.Cl C) x⁻¹ = x⁻¹ := hsi
    rw [this]; exact m2

end TameInertiaPowerRelation
end G
end PadicSections

namespace PadicSections
namespace G

theorem powerRelationAtFiniteHit_of_tameInertia (hK : TameInertiaKummerRelation) (hM : TameInertiaMovesRoot) :
    PowerRelationAtFiniteHit := by
  intro h1d _ _ _ _ p l _ hl hpl F K' _ _ _ _ _ hKf th a hin _ c hc c0 hc0 hne j b hS j' N f hB hAt
  obtain ⟨s, W, hH, hWc⟩ := hAt
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (HE.Cl K') p := charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  have hker : ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g x = x :=
    fun g hg => (hin.ker g).2 hg.2
  have hzzf : ∀ g : HE.GK K', th g (HE.ratFuncVariableInClosure (F := ZMod p)) = HE.ratFuncVariableInClosure := fun g => by
    simp only [HE.ratFuncVariableInClosure, AlgEquiv.commutes]
  have hbar : ∀ (g : HE.GK K') (s' : ValuationSubring (HE.Cl K')), HE.InertAt g s' →
      g ∈ HE.barPart (K := K') p ⊤ :=
    fun g s' hg => ⟨Subgroup.mem_top g, fun x hx => ConstantPowerLemmas.inertK hg hx⟩
  have hzzK : HE.ratFuncVariableInClosure (F := ZMod p) ∈ HE.kz (F := ZMod p) p :=
    (HE.kz (F := ZMod p) p).algebraMap_mem RatFunc.X
  have hkK : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, x ∈ HE.kz (F := ZMod p) p :=
    fun x hx => IntermediateField.subset_adjoin _ _ hx
  have hzne : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, HE.ratFuncVariableInClosure (F := ZMod p) - x ≠ 0 := fun x hx h =>
    HitPointsOnLine.ratFuncVariable_not_isIntegral (p := p) (by rw [sub_eq_zero.mp h]; exact HitPointsOnLine.kInt hx)
  have hzc := hzne c hc
  have hzc0 := hzne c0 hc0
  have hpn : ∀ r k : ℕ, r.Prime → r ≠ p → ¬ p ∣ r ^ k := fun r k hr hrp h =>
    hrp ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 ((Fact.out : p.Prime).dvd_of_dvd_pow h)).symm
  have hrk : ∀ r k : ℕ, r.Prime → 0 < r ^ k := fun r k hr => pow_pos hr.pos k
  have hetk : ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ n : ℕ, 0 < n → ¬ p ∣ n →
      ∀ w, w ^ n = HE.ratFuncVariableInClosure (F := ZMod p) - c → th g w / w ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
    intro g hg n hn hpn' w hw
    apply ConstantMapPowerRelations.memOfRoot hn hpn'
    rw [div_pow, ← map_pow, hw, map_sub, hzzf, hker g hg c hc, div_self hzc]
  obtain ⟨ta, ph, n0, htaP, htaI, -, htane, hthI, -, -⟩ := id hH
  have hs : s ≠ ⊤ := by
    rintro rfl
    exact htane (by rw [ConstantPowerLemmas.inertTop htaI, map_one])
  have hb0 : b ≠ 0 := fun h => hS.2.2.1 (h ▸ ConstantMapPowerRelations.zeroMem)
  have hj := ConstantPowerLemmas.constIso hS.1 hS.2.1
  have hj' := hB.1
  obtain ⟨u, v, hu0, -, hτ⟩ := hK p F K' hKf s hs b f hb0 hB.2.2.1
  have hu : u ≠ 0 := by
    intro hu
    have hv1 := hu0 hu
    obtain ⟨k, w, hw, hmv⟩ := hM p l hl hpl (th ta) W (TameInertiaPowerRelation.proLMap th hin.cont htaP)
      htane hthI _ (sub_mem hzzK (hkK c hc)) hzc (ne_of_lt hWc)
    obtain ⟨w', hw'⟩ := IsAlgClosed.exists_pow_nat_eq b (hrk l k hl)
    have hta := hbar ta s htaI
    have hfix : ta w' = w' := ConstantPowerLemmas.inertia_fixes_root_of_unit htaI hv1 (hS.2.2.2 ta hta).1 (hrk l k hl)
      (hpn l k hl (Ne.symm hpl)) hw'
    have hw'0 : w' ≠ 0 := fun h0 => hb0 (by rw [← hw', h0, zero_pow (hrk l k hl).ne'])
    have hw0 : w ≠ 0 := fun h0 => hzc (by rw [← hw, h0, zero_pow (hrk l k hl).ne'])
    have e := (hS.2.2.2 ta hta).2 (l ^ k) (hrk l k hl) (hpn l k hl (Ne.symm hpl)) w w' hw hw'
    rw [hfix, div_self hw'0] at e
    have hk := hetk ta hta (l ^ k) (hrk l k hl) (hpn l k hl (Ne.symm hpl)) w hw
    have h1 : th ta w / w = 1 := hj.1.injOn hk ConstantPowerLemmas.kOne (e.trans hj.2.1.symm)
    exact hmv ((div_eq_one_iff_eq hw0).1 h1)
  have key : ∀ r : ℕ, r.Prime → r ≠ p → ∀ k : ℕ, ∃ et ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      ∃ ζ : HE.Cl K', IsPrimitiveRoot (j et) (r ^ k) ∧ j et = ζ ^ u ∧ j' et ^ N = ζ ^ v := by
    intro r hr hrp k
    obtain ⟨e, he⟩ := TameInertiaPowerRelation.exists_isPrimitiveRoot_zpow (D := HE.Cl K') hu hr
    obtain ⟨τ, hτI, hτP, hτk⟩ := hτ r hr hrp
    obtain ⟨ζ, hζ, hζb, hζf⟩ := hτk (k + e)
    have hn := hrk r (k + e) hr
    have hpn' := hpn r (k + e) hr hrp
    have hτb := hbar τ s hτI
    obtain ⟨γ, hγI, hγW⟩ := h1d p l hl hpl F K' hKf th a hin l r s W hl hr (Ne.symm hpl) hrp hH τ hτI hτP
    have hγb := hbar γ s hγI
    have hWc0 : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - c0) = 1 := by
      have e1 : HE.ratFuncVariableInClosure (F := ZMod p) - c0 = (HE.ratFuncVariableInClosure - c) + (c - c0) := by ring
      have hcc : W.valuation (c - c0) = 1 :=
        ConstantPowerLemmas.kUnit W (ConstantPowerLemmas.kSubG hc hc0) (sub_ne_zero.mpr hne)
      rw [e1, Valuation.map_add_eq_of_lt_right _ (by rw [hcc]; exact hWc), hcc]
    have hfix0 : th γ (HE.ratFuncVariableInClosure (F := ZMod p) - c0) = HE.ratFuncVariableInClosure - c0 := by rw [map_sub, hzzf, hker γ hγb c0 hc0]
    have hW'c0 := TameInertiaPowerRelation.actOne (th γ) W hfix0 hzc0 hWc0
    have hfixτ : th τ (HE.ratFuncVariableInClosure (F := ZMod p) - c0) = HE.ratFuncVariableInClosure - c0 := by rw [map_sub, hzzf, hker τ hτb c0 hc0]
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (HE.ratFuncVariableInClosure (F := ZMod p) - c) hn
    obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (HE.ratFuncVariableInClosure (F := ZMod p) - c0) hn
    have hqf : th τ q = q := ConstantPowerLemmas.inertia_fixes_root_of_unit hγW hW'c0 hfixτ hn hpn' hq
    obtain ⟨w', hw'⟩ := IsAlgClosed.exists_pow_nat_eq b hn
    obtain ⟨f', hf'⟩ := IsAlgClosed.exists_pow_nat_eq f hn
    have hw0 : w ≠ 0 := fun h0 => hzc (by rw [← hw, h0, zero_pow hn.ne'])
    have hq0 : q ≠ 0 := fun h0 => hzc0 (by rw [← hq, h0, zero_pow hn.ne'])
    have ej : j (th τ w / w) = ζ ^ u := by
      rw [(hS.2.2.2 τ hτb).2 _ hn hpn' w w' hw hw', hζb w' hw']
    refine ⟨th τ w / w, hetk τ hτb _ hn hpn' w hw, ζ, ?_, ej, ?_⟩
    · rw [ej]; exact he k ζ hζ
    · have e2 := hB.2.2.2.2 _ hn hpn' (w / q) (by rw [div_pow, hw, hq]) f' hf' τ hτb
      have e3 : th τ (w / q) / (w / q) = th τ w / w := by
        rw [map_div₀, hqf]; field_simp
      rw [e3, hζf f' hf'] at e2
      exact e2
  have hN : N ≠ 0 := by have := hB.2.1; omega
  have hv : v ≠ 0 := by
    intro hv
    obtain ⟨et, het, ζ, hp, -, e2⟩ := key l hl (Ne.symm hpl) N
    rw [hv, zpow_zero, ← ConstantPowerLemmas.jPow hj' het] at e2
    have e3 : et ^ N = 1 :=
      hj'.1.injOn (ConstantPowerLemmas.kPow het N) ConstantPowerLemmas.kOne (e2.trans hj'.2.1.symm)
    have e4 : j et ^ N = 1 := by rw [← ConstantPowerLemmas.jPow hj het, e3, hj.2.1]
    have h5 := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (hp.dvd_of_pow_eq_one N e4)
    exact absurd h5 (not_le.mpr (Nat.lt_pow_self hl.one_lt))
  refine ⟨v, (N : ℤ) * u, hv, mul_ne_zero (by exact_mod_cast hN) hu, ?_⟩
  apply ConstantPowerLemmas.powGlue hj hj' v ((N : ℤ) * u)
  intro r hr hrp k
  obtain ⟨et, het, ζ, hp, e1, e2⟩ := key r hr hrp k
  refine ⟨et, het, TameInertiaPowerRelation.lev hj het hr hp, ?_⟩
  rw [e1, zpow_mul, zpow_natCast, e2, ← zpow_mul, ← zpow_mul, mul_comm]

end G
end PadicSections

namespace PadicSections
namespace G

theorem powerRelationAtInfiniteHit_of_tameInertia (hK : TameInertiaKummerRelation) (hM : TameInertiaMovesRoot) :
    PowerRelationAtInfiniteHit := by
  intro h1d _ _ _ _ p l _ hl hpl F K' _ _ _ _ _ hKf th a hin _ c hc c0 hc0 hne j b j0 b0 hS hS0 hAt
  obtain ⟨s, W, hH, hWi⟩ := hAt
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (HE.Cl K') p := charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  have hker : ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, th g x = x :=
    fun g hg => (hin.ker g).2 hg.2
  have hzzf : ∀ g : HE.GK K', th g (HE.ratFuncVariableInClosure (F := ZMod p)) = HE.ratFuncVariableInClosure := fun g => by
    simp only [HE.ratFuncVariableInClosure, AlgEquiv.commutes]
  have hbar : ∀ (g : HE.GK K') (s' : ValuationSubring (HE.Cl K')), HE.InertAt g s' →
      g ∈ HE.barPart (K := K') p ⊤ :=
    fun g s' hg => ⟨Subgroup.mem_top g, fun x hx => ConstantPowerLemmas.inertK hg hx⟩
  have hzzK : HE.ratFuncVariableInClosure (F := ZMod p) ∈ HE.kz (F := ZMod p) p :=
    (HE.kz (F := ZMod p) p).algebraMap_mem RatFunc.X
  have hkK : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, x ∈ HE.kz (F := ZMod p) p :=
    fun x hx => IntermediateField.subset_adjoin _ _ hx
  have hzne : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, HE.ratFuncVariableInClosure (F := ZMod p) - x ≠ 0 := fun x hx h =>
    HitPointsOnLine.ratFuncVariable_not_isIntegral (p := p) (by rw [sub_eq_zero.mp h]; exact HitPointsOnLine.kInt hx)
  have hzc := hzne c hc
  have hzc0 := hzne c0 hc0
  have hpn : ∀ r k : ℕ, r.Prime → r ≠ p → ¬ p ∣ r ^ k := fun r k hr hrp h =>
    hrp ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 ((Fact.out : p.Prime).dvd_of_dvd_pow h)).symm
  have hrk : ∀ r k : ℕ, r.Prime → 0 < r ^ k := fun r k hr => pow_pos hr.pos k
  have hetk : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ g ∈ HE.barPart (K := K') p ⊤, ∀ n : ℕ, 0 < n →
      ¬ p ∣ n → ∀ w, w ^ n = HE.ratFuncVariableInClosure (F := ZMod p) - x → th g w / w ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
    intro x hx g hg n hn hpn' w hw
    apply ConstantMapPowerRelations.memOfRoot hn hpn'
    rw [div_pow, ← map_pow, hw, map_sub, hzzf, hker g hg x hx, div_self (hzne x hx)]
  have hval : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - x) =
      W.valuation HE.ratFuncVariableInClosure := by
    intro x hx
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left]
    rw [Valuation.map_neg]
    exact lt_of_le_of_lt (ConstantPowerLemmas.kV W hx) hWi
  obtain ⟨ta, ph, n0, htaP, htaI, -, htane, hthI, -, -⟩ := id hH
  have hs : s ≠ ⊤ := by
    rintro rfl
    exact htane (by rw [ConstantPowerLemmas.inertTop htaI, map_one])
  have hnz : ∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ jj bb, IsKummerMatchAt p th jj bb x →
      s.valuation bb ≠ 1 := by
    intro x hx jj bb hSx hv1
    have hjj := ConstantPowerLemmas.constIso hSx.1 hSx.2.1
    have hbb0 : bb ≠ 0 := fun h => hSx.2.2.1 (h ▸ ConstantMapPowerRelations.zeroMem)
    have hne1 : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - x) ≠ 1 := by
      rw [hval x hx]; exact ne_of_gt hWi
    obtain ⟨k, w, hw, hmv⟩ := hM p l hl hpl (th ta) W (TameInertiaPowerRelation.proLMap th hin.cont htaP)
      htane hthI _ (sub_mem hzzK (hkK x hx)) (hzne x hx) hne1
    obtain ⟨w', hw'⟩ := IsAlgClosed.exists_pow_nat_eq bb (hrk l k hl)
    have hta := hbar ta s htaI
    have hfix : ta w' = w' := ConstantPowerLemmas.inertia_fixes_root_of_unit htaI hv1 (hSx.2.2.2 ta hta).1 (hrk l k hl)
      (hpn l k hl (Ne.symm hpl)) hw'
    have hw'0 : w' ≠ 0 := fun h0 => hbb0 (by rw [← hw', h0, zero_pow (hrk l k hl).ne'])
    have hw0 : w ≠ 0 := fun h0 => hzne x hx (by rw [← hw, h0, zero_pow (hrk l k hl).ne'])
    have e := (hSx.2.2.2 ta hta).2 (l ^ k) (hrk l k hl) (hpn l k hl (Ne.symm hpl)) w w' hw hw'
    rw [hfix, div_self hw'0] at e
    have hk := hetk x hx ta hta (l ^ k) (hrk l k hl) (hpn l k hl (Ne.symm hpl)) w hw
    have h1 : th ta w / w = 1 := hjj.1.injOn hk ConstantPowerLemmas.kOne (e.trans hjj.2.1.symm)
    exact hmv ((div_eq_one_iff_eq hw0).1 h1)
  have hb0 : b ≠ 0 := fun h => hS.2.2.1 (h ▸ ConstantMapPowerRelations.zeroMem)
  have hb00 : b0 ≠ 0 := fun h => hS0.2.2.1 (h ▸ ConstantMapPowerRelations.zeroMem)
  have hj := ConstantPowerLemmas.constIso hS.1 hS.2.1
  have hj0 := ConstantPowerLemmas.constIso hS0.1 hS0.2.1
  obtain ⟨u, u0, hu0, hu00, hτ⟩ := hK p F K' hKf s hs b b0 hb0 hb00
  have hu : u ≠ 0 := fun h => hnz c hc j b hS (hu0 h)
  have hu' : u0 ≠ 0 := fun h => hnz c0 hc0 j0 b0 hS0 (hu00 h)
  refine ⟨u0, u, hu', hu, ?_⟩
  apply ConstantPowerLemmas.powGlue hj hj0 u0 u
  intro r hr hrp k
  obtain ⟨e, he⟩ := TameInertiaPowerRelation.exists_isPrimitiveRoot_zpow (D := HE.Cl K') hu hr
  obtain ⟨τ, hτI, hτP, hτk⟩ := hτ r hr hrp
  obtain ⟨ζ, hζ, hζb, hζf⟩ := hτk (k + e)
  have hn := hrk r (k + e) hr
  have hpn' := hpn r (k + e) hr hrp
  have hτb := hbar τ s hτI
  obtain ⟨γ, hγI, hγW⟩ := h1d p l hl hpl F K' hKf th a hin l r s W hl hr (Ne.symm hpl) hrp hH τ hτI hτP
  have hγb := hbar γ s hγI
  set R := (HE.ratFuncVariableInClosure (F := ZMod p) - c) / (HE.ratFuncVariableInClosure - c0) with hR
  have hR0 : R ≠ 0 := div_ne_zero hzc hzc0
  have hWR : W.valuation R = 1 := by
    have hz0 : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p)) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hWi)
    rw [hR, map_div₀, hval c hc, hval c0 hc0, div_self hz0]
  have hfR : ∀ g : HE.GK K', g ∈ HE.barPart (K := K') p ⊤ → th g R = R := by
    intro g hg
    rw [hR, map_div₀, map_sub, map_sub, hzzf, hker g hg c hc, hker g hg c0 hc0]
  have hW'R := TameInertiaPowerRelation.actOne (th γ) W (hfR γ hγb) hR0 hWR
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (HE.ratFuncVariableInClosure (F := ZMod p) - c) hn
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq R hn
  have hqf : th τ q = q := ConstantPowerLemmas.inertia_fixes_root_of_unit hγW hW'R (hfR τ hτb) hn hpn' hq
  obtain ⟨w', hw'⟩ := IsAlgClosed.exists_pow_nat_eq b hn
  obtain ⟨f', hf'⟩ := IsAlgClosed.exists_pow_nat_eq b0 hn
  have hw0 : w ≠ 0 := fun h0 => hzc (by rw [← hw, h0, zero_pow hn.ne'])
  have hq0 : q ≠ 0 := fun h0 => hR0 (by rw [← hq, h0, zero_pow hn.ne'])
  have ej : j (th τ w / w) = ζ ^ u := by
    rw [(hS.2.2.2 τ hτb).2 _ hn hpn' w w' hw hw', hζb w' hw']
  have hwq : (w / q) ^ (r ^ (k + e)) = HE.ratFuncVariableInClosure (F := ZMod p) - c0 := by
    rw [div_pow, hw, hq, hR]; field_simp
  have e2 := (hS0.2.2.2 τ hτb).2 _ hn hpn' (w / q) f' hwq hf'
  have e3 : th τ (w / q) / (w / q) = th τ w / w := by
    rw [map_div₀, hqf]; field_simp
  rw [e3, hζf f' hf'] at e2
  have het := hetk c hc τ hτb _ hn hpn' w hw
  have hp : IsPrimitiveRoot (j (th τ w / w)) (r ^ k) := by rw [ej]; exact he k ζ hζ
  refine ⟨th τ w / w, het, TameInertiaPowerRelation.lev hj het hr hp, ?_⟩
  rw [ej, e2, ← zpow_mul, ← zpow_mul, mul_comm]

end G
end PadicSections
