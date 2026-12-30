import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.SupersingularDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NonsplitTorus
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnramifiedApproximation
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NondeformingTorsionPoint
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing
open EllipticTateModule (IsValuationRingOf IsOpenKernelHom rs)
noncomputable section
namespace TotallyRealModularity.P.Q
variable {l : ℕ} [Fact l.Prime] {O : ValuationSubring Qb}

lemma valuationResidue_natCast (n : ℕ) : rs O (n : Qb) = (n : ResidueField O) := by
  have h : (n : Qb) ∈ O := natCast_mem O n
  have e : (⟨(n : Qb), h⟩ : O) = (n : O) := Subtype.ext (by simp)
  rw [rs, dif_pos h, e, map_natCast]

lemma valuation_sub_lt_one_iff_valuationResidue_eq {x y : Qb} (hx : x ∈ O) (hy : y ∈ O) : O.valuation (x - y) < 1 ↔ rs O x = rs O y := by
  have R := EllipticTateModule.GoodReductionValuationRing.rd O
  have v : ∀ z, z ∈ O → O.valuation z ≤ 1 := fun z h => (O.valuation_le_one_iff z).2 h
  have hd := O.sub_mem hx hy
  have e : rs O x = rs O (x - y) + rs O y := by rw [← R.add _ _ (v _ hd) (v _ hy), sub_add_cancel]
  rw [← R.ker _ (v _ hd), e]
  exact ⟨fun h => by rw [h, zero_add], fun h => by simpa using h⟩

lemma mem_of_pow {z : Qb} {n : ℕ} (hn : n ≠ 0) (h : z ^ n = 1) : z ∈ O := by
  rw [← O.valuation_le_one_iff]
  by_contra c
  have := one_lt_pow₀ (not_le.1 c) hn
  rw [← map_pow, h, map_one] at this
  exact lt_irrefl _ this

def om (π : Qb) (g : G) : Qb := g π / π

lemma pi0 {π : Qb} (hπ : π ^ (l ^ 2 - 1) = l) : π ≠ 0 := fun h => by
  have hp : l.Prime := Fact.out
  have : l ^ 2 - 1 ≠ 0 := by
    have := hp.two_le
    have : 4 ≤ l ^ 2 := by nlinarith
    omega
  rw [h, zero_pow this] at hπ
  exact hp.ne_zero (by exact_mod_cast hπ.symm)

lemma globalLevelTwoCharacter_pow_eq_one {π : Qb} (hπ : π ^ (l ^ 2 - 1) = l) (g : G) : om π g ^ (l ^ 2 - 1) = 1 := by
  rw [om, div_pow, ← map_pow, hπ, map_natCast, div_self]
  exact_mod_cast (Fact.out : l.Prime).ne_zero

lemma globalLevelTwoCharacter_mul {π : Qb} (hπ : π ^ (l ^ 2 - 1) = l) {a b : G} (ha : a ∈ Gal (cyc (l ^ 2 - 1))) :
    om π (a * b) = om π a * om π b := by
  have h0 := pi0 hπ
  have e : a (om π b) = om π b := mem_Gal_cyc.1 ha _ (globalLevelTwoCharacter_pow_eq_one hπ b)
  have e2 : b π = om π b * π := by rw [om, div_mul_cancel₀ _ h0]
  rw [om, AlgEquiv.mul_apply, e2, map_mul, e, om, om]
  field_simp

lemma w_mul {π : Qb} (hπ : π ^ (l ^ 2 - 1) = l) {a b : G} (ha : a ∈ Gal (cyc (l ^ 2 - 1))) :
    rs O (om π (a * b)) = rs O (om π a) * rs O (om π b) := by
  have hn : l ^ 2 - 1 ≠ 0 := fun h => by
    have := globalLevelTwoCharacter_pow_eq_one hπ (1 : G)
    have h0 := pi0 hπ
    rw [h, pow_zero] at hπ
    have hp : l.Prime := Fact.out
    have : (l : Qb) = 1 := hπ.symm
    exact hp.one_lt.ne' (by exact_mod_cast this)
  have vO : ∀ g, O.valuation (om π g) ≤ 1 := fun g => (O.valuation_le_one_iff _).2 (mem_of_pow hn (globalLevelTwoCharacter_pow_eq_one hπ g))
  rw [globalLevelTwoCharacter_mul hπ ha, (EllipticTateModule.GoodReductionValuationRing.rd O).mul _ _ (vO a) (vO b)]

lemma w_pow {π : Qb} (hn : l ^ 2 - 1 ≠ 0) (hπ : π ^ (l ^ 2 - 1) = l) (g : G) : rs O (om π g) ^ (l ^ 2 - 1) = 1 := by
  have R := EllipticTateModule.GoodReductionValuationRing.rd O
  have mO : om π g ∈ O := mem_of_pow hn (globalLevelTwoCharacter_pow_eq_one hπ g)
  have vO := (O.valuation_le_one_iff _).2 mO
  have : ∀ n : ℕ, rs O (om π g) ^ n = rs O (om π g ^ n) := fun n => by
    induction n with
    | zero => simpa using R.one.symm
    | succ n ih =>
      rw [pow_succ, ih, pow_succ, R.mul _ _ ((O.valuation_le_one_iff _).2 (O.pow_mem mO n)) vO]
  rw [this, globalLevelTwoCharacter_pow_eq_one hπ, R.one]

def uu {κ : Type} [Field κ] (x : κ) : κˣ := if h : x ≠ 0 then Units.mk0 x h else 1

lemma coe_uu_of_ne_zero {κ : Type} [Field κ] {x : κ} (h : x ≠ 0) : ((uu x : κˣ) : κ) = x := by simp [uu, h]

section loc
variable [CharP (ResidueField O) l] {P : Ideal Zb} {π : Qb} {D : Subgroup G} {r : AutomorphyLiftingStatement.Rep 2 (ZMod l)}

def ib (l : ℕ) [Fact l.Prime] (O : ValuationSubring Qb) [CharP (ResidueField O) l] : ZMod l →+* ResidueField O :=
  ZMod.castHom (dvd_refl l) _

lemma rs_val_eq_ib (x : ZMod l) : rs O ((x.val : ℕ) : Qb) = ib l O x := by
  rw [valuationResidue_natCast, ib, ZMod.castHom_apply, ZMod.natCast_val]

lemma tr_iff (h : l ^ 2 - 1 ≠ 0) {z : Qb} (hz : z ^ (l ^ 2 - 1) = 1) (x : ZMod l) :
    O.valuation (((x.val : ℕ) : Qb) - (z + z ^ l)) < 1 ↔ ib l O x = rs O z + rs O z ^ l := by
  have R := EllipticTateModule.GoodReductionValuationRing.rd O
  have hm : z ∈ O := mem_of_pow h hz
  have v := (O.valuation_le_one_iff z).2 hm
  have hp : ∀ n : ℕ, z ^ n ∈ O ∧ rs O (z ^ n) = rs O z ^ n := fun n => by
    induction n with
    | zero => exact ⟨by simpa using O.one_mem, by simpa using R.one⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact O.mul_mem _ _ ih.1 hm, ?_⟩
      rw [pow_succ, R.mul _ _ ((O.valuation_le_one_iff _).2 ih.1) v, ih.2, pow_succ]
  rw [valuation_sub_lt_one_iff_valuationResidue_eq (natCast_mem O _) (O.add_mem _ _ hm (hp l).1), rs_val_eq_ib,
    R.add _ _ v ((O.valuation_le_one_iff _).2 (hp l).1), (hp l).2]

theorem ex_s (h5 : 5 ≤ l) (hπ : π ^ (l ^ 2 - 1) = l) (hID : Ine P ≤ D) (hD : D ≤ Dec P ⊓ Gal (cyc (l ^ 2 - 1)))
    (hr : IsHom D r) (hL : ∀ g ∈ Ine P, O.valuation (((r g).val.trace.val : Qb) - (g π / π + (g π / π) ^ l)) < 1)
    {g₀ : G} (hg₀ : g₀ ∈ Ine P) (hns : ¬ IsSquare ((r g₀).val.trace ^ 2 - 4 * (r g₀).val.det))
    (hcom : ∀ g ∈ Ine P, r g * r g₀ = r g₀ * r g) :
    ∃ s : G → ResidueField O, (∀ a ∈ D, ∀ b ∈ D, s (a * b) = s a * s b) ∧ (∀ g ∈ D, s g ^ (l ^ 2 - 1) = 1) ∧
      (∀ g ∈ D, ib l O (r g).val.trace = s g + s g ^ l) ∧ (∀ g ∈ Ine P, s g = rs O (om π g)) ∧
      ∀ g ∈ D, r g = 1 → s g = 1 := by
  have hn : l ^ 2 - 1 ≠ 0 := by
    have : 25 ≤ l ^ 2 := by nlinarith
    omega
  exact core (by omega) (ib l O) D (Ine P) r (fun g => rs O (om π g)) hID
    (fun d hd g hg => by
      have := mem_Ine_smul (P := P) (g := d) (x := d * g * d⁻¹)
      rw [(hD hd).1] at this
      exact this.2 (by simpa [mul_assoc] using hg))
    hr (fun a ha b _ => w_mul hπ (hD ha).2) (fun g _ => w_pow hn hπ g)
    (fun g hg => (tr_iff hn (globalLevelTwoCharacter_pow_eq_one hπ g) _).1 (hL g hg)) hg₀ hns hcom
end loc

theorem levelTwoShape_of_fundamentalCharacter (k : Kill) (o : LevelTwoFundamentalCharacter) : ShL := by
  intro l _ F h5 fF uF
  have hp : l.Prime := Fact.out
  have hn : l ^ 2 - 1 ≠ 0 := by
    have : 25 ≤ l ^ 2 := by nlinarith
    omega
  have cop : Nat.Coprime l (l ^ 2 - 1) := hp.coprime_iff_not_dvd.2 fun d => by
    have e : l ^ 2 - 1 + 1 = l ^ 2 := by omega
    have : l ∣ l ^ 2 - 1 + 1 := e ▸ dvd_pow_self l two_ne_zero
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right d).1 this))
  have uC : UnramIn l (cyc (l ^ 2 - 1)) := T.unram_cyc' (Nat.pos_of_ne_zero hn) cop
  have fC : FiniteDimensional ℚ (cyc (l ^ 2 - 1)) := fd_cyc (Nat.pos_of_ne_zero hn)
  obtain ⟨N₀, fN₀, uN₀, hN₀⟩ := k l (l ^ 2 - 1) (F ⊔ cyc (l ^ 2 - 1)) hp (Nat.pos_of_ne_zero hn) inferInstance
  refine ⟨N₀ ⊔ cyc (l ^ 2 - 1), inferInstance, fun P hP hl => ?_, le_sup_right, ?_⟩
  · rw [UnramAt, Gal, IntermediateField.fixingSubgroup_sup]
    exact le_inf (uN₀ P hP hl) (uC P hP hl)
  intro r P K hP hl fz det FK hKN ⟨π, hπ, hL⟩
  obtain ⟨O, hO⟩ := EllipticTateModule.GoodReductionValuationRing.exO hP
  have vl : O.valuation (l : Qb) < 1 := by simpa using ((hO (l : Zb)).2).1 hl
  haveI := T.charP_res O hp vl
  have hIC : Ine P ≤ Dec P ⊓ Gal (cyc (l ^ 2 - 1)) := le_inf (Ideal.inertia_le_stabilizer P) (uC P hP hl)
  have hF' : Gal (F ⊔ cyc (l ^ 2 - 1)) = Gal F ⊓ Gal (cyc (l ^ 2 - 1)) := IntermediateField.fixingSubgroup_sup
  have hID : Ine P ≤ AutomorphyLiftingStatement.loc (F ⊔ cyc (l ^ 2 - 1)) P := fun g hg => ⟨(hIC hg).1, by
    rw [hF']; exact ⟨uF P hP hl hg, uC P hP hl hg⟩⟩
  have hsub : AutomorphyLiftingStatement.loc (F ⊔ cyc (l ^ 2 - 1)) P ≤ AutomorphyLiftingStatement.loc F P := fun g hg => ⟨hg.1, Gal_anti le_sup_left hg.2⟩
  have hDC : AutomorphyLiftingStatement.loc (F ⊔ cyc (l ^ 2 - 1)) P ≤ Dec P ⊓ Gal (cyc (l ^ 2 - 1)) :=
    fun g hg => ⟨hg.1, Gal_anti le_sup_right hg.2⟩
  have hIl := hID.trans hsub
  obtain ⟨g₀, hg₀, hns, hcom⟩ := o l P (Ine P) r h5 hP hl le_rfl hIC (fun a ha b hb => fz.1 a (hIl ha) b (hIl hb))
    (fun g hg => det g (hIl hg)) ⟨π, hπ, hL⟩
  obtain ⟨s, sm, sp, st, si, s1⟩ := ex_s (O := O) h5 hπ hID hDC (fun a ha b hb => fz.1 a (hsub ha) b (hsub hb))
    (fun g hg => hL g hg O hO) hg₀ hns hcom
  have s0 : ∀ g ∈ AutomorphyLiftingStatement.loc (F ⊔ cyc (l ^ 2 - 1)) P, s g ≠ 0 := fun g hg h => by
    have := sp g hg
    rw [h, zero_pow hn] at this
    exact zero_ne_one this
  have w0 : ∀ g, rs O (om π g) ≠ 0 := fun g h => by
    have := w_pow (O := O) hn hπ g
    rw [h, zero_pow hn] at this
    exact zero_ne_one this
  let χ : G → (ResidueField O)ˣ := fun g => uu (s g / rs O (om π g))
  have hχ : ∀ g ∈ AutomorphyLiftingStatement.loc (F ⊔ cyc (l ^ 2 - 1)) P, ((χ g : (ResidueField O)ˣ) : ResidueField O) = s g / rs O (om π g) :=
    fun g hg => coe_uu_of_ne_zero (div_ne_zero (s0 g hg) (w0 g))
  have key := hN₀ P hP hl (ResidueField O)ˣ χ ⟨fun a ha b hb => Units.ext (by
      rw [Units.val_mul, hχ _ (Subgroup.mul_mem _ ha hb), hχ _ ha, hχ _ hb, sm _ ha _ hb, w_mul hπ (hDC ha).2,
        mul_div_mul_comm]), by
      obtain ⟨N, fN, hN⟩ := fz.2
      haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {π}) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral π)
      refine ⟨N ⊔ IntermediateField.adjoin ℚ {π}, inferInstance, fun g hg => ?_⟩
      have e1 : r g = 1 := hN g ⟨hsub hg.1, Gal_anti le_sup_left hg.2⟩
      have e2 : g π = π := mem_Gal.1 (Gal_anti le_sup_right hg.2) π (IntermediateField.subset_adjoin ℚ {π} rfl)
      refine Units.ext ?_
      rw [hχ _ hg.1, s1 _ hg.1 e1, om, e2, div_self (pi0 hπ), (EllipticTateModule.GoodReductionValuationRing.rd O).one, div_one, Units.val_one]⟩
    (fun g hg => Units.ext (by
      rw [hχ _ (hID hg.1), si _ hg.1, div_self (w0 g), Units.val_one]))
    (fun g hg => Units.ext (by
      rw [Units.val_pow_eq_pow_val, hχ _ hg, div_pow, sp _ hg, w_pow hn hπ, div_one, Units.val_one]))
  refine ⟨π, hπ, fun g hg O' hO' => ?_⟩
  rw [U.valuationSubring_eq_of_centered hP hO hO']
  have hgN : g ∈ Gal N₀ ⊓ Gal (cyc (l ^ 2 - 1)) := by
    have := hKN hg
    rwa [show Gal (N₀ ⊔ cyc (l ^ 2 - 1)) = Gal N₀ ⊓ Gal (cyc (l ^ 2 - 1)) from IntermediateField.fixingSubgroup_sup] at this
  have gD : g ∈ AutomorphyLiftingStatement.loc (F ⊔ cyc (l ^ 2 - 1)) P := ⟨hg.1, by
    rw [hF']; exact ⟨Gal_anti FK hg.2, hgN.2⟩⟩
  have e := congrArg Units.val (key g ⟨gD, hgN.1⟩)
  rw [hχ _ gD, Units.val_one, div_eq_one_iff_eq (w0 g)] at e
  exact (tr_iff hn (globalLevelTwoCharacter_pow_eq_one hπ g) _).2 (by rw [st g gD, e])
end TotallyRealModularity.P.Q
namespace TotallyRealModularity.P
theorem shL (k : Kill) (o : LevelTwoFundamentalCharacter) : ShL := Q.levelTwoShape_of_fundamentalCharacter k o
theorem shapeF (p : ShP) (q : ShL) : TotallyRealModularity.ShapeF := by
  intro l _ F r h5 fF uF fz det fl
  obtain ⟨N₁, f₁, u₁, h₁⟩ := p l F h5 fF uF
  obtain ⟨N₂, f₂, u₂, c₂, h₂⟩ := q l F h5 fF uF
  refine ⟨N₁ ⊔ N₂, inferInstance, fun P hP hl => ?_, ?_⟩
  · rw [UnramAt, Gal, IntermediateField.fixingSubgroup_sup]
    exact le_inf (u₁ P hP hl) (u₂ P hP hl)
  intro P hP hl K FK _ _ hKN
  have hle : Gal (N₁ ⊔ N₂) = Gal N₁ ⊓ Gal N₂ := IntermediateField.fixingSubgroup_sup
  rw [hle] at hKN
  have sub : loc F P ≤ Gal F := inf_le_right
  have fz' : IsOpenKernelHom (loc F P) r := ⟨fun a ha b hb => fz.1 a (sub ha) b (sub hb), by
    obtain ⟨N, fN, hN⟩ := fz.2
    exact ⟨N, fN, fun g hg => hN g ⟨sub hg.1, hg.2⟩⟩⟩
  have det' : ∀ g ∈ loc F P, (r g).val.det = eb l g := fun g hg => det g (sub hg)
  rcases fl P hP hl with h | h
  · exact Or.inl (h₁ r P K hP hl fz' det' FK (hKN.trans inf_le_left) h)
  · refine Or.inr ⟨hKN.trans (inf_le_right.trans (Gal_anti c₂)), h₂ r P K hP hl fz' det' FK (hKN.trans inf_le_right) h⟩
end TotallyRealModularity.P
