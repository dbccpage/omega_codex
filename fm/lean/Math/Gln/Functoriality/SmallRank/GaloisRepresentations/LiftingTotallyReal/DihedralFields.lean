import Gln.Functoriality.SmallRank.NumberFields.Towers.OddDegreeAbelian
import Gln.Functoriality.SmallRank.Parts.Part03
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTotallyReal.DihedralCosetSpan
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Y.DihedralAffineAction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg AutomorphyLifting.OddAbelianExtensionTower AutomorphyLifting.E AutomorphyLifting.E.HarrisFieldConjugatePlaces WeilDeligneTheory
open Multiplicative (ofAdd toAdd)

theorem exists_affine_action_dihedral {K L F X Y E N M₀ : Fld} {A : Type} [CommGroup A] {Θ : G → A} (C : HarrisFieldSetting K L F Y E N M₀ Θ)
    (gE : GalOver F E) {l c c' : ℕ} (two : ∃ r ∈ Gal M₀ ⊓ Gal Y, r ∉ Gal E ∧
      ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E) (hc : X ≤ Y)
    {ξ₁ : G → Multiplicative (ZMod l)} {ξ₂ : G → Multiplicative (ZMod c')} (c₁ : CharacterWithConjugationSign F E True ξ₁)
    (c₂ : CharacterWithConjugationSign F E False ξ₂) (kN : ∀ g ∈ Gal N, ξ₁ g = 1 ∧ ξ₂ g = 1)
    (σ : Fin c → G) (hσ : ∀ j, σ j ∈ Gal E ∧ σ j ∈ Gal L)
    (e : Fin c ≃ ZMod l × ZMod c') (hv : ∀ j, ξ₁ (σ j) = ofAdd (e j).1 ∧ ξ₂ (σ j) = ofAdd (e j).2)
    (cap : Gal (N ⊔ L) = Gal (M₀ ⊔ L) ⊓ Gal (E ⊔ L))
    (sur : ∀ b d, ∃ g ∈ Gal E ⊓ Gal Y, ξ₁ g = ofAdd b ∧ ξ₂ g = ofAdd d) :
    (∀ g ∈ Gal L, ∃ (s b : ZMod l) (d : ZMod c'), (s = 1 ∨ s = -1) ∧ ActsAffinelyOnCosets (M₀ ⊔ L) σ e g s b d) ∧
      ∀ (b : ZMod l) (d : ZMod c'), ∃ g ∈ Gal L ⊓ Gal X, ActsAffinelyOnCosets (M₀ ⊔ L) σ e g (-1) b d := by
  obtain ⟨r, hr, rn, tw⟩ := two
  obtain ⟨ρ, ρL, ρY, ρN⟩ := C.lift hr.2
  have r1 : r ∈ Gal M₀ := hr.1
  have gM : Gal N ≤ Gal M₀ := Gal_anti C.pre.MN
  have gNE : Gal N ≤ Gal E := Gal_anti C.pre.EN
  have ρM : ρ ∈ Gal M₀ := by simpa using mul_mem r1 (inv_mem (gM ρN))
  have ρn : ρ ∉ Gal E := fun z => rn (by simpa using mul_mem z (gNE ρN))
  have ρi : ρ⁻¹ ∉ Gal E := fun z => ρn (by simpa using inv_mem z)
  have gF : Gal L ≤ Gal F := Gal_anti C.FLeL
  have ρF := gF ρL
  have inN : ∀ y, y ∈ Gal (M₀ ⊔ L) → y ∈ Gal E → y ∈ Gal L → y ∈ Gal N := fun y h1 h2 h3 => by
    have : y ∈ Gal (E ⊔ L) := by rw [Gal_sup]; exact Subgroup.mem_inf.2 ⟨h2, h3⟩
    have m : y ∈ Gal (N ⊔ L) := cap ▸ Subgroup.mem_inf.2 ⟨h1, this⟩
    exact Gal_anti le_sup_left m
  have ρMt : ρ ∈ Gal (M₀ ⊔ L) := by rw [Gal_sup]; exact Subgroup.mem_inf.2 ⟨ρM, ρL⟩
  have gML : Gal (M₀ ⊔ L) ≤ Gal L := Gal_anti le_sup_right
  have core : ∀ g ∈ Gal L, g ∉ Gal E → ActsAffinelyOnCosets (M₀ ⊔ L) σ e g (-1) (toAdd (ξ₁ (g * ρ⁻¹))) (toAdd (ξ₂ (g * ρ⁻¹))) := fun g hg gn i j hij => by
    have h₀ : g * ρ⁻¹ ∈ Gal E := tw g (gF hg) ρ⁻¹ (inv_mem ρF) gn ρi
    have sj : ρ * σ j * ρ⁻¹ ∈ Gal E := gE.2 ρ ρF _ (hσ j).1
    have y1 : (σ i)⁻¹ * (g * ρ⁻¹) * (ρ * σ j * ρ⁻¹) = (σ i)⁻¹ * g * σ j * ρ⁻¹ := by group
    have y2 : (σ i)⁻¹ * (g * ρ⁻¹) * (ρ * σ j * ρ⁻¹) ∈ Gal N := by
      refine inN _ (y1 ▸ mul_mem hij (inv_mem ρMt)) (mul_mem (mul_mem (inv_mem (hσ i).1) h₀) sj) ?_
      exact y1 ▸ gML (mul_mem hij (inv_mem ρMt))
    obtain ⟨k₁, k₂⟩ := kN _ y2
    rw [isHom_inv_mul_mul c₁.hom (hσ i).1 h₀ sj, c₁.cj ρ ρF _ (hσ j).1, if_pos ⟨trivial, ρn⟩, (hv i).1, (hv j).1] at k₁
    rw [isHom_inv_mul_mul c₂.hom (hσ i).1 h₀ sj, c₂.cj ρ ρF _ (hσ j).1, if_neg (fun z => z.1), (hv i).2, (hv j).2] at k₂
    exact Prod.ext (eqB k₁) (eqC k₂)
  refine ⟨fun g hg => ?_, fun b d => ?_⟩
  · by_cases m : g ∈ Gal E
    · refine ⟨1, toAdd (ξ₁ g), toAdd (ξ₂ g), .inl rfl, fun i j hij => ?_⟩
      have y2 : (σ i)⁻¹ * g * σ j ∈ Gal N := inN _ hij (mul_mem (mul_mem (inv_mem (hσ i).1) m) (hσ j).1) (gML hij)
      obtain ⟨k₁, k₂⟩ := kN _ y2
      rw [isHom_inv_mul_mul c₁.hom (hσ i).1 m (hσ j).1, (hv i).1, (hv j).1] at k₁
      rw [isHom_inv_mul_mul c₂.hom (hσ i).1 m (hσ j).1, (hv i).2, (hv j).2] at k₂
      exact Prod.ext (eqA k₁) (eqC k₂)
    · exact ⟨-1, _, _, .inr rfl, core g hg m⟩
  · obtain ⟨t, ht, e₁, e₂⟩ := sur b d
    obtain ⟨t', tL, tY, tN⟩ := C.lift ht.2
    have t1 : t ∈ Gal E := ht.1
    have tE : t' ∈ Gal E := by simpa using mul_mem t1 (inv_mem (gNE tN))
    have v₁ : ξ₁ t' = ofAdd b := by
      have := c₁.hom t' tE _ (gNE tN)
      rw [mul_inv_cancel_left, (kN _ tN).1, mul_one] at this
      exact this.symm.trans e₁
    have v₂ : ξ₂ t' = ofAdd d := by
      have := c₂.hom t' tE _ (gNE tN)
      rw [mul_inv_cancel_left, (kN _ tN).2, mul_one] at this
      exact this.symm.trans e₂
    have gn : t' * ρ ∉ Gal E := fun z => ρn (by simpa using mul_mem (inv_mem tE) z)
    have gL : t' * ρ ∈ Gal L := mul_mem tL ρL
    have gY : t' * ρ ∈ Gal Y := mul_mem tY ρY
    refine ⟨t' * ρ, Subgroup.mem_inf.2 ⟨gL, Gal_anti hc gY⟩, ?_⟩
    have := core _ gL gn
    rwa [mul_inv_cancel_right, v₁, v₂, toAdd_ofAdd, toAdd_ofAdd] at this

lemma disjY2 {F Y E N M₀ : Fld} {A : Type} [CommGroup A] {Θ : G → A} (p : TotallyRealAbelianGaloisData F Y E N M₀ Θ) (FY : F ≤ Y)
    {g : G} (hg : g ∈ Gal F) : ∃ y ∈ Gal Y, y⁻¹ * g ∈ Gal N := by
  have base : ∀ x ∈ Gal E, ∃ y ∈ Gal Y, y⁻¹ * x ∈ Gal N := fun x hx => by
    obtain ⟨y, hy, e⟩ := p.sur (Θ x)
    have y1 : y ∈ Gal E := hy.1
    exact ⟨y, hy.2, (p.ker _ (mul_mem (inv_mem y1) hx)).1 (by rw [th_div p.hom y1 hx, e, inv_mul_cancel])⟩
  by_cases m : g ∈ Gal E
  · exact base g m
  rcases p.two with ⟨e, -⟩ | ⟨r, hr, rn, two⟩
  · exact absurd (e ▸ hg) m
  have rY : r ∈ Gal Y := hr.2
  have rF : r ∈ Gal F := Gal_anti FY rY
  have ri : r⁻¹ ∉ Gal E := fun z => rn (by simpa using inv_mem z)
  obtain ⟨y, hy, e⟩ := base _ (two g hg r⁻¹ (inv_mem rF) m ri)
  refine ⟨y * r, mul_mem hy rY, ?_⟩
  have := p.gal.2 r⁻¹ (inv_mem rF) _ e
  simpa [mul_assoc] using this


theorem exists_cyclic_character_totallyRamified (l c : ℕ) [Fact l.Prime] (K X : Fld) (hc : 0 < c) [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ X] : ∃ (p : ℕ) (ξ : G →* Multiplicative (ZMod c)), p.Prime ∧ p ≠ l ∧ ¬ p ∣ c ∧
      (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal (K ⊔ X)) ∧ (∀ g ∈ Gal (cyc p), ξ g = 1) ∧
      (∀ s, GreenbergWilesCohomology.Conj s → ξ s = 1) ∧ (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ a, ∃ i ∈ Ine P, ξ i = a) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P, ξ g = 1 := by
  obtain ⟨p, m, hp, pl, pc, hm, em, lm, dec⟩ := place2 l c K X hc
  have := Fact.mk hp
  have : NeZero c := ⟨hc.ne'⟩
  let φ : PowerSubgroupUnitsZMod p m ≃* Multiplicative (ZMod c) := mulEquivOfCyclicCardEq (by rw [card_powerSubgroupUnitsZMod hm hc, card_m])
  have chi_eq' : ∀ {h g : G}, h⁻¹ * g ∈ Gal (cyc p) → chi p h = chi p g := fun {h g} z => by
    have := chi_one_iff.2 z
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  have one : ∀ g, Th p m g = 1 → (φ.toMonoidHom.comp (Th p m)) g = 1 := fun g e => by
    show φ (Th p m g) = 1
    rw [e, map_one]
  refine ⟨p, φ.toMonoidHom.comp (Th p m), hp, pl, pc, dec, fun g hg => one g ?_, fun s hs => one s (cyclotomic_even_pow_complexConj_eq_one em hs),
    fun P hP pP a => ?_, fun P hP lQ g hg => one g (Th_one.2 ?_)⟩
  · rw [Th_one, chi_one_iff.2 hg, one_pow]
  · obtain ⟨u, hu⟩ := (φ.symm a).2
    obtain ⟨g, hg⟩ := chi_surj u
    obtain ⟨h, hh, hz⟩ := ha.cycTot p hp P hP pP g
    refine ⟨h, hh, ?_⟩
    show φ (Th p m h) = a
    rw [show Th p m h = φ.symm a from Subtype.ext (by
      show chi p h ^ m = _
      rw [chi_eq' hz, hg]; exact hu), φ.apply_symm_apply]
  · obtain ⟨i, hi⟩ := chi_dec pl hP lQ hg
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, hi, ← pow_mul, mul_comm, pow_mul, lm, one_pow, Units.val_one]
end AutomorphyLifting.Y.DihedralAffineAction
end
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Y.DihedralAffineAction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg AutomorphyLifting.OddAbelianExtensionTower AutomorphyLifting.E AutomorphyLifting.E.HarrisFieldConjugatePlaces WeilDeligneTheory
open Multiplicative (ofAdd toAdd)

lemma dvP {l p : ℕ} {K X : Fld} (lp : l.Prime) (hp : p.Prime) (pl : p ≠ l)
    (dec : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal (K ⊔ X)) :
    IsSplitPlaceSetAwayFromEll l K {P | P.IsMaximal ∧ (p : Zb) ∈ P} :=
  ⟨fun P h => h.1, fun P h g hg => Gal_sup_le_left (dec P h.1 h.2 hg.1),
    fun P h z => pl ((Nat.prime_dvd_prime_iff_eq hp lp).1 (nat_mem h.1 hp h.2 z)),
    ⟨{p}, fun P h o => o p (by simp) hp h.2⟩,
    fun P h g hg => ⟨WeilDeligneTheory.A.max_smul h.1 g, Same.nat ⟨g, hg, rfl⟩ h.2⟩⟩

lemma dv0 (l : ℕ) (K : Fld) : IsSplitPlaceSetAwayFromEll l K ∅ :=
  ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, ⟨∅, fun _ h => h.elim⟩, fun _ h => h.elim⟩

lemma galY {K X : Fld} (hK : Fd K) (gX : GalOver (kp K) X) : GalOver (kp K) (K ⊔ X) :=
  ⟨hK.1.le.trans le_sup_left, fun g hg h hh => by
    rw [Gal_sup] at hh ⊢
    exact ⟨conj_mem_gal_of_cm_kp hK.1 hg hh.1, gX.2 g hg _ hh.2⟩⟩

theorem dih {l p : ℕ} {K X : Fld} (lp : l.Prime) (l2 : l ≠ 2) (hp : p.Prime) (pl : p ≠ l) (hK : Fd K)
    (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X)
    (dec : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal (K ⊔ X)) :
    ∃ (E N M : Fld) (ξ : G → Multiplicative (ZMod l)), GalOver (kp K) E ∧ CharacterWithConjugationSign (kp K) E True ξ ∧ TR N ∧
      GalOver (kp K) N ∧ E ≤ N ∧ M ≤ N ∧ kp K ≤ M ∧ (∀ g ∈ Gal E, ξ g = 1 ↔ g ∈ Gal N) ∧
      Gal N = Gal M ⊓ Gal E ∧ (∃ r ∈ Gal M ⊓ Gal (K ⊔ X), r ∉ Gal E ∧
        ∀ g ∈ Gal (kp K), ∀ h ∈ Gal (kp K), g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc (kp K) P ≤ Gal N) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc (kp K) P ≤ Gal E ∧ Ine P ⊓ Gal (kp K) ≤ Gal N ∧
        ∀ a, ∃ g ∈ loc (kp K) P, ξ g = a := by
  have fK := hK.1.fd
  have tF : TR (kp K) := hK.1.tr
  have fF := tF.1
  have gY := galY hK gX
  have fY : FiniteDimensional ℚ (K ⊔ X : Fld) := inferInstance
  have hD := dvP lp hp pl dec
  set D : Set (Ideal Zb) := {P | P.IsMaximal ∧ (p : Zb) ∈ P} with eD
  have gA : ∀ P : Ideal Zb, (P ∈ D ∨ P ∈ (∅ : Set (Ideal Zb)) ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) →
      P.IsMaximal ∧ ¬ Off {p, l} P := fun P h => by
    rcases h with h | h | h
    · exact ⟨h.1, fun o => o p (by simp) hp h.2⟩
    · exact h.elim
    · exact ⟨h.1, fun o => o l (by simp) lp h.2⟩
  obtain ⟨T₀, t1, t2, t3⟩ := reps fF _ _ gA
  have rT : GreenbergWilesCohomology.Reps (kp K) T₀ := ⟨fun P h => (gA P (t1 P h)).1, t2⟩
  have hB : ∀ P ∈ T₀, ¬ Off {p, l} P := fun P h => (gA P (t1 P h)).2
  obtain ⟨E, fE, trE, gE, sE, r, hr, rn, tw⟩ := exE tF fY gY rT hB
  have QDd : IsQuadraticNotContained (kp K) (K ⊔ X) E := ⟨r, hr, rn, tw⟩
  obtain ⟨N, M, χ₁, χ₂, χ₃, -, -, g₃, pre, pl⟩ := build (E := E) (e := 1) (b := 1) (d := l) (δ₁ := False) (δ₃ := True)
    hK le_sup_left fY gY hD (dv0 l K) (Set.disjoint_empty _) (.inl rfl) (.inl rfl) (.inr ⟨lp, lp.odd_of_ne_two l2⟩)
    (Nat.coprime_one_left _) (fun _ _ => Nat.modEq_one) fE trE gE rT hB t1 t3 sE (.inr QDd)
    False.elim (fun _ => ⟨QDd, lp⟩)
  refine ⟨E, N, M, χ₃, gE, g₃, pre.trN, pre.gal, pre.EN, pre.MN, pre.FM, fun g hg => ?_, pre.cap, ?_,
    fun P hP lP => pl.sp P (.inr ⟨hP, lP⟩), fun P hP pP => ⟨pl.dE P ⟨hP, pP⟩, fun g hg => ?_, fun a => ?_⟩⟩
  · rw [← pre.ker g hg]
    exact ⟨fun z => Prod.ext (ss1 _ _) (Prod.ext (ss1 _ _) z), fun z => congrArg (·.2.2) z⟩
  · rcases pre.two with ⟨e, -⟩ | h
    · exact absurd (e ▸ hr.1) rn
    · exact h
  · exact (Subgroup.relIndex_eq_one.1 (pl.dr P ⟨hP, pP⟩) hg).2
  · obtain ⟨g, hg, e⟩ := pl.dS P ⟨hP, pP⟩ (1, 1, a)
    exact ⟨g, hg, congrArg (·.2.2) e⟩

theorem data (l c : ℕ) [Fact l.Prime] (K X : Fld) (l2 : l ≠ 2) (hc : 0 < c) (hK : Fd K)
    (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X) :
    ∃ (p : ℕ) (E N M : Fld) (ξ₁ : G → Multiplicative (ZMod l)) (ξ₂ : G → Multiplicative (ZMod c)),
      p.Prime ∧ p ≠ l ∧ ¬ p ∣ c ∧ (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal (K ⊔ X)) ∧
      GalOver (kp K) E ∧ CharacterWithConjugationSign (kp K) E True ξ₁ ∧ CharacterWithConjugationSign (kp K) E False ξ₂ ∧
      TotallyRealAbelianGaloisData (kp K) (K ⊔ X) E N M (fun g => (ξ₁ g, ξ₂ g)) ∧ (∃ r ∈ Gal M ⊓ Gal (K ⊔ X), r ∉ Gal E ∧
        ∀ g ∈ Gal (kp K), ∀ h ∈ Gal (kp K), g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc (kp K) P ≤ Gal N) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → loc (kp K) P ≤ Gal E ∧
        ∀ a, ∃ g ∈ loc (kp K) P, (ξ₁ g, ξ₂ g) = a := by
  have lp : l.Prime := Fact.out
  have fK := hK.1.fd
  have tF : TR (kp K) := hK.1.tr
  have fF := tF.1
  have : NeZero c := ⟨hc.ne'⟩
  obtain ⟨p, ξ, hp, pl, pc, dec, kc, kr, tot, kl⟩ := exists_cyclic_character_totallyRamified l c K X hc
  obtain ⟨E, N, M, χ, gE, cχ, trN, gN, EN, MN, FM, ker, cap, ⟨r, hr, rn, tw⟩, sp, atp⟩ :=
    dih lp l2 hp pl hK fX gX dec
  have fN := trN.1
  have fE : FiniteDimensional ℚ E := (tr_le EN trN).1
  have fcp := fd_cyc (n := p) hp.pos
  obtain ⟨A, fA, FA, mA⟩ := exists_field_cut_out_by_character fF fcp (χ := fun g => ξ g) (fun a _ b _ => map_mul _ a b) (fun g _ hg => kc g hg)
  have EF : Gal E ≤ Gal (kp K) := Gal_anti gE.1
  have NE : Gal N ≤ Gal E := Gal_anti EN
  have YF : Gal (K ⊔ X) ≤ Gal (kp K) := Gal_anti (hK.1.le.trans le_sup_left)
  have cj : ∀ h g : G, ξ (h * g * h⁻¹) = ξ g := fun h g => by
    rw [map_mul, map_mul, map_inv, mul_comm (ξ h), mul_inv_cancel_right]
  have mN : ∀ g, g ∈ Gal (N ⊔ A) ↔ g ∈ Gal N ∧ ξ g = 1 := fun g => by
    rw [mem_Gal_sup, mA]
    exact ⟨fun z => ⟨z.1, z.2.2⟩, fun z => ⟨z.1, EF (NE z.1), z.2⟩⟩
  have tot' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ a, ∃ i ∈ Dec P, i ∈ Gal N ∧ ξ i = a := fun P hP pP a => by
    obtain ⟨i, hi, e⟩ := tot P hP pP a
    exact ⟨i, Ine_le_Dec P hi, (atp P hP pP).2.1 ⟨hi, YF (dec P hP pP (Ine_le_Dec P hi))⟩, e⟩
  have loS : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ a, ∃ g ∈ loc (kp K) P, (χ g, ξ g) = a := fun P hP pP a => by
    obtain ⟨g, hg, e⟩ := (atp P hP pP).2.2 a.1
    obtain ⟨i, hi, iN, e'⟩ := tot' P hP pP ((ξ g)⁻¹ * a.2)
    have iL : i ∈ loc (kp K) P := ⟨hi, EF (NE iN)⟩
    refine ⟨g * i, mul_mem hg iL, Prod.ext ?_ ?_⟩
    · show χ (g * i) = a.1
      rw [cχ.hom g ((atp P hP pP).1 hg) i (NE iN), e, (ker i (NE iN)).2 iN, mul_one]
    · show ξ (g * i) = a.2
      rw [map_mul, e', mul_inv_cancel_left]
  obtain ⟨Q, hQ, pQ⟩ := exists_over hp
  have hom : IsHom (Gal E) fun g => (χ g, ξ g) := fun x hx y hy => by
    simp only [cχ.hom x hx y hy, map_mul]; rfl
  have ker2 : ∀ g ∈ Gal E, (χ g, ξ g) = 1 ↔ g ∈ Gal (N ⊔ A) := fun g hg => by
    rw [mN, ← ker g hg, Prod.ext_iff]; rfl
  have sur : ∀ a, ∃ g ∈ Gal E ⊓ Gal (K ⊔ X), (χ g, ξ g) = a := fun a => by
    obtain ⟨g, hg, e⟩ := loS Q hQ pQ a
    exact ⟨g, ⟨(atp Q hQ pQ).1 hg, dec Q hQ pQ hg.1⟩, e⟩
  have two : ∃ r ∈ Gal (M ⊔ A) ⊓ Gal (K ⊔ X), r ∉ Gal E ∧
      ∀ g ∈ Gal (kp K), ∀ h ∈ Gal (kp K), g ∉ Gal E → h ∉ Gal E → g * h ∈ Gal E := by
    obtain ⟨i, hi, iN, e⟩ := tot' Q hQ pQ (ξ r)⁻¹
    have r1 : r ∈ Gal M := hr.1
    have r2 : r ∈ Gal (K ⊔ X) := hr.2
    have m2 := mul_mem r2 (dec Q hQ pQ hi)
    refine ⟨r * i, Subgroup.mem_inf.2 ⟨mem_Gal_sup.2 ⟨mul_mem r1 (Gal_anti MN iN), (mA _).2 ⟨YF m2, ?_⟩⟩, m2⟩,
      fun z => rn (by simpa using mul_mem z (inv_mem (NE iN))), tw⟩
    rw [map_mul, e, mul_inv_cancel]
  have fNA : FiniteDimensional ℚ (N ⊔ A : Fld) := inferInstance
  refine ⟨p, E, N ⊔ A, M ⊔ A, χ, fun g => ξ g, hp, pl, pc, dec, gE, cχ,
    ⟨fun a _ b _ => map_mul _ a b, ⟨_, fcp, fun g _ hg => kc g hg⟩, kr, fun h _ g _ => by rw [if_neg (fun z => z.1), cj]⟩,
    ⟨tr_of fNA fun s hs => (mN s).2 ⟨tr_conj trN hs, kr s hs⟩,
      ⟨gN.1.trans le_sup_left, fun g hg h hh => (mN _).2 ⟨gN.2 g hg h ((mN h).1 hh).1, by
        rw [cj, ((mN h).1 hh).2]⟩⟩, gE.1, EN.trans le_sup_left, sup_le_sup_right MN _, FM.trans le_sup_left,
      hom, ker2, sur, tow _ _ _ _ _ rfl fE fNA (EN.trans le_sup_left) hom ker2 sur, ?_, .inr two⟩, two,
    fun P hP lP g hg => (mN g).2 ⟨sp P hP lP hg, kl P hP lP g hg.1⟩,
    fun P hP pP => ⟨(atp P hP pP).1, loS P hP pP⟩⟩
  rw [Gal_sup, Gal_sup, cap, inf_right_comm]
end AutomorphyLifting.Y.DihedralAffineAction
end
end
section

open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Y.DihedralAffineAction
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg AutomorphyLifting.OddAbelianExtensionTower AutomorphyLifting.E AutomorphyLifting.E.HarrisFieldConjugatePlaces WeilDeligneTheory
open Multiplicative (ofAdd toAdd)

end AutomorphyLifting.Y.DihedralAffineAction
namespace AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 PolarisedDeformation.hf PolarisedDeformation.hg AutomorphyLifting.OddAbelianExtensionTower AutomorphyLifting.E AutomorphyLifting.E.HarrisFieldConjugatePlaces WeilDeligneTheory DihedralAffineAction
open Multiplicative (ofAdd toAdd)

theorem dihedralCyclicFields_of (hFl : PolarisedDeformation.K.Fl) : AutomorphyLifting.Y.DihedralCyclicFields := by
  intro l c c' _ K X l2 ec lc hK fX gX
  have lp : l.Prime := Fact.out
  have hc : 0 < c' := Nat.pos_of_ne_zero (by rintro rfl; exact lc (dvd_zero _))
  have : NeZero c' := ⟨hc.ne'⟩
  obtain ⟨p, E, N, M₀, ξ₁, ξ₂, hp, pl, pc, dec, gE, c₁, c₂, pre, two, sp, atp⟩ := data l c' K X l2 hc hK fX gX
  have hD := dvP lp hp pl dec
  obtain ⟨Q, hQ, pQ⟩ := exists_over hp
  have fN := pre.trN.1
  have fK := hK.1.fd
  have gY := galY hK gX
  have XY : X ≤ K ⊔ X := le_sup_right
  have KY : K ≤ K ⊔ X := le_sup_left
  have gW : GalOver (kp K) (K ⊔ X ⊔ N) := ⟨hK.1.le.trans (KY.trans le_sup_left), fun g hg h hh => by
    rw [Gal_sup] at hh ⊢
    exact ⟨gY.2 g hg _ hh.1, pre.gal.2 g hg _ hh.2⟩⟩
  obtain ⟨L, tw, fL, d1, d2, c1, c2, -⟩ := exL hFl (X := K ⊔ X ⊔ N) hK inferInstance gW fN pre.gal hD (dv0 l K)
    ⟨Q, hQ, pQ⟩ (fun P h => h.elim (fun z => z.elim) fun z => sp P z.1 z.2) lp
  have KL := le_of_fieldTower₃ tw
  have FK := hK.1.le
  have gFK : Gal K ≤ Gal (kp K) := Gal_anti FK
  have gN : Gal (N ⊔ L) = Gal N ⊓ Gal L := Gal_sup _ _
  have C : HarrisFieldSetting K L (kp K) (K ⊔ X) E N M₀ (fun g => (ξ₁ g, ξ₂ g)) :=
    ⟨fL, FK.trans KL, pre, KY, KL, hK, d2, fun P hP => by
      by_cases m : (p : Zb) ∈ P
      · exact .inl (hD.spl P ⟨hP, m⟩)
      · exact .inr (c2 P hP fun z => m z.2)⟩
  have card : Nat.card (Multiplicative (ZMod l) × Multiplicative (ZMod c')) = c := by
    rw [Nat.card_prod, card_m, card_m, ec]
  let ε := (Finite.equivFinOfCardEq card).symm
  obtain ⟨σ, hr, hσ⟩ := C.har (ec ▸ Nat.mul_pos lp.pos hc) ε
  let q : Multiplicative (ZMod l) × Multiplicative (ZMod c') ≃ ZMod l × ZMod c' :=
    { toFun := fun x => (toAdd x.1, toAdd x.2)
      invFun := fun y => (ofAdd y.1, ofAdd y.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨_, L, M₀ ⊔ L, N ⊔ L, E ⊔ L, σ, hD, ⟨Q, hQ, pQ⟩, tw, PolarisedDeformation.mh1.disj_mono d1 (XY.trans le_sup_left),
    PolarisedDeformation.mh1.disj_mono d2 (XY.trans le_sup_left), ?_, hr, ?_, fun P hP => ⟨fun z => ?_, dec P hP.1 hP.2, fun y hy => ?_, fun j => ?_⟩,
    fun P hP lP y hy => ?_, ⟨{p}, by simpa using pl.symm, fun P hP o y hy => ?_⟩, ε.trans q,
    exists_affine_action_dihedral C gE two XY c₁ c₂ (fun g hg => ?_) σ (fun j => ⟨(hσ j).1, (hσ j).2.1⟩) _ (fun j => ?_) hr.cap fun b d => ?_⟩
  · intro g hg
    obtain ⟨y, hy, hn⟩ := disjY2 pre (FK.trans KY) (Gal_anti FK hg)
    have yK : y ∈ Gal K := Gal_anti KY hy
    have yF : y ∈ Gal (kp K) := Gal_anti FK yK
    have aN : g * y⁻¹ ∈ Gal N := by
      simpa [mul_assoc] using pre.gal.2 y yF _ hn
    obtain ⟨h, hh, e⟩ := d2 (g * y⁻¹) (mul_mem hg (inv_mem yK))
    rw [Gal_sup] at e
    have e1 : h⁻¹ * (g * y⁻¹) ∈ Gal (K ⊔ X) := e.1
    have e2 : h⁻¹ * (g * y⁻¹) ∈ Gal N := e.2
    refine ⟨h, ?_, Gal_anti XY (by simpa [mul_assoc] using mul_mem e1 hy)⟩
    rw [gN]
    exact Subgroup.mem_inf.2 ⟨by simpa [mul_assoc] using mul_mem aN (inv_mem e2), hh⟩
  · rcases hr.two with ⟨e, -⟩ | h
    · obtain ⟨r, hr', rn, -⟩ := two
      obtain ⟨h, hL, -, hN⟩ := C.lift hr'.2
      have hE : h ∈ Gal E := Gal_anti (le_sup_left.trans e.le) hL
      exact absurd (by simpa using mul_mem hE (Gal_anti pre.EN hN)) rn
    · exact h.1
  · have d := nat_mem hP.1 hp hP.2 z
    rw [ec] at d
    rcases (Nat.Prime.dvd_mul hp).1 d with h | h
    · exact pl ((Nat.prime_dvd_prime_iff_eq hp lp).1 h)
    · exact pc h
  · exact mem_Gal_sup.2 ⟨(atp P hP.1 hP.2).1 ⟨hy.1, gFK hy.2⟩, c1 P (.inl hP) hy⟩
  · obtain ⟨g, hg, e⟩ := (atp P hP.1 hP.2).2 (ξ₁ (σ j), ξ₂ (σ j))
    have gL : g ∈ Gal L := c1 P (.inl hP) ⟨hg.1, hD.spl P hP hg⟩
    have gE' := (atp P hP.1 hP.2).1 hg
    have a1 : (σ j)⁻¹ * g ∈ Gal N := (pre.ker _ (mul_mem (inv_mem (hσ j).1) gE')).1 (by
      have := th_div pre.hom (hσ j).1 gE'
      beta_reduce at this ⊢
      rw [this, e, inv_mul_cancel])
    exact ⟨g, ⟨hg.1, gL⟩, mem_Gal_sup.2 ⟨Gal_anti pre.MN a1, mul_mem (inv_mem (hσ j).2.1) gL⟩⟩
  · exact mem_Gal_sup.2 ⟨sp P hP lP ⟨hy.1, gFK hy.2⟩, c1 P (.inr (.inr ⟨hP, lP⟩)) hy⟩
  · exact mem_Gal_sup.2 ⟨c2 P hP (fun z => o p (by simp) hp z.2) hy, hy.2⟩
  · have e := (pre.ker g (Gal_anti pre.EN hg)).2 hg
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · have e := (hσ j).2.2.2
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · obtain ⟨g, hg, e⟩ := pre.sur (ofAdd b, ofAdd d)
    exact ⟨g, hg, congrArg Prod.fst e, congrArg Prod.snd e⟩
end AutomorphyLifting.Y
end
end
